#!/usr/bin/env python3
"""ramified_sound.py: Lean checks what metamath/pm-ramified.mm assumes, the judgment rules included; on
metamath/pm-ramified-compr.mm, also its clauses for `Lowest` and its two rules of comprehension.

    python3 scripts/pm_mm/ramified_sound.py [FILE]      check every `$a |-` of FILE (default
                                                        metamath/pm-ramified.mm); exit 1 if Lean refuses one
    python3 scripts/pm_mm/ramified_sound.py --lean      print the Lean text and check nothing

scripts/pm_mm/pm_ramified.py compares each `ax-` and `df-` statement with its Lean declaration token for token.
The judgment rules (`cv-`) are not PM's and have no Lean declaration to compare with; here Lean proves each of
them, and the `ax-` and `df-` statements again, in this reading (`lean_text`):

  - ind, p1, p2: variables of `V .ind`, `V (.pred1 .ind)`, `V (.pred2 .ind .ind)`, for an arbitrary family V;
  - a formula is a `QF V`, `( \\ x . p )` is `fun x => p`, `( ph y )` is `ph y`, and the signs are `PM.QF`'s;
  - `|- A` is `QThm S A`, for an arbitrary system S (with `S.red = true` for ✱12·1 and ✱12·11 only), and
    `|- [ A =Df B ]` is `A = B`, the two sides the same formula of Lean, whatever the variables are;
  - `|- Lowest A` (metamath/pm-ramified-compr.mm, scripts/pm_mm/ramified_compr.py) is `Lvl A 1`: A may be a value
    of a function of order 1, a real function variable counting at its own order (p. 55). For the two rules
    of comprehension, S has comprehension (`S.compr = true`) and its style admits at `fn1 .ind 0` and
    `fn2 .ind .ind 0` every formula of which each value is of order 1; the generated file first proves
    that of `Style.lowestOrder Lvl` (p. 56, `STYLE`);
  - a formula or function variable of a statement stands for an expression that may contain the statement's
    variables, except those a `$d` keeps out: here it is a Lean function of the variables it may contain;
  - an expression put in for a variable of ind, p1 or p2 is a variable: nothing else is of those sorts
    (`problems` fails if a syntax statement builds such a term);
  - two variables of a statement of one sort that no `$d` separates may be put in as the same variable: every
    such identification is a separate Lean statement;
  - a rule's hypotheses hold for all values of the variables, and so must its conclusion.

The definitions of ✱14 and ✱20 hold by unfolding Lean's. `statement_problems` compares the propositions of
scripts/pm_mm/ramified_star13_20.py with the library in the same reading: Lean has to accept PM.q14_12, say, as a proof
of the statement q14_12 has in the file. It does not look at the Metamath proof.

`mutants` drops the `$d` pairs of the assumptions one at a time. Five weakened copies still hold, and Lean proves
them (tests/test_pm_ramified.py lists them). Lean refuses the proof written here for each of the others. That
is a proof refused, which does not make the copy false: a full finite structure does (ramified_models.py), and
the same test requires a counterexample in it for each copy Lean refuses.

The proofs of the congruence rules use `funext`, so `Quot.sound`, a Lean axiom: `=` of Lean functions that agree
at every argument. No theorem of `PM` is involved.

What follows, by an induction over a Metamath proof that no program carries out, covers the file's own proofs
and not every proof from its assumptions: no step of a proof may put a judgment, or a `Lowest A`, in for a formula
variable, since neither is a `QF V`, and none of the file's does (pm_ramified.py, check 8; ramified_compr.py, check
4). A theorem of the file that
states a formula is then, in this reading and under its translated hypotheses, a theorem of `PM.QThm` at every V
with a variable of each of the three types; the nine judgment lemmas are equalities of Lean formulas. The
condition on V supplies the variables a Metamath proof may use and its statement not show: the file proves
✱10·25, (x) . φx . ⊃ . (∃x) . φx, where Lean's theorem takes the variable its proof uses as an argument. It does
not exclude a V at which `PM.QThm` proves everything: with ✱12·1 the family with one variable of each type is
such a V (`trap_unit`, PM/Trap.lean; docs/SEMANTICS.md). Standard library only.
"""
import argparse
import pathlib
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from mmkit import read_db, Parser, MMError, term_builders  # noqa: E402
from ramified_star13_20 import STATEMENTS  # noqa: E402

__version__ = "0.3.0"

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DB = ROOT / "metamath" / "pm-ramified.mm"

TY = {"ind": "V .ind", "p1": "V (Ty.pred1 .ind)", "p2": "V (Ty.pred2 .ind .ind)"}
FN = {"wff": "QF V", "ab0": "V .ind → QF V", "ab00": "V .ind → V .ind → QF V",
      "ab000": "V .ind → V .ind → V .ind → QF V", "ab1": "V (Ty.pred1 .ind) → QF V",
      "ab2": "V (Ty.pred2 .ind .ind) → QF V"}
SIGN = {"wn": "QF.neg", "wo": "QF.or", "wi": "QF.imp", "wa": "QF.and", "wb": "QF.iff", "wapp1": "QF.app1",
        "wapp2": "QF.app2", "wall": "QF.all", "wall-p1": "QF.all", "wall-p2": "QF.all", "wex": "QF.ex",
        "wex-p1": "QF.ex", "wex-p2": "QF.ex", "wfimp": "QF.fimp", "wfimp-p1": "QF.fimp", "wfiff": "QF.fiff",
        "wfiff-p1": "QF.fiff", "wall2": "QF.all2", "wall3": "QF.all3", "wex2": "QF.ex2", "wex3": "QF.ex3",
        "wfimp2": "QF.fimp2", "wfiff2": "QF.fiff2", "wident": "QF.ident", "wdesc": "QF.desc", "wdescex": "QF.exists1",
        "wdesc2": "QF.desc2", "wcls": "QF.cls", "wmem": "QF.mem"}
TURNED = {"wcls"}                                          # Lean's sign has its two arguments in the other order
LAM = {"tlam", "tlam-p1", "tlam-p2", "tlam2", "tlam3"}
APPLY = {"wap", "wap-p1", "wap-p2", "tap2", "tap3"}

# Lean's proof of each rule that has a hypothesis; {v} is the statement's variables in order, {v:a=b} the same
# with the variable a replaced by b. A judgment rule without hypotheses holds by `rfl`.
PROOF = {
    "cv-sym": "(h1 {v}).symm", "cv-trans": "(h1 {v}).trans (h2 {v})", "cv-neg": "congrArg QF.neg (h1 {v})",
    "cv-or": "(congrArg (QF.or · _) (h1 {v})).trans (congrArg (QF.or _ ·) (h2 {v}))", "cv-mp": "h2 {v} ▸ h1 {v}",
    "cv-all0": "congrArg QF.all (funext fun {x} => h1 {v})",
    "cv-all1": "congrArg QF.all (funext fun {x!} => h1 {v})",
    "cv-all-p2": "congrArg QF.all (funext fun {x!!} => h1 {v})",
    "cv-red0": "h1 {v:x=y}", "cv-red1": "h1 {v:x!=y!}", "cv-red-p2": "h1 {v:x!!=y!!}",
    "cv-cbv0": "congrArg QF.all (funext fun {y} => h1 {v})",
    "cv-cbv1": "congrArg QF.all (funext fun {y!} => h1 {v})",
    "ax-mp": "QThm.mp (h1 {v}) (h2 {v})", "ax-taut": "QThm.taut _", "ax-add": "QThm.add _ _",
    "ax-perm": "QThm.perm _ _", "ax-assoc": "QThm.assoc _ _ _", "ax-sum": "QThm.sum _ _ _",
    "ax-10.1": "QThm.inst _ _", "ax-10.1-p1": "QThm.inst _ _",
    "ax-10.11": "QThm.gen fun {y} => h1 {v}", "ax-10.11-p1": "QThm.gen fun {y!} => h1 {v}",
    "ax-10.12": "QThm.distrib _ _", "ax-10.12-p1": "QThm.distrib _ _",
    "ax-12.1": "QThm.red1 hred _", "ax-12.11": "QThm.red2 hred _",
    "lo-app1": ".app1 (by decide)", "lo-app2": ".app2 (by decide)", "lo-neg": ".neg (h1 {v})",
    "lo-or": ".or (h1 {v}) (h2 {v})", "lo-all": ".all (by decide) fun {x} => h1 {v}",
    "lo-conv": "h2 {v} ▸ h1 {v}",
    "cmp-1": "QThm.compr1 (k := 0) hc _ (ha _ fun {x} => h1 {v})",
    "cmp-2": "QThm.compr2 (k := 0) hc _ (ha _ fun {x} {y} => h1 {v})",
}
ADM = {"cmp-1": "(∀ ψ : V .ind → QF V, (∀ x, Lvl (ψ x) 1) → S.style.adm1 0 ψ)",
       "cmp-2": "(∀ ψ : V .ind → V .ind → QF V, (∀ x y, Lvl (ψ x y) 1) → S.style.adm2 0 ψ)"}
STYLE = ["example {V : Ty → Type} {S : Sys V} (h : S.style = Style.lowestOrder Lvl) :",
         f"    {ADM['cmp-1']} ∧", f"    {ADM['cmp-2']} := h ▸ ⟨fun _ h => h, fun _ h => h⟩"]
# ✱12·11 with its x and y the same variable, which its `$d x y` excludes (only a mutant asks for it): not the
# constructor's statement, but the instance of it along the diagonal
DIAGONAL_12_11 = ("QThm.mp (QThm.red2 hred v_ph2) (q10_11_28 fun f => q10_11_21 fun _ => q10_11_21 fun y => "
                  "qsyl (q10_1 (fun x => .all fun w => iff (v_ph2 x w) (.app2 f x w)) y) "
                  "(q10_1 (fun w => iff (v_ph2 y w) (.app2 f y w)) y))")
REDUCIBILITY = {"ax-12.1", "ax-12.11"}
# p . q . r is (p . q) . r by ✱4·34, and in the file; the library groups it to the right in these two. ✱4·32 under (∃z, w)
_GROUP = "QThm.mp (q11_11 fun _ _ => QL.t4_32 _ _ _) (q11_341 _ _)"
REGROUPED = {"q13_22": f"qiffTrans ({_GROUP}) (PM.q13_22 ..)", "q14_111": f"qiffTrans (PM.q14_111 ..) (qiffSymm ({_GROUP}))"}


def partitions(items, separate):
    """Every partition of `items` into classes with no pair for which `separate(a, b)`."""
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in partitions(rest, separate):
        yield [[first]] + p
        for i, c in enumerate(p):
            if not any(separate(first, x) for x in c):
                yield p[:i] + [[first] + c] + p[i + 1:]


def identifications(variables, dvs):
    """The ways a statement's atomic variables (token -> sort) may coincide, each a map token -> the token
    that stands for its class: same sort, no `$d` between them."""
    atoms = [v for v, k in variables.items() if k in TY]

    def separate(a, b):
        return variables[a] != variables[b] or frozenset((a, b)) in dvs
    for p in partitions(atoms, separate):
        yield {v: min(c, key=atoms.index) for c in p for v in c}


def may_contain(v, rep, dvs):
    """The variables (class representatives) an expression put in for the formula or function variable v may
    contain: a class of which some member is kept out of v by a `$d` is out."""
    out = {rep[a] for a in rep if frozenset((a, v)) in dvs}
    return [r for r in dict.fromkeys(rep.values()) if r not in out]


def ident(tok):
    """A Lean identifier for a token, one for one."""
    return "v_" + tok.replace("!", "_b").replace("'", "_q")


class Reading:
    """One assertion read in Lean at one identification of its variables."""

    def __init__(self, db, a, dvs, rep):
        self.db, self.a, self.dvs, self.rep = db, a, dvs, rep
        self.vars = a.variables()
        self.env = list(dict.fromkeys(rep.values()))
        self.parser = Parser(db, self.vars)

    def term(self, t):
        if t.var is not None:
            if t.var in self.rep:
                return ident(self.rep[t.var])
            return "(" + " ".join([ident(t.var)] + [ident(x) for x in may_contain(t.var, self.rep, self.dvs)]) + ")"
        if t.label in LAM:
            x = next(k for k in t.kids if k.tc in TY)
            body = next(k for k in t.kids if k.tc not in TY)
            return f"(fun ({self.term(x)} : {TY[x.tc]}) => {self.term(body)})"
        if t.label in APPLY:
            f = next(k for k in t.kids if k.tc not in TY)
            x = next(k for k in t.kids if k.tc in TY)
            return f"({self.term(f)} {self.term(x)})"
        if t.label in SIGN:
            a = self.db.labels[t.label]                    # the arguments in the order the sign shows them
            shown = sorted(zip(a.variables(), t.kids), key=lambda vk: a.toks.index(vk[0]), reverse=t.label in TURNED)
            return f"({SIGN[t.label]} {' '.join(self.term(k) for _, k in shown)})"
        raise MMError(f"no Lean reading of the syntax axiom {t.label}")

    def asserted(self, toks):
        """A statement for all the variables: an equation for `|- [ A =Df B ]`, `Lvl A 1` for
        `|- Lowest A`, `QThm S A` for any other `|- A`."""
        t = self.parser.parse(toks[1:], "wff")
        body = (f"Lvl {self.term(t.kids[0])} 1" if t.label == "wlow"
                else f"{self.term(t.kids[0])} = {self.term(t.kids[1])}" if t.label == "wdf"
                else f"QThm S {self.term(t)}")
        env = "".join(f"∀ {ident(v)} : {TY[self.vars[v]]}, " for v in self.env)
        return env + body

    def example(self):
        lab = self.a.label
        binders = ["{V : Ty → Type}", "{S : Sys V}"]
        if self.a.kind == "$p":
            binders.append("[Reducibility S]")
        if lab in REDUCIBILITY:
            binders.append("(hred : S.red = true)")
        if lab in ADM:
            binders += ["(hc : S.compr = true)", f"(ha : {ADM[lab]})"]
        for v, k in self.vars.items():
            if k in FN:
                deps = "".join(TY[self.vars[x]] + " → " for x in may_contain(v, self.rep, self.dvs))
                binders.append(f"({ident(v)} : {deps}{'(' + FN[k] + ')' if deps else FN[k]})")
        for i, m in enumerate(self.a.essentials):
            binders.append(f"(h{i + 1} : {self.asserted(m[2])})")
        return f"example {' '.join(binders)} : {self.asserted(self.a.toks)} := {self.proof()}"

    def proof(self):
        intro = "fun " + " ".join(ident(v) for v in self.env) + " => " if self.env else ""
        lab = self.a.label
        if self.a.kind == "$p":
            return intro + f"by with_reducible exact {REGROUPED.get(lab, f'PM.{lab} ..')}"
        if lab not in PROOF:
            return intro + "rfl"

        def fill(m):
            key = m.group(1)
            if key in self.rep:
                return ident(self.rep[key])
            old, new = key[2:].split("=") if ":" in key else (None, None)
            args = [ident(self.rep[new] if old and v == self.rep[old] else v) for v in self.env]
            return " ".join(args) if args else ""
        diagonal = lab == "ax-12.11" and self.rep["x"] == self.rep["y"]
        body = re.sub(r"\{([^{}]+)\}", fill, DIAGONAL_12_11 if diagonal else PROOF[lab])
        return intro + re.sub(r"\((h\d) \)", r"\1", body)


def assumptions(db):
    return [db.labels[lab] for lab in db.order if db.labels[lab].kind == "$a" and db.labels[lab].toks[0] == "|-"]


def lean_text(cases, db):
    """(the Lean file, line -> case number) for `cases`: (assertion, its `$d` pairs)."""
    out = ["-- Generated by scripts/pm_mm/ramified_sound.py; not part of the build.", "import PM.Star20",
           "import PM.Pred.LowestOrder", "import PM.Pred.RealOwnOrder", "open PM QF",
           "set_option autoImplicit false", "set_option linter.unusedVariables false"] + STYLE
    where = {}
    for i, (a, dvs) in enumerate(cases):
        for rep in identifications(a.variables(), dvs):
            out.append(Reading(db, a, dvs, rep).example())
            where[len(out)] = i
    return "\n".join(out) + "\n", where


def run(cases, db):
    """{case number: Lean's first message} for the cases Lean refuses, and the number of Lean statements."""
    text, where = lean_text(cases, db)
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "RamifiedSound.lean"
        f.write_text(text, encoding="utf-8")
        # by default Lean stops reporting after 100 errors, and the statements after them would look proved
        p = subprocess.run(["lake", "env", "lean", f"-DmaxErrors={len(where) + 1000}", str(f)], cwd=ROOT,
                           capture_output=True, text=True)
    out, bad = p.stdout + p.stderr, {}
    for m in re.finditer(r"RamifiedSound\.lean:(\d+):\d+: error[^:]*: ([^\n]*)", out):
        if int(m.group(1)) not in where:
            raise SystemExit(f"ramified_sound: Lean fails outside a statement: {out[:2000]}")
        bad.setdefault(where[int(m.group(1))], m.group(2))
    if (p.returncode != 0) != bool(bad):
        raise SystemExit(f"ramified_sound: Lean exits {p.returncode} with {len(bad)} statements refused:\n{out[:3000]}")
    return bad, len(where)


def problems(text):
    """(messages, a count): each `$a |-` of the database that Lean does not prove in the reading above, and each
    syntax statement that builds a term of ind, p1 or p2, for which the reading has no term."""
    db = read_db(text)
    if term_builders(db, TY):
        return term_builders(db, TY), (0, 0)
    cases = [(a, a.dvs) for a in assumptions(db)]
    bad, n = run(cases, db)
    return [f"{cases[i][0].label}: Lean does not prove it: {why}" for i, why in sorted(bad.items())], (len(cases), n)


def statement_problems(text):
    """(messages, a count): each numbered proposition of scripts/pm_mm/ramified_star13_20.py that the database proves and
    whose statement, read as the assumptions are, Lean does not accept as that of the theorem of its name (PM.q14_12 for
    q14_12), unfolding reducible definitions only; for the two of REGROUPED up to the grouping of a product."""
    db = read_db(text)
    cases = [(db.labels[lab], db.labels[lab].dvs) for lab in STATEMENTS if lab in db.labels]
    bad, n = run(cases, db)
    return [f"{cases[i][0].label}: not the statement of PM.{cases[i][0].label}: {why}" for i, why in sorted(bad.items())], (len(cases), n)


def mutants(db):
    """[(label, pair)] with the case of each `$a |-` and one of its `$d` pairs dropped."""
    out = []
    for a in assumptions(db):
        for pair in sorted(tuple(sorted(p)) for p in a.dvs):
            out.append(((a.label, pair), (a, a.dvs - {frozenset(pair)})))
    return out


def surviving_mutants(text):
    """The `$d` pairs without which Lean still proves the statement, and all the pairs that were dropped."""
    db = read_db(text)
    ms = mutants(db)
    bad, _ = run([c for _, c in ms], db)
    return {k for i, (k, _) in enumerate(ms) if i not in bad}, {k for k, _ in ms}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("file", nargs="?", default=str(DB))
    ap.add_argument("--lean", action="store_true")
    args = ap.parse_args(argv)
    text = pathlib.Path(args.file).read_text(encoding="utf-8")
    if args.lean:
        db = read_db(text)
        print(lean_text([(a, a.dvs) for a in assumptions(db)], db)[0], end="")
        return 0
    bad, (n, k) = problems(text)
    other, (m, j) = statement_problems(text)
    for b in bad + other:
        print(f"FAIL {b}")
    print(f"ramified_sound {__version__}: {m} propositions of ✱13, ✱14 and ✱20, as {j} Lean statements, compared with the "
          f"library's: {len(other)} refused")
    print(f"ramified_sound {__version__}: {n} assumptions of {pathlib.Path(args.file).name}, as {k} Lean statements "
          f"(every identification of variables their $d allow): {len(bad)} refused")
    return 1 if bad or other else 0


if __name__ == "__main__":
    sys.exit(main())

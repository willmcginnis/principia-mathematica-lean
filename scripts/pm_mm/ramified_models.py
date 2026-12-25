#!/usr/bin/env python3
"""ramified_models.py: what metamath/pm-ramified.mm does not prove without ✱12·1 or ✱12·11, by finite structures.

    python3 scripts/pm_mm/ramified_models.py [FILE]     check every claim of CLAIMS on FILE (default
                                                        metamath/pm-ramified.mm); exit 1 if one fails

scripts/pm_mm/ramified_compr.py checks its own claims on metamath/pm-ramified-compr.mm with this evaluator.

A Metamath verifier checks proofs; that a statement has no proof is not something it can report, and a search
that finds none shows nothing. A structure shows it if every assumption of the file but the ones left out is
true in it, each rule passing from true to true, and the statement is false. This script evaluates the file's
own `$a |-` statements, read from the file, in finite structures small enough to try every case.

The results are about the file's assumptions, not about PM. The file does not assume that f!(x, z), z fixed, is
a predicative function of x, which PM's text says (pp. 56, 172). With that principle, and ✱10's rules at
functions of two individuals, ✱12·11 gives ✱12·1 for functions of individuals, given an individual, as Lean proves
(PM/IdentLowest.lean): take φ(x, y) = ψx. The
principle (`12.1-at-f` below) is false in the two structures of CLAIMS that refute ✱12·1, and true in the one
that refutes ✱12·11. The file also lacks ✱10·1, ✱10·11 and ✱10·12 at functions of two individuals, but what is
shown here does not rest on that: `P2_RULES`, those three, are evaluated as well, and hold in the four
structures of CLAIMS, so what is shown to have no proof has none when they are added. With the principle and
without the three rules, ✱12·11 does not give ✱12·1: ramified_compr.py shows it for its file, by a structure in
which ✱10·11 at functions of two individuals fails.

A structure (`Structure`) has individuals 0 … n-1, a set of functions of an individual for `p1` to range over
and a set of functions of two individuals for `p2` (truth tables), none of the three empty. In it (`Reading`):
  - a formula is a truth value, a term of ab0, ab00, ab000, ab1 or ab2 a truth function of its arguments, `all`
    the conjunction over the values of its sort, the other signs as their definitions say. In a structure with
    `p2_quantifiers = "fixed"` the two quantifiers over functions of two individuals are read otherwise: (f) as
    false and (∃f) as true, whatever follows. The file has no rule of ✱10 for them, only the definition of (∃f)
    by (f), which this reading keeps; what it shows is about proofs from the file's assumptions, and it is not
    the sense PM gives the quantifiers;
  - `[ A =Df B ]` is true when A and B have the same value, wherever it stands: a judgment is a formula for
    Metamath, so a proof may put one in for a formula variable, and this reading covers such proofs too, and, by
    what comes next, those that put in a `Lowest A`;
  - a formula or function variable of a statement may be given any value whatever, depending on the values of
    the statement's variables except those a `$d` keeps out of it; two variables of one sort with no `$d`
    between them may be the same variable (each identification is tried: ramified_sound.identifications);
  - `Lowest A` (metamath/pm-ramified-compr.mm) is true, in a structure with `lowest = "constant"`, when the
    value of A, for each value of its function variables, does not depend on the individual variables, those
    of the statement and any other that an expression put in for a variable of the statement contains (one
    variable HIDDEN stands for these: two assignments to them that give different values are two values of
    it); in a structure with `lowest = "any"`, always;
  - an assumption holds if, whenever its hypotheses are true for all values of the variables, so is its
    conclusion.

`counterexample` decides that by trying every case: it gives truth values to the variables' entries only as the
evaluation asks for them. What follows for proofs is an induction no program carries out, written out in
docs/PM_RAMIFIED.md. A proof step puts expressions in for the variables of an assumption or of an earlier
theorem. For a variable of ind, p1 or p2 the expression is a variable, since nothing else in the file is of
those sorts (`problems` fails if a syntax statement builds such a term). For the others its values are among
those tried, and may depend on what the `$d` let them depend on. A variable of the expressions that the
statement does not mention only adds a parameter, fixed throughout, and every sort has a value. So every theorem
with a proof from assumptions that hold in the structure is true in it; as a check of the evaluation, `problems`
also evaluates every theorem of the file that rests on such assumptions only and requires it to be true.

Nothing here is about Lean's `PM.QThm`, whose own countermodels are in PM/Models (docs/PM_RAMIFIED.md says how
the two compare). Standard library only.
"""
import argparse
import itertools
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from mmkit import read_db, Parser, MMError, term_builders  # noqa: E402
from pm_ramified import axiom_traces  # noqa: E402
from ramified_sound import APPLY, LAM, TY, assumptions, identifications, may_contain  # noqa: E402

__version__ = "0.3.0"

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DB = ROOT / "metamath" / "pm-ramified.mm"


class Structure:
    def __init__(self, name, n, p1, p2, what, lowest="any", p2_quantifiers="values", p2_rules_false=()):
        self.name, self.what, self.lowest, self.p2_quantifiers = name, what, lowest, p2_quantifiers
        self.p2_rules_false = set(p2_rules_false)                     # the labels of P2_RULES that fail in it
        self.values = {"ind": list(range(n)), "p1": list(p1), "p2": list(p2)}


def tables(n):
    """Every truth table over n arguments."""
    return list(itertools.product((False, True), repeat=n))


def binary(n):
    """Every truth table of two arguments among n individuals."""
    return list(itertools.product(tables(n), repeat=n))


FULL = Structure("full", 2, tables(2), binary(2), "two individuals; every function is a value of p1 or p2")
CONSTANT = Structure("constant", 2, [(False,) * 2, (True,) * 2], binary(2),
                     "two individuals; p1 has the two constant functions, p2 every function")
SEPARATING = Structure("separating", 2, [(True, False), (False, True)], binary(2),
                       "two individuals; p1 has the two functions true of exactly one of them, p2 every function")
NO_12_11 = Structure("no-12.11", 2, tables(2), [((False,) * 2,) * 2, ((True,) * 2,) * 2],
                     "two individuals; p1 has every function, p2 the two constant functions")

HIDDEN = "(hidden)"      # an individual variable of no statement: the evaluator's own

# statements evaluated that are not in the file: label -> statement (its variables' sorts read from the file)
EXTRA = {
    # ✱13·101 at a function with no schematic letter: ψẑ is f!(ẑ, z)
    "13.101-at-f": "|- ( ( x = y ) -> ( ( f!! x z ) -> ( f!! y z ) ) )",
    # some predicative function of x has the values f!(x, z): ✱12·1 at that function. PM's text has it without
    # ✱12·1, f!(x, z) being with z fixed a predicative function of x
    "12.1-at-f": "|- ( ex ( \\ g! . ( all ( \\ x . ( ( g! x ) <-> ( f!! x z ) ) ) ) ) )",
    # ✱13·101 at a predicative function: an instance of ✱10·1 once ✱13·01 is unfolded
    "13.101-predicative": "|- ( ( x = y ) -> ( ( f! x ) -> ( f! y ) ) )",
    "a-formula": "|- p",
}
# ✱10·1, ✱10·11 and ✱10·12 at predicative functions of two individuals, which the file does not assume:
# label -> (hypotheses, `$d` pairs, statement), as `ax-10.1-p1` and the others are at functions of one
P2_RULES = {
    "10.1-p2": ([], [], "|- ( ( all ph'' ) -> ( ph'' y!! ) )"),
    "10.11-p2": (["|- ( ph'' y!! )"], [("y!!", "ph''")], "|- ( all ph'' )"),
    "10.12-p2": ([], [("x!!", "p"), ("x!!", "ph''")],
                 "|- ( ( all ( \\ x!! . ( p \\/ ( ph'' x!! ) ) ) ) -> ( p \\/ ( all ph'' ) ) )"),
}

# (structure, the assumptions that must fail in it, statements that must be false, that must be true); of P2_RULES
# those the structure names in `p2_rules_false` must fail in it, and the others hold
CLAIMS = [
    (FULL, set(), {"a-formula"}, {"q12_1", "q12_11", "q13_101", "13.101-at-f", "12.1-at-f"}),
    (CONSTANT, {"ax-12.1"}, {"q12_1", "q13_101", "13.101-at-f", "12.1-at-f"}, {"q12_11", "13.101-predicative"}),
    (SEPARATING, {"ax-12.1"}, {"q12_1", "12.1-at-f"}, {"q12_11", "q13_101"}),
    (NO_12_11, {"ax-12.11"}, {"q12_11"}, {"q12_1", "q13_101", "12.1-at-f"}),
]


class Need(Exception):
    """The evaluation asks for an entry of a variable that has no value yet."""

    def __init__(self, key):
        self.key = key


BOOL = {"wn": lambda a: not a[0](), "wo": lambda a: a[0]() or a[1](), "wi": lambda a: not a[0]() or a[1](),
        "wa": lambda a: a[0]() and a[1](), "wb": lambda a: a[0]() == a[1](), "wdf": lambda a: a[0]() == a[1]()}


class Reading:
    """A statement's formulas in a structure, at one identification `rep` of its variables."""

    def __init__(self, st, db, variables, dvs, rep):
        self.st, self.db, self.vars, self.dvs, self.rep = st, db, variables, dvs, rep
        self.env = list(dict.fromkeys(rep.values()))
        self.parser = Parser(db, variables)
        self.trees = {}
        self.deps = {v: may_contain(v, rep, dvs) for v, k in variables.items() if k not in TY}

    def envs(self):
        for vals in itertools.product(*(self.st.values[self.vars[v]] for v in self.env)):
            yield dict(zip(self.env, vals))

    def true(self, toks, env, known):
        """The truth value of a statement at `env`; Need if `known` lacks an entry it depends on."""
        k = tuple(toks)
        if k not in self.trees:
            self.trees[k] = self.parser.parse(toks[1:], "wff")
        return self.val(self.trees[k], env, known)

    def lowest(self, t, env, known):
        """`Lowest A` at `env`: with `lowest = "constant"`, A has one value for all values of the individual
        variables, those of p1 and p2 as in `env`."""
        if self.st.lowest == "any":
            return True
        inds = [v for v in self.env if self.vars[v] == "ind"]
        first = None
        for vals in itertools.product(self.st.values["ind"], repeat=len(inds)):
            b = self.val(t, {**env, **dict(zip(inds, vals))}, known)
            if first is None:
                first = b
            elif b != first:
                return False
        return True

    def val(self, t, env, known):
        if t.var is not None:
            if t.var in self.rep:
                return env[self.rep[t.var]]
            key = (t.var, tuple(env[x] for x in self.deps[t.var]))
            sort = t.tc
            if sort == "wff":
                return self.look(key, known)
            return self.curry(key, 3 if sort == "ab000" else 2 if sort == "ab00" else 1, known)
        a = self.db.labels[t.label]
        kid = dict(zip(a.variables(), t.kids))
        kids = [kid[x] for x in a.toks if x in kid]                   # in the order the sign shows them
        if t.label in BOOL:
            return BOOL[t.label]([lambda k=k: self.val(k, env, known) for k in kids])
        if t.label in LAM:
            x, body = self.rep[kids[0].var], kids[1]
            return lambda v: self.val(body, {**env, x: v}, known)
        if t.label in APPLY:
            return self.val(kids[0], env, known)(self.val(kids[1], env, known))
        if t.label == "wlow":
            return self.lowest(kids[0], env, known)
        if t.label == "wapp1":
            f, x = (self.val(k, env, known) for k in kids)
            return f[x]
        if t.label == "wapp2":
            f, x, y = (self.val(k, env, known) for k in kids)
            return f[x][y]
        return self.quantified(t.label, [self.val(k, env, known) for k in kids])

    def same(self, x, y):
        """x = y"""
        return all(not f[x] or f[y] for f in self.st.values["p1"])

    def quantified(self, lab, a):
        ind = self.st.values["ind"]
        if lab == "wident":                                           # ✱13·01
            return self.same(*a)
        if lab in ("wdesc", "wdescex", "wdesc2"):                     # ✱14·01, ✱14·02, ✱14·03
            here = [b for b in ind if all(a[0](x) == self.same(x, b) for x in ind)]
            if lab == "wdesc2":
                return any(a[2](b)(c) for b in here for c in ind if all(a[1](x) == self.same(x, c) for x in ind))
            return any(lab == "wdescex" or a[1](b) for b in here)
        if lab == "wcls":                                             # ✱20·01
            return any(all(f[x] == a[1](x) for x in ind) and a[0](f) for f in self.st.values["p1"])
        if lab == "wmem":                                             # ✱20·02
            return a[1][a[0]]
        sort = "p1" if lab.endswith("-p1") else "p2" if lab.endswith("-p2") else "ind"
        dom = self.st.values[sort]
        base = lab.removesuffix("-p1").removesuffix("-p2")
        if sort == "p2" and self.st.p2_quantifiers == "fixed":
            if base not in ("wall", "wex"):
                raise MMError(f"no reading of {lab} with the quantifiers over p2 fixed")
            return base == "wex"
        if base == "wall":
            return all(a[0](v) for v in dom)
        if base == "wex":
            return any(a[0](v) for v in dom)
        if base == "wfimp":
            return all(not a[0](v) or a[1](v) for v in dom)
        if base == "wfiff":
            return all(a[0](v) == a[1](v) for v in dom)
        if base == "wall2":
            return all(a[0](v)(w) for v in ind for w in ind)
        if base == "wex2":
            return any(a[0](v)(w) for v in ind for w in ind)
        if base == "wall3":
            return all(a[0](u)(v)(w) for u in ind for v in ind for w in ind)
        if base == "wex3":
            return any(a[0](u)(v)(w) for u in ind for v in ind for w in ind)
        if base == "wfimp2":
            return all(not a[0](v)(w) or a[1](v)(w) for v in ind for w in ind)
        if base == "wfiff2":
            return all(a[0](v)(w) == a[1](v)(w) for v in ind for w in ind)
        raise MMError(f"no reading of the syntax axiom {lab}")

    @staticmethod
    def look(key, known):
        if key not in known:
            raise Need(key)
        return known[key]

    def curry(self, key, n, known):
        if n == 0:
            return self.look(key, known)
        return lambda v: self.curry(key + (v,), n - 1, known)


def counterexample(st, db, variables, dvs, hyps, concl):
    """None if the rule from `hyps` to `concl` holds in the structure; else (identification, values of the
    variables, the truth values given to the other variables' entries) that break it."""
    if any("Lowest" in toks for toks in [concl, *hyps]):
        variables = {**variables, HIDDEN: "ind"}
        dvs = dvs | {frozenset((HIDDEN, v)) for v, k in variables.items() if k == "ind" and v != HIDDEN}
    for rep in identifications(variables, dvs):
        r = Reading(st, db, variables, dvs, rep)
        envs = list(r.envs())
        for env in envs:
            todo = [{}]
            while todo:
                known = todo.pop()
                need, dead = None, False
                # every condition is looked at before an entry is given a value, so that a branch in which one
                # already fails is left at once
                for toks, e, want in [(concl, env, False)] + [(h, e, True) for h in hyps for e in envs]:
                    try:
                        if r.true(toks, e, known) != want:
                            dead = True
                            break
                    except Need as n:
                        need = need or n
                        if toks is concl:                     # first a false conclusion, then its hypotheses
                            break
                if dead:
                    continue
                if need is None:
                    return rep, env, known
                todo += [{**known, need.key: b} for b in (True, False)]
    return None


def rule(a):
    return a.variables(), a.dvs, [m[2] for m in a.essentials], a.toks


def extra_rule(db, hyps, dvs, stmt):
    """A rule that is not in the file, as `rule` gives one that is."""
    toks, hs = stmt.split(), [h.split() for h in hyps]
    return ({v: db.vartype[v] for v in dict.fromkeys(x for t in hs + [toks] for x in t) if v in db.vartype},
            {frozenset(d) for d in dvs}, hs, toks)


def problems(text, claims=None, p2_rules=None, extra=()):
    """(messages, lines): every way the claims fail on the database `text`, and what was found. `extra`: more
    statements that are not in the file, label -> (statement, its `$d` pairs)."""
    more = {**{lab: (s, ()) for lab, s in EXTRA.items()}, **dict(extra)}
    db = read_db(text)
    if term_builders(db, TY):                        # the induction of the docstring would not hold
        return term_builders(db, TY), []
    p2_rules = P2_RULES if p2_rules is None else p2_rules
    trace = axiom_traces(text, db)
    out, found = [], []
    for st, fails, false, true in CLAIMS if claims is None else claims:
        bad = {a.label for a in assumptions(db) if counterexample(st, db, *rule(a))}
        if bad != fails:
            out.append(f"{st.name}: the assumptions that fail are {sorted(bad)}, not {sorted(fails)}")
        for lab in sorted(false | true):
            if lab in more:
                r = extra_rule(db, [], more[lab][1], more[lab][0])
            elif lab in db.labels:
                r = rule(db.labels[lab])
            else:
                out.append(f"{st.name}: {lab} is not in the file")
                continue
            if (counterexample(st, db, *r) is None) != (lab in true):
                out.append(f"{st.name}: {lab} is {'false' if lab in true else 'true'} in it")
        p2_false = {lab for lab, (hyps, dvs, stmt) in p2_rules.items()
                    if counterexample(st, db, *extra_rule(db, hyps, dvs, stmt))}
        out += [f"{st.name}: {lab}, which the file does not assume, is {'false' if lab in p2_false else 'true'} in it"
                for lab in p2_rules if (lab in p2_false) != (lab in st.p2_rules_false)]
        rests = [lab for lab in trace if not trace[lab] & bad]
        wrong = [lab for lab in rests if counterexample(st, db, *rule(db.labels[lab]))]
        if wrong:
            out.append(f"{st.name}: theorems resting only on assumptions that hold, and false: {wrong}")
        found.append(f"{st.name} ({st.what}): of {len(assumptions(db))} assumptions, false {sorted(bad) or 'none'}; "
                     f"false statements {sorted(false)}; true {sorted(true)}; the {len(rests)} theorems that rest "
                     f"on the others all true; of {', '.join(p2_rules)}, false {sorted(p2_false) or 'none'}")
    return out, found


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("file", nargs="?", default=str(DB))
    args = ap.parse_args(argv)
    out, found = problems(pathlib.Path(args.file).read_text(encoding="utf-8"))
    for line in found:
        print(line)
    for b in out:
        print(f"FAIL {b}")
    print(f"ramified_models {__version__}: {len(CLAIMS)} structures, {len(out)} problem(s)")
    return 1 if out else 0


if __name__ == "__main__":
    sys.exit(main())

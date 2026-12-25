#!/usr/bin/env python3
r"""ramified_compr.py: metamath/pm-ramified-compr.mm, the file pm-ramified.mm without the axiom of reducibility
(✱12·1, ✱12·11) and with comprehension at the lowest order, and what it does and does not prove of ✱13·101.

    python3 scripts/pm_mm/ramified_compr.py             write metamath/pm-ramified-compr.mm (after the checks)
    python3 scripts/pm_mm/ramified_compr.py --check     exit 1 unless the file is what this script writes, byte
                                                        for byte, and passes every check below
    python3 scripts/pm_mm/ramified_compr.py models      evaluate the file in the structures of CLAIMS only
    python3 scripts/pm_mm/ramified_compr.py plant KIND --out F   a copy with one planted fault, for the tests

It takes one of three readings of "without reducibility", a choice still open (docs/PM_RAMIFIED.md, "Design choices
that are open").

The principle is a part of what PM says on p. 55: "If our function contains no first-order function as apparent
variable, we shall obtain a predicative function of x if we assign a value to φ!ẑ." The file has it for φ!x and its
like, not for f!(φ!ẑ, x) with f a variable. PM never states it as a proposition. Part 7 states
it for the file's finite syntax: `|- Lowest A` says that the formula A is built from f!x and f!(x, y), f a variable
for a predicative function of individuals, by ∼, ∨ and quantifiers over individuals (clauses `lo-…`); a letter
for a function or proposition whose order is not given (p. 173) has no clause, nor has a quantifier over
predicative functions. `cmp-1` and `cmp-2` say that such a formula, as a function of one or of two individuals,
is formally equivalent to a predicative function.

What the file proves of ✱13·101 extends Russell's argument for one quantifier over first-order functions
(Introduction to the second edition, 1925, Vol. I, pp. xxxvii–xxxviii). What it does not prove is about the letter
ψ, to which no clause of Part 7 applies; at each formula built from predicative functions of individuals as
docs/PM_RAMIFIED.md says, of order 1 or 2, ✱13·101 holds, by theorems proved here and an induction in words there.

With ✱12·11 added to the file, ✱12·1 and ✱13·101 still have no proof (the structure FIXED), because the file has
none of ✱10's rules at predicative functions of two individuals. In Lean, whose systems have those rules at every
type, with comprehension in either p. 55 style and an individual given, if every instance of ✱12·11 for functions of
individuals is a theorem, so is every instance of ✱12·1 for them (PM/IdentLowest.lean).

Part 8, the theorems: nine are written from their Lean proof terms, as Part 6 is, from PM/IdentLowest.lean and what
it cites; they do not use comprehension. `bt-both` is beta into f!(x, x), derived from the judgment
rules of Part 4, which have no single rule for it. The others (GLUE) put Part 7 in; their proofs are given here
as citations and have no Lean counterpart in this file's syntax. What GLUE and `bt-both` state is compared with a
table kept by hand in tests/test_pm_ramified_compr.py.

Part 9, by scripts/pm_mm/ramified_star13_20.py: definitions of ✱14 and ✱20, and the propositions of ✱13, ✱14 and ✱20 that
have a proof here. The structures of CLAIMS show that the others of pm-ramified.mm's Part 7 have none.

The checks (`problems`), each a reason to exit 1:
  1. Up to Part 7 the file is pm-ramified.mm without ✱12·1, ✱12·11 and the theorems that rest on them
     (pm_ramified.without_reducibility), but for the header.
  2. The assumptions after that, up to Part 9, are those of ASSUMED, and none of them mentions the sign of identity or a letter
     for a function whose order is not given (LETTERS).
  3. Each theorem of Part 8 written from Lean is the statement Lean prints, token for token, with its variables
     and `$d` (`against_lean`), and its proof uses no assumption of Part 7. The proofs of GLUE use some, and
     `bt-both` none. The proof of each theorem of Part 6, and of each of Part 8 written from Lean, decoded, applies
     the rules, theorems and hypotheses its Lean proof applies, each to the proofs of the same premises
     (pm_ramified.citation_problems), the Lean proofs being read again for this file.
  4. Each statement that builds a formula or a term is the one data/pm_mm_ramified_syntax.txt lists by hand, with
     no `$e` hypothesis and no `$d`, and none builds a term of an atomic sort (pm_ramified.syntax_problems,
     mmkit.term_builders). No proof puts a judgment, or a `Lowest A`, in for a formula variable.
  5. Part 9 has the definitions and theorems ramified_star13_20.py lists, with the statements written there.
  6. The claims of CLAIMS hold in the finite structures (scripts/pm_mm/ramified_models.py).
What a proof uses is read from the steps it takes, not from the labels it lists (pm_ramified.cited).
scripts/pm_mm/ramified_sound.py on the file has Lean prove its assumptions, those of Part 7 included. That a proof
is right is for the verifiers (tests/test_pm_ramified_compr.py).
"""
import argparse
import hashlib
import json
import os
import pathlib
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from mmkit import read_db, tokenize, proofs, term_builders, Step, Hyp, MMError  # noqa: E402
import pm_ramified  # noqa: E402
import ramified_models  # noqa: E402
import ramified_star13_20 as star  # noqa: E402
import ramified_writer  # noqa: E402

__version__ = "0.3.0"

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
BASE = ROOT / "metamath" / "pm-ramified.mm"
OUT = ROOT / "metamath" / "pm-ramified-compr.mm"
LEAN_MODULE = "PM.IdentLowest"
MARK7, MARK8, MARK9 = pm_ramified.MARK7, "$( ==== Part 8", "$( ==== Part 9"

# what the reader reads, at individuals, to which it adds what their proofs cite: the theorems of Part 8 written from
# Lean, and the roots of pm-ramified.mm that are in this file, so that the proofs of Part 6 are compared too
PART8_ROOTS = ["PM.ident_imp_of_rep", "PM.impIff_neg", "PM.impIff_or", "PM.impIff_all",
               "PM.ident_left_congr", "PM.q13_15"]
ROOTS = PART8_ROOTS + ["PM." + r for r in pm_ramified.roots() if r not in ("q12_1", "q12_11", "q13_101")]

ASSUMED = ["wlow", "lo-app1", "lo-app2", "lo-neg", "lo-or", "lo-all", "lo-conv", "cmp-1", "cmp-2"]
LETTERS = {"ab0", "ab00", "ab000", "ab1", "ab2"}         # sorts of letters for functions of any order

PART7 = r"""
$( ---- `Lowest A`: A is of the lowest order. It is built from f!x and f!(x, y), with f a variable for a
   predicative function of individuals, by the clauses below: PM, p. 54, "they involve no variables except
   individuals" (first-order functions), and p. 55, "If our function contains no first-order function as
   apparent variable, we shall obtain a predicative function of x if we assign a value to phi!z". There is no
   clause for a letter p, ph, ... whose order is not given (p. 173), none for a quantifier over predicative
   functions, and none for f!(ph!z, x) with f a variable: the file has no variable for such an f. lo-all is the
   clause that the reading of a predicative function as a matrix (p. 172: no apparent variable) leaves out.
   `Lowest A` is a wff, as [ A =Df B ] is, because mmj2 takes any typecode but |- for one that builds
   expressions, whose statements may have no $e hypotheses. It is no formula of PM. No proof below puts one in for a
   wff variable (scripts/pm_mm/ramified_compr.py checks it); docs/PM_RAMIFIED.md argues that proofs that did would
   prove no further formula without `Lowest` from hypotheses without `Lowest`. $)
$c Lowest $.
wlow $a wff Lowest p $.
lo-app1 $a |- Lowest ( f! x ) $.
lo-app2 $a |- Lowest ( f!! x y ) $.
${ lo-neg.1 $e |- Lowest p $. lo-neg $a |- Lowest -. p $. $}
${ lo-or.1 $e |- Lowest p $. lo-or.2 $e |- Lowest q $. lo-or $a |- Lowest ( p \/ q ) $. $}
${ lo-all.1 $e |- Lowest p $. lo-all $a |- Lowest ( all ( \ x . p ) ) $. $}
$( The defined signs, and an abstraction applied to a variable: the same formula as one of the lowest order. $)
${ lo-conv.1 $e |- Lowest p $. lo-conv.2 $e |- [ p =Df q ] $. lo-conv $a |- Lowest q $. $}

$( ---- Comprehension at the lowest order: a formula of the lowest order, as a function of x (of x and y), is
   formally equivalent to a predicative function. Not a proposition of PM. The form is that of *12.1 and
   *12.11, with a formula of the lowest order in place of a function of any order. $)
${ $d f! p $. cmp-1.1 $e |- Lowest p $.
  cmp-1 $a |- ( ex ( \ f! . ( fiff ( \ x . p ) ( \ x . ( f! x ) ) ) ) ) $. $}
${ $d f!! p $. $d x y $. cmp-2.1 $e |- Lowest p $.
  cmp-2 $a |- ( ex ( \ f!! . ( all ( \ x . ( all ( \ y . ( p <-> ( f!! x y ) ) ) ) ) ) ) ) $. $}
"""

# statements that are not in the file: label -> (statement, its `$d` pairs)
NOT_IN_FILE = {
    "12.1": ("|- ( ex ( \\ f! . ( fiff ph ( \\ x . ( f! x ) ) ) ) )", [("f!", "ph")]),
    "12.11": ("|- ( ex ( \\ f!! . ( all ( \\ x . ( all ( \\ y . ( ( ( ph2 x ) y ) <-> ( f!! x y ) ) ) ) ) ) ) )",
              [("f!!", "ph2"), ("x", "y"), ("x", "ph2"), ("y", "ph2")]),
    "13.101": (star.Q13_101, []),
}
# the propositions of ✱13, ✱14 and ✱20 that Part 9 does not prove, as pm-ramified.mm states them
NOT_IN_FILE |= star.not_proved(BASE)

ONLY_CONSTANT = ramified_models.Structure(
    "only-constant", 2, [(False,) * 2, (True,) * 2], [((False,) * 2,) * 2, ((True,) * 2,) * 2],
    "two individuals; p1 and p2 have the constant functions only", lowest="constant")

# the same with (f) read as false and (∃f) as true, f a predicative function of two individuals: ✱12·11 is true in it
FIXED = ramified_models.Structure(
    "only-constant-fixed-p2", 2, ONLY_CONSTANT.values["p1"], ONLY_CONSTANT.values["p2"],
    "the same, with (f) read as false and (∃f) as true for f of two individuals", lowest="constant",
    p2_quantifiers="fixed", p2_rules_false={"10.11-p2"})

AT_F = {"13.101-at-f", "12.1-at-f", "13.101-predicative"}
CLAIMS = [
    (ramified_models.FULL, set(), {"a-formula"}, {"12.1", "12.11", "13.101", *star.BY_REDUCIBILITY}),
    (ONLY_CONSTANT, set(), {"12.1", "12.11", "13.101", *star.BY_REDUCIBILITY}, AT_F),
    (FIXED, set(), {"12.1", "13.101", *star.BY_REDUCIBILITY}, {"12.11"} | AT_F),
]

# assumptions the file does not make, true in ONLY_CONSTANT and in FIXED: a quantifier over predicative functions admitted in a
# formula of the lowest order. ✱10·1, ✱10·11 and ✱10·12 at predicative functions of two individuals, which the
# file does not make either, are ramified_models.P2_RULES, evaluated in every structure; ✱10·11 fails in FIXED
STRONGER = r"""
${ x-lo-all-p1.1 $e |- Lowest p $. x-lo-all-p1 $a |- Lowest ( all ( \ x! . p ) ) $. $}
${ x-lo-all-p2.1 $e |- Lowest p $. x-lo-all-p2 $a |- Lowest ( all ( \ x!! . p ) ) $. $}
"""


# ------------------------------------------------------------------------------------------------
# Part 8: the theorems whose proofs use Part 7
# ------------------------------------------------------------------------------------------------
def at(body, v):
    """The function of w with the values `body`, at v."""
    return f"( ( \\ w . {body} ) {v} )"


def rep(low, body):
    """cmp-1 at the function of w with the values `body`, `low` a proof of |- Lowest body."""
    return Step("cmp-1", [low], x="w", p=body)


def imp(low, body):
    """x = y . ⊃ . body(x) ⊃ body(y)."""
    return Step("c13.101", [low], p=body, x="x", y="y", w="w")


def iff(low, body):
    return Step("c13.12", [low], p=body, x="x", y="y", w="w")


def lo2(a, b):
    return Step("lo-app2", x=a, y=b, **{"f!!": "f!!"})


LO1 = Step("lo-app1", x="w", **{"f!": "ph!"})

def negated(step):
    """x = y . ⊃ . ∼p(x) ⊃ ∼p(y), with p(x) the function of w applied to x, from `step`, where the function is
    that of w with the values ∼p. The writer's own judgment steps would need p not to contain w."""
    j = Step("cv-imp", [Step("cv-refl", p="( x = y )"),
                        Step("cv-imp", [Step("cv-bneg0", p="p", x="w", y=v) for v in ("x", "y")])])
    return Step("cv-mp", [step, j])


def beta_both(f, x, y):
    """[ ( ( \\ x . f!(x, x) ) y ) =Df f!(y, y) ]: f!(x, x) is T(x)(x), for T the function of u whose value is the
    function of v with the values f!(u, v); cv-bap2b puts y in for both x at once, and T(y)(y) is f!(y, y)."""
    T = f"( \\ u . ( \\ v . ( {f} u v ) ) )"

    def at_both(w):
        """[ T(w)(w) =Df f!(w, w) ]"""
        first = Step("cv-red0", [Step("cv-bapp2a", x="u", y=w, z="v", **{"f!!": f})], x="v", y=w)
        return Step("cv-trans", [Step("cv-trans", [Step("cv-bl2", x="u", y="v", z=w, w=w, p=f"( {f} u v )"), first]),
                                 Step("cv-bapp2b", x="v", y=w, z=w, **{"f!!": f})])
    inside = Step("cv-red0", [Step("cv-sym", [at_both(x)])], x=x, y=y)
    return Step("cv-trans", [Step("cv-trans", [inside, Step("cv-bap2b", ph2=T, x=x, z=y)]), at_both(y)])


def same(p):
    """x = y . ⊃ . p ≡ p, for p without x and y."""
    return Step("ax-mp", [Step("t4_2", p=p), Step("t2_02", p="( x = y )", q=f"( {p} <-> {p} )")])


def under(quantifier, v, other, body, step):
    """x = y . ⊃ : (v) . body(x) . ≡ . (v) . body(y), from `step`, x = y . ⊃ . body(x) ≡ body(y) for the variable v:
    the function quantified is written with `other` bound, since `quantifier` has a `$d` between it and v."""
    ph, ps, z = ("ph", "ps", "z") if quantifier == "impIff_all" else ("ph'", "ps'", "z!")
    return Step(quantifier, [step], e="( x = y )", **{ph: f"( \\ {other} . {body('x', other)} )",
                                                    ps: f"( \\ {other} . {body('y', other)} )", z: v})


def symm():
    """x = y . ⊃ . y = x from c13.12-ident at z = x, ✱13·15 and Comm (✱2·04)."""
    xy, xx, yx = "( x = y )", "( x = x )", "( y = x )"
    h = Step("qsyl", [Step("c13.12-ident", x="x", y="y", z="x"),
                      Step("t3_26", p=f"( {xx} -> {yx} )", q=f"( {yx} -> {xx} )")],
             a=xy, b=f"( {xx} <-> {yx} )", c=f"( {xx} -> {yx} )")
    h = Step("ax-mp", [h, Step("t2_04", p=xy, q=xx, r=yx)])
    return Step("ax-mp", [Step("q13_15", x="x"), h], p=xx, q=f"( {xy} -> {yx} )")


def one_bound(x, v):
    return f"( ( f!! {x} {v} ) \\/ ( f!! {v} {v} ) )"


def two_quantifiers(x, v):
    return f"( ( {v} {x} ) \\/ ( f!! {x} {x} ) )"


BETA = ("bt-both", [], "|- [ ( ( \\ x . ( f!! x x ) ) y ) =Df ( f!! y y ) ]", beta_both("f!!", "x", "y"),
        "beta into f!(x, x), derived; Part 4 has a rule for x in one place only")

# (label, hypotheses, statement, proof, comment); w is the variable the function is a function of
GLUE = [
    ("c13.101", ["|- Lowest p"], f"|- ( ( x = y ) -> ( {at('p', 'x')} -> {at('p', 'y')} ) )",
     Step("ident_imp_of_rep", [rep(Hyp("c13.101.1"), "p")], ps="( \\ w . p )", x="x", y="y"),
     "*13.101 for a function of the lowest order, by cmp-1 in place of *12.1"),
    ("c13.12", ["|- Lowest p"], f"|- ( ( x = y ) -> ( {at('p', 'x')} <-> {at('p', 'y')} ) )",
     Step("qcomp", [imp(Hyp("c13.12.1"), "p"),
                    Step("qsyl", [negated(imp(Step("lo-neg", [Hyp("c13.12.1")]), "-. p")),
                                  Step("t2_17", p=at("p", "y"), q=at("p", "x"))],
                         a="( x = y )", b=f"( -. {at('p', 'x')} -> -. {at('p', 'y')} )",
                         c=f"( {at('p', 'y')} -> {at('p', 'x')} )")]),
     "*13.12 for a function of the lowest order: c13.101 at it and at its negation, the second transposed"),
    ("c13.101-left", [], "|- ( ( x = y ) -> ( ( f!! x z ) -> ( f!! y z ) ) )", imp(lo2("w", "z"), "( f!! w z )"),
     "*13.101 at f!(w, z) as a function of w; pm-ramified.mm does not prove it without *12.1"),
    ("c13.101-right", [], "|- ( ( x = y ) -> ( ( f!! z x ) -> ( f!! z y ) ) )", imp(lo2("z", "w"), "( f!! z w )"),
     "*13.101 at f!(z, w) as a function of w"),
    ("c13.101-both", [], "|- ( ( x = y ) -> ( ( f!! x x ) -> ( f!! y y ) ) )", imp(lo2("w", "w"), "( f!! w w )"),
     "*13.101 at f!(w, w) as a function of w (beta by bt-both)"),
    ("c13.101-all", [], "|- ( ( x = y ) -> ( ( all ( \\ z . ( f!! x z ) ) ) -> ( all ( \\ z . ( f!! y z ) ) ) ) )",
     imp(Step("lo-all", [lo2("w", "z")], x="z"), "( all ( \\ z . ( f!! w z ) ) )"),
     "*13.101 at (z).f!(w, z) as a function of w, first-order (p. 54) and not a matrix: uses lo-all"),
    ("c13.12-all", [], f"|- ( ( x = y ) -> ( ( all ( \\ z . {one_bound('x', 'z')} ) ) <-> "
                       f"( all ( \\ z . {one_bound('y', 'z')} ) ) ) )",
     under("impIff_all", "z", "u", one_bound, Step("impIff_or", [iff(lo2("w", "z"), "( f!! w z )"), same("( f!! z z )")])),
     "*13.12 at (z).f!(w, z) v f!(z, z) as a function of w, by the step for a quantifier, impIff_all, not lo-all; "
     "beta into f!(z, z) by bt-both"),
    ("c13.12-all-p1", [], f"|- ( ( x = y ) -> ( ( all ( \\ g! . {two_quantifiers('x', 'g!')} ) ) <-> "
                          f"( all ( \\ g! . {two_quantifiers('y', 'g!')} ) ) ) )",
     under("impIff_all-p1", "g!", "f!", two_quantifiers,
           Step("impIff_or", [iff(Step("lo-app1", x="w", **{"f!": "g!"}), "( g! w )"), iff(lo2("w", "w"), "( f!! w w )")])),
     "*13.12 at (g).g!w v f!(w, w) as a function of w, of the second order"),
    ("c13.12-ident", [], "|- ( ( x = y ) -> ( ( x = z ) <-> ( y = z ) ) )",
     Step("ident_left_congr", [iff(LO1, "( ph! w )")], x="x", y="y", z="z", **{"ph!": "ph!"}),
     "*13.12 at w = z as a function of w, which is of the second order: (phi).phi!w -> phi!z"),
    ("c13.16", [], "|- ( ( x = y ) -> ( y = x ) )", symm(),
     "half of *13.16, by *13.15 and c13.12-ident"),
]


def glue_block(text, label, hyps, stmt, step, comment):
    """The text of one theorem of GLUE, its proof built as the writer builds those of Part 6."""
    hs = [(f"{label}.{i + 1}", h) for i, h in enumerate(hyps)]
    trial = ["${"] + [f"  {hl} $e {h} $." for hl, h in hs] + [f"  {label} $p {stmt} $= ? $.", "$}"]
    db = read_db(text + "\n".join(trial) + "\n")
    used = {t for t in " ".join([stmt] + hyps).split() if t in db.vartype}
    taken = used | {"w"}

    def name(node):
        """A new variable for each bound variable of a cited statement that the citation does not name."""
        if isinstance(node, Step):
            for m in db.labels[node.label].mand:
                if m[0] == "f" and m[2] in ramified_writer.POOL and m[3] not in node.subst:
                    v = next(v for v in ramified_writer.POOL[m[2]] if v not in taken)
                    taken.add(v)
                    node.subst[m[3]] = [v]
            for h in node.hyps:
                name(h)
    name(step)
    eng = ramified_writer.Eng(db, avoid=taken, reserved=set(used))
    b = ramified_writer.CBuilder(db, {hl: h.split() for hl, h in hs}, eng)
    rpn, concl = b.build(step)
    if concl != stmt.split():
        j = eng.conv(eng.parse(concl[1:]), eng.parse(stmt.split()[1:]))
        rpn, concl = b.build(Step("cv-mp", [ramified_writer.Built(rpn, concl), j.step]))
    if concl != stmt.split() or b.bad:
        raise MMError(f"{label}: proves {' '.join(concl)}; $d of a variable with itself: {b.bad}")
    out = [f"$( {label}: {comment}. $)", "${"] + [f"  $d {' '.join(p)} $." for p in sorted(map(sorted, b.dv))]
    out += [f"  {hl} $e {h} $." for hl, h in hs]
    mandatory = [m[1] for m in db.labels[label].mand]
    out.append(f"  {label} $p {stmt} $=\n" + ramified_writer.compressed_text(rpn, db, mandatory) + " $.\n$}")
    return "\n".join(out) + "\n"


# ------------------------------------------------------------------------------------------------
# the file
# ------------------------------------------------------------------------------------------------
def header(base):
    digest = hashlib.sha256(base.encode("utf-8")).hexdigest()
    return f"""$( pm-ramified-compr.mm: metamath/pm-ramified.mm (Principia Mathematica *9-*14, with nine propositions of
   *20, Vol. I, 1910, by *10's alternative method) WITHOUT the axiom of reducibility and WITH comprehension at the lowest order, written
   by scripts/pm_mm/ramified_compr.py {__version__}. Do not edit: regenerate. It takes one of three
   readings of "without reducibility", a choice still open (docs/PM_RAMIFIED.md, "Design choices that are open").

   Parts 1 to 6 are those of pm-ramified.mm, sha256
   {digest},
   without *12.1, *12.11 and the theorems that rest on them (*12.1, *12.11, *13.101). Part 7: which formulas
   are of the lowest order, and comprehension for them, which PM never states as a proposition. Part 8: what
   follows of *13.101 and *13.12: this extends Russell's argument for one quantifier over first-order functions,
   Introduction to the second edition (1925), Vol. I, pp. xxxvii-xxxviii. Part 9: definitions of *14 and *20, and those
   of the 45 propositions of Part 7 of pm-ramified.mm that have a proof here, 28 with *13.15 of Part 8. The other 17
   have none, by the structure named next, and this too is about their letters.

   *13.101 for a letter ps whose order is not given has no proof in this file: scripts/pm_mm/ramified_compr.py
   evaluates every assumption in a structure of two individuals in which they are true and it is false. The
   result is about the letter, to which no clause of Part 7 applies: docs/PM_RAMIFIED.md says how far it goes. $)
"""


def base_text():
    return BASE.read_bytes().decode("utf-8")


def parts_1_to_6(base):
    """pm-ramified.mm from Part 1 to Part 6, without the axiom of reducibility and what rests on it."""
    cut = pm_ramified.without_reducibility(base[:base.index(MARK7)].rstrip("\n") + "\n")
    return pm_ramified._replace_once(cut[cut.index(pm_ramified.MARK[1]):],
                                     "at two types, *12.1, *12.11, and the", "at two types, and the")


def build_text(base, reader, thms):
    """The file: Parts 1 to 6, Part 7, and Part 8 from the reader's trees and Lean's statements, then GLUE."""
    text = header(base) + parts_1_to_6(base).rstrip("\n") + "\n"
    have = {lab for lab in read_db(text).order}
    text += f"\n{MARK7}. Not from PM's text: comprehension at the lowest order. $)\n{PART7}"
    text += (f"\n{MARK8}. Theorems. First those written from their Lean proof terms (PM/IdentLowest.lean and what "
             f"it cites, by scripts/pm_mm/ramified_writer.py): none uses Part 7. Then bt-both, a judgment lemma "
             f"derived from Part 4, and the theorems that use Part 7. $)\n")
    known = {}
    for t in ramified_writer.order(reader["theorems"]):
        lab = t["label"]
        if lab not in have:
            if "fail" in thms[lab]:
                raise MMError(f"{lab}: Lean does not print its statement: {thms[lab]['fail']}")
            block, _ = ramified_writer.write_theorem(text, t, known, thms[lab]["dv"], cross_sorts=True)
            text += "\n" + f"$( {lab}: Lean {t['name']} at {', '.join(t['types']) or 'formulas only'}. $)\n" + block
        known[lab] = t
    for g in [BETA] + GLUE:
        text += "\n" + glue_block(text, *g)
    return star.part(text, MARK9, False, {num: r["page"] for num, r in pm_ramified.vol1().items()})


def lean_side(module=LEAN_MODULE):
    """(the reader's trees of ROOTS and their closure, Lean's statement of each by label): the two Lean programs of
    the export of pm-ramified.mm, importing PM.IdentLowest too."""
    b = subprocess.run(["lake", "build", module], cwd=ROOT, capture_output=True, text=True)
    if b.returncode != 0:
        raise SystemExit(f"lake build {module} failed:\n{b.stdout[-3000:]}{b.stderr[-3000:]}")
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)

        def lean(script, **env):
            src = pm_ramified._replace_once((ROOT / script).read_text(encoding="utf-8"), "\nimport PM.Star13\n",
                                            f"\nimport {module}\n")
            f = d / pathlib.Path(script).name
            f.write_text(src, encoding="utf-8")
            p = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True,
                               env=dict(os.environ, **env))
            if p.returncode != 0:
                raise SystemExit(f"{script} failed:\n{p.stdout[-3000:]}{p.stderr[-3000:]}")
            return p.stdout
        (d / "roots.txt").write_text("".join(r + "\n" for r in ROOTS), encoding="utf-8")
        lean(pm_ramified.READER_SCRIPT, PM_MM_RAMIFIED_ROOTS=str(d / "roots.txt"), PM_MM_RAMIFIED_OUT=str(d / "t.json"))
        reader = json.loads((d / "t.json").read_text(encoding="utf-8"))
        (d / "thms.txt").write_text("".join(t["label"] + "\n" for t in reader["theorems"]), encoding="utf-8")
        out = lean(pm_ramified.LEAN_SCRIPT, PM_MM_RAMIFIED_THMS=str(d / "thms.txt"))
    return reader, pm_ramified.parse_lean(out)[2]


# ------------------------------------------------------------------------------------------------
# the checks
# ------------------------------------------------------------------------------------------------
def problems(text, base, reader, thms):
    """Every reason the database `text` fails checks 1 to 5 of the module docstring; [] if none."""
    out = []
    if any(m not in text for m in (MARK7, MARK8, MARK9)):
        return ["the file has no Part 7, Part 8 and Part 9 markers"]
    old = read_db(parts_1_to_6(base))
    if tokenize(text[:text.index(MARK7)]) != tokenize(parts_1_to_6(base)):
        out.append("Parts 1 to 6 are not pm-ramified.mm without the axiom of reducibility")
    db = read_db(text)
    before = read_db(text[:text.index(MARK9)]).labels
    part9, want = [lab for lab in db.order if lab not in before], star.SYNTAX + star.JUDGMENTS + star.labels(False)
    if part9 != want:
        out.append(f"Part 9 is not what ramified_star13_20.py lists: {sorted(set(part9) ^ set(want)) or 'another order'}")
    out += star.problems(db, False)
    new = [db.labels[lab] for lab in db.order if lab not in old.labels and lab not in part9]
    assumed = [a for a in new if a.kind == "$a"]
    if [a.label for a in assumed] != ASSUMED:
        out.append(f"the assumptions after Part 6 are {[a.label for a in assumed]}, not {ASSUMED}")
    for a in assumed:
        if a.toks[0] != "|-" and a.label != "wlow":
            out.append(f"{a.label}: builds a term")
        if any("=" in m for m in [a.toks] + [h[2] for h in a.essentials]):
            out.append(f"{a.label}: mentions the sign of identity =")
        if LETTERS & set(a.variables().values()):
            out.append(f"{a.label}: mentions a letter for a function whose order is not given")
    out += pm_ramified.syntax_problems(db, OUT.name) + term_builders(db, pm_ramified.ATOMIC)
    try:
        decoded = proofs(text, db)
    except MMError as e:
        return out + [f"a proof does not decode: {e}"]
    trace, cites = pm_ramified.axiom_traces(text, db), pm_ramified.cited(text, db)
    out += pm_ramified.citation_problems(db, decoded, reader["theorems"])
    read, glue = {t["label"] for t in reader["theorems"]}, {g[0] for g in GLUE}
    out += [f"{lab}: a theorem of Part 6 the reader does not read"
            for lab in pm_ramified.part6_labels(text[:text.index(MARK7)]) if lab not in read]
    for a in (a for a in new if a.kind == "$p"):
        lab, uses = a.label, sorted(trace[a.label] & set(ASSUMED))
        if lab in glue:
            if not uses:
                out.append(f"{lab}: its proof uses no assumption of Part 7")
            continue
        if uses:
            out.append(f"{lab}: its proof uses {uses}")
        if lab == BETA[0]:
            if " ".join(a.toks) != BETA[2]:
                out.append(f"{lab}: it is not the judgment lemma of BETA")
            continue
        out += against_lean(a, thms.get(lab))
        if lab not in read:
            out.append(f"{lab}: a theorem the reader does not read")
    for lab in (glue | {BETA[0]}) - {a.label for a in new}:
        out.append(f"{lab}: not in the file")
    for lab, labs in cites.items():
        if "wdf" in labs:
            out.append(f"{lab}: its proof puts a judgment in for a formula variable (it builds one with wdf)")
        if "wlow" in labs:
            out.append(f"{lab}: its proof puts `Lowest A` in for a formula variable (it builds one with wlow)")
    return out


def against_lean(a, e):
    """The differences between a theorem of the file and the statement Lean prints for it; a `$d` between
    variables of different atomic sorts, which Lean's binders do not give, excludes nothing and is left out."""
    if e is None or "fail" in e:
        return [f"{a.label}: a theorem whose statement Lean does not print"]
    said = " ".join(["|-"] + e["hyps"] + [e["stmt"]]).split()
    mine = {"hypotheses": [" ".join(m[2]) for m in a.essentials], "statement": " ".join(a.toks),
            "variables": a.variables(), "system flags": [],
            "$d": sorted(sorted(p) for p in a.dvs if not ramified_writer.cross_sort(p, a.variables()))}
    lean = {"hypotheses": e["hyps"], "statement": e["stmt"], "variables": {t: k for t, k in e["vars"].items() if t in said},
            "$d": sorted(sorted(p) for p in e["dv"]), "system flags": e["system"]}
    return [f"{a.label}: {k} {mine[k]} not Lean's {lean[k]}" for k in mine if mine[k] != lean[k]]


def model_problems(text):
    """(messages, lines) for check 6: the claims on the file, and on the file with STRONGER added, whose
    assumptions are all true in ONLY_CONSTANT and in FIXED too."""
    out, found = ramified_models.problems(text, CLAIMS, extra=NOT_IN_FILE)
    out2, _ = ramified_models.problems(text + STRONGER, [(ONLY_CONSTANT, set(), {"13.101"}, set()),
                                                            (FIXED, set(), {"13.101"}, {"12.11"})], extra=NOT_IN_FILE)
    return out + [f"with STRONGER: {b}" for b in out2], found


# ------------------------------------------------------------------------------------------------
# planted copies (tests/test_pm_ramified_compr.py)
# ------------------------------------------------------------------------------------------------
def plant(kind, text):
    one = pm_ramified._replace_once
    if kind == "letter":                # a letter for a function of any order admitted
        return one(text, "lo-app1 $a |- Lowest ( f! x ) $.",
                   "lo-app1 $a |- Lowest ( f! x ) $.\nlo-bad $a |- Lowest ( ph x ) $.")
    if kind == "predicative-quantifier":
        return one(text, "$( The defined signs, and", "${ lo-bad.1 $e |- Lowest p $. lo-bad $a |- Lowest ( all ( \\ x! . p ) ) $. $}\n"
                   "$( The defined signs, and")
    if kind == "cmp-dv-off":            # comprehension at a formula that contains the bound f!
        return one(text, "${ $d f! p $. cmp-1.1 $e", "${ cmp-1.1 $e")
    if kind == "wrong-clause":          # a proof that f!(w, z) is of the lowest order by the clause for f!x
        i = text.index("  c13.101-left $p ")
        return text[:i] + one(text[i:text.index("$.", i)], " lo-app2 ", " lo-app1 ") + text[text.index("$.", i):]
    if kind == "left-for-right":        # c13.101-right's statement and proof under the label c13.101-left: true, proved
        def block(lab):
            i = text.index("\n${", text.index(f"$( {lab}: "))
            return text[i:text.index("\n$}", i)]
        return one(text, block("c13.101-left"), block("c13.101-right").replace("c13.101-right", "c13.101-left"))
    if kind == "lowest-put-in":         # ✱1·2 at `Lowest q`: every verifier accepts the proof, and no formula of PM answers to it
        return pm_ramified.probe(text, "pr-low", "|- ( ( Lowest q \\/ Lowest q ) -> Lowest q )", Step("ax-taut", p="Lowest q"))
    if kind in ("back", "forth"):       # ✱13·101 from each proposition of star.BY_REDUCIBILITY assumed, and the reverse
        return star.consequences(text, kind)
    if kind == "without-comprehension":     # the proofs of GLUE without cmp-1
        i = text.index("${ $d f! p $. cmp-1.1")
        return text[:i] + text[text.index("$}", i) + 2:]
    raise SystemExit(f"unknown plant {kind}")


PLANTS = ["letter", "predicative-quantifier", "cmp-dv-off", "wrong-clause", "left-for-right", "lowest-put-in",
          "without-comprehension", "back", "forth"]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    sub.add_parser("models")
    pl = sub.add_parser("plant")
    pl.add_argument("kind", choices=PLANTS)
    pl.add_argument("--out", required=True)
    args = ap.parse_args(argv)
    if args.cmd and args.check:
        ap.error("--check takes no subcommand")
    on_disk = OUT.read_bytes().decode("utf-8") if OUT.exists() else ""
    if args.cmd == "plant":
        pathlib.Path(args.out).write_bytes(plant(args.kind, on_disk).encode("utf-8"))
        return 0
    if args.cmd == "models":
        bad, found = model_problems(on_disk)
    else:
        base = base_text()
        reader, thms = lean_side()
        text = build_text(base, reader, thms)
        bad = problems(text, base, reader, thms)
        more, found = model_problems(text)
        bad += more
        if args.check and on_disk != text:
            bad.append(f"{OUT.relative_to(ROOT)} is not what ramified_compr.py {__version__} writes; regenerate")
    for line in found:
        print(line)
    for b in bad:
        print(f"FAIL {b}")
    if not args.check and not args.cmd and not bad:
        OUT.write_bytes(text.encode("utf-8"))
        print(f"wrote {OUT.relative_to(ROOT)}")
    print(f"ramified_compr {__version__}: {len(bad)} problem(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

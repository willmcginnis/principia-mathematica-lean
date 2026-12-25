#!/usr/bin/env python3
"""ramified_star13_20.py: propositions of ✱13, ✱14 and ✱20 for metamath/pm-ramified.mm, with the axiom of reducibility, and
for metamath/pm-ramified-compr.mm, without it and with comprehension at the lowest order. scripts/pm_mm/pm_ramified.py
writes them as Part 7 of the first file, scripts/pm_mm/ramified_compr.py as Part 9 of the second (`part`).

It has PM's definitions ✱14·01, ✱14·02, ✱14·03, ✱20·01 and ✱20·02 as judgments (DEFINITIONS); 45 propositions
(STATEMENTS), PM's formula beside the file's; the rules and lemmas their proofs share (RULES, LEMMAS); and the proofs
(PROOFS), written as outlines with the functions of scripts/pm_mm/ramified_deduction.py, which a program expands into
Metamath's steps. The outlines are this repository's own. They do not follow the steps PM prints, and no Lean proof
is behind them.

The first file proves all 45. The second proves the 28 that are not in BY_REDUCIBILITY, with the same outlines but for
✱13·15, which it has already, ✱13·16, and `true-pred` (some predicative function is true of every individual), for
which it uses comprehension where the first file uses ✱12·1. The 17 of BY_REDUCIBILITY have no proof there: ramified_compr.py
evaluates them in its finite structures.

The result is about the letters of the 17, which stand for functions of no stated order. What the 17 have in common: any
one of them, assumed of every function, gives ✱13·101 back in the second file, with no `$d`, and
✱13·101, assumed so, gives the 14 of them that belong to ✱13 and ✱14. `consequences` writes these derivations in two copies of
the file, for the verifiers (tests/test_pm_ramified_compr.py).

A label q14_12 is that of the Lean theorem PM.q14_12. scripts/pm_mm/ramified_sound.py has Lean prove each definition
by unfolding and accept each statement as that theorem's.
"""
import dataclasses
import functools

import ramified_writer
from mmkit import Hyp, MMError, Step, read_db
from ramified_deduction import (Given, Proof, asserted_iff, both, bound, cases, equiv, ex_elim, ex_intro, fact, gen, gen2, imp,
                                lam, nf, put as change, read, show)

__version__ = "0.1.0"

DEFINITIONS = r"""
$( ---- From PM's text: the definitions *14.01, *14.02, *14.03, *20.01 and *20.02, as judgments. A description or a class
   has no meaning alone (pp. 69-71 and 75): PM defines propositions in which one stands, and each sign here writes out such a
   proposition, with its scope. *14.04, *20.07 and the identity of classes have no sign here: the comments below say
   where one is written out, and docs/PM_RAMIFIED.md what is left out. $)
$c desc descex desc2 cls e. $.
$( ( desc ph ps ) is [(ix)(ph x)] . ps(ix)(ph x), the description having that proposition for its scope. $)
wdesc $a wff ( desc ph ps ) $.
$( ( descex ph ) is E!(ix)(ph x). $)
wdescex $a wff ( descex ph ) $.
$( ( desc2 ph ps ph2 ) is [(ix)(ph x), (ix)(ps x)] . f{(ix)(ph x), (ix)(ps x)}, f(x, y) being ( ( ph2 x ) y ). $)
wdesc2 $a wff ( desc2 ph ps ph2 ) $.
$( ( cls ph' ps ) is f{z^(ps z)}, f(ph!z^) being ( ph' ph! ), the class having that proposition for its scope. $)
wcls $a wff ( cls ph' ps ) $.
$( ( x e. ph! ) is x e. (ph!z^). $)
wmem $a wff ( x e. ph! ) $.
$( df-desc: PM *14.01, Vol. I (1910) p. 184: [(ix)(ph x)] . ps(ix)(ph x) . = : (Eb) : ph x . <->_x . x = b : ps b Df. $)
${ $d ph vb $. $d ps vb $. $d vb x $.
  df-desc $a |- [ ( desc ph ps ) =Df ( ex ( \ vb . ( ( fiff ph ( \ x . ( x = vb ) ) ) /\ ( ps vb ) ) ) ) ] $. $}
$( df-descex: PM *14.02, Vol. I (1910) p. 184: E!(ix)(ph x) . = : (Eb) : ph x . <->_x . x = b Df. $)
${ $d ph vb $. $d vb x $.
  df-descex $a |- [ ( descex ph ) =Df ( ex ( \ vb . ( fiff ph ( \ x . ( x = vb ) ) ) ) ) ] $. $}
$( df-desc2: PM *14.03, Vol. I (1910) p. 184: [(ix)(ph x), (ix)(ps x)] . f{(ix)(ph x), (ix)(ps x)} . = :
   [(ix)(ph x)] : [(ix)(ps x)] . f{(ix)(ph x), (ix)(ps x)} Df. $)
${ $d ph2 x $. $d ps x $.
  df-desc2 $a |- [ ( desc2 ph ps ph2 ) =Df ( desc ph ( \ x . ( desc ps ( ph2 x ) ) ) ) ] $. $}
$( df-cls: PM *20.01, Vol. I (1910) p. 199: f{z^(ps z)} . = : (E ph) : ph!x . <->_x . ps x : f(ph!z^) Df. $)
${ $d ph! ph' $. $d ph! ps $.
  df-cls $a |- [ ( cls ph' ps ) =Df ( ex ( \ ph! . ( ( fiff ( \ x . ( ph! x ) ) ps ) /\ ( ph' ph! ) ) ) ) ] $. $}
$( df-mem: PM *20.02, Vol. I (1910) p. 199: x e. (ph!z^) . = . ph!x Df. $)
df-mem $a |- [ ( x e. ph! ) =Df ( ph! x ) ] $.
"""
SYNTAX = ["wdesc", "wdescex", "wdesc2", "wcls", "wmem"]
JUDGMENTS = ["df-desc", "df-descex", "df-desc2", "df-cls", "df-mem"]


# ------------------------------------------------------------------------------------------------
# the propositions
# ------------------------------------------------------------------------------------------------
@dataclasses.dataclass(frozen=True)
class Statement:
    label: str
    number: str
    printed: str
    formula: str                       # the file's, after |-
    note: str = ""

    @property
    def statement(self):
        return "|- " + self.formula


def _is(b, x="x"):
    """The function x = b of x."""
    return f"( \\ {x} . ( {x} = {b} ) )"


def _only(b, f="ph"):
    """f x . =_x . x = b."""
    return f"( fiff {f} {_is(b)} )"


def _in(x, f="ps"):
    """x e z^(f z)."""
    return f"( cls ( \\ ph! . ( {x} e. ph! ) ) {f} )"


SAME = "( \\ y . ( \\ z . ( y = z ) ) )"
VALUES = "( \\ z . ( ph! z ) )"
PSVALUES = "( \\ z . ( ps! z ) )"
UNIQUE = "( fimp2 ( \\ x . ( \\ y . ( ( ph x ) /\\ ( ph y ) ) ) ) ( \\ x . ( \\ y . ( x = y ) ) ) )"
PAIR = "( \\ z . ( \\ w . ( ( z = x ) /\\ ( w = y ) ) ) )"
MEMBERS = (f"( fiff ( \\ ps! . ( desc ph ( \\ y . {_in('y', PSVALUES)} ) ) ) ( \\ ps! . {_in('vb', PSVALUES)} ) )")
B = "PM's b is the variable vb, since b is a formula variable in the file."
BC = "PM's b and c are the variables vb and vc, since b and c are formula variables in the file."
CHAIN = "The chain of equivalences means (p <-> q) and (q <-> r), as in *4.02; it is written so."

_ALL = [
    Statement("q13_11", "✱13·11", "⊢ :. x = y . ≡ : φ!x . ≡_φ . φ!y",
              "( ( x = y ) <-> ( fiff ( \\ ph! . ( ph! x ) ) ( \\ ph! . ( ph! y ) ) ) )"),
    Statement("q13_12", "✱13·12", "⊢ : x = y . ⊃ . ψx ≡ ψy",
              "( ( x = y ) -> ( ( ps x ) <-> ( ps y ) ) )"),
    Statement("q13_15", "✱13·15", "⊢ . x = x", "( x = x )"),
    Statement("q13_16", "✱13·16", "⊢ : x = y . ≡ . y = x", "( ( x = y ) <-> ( y = x ) )"),
    Statement("q13_17", "✱13·17", "⊢ : x = y . y = z . ⊃ . x = z",
              "( ( ( x = y ) /\\ ( y = z ) ) -> ( x = z ) )"),
    Statement("q13_183", "✱13·183", "⊢ :. x = y . ≡ : z = x . ≡_z . z = y",
              f"( ( x = y ) <-> ( fiff {_is('x', 'z')} {_is('y', 'z')} ) )"),
    Statement("q13_191", "✱13·191", "⊢ :. y = x . ⊃_y . φy : ≡ . φx",
              f"( ( fimp {_is('x', 'y')} ph ) <-> ( ph x ) )"),
    Statement("q13_192", "✱13·192", "⊢ :. (∃c) : x = b . ≡_x . x = c : ψc : ≡ . ψb",
              f"( ( ex ( \\ vc . ( ( fiff {_is('vb')} {_is('vc')} ) /\\ ( ps vc ) ) ) ) <-> ( ps vb ) )", BC),
    Statement("q13_195", "✱13·195", "⊢ : (∃y) . y = x . φy . ≡ . φx",
              "( ( ex ( \\ y . ( ( y = x ) /\\ ( ph y ) ) ) ) <-> ( ph x ) )"),
    Statement("q13_21", "✱13·21", "⊢ :. z = x . w = y . ⊃_{z,w} . φ(z, w) : ≡ . φ(x, y)",
              f"( ( fimp2 {PAIR} ph2 ) <-> ( ( ph2 x ) y ) )"),
    Statement("q13_22", "✱13·22", "⊢ : (∃z, w) . z = x . w = y . φ(z, w) . ≡ . φ(x, y)",
              "( ( ex2 ( \\ z . ( \\ w . ( ( ( z = x ) /\\ ( w = y ) ) /\\ ( ( ph2 z ) w ) ) ) ) ) <-> ( ( ph2 x ) y ) )"),
    Statement("q14_111", "✱14·111",
              "⊢ :. [(℩x)(ψx)] . f{(℩x)(φx), (℩x)(ψx)} . ≡ : (∃b, c) : φx . ≡_x . x = b : ψx . ≡_x . x = c : f(b, c)",
              "( ( desc2 ps ph ( \\ y . ( \\ x . ( ( ph2 x ) y ) ) ) ) <-> ( ex2 ( \\ vb . ( \\ vc . ( ( "
              f"{_only('vb')} /\\ {_only('vc', 'ps')} ) /\\ ( ( ph2 vb ) vc ) ) ) ) ) )",
              "f(x, y) is ( ( ph2 x ) y ). The left side is what ✱14·04 puts for the printed one: (℩x)(ψx) has the larger "
              "scope. " + BC),
    Statement("q14_113", "✱14·113",
              "⊢ : [(℩x)(ψx)] . f{(℩x)(φx), (℩x)(ψx)} . ≡ . f{(℩x)(φx), (℩x)(ψx)}",
              "( ( desc2 ps ph ( \\ y . ( \\ x . ( ( ph2 x ) y ) ) ) ) <-> ( desc2 ph ps ph2 ) )",
              "f(x, y) is ( ( ph2 x ) y ). The left side is what ✱14·04 puts for the printed one."),
    Statement("q14_12", "✱14·12", "⊢ :. E!(℩x)(φx) . ⊃ : φx . φy . ⊃_{x,y} . x = y",
              f"( ( descex ph ) -> {UNIQUE} )"),
    Statement("q14_121", "✱14·121", "⊢ :. φx . ≡_x . x = b : φx . ≡_x . x = c : ⊃ . b = c",
              f"( ( {_only('vb')} /\\ {_only('vc')} ) -> ( vb = vc ) )", BC),
    Statement("q14_122", "✱14·122",
              "⊢ :. φx . ≡_x . x = b : ≡ : φx . ⊃_x . x = b : φb : ≡ : φx . ⊃_x . x = b : (∃x) . φx",
              f"( ( {_only('vb')} <-> ( ( fimp ph {_is('vb')} ) /\\ ( ph vb ) ) ) /\\ "
              f"( ( ( fimp ph {_is('vb')} ) /\\ ( ph vb ) ) <-> ( ( fimp ph {_is('vb')} ) /\\ ( ex ph ) ) ) )",
              CHAIN + " " + B),
    Statement("q14_123", "✱14·123",
              "⊢ :. φ(z, w) . ≡_{z,w} . z = x . w = y : ≡ : φ(z, w) . ⊃_{z,w} . z = x . w = y : φ(x, y) : ≡ : "
              "φ(z, w) . ⊃_{z,w} . z = x . w = y : (∃z, w) . φ(z, w)",
              f"( ( ( fiff2 ph2 {PAIR} ) <-> ( ( fimp2 ph2 {PAIR} ) /\\ ( ( ph2 x ) y ) ) ) /\\ "
              f"( ( ( fimp2 ph2 {PAIR} ) /\\ ( ( ph2 x ) y ) ) <-> ( ( fimp2 ph2 {PAIR} ) /\\ ( ex2 ph2 ) ) ) )", CHAIN),
    Statement("q14_124", "✱14·124",
              "⊢ :. (∃x, y) : φ(z, w) . ≡_{z,w} . z = x . w = y : ≡ : (∃x, y) . φ(x, y) : "
              "φ(z, w) . φ(u, v) . ⊃_{z,w,u,v} . z = u . w = v",
              f"( ( ex2 ( \\ x . ( \\ y . ( fiff2 ph2 {PAIR} ) ) ) ) <-> ( ( ex2 ph2 ) /\\ ( all2 ( \\ z . ( \\ w . ( fimp2 "
              "( \\ u . ( \\ v . ( ( ( ph2 z ) w ) /\\ ( ( ph2 u ) v ) ) ) ) ( \\ u . ( \\ v . ( ( z = u ) /\\ ( w = v ) ) ) ) "
              ") ) ) ) ) )", "⊃_{z,w,u,v} is written as (z, w) before ⊃_{u,v}."),
    Statement("q14_131", "✱14·131", "⊢ : (℩x)(φx) = (℩x)(ψx) . ≡ . (℩x)(ψx) = (℩x)(φx)",
              f"( ( desc2 ph ps {SAME} ) <-> ( desc2 ps ph {SAME} ) )",
              "The description that stands first has the larger scope (p. 182), on each side."),
    Statement("q14_142", "✱14·142", "⊢ : a = (℩x)(φx) . (℩x)(φx) = (℩x)(ψx) . ⊃ . a = (℩x)(ψx)",
              f"( ( ( desc ph ( \\ y . ( va = y ) ) ) /\\ ( desc2 ph ps {SAME} ) ) -> ( desc ps ( \\ y . ( va = y ) ) ) )", "PM's a is the variable va, since a is a formula variable in the file."),
    Statement("q14_144", "✱14·144",
              "⊢ : (℩x)(φx) = (℩x)(ψx) . (℩x)(ψx) = (℩x)(χx) . ⊃ . (℩x)(φx) = (℩x)(χx)",
              f"( ( ( desc2 ph ps {SAME} ) /\\ ( desc2 ps ch {SAME} ) ) -> ( desc2 ph ch {SAME} ) )"),
    Statement("q14_15", "✱14·15", "⊢ :. (℩x)(φx) = b . ⊃ : ψ{(℩x)(φx)} . ≡ . ψb",
              "( ( desc ph ( \\ y . ( y = vb ) ) ) -> ( ( desc ph ps ) <-> ( ps vb ) ) )", B),
    Statement("q14_16", "✱14·16", "⊢ :. (℩x)(φx) = (℩x)(ψx) . ⊃ : χ{(℩x)(φx)} . ≡ . χ{(℩x)(ψx)}",
              f"( ( desc2 ph ps {SAME} ) -> ( ( desc ph ch ) <-> ( desc ps ch ) ) )"),
    Statement("q14_17", "✱14·17", "⊢ :. (℩x)(φx) = b . ≡ : ψ!(℩x)(φx) . ≡_ψ . ψ!b",
              f"( ( desc ph ( \\ y . ( y = vb ) ) ) <-> ( fiff ( \\ ps! . ( desc ph {PSVALUES} ) ) "
              "( \\ ps! . ( ps! vb ) ) ) )", B),
    Statement("q14_171", "✱14·171", "⊢ :. (℩x)(φx) = b . ≡ : ψ!b . ⊃_ψ . ψ!(℩x)(φx)",
              f"( ( desc ph ( \\ y . ( y = vb ) ) ) <-> ( fimp ( \\ ps! . ( ps! vb ) ) ( \\ ps! . ( desc ph {PSVALUES} ) ) ) )", B),
    Statement("q14_18", "✱14·18", "⊢ :. E!(℩x)(φx) . ⊃ : (x) . ψx . ⊃ . ψ(℩x)(φx)",
              "( ( descex ph ) -> ( ( all ps ) -> ( desc ph ps ) ) )"),
    Statement("q14_202", "✱14·202",
              "⊢ :. φx . ≡_x . x = b : ≡ : (℩x)(φx) = b : ≡ : φx . ≡_x . b = x : ≡ : b = (℩x)(φx)",
              f"( ( {_only('vb')} <-> ( desc ph ( \\ y . ( y = vb ) ) ) ) /\\ ( ( ( desc ph ( \\ y . ( y = vb ) ) ) <-> "
              "( fiff ph ( \\ x . ( vb = x ) ) ) ) /\\ ( ( fiff ph ( \\ x . ( vb = x ) ) ) <-> "
              "( desc ph ( \\ y . ( vb = y ) ) ) ) ) )",
              "The chain of equivalences means (p <-> q), (q <-> r) and (r <-> s), as in *4.02; it is written so. " + B),
    Statement("q14_203", "✱14·203", "⊢ :. E!(℩x)(φx) . ≡ : (∃x) . φx : φx . φy . ⊃_{x,y} . x = y",
              f"( ( descex ph ) <-> ( ( ex ph ) /\\ {UNIQUE} ) )"),
    Statement("q14_204", "✱14·204", "⊢ :. E!(℩x)(φx) . ≡ : (∃b) . (℩x)(φx) = b",
              "( ( descex ph ) <-> ( ex ( \\ vb . ( desc ph ( \\ y . ( y = vb ) ) ) ) ) )", B),
    Statement("q14_205", "✱14·205", "⊢ : ψ(℩x)(φx) . ≡ . (∃b) . b = (℩x)(φx) . ψb",
              "( ( desc ph ps ) <-> ( ex ( \\ vb . ( ( desc ph ( \\ y . ( vb = y ) ) ) /\\ ( ps vb ) ) ) ) )", B),
    Statement("q14_22", "✱14·22", "⊢ : E!(℩x)(φx) . ≡ . φ(℩x)(φx)", "( ( descex ph ) <-> ( desc ph ph ) )"),
    Statement("q14_241", "✱14·241", "⊢ :. E!(℩x)(φx) . ⊃ : φy . ≡_y . y = (℩x)(φx)",
              "( ( descex ph ) -> ( fiff ph ( \\ y . ( desc ph ( \\ z . ( y = z ) ) ) ) ) )"),
    Statement("q14_26", "✱14·26",
              "⊢ :. E!(℩x)(φx) . ⊃ : (∃x) . φx . ψx . ≡ . ψ{(℩x)(φx)} . ≡ . φx ⊃_x ψx",
              "( ( descex ph ) -> ( ( ( ex ( \\ x . ( ( ph x ) /\\ ( ps x ) ) ) ) <-> ( desc ph ps ) ) /\\ "
              "( ( desc ph ps ) <-> ( fimp ph ps ) ) ) )", CHAIN),
    Statement("q14_27", "✱14·27", "⊢ :. E!(℩x)(φx) . ⊃ : φx ≡_x ψx . ≡ . (℩x)(φx) = (℩x)(ψx)",
              f"( ( descex ph ) -> ( ( fiff ph ps ) <-> ( desc2 ph ps {SAME} ) ) )"),
    Statement("q14_32", "✱14·32",
              "⊢ :. E!(℩x)(φx) . ≡ : [(℩x)(φx)] . ∼χ(℩x)(φx) . ≡ . ∼{[(℩x)(φx)] . χ(℩x)(φx)}",
              "( ( descex ph ) <-> ( ( desc ph ( \\ y . -. ( ch y ) ) ) <-> -. ( desc ph ch ) ) )"),
    Statement("q14_332", "✱14·332",
              "⊢ :: E!(℩x)(φx) . ⊃ :. [(℩x)(φx)] . p ≡ χ(℩x)(φx) . ≡ : p . ≡ . [(℩x)(φx)] . χ(℩x)(φx)",
              "( ( descex ph ) -> ( ( desc ph ( \\ y . ( p <-> ( ch y ) ) ) ) <-> ( p <-> ( desc ph ch ) ) ) )"),
    Statement("q20_11", "✱20·11", "⊢ :. ψx . ≡_x . χx : ⊃ : f{ẑ(ψz)} . ≡ . f{ẑ(χz)}",
              "( ( fiff ps ch ) -> ( ( cls ph' ps ) <-> ( cls ph' ch ) ) )", "f is the variable ph'."),
    Statement("q20_111", "✱20·111", "⊢ :. f(φ!ẑ) . ≡_φ . g(φ!ẑ) : ⊃ : f{ẑ(φ!z)} . ≡_φ . g{ẑ(φ!z)}",
              f"( ( fiff ph' ps' ) -> ( fiff ( \\ ph! . ( cls ph' {VALUES} ) ) ( \\ ph! . ( cls ps' {VALUES} ) ) ) )", "f and g are the variables ph' and ps'."),
    Statement("q20_12", "✱20·12", "⊢ : (∃φ) : φ!x . ≡_x . ψx : f{ẑ(ψz)} . ≡ . f{ẑ(φ!z)}",
              f"( ex ( \\ ph! . ( ( fiff ( \\ x . ( ph! x ) ) ps ) /\\ ( ( cls ph' ps ) <-> ( cls ph' {VALUES} ) ) ) ) )", "f is the variable ph'."),
    Statement("q20_3", "✱20·3", "⊢ : x ∈ ẑ(ψz) . ≡ . ψx", f"( {_in('x')} <-> ( ps x ) )"),
    Statement("q20_34", "✱20·34", "⊢ :. x = y . ≡ : x ∈ α . ⊃_α . y ∈ α",
              f"( ( x = y ) <-> ( fimp ( \\ ps! . {_in('x', PSVALUES)} ) ( \\ ps! . {_in('y', PSVALUES)} ) ) )",
              "An apparent variable α is an apparent variable ψ!, with ẑ(ψ!z) for α: ✱20·07."),
    Statement("q20_35", "✱20·35", "⊢ :. x = y . ≡ : x ∈ α . ≡_α . y ∈ α",
              f"( ( x = y ) <-> ( fiff ( \\ ps! . {_in('x', PSVALUES)} ) ( \\ ps! . {_in('y', PSVALUES)} ) ) )",
              "An apparent variable α is an apparent variable ψ!, with ẑ(ψ!z) for α: ✱20·07."),
    Statement("q20_5", "✱20·5", "⊢ : (℩x)(φx) ∈ ẑ(ψz) . ≡ . ψ{(℩x)(φx)}",
              f"( ( desc ph ( \\ y . {_in('y')} ) ) <-> ( desc ph ps ) )",
              "The description has a larger scope than the class (p. 204)."),
    Statement("q20_51", "✱20·51", "⊢ :. (℩x)(φx) = b . ≡ : (℩x)(φx) ∈ α . ≡_α . b ∈ α",
              f"( ( desc ph ( \\ y . ( y = vb ) ) ) <-> {MEMBERS} )",
              "The description has a larger scope than the class (p. 204). An apparent variable α is an apparent variable "
              "ψ!, with ẑ(ψ!z) for α: ✱20·07. " + B),
    Statement("q20_52", "✱20·52", "⊢ :. E!(℩x)(φx) . ≡ : (∃b) : (℩x)(φx) ∈ α . ≡_α . b ∈ α",
              f"( ( descex ph ) <-> ( ex ( \\ vb . {MEMBERS} ) ) )",
              "Scopes, α and b as in ✱20·51."),
]
STATEMENTS = {s.label: s for s in _ALL}

# the propositions the second file does not prove; the first proves them by ✱12·1, most of them through ✱13·101
BY_REDUCIBILITY = ["q13_12", "q13_191", "q13_192", "q13_195", "q13_21", "q13_22", "q14_122", "q14_123", "q14_124", "q14_15",
                   "q14_203", "q14_26", "q14_32", "q14_332", "q20_12", "q20_3", "q20_5"]


def pairs_of(formula, vartype):
    """The `$d` pairs of a statement, as the files give them: a bound variable is kept apart from every other
    variable that stands in its scope, but not from an individual or predicative variable of another sort, which
    could not be the same variable anyway. The scope of x in ( \\ x . A ) is A."""
    toks, out = formula.split(), set()
    for i, t in enumerate(toks):
        if t != "\\":
            continue
        x, depth, j = toks[i + 1], 0, i + 3
        while depth >= 0:
            depth += {"(": 1, ")": -1}.get(toks[j], 0)
            y, j = toks[j], j + 1
            if y in vartype and y != x and not ramified_writer.cross_sort((x, y), vartype):
                out.add(frozenset((x, y)))
    return out


# ------------------------------------------------------------------------------------------------
# steps the outlines share. A name in single letters is a variable of the file; p, q, e, o are proofs, h the
# hypotheses in force
# ------------------------------------------------------------------------------------------------
def _two(label):
    """The two sides of the equivalence, or of the implication, that the proposition is."""
    a, _, b = read(STATEMENTS[label].formula)
    return show(a), show(b)


def _cite(g, label, formula, **sub):
    """The theorem `label` at `sub`, which gives `formula`, under the hypotheses g."""
    return fact(g, Step(label, **sub), formula)


def _refl(g, x):
    """x = x: ✱13·15"""
    return _cite(g, "q13_15", (x, "=", x), x=x)


def _sym(p):
    """y = x from x = y: ✱13·16"""
    a, _, b = p.concl
    return _cite(p.given, "q13_16", ((a, "=", b), "<->", (b, "=", a)), x=a, y=b).iff_mp(p)


def _trans(p, q):
    """x = z from x = y and y = z: ✱13·17"""
    (a, _, b), c = p.concl, q.concl[2]
    return both(p, q).then(Step("q13_17", x=a, y=b, z=c), (a, "=", c))


def _carry(e, f, p):
    """f(y) from e, x = y, and p, f(x): ✱13·101"""
    (a, _, b), t = e.concl, read(f)
    return _cite(e.given, "q13_101", ((a, "=", b), "->", ((t, a), "->", (t, b))), ps=f, x=a, y=b).mp(e).mp(p)


def _carry2(e, f, p):
    """φ(x, y) from z = x, w = y and φ(z, w)"""
    (_, _, x), (w, _, _) = e.concl, f.concl
    return _carry(f, f"( ph2 {x} )", _carry(e, f"( \\ t . ( ( ph2 t ) {w} ) )", p))


def _back(p):
    """B ≡ A from A ≡ B"""
    a, _, b = p.concl
    return p.then(Step("qiffMp", [Step("t4_21", p=show(a), q=show(b))]), (b, "<->", a))


def _on(*ps):
    """A ≡ C from A ≡ B and B ≡ C, and so on"""
    def two(p, q):
        (a, _, b), c = p.concl, q.concl[2]
        return both(p, q).then(Step("t4_22", p=show(a), q=show(b), r=show(c)), (a, "<->", c))
    return functools.reduce(two, ps)


def _negated(p):
    """∼A ≡ ∼B from A ≡ B"""
    a, _, b = p.concl
    return p.then(Step("qiffMp", [Step("t4_11", p=show(a), q=show(b))]), (("-.", a), "<->", ("-.", b)))


def _absurd(p, q, concl):
    """Any formula, from ∼A and A"""
    a, c = q.concl, nf(read(concl))
    return p.then(Step("t2_21", p=show(a), q=show(c)), (a, "->", c)).mp(q)


def _b(p):
    """b, of φx . ≡ₓ . x = b"""
    return p.concl[2][3][2]


def _sat(p):
    """φb from φx . ≡ₓ . x = b"""
    f, b = p.concl[1], _b(p)
    return p.then(Step("only-sat", ph=show(f), vb=b), (f, b))


def _moved(p, e):
    """φx . ≡ₓ . x = c from φx . ≡ₓ . x = b and b = c"""
    f, (b, _, c) = show(p.concl[1]), e.concl
    return both(p, e).then(Step("only-ident", ph=f, vb=b, vc=c), _only(c, f))


def _one(p, q):
    """b = c from φx . ≡ₓ . x = b and φx . ≡ₓ . x = c: ✱14·121"""
    return both(p, q).then(Step("q14_121", ph=show(p.concl[1]), vb=_b(p), vc=_b(q)), (_b(p), "=", _b(q)))


def _is_the(p):
    """(℩x)(φx) = b from φx . ≡ₓ . x = b"""
    f, b = show(p.concl[1]), _b(p)
    return _cite(p.given, "only-desc", f"( {_only(b, f)} <-> ( desc {f} {_is(b, 'y')} ) )", ph=f, vb=b).iff_mp(p)


def _the_is(p):
    """φx . ≡ₓ . x = b from (℩x)(φx) = b"""
    f, b = show(p.concl[1]), _b(p)
    return _cite(p.given, "only-desc", f"( {_only(b, f)} <-> {show(p.concl)} )", ph=f, vb=b).iff_mpr(p)


def _descr(o, p, sign):
    """[(℩x)(φx)] . ψ(℩x)(φx), written `sign`, from φx . ≡ₓ . x = b and ψb"""
    return ex_intro(both(o, p), _b(o), sign)


def _described(p, v, f):
    """What f(h, o, p) proves, h having φx . ≡ₓ . x = v (o) and ψv (p), from [(℩x)(φx)] . ψ(℩x)(φx)"""
    return ex_elim(p, v, lambda h: f(h, h[-1].left(), h[-1].right()))


def _under(p, label, a, f, **sub):
    """The conclusion of f(h), h having the hypothesis a, by the rule `label` from p and that proof."""
    h = p.given.and_(a)
    r = f(h).under(h)
    return Proof(p.given, Step(label, [p.step, r.step], h=show(p.given.formula()), q=show(r.concl), **sub), r.concl)


def _described2(p, v, w, f):
    """The same from a proposition about two descriptions: f(h, φx . ≡ₓ . x = v, ψx . ≡ₓ . x = w, f(v, w))"""
    a, b, c = map(show, p.concl[1:])
    return _under(p, "ded-desc2", f"( ( {_only(v, a)} /\\ {_only(w, b)} ) /\\ ( ( {c} {v} ) {w} ) )",
                  lambda h: f(h, h[-1].left().left(), h[-1].left().right(), h[-1].right()), ph=a, ps=b, ph2=c, vb=v, vc=w)


def _descr2(o, q, r, sign):
    """`sign`, a proposition about two descriptions, from φx . ≡ₓ . x = b, ψx . ≡ₓ . x = c and f(b, c)"""
    a, b, c = map(show, read(sign)[1:])
    return both(both(o, q), r).then(Step("desc2-from", ph=a, ps=b, ph2=c, vb=_b(o), vc=_b(q)), sign)


def _equal(p, v, f):
    """What f(h, φx . ≡ₓ . x = v, ψx . ≡ₓ . x = v) proves, from (℩x)(φx) = (℩x)(ψx)"""
    a, b = map(show, p.concl[1:3])
    some = f"( ex ( \\ vb . ( {_only('vb', a)} /\\ {_only('vb', b)} ) ) )"
    return ex_elim(p.then(Step("desceq-to", ph=a, ps=b), some), v, lambda h: f(h, h[-1].left(), h[-1].right()))


def _equals(o, q):
    """(℩x)(φx) = (℩x)(ψx) from φx . ≡ₓ . x = b and ψx . ≡ₓ . x = b"""
    f, g = show(o.concl[1]), show(q.concl[1])
    return both(o, q).then(Step("desceq-from", ph=f, ps=g, vb=_b(o)), f"( desc2 {f} {g} {SAME} )")


def _at(o, f):
    """[(℩x)(φx)] . χ(℩x)(φx) . ≡ . χb under φx . ≡ₓ . x = b, f being χ"""
    a, b = show(o.concl[1]), _b(o)
    return o.then(Step("desc-at", ph=a, ps=f, vb=b), f"( ( desc {a} {f} ) <-> ( {f} {b} ) )")


def _class(v):
    """ẑ(v!z)"""
    return f"( \\ z . ( {v} z ) )"


def _in_pred(g, x, v):
    """x ∈ ẑ(v!z) . ≡ . v!x"""
    return _cite(g, "mem-pred", f"( {_in(x, _class(v))} <-> ( {v} {x} ) )", x=x, **{"ps!": v})


_SIGNS = set("( ) \\ . = -. -> <-> /\\ \\/ e. all ex fimp fiff all2 ex2 fimp2 fiff2 desc descex desc2 cls".split())


def _apart(t, names):
    """t with every bound variable that is one of `names` changed to another"""
    if isinstance(t, str):
        return t
    t = tuple(_apart(k, names) for k in t)
    if t[0] == "\\" and t[1] in names:
        x = next(v for v in ramified_writer.POOL["ind"] if v not in names | set(show(t).split()))
        return lam(x, change(t[3], t[1], x))
    return t


def _whole(g, label, **sub):
    """A proposition of the list with the formulas `sub` for its real variables, itself for each other"""
    def put(t):
        return tuple(map(put, t)) if isinstance(t, tuple) else read(sub[t]) if t in sub else t
    formula = STATEMENTS[label].formula
    real = set(formula.split()) - _SIGNS - bound(read(formula))
    return _cite(g, label, nf(put(_apart(read(formula), set(" ".join(sub.values()).split())))), **{**{v: v for v in real}, **sub})


def _hyp(a, f):
    """The proof of |- ( a -> B ) that f gives from the hypothesis a"""
    return f(Given(a)).step


def _implies(label, f):
    """The outline of an implication: f proves its consequent from its antecedent."""
    a, b = _two(label)
    return lambda: f(Given(a)).as_(b).step


def _iff(a, b, f, g):
    """The outline of an equivalence: f proves b from a, g a from b."""
    return lambda: asserted_iff(a, b, f, g)


def _iffs(label, f, g):
    return _iff(*_two(label), f, g)


def _chain(*outlines):
    """p . ≡ . q : q . ≡ . r and so on, for PM's p . ≡ . q . ≡ . r"""
    return lambda: functools.reduce(lambda s, t: Step("qandI", [t, s]), [o() for o in reversed(outlines)])


# ------------------------------------------------------------------------------------------------
# rules and lemmas: label -> (hypotheses, statement, outline, comment); an outline is given the hypotheses by number
# ------------------------------------------------------------------------------------------------
def _ex_rule(s, y, f, x):
    def outline(hyp):
        each = Step("ax-mp", [hyp(2), Step("t3_3", p="h", q=f"( {f} {y} )", r="q")])
        body = f"( \\ {x} . ( ( {f} {x} ) -> q ) )"
        every = Step("q10_11_21" + s, [each], **{"p": "h", f: body, y: y})
        out = Step("qiffMp", [Step("q10_23" + s, p="q", **{f: f, x: x})])
        return Step("ded-mp", [Step("qsyl", [every, out], a="h", b=f"( all {body} )", c=f"( ( ex {f} ) -> q )"), hyp(1)])
    return outline


def _ded_two(op):
    def outline(hyp):
        row = f"( all ( \\ y . ( ( ( ph2 {{}} ) y ) {op} ( ( ps2 {{}} ) y ) ) ) )"
        inner = Step("q10_11_21", [hyp(1)], p="h", ph=f"( \\ y . ( ( ( ph2 z ) y ) {op} ( ( ps2 z ) y ) ) )", y="w")
        return Step("q10_11_21", [inner], p="h", ph=f"( \\ x . {row.format('x', 'x')} )", y="z")
    return outline


_VB, _VC = _only("vb"), _only("vc", "ps")
_BOTH_B = f"( {_VB} /\\ {_only('vb', 'ps')} )"
_AT_BC = f"( ( {_VB} /\\ {_VC} ) /\\ ( ( ph2 vb ) vc ) )"
_THE = "( \\ vc . ( ( fiff ph ( \\ x . ( x = vc ) ) ) /\\ ( ps vc ) ) )"
_EXISTS = "( \\ vc . ( fiff ph ( \\ x . ( x = vc ) ) ) )"


def _detach(hyp, h, a):
    """a ⊃ q under h, from the second hypothesis of a rule, |- ( ( h /\\ a ) -> q )"""
    return Proof(Given("h"), Step("ax-mp", [hyp(2), Step("t3_3", p="h", q=a, r="q")]), f"( {a} -> q )").under(h)


def _ded_desc2(hyp):
    p = Proof(Given("h"), hyp(1), "( desc2 ph ps ph2 )")
    return _described(p, "vb", lambda h, o, r: _described(r, "vc", lambda h, q, r: _detach(hyp, h, _AT_BC).mp(
        both(both(o, q), r)))).step


_PQ, _QP = {"b": "( p <-> q )"}, {"p": "( p -> q )", "q": "( q -> p )"}
RULES = {
    "ded-a": (["|- p"], "|- ( h -> p )", lambda hyp: Step("ax-mp", [hyp(1), Step("t2_02", p="h", q="p")]),
              "an asserted formula under a hypothesis (*2.02)"),
    "ded-mp": (["|- ( h -> ( p -> q ) )", "|- ( h -> p )"], "|- ( h -> q )",
               lambda hyp: Step("ax-mp", [hyp(2), Step("ax-mp", [hyp(1), Step("t2_77", p="h", q="p", r="q")])]),
               "detachment under a hypothesis (*2.77)"),
    "ded-iff": (["|- ( h -> ( p <-> q ) )", "|- ( h -> p )"], "|- ( h -> q )",
                lambda hyp: Step("ded-mp", [Step("qsyl", [hyp(1), Step("t3_26", **_QP)], c="( p -> q )", **_PQ), hyp(2)]),
                "from p <-> q and p, q, under a hypothesis"),
    "ded-iffr": (["|- ( h -> ( p <-> q ) )", "|- ( h -> q )"], "|- ( h -> p )",
                 lambda hyp: Step("ded-mp", [Step("qsyl", [hyp(1), Step("t3_27", **_QP)], c="( q -> p )", **_PQ), hyp(2)]),
                 "from p <-> q and q, p, under a hypothesis"),
    "ded-iffi": (["|- ( h -> ( p -> q ) )", "|- ( h -> ( q -> p ) )"], "|- ( h -> ( p <-> q ) )",
                 lambda hyp: Step("qcomp", [hyp(1), hyp(2)]), "an equivalence from its two halves, under a hypothesis"),
    "ded-cases": (["|- ( h -> ( p -> q ) )", "|- ( h -> ( -. p -> q ) )"], "|- ( h -> q )",
                  lambda hyp: Step("ded-mp", [Step("qsyl", [hyp(1), Step("t2_61", p="p", q="q")]), hyp(2)]),
                  "q from p and from -. p, under a hypothesis (*2.61)"),
    "ded-ex": (["|- ( h -> ( ex ph ) )", "|- ( ( h /\\ ( ph y ) ) -> q )"], "|- ( h -> q )", _ex_rule("", "y", "ph", "x"),
               "the use of (Ex) . ph x: q, proved from ph y for a y not in h or q (*10.11.21.23)"),
    "ded-ex-p1": (["|- ( h -> ( ex ph' ) )", "|- ( ( h /\\ ( ph' y! ) ) -> q )"], "|- ( h -> q )",
                  _ex_rule("-p1", "y!", "ph'", "x!"), "the same for a predicative function"),
    "some-p1": ([], "|- ( ( ph' y! ) -> ( ex ph' ) )",
                lambda hyp: Step("ax-mp", [Step("ax-10.1-p1", **{"ph'": "( \\ x! . -. ( ph' x! ) )", "y!": "y!"}), Step(
                    "t2_03", p="( all ( \\ x! . -. ( ph' x! ) ) )", q="( ph' y! )")]),
                "*10.24 at predicative functions of an individual"),
    "fiff-at": ([], "|- ( ( fiff ph ps ) -> ( ( ph y ) <-> ( ps y ) ) )",
                lambda hyp: Step("ax-10.1", ph="( \\ x . ( ( ph x ) <-> ( ps x ) ) )", y="y"), "*10.1 at ph x . <->_x . ps x"),
    "ded-fiff": (["|- ( h -> ( ( ph y ) <-> ( ps y ) ) )"], "|- ( h -> ( fiff ph ps ) )",
                 lambda hyp: Step("q10_11_21", [hyp(1)], p="h", ph="( \\ x . ( ( ph x ) <-> ( ps x ) ) )", y="y"),
                 "*10.11.21 at ph x . <->_x . ps x"),
    "fiff2-at": ([], "|- ( ( fiff2 ph2 ps2 ) -> ( ( ( ph2 z ) w ) <-> ( ( ps2 z ) w ) ) )",
                 lambda hyp: Step("q11_1", ph2="( \\ x . ( \\ y . ( ( ( ph2 x ) y ) <-> ( ( ps2 x ) y ) ) ) )", z="z", w="w"),
                 "*11.1 at ph(x, y) . <->_{x,y} . ps(x, y)"),
    "fimp2-at": ([], "|- ( ( fimp2 ph2 ps2 ) -> ( ( ( ph2 z ) w ) -> ( ( ps2 z ) w ) ) )",
                 lambda hyp: Step("q11_1", ph2="( \\ x . ( \\ y . ( ( ( ph2 x ) y ) -> ( ( ps2 x ) y ) ) ) )", z="z", w="w"),
                 "*11.1 at ph(x, y) . ->_{x,y} . ps(x, y)"),
    "ded-fiff2": (["|- ( h -> ( ( ( ph2 z ) w ) <-> ( ( ps2 z ) w ) ) )"], "|- ( h -> ( fiff2 ph2 ps2 ) )", _ded_two("<->"),
                  "*11.11.3 at ph(x, y) . <->_{x,y} . ps(x, y)"),
    "ded-fimp2": (["|- ( h -> ( ( ( ph2 z ) w ) -> ( ( ps2 z ) w ) ) )"], "|- ( h -> ( fimp2 ph2 ps2 ) )", _ded_two("->"),
                  "*11.11.3 at ph(x, y) . ->_{x,y} . ps(x, y)"),
    "ident-at": ([], "|- ( ( x = y ) -> ( ( g! x ) -> ( g! y ) ) )",
                 lambda hyp: Step("ax-10.1-p1", **{"ph'": "( \\ f! . ( ( f! x ) -> ( f! y ) ) )", "y!": "g!"}),
                 "x = y at one predicative function: *10.1 with *13.01"),
    "bt-ident-l": ([], "|- [ ( ( \\ x . ( x = z ) ) y ) =Df ( y = z ) ]", ("x", "y", "( x = z )"), "beta into x = z, derived"),
    "bt-ident-r": ([], "|- [ ( ( \\ x . ( z = x ) ) y ) =Df ( z = y ) ]", ("x", "y", "( z = x )"), "beta into z = x, derived"),
    "desc-from": ([], f"|- ( ( {_VB} /\\ ( ps vb ) ) -> ( desc ph ps ) )", lambda hyp: Step("q9_1", ph=_THE, x="vb"),
                  "[(ix)(ph x)] . ps(ix)(ph x) from ph x . <->_x . x = b and ps b: *14.01 with *10.24"),
    "ded-desc": (["|- ( h -> ( desc ph ps ) )", f"|- ( ( h /\\ ( {_VB} /\\ ( ps vb ) ) ) -> q )"], "|- ( h -> q )",
                 lambda hyp: Step("ded-ex", [hyp(1), hyp(2)], h="h", ph=_THE, y="vb", q="q"),
                 "the use of [(ix)(ph x)] . ps(ix)(ph x): *14.01 with ded-ex"),
    "descex-from": ([], f"|- ( {_VB} -> ( descex ph ) )", lambda hyp: Step("q9_1", ph=_EXISTS, x="vb"),
                    "E!(ix)(ph x) from ph x . <->_x . x = b: *14.02 with *10.24"),
    "ded-descex": (["|- ( h -> ( descex ph ) )", f"|- ( ( h /\\ {_VB} ) -> q )"], "|- ( h -> q )",
                   lambda hyp: Step("ded-ex", [hyp(1), hyp(2)], h="h", ph=_EXISTS, y="vb", q="q"),
                   "the use of E!(ix)(ph x): *14.02 with ded-ex"),
}
_IS_B, _WHICH = f"( desc ph {_is('vb', 'y')} )", f"( {_VB} /\\ ( vb = vc ) )"
LEMMAS = {
    "only-sat": ([], f"|- ( {_VB} -> ( ph vb ) )",
                 lambda hyp: _hyp(_VB, lambda g: g[0].inst("vb").iff_mpr(_refl(g, "vb"))), "from ph x . <->_x . x = b, ph b"),
    "only-ident": ([], f"|- ( {_WHICH} -> {_only('vc')} )",
                   lambda hyp: _hyp(_WHICH, lambda g: gen(equiv(
                       g, "( ph m )", "( m = vc )",
                       lambda h: _trans(g[0].left().inst("m").under(h).iff_mp(h[1]), g[0].right()),
                       lambda h: g[0].left().inst("m").under(h).iff_mpr(_trans(h[1], _sym(g[0].right())))), "m")),
                   "in ph x . <->_x . x = b, c for b if b = c"),
    "only-desc": ([], f"|- ( {_VB} <-> {_IS_B} )",
                  lambda hyp: asserted_iff(_VB, _IS_B, lambda g: _descr(g[0], _refl(g, "vb"), _IS_B),
                                           lambda g: _described(g[0], "m", lambda h, o, e: _moved(o, e))),
                  "ph x . <->_x . x = b if and only if (ix)(ph x) = b: the first equivalence of *14.202"),
    "desc2-from": ([], f"|- ( {_AT_BC} -> ( desc2 ph ps ph2 ) )",
                   lambda hyp: _hyp(_AT_BC, lambda g: _descr(g[0].left().left(), _descr(
                       g[0].left().right(), g[0].right(), "( desc ps ( ph2 vb ) )"), "( desc2 ph ps ph2 )")),
                   "f{(ix)(ph x), (ix)(ps x)} from ph x . <->_x . x = b, ps x . <->_x . x = c and f(b, c)"),
    "ded-desc2": (["|- ( h -> ( desc2 ph ps ph2 ) )", f"|- ( ( h /\\ {_AT_BC} ) -> q )"], "|- ( h -> q )", _ded_desc2,
                  "the use of f{(ix)(ph x), (ix)(ps x)}"),
    "desceq-from": ([], f"|- ( {_BOTH_B} -> ( desc2 ph ps {SAME} ) )",
                    lambda hyp: _hyp(_BOTH_B, lambda g: _descr2(
                        g[0].left(), g[0].right(), _refl(g, "vb"), f"( desc2 ph ps {SAME} )")),
                    "(ix)(ph x) = (ix)(ps x) from ph x . <->_x . x = b and ps x . <->_x . x = b"),
    "desceq-to": ([], f"|- ( ( desc2 ph ps {SAME} ) -> ( ex ( \\ vb . {_BOTH_B} ) ) )",
                  lambda hyp: _hyp(f"( desc2 ph ps {SAME} )", lambda g: _described2(
                      g[0], "m", "n", lambda h, o, q, e: ex_intro(both(o, _moved(q, _sym(e))), "m", f"( ex ( \\ vb . {_BOTH_B} ) )"))),
                  "from (ix)(ph x) = (ix)(ps x), a b such that ph x . <->_x . x = b and ps x . <->_x . x = b"),
    "desc-at": ([], f"|- ( {_VB} -> ( ( desc ph ps ) <-> ( ps vb ) ) )",
                lambda hyp: _hyp(_VB, lambda g: equiv(
                    g, "( desc ph ps )", "( ps vb )",
                    lambda h: _described(h[1], "m", lambda h, o, p: _carry(_one(o, h[0]), "ps", p)),
                    lambda h: _descr(h[0], h[1], "( desc ph ps )"))),
                "*14.242 with its equivalence turned round: under ph x . <->_x . x = b, ps(ix)(ph x) . <-> . ps b"),
    "mem-imp": ([], f"|- ( {_in('x')} -> ( ps x ) )",
                lambda hyp: _hyp(_in("x"), lambda g: ex_elim(g[0], "g!", lambda h: h[1].left().inst("x").iff_mp(
                    h[1].right().as_("( g! x )")))), "half of *20.3: x e. z^(ps z) . -> . ps x"),
    "mem-pred": ([], f"|- ( {_in('x', _class('ps!'))} <-> ( ps! x ) )",
                 lambda hyp: asserted_iff(
                     _in("x", _class("ps!")), "( ps! x )",
                     lambda g: g[0].then(Step("mem-imp", x="x", ps=_class("ps!")), "( ps! x )"),
                     lambda g: ex_intro(both(gen(equiv(g, "( ps! m )", "( ps! m )", lambda h: h[1], lambda h: h[1]), "m"),
                                             g[0].as_("( x e. ps! )")), "ps!", _in("x", _class("ps!")))),
                 "*20.3 at a predicative function"),
}
_TRUE = "( ex ( \\ f! . ( all ( \\ x . ( f! x ) ) ) ) )"


def _true_pred(given, body, holds):
    """Some predicative function is true of every individual: one that is equivalent to `body`, a function of n."""
    def outline(hyp):
        p = _hyp(f"( fiff ( \\ n . {body} ) ( \\ x . ( g! x ) ) )",
                 lambda g: gen(g[0].inst("m").iff_mp(holds(g)), "m", "( all ( \\ x . ( g! x ) ) )"))
        return Step("ax-mp", [given(), Step("q10_11_28-p1", [p], **{
            "ph'": f"( \\ f! . ( fiff ( \\ n . {body} ) ( \\ x . ( f! x ) ) ) )", "ps'": show(read(_TRUE)[1]), "x!": "g!"})])
    return [], "|- " + _TRUE, outline


def _by_comprehension():
    app = Step("lo-app1", x="n", **{"f!": "h!"})
    return Step("cmp-1", [Step("lo-or", [app, Step("lo-neg", [app])])], x="n", **{"f!": "f!"})


# the lemma whose proof differs between the two files
TRUE_PRED = {
    True: _true_pred(lambda: Step("ax-12.1", ph="( \\ n . ( n = n ) )", **{"f!": "f!"}), "( n = n )", lambda g: _refl(g, "m"))
    + ("some predicative function is true of every individual: *12.1 at x = x",),
    False: _true_pred(_by_comprehension, "( ( h! n ) \\/ -. ( h! n ) )",
                      lambda g: _cite(g, "t2_11", "( ( h! m ) \\/ -. ( h! m ) )", p="( h! m )"))
    + ("some predicative function is true of every individual: cmp-1 at h!x v ~h!x",),
}


# ------------------------------------------------------------------------------------------------
# the outlines
# ------------------------------------------------------------------------------------------------
PROOFS = {}
_X, _Y = "( \\ t . ( t = x ) )", "( \\ t . ( t = y ) )"
SYMMETRY = {
    True: _iffs("q13_16", lambda g: _carry(g[0], _X, _refl(g, "x")), lambda g: _carry(g[0], _Y, _refl(g, "y"))),
    False: _iffs("q13_16", lambda g: g[0].then(Step("c13.16", x="x", y="y"), "( y = x )"),
                 lambda g: g[0].then(Step("c13.16", x="y", y="x"), "( x = y )")),
}
PROOFS["q13_15"] = lambda: Step("ax-mp", [Step("t2_08", p="p"), gen(imp(Given("( p -> p )"), "( g! x )", lambda h: h[1]), "g!")
                                          .as_("( x = x )").step])
PROOFS["q13_17"] = _implies("q13_17", lambda g: gen(imp(g, "( g! x )", lambda h: h[0].right().inst("g!").mp(
    h[0].left().inst("g!").mp(h[1]))), "g!"))
PROOFS["q13_11"] = _iffs(
    "q13_11",
    lambda g: gen(equiv(g, "( g! x )", "( g! y )", lambda h: h[0].inst("g!").mp(h[1]), lambda h: _sym(h[0]).inst("g!").mp(h[1])), "g!"),
    lambda g: gen(imp(g, "( g! x )", lambda h: h[0].inst("g!").iff_mp(h[1])), "g!"))
PROOFS["q13_183"] = _iffs(
    "q13_183",
    lambda g: gen(equiv(g, "( m = x )", "( m = y )", lambda h: _trans(h[1], h[0]), lambda h: _trans(h[1], _sym(h[0]))), "m"),
    lambda g: g[0].inst("x").iff_mp(_refl(g, "x")))

PROOFS["q13_12"] = _implies("q13_12", lambda g: equiv(
    g, "( ps x )", "( ps y )", lambda h: _carry(h[0], "ps", h[1]), lambda h: _carry(_sym(h[0]), "ps", h[1])))
PROOFS["q13_191"] = _iffs("q13_191", lambda g: g[0].inst("x").mp(_refl(g, "x")),
                          lambda g: gen(imp(g, "( m = x )", lambda h: _carry(_sym(h[1]), "ph", h[0])), "m"))
PROOFS["q13_192"] = _iffs(
    "q13_192",
    lambda g: ex_elim(g[0], "m", lambda h: _carry(_sym(h[1].left().inst("vb").iff_mp(_refl(h, "vb"))), "ps", h[1].right())),
    lambda g: ex_intro(both(gen(equiv(g, "( n = vb )", "( n = vb )", lambda h: h[1], lambda h: h[1]), "n"), g[0]),
                       "vb", _two("q13_192")[0]))
PROOFS["q13_195"] = _iffs("q13_195", lambda g: ex_elim(g[0], "m", lambda h: _carry(h[1].left(), "ph", h[1].right())),
                          lambda g: ex_intro(both(_refl(g, "x"), g[0]), "x", _two("q13_195")[0]))
PROOFS["q13_21"] = _iffs(
    "q13_21", lambda g: g[0].inst("x", "y").mp(both(_refl(g, "x"), _refl(g, "y"))),
    lambda g: gen2(imp(g, "( ( m = x ) /\\ ( n = y ) )",
                       lambda h: _carry2(_sym(h[1].left()), _sym(h[1].right()), h[0])), "m", "n"))
PROOFS["q13_22"] = _iffs(
    "q13_22",
    lambda g: ex_elim(g[0], "m", lambda h: ex_elim(h[1], "n", lambda h: _carry2(
        h[2].left().left(), h[2].left().right(), h[2].right()))),
    lambda g: ex_intro(ex_intro(both(both(_refl(g, "x"), _refl(g, "y")), g[0]), "y", (
        "( ex ( \\ w . ( ( ( x = x ) /\\ ( w = y ) ) /\\ ( ( ph2 x ) w ) ) ) )")), "x", _two("q13_22")[0]))

PROOFS["q14_111"] = _iffs(
    "q14_111",
    lambda g: _described2(g[0], "m", "n", lambda h, o, q, r: ex_intro(ex_intro(both(both(q, o), r), "m", (
        f"( ex ( \\ o . ( ( {_only('n')} /\\ {_only('o', 'ps')} ) /\\ ( ( ph2 n ) o ) ) ) )")), "n", _two("q14_111")[1])),
    lambda g: ex_elim(g[0], "m", lambda h: ex_elim(h[1], "n", lambda h: _descr2(
        h[2].left().right(), h[2].left().left(), h[2].right(), _two("q14_111")[0]))))
PROOFS["q14_113"] = _iffs(
    "q14_113", lambda g: _described2(g[0], "m", "n", lambda h, o, q, r: _descr2(q, o, r, _two("q14_113")[1])),
    lambda g: _described2(g[0], "m", "n", lambda h, o, q, r: _descr2(q, o, r, _two("q14_113")[0])))
PROOFS["q14_12"] = _implies("q14_12", lambda g: gen2(imp(g, "( ( ph m ) /\\ ( ph n ) )", lambda h: ex_elim(
    h[0], "o", lambda h: _trans(h[2].inst("m").iff_mp(h[1].left()), _sym(h[2].inst("n").iff_mp(h[1].right()))))), "m", "n"))
PROOFS["q14_121"] = _implies("q14_121", lambda g: g[0].right().inst("vb").iff_mp(_sat(g[0].left())))


def _only_from(h, f, p):
    """φx . ≡ₓ . x = b from p, φb, and f(h, φn), which proves n = b"""
    b = p.concl[1]
    return gen(equiv(h, "( ph n )", f"( n = {b} )", lambda h: f(h, h[-1]), lambda h: _carry(_sym(h[-1]), "ph", p)), "n")


_IN = f"( fimp ph {_is('vb')} )"
PROOFS["q14_122"] = _chain(
    _iff(_VB, f"( {_IN} /\\ ( ph vb ) )",
         lambda g: both(gen(imp(g, "( ph n )", lambda h: h[0].inst("n").iff_mp(h[1])), "n", _IN), _sat(g[0])),
         lambda g: _only_from(g, lambda h, p: h[0].left().inst("n").mp(p), g[0].right())),
    _iff(f"( {_IN} /\\ ( ph vb ) )", f"( {_IN} /\\ ( ex ph ) )",
         lambda g: both(g[0].left(), ex_intro(g[0].right(), "vb", "( ex ph )")),
         lambda g: both(g[0].left(), ex_elim(g[0].right(), "m", lambda h: _carry(h[0].left().inst("m").mp(h[1]), "ph", h[1])))))


def _only2_from(h, f, p):
    """φ(z, w) . ≡_{z,w} . z = x . w = y from p, φ(x, y), and f(h, φ(m, n)), which proves m = x . n = y"""
    (_, x), y = p.concl
    r = equiv(h, "( ( ph2 m ) n )", f"( ( m = {x} ) /\\ ( n = {y} ) )", lambda h: f(h, h[-1]),
              lambda h: _carry2(_sym(h[-1].left()), _sym(h[-1].right()), p))
    return gen2(r, "m", "n")


_ONLY2, _IN2 = f"( fiff2 ph2 {PAIR} )", f"( fimp2 ph2 {PAIR} )"
PROOFS["q14_123"] = _chain(
    _iff(_ONLY2, f"( {_IN2} /\\ ( ( ph2 x ) y ) )",
         lambda g: both(gen2(imp(g, "( ( ph2 m ) n )", lambda h: h[0].inst("m", "n").iff_mp(h[1])), "m", "n"),
                        g[0].inst("x", "y").iff_mpr(both(_refl(g, "x"), _refl(g, "y")))),
         lambda g: _only2_from(g, lambda h, p: h[0].left().inst("m", "n").mp(p), g[0].right())),
    _iff(f"( {_IN2} /\\ ( ( ph2 x ) y ) )", f"( {_IN2} /\\ ( ex2 ph2 ) )",
         lambda g: both(g[0].left(), ex_intro(ex_intro(g[0].right(), "y", "( ex ( ph2 x ) )"), "x", "( ex2 ph2 )")),
         lambda g: both(g[0].left(), ex_elim(g[0].right(), "o", lambda h: ex_elim(h[1], "d", lambda h: (
             lambda e: _carry2(e.left(), e.right(), h[2]))(h[0].left().inst("o", "d").mp(h[2])))))))


def _pairs_are_one(h):
    """The second half of ✱14·124, from h[2]: φ(z, w) . ≡_{z,w} . z = m . w = n"""
    def ends(h):
        p, q = h[2].inst("o", "d").iff_mp(h[-1].left()), h[2].inst("va", "vc").iff_mp(h[-1].right())
        return both(_trans(p.left(), _sym(q.left())), _trans(p.right(), _sym(q.right())))
    return functools.reduce(gen, ("d", "o"), gen2(imp(h, "( ( ( ph2 o ) d ) /\\ ( ( ph2 va ) vc ) )", ends), "va", "vc"))


PROOFS["q14_124"] = _iffs(
    "q14_124",
    lambda g: ex_elim(g[0], "m", lambda h: ex_elim(h[1], "n", lambda h: both(
        ex_intro(ex_intro(h[2].inst("m", "n").iff_mpr(both(_refl(h, "m"), _refl(h, "n"))), "n", "( ex ( ph2 m ) )"), "m",
                 "( ex2 ph2 )"), _pairs_are_one(h)))),
    lambda g: ex_elim(g[0].left(), "g", lambda h: ex_elim(h[1], "l", lambda h: ex_intro(ex_intro(
        _only2_from(h, lambda h, p: h[0].right().inst("m", "n", "g", "l").mp(both(p, h[2])), h[2]), "l",
        f"( ex ( \\ y . ( fiff2 ph2 {PAIR.replace('x', 'g')} ) ) )"), "g", _two("q14_124")[0]))))

PROOFS["q14_131"] = _iffs("q14_131", *[lambda g: _equal(g[0], "m", lambda h, o, q: _equals(q, o))] * 2)
PROOFS["q14_142"] = _implies("q14_142", lambda g: _described(g[0].left(), "m", lambda h, o, e: _equal(
    h[0].right(), "n", lambda h, p, q: _descr(q, _trans(e, _one(o, p)), _two("q14_142")[1]))))
PROOFS["q14_144"] = _implies("q14_144", lambda g: _equal(g[0].left(), "m", lambda h, o, q: _equal(
    h[0].right(), "n", lambda h, p, r: _equals(o, _moved(r, _one(p, q))))))
PROOFS["q14_15"] = _implies("q14_15", lambda g: _at(_the_is(g[0]), "ps"))
PROOFS["q14_16"] = _implies("q14_16", lambda g: _equal(g[0], "m", lambda h, o, q: equiv(
    h, "( desc ph ch )", "( desc ps ch )",
    lambda h: _described(h[-1], "n", lambda h, p, r: _descr(_moved(q, _one(o, p)), r, "( desc ps ch )")),
    lambda h: _described(h[-1], "n", lambda h, p, r: _descr(_moved(o, _one(q, p)), r, "( desc ph ch )")))))


def _is_b(g, has):
    """(℩x)(φx) = b, has(h, ψ, p) being ψ!(℩x)(φx) from p, ψ!b. A predicative function true of everything is true of b,
    so (℩x)(φx) exists; let it be m. Every ψ! true of b is true of m, so b = m."""
    def b_is(h, o):
        return gen(imp(h, "( g! vb )", lambda h: _described(has(h, "g!", h[-1]), "n", lambda h, q, r: _one(q, o).inst(
            "g!").mp(r))), "g!", "( vb = m )")
    return ex_elim(_cite(g, "true-pred", _TRUE), "h!", lambda h: _described(
        has(h, "h!", h[-1].inst("vb")), "m", lambda h, o, _: _is_the(_moved(o, _sym(b_is(h, o))))))


_G_THE = f"( desc ph {_class('g!')} )"
PROOFS["q14_17"] = _iffs(
    "q14_17",
    lambda g: gen(equiv(g, _G_THE, "( g! vb )",
                        lambda h: _described(h[1], "m", lambda h, o, r: _one(o, _the_is(h[0])).inst("g!").mp(r)),
                        lambda h: _descr(_the_is(h[0]), h[1], _G_THE)), "g!"),
    lambda g: _is_b(g, lambda h, v, p: h[0].inst(v).iff_mpr(p)))
PROOFS["q14_171"] = _iffs(
    "q14_171", lambda g: gen(imp(g, "( g! vb )", lambda h: _descr(_the_is(h[0]), h[1], _G_THE)), "g!"),
    lambda g: _is_b(g, lambda h, v, p: h[0].inst(v).mp(p)))
PROOFS["q14_18"] = _implies("q14_18", lambda g: imp(g, "( all ps )", lambda h: ex_elim(
    h[0], "m", lambda h: _descr(h[2], h[1].inst("m"), "( desc ph ps )"))))
_TURNED, _B_IS = "( fiff ph ( \\ x . ( vb = x ) ) )", "( desc ph ( \\ y . ( vb = y ) ) )"


def _turn(p):
    """φx . ≡ₓ . x = b from φx . ≡ₓ . b = x"""
    return gen(equiv(p.given, "( ph m )", "( m = vb )", lambda h: _sym(p.under(h).inst("m").iff_mp(h[-1])),
                     lambda h: p.under(h).inst("m").iff_mpr(_sym(h[-1]))), "m")


def _turned(o):
    """φx . ≡ₓ . b = x from φx . ≡ₓ . x = b"""
    return gen(equiv(o.given, "( ph m )", "( vb = m )", lambda h: _sym(o.under(h).inst("m").iff_mp(h[-1])),
                     lambda h: o.under(h).inst("m").iff_mpr(_sym(h[-1]))), "m")


PROOFS["q14_202"] = _chain(
    lambda: Step("only-desc", ph="ph", vb="vb"),
    _iff(_IS_B, _TURNED, lambda g: _turned(_the_is(g[0])), lambda g: _is_the(_turn(g[0]))),
    _iff(_TURNED, _B_IS, lambda g: _descr(_turn(g[0]), _refl(g, "vb"), _B_IS),
         lambda g: _described(g[0], "n", lambda h, o, e: _turned(_moved(o, _sym(e))))))
PROOFS["q14_203"] = _iffs(
    "q14_203",
    lambda g: both(ex_elim(g[0], "m", lambda h: ex_intro(_sat(h[1]), "m", "( ex ph )")),
                   g[0].then(Step("q14_12", ph="ph"), _two("q14_12")[1])),
    lambda g: ex_elim(g[0].left(), "m", lambda h: ex_intro(_only_from(
        h, lambda h, p: h[0].right().inst("n", "m").mp(both(p, h[1])), h[1]), "m", "( descex ph )")))
PROOFS["q14_204"] = _iffs(
    "q14_204", lambda g: ex_elim(g[0], "m", lambda h: ex_intro(_is_the(h[1]), "m", _two("q14_204")[1])),
    lambda g: ex_elim(g[0], "m", lambda h: ex_intro(_the_is(h[1]), "m", "( descex ph )")))
PROOFS["q14_205"] = _iffs(
    "q14_205",
    lambda g: _described(g[0], "m", lambda h, o, p: ex_intro(both(_descr(o, _refl(h, "m"), _B_IS.replace("vb", "m")), p),
                                                             "m", _two("q14_205")[1])),
    lambda g: ex_elim(g[0], "m", lambda h: _described(h[1].left(), "n", lambda h, o, e: _descr(
        _moved(o, _sym(e)), h[1].right(), "( desc ph ps )"))))
PROOFS["q14_22"] = _iffs("q14_22", lambda g: ex_elim(g[0], "m", lambda h: _descr(h[1], _sat(h[1]), "( desc ph ph )")),
                         lambda g: _described(g[0], "m", lambda h, o, p: ex_intro(o, "m", "( descex ph )")))
_N_IS = _B_IS.replace("vb", "n")
PROOFS["q14_241"] = _implies("q14_241", lambda g: ex_elim(g[0], "m", lambda h: gen(equiv(
    h, "( ph n )", _N_IS, lambda h: _descr(h[1], h[1].inst("n").iff_mp(h[2]), _N_IS),
    lambda h: _described(h[2], "o", lambda h, o, e: o.inst("n").iff_mpr(e))), "n")))


def _q14_26(h):
    """✱14·26 under φx . ≡ₓ . x = m, h[1]"""
    a, some = _at(h[1], "ps"), show(read(STATEMENTS["q14_26"].formula)[2][0][0])
    return both(
        equiv(h, some, "( desc ph ps )",
              lambda h: ex_elim(h[2], "n", lambda h: a.under(h).iff_mpr(_carry(
                  h[1].inst("n").iff_mp(h[3].left()), "ps", h[3].right()))),
              lambda h: ex_intro(both(_sat(h[1]), a.iff_mp(h[2])), "m", some)),
        equiv(h, "( desc ph ps )", "( fimp ph ps )",
              lambda h: gen(imp(h, "( ph n )", lambda h: _carry(_sym(h[1].inst("n").iff_mp(h[3])), "ps", a.iff_mp(h[2]))), "n"),
              lambda h: _descr(h[1], h[2].inst("m").mp(_sat(h[1])), "( desc ph ps )")))


PROOFS["q14_26"] = _implies("q14_26", lambda g: ex_elim(g[0], "m", _q14_26))
PROOFS["q14_27"] = _implies("q14_27", lambda g: ex_elim(g[0], "m", lambda h: equiv(
    h, "( fiff ph ps )", f"( desc2 ph ps {SAME} )",
    lambda h: _equals(h[1], gen(_on(_back(h[2].inst("n")), h[1].inst("n")), "n")),
    lambda h: _equal(h[2], "o", lambda h, o, q: gen(_on(o.inst("n"), _back(q.inst("n"))), "n")))))
_NOT_CH = "( \\ y . -. ( ch y ) )"
PROOFS["q14_32"] = _iffs(
    "q14_32", lambda g: ex_elim(g[0], "m", lambda h: _on(_at(h[1], _NOT_CH), _back(_negated(_at(h[1], "ch"))))),
    lambda g: (lambda exists: cases(g[0], lambda h: exists(h[1]), lambda h: exists(h[0].iff_mpr(h[1])), "( desc ph ch )"))(
        lambda p: _described(p, "m", lambda h, o, _: ex_intro(o, "m", "( descex ph )"))))
_P_CH = "( \\ y . ( p <-> ( ch y ) ) )"
PROOFS["q14_332"] = _implies("q14_332", lambda g: ex_elim(g[0], "m", lambda h: equiv(
    h, f"( desc ph {_P_CH} )", "( p <-> ( desc ph ch ) )",
    lambda h: _on(_at(h[1], _P_CH).iff_mp(h[2]), _back(_at(h[1], "ch"))),
    lambda h: _at(h[1], _P_CH).iff_mpr(_on(h[2], _at(h[1], "ch"))))))

PROOFS["q20_11"] = _implies("q20_11", lambda g: equiv(
    g, "( cls ph' ps )", "( cls ph' ch )",
    lambda h: ex_elim(h[1], "g!", lambda h: ex_intro(both(gen(_on(h[2].left().inst("m"), h[0].inst("m")), "m"),
                                                          h[2].right()), "g!", "( cls ph' ch )")),
    lambda h: ex_elim(h[1], "g!", lambda h: ex_intro(both(gen(_on(h[2].left().inst("m"), _back(h[0].inst("m"))), "m"),
                                                          h[2].right()), "g!", "( cls ph' ps )"))))
_AT_H = "( cls {} ( \\ z . ( h! z ) ) )"
PROOFS["q20_111"] = _implies("q20_111", lambda g: gen(equiv(
    g, _AT_H.format("ph'"), _AT_H.format("ps'"),
    lambda h: ex_elim(h[1], "g!", lambda h: ex_intro(both(h[2].left(), h[0].inst("g!").iff_mp(h[2].right())), "g!",
                                                     _AT_H.format("ps'"))),
    lambda h: ex_elim(h[1], "g!", lambda h: ex_intro(both(h[2].left(), h[0].inst("g!").iff_mpr(h[2].right())), "g!",
                                                     _AT_H.format("ph'")))), "h!"))
PROOFS["q20_12"] = lambda: Step("ax-mp", [Step("ax-12.1", ph="ps", **{"f!": "f!"}), Step("q10_11_28-p1", [_hyp(
    "( fiff ps ( \\ x . ( g! x ) ) )", lambda g: both(gen(_back(g[0].inst("m")), "m", "( fiff ( \\ x . ( g! x ) ) ps )"), g[0].then(
        Step("q20_11", ps="ps", ch=_class("g!"), **{"ph'": "ph'"}), f"( ( cls ph' ps ) <-> ( cls ph' {_class('g!')} ) )")))],
    **{"ph'": "( \\ f! . ( fiff ps ( \\ x . ( f! x ) ) ) )", "ps'": show(read(STATEMENTS["q20_12"].formula)[1]), "x!": "g!"})])
PROOFS["q20_3"] = _iffs(
    "q20_3", lambda g: g[0].then(Step("mem-imp", x="x", ps="ps"), "( ps x )"),
    lambda g: ex_elim(_cite(g, "ax-12.1", "( ex ( \\ f! . ( fiff ps ( \\ x . ( f! x ) ) ) ) )", ph="ps", **{"f!": "f!"}), "g!",
                      lambda h: ex_intro(both(gen(_back(h[1].inst("m")), "m"), h[1].inst("x").iff_mp(h[0]).as_("( x e. g! )")),
                                         "g!", _in("x"))))
PROOFS["q20_34"] = _iffs(
    "q20_34",
    lambda g: gen(imp(g, _in("x", _class("g!")), lambda h: _in_pred(h, "y", "g!").iff_mpr(h[0].inst("g!").mp(
        _in_pred(h, "x", "g!").iff_mp(h[1])))), "g!"),
    lambda g: gen(imp(g, "( g! x )", lambda h: _in_pred(h, "y", "g!").iff_mp(h[0].inst("g!").mp(
        _in_pred(h, "x", "g!").iff_mpr(h[1])))), "g!"))
PROOFS["q20_35"] = _iffs(
    "q20_35",
    lambda g: gen(_on(_in_pred(g, "x", "g!"), _whole(g, "q13_11").iff_mp(g[0]).inst("g!"), _back(_in_pred(g, "y", "g!"))), "g!"),
    lambda g: _whole(g, "q13_11").iff_mpr(gen(_on(
        _back(_in_pred(g, "x", "g!")), g[0].inst("g!"), _in_pred(g, "y", "g!")), "g!")))


def _scope(f, k, same):
    """( desc ph f ) <-> ( desc ph k ), same(h, m) being f(m) ≡ k(m)"""
    a, b = f"( desc ph {f} )", f"( desc ph {k} )"
    return _iff(a, b, lambda g: _described(g[0], "m", lambda h, o, p: _descr(o, same(h, "m").iff_mp(p), b)),
                lambda g: _described(g[0], "m", lambda h, o, p: _descr(o, same(h, "m").iff_mpr(p), a)))


def _the_in(v):
    """(℩x)(φx) ∈ ẑ(v!z)"""
    return f"( desc ph ( \\ y . {_in('y', _class(v))} ) )"


LEMMAS["the-mem-pred"] = (
    [], f"|- ( {_the_in('ps!')} <-> ( desc ph {_class('ps!')} ) )",
    lambda hyp: _scope(f"( \\ y . {_in('y', _class('ps!'))} )", _class("ps!"), lambda h, m: _in_pred(h, m, "ps!"))(),
    "*20.5 at a predicative function")
PROOFS["q20_5"] = _scope(f"( \\ y . {_in('y')} )", "ps", lambda h, m: _whole(h, "q20_3", x=m))


def _q20_51(g):
    """(℩x)(φx) ∈ ẑ(g!z) . ≡ . g!(℩x)(φx)"""
    return _cite(g, "the-mem-pred", f"( {_the_in('g!')} <-> {_G_THE} )", ph="ph", **{"ps!": "g!"})


PROOFS["q20_51"] = _iffs(
    "q20_51",
    lambda g: gen(_on(_q20_51(g), _whole(g, "q14_17").iff_mp(g[0]).inst("g!"), _back(_in_pred(g, "vb", "g!"))), "g!"),
    lambda g: _whole(g, "q14_17").iff_mpr(gen(_on(_back(_q20_51(g)), g[0].inst("g!"), _in_pred(g, "vb", "g!")), "g!")))
PROOFS["q20_52"] = _iffs(
    "q20_52",
    lambda g: ex_elim(_whole(g, "q14_204").iff_mp(g[0]), "m", lambda h: ex_intro(
        _whole(h, "q20_51", vb="m").iff_mp(h[1]), "m", _two("q20_52")[1])),
    lambda g: _whole(g, "q14_204").iff_mpr(ex_elim(g[0], "m", lambda h: ex_intro(
        _whole(h, "q20_51", vb="m").iff_mpr(h[1]), "m", _two("q14_204")[1]))))

# what is written, in order: a rule or lemma where it is first used
ORDER = ["ded-a", "ded-mp", "ded-iff", "ded-iffr", "ded-iffi", "ded-cases", "ded-ex", "ded-ex-p1", "some-p1", "fiff-at", "ded-fiff",
         "fiff2-at", "fimp2-at", "ded-fiff2", "ded-fimp2", "ident-at", "bt-ident-l", "bt-ident-r", "q13_11", "q13_12", "q13_15", "q13_16", "q13_17", "q13_183", "q13_191", "q13_192",
         "q13_195", "q13_21", "q13_22", "desc-from", "ded-desc", "descex-from", "ded-descex", "only-sat", "only-ident", "only-desc",
         "desc2-from", "ded-desc2", "desceq-from", "desceq-to", "q14_111", "q14_113", "q14_12", "q14_121", "q14_122", "q14_123",
         "q14_124", "q14_131", "q14_142", "q14_144", "desc-at", "q14_15", "q14_16", "true-pred", "q14_17", "q14_171", "q14_18", "q14_202",
         "q14_203", "q14_204", "q14_205", "q14_22", "q14_241", "q14_26", "q14_27", "q14_32", "q14_332", "q20_11", "q20_111", "q20_12",
         "mem-imp", "mem-pred", "q20_3", "q20_34", "q20_35", "q20_5", "the-mem-pred", "q20_51", "q20_52"]
_FIRST = {"q13_11": ["q13_15", "q13_16", "q13_17"]}            # written before the proposition named, against the order of the print


def labels(reducibility):
    """What the part of the file with, or without, the axiom proves, in the order it is written."""
    out = []
    for lab in ORDER:
        out += [x for x in _FIRST.get(lab, []) + [lab] if x not in out]
    gone = set() if reducibility else {*BY_REDUCIBILITY, "desc-at", "q13_15"}
    return [lab for lab in out if lab not in gone]


def entry(label, reducibility):
    """(hypotheses, statement, outline, comment without PM's words) of a theorem"""
    if label == "true-pred":
        return TRUE_PRED[reducibility]
    if label in STATEMENTS:
        proof = SYMMETRY[reducibility] if label == "q13_16" else PROOFS[label]
        return [], STATEMENTS[label].statement, lambda hyp: proof(), ""
    return (RULES.get(label) or LEMMAS[label])


# ------------------------------------------------------------------------------------------------
# back to ✱13·101 from each of BY_REDUCIBILITY
# ------------------------------------------------------------------------------------------------
_ONE = "( \\ t . ( t = {} ) )"                              # t = x, a function of t
_ONE_PS = "( \\ t . ( ( t = x ) /\\ ( ps t ) ) )"           # t = x . ψt
_ONE_PS2 = "( \\ k . ( \\ vd . ( ( ( k = x ) /\\ ( vd = x ) ) /\\ ( ps k ) ) ) )"
_PS2 = "( \\ k . ( \\ vd . ( ps k ) ) )"


def _same(g, b, c, e):
    """x = b . ≡ₓ . x = c from b = c"""
    return gen(equiv(g, f"( n = {b} )", f"( n = {c} )", lambda h: _trans(h[-1], e.under(h)),
                     lambda h: _trans(h[-1], _sym(e.under(h)))), "n")


def _find(p):
    """From E!(℩t)(t = x . ψt), with x = y (hypothesis 0) and ψx (1): ψy"""
    def go(h):
        x_is_m = h[-1].inst("x").iff_mp(both(_refl(h, "x"), h[1]))
        return h[-1].inst("y").iff_mpr(_trans(_sym(h[0]), x_is_m)).right()
    return ex_elim(p, "m", go)


def _not_psy(h, f):
    """ψy, f giving ψy from ∼ψy"""
    return cases(h[0], lambda h: h[-1], f, "( ps y )").under(h)


def _some2(h, p):
    return ex_intro(ex_intro(p, "x", f"( ex ( {_ONE_PS2} x ) )"), "x", f"( ex2 {_ONE_PS2} )")


def _from_14_123(h):
    pair = both(both(_refl(h, "x"), _refl(h, "x")), h[1])
    only = gen2(imp(h, f"( ( {_ONE_PS2} m ) n )", lambda h: h[-1].left()), "m", "n")
    return _whole(h, "q14_123", ph2=_ONE_PS2, x="x", y="x").left().iff_mpr(both(only, pair)).inst("y", "x").iff_mpr(
        both(_sym(h[0]), _refl(h, "x"))).right()


def _from_14_124(h):
    pair = both(both(_refl(h, "x"), _refl(h, "x")), h[1])
    f = f"( ( {_ONE_PS2} o ) d )", f"( ( {_ONE_PS2} va ) vc )"
    unique = imp(h, f"( {f[0]} /\\ {f[1]} )", lambda h: (lambda p, q: both(
        _trans(p.left(), _sym(q.left())), _trans(p.right(), _sym(q.right()))))(h[-1].left().left(), h[-1].right().left()))
    unique = functools.reduce(gen, ("d", "o"), gen2(unique, "va", "vc"))

    def go(h):
        e = h[-1].inst("x", "x").iff_mp(pair.under(h))
        return h[-1].inst("y", "x").iff_mpr(both(_trans(_sym(h[0]), e.left()), e.right())).right()
    return ex_elim(_whole(h, "q14_124", ph2=_ONE_PS2).iff_mpr(both(_some2(h, pair), unique)), "m",
                   lambda h: ex_elim(h[-1], "n", go))


def _from_14_32(h, get):
    """From a hypothesis under which the scope of ∼ψ(℩t)(t = x) does not matter: if ∼ψy, then ∼ψ(℩t)(t = x), which ψx
    refutes; `get`(h, ∼ψy, φx . ≡ₓ . x = y) proves ∼ψ(℩t)(t = x)."""
    here = _same(h, "x", "x", _refl(h, "x"))
    return _not_psy(h, lambda h: _absurd(get(h, h[-1], _same(h, "x", "y", h[0])),
                                         _descr(here.under(h), h[1], f"( desc {_ONE.format('x')} ps )"), "( ps y )"))


def _q14_332(h, no, there):
    false, here = "-. ( ps x )", _ONE.format("x")
    both_false = both(h[1].then(Step("t2_12", p="( ps x )"), "-. -. ( ps x )"), no).then(
        Step("t5_21", p=false, q="( ps y )"), f"( {false} <-> ( ps y ) )")
    exists = ex_intro(there, "y", f"( descex {here} )")
    eqv = _whole(h, "q14_332", p=false, ph=here, ch="ps").mp(exists)
    wide = _descr(there, both_false, show(eqv.concl[0]))
    return _back(eqv.iff_mp(wide)).then(Step("qiffMp", [Step("t4_11", p=f"( desc {here} ps )", q=false)]),
                                        f"( -. ( desc {here} ps ) <-> -. {false} )").iff_mpr(
        h[1].then(Step("t2_12", p="( ps x )"), f"-. {false}"))


def _q14_32(h, no, there):
    here = _ONE.format("x")
    eqv = _whole(h, "q14_32", ph=here, ch="ps").iff_mp(ex_intro(there, "y", f"( descex {here} )"))
    return eqv.iff_mp(_descr(there, no, show(eqv.concl[0])))


def _member_y(h, p):
    """ψy from p, x ∈ ẑ(ψz)"""
    return ex_elim(p, "g!", lambda h: h[-1].left().inst("y").iff_mp(h[0].inst("g!").mp(h[-1].right().as_("( g! x )"))))


def _from_20_5(h):
    here = _ONE.format("x")
    there = _same(h, "x", "x", _refl(h, "x"))
    p = _whole(h, "q20_5", ph=here, ps="ps").iff_mpr(_descr(there, h[1], f"( desc {here} ps )"))
    return _described(p, "m", lambda h, o, r: ex_elim(r, "g!", lambda h: h[-1].left().inst("y").iff_mp(_trans(
        _one(o, there), h[0]).inst("g!").mp(h[-1].right().as_("( g! m )")))))


# each proves ψy from x = y (h[0]) and ψx (h[1]) by one citation of the proposition, assumed of every function
BACK = {
    "q13_12": lambda h: _whole(h, "q13_12").mp(h[0]).iff_mp(h[1]),
    "q13_191": lambda h: _whole(h, "q13_191", ph="ps").iff_mpr(h[1]).inst("y").mp(_sym(h[0])),
    "q13_192": lambda h: _whole(h, "q13_192", vb="y").iff_mp(ex_intro(
        both(_same(h, "y", "x", _sym(h[0])), h[1]), "x", (
            f"( ex ( \\ m . ( ( fiff {_is('y', 'n')} {_is('m', 'n')} ) /\\ ( ps m ) ) ) )"))),
    "q13_195": lambda h: _whole(h, "q13_195", ph="ps", x="y").iff_mp(ex_intro(
        both(h[0], h[1]), "x", "( ex ( \\ z . ( ( z = y ) /\\ ( ps z ) ) ) )")),
    "q13_21": lambda h: _whole(h, "q13_21", ph2=_PS2, x="x", y="x").iff_mpr(h[1]).inst("y", "x").mp(
        both(_sym(h[0]), _refl(h, "x"))),
    "q13_22": lambda h: _whole(h, "q13_22", ph2=_PS2, x="y", y="y").iff_mp(ex_intro(ex_intro(
        both(both(h[0], _refl(h, "y")), h[1]), "y", "( ex ( \\ w . ( ( ( x = y ) /\\ ( w = y ) ) /\\ ( ps x ) ) ) )"), "x",
        "( ex2 ( \\ z . ( \\ w . ( ( ( z = y ) /\\ ( w = y ) ) /\\ ( ps z ) ) ) ) )")),
    "q14_122": lambda h: _whole(h, "q14_122", ph=_ONE_PS, vb="x").left().iff_mpr(both(gen(imp(
        h, f"( {_ONE_PS} n )", lambda h: h[-1].left()), "n", f"( fimp {_ONE_PS} {_is('x', 'z')} )"),
        both(_refl(h, "x"), h[1]))).inst("y").iff_mpr(_sym(h[0])).right(),
    "q14_123": _from_14_123,
    "q14_124": _from_14_124,
    "q14_15": lambda h: _whole(h, "q14_15", ph=_ONE.format("y"), vb="y").mp(_descr(
        _same(h, "y", "y", _refl(h, "y")), _refl(h, "y"), f"( desc {_ONE.format('y')} {_is('y', 'z')} )")).iff_mp(
        _descr(_same(h, "y", "x", _sym(h[0])), h[1], f"( desc {_ONE.format('y')} ps )")),
    "q14_203": lambda h: _find(_whole(h, "q14_203", ph=_ONE_PS).iff_mpr(both(
        ex_intro(both(_refl(h, "x"), h[1]), "x", f"( ex {_ONE_PS} )"),
        gen2(imp(h, f"( ( {_ONE_PS} m ) /\\ ( {_ONE_PS} n ) )", lambda h: _trans(
            h[-1].left().left(), _sym(h[-1].right().left()))), "m", "n")))),
    "q14_26": lambda h: (lambda p: p.right().iff_mp(p.left().iff_mp(ex_intro(both(_refl(h, "x"), h[1]), "x", show(
        p.concl[0][0])))).inst("y").mp(_sym(h[0])))(_whole(h, "q14_26", ph=_ONE.format("x")).mp(ex_intro(
            _same(h, "x", "x", _refl(h, "x")), "x", f"( descex {_ONE.format('x')} )"))),
    "q14_32": lambda h: _from_14_32(h, _q14_32),
    "q14_332": lambda h: _from_14_32(h, _q14_332),
    "q20_12": lambda h: ex_elim(_whole(h, "q20_12"), "g!", lambda h: h[-1].left().inst("y").iff_mp(h[0].inst("g!").mp(
        h[-1].left().inst("x").iff_mpr(h[1])))),
    "q20_3": lambda h: _member_y(h, _whole(h, "q20_3").iff_mpr(h[1])),
    "q20_5": _from_20_5,
}
Q13_101 = "|- ( ( x = y ) -> ( ( ps x ) -> ( ps y ) ) )"


def _unconditioned(lab):
    """✱13·101 from 13.101-at-…, which may keep x, y and ψ apart: at a new variable for y, which ✱10·11 generalizes and
    ✱10·1 puts back at any y."""
    g = Given("( x = x )")
    p = gen(_cite(g, f"13.101-at-{lab}", "( ( x = k ) -> ( ( ps x ) -> ( ps k ) ) )", x="x", y="k", ps="ps"), "k").inst("y")
    return Step("ax-mp", [Step("q13_15", x="x"), p.step], p="( x = x )", q=Q13_101[3:])


def consequences(text, which):
    """`text`, the file without the axiom, with more in it. "back": each of BY_REDUCIBILITY assumed (`$a`), and ✱13·101
    proved from each alone, as 13.101-by-q13_12 and so on, after 13.101-at-q13_12, which may have a `$d`. "forth": ✱13·101 assumed, and the 14 of BY_REDUCIBILITY that
    belong to ✱13 and ✱14 proved, as in the file with the axiom."""
    if which == "forth":
        text += "\n" + _assumed(text, "q13_101", Q13_101)
        for lab in [x for x in labels(True) if x == "desc-at" or x in BY_REDUCIBILITY and not x.startswith("q20")]:
            text += "\n" + theorem(text, lab, *entry(lab, True)[:3], "")
        return text
    for lab in BY_REDUCIBILITY:
        text += "\n" + _assumed(text, lab, STATEMENTS[lab].statement)
    for lab in BY_REDUCIBILITY:
        text += "\n" + theorem(text, f"13.101-at-{lab}", [], Q13_101, lambda hyp, lab=lab: imp(
            Given("( x = y )"), "( ps x )", BACK[lab]).step, "")
        text += "\n" + theorem(text, f"13.101-by-{lab}", [], Q13_101, lambda hyp, lab=lab: _unconditioned(lab), "")
    return text


def not_proved(base):
    """The propositions of BY_REDUCIBILITY, as pm-ramified.mm states them: label -> (statement, its `$d` pairs)"""
    vartype = read_db(base.read_text(encoding="utf-8")).vartype
    return {lab: (STATEMENTS[lab].statement, sorted(map(tuple, map(sorted, pairs_of(STATEMENTS[lab].formula, vartype)))))
            for lab in BY_REDUCIBILITY}


def _assumed(text, label, stmt):
    pairs = sorted(map(sorted, pairs_of(stmt[3:], read_db(text).vartype)))
    return "${" + "".join(f" $d {a} {b} $." for a, b in pairs) + f"\n  {label} $a {stmt} $. $}}\n"


# ------------------------------------------------------------------------------------------------
# writing
# ------------------------------------------------------------------------------------------------
_ASCII = {"⊢": "|-", "≡": "<->", "⊃": "->", "∼": "~", "∃": "E", "℩": "i", "∈": "e.", "φ": "ph", "ψ": "ps", "χ": "ch", "α": "alpha",
          "ẑ": "z^", "✱": "*", "·": "."}


def in_ascii(printed):
    """PM's formula in the signs of the files' comments."""
    out = ""
    for a, b in zip(printed, printed[1:] + " "):
        word = _ASCII.get(a, a)
        out += word + (" " if a in "φψχα" and (b.isalpha() and b != "℩") else "")
    return out


def comment(label, note, pages, base=""):
    """The comment that stands before a theorem; `pages` gives the page of the print for PM's number."""
    if label not in STATEMENTS:
        return f"$( {label}: {note}. $)"
    s = STATEMENTS[label]
    more = f" {in_ascii(s.note)}" if s.note else ""
    return f"$( {label}: PM {in_ascii(s.number)}, Vol. I (1910) p. {pages[in_ascii(s.number)]}: {in_ascii(s.printed)}{'' if s.printed.endswith('.') else '.'}{more} $)"


def _names(step, db, free, taken):
    """Every variable of a cited statement that the citation does not name gets a name: its own where neither a `$d`
    of the citation nor a real variable of the theorem is against it, or a spare one."""
    seen = set()

    def go(n):
        if not isinstance(n, Step) or id(n) in seen:
            return
        seen.add(id(n))
        a, here = db.labels[n.label], set()
        for v, sort in a.variables().items():
            if sort not in ramified_writer.POOL or v in n.subst:
                continue
            clash = any(v in n.subst.get(u, []) for p in a.dvs if v in p for u in p - {v})
            own = [] if v in free or clash else [v]
            w = next((w for w in own + ramified_writer.POOL[sort] if w not in here and (w in own or w not in taken)), None)
            if w is None:
                raise MMError(f"no spare variable for {v} of {n.label}")
            here.add(w)
            n.subst[v] = [w]
        for h in n.hyps:
            go(h)
    go(step)


def _tokens(step):
    if not isinstance(step, Step):
        return set()
    return set().union(*step.subst.values(), *map(_tokens, step.hyps))


def theorem(text, label, hyps, stmt, outline, note):
    """The text of one theorem, with the comment `note`, its proof the expansion of `outline` over the database `text`.
    MMError if the proof needs a `$d` between variables of the statement that the statement's binders do not give."""
    named = [(f"{label}.{i + 1}", h) for i, h in enumerate(hyps)]
    essential = "".join(f"  {hl} $e {h} $.\n" for hl, h in named)
    db = read_db(f"{text}${{\n{essential}  {label} $p {stmt} $= ? $.\n$}}\n")
    used = {t for t in " ".join([stmt] + hyps).split() if t in db.vartype}
    judgment = isinstance(outline, tuple)                  # beta into a formula, which the writer derives
    step = None if judgment else outline(lambda i: Hyp(f"{label}.{i}"))
    free = used if judgment else used - set().union(*(bound(read(f[3:])) for f in [stmt] + hyps))
    taken = used | {t for t in _tokens(step) if t in db.vartype}
    _names(step, db, free, taken)
    eng = ramified_writer.Eng(db, avoid=used, reserved=used, proving=label)
    if judgment:
        x, y, p = outline
        j = eng.beta(x, y, eng.parse(p))
        step = eng.trans(j, eng.conv(j.rhs, eng.parse(stmt[stmt.index("=Df") + 3:-1]))).step
    b = ramified_writer.CBuilder(db, {hl: h.split() for hl, h in named}, eng)
    rpn, concl = b.build(step)
    if concl != stmt.split():
        j = eng.conv(eng.parse(concl[1:]), eng.parse(stmt.split()[1:]))
        rpn, concl = b.build(Step("cv-mp", [ramified_writer.Built(rpn, concl), j.step]))
    if concl != stmt.split() or b.bad:
        raise MMError(f"{label}: proves {' '.join(concl)}; $d of a variable with itself: {b.bad}")
    want = pairs_of(stmt[3:], db.vartype) if not hyps else set()
    more = [sorted(p) for p in b.dv if p <= used and p not in want and not ramified_writer.cross_sort(p, db.vartype)]
    if more and (label in STATEMENTS or label.startswith("13.101-by-")):
        raise MMError(f"{label}: its proof needs $d {more}, which its statement's binders do not give")
    out = ([note] if note else []) + ["${"] + [f"  $d {' '.join(p)} $." for p in sorted(map(sorted, b.dv | want))]
    mandatory = [m[1] for m in db.labels[label].mand]
    return "\n".join(out) + f"\n{essential}  {label} $p {stmt} $=\n" + ramified_writer.compressed_text(rpn, db, mandatory) + " $.\n$}\n"


def part(text, marker, reducibility, pages):
    """`text` with the part added that begins with the comment opened by `marker`."""
    text += f"""
{marker}. *13, *14 and *20: definitions and theorems, by scripts/pm_mm/ramified_star13_20.py {__version__}. The formula of
   the print stands in the comment of each numbered proposition; it was compared, sign by sign and with its dots, with
   the transcription of the 1910 print (Project Gutenberg #78050), and Lean accepts the statement below it as that of the
   theorem of that name (scripts/pm_mm/ramified_sound.py). The proofs were expanded by a program from outlines written
   for these files. They do not follow the steps PM prints. The rules and lemmas without a number are not PM's. $)
{DEFINITIONS}"""
    for lab in labels(reducibility):
        hyps, stmt, outline, note = entry(lab, reducibility)
        text += "\n" + theorem(text, lab, hyps, stmt, outline, comment(lab, note, pages))
    return text


def problems(db, reducibility):
    """Every way the part's statements in the database differ from this module's: a statement, a hypothesis or a `$d`
    of a numbered proposition, or a theorem that is missing."""
    out = []
    for lab in labels(reducibility):
        hyps, stmt, *_ = entry(lab, reducibility)
        a = db.labels.get(lab)
        if a is None or a.kind != "$p":
            out.append(f"{lab}: not proved in the file")
            continue
        if " ".join(a.toks) != stmt or [" ".join(m[2]) for m in a.essentials] != hyps:
            out.append(f"{lab}: statement {' '.join(a.toks)!r} is not {stmt!r}")
        dvs = {p for p in a.dvs if not ramified_writer.cross_sort(p, a.variables())}
        if lab in STATEMENTS and dvs != pairs_of(stmt[3:], a.variables()):
            out.append(f"{lab}: $d {sorted(map(sorted, dvs))} are not those its binders give")
    return out

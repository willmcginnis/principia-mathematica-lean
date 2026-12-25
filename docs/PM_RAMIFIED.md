# ✱9–✱14 in Metamath, with the axiom of reducibility and without it

Of 36 selected propositions of ✱13 and ✱14, on identity and descriptions, 22 can still be proved when the axiom of
reducibility is replaced by what it says of the simplest formulas only: a formula built from predicative functions of
individuals, with no quantifier over functions, is formally equivalent to a predicative function. We call this
*comprehension at the lowest order*; PM never states it as a proposition. The other 14 have no proof from the
assumptions of the second of the two files described below when their function letters have no stated order. Over those
assumptions, each of the 14, taken as a general statement, is equivalent to ✱13·101, x = y . ⊃ . ψx ⊃ ψy. Thus adding
✱13·101 suffices for all 36, and any one of the 14 gives it back. That agrees with what PM says of the theory of
identity, quoted below.

- **The 14** are ✱13·12·191·192·195·21·22 and ✱14·122·123·124·15·203·26·32·332. In each, a letter φ, ψ or χ stands for a
  function whose order is not stated, and it is for such a letter that the proposition cannot be proved. Where the
  letters stand for formulas built from predicative functions of individuals by ∼, ∨ and quantifiers over individuals and
  over predicative functions of one individual, all 14 can be proved, by [an induction](#what-is-proved-of-13101) that
  is given in words.
- **Classes.** The second file proves six of nine selected propositions of ✱20. The other three, ✱20·12, ✱20·3 and ✱20·5,
  each give ✱13·101 when assumed for every function. Even with ✱13·101 added, none follows, as
  [an infinite structure](#13101-in-place-of-121-with-comprehension) shows, in words.
- **How we know.** Three independent programs check the proofs in the two files. A structure of two individuals
  satisfies every assumption of the second file and refutes all 17 propositions marked "no proof" in
  [the list](#13-14-and-20-one-by-one) ([below](#what-has-no-proof)).

Throughout, **x = y is the identity PM defines in ✱13·01**: (φ) . φ!x ⊃ φ!y, with φ ranging over the predicative
functions of one individual. The 36 are a selection. [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md) asks the same, under
several assumptions about comprehension, of the others whose proofs use the axiom, and finds nine more that fail for such
a letter: ✱13·13·14·193·194·196 and ✱14·242·25·3·331.

**The two files.** They are Metamath databases. A Metamath database is a text file of assumptions, definitions and
proofs, in which every step is written out, so that a short program, a Metamath verifier, can check it. The three
verifiers this repository's CI runs accept both files. Lean, named below, is the proof assistant in which the library of
this repository is written.

- **`metamath/pm-ramified.mm`** has the axiom of reducibility. It proves 119 numbered propositions of Principia
  Mathematica (Vol. I, 1910): those of ✱9–✱11 that this repository proves by ✱10's alternative method, ✱12·1 and
  ✱12·11, which are the axiom, and ✱13·1 and ✱13·101. Their proofs are written from this repository's Lean proofs, and
  the file contains [pm.mm](PM_MM.md), the export of ✱1–✱5. It proves 45 propositions more, the 36 of ✱13 and ✱14 and the
  nine of ✱20, by proofs of its own.
- **`metamath/pm-ramified-compr.mm`**, the second file, has comprehension at the lowest order in place of ✱12·1 and
  ✱12·11. It proves 116 of the 119, all but those two and ✱13·101, and 28 of the 45.

PM says of the first of its two axioms of reducibility, ✱12·1, that it "is also essential to the theory of
identity, if identity is to be defined (as we have done, in ✱13·01); its use in the theory of identity is embodied
in the proof of ✱13·101, below" (p. 175). After ✱13·101, x = y . ⊃ . ψx ⊃ ψy, it adds: "But for this axiom, two
terms x and y might agree in respect of all predicative functions, but not in respect of all non-predicative
functions" (p. 177). What the two files show about this:

- **What holds without reducibility.** With comprehension at the lowest order, if x = y then A(x) ≡ A(y), for
  every formula A built from predicative functions of individuals by ∼, ∨ and quantifiers over individuals and
  over predicative functions of one individual. Such an A is of order 1 or 2 (p. 56), so it need not be
  predicative. This extends Russell's argument for one quantifier over first-order functions (Introduction to
  the second edition, 1925, Vol. I, pp. xxxvii–xxxviii). The file proves the steps, and examples; the induction
  over all A is in words here, with a counterpart proved in Lean ([below](#what-is-proved-of-13101)).
- **What has no proof.** ✱13·101 itself, whose ψ is a letter for a function of no stated order. It has none in
  the second file, nor in the first without ✱12·1; structures of two individuals show it
  ([below](#what-has-no-proof)).
- **What ✱12·11 adds.** With ✱12·11 put back into the second file, ✱12·1 and ✱13·101 still have no proof: the file
  has none of ✱10's rules for quantifiers over predicative functions of two individuals. In Lean, which has those
  rules, with comprehension in either of the two p. 55 styles and an individual given, ✱12·11 for functions of
  individuals gives ✱12·1 for them ([below](#what-1211-gives)).
- **How far that goes.** In the second file the result on ✱13·101 is about the letter. No formula A built as above
  tells x from y when x = y, so this is no example of what p. 177 describes. Whether PM's (φ) . F!(φ!ẑ, x) can be one
  turns on what F! stands for: not if it is a matrix and matrices are granted as predicative, as
  is proved in Lean ([REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md), which asks of each proposition of ✱12–✱25 whether it needs the axiom).

Both files are fragments, at fixed types. Neither has a hierarchy of orders, a type beyond those in the table
below, all of ✱13, ✱14 or ✱20, or anything of ✱9's own method. That a formula
of ✱10 is a theorem exactly when its translation into ✱9 is one, given a variable of every type, is proved in Lean
(`star9_iff_star10_all`, [STAR9_FOUNDATION.md](STAR9_FOUNDATION.md), §12) and is not carried over to these files.

**What is cited and what is ours.** Linsky discusses Russell's argument (*The Evolution of Principia Mathematica*,
2011, pp. 130–132). Comprehension order by order, without reducibility, is stated by Landini (*Russell's Hidden
Substitutional Theory*, 1998, p. 285). This repository's own are the two machine-checked files, the Lean proofs,
the induction over nested quantifiers and the finite structures. Whether a proposition of ✱12–✱25 needs the axiom
is also asked, in Lean and under several assumptions about comprehension, in
[REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md); for the 37 of the 45 that stand in its table the two answers agree. No claim
is made that any of the results was unknown before.

<details>
<summary>Design choices that are open</summary>

The files are built under five choices, each the maintainer's to decide:

- they are written from the Lean proof terms and not from a finite core, but for the 45 propositions of ✱13, ✱14
  and ✱20 in the first file and 27 of them in the second;
- their types are fixed;
- a variable is put into a function by a judgment, never through an equality;
- ✱4·71 and ✱5·61, which pm.mm lacks, are added here and not to pm.mm;
- "without reducibility" is read as in the second file, called Ramified C-B in the repository's plans. The other
  two readings are PM's stated primitive propositions only, which is the first file without the axiom (Ramified
  C-A), and comprehension in each of the four readings of orders of [TYPES_DESIGN.md](TYPES_DESIGN.md) (Ramified
  C-C).

</details>

## What is in `pm-ramified.mm`

**Theorems.** Part 6 of the file holds the numbered propositions of ✱9–✱13·101, which
`data/pm_mm_ramified_roots.txt` lists, and the 33 theorems and instances at other types that their proofs cite.
Before it come pm.mm's 193 theorems, five more of ✱4 and ✱5 (✱4·71 and ✱5·61, cited by the proofs of ✱10·55 and
✱10·57, and ✱4·7, ✱4·72, ✱4·74, cited by theirs) and nine lemmas about judgments. Part 7 holds five definitions of ✱14
and ✱20, 45 propositions of ✱13, ✱14 and ✱20, and the rules and lemmas their proofs share.

**Orders.** The file keeps one distinction of PM's orders. Predicative functions of individuals are sorts of
their own, and a quantifier may range over them. Any other function is schematic: it stands for whatever formula
is put in, no order is stated for it, and no quantifier ranges over it. No rule of this file tests the order of
a formula.

**Sorts.** Each kind of expression has a sort (Metamath's typecode), so that a function of two individuals
cannot stand where one of one is expected. The end of a variable's name shows the sort of a function.

| Sort | What it is | Can be quantified over |
|---|---|---|
| `ind` | individuals: `x`, `y` | yes |
| `p1`, `p2` | predicative functions of one and of two individuals, PM's f!x and f!(x, y): `f!`, `f!!` | yes |
| `ab0`, `ab00`, `ab000` | schematic functions of one, two and three individuals, PM's φx, φ(x, y), φ(x, y, z): `ph`, `ph2`, `ph3` | no |
| `ab1`, `ab2` | schematic functions of a `p1` and of a `p2`: `ph'`, `ph''` | no |
| `wff` | formulas | no |

A schematic function is PM's φx, which it uses for "a function whose order is not assigned"; "such a function
will not be used as an apparent variable" (p. 173), that is, as a bound one. Nothing but a variable is of sort
`ind`, `p1` or `p2`. In particular f!(x, z) with z fixed can be written as a schematic function of x,
`( \ x . ( f!! x z ) )`, and not as a `p1`.

**Notation.** `( ph y )` is φy, `( \ x . p )` is the function whose value for x is p, and `( all ph )` is (x) .
φx, as Lean's `QF` writes them.

**Assumptions.** The file has 120 assumed statements (`$a`): 40 build formulas and terms, and 80 assert
something.

| Assumed | Count | Which |
|---|---|---|
| Primitive propositions of PM | 14 | ✱1·1–✱1·6; ✱10·1, ✱10·11, ✱10·12, at individuals (`ax-10.1`, `ax-10.11`, `ax-10.12`) and at predicative functions of an individual (`…-p1`); ✱12·1 (`ax-12.1`) and ✱12·11 (`ax-12.11`), at individuals |
| Definitions of PM, as judgments | 22 | ✱1·01, ✱3·01, ✱4·01; ✱10·01 (at three types), ✱10·02, ✱10·03 (at two); ✱11·01–✱11·06; ✱13·01; ✱14·01, ✱14·02, ✱14·03; ✱20·01, ✱20·02 |
| Judgment rules, not PM's | 44 | pm.mm's six; 38 for putting a variable into a function, for judgments inside a formula, and for the name of a bound variable |

A judgment `[ A =Df B ]` says that A and B are the same formula once the definitions are unfolded and every
abstraction applied to a variable is reduced, up to the names of bound variables and up to writing (x) . φx with
φ itself or with the function whose value for x is φx (eta). It is pm.mm's judgment, widened. It is never PM's
identity. The sign `=` has one syntax statement, `wident`, which builds x = y. Of the assumptions that assert
something, three mention identity: `df-ident` (✱13·01), and ✱14·01 and ✱14·02, which PM states with it (checked).

✱10·121 and ✱10·122 are built into the syntax. In Lean one half of ✱10·122 is not, that every function has an
argument, since a type may have nothing in it there. Here each type has variables. Comprehension, the
principle that a formula of the right order determines a function, is not assumed
([TYPES_DESIGN.md](TYPES_DESIGN.md), decision 6). It is the only rule of `PM.QThm` that tests an order, so the
four readings of orders this repository distinguishes make no difference in this file.

**Descriptions and classes.** They are "incomplete symbols" (pp. 69–71 and 75): PM defines only propositions in
which one stands, and so do the files. A sign shows the whole proposition that is the scope of the description or
the class.

| Sign | PM | Defined by |
|---|---|---|
| `( desc ph ps )` | [(℩x)(φx)] . ψ(℩x)(φx) | ✱14·01 |
| `( descex ph )` | E!(℩x)(φx) | ✱14·02 |
| `( desc2 ph ps ph2 )` | [(℩x)(φx), (℩x)(ψx)] . f{(℩x)(φx), (℩x)(ψx)} | ✱14·03 |
| `( cls ph' ps )` | f{ẑ(ψz)} | ✱20·01 |
| `( x e. ph! )` | x ∈ (φ!ẑ) | ✱20·02 |

Here f is a schematic function, of two individuals in the third row and of a predicative function in the fourth.
Where two descriptions stand in one formula, the first has the larger scope, as PM says on p. 182, and a
description has a larger scope than a class, as PM says before ✱20·5 (p. 204). ✱14·04 has no sign: it is ✱14·03
with the descriptions exchanged. Nor has ✱20·07: an apparent variable α is written out as an apparent φ!, with
ẑ(φ!z) for α. **What is left out of ✱20** is above all the identity of classes, ẑ(ψz) = ẑ(χz) (✱20·13, ✱20·15 and
what uses them): it is ✱13·01 between predicative functions, so it needs variables for predicative functions of
those, a type the files do not have. Classes of classes, and "Cls", are left out too.

## What is in `pm-ramified-compr.mm`

It holds 149 of the 152 theorems of Part 6 of `pm-ramified.mm`, all but ✱12·1, ✱12·11 and ✱13·101; eight
assumptions about formulas of the lowest order (Part 7), with which, and with the five definitions of Part 9, it
has 86 that assert something; the theorems of the section on ✱13·101 below (Part 8); and 27 of the 45 propositions
of Part 7 of `pm-ramified.mm`, ✱13·15 being in Part 8 already (Part 9). It has one more way to build a formula,
`Lowest p`, which states a condition on p and is no formula of PM.

**The principle.** `|- Lowest A` says that the formula A is built by these clauses, and by nothing else:

| Clause | In words |
|---|---|
| `lo-app1`, `lo-app2` | f!x and f!(x, y) are, for f a variable for a predicative function of one or of two individuals |
| `lo-neg`, `lo-or` | so are ∼p, and p ∨ q, if p and q are |
| `lo-all` | so is (x) . p, x an individual, if p is |
| `lo-conv` | so is a formula that is the same as one of these once definitions are unfolded and abstractions applied |

`cmp-1`: if `Lowest A`, some predicative function of x has the values A. `cmp-2`: the same for a function of x
and y. They have the form of ✱12·1 and ✱12·11, with A in place of a function of any order; without its
hypothesis `cmp-1` would be ✱12·1. There is no clause for a letter φ or p, "a function … whose order, relatively
to its argument, is not given" (p. 173), and none for a quantifier over predicative functions, which "gives us a
second-order function of x" (p. 55).

**A condition written as a formula.** `Lowest A` is a formula of the file, as a judgment `[ A =Df B ]` is, and for the
same reason ([PM_MM.md](PM_MM.md)): mmj2, a verifier that also checks that a file's statements form a grammar, takes
any sort but `|-` for one that builds expressions, whose statements may have no essential hypotheses (`$e`). So Metamath
allows a proof to put a `Lowest A` in for the variable p, and `( Lowest q \/ -. Lowest q )` can be proved, which says
nothing in PM. No proof in the file does this (checked), and proofs that do it prove no further formula without `Lowest`
from hypotheses without `Lowest`:

<details>
<summary>Why nothing more is proved</summary>

Call *strict* the file in which `Lowest`, like `|-`, only asserts, so that `Lowest A` stands at the head of a statement
and is no formula. What the strict file proves, this file proves, by the same proof, with `|- Lowest A` for `Lowest A`.

**Claim.** Take a theorem of this file in whose hypotheses and conclusion `Lowest` stands only right after `|-`. The
strict file proves it too, with `Lowest A` for `|- Lowest A`.

**Proof.** Write out the proof of each theorem cited, with fresh names for its dummy variables and with their `$d`, until
only assumptions and hypotheses are cited. Let t be a formula variable that is not in
it, with a `$d` between t and each individual and predicative variable. "The strict file proves" means here: from the
hypotheses, under the `$d` of the proof and those of t. If it proves ∼( t ⊃ t ), it proves every formula, the judgment
`[ ( f! x ) =Df A ]` among them, and so by `lo-app1` and `lo-conv` every `Lowest A`: there is nothing more to show. Suppose
it does not.

In every expression of the proof replace the parts `Lowest B`, the innermost first, as follows. Let B\* be B with the
replacements inside it made. Put ( t ⊃ t ) for `Lowest B` if the strict file proves `Lowest B*`, and ∼( t ⊃ t ) if it does
not. This turns each expression E into an expression E\* of the strict file, brings in no variable but t, and leaves
every other sign as it is. We show, step by step, that the strict file proves `|- E*` for each step `|- E` of the proof.

- *If it does so for a step `|- Lowest B`, it proves `Lowest B*`*, since otherwise it would prove ∼( t ⊃ t ).
- *A step that is a hypothesis.* If it is `|- E` without `Lowest`, E\* is E. If it is `|- Lowest B`, then B\* is B, and
  `Lowest B` is a hypothesis of the strict file; so ( t ⊃ t ) was put for it, which is ✱2·08.
- *A step that cites an assumption without `Lowest`*, with expressions σ(v) for its variables v: the same assumption,
  with σ(v)\* for v, gives `|- E*` from the starred premises. Its `$d` conditions hold, since t is the only new variable
  and no assumption has a `$d` between two variables of the sorts for which there are terms, that is, formulas and functions
  other than the predicative variables.
- *A step that cites a clause of `Lowest`, or `cmp-1` or `cmp-2`.* By the earlier steps, and the first remark, the
  strict file proves the premises in its own form. So it proves the conclusion: for `cmp-1` and `cmp-2` that is `|- E*`, and for a clause it is
  `Lowest C*`, where E is `Lowest C`. Then E\* is ( t ⊃ t ).

The last step is the claim: if it is `|- A` without `Lowest`, A\* is A; if it is `|- Lowest A`, use the first remark. ∎

No program checks this argument. The results on [what has no proof](#what-has-no-proof) do not rest on it: the structures give a `Lowest A` a
truth value wherever it stands.

</details>

**Whether it is PM's.** On one reading PM takes it for granted. P. 55 says of a second-order function f!(φ!ẑ,
x): "If our function contains no first-order function as apparent variable, we shall obtain a predicative
function of x if we assign a value to φ!ẑ. Thus, to take the simplest possible case, if f!(φ!ẑ, x) is φ!x, the
assignment of a value to φ gives us a predicative function of x". And p. 57: "those functions that have
individuals as arguments and contain no functions as apparent variables. These are the predicative functions of
individuals." On another reading PM has no such principle beside the axiom of reducibility: "its comprehension
principles are precisely its reducibility schemata" (Landini 1998, p. 267). `cmp-1` has the form of the first of
the principles Landini states for "a fully predicative type theory" (p. 285).

**Which reading of orders.** A real (free) function variable counts at its own order, as in the words of p. 55
(`PM/Pred/RealOwnOrder.lean`). That gives p. 55's simplest case, φ!x, and its like for two individuals. The general
case, f!(φ!ẑ, x) with a value given to φ, is not covered: this file has no variable for such an f, and in Lean a
variable f is itself of order 2, so that, given an individual, comprehension in the styles of
[TYPES_DESIGN.md](TYPES_DESIGN.md) does not admit f!(φ!ẑ, x) at the type of a predicative function of x. (Comprehension for
all matrices does: [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md).) In the reading of p. 54, where it counts as an argument
(`PM/Pred/RealAsArgument.lean`), f!x with f real is not of the lowest order, `lo-app1` and `lo-app2` go, and nothing
is claimed here. `lo-all` belongs to the lowest order of p. 56, and to p. 54's "first-order functions", which
"involve no variables except individuals". The reading of a predicative function as a *matrix*, a formula containing
no bound variable (p. 172), leaves it out: on that reading `cmp-1` at a formula made by `lo-all` would give a function
that is not predicative a predicative equivalent, which is a case of ✱12·1. Of the theorems below only `c13.101-all`
uses `lo-all`.

<details>
<summary>Assumptions that no proof uses</summary>

In `pm-ramified.mm` all 14 primitive propositions are used. No proof in the file uses 7 of the 44 judgment rules:
`cv-beta1`, `cv-bsh1`, `cv-eta1`, `cv-bap2b`, `cv-bap3b`, `cv-bap3c`, `cv-bap3d`. They complete the families the
others belong to, and are checked like them.

In `pm-ramified-compr.mm` no proof uses `lo-conv` or `cmp-2`, which complete the principle, nor, now
that ✱12·11 is gone, `df-ex-p2`, `cv-all-p2` and `cv-red-p2`. Its proofs do use `cv-bap2b`; the other six rules
unused in `pm-ramified.mm` are unused here too.

</details>

## ✱13, ✱14 and ✱20, one by one

All 45 propositions are proved in `pm-ramified.mm`, with the axiom. The last column of the list says what is known
of each in `pm-ramified-compr.mm`, which has comprehension at the lowest order in its place:

- *logic*: proved there, without comprehension either;
- *comprehension*: proved there, and the proof uses comprehension at the lowest order, which does not say that it
  must;
- *no proof*: it has none there, nor with ✱12·11 added.

<details>
<summary>The list, in the order of the print: 11 by logic, 17 with comprehension, 17 with no proof</summary>

| | PM's formula | In the second file |
|---|---|---|
| ✱13·11 | :. x = y . ≡ : φ!x . ≡_φ . φ!y | comprehension |
| ✱13·12 | : x = y . ⊃ . ψx ≡ ψy | no proof |
| ✱13·15 | . x = x | logic |
| ✱13·16 | : x = y . ≡ . y = x | comprehension |
| ✱13·17 | : x = y . y = z . ⊃ . x = z | logic |
| ✱13·183 | :. x = y . ≡ : z = x . ≡_z . z = y | comprehension |
| ✱13·191 | :. y = x . ⊃_y . φy : ≡ . φx | no proof |
| ✱13·192 | :. (∃c) : x = b . ≡_x . x = c : ψc : ≡ . ψb | no proof |
| ✱13·195 | : (∃y) . y = x . φy . ≡ . φx | no proof |
| ✱13·21 | :. z = x . w = y . ⊃_{z,w} . φ(z, w) : ≡ . φ(x, y) | no proof |
| ✱13·22 | : (∃z, w) . z = x . w = y . φ(z, w) . ≡ . φ(x, y) | no proof |
| ✱14·111 | :. [(℩x)(ψx)] . f{(℩x)(φx), (℩x)(ψx)} . ≡ : (∃b, c) : φx . ≡_x . x = b : ψx . ≡_x . x = c : f(b, c) | logic |
| ✱14·113 | : [(℩x)(ψx)] . f{(℩x)(φx), (℩x)(ψx)} . ≡ . f{(℩x)(φx), (℩x)(ψx)} | logic |
| ✱14·12 | :. E!(℩x)(φx) . ⊃ : φx . φy . ⊃_{x,y} . x = y | comprehension |
| ✱14·121 | :. φx . ≡_x . x = b : φx . ≡_x . x = c : ⊃ . b = c | logic |
| ✱14·122 | :. φx . ≡_x . x = b : ≡ : φx . ⊃_x . x = b : φb : ≡ : φx . ⊃_x . x = b : (∃x) . φx | no proof |
| ✱14·123 | :. φ(z, w) . ≡_{z,w} . z = x . w = y : ≡ : φ(z, w) . ⊃_{z,w} . z = x . w = y : φ(x, y) : ≡ : φ(z, w) . ⊃_{z,w} . z = x . w = y : (∃z, w) . φ(z, w) | no proof |
| ✱14·124 | :. (∃x, y) : φ(z, w) . ≡_{z,w} . z = x . w = y : ≡ : (∃x, y) . φ(x, y) : φ(z, w) . φ(u, v) . ⊃_{z,w,u,v} . z = u . w = v | no proof |
| ✱14·131 | : (℩x)(φx) = (℩x)(ψx) . ≡ . (℩x)(ψx) = (℩x)(φx) | comprehension |
| ✱14·142 | : a = (℩x)(φx) . (℩x)(φx) = (℩x)(ψx) . ⊃ . a = (℩x)(ψx) | comprehension |
| ✱14·144 | : (℩x)(φx) = (℩x)(ψx) . (℩x)(ψx) = (℩x)(χx) . ⊃ . (℩x)(φx) = (℩x)(χx) | comprehension |
| ✱14·15 | :. (℩x)(φx) = b . ⊃ : ψ{(℩x)(φx)} . ≡ . ψb | no proof |
| ✱14·16 | :. (℩x)(φx) = (℩x)(ψx) . ⊃ : χ{(℩x)(φx)} . ≡ . χ{(℩x)(ψx)} | comprehension |
| ✱14·17 | :. (℩x)(φx) = b . ≡ : ψ!(℩x)(φx) . ≡_ψ . ψ!b | comprehension |
| ✱14·171 | :. (℩x)(φx) = b . ≡ : ψ!b . ⊃_ψ . ψ!(℩x)(φx) | comprehension |
| ✱14·18 | :. E!(℩x)(φx) . ⊃ : (x) . ψx . ⊃ . ψ(℩x)(φx) | logic |
| ✱14·202 | :. φx . ≡_x . x = b : ≡ : (℩x)(φx) = b : ≡ : φx . ≡_x . b = x : ≡ : b = (℩x)(φx) | comprehension |
| ✱14·203 | :. E!(℩x)(φx) . ≡ : (∃x) . φx : φx . φy . ⊃_{x,y} . x = y | no proof |
| ✱14·204 | :. E!(℩x)(φx) . ≡ : (∃b) . (℩x)(φx) = b | comprehension |
| ✱14·205 | : ψ(℩x)(φx) . ≡ . (∃b) . b = (℩x)(φx) . ψb | comprehension |
| ✱14·22 | : E!(℩x)(φx) . ≡ . φ(℩x)(φx) | logic |
| ✱14·241 | :. E!(℩x)(φx) . ⊃ : φy . ≡_y . y = (℩x)(φx) | logic |
| ✱14·26 | :. E!(℩x)(φx) . ⊃ : (∃x) . φx . ψx . ≡ . ψ{(℩x)(φx)} . ≡ . φx ⊃_x ψx | no proof |
| ✱14·27 | :. E!(℩x)(φx) . ⊃ : φx ≡_x ψx . ≡ . (℩x)(φx) = (℩x)(ψx) | comprehension |
| ✱14·32 | :. E!(℩x)(φx) . ≡ : [(℩x)(φx)] . ∼χ(℩x)(φx) . ≡ . ∼{[(℩x)(φx)] . χ(℩x)(φx)} | no proof |
| ✱14·332 | :: E!(℩x)(φx) . ⊃ :. [(℩x)(φx)] . p ≡ χ(℩x)(φx) . ≡ : p . ≡ . [(℩x)(φx)] . χ(℩x)(φx) | no proof |
| ✱20·11 | :. ψx . ≡_x . χx : ⊃ : f{ẑ(ψz)} . ≡ . f{ẑ(χz)} | logic |
| ✱20·111 | :. f(φ!ẑ) . ≡_φ . g(φ!ẑ) : ⊃ : f{ẑ(φ!z)} . ≡_φ . g{ẑ(φ!z)} | logic |
| ✱20·12 | : (∃φ) : φ!x . ≡_x . ψx : f{ẑ(ψz)} . ≡ . f{ẑ(φ!z)} | no proof |
| ✱20·3 | : x ∈ ẑ(ψz) . ≡ . ψx | no proof |
| ✱20·34 | :. x = y . ≡ : x ∈ α . ⊃_α . y ∈ α | logic |
| ✱20·35 | :. x = y . ≡ : x ∈ α . ≡_α . y ∈ α | comprehension |
| ✱20·5 | : (℩x)(φx) ∈ ẑ(ψz) . ≡ . ψ{(℩x)(φx)} | no proof |
| ✱20·51 | :. (℩x)(φx) = b . ≡ : (℩x)(φx) ∈ α . ≡_α . b ∈ α | comprehension |
| ✱20·52 | :. E!(℩x)(φx) . ≡ : (∃b) : (℩x)(φx) ∈ α . ≡_α . b ∈ α | comprehension |

</details>

But for ✱13·1 and ✱13·101, the other numbered propositions of ✱13 and ✱14 are not in the files; the 45 are a
selection, not all that could be proved there.

**How "no proof" is known.** Each of the 17 is false in a structure of two individuals in which every assumption of
the file is true: the predicative functions are the constant ones, so that the two individuals are identical by
✱13·01, and the letter tells them apart. This is the second structure listed for `pm-ramified-compr.mm`
[below](#what-has-no-proof). Take ✱13·195, (∃y) . y = x . φy . ≡ . φx, with φ true of the
first individual only and x the second: the left side is true, the right side false.
`python3 scripts/pm_mm/ramified_compr.py models` tries every case.

**What the 17 have in common.** Added to the second file as an assumption, for every function, each of them gives
✱13·101, with no condition on x, y or ψ. A Metamath proof of this for each is written by
`python3 scripts/pm_mm/ramified_compr.py plant back --out FILE`, and `plant forth` writes the reverse, the 14 of
✱13 and ✱14 from ✱13·101 assumed; the verifiers accept both files. For instance, take φt in ✱14·203 to be t = x .
ψt, where ψx is true: something satisfies it, and any two things that do are identical with x, so E!(℩t)(φt); by
✱14·02 there is a b such that φt . ≡ₜ . t = b; then x = b, and if x = y also y = b, so φy, so ψy. The three of ✱20
do not follow from ✱13·101 in turn: ✱20·12 contains ✱12·1, and in the [infinite
structure](#13101-in-place-of-121-with-comprehension) below, where ✱13·101 is true, ✱20·12, ✱20·3 and ✱20·5 are
false (the last two by the function true of the even numbers, which no predicative function is equivalent to). No
program checks that last remark.

**How far this goes.** Like the result on ✱13·101, it is about the letters. The proofs of the 14 from ✱13·101 use
it at the letters of the proposition, at φ(z, w) with one argument fixed, and at ∼χy and p ≡ χy. So by [the
induction below](#what-is-proved-of-13101), which is in words, the 14 hold wherever the letters stand for formulas
built from predicative functions of individuals as described there. Not so ✱20·3: x = a is such a formula, and in
Lean, with comprehension for formulas without function quantifiers, ✱20·3 fails where ψx is x = a
([REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md)).

**What PM's proofs use.** PM proves ✱14·17 and ✱14·171 by ✱12·1. They have a proof in the second file, without it.
Both proofs use the symmetry of identity (✱13·16) and a predicative function that is true of everything, and there each
of the two comes by comprehension, the second at f!x ∨ ∼f!x. In the proofs of this list comprehension serves these two
purposes only. The three marks of identity stand apart: x = x (✱13·15) and transitivity (✱13·17) are proved without the axiom and
without comprehension. PM says that if strict identity were a primitive idea, ✱13·15·16·17 would have to be
primitive propositions with ✱13·101 (p. 177); here identity is still the defined one.

**Whose proofs they are.** A program expands the 45 proofs in the first file, and 27 of the 28 in the second, into
Metamath's steps from short outlines written for these files (`scripts/pm_mm/ramified_star13_20.py`). They are not
written from Lean and do not follow PM's demonstrations, and the files do not say that they do. The remaining one,
✱13·15 in the second file, is written from its Lean proof. The verifiers check every step.

## What is proved of ✱13·101

The verifiers also accept `pm-ramified.mm` cut down to what rests on neither axiom
(`python3 scripts/pm_mm/pm_ramified.py plant without-reducibility --out FILE`). With comprehension at the lowest
order added, `pm-ramified-compr.mm` proves:

| Theorem | Statement | The function, and its order |
|---|---|---|
| `c13.101` | if `\|- Lowest p`: x = y . ⊃ . p(x) ⊃ p(y) | any of the lowest order: 1 |
| `c13.12` | if `\|- Lowest p`: x = y . ⊃ . p(x) ≡ p(y) | the same |
| `c13.101-left`, `c13.101-right`, `c13.101-both` | x = y . ⊃ . f!(x, z) ⊃ f!(y, z), and at f!(z, x), f!(x, x) | 1, matrices |
| `c13.101-all` | x = y . ⊃ : (z) . f!(x, z) . ⊃ . (z) . f!(y, z) | 1, not a matrix (`lo-all`) |
| `c13.12-all` | x = y . ⊃ :. (z) . f!(x, z) ∨ f!(z, z) . ≡ . (z) . f!(y, z) ∨ f!(z, z) | 1, by the step for a quantifier below, not by `lo-all` |
| `c13.12-all-p1` | x = y . ⊃ :. (g) . g!x ∨ f!(x, x) . ≡ . (g) . g!y ∨ f!(y, y) | 2 |
| `c13.12-ident` | x = y . ⊃ : x = z . ≡ . y = z | (φ) . φ!x ⊃ φ!z: 2 |
| `c13.16` | x = y . ⊃ . y = x | half of ✱13·16 |

The identity in the last two is still the defined identity of ✱13·01. PM says on p. 177 that without ✱12·1
"Strict identity would, in this case, have to be taken as a primitive idea", with ✱13·101·15·16·17 primitive
propositions.

**Every such formula.** Let A be a formula built from f!z and f!(z, w), f a variable for a predicative function of
individuals, by ∼, ∨ and quantifiers over individuals and over predicative functions of an individual, and let x and
y be put for a real variable w of A, the bound variables of A being others. By p. 56, A is of order 1 or 2 as a
function of w. Then the file proves x = y . ⊃ . A(x) ≡ A(y), by induction on A:

- where w does not occur, by ✱4·2, ✱2·02 and detachment;
- at f!w, f!(w, z), f!(z, w) and f!(w, w), by `c13.12`, whose proof uses `cmp-1` there and at the negations;
- for ∼, ∨ and the two quantifiers, by the theorems `impIff_neg`, `impIff_or`, `impIff_all` and `impIff_all-p1`
  of the file, which carry an equivalence that follows from x = y through each.

The last two are stated for functions φ and ψ put for the formulas under the quantifier, `( \ z . B )`, with a
`$d` that keeps their variable u out of φ, ψ and x = y. So choose u fresh for both abstractions and for x = y. The
step is then at `( ( \ z . B ) u )`, and beta takes that to B with u for z. Part 4 has a rule of beta for ∼, ∨,
each quantifier and each place of a predicative function; at f!(z, z), where z stands in both places, beta is the
lemma `bt-both`, derived from those rules.

No program carries out this induction. `c13.12-all` and `c13.12-all-p1` are two of its instances. Quantifiers
over predicative functions of two individuals are left out because the file has none of ✱10's rules for them.
The counterpart in Lean is proved by the same steps, for functions of Lean built in this way
(`ident_iff_ofPred`, PM/IdentLowest.lean): the quantifiers there may be over any type, at every variable family.

**Russell's argument.** In the Introduction to the second edition he takes up functions of the second order,
φ₂x . = . (φ) . f!(φ!ẑ, x) or φ₂x . = . (∃φ) . f!(φ!ẑ, x), and asks for (φ) . φ!a ⊃ φ!x . ⊃ . φ₂a ⊃ φ₂x. "Now
f!(φ!ẑ, x) must be derived from some stroke-function F(p, q, r, …) by substituting for some of p, q, r, … the values
φ!x, φ!b, φ!c, … where b, c, … are constants. As soon as φ is assigned, this is of the form ψ!x." The quantifiers
follow, and he concludes: "Thus generally (φ) . φ!a ⊃ φ!x . ⊃ . (φ₂) . φ₂a ⊃ φ₂x without the need of any axiom of
reducibility." We represent his step at "of the form ψ!x" by comprehension at a matrix (`cmp-1`), which gives a
formally equivalent predicative function. He argues on an assumption of which he says "We are not prepared to assert
that this theory is certainly right": "that functions of propositions are always truth-functions, and that a
function can only occur in a proposition through its values" (p. xiv). The induction above adds to his argument
quantifiers nested to any depth, functions of two individuals, and the equivalence in place of the implication.

## What has no proof

A statement has no proof from given assumptions if there is a structure in which they all hold and it fails; why
that is so for a Metamath file is proved [below](#from-the-assumptions-to-the-theorems-in-a-structure).
`python3 scripts/pm_mm/ramified_models.py` and `python3 scripts/pm_mm/ramified_compr.py models` evaluate the
assumptions of the two files in structures of two individuals, trying every case:

| File | Predicative functions of one and of two individuals | Assumptions false in it | False in it | True in it |
|---|---|---|---|---|
| `pm-ramified.mm` | all; all | none | a formula p | ✱12·1, ✱12·11, ✱13·101 |
| | the two constant ones; all | ✱12·1 | ✱12·1, ✱13·101, ✱13·101 for ψẑ = f!(ẑ, z), and (∃g) : g!x . ≡ₓ . f!(x, z) | ✱12·11, and ✱13·101 for ψ predicative |
| | the two true of exactly one individual; all | ✱12·1 | ✱12·1, and (∃g) : g!x . ≡ₓ . f!(x, z) | ✱12·11, ✱13·101 |
| | all; the two constant ones | ✱12·11 | ✱12·11 | ✱12·1, ✱13·101, and (∃g) : g!x . ≡ₓ . f!(x, z) |
| `pm-ramified-compr.mm` | all; all | none | a formula p | ✱12·1, ✱12·11, ✱13·101, and the 17 of [the list](#13-14-and-20-one-by-one) |
| | the two constant ones; the two constant ones | none | ✱12·1, ✱12·11, ✱13·101, the 17 | ✱13·101 for ψẑ = f!(ẑ, z), and (∃g) : g!x . ≡ₓ . f!(x, z) |
| | the same, and for f of two individuals (f) is read as false and (∃f) as true | none | ✱12·1, ✱13·101, the 17 | ✱12·11, ✱13·101 for ψẑ = f!(ẑ, z), and (∃g) : g!x . ≡ₓ . f!(x, z) |

The reading in the last row is not PM's sense of a quantifier. It serves here because the file assumes little of
the quantifiers over predicative functions of two individuals: that (∃f) is ∼(f) . ∼, that two formulas which
are the same have the same generalization, and `cmp-2`. Of ✱10·1, ✱10·11 and ✱10·12 at those functions, which
neither file has, ✱10·11 is false in it; all three are true in the other six structures.

So:

1. With comprehension at the lowest order and neither ✱12·1 nor ✱12·11, ✱13·101 has no proof, and neither has
   ✱12·1 or ✱12·11, or any of the 17 propositions of the list.
2. With ✱12·11 added to `pm-ramified-compr.mm`, ✱12·1, ✱13·101 and the 17 have no proof.
3. From the assumptions of `pm-ramified.mm` without ✱12·1, ✱13·101 has no proof, even with ✱12·11 kept. Without
   comprehension even its case x = y . ⊃ . f!(x, z) ⊃ f!(y, z) has none.
4. Adding ✱13·101 to `pm-ramified.mm` in place of ✱12·1 does not give ✱12·1. In Lean ✱12·1 for a function
   is provably equivalent to the universal closure of ✱13·101 for it under a further axiom, which PM calls
   equivalent to the axiom of reducibility ([below](#13101-and-121-under-pms-alternative-axiom)).
5. ✱12·11 has no proof from the rest of `pm-ramified.mm` with ✱12·1, nor ✱12·1 from the rest with ✱12·11.

**Results 1 and 2 are about the letter ψ**, and for the 14 propositions of ✱13 and ✱14 about their letters
([above](#13-14-and-20-one-by-one)). In ✱13·101 ψ is a letter for a function of no stated order. No clause of
`Lowest` applies to it, so comprehension says nothing of it, and in the structure it may be a function that tells
the two individuals apart. By the section above it is not a function that the second file can write from
predicative functions of individuals with the quantifiers named there. So this is no example of two terms alike in
all predicative functions and unlike in a non-predicative one. PM's own second-order functions of x are of the form
(φ) . f!(φ!ẑ, x) or (∃φ) . f!(φ!ẑ, x), f a predicative function of the second order (pp. 55–56). The files have no
variable such as this f, so they do not decide whether one of these can tell x from y when x = y. If f!(φ!ẑ, x) is
a truth-function of values of φ, as the 1925 Introduction has it, they are among the formulas just named, and
cannot.

In Lean, which has such variables, it turns on whether f!(φ!ẑ, x), with a value given to φ, is granted as a
predicative function of x ([REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md)). P. 55 says that it is one if f contains no
first-order function as apparent variable, so in particular if f! stands for a matrix. If comprehension is granted for
all matrices on that understanding, x = y gives (φ) . f!(φ!ẑ, x) . ⊃ . (φ) . f!(φ!ẑ, y), and the same for (∃φ)
(`written_13_101_all`, `written_13_101_ex`, PM/WithoutRed/Selected.lean), so they cannot tell x from y. If
comprehension grants, at individuals, only formulas in which x stands in predicative functions of individuals (`OwnOrder`,
PM/WithoutRed/Constant.lean), and so not f!(φ!ẑ, x), the implication is not a theorem for a variable f
(`not_13_101_own_all`). If f!(φ!ẑ, x) is granted a predicative equivalent as a function of x for every f, in a system
with comprehension by orders, then each second-order function of x has one too (`collapse`,
PM/WithoutRed/Induction/Grant.lean; [MATHEMATICAL_INDUCTION.md](MATHEMATICAL_INDUCTION.md)).

What the first of these uses of f!(φ!ẑ, x) is a condition on it as a function of x, φ fixed: for every φ, some
predicative function of x is equivalent to it, and some one to its negation. Then x = y gives
(φ) . f!(φ!ẑ, x) . ≡ . (φ) . f!(φ!ẑ, y) (`ident_iff_of_reps` and `impIff_all`, PM/IdentLowest.lean), and by `impIff_neg`
the same for (∃φ). For a variable f, comprehension for all matrices gives the condition (`rep1_matrix`,
PM/WithoutRed/Written.lean). With comprehension in the styles of [TYPES_DESIGN.md](TYPES_DESIGN.md), PM's alternative
axiom ([below](#13101-and-121-under-pms-alternative-axiom)) and decidable equality on the individual variables,
`red1_of_comb_dec` gives both halves, by an exotic term. Under the alternative axiom the first half is enough for
✱12·1 at (φ) . f!(φ!ẑ, x) (`comb_lower_all`; [PM_CLAIMS.md](PM_CLAIMS.md#details-on-b12-b13-and-b14), B13).

**What the results depend on.**

- *The rules missing at functions of two individuals.* Results 1, 3, 4 and 5 still hold with ✱10·1, ✱10·11 and
  ✱10·12 at those functions added, since the structures for them make all three true. The structure for result 2
  makes ✱10·11 at them false; in Lean, which has the three rules at every type, ✱12·11 gives ✱12·1 for functions of
  individuals under the conditions of the next section.
- *Comprehension.* The structures for result 3, result 4 and the second half of result 5 fail the principle that
  f!(x, z), with z fixed, is equivalent to a predicative function of x. The first file does not assume it, and in
  the second it is a case of `cmp-1`. PM's text counts f!(x, z) as a predicative function of x: a function is
  predicative when it is a matrix (p. 172), f!(x, z) contains no apparent variable (p. 170), and p. 56 obtains
  predicative functions of one argument in this way, by assigning values to the others. In the terms of
  [TYPES_DESIGN.md](TYPES_DESIGN.md), decision 5, comprehension at f!(x, z), f and z fixed, is admitted on the
  p. 55 reading and refused on the p. 54 reading. The structure for the first half of result 5 makes the
  principle true.
- *Where the lowest order ends.* Two clauses more, `Lowest` for a quantifier over predicative functions of one and
  of two individuals, are true in the structures of results 1 and 2, which therefore hold with them added.

### What ✱12·11 gives

With the principle that each f!(x, z), z fixed, is equivalent to a predicative function of x, **and** ✱10's rules at
predicative functions of two individuals, ✱12·11 gives ✱12·1 for functions of individuals, given an individual. Lean
proves the single proposition

> (∃f) : ψx . ≡ₓ,ᵧ . f!(x, y) : ⊃ : (∃g) : ψx . ≡ₓ . g!x

for a given individual z, in every system in which the principle is a theorem for every f (`rep_imp_of_rep2`,
PM/IdentLowest.lean). Its antecedent is ✱12·11 at φ(x, y) = ψx, and its consequent ✱12·1; the proof uses ✱10·11 and
✱10·23 at predicative functions of two individuals, which every system in Lean has. So in either of Lean's p. 55
systems with comprehension, given an individual, if every instance of ✱12·11 for functions of individuals is a
theorem, so is every instance of ✱12·1 for them (`red1_of_red2_compr`), and with it ✱13·101.

Without the principle, or without the rules, ✱12·1 can fail to follow: results 5 and 2. The second file has the
principle and not the rules, nor a rule of beta for an abstraction over a function of two individuals. The
derivation is in Lean only.

PM calls ✱12·1 essential to its theory of a defined identity (p. 175). The derivation here assumes that f!(x, z), z
fixed, has a predicative function of x equivalent to it, and uses quantifier rules at predicative functions of two
individuals. Where both are granted and an individual is given, ✱13·101 for functions of individuals follows from
✱12·11, so results 2, 3 and 5 do not say that PM needs ✱12·1 where it has ✱12·11.

### ✱13·101 in place of ✱12·1, with comprehension

Adding ✱13·101 to `pm-ramified-compr.mm` does not give ✱12·1 or ✱12·11; adding ✱13·101 and ✱12·11 does not give
✱12·1. No program checks these two, because the structure is infinite.

<details>
<summary>The structure</summary>

Its individuals are the natural numbers, and its predicative functions of one and of two individuals are those
that have a finite *support*: a finite set F of numbers such that every permutation of the numbers that leaves
each member of F where it is leaves the function as it is. `Lowest A` is read as: for each choice of the
predicative functions put for its variables, A, as a function of its individual variables, has a finite support.
That is so for f!x and f!(x, y), and passes from p and q to ∼p, p ∨ q and (x) . p. `cmp-1` and `cmp-2` are true:
with the other individual variables fixed at some numbers, add those to the support. The other assumptions are
true whatever the predicative functions are, provided there are some of each kind. ✱13·101 is true, since the
function true of the number d only has the support {d}, so that x = y only if x and y are the same number. ✱12·1
is false for the function true of the even numbers: outside any finite F there are an even and an odd number to
exchange. ✱12·11 is false for the function of x and y that is true when x is even.

For the second statement, read (f) as false and (∃f) as true, for f of two individuals, as in the last row of the
table. Then ✱12·11 and `cmp-2` are true, and nothing said of ✱13·101, of ✱12·1 or of the other assumptions
changes.

</details>

### ✱13·101 and ✱12·1 under PM's alternative axiom

The Introduction says that the axiom of reducibility is equivalent to another assumption, which it calls "the above
alternative axiom" (p. 62): "any combination or disjunction of predicates is equivalent to a single predicate"
(p. 61), a predicate being a predicative function. In every system of Lean that has it, with comprehension or
without, ✱12·1 for a function χ is provably equivalent to the universal closure of ✱13·101 for χ,
(x)(y) : x = y . ⊃ . χx ⊃ χy (`comb_red1_iff_ident`, PM/Reducibility/Combination.lean;
[PM_CLAIMS.md](PM_CLAIMS.md#details-on-b12-b13-and-b14), B13).

This agrees with the results above on ✱13·101 in place of ✱12·1, because the alternative axiom is not among the
assumptions left when ✱12·1 is taken out, and it is false in both structures used for them. In the finite one the
two predicates are each true of one individual: each individual has some one of them, and no predicate is true of
both individuals. In the infinite one the numbers that have some one of the predicates true of a single even number
are the even numbers, and no predicate is true of just those.

For the functions of `ident_iff_ofPred`, built from predicative functions of individuals, ✱13·101 holds by
comprehension in either of Lean's p. 55 systems. So if the alternative axiom is added there, ✱12·1 holds for them.
`red1_of_generated`, in the same file as the equivalence, gives this directly.

<details>
<summary>The countermodels in Lean</summary>

They are about `PM.QThm`, and about functions of a stated order.

- `not_qthm_ident_nonpred_without_red` (PM/Star13.lean): in a system without ✱12·1, ✱12·11 and comprehension,
  ✱13·101 is not a theorem for a second-order function of individuals, as a schema uniform in the variable
  family. Its structure, `ordStruct`, also has the two constants as its predicative functions of individuals.
- `not_qthm_12_1_nonpred_without_red` (PM/Models/Cohen.lean): in a system without ✱12·1 and ✱12·11, with
  comprehension or without it, ✱12·1 is not a theorem for such a function, again as a uniform schema.
- `not_comb_12_1` and `not_comb1_12_11` (PM/Reducibility/Combination.lean): without comprehension, ✱12·1 is not a
  theorem for such a function when PM's alternative axiom and its analogue for two variables take the place of ✱12·1
  and ✱12·11, and ✱12·11 is not a theorem when the alternative as PM states it, for one variable, does, both as
  uniform schemas. The first uses `ordStruct`. The structure of the second has every function of one individual and
  only the two constant ones of two, as the fourth row of the table has.
- `ident_imp_predicative_dec` (PM/Exotic.lean) goes the other way, at particular families: with comprehension,
  ✱13·101 is a theorem at each variable family whose individuals have decidable equality, by a term that matches
  no finite formula of PM. That is a fact about the Lean encoding, not about PM. Lean's comprehension takes a
  function from variables to formulas, which may compare its argument with x; no clause of `Lowest` compares
  variables, so the second file can settle result 1 where the Lean encoding cannot.

</details>

## What is checked, and what is trusted

- **The verifiers** check that each theorem follows from the assumptions, so the exporter is not trusted for this.
  The verifiers' own code is.
- **The statements.** Each primitive proposition, definition and theorem taken from Lean is compared, token for
  token, with what Lean prints for it. The five definitions of ✱14 and ✱20 are not taken from Lean; it proves them by
  unfolding the library's.
  The 45 propositions of ✱13, ✱14 and ✱20 are compared in two ways: PM's formula in the comment of each, sign by
  sign and with its dots, with the transcription of the 1910 print; and the statement itself by Lean, which has to
  accept the library's theorem of that number as a proof of it, read in Lean, with only definitions unfolded (for
  ✱13·22 and ✱14·111, whose product p . q . r is (p . q) . r here by ✱4·34, up to that grouping). The syntax, the
  eight assumptions of Part 7 and the ten theorems of the table above are compared with lists kept by hand. That
  the Lean statements are PM's rests on reading them against the text ([FIDELITY.md](FIDELITY.md)).
- **The proofs** written from Lean apply the rules and theorems that the Lean proofs apply. Those expanded from outlines
  are not compared with Lean's or PM's; the verifiers check them.
- **The assumptions** are each proved in Lean, in a stated reading, the rules on judgments included, and are all
  true in the first structure of each file.
- **Not checked by any program**: the induction over all A above; the argument that `Lowest A` as a formula adds no
  theorem without `Lowest`; the step from the assumptions to the theorems, in a structure and in Lean, which is
  proved in words; and the infinite structure.

<details>
<summary>The checks in detail</summary>

`python3 scripts/pm_mm/pm_ramified.py --check` writes `pm-ramified.mm` again in memory, compares it byte for
byte and fails unless, among other things (its docstring lists them all):

- Part 1 is pm.mm with four variables renamed; its theorems are compared with Lean by pm.mm's own check;
- each primitive proposition and definition of PM but the five definitions of Part 7 (which `ramified_sound.py` has
  Lean prove by unfolding), each of the five theorems added to ✱4 and ✱5, and each theorem of Part 6, is token for
  token the statement Lean prints for its declaration, with the sort of each variable and the `$d` its binders give
  (`$d x p`: what is put in for p may not contain x). A variable that a Lean theorem takes only for its proof, such
  as the y of ✱10·25, is not in the Metamath statement;
- each statement that builds formulas is the one listed by hand in `data/pm_mm_ramified_syntax.txt`, with no
  condition on its use;
- each proof of Part 6, its judgment steps left out, applies the rules, theorems and hypotheses that the Lean proof
  applies, each to proofs of the same premises. One addition is allowed: a hypothesis given for every y may be
  generalized over y and then instantiated;
- each proof of Part 6 rests on ✱12·1 or ✱12·11 exactly when Lean's statement has `[Reducibility S]`, which is so
  for ✱12·1, ✱12·11 and ✱13·101 only;
- no proof puts a judgment in for a formula variable, which Metamath would allow.

The check also requires that Part 7 has the statements and `$d` that `scripts/pm_mm/ramified_star13_20.py` gives,
and that no proof there puts a judgment in for a formula.

`python3 scripts/pm_mm/ramified_compr.py --check` does the same for `pm-ramified-compr.mm`. Its Parts 1 to 6 must
be those of `pm-ramified.mm` without the axiom, its new assumptions the eight of Part 7, beside the statement
`wlow`, which builds `Lowest p`, and the definitions of Part 9, and the proofs of Part 6 are compared with Lean's
again. Nine of its new theorems are written from Lean (PM/IdentLowest.lean and what it imports), and their
statements and citations are compared with Lean's in the same way. `bt-both` and the theorems of the table above,
whose proofs use Part 7, have no Lean statement in this notation to be compared with: their hypotheses, conclusions
and `$d` are compared with a table written by hand in `tests/test_pm_ramified_compr.py`. The checks on what builds
a formula and on judgments put in for formulas cover the whole file, and no proof of it puts a `Lowest A` in for a
formula variable.

`--check` does not ask whether a judgment rule is true. With the `$d y z` of `cv-ball00` dropped in the
generator it passes, and the verifiers accept the file. The next two programs refuse it.

`python3 scripts/pm_mm/ramified_sound.py` has Lean prove each assumption of `pm-ramified.mm` in this reading: a
formula is a `QF V`, for an arbitrary family of variables V; `|- A` is `QThm S A`, for an arbitrary system S, with
`S.red = true` for ✱12·1 and ✱12·11 only; a judgment is the equality of its two sides as formulas of Lean. A
formula or function variable may depend on every variable of the statement that no `$d` keeps out of it, and two
variables with no `$d` between them may be the same: each such case is a Lean statement of its own, 193 in all.
The proofs for the rules under a quantifier use Lean's axiom `Quot.sound`, through `funext`.

With `metamath/pm-ramified-compr.mm` as its argument it has Lean prove that file's assumptions, as 200 Lean
statements. `|- Lowest A` is read as "A may be a value of a function of order 1" (`Lvl A 1`), and `cmp-1` and
`cmp-2` as `QThm.compr1` and `QThm.compr2` (PM/Quant.lean) for a system with comprehension that admits such
formulas at the types of the predicative functions of one and of two individuals.

**Are the `$d` needed?** The assumptions of `pm-ramified.mm` have 92 `$d` pairs. With one pair dropped, the
assumption still holds in 5 cases, which Lean proves. In the other 87 Lean refuses the proof written for the
rule. A refused proof does not show that the weakened rule is false; the first structure does, with a
counterexample to each of the 87.

</details>

<details>
<summary>What is trusted, in detail</summary>

- **The reading.** That the notation above is Lean's formula is what `scripts/pm_mm/RamifiedBase.lean` (the
  statements) and `ramified_sound.py` (the assumptions) say, and their code is trusted.
- **From the assumptions to `PM.QThm`.** Take the reading at a family V with a variable of each of the three
  types. Each theorem that states a formula, with its translated hypotheses, is then a theorem of `PM.QThm`;
  each judgment lemma is an equality of Lean formulas. This is an induction over the files' own proofs, which no
  program carries out. It covers them because none builds a judgment or a `Lowest A` as an argument of a formula:
  inside a formula neither has a reading in Lean. It does not cover every proof that could be written from these
  assumptions. The finite structures do: they give both a truth value wherever they stand.
- **That the reading is not trivial.** A variable of each type is needed because a Metamath proof may use a
  variable its statement does not show. It does not exclude triviality: at the family with exactly one variable
  of each type, `PM.QThm` with reducibility proves every formula (`trap_unit`, PM/Trap.lean;
  [SEMANTICS.md](SEMANTICS.md#consistency-is-stated-at-a-models-variables)). What excludes it is that the bare
  proposition p is not a theorem at the variables of a structure with two individuals, so not at every V either
  (`consistent`, `consistent_all`, PM/Models/Finite.lean). Independently of Lean, p is false in the first
  structure above, so it has no proof in `pm-ramified.mm`.
- **Which of the two axioms a theorem rests on.** In Lean one flag, `S.red`, allows both ✱12·1 and ✱12·11. That
  they come apart is shown on the Metamath side, by what each proof cites and by the structures above.
- **That each proof is the Lean derivation.** The comparison covers which rules and theorems are applied to which
  premises, not the formulas put in for their variables, which the verifiers require only to fit. The program
  that reads the Lean proofs (`ExportRamified.lean`) is trusted.
- **The evaluator** of the finite structures is trusted. As a check of it, each theorem of a file whose proof
  rests only on assumptions true in a structure is evaluated there, and found true.
- There is no companion file with every judgment carried out, as `pm-unfolded.mm` is for pm.mm.

</details>

## From the assumptions to the theorems, in a structure

The results on what has no proof use this step: **if every assumption of a file holds in a structure, so does
every theorem.** It is proved here in words, for Metamath's rule of proof with its `$d` conditions. No program
checks the argument.

<details>
<summary>The proof</summary>

**Values.** Take places, infinitely many of each of the sorts `ind`, `p1` and `p2`. An *assignment* gives each
place a value of its sort in the structure, none of the three sorts being empty. An *instance* of a statement
gives

- to each of its individual and predicative variables x a place ρ(x), of its sort;
- to each of its formula and function variables v a function I(v), from assignments to values of the sort of v
  (truth values, or truth functions of one or more arguments), which depends on finitely many places only;

so that for a `$d` between x and y the places ρ(x) and ρ(y) differ, and for a `$d` between x and v the function
I(v) does not depend on ρ(x). In an instance each expression E has a value E[s] at an assignment s: x has
s(ρ(x)); v has I(v)(s); `( \ x . A )` has the function that takes d to A[s′], where s′ is s with d at ρ(x);
`( ph x )` has the value of ph at that of x; and each other sign has the meaning `ramified_models.py` gives it,
`[ A =Df B ]` being true at s when A[s] and B[s] are equal. Whether `Lowest A` is true at s is the structure's
to say: it is a condition on the function that takes each assignment s′ to A[s′], and it may depend on the
values s gives to the places of sort `p1` and `p2` on which that function depends, and on no other place. In a
structure with constant functions only, it is that A[s′] is A[s] for every s′ that gives the places of sort `p1`
and `p2` the values s gives them. This defines one value for E, because E is built up in one way only: it is a
variable, or begins with `-.`, `Lowest`, `[` or `(`; as brackets pair, its parts are found from left to right;
and the constants between them, with the sorts of the parts, tell which syntax axiom was used.

**Truth.** In an instance, `|- A` is *true* if A[s] is true for every s. A statement with its hypotheses
*holds* if its conclusion is true in each instance in which all its hypotheses are.

**Two remarks.** (1) If E[s] depends on a place, then the place is ρ(x) for an x in E, or I(v) depends on it for
a v in E. (2) Let σ put an expression σ(v) for each variable v of a statement B, a variable for each individual
or predicative one, as it must, since no syntax axiom builds a term of those sorts. Given an instance (ρ, I) of
the expressions σ(v), put ρ′(x) = ρ(σ(x)) and I′(v)(s) = σ(v)[s]. Then for every expression E of B, σ(E) has at
each s, in (ρ, I), the value that E has in (ρ′, I′). Both go by recursion on E. In (2), at `( \ x . A )`, each
side changes s at the same place, ρ(σ(x)), and a variable of σ(v) that the abstraction captures is captured on
both sides.

**Claim.** If each assumption of a file holds in the structure, so does each theorem.

**Proof.** By induction on the order of the theorems in the file. Let T be one, and take an instance of it in
which its hypotheses are true. Its proof may use variables that T does not mention: give those of the sorts
`ind`, `p1`, `p2` places that differ from each other and from every place used so far, those ρ gives and those
an I(v) depends on, and give the others constant functions. Now all the `$d` of the proof are respected. We show
that each step of the proof that begins with `|-` is true in this instance (ρ, I); the others build
formulas and terms. A hypothesis of T is. Any other such step cites a statement B, an assumption or an earlier
theorem, with expressions σ(v) for its variables. Then (ρ′, I′) is an instance of B. For a `$d` of B between a
and b, Metamath requires that σ(a) and σ(b) have no variable in common and that every variable of one has a `$d`
in T with every variable of the other. If a and b are individual or predicative variables, ρ′(a) and ρ′(b)
therefore differ. If a is one and b is a formula or function variable, no I(u) with u in σ(b) depends on ρ(σ(a))
and no variable in σ(b) has that place, so by (1) I′(b) does not depend on it. (A `$d` between two formula or
function variables is not needed.) The hypotheses of B, with σ applied, are earlier such steps, so true, and by
(2) those of B are true in (ρ′, I′). B holds, by assumption or by the induction. So its conclusion is true in
(ρ′, I′), and by (2) the step is true in (ρ, I). The last step is the conclusion of T. ∎

**What the evaluator tries is enough.** Suppose an assumption does not hold: in some instance its hypotheses are
true and its conclusion is not. In an assumption that asserts something `Lowest` stands only right after `|-`. If the conclusion is
`|- A`, A without `Lowest`, it is false at some s. Keep s fixed at every place but the ρ(x); what is left is a
value for each of the statement's variables, depending on those a `$d` does not keep out, and an identification
of some of them, and the evaluator tries all of these. If the conclusion is `|- Lowest A`, in a structure with
constant functions only, there are s and s′ that give `p1` and `p2` places the same values, with A[s] and A[s′]
different. The evaluator adds one individual variable to such a statement, which every formula variable may
depend on; let its two values stand for the values s and s′ give to the other places of sort `ind`. This too is
among the cases tried.

</details>

## Reproduce

```
bash scripts/pm_mm/fetch_verifiers.sh DIR            # the three verifiers, at the commits CI pins
python3 scripts/pm_mm/pm_ramified.py                 # write the file; --check compares it
python3 scripts/pm_mm/ramified_sound.py              # Lean proves the assumptions
python3 scripts/pm_mm/ramified_models.py             # the finite structures
python3 scripts/pm_mm/ramified_compr.py              # write pm-ramified-compr.mm, and evaluate it; --check compares it
python3 scripts/pm_mm/ramified_sound.py metamath/pm-ramified-compr.mm
python3 -m unittest tests/test_pm_ramified.py tests/test_pm_ramified_compr.py   # with the verifiers named as docs/PM_MM.md says
```

# Typical ambiguity

[← back to the documentation](README.md)

PM proves a proposition once and then uses it in other types. The Introduction says of it: "we may replace the type of
individuals by any other type, provided we make a corresponding change in all the other types occurring in the same
context" (Vol. I, p. 68). ✱12 says why, by a remark about proofs: "if we prove any proposition on the assumption that
one of our variables is an individual, and another is a function of order n, the proof will still hold if, in place of
an individual, we take a function of order m, and in place of our function of order n we take a function of order n + m,
with corresponding changes for any other variables that may be involved" (p. 172). Volume II states it for classes as
well: "whatever can be proved for lower types, whether functional or extensional, can also be proved for higher types"
(p. xii).

**What is proved here**

1. *For the theorems of the library's system.* Take any type and put it for the type of individuals, in every variable
   at once. A theorem stays a theorem (`QThm.raise`, `QThm.raise_full`). For a system with PM's primitive propositions
   ✱1, ✱10, ✱12·1 and ✱12·11, or with ✱1 and ✱10 alone, there is no further condition. For a system with an axiom of
   comprehension, which PM does not state, there is one: [below](#when-it-holds).
2. *For finite proofs.* The same for proofs written out as finite data. The new proof has the lines of the old one, in
   the same order, with the types changed and nothing else (`QProof.raise`, `QProof.lines_raise`).
3. *For classes and relations in the place of individuals.* What has a finite proof is a theorem when it is read of
   classes, of relations, of classes of classes and so on, in a system with ✱12·1 and ✱12·11 (`QProof.at_kind`).

**What is not proved**

- *Nothing goes down.* PM says that "there will be existence-theorems which hold for higher types but not for lower
  types" (Vol. I, p. 68). ∃!2 is a theorem for functions, given something they are functions of, and not for individuals
  (`two_has_no_way_back`; Vol. II, p. xii).
- *All types move together*, with one type for individuals. Nothing is said about changing the type of one variable and
  not that of another.
- *Nothing is said about further assumptions.* That there is an individual, how many there are, or the multiplicative
  axiom is not a primitive proposition here. As a hypothesis inside a proposition such an assumption is raised with the
  rest, and what it then says is about the higher type. PM says the same of the number of individuals: the type may be
  replaced so long as this number "is not asserted, but is merely assumed hypothetically" (p. 68).
- *Points 2 and 3 are about propositions with a finite proof.* That the theorems of the library have finite proofs is
  not proved; see [what a logician may ask](#what-a-logician-may-ask).

The Lean files are `PM/Types/Raise.lean` (point 1), `PM/Types/Finite.lean` (points 2 and 3) and
`PM/Types/Examples.lean`. None of their declarations uses an axiom of Lean. This is claim B16 of
[PM_CLAIMS.md](PM_CLAIMS.md). Claim B2, that each theorem is stated for arbitrary types, is another matter: there one
Lean proof serves every type, and here one derivation is turned into another.

## What putting a type for individuals does

Let a be the type. In each type built from that of individuals, a takes its place (`Ty.raise a`):

| Before | After |
|---|---|
| an individual | a thing of the type a |
| a predicative function of individuals | a predicative function of things of the type a |
| a function of such functions | a function of functions of things of the type a |
| a type of order n | a type of order n + m, where m is the order of a (`Ty.ord_raise`) |
| the same type twice; two different types | the same type twice; two different types (`Ty.raise_inj`) |

The last line is PM's proviso, in the form it takes here. "In order that our principle about lower and higher types may
be true, it is necessary that any relation there may be between two types occurring in a proposition should be
preserved" (Vol. II, p. xiii). PM's own example there is about types that a proposition names (Indiv, and Kl defined
from it). No formula of the library names a type; types belong to its variables.

A formula keeps its form (`QF.raise`). The signs that PM defines are abbreviations here, so each goes to the same sign
at the new types; Lean confirms this by computation for the connectives, ∃, formal implication and equivalence, =,
descriptions of terms, and for classes of terms and relations between terms ∈, =, ⊂, ∃!, ∩, V and xRy
(`check_raise_connectives` to `check_raise_rel`). So a statement about classes of individuals becomes the same statement
about classes of things of the type a.

Predicate letters are different, because a letter such as ψ in ψx takes individuals only. A formula has to be put for
it. The theorems allow any formula. PM's case is a function variable for each letter, of the same number of arguments
and of order m + 1 where the letter was of order 1 (`RaisedLetters`, for letters with up to two arguments, since the
library has function variables of one and of two arguments).

## When it holds

Exactly when the raised forms of the instances of comprehension, ✱12·1 and ✱12·11 that the first system has are theorems
of the second (`QThm.raise_iff`). The rules of ✱1 and ✱10 ask nothing. The cases:

| The first system | The second system | What is put for the letters | Result |
|---|---|---|---|
| ✱1 and ✱10, with or without ✱12·1 and ✱12·11 | the same | any formulas | always (`QThm.raise`) |
| the same with comprehension | with ✱12·1, ✱12·11 and comprehension, in any of the four styles | any formulas | always (`QThm.raise_full`) |
| with comprehension, without ✱12·1 and ✱12·11, in one of the four styles | the same | formulas of order at most m + 1 in the count of the style, and matrices where the style asks for matrices | always (`QThm.raise_styles`) |
| the same, in the two styles that count a real variable at its own order (p. 55) | the same | function variables, as PM describes | always (`RaisedLetters.fit`) |
| the same, in the lowest-order style that counts a real variable as an argument (p. 54) | the same | function variables | not always, even if individuals stay individuals (`not_raise_lowestOrder_asArgument`) |
| the same, in the matrix style that counts a real variable as an argument | the same | function variables | not examined |

The four styles are the readings of "predicative" in [TYPES_DESIGN.md](TYPES_DESIGN.md). In the first two rows neither
the style nor the letters matter.

## Finite proofs

`PM/Types/Finite.lean` has formulas and proofs as finite data: variables with their types, propositional letters, f!x
and f!(x, y), ∼, ∨, (x), and proofs from ✱1·1 to ✱1·6, ✱10·1, ✱10·11, ✱10·12, ✱12·1 and ✱12·11, each substitution
written out. Classes, relations and descriptions have no sign of their own, since PM's definitions replace them by
formulas without them. As on p. 172 every matrix is built from function variables. A function of any order above its
argument may be a variable, real or apparent.

For such a proof PM's remark is a statement about what is on the page: "all our proofs can be repeated symbolically
unchanged" (Vol. II, p. xiii). The file has it in that form. An example is ✱13·15, x = x, proved in six lines from ✱1·2,
✱1·3, ✱1·6, ✱1·1 and ✱10·11: `check_finite13_15_lines` displays the six lines at individuals and at any type.

## Classes, relations and descriptions

There are two ways to go up from individuals, and PM means both.

- *From individuals to functions.* Then classes of individuals become classes of functions. This is points 1 and 2. It
  needs nothing about classes, since a class is an abbreviation in a formula.
- *From individuals to classes.* A class is no value of a variable: "f of the class" is an abbreviation (✱20·01), and an
  apparent class is an apparent predicative function (✱20·07). So the class cannot simply be put for the individual, and
  PM proves the primitive propositions again for classes (✱20·6 to ✱20·71). This is point 3. The proof needs two things.
  One is ✱12·1, used as in ✱20·112. The other is that every formula that can be written treats identical classes alike,
  which is proved by going through the finite formula (`QExpr.atKind_congr`). For a formula of the library at large it
  is not a theorem, since a Lean function may tell identical classes apart.

In point 3 the = of a finite formula, written out by ✱13·01, is read as the identity of the classes or relations
(`ident_at_kind`, which is ✱20·19 for classes). PM concluded from ✱20 and ✱21 that "all propositions hitherto given
apply to classes as well as to individuals" (p. 209); rows D8 and D9 of [PM_CLAIMS.md](PM_CLAIMS.md) say what of that is
proved.

## Existence

Raising adds no assumption that something exists, and it takes none away. ✱24·52, ∃!V, has a real variable in its proof,
and "The assumption that there is something is involved in the use of the real variable" (p. 239). When the proof is
raised, the real variable is raised too, and the assumption is then that there is something of the new type
(`raise_24_52`). In the finite calculus the types of the real variables in use are written beside each formula, and they
are raised with it.

## What a logician may ask

*Is this about provability, or about one choice of variables?* The variables of the library's formulas are the elements
of Lean types, and a theorem of the library is stated for every such family of types. Point 1 turns a derivation at one
family into a derivation at another: the first family is the second with the new types read as the old. So what is a
theorem at every family is a theorem at every family after raising, and nothing uniform is assumed in the step.

*Is a derivation in the library a proof?* Not as a page of print is. ✱10·11 there has one premiss for each value of the
variable, and a function of a variable is any Lean function. That is why points 2 and 3 are stated for proofs that are
finite data. A finite proof gives a theorem of the library at every family of variables (`QProof.toQThm`). The other
direction, that what the library proves at every family has a finite proof, is the open half of adequacy
([ROADMAP.md](ROADMAP.md), "Finite syntax and adequacy").

*Do PM's formulas show their types?* They do not, and here they do: a finite formula carries the types of its variables.
Which types can be given to a formula printed without them is a question about significance.
[SIGNIFICANCE.md](SIGNIFICANCE.md) treats it for a small part of PM's signs.

*Is the general result more than PM says?* In one way: any formula may be put for a predicate letter. PM speaks of
functions with corresponding types. The more general statement is easier to use and has the same proof.

*Is this the axiom of typical ambiguity?* No. It is a rule: if a formula is a theorem, the raised formula is one. For
simple type theory that is well known. T. Forster puts it so: "whenever one has a proof of a formula Φ one also has a
proof of Φ⁺", Φ⁺ being Φ with all types raised by one (["Quine's New
Foundations"](https://plato.stanford.edu/entries/quine-nf/), *Stanford Encyclopedia of Philosophy*, section 3). S.
Feferman has it as a theorem (["Typical ambiguity: trying to have your cake and eat it
too"](https://math.stanford.edu/~feferman/papers/Ambiguity.pdf), section 3, Theorem 1). Here it is proved for the
library's system, which has orders and ✱12·1 and ✱12·11, with the condition under which it holds when there is
comprehension. The axioms of typical ambiguity that E. Specker studied say more, that Φ and Φ⁺ are equivalent for every
sentence Φ (M. Crabbé, "Ambiguity and stratification", *Fundamenta Mathematicae* 101 (1978), p. 11). The library's
system has the rule and does not prove all of them: that ∃!2 for individuals and ∃!2 for the predicative functions of
individuals are equivalent is not a theorem at every family of variables, given an individual
(`two_not_equivalent_raised`).

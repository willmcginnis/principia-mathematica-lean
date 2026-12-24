# Typical ambiguity

[← back to the documentation](README.md)

Take a proof, written out line by line, in which some of the variables are individuals. Put any one type for the type of
individuals throughout it, and change the types of the other variables to match. The result is again a proof. That is
proved here for finite proofs from the primitive propositions of ✱1, ✱10 and ✱12 ([the
list](#which-primitive-propositions)). For the system that this library uses from ✱10 on it is proved of theorems: a
formula that is a theorem whatever its variables range over is still one when its types are changed so. This system can
also have an axiom of *comprehension*, which says that for a formula φx of suitable order there is a function f, a
possible value of a variable, with fx equivalent to φx for every x. Where that is used there is [a condition](#when-it-holds).

*Principia* (PM) relies on this whenever it proves a proposition once and then uses it in other types. The Introduction
says: "so long as the number of individuals is not asserted, but is merely assumed hypothetically, we may replace the
type of individuals by any other type, provided we make a corresponding change in all the other types occurring in the
same context" (Vol. I, p. 68). ✱12 says it of proofs: "if we prove any proposition on the assumption that one of our
variables is an individual, and another is a function of order n, the proof will still hold if, in place of an
individual, we take a function of order m, and in place of our function of order n we take a function of order n + m,
with corresponding changes for any other variables that may be involved". And it gives the reason: "This results from
the assumption that our primitive propositions are to apply to variables of any order" (p. 172).

**The library makes the same assumption: each of its rules is stated for every type.** So a step by a rule of ✱1 or ✱10
with its types changed is a step by the same rule. So is a step by ✱12·1 or ✱12·11, if the new system has these rules.
The proof is a short induction over the steps. For finite proofs it needs one lemma, that the types can be changed
before or after one variable is put for another ([below](#finite-proofs)). Comprehension is different: there it has to be
shown that what the step becomes is a theorem of the new system. What the theorems on this page add is:

- *The new proof itself.* PM says that we "see" that a proposition proved in the lowest type holds in the others (Vol.
  II, p. xiii). Here one proof is turned into the other, line by line, and the orders of the new types are as p. 172
  says.
- *Where PM's reason is not enough.* It is enough as long as the rules of ✱1, ✱10 and ✱12 are kept. For an axiom of
  comprehension, which PM does not state as such, there is [a condition](#when-it-holds).
- *Classes and relations in the place of individuals.* PM explains a variable class by a variable function. So a step by
  ✱12·1 or ✱12·11 does not simply become another such step, and the proof uses that a finite formula treats identical
  classes alike.

**What is proved here**

1. *For the theorems of the library's system.* The library takes the variables of each type from a type of Lean. A
   choice of these is called a *family of variables*, and a proposition of PM is proved for every family. Put any one
   type for the type of individuals in all the variables of a formula at once. If the formula is a theorem at every
   family, so is the new one (`QThm.raise`, `QThm.raise_full`). For ✱1 and ✱10, with or without ✱12·1 and ✱12·11, there
   is no further condition. With comprehension there is one ([when it holds](#when-it-holds)).
2. *For finite proofs.* The same for proofs written out as finite data. The new proof has the lines of the old one, in
   the same order, with the types changed and nothing else (`QProof.raise`, `QProof.lines_raise`).
3. *For classes and relations in the place of individuals.* What has a finite proof is a theorem when it is read of
   classes, of relations, of classes of classes and so on, given by predicative functions, in a system with ✱12·1 and
   ✱12·11 (`QProof.at_kind`).

**What is not proved**

- *There is no rule for going down.* PM says that "there will be existence-theorems which hold for higher types but not
  for lower types" (Vol. I, p. 68). In every system with ✱12·1 and ✱12·11, ∃!2 is a theorem for predicative functions,
  given something they are functions of. For individuals it is not one at every family of variables, even given an
  individual (`two_has_no_way_back`; Vol. II, pp. xii and xiii).
- *All types move together*, with one type for individuals. If only some of them are changed, says PM, what results "may
  be in fact untrue" (Vol. II, p. xiv). Nothing about such a change is proved here.
- *Nothing is said about further assumptions.* That there is an individual, how many there are, or the multiplicative
  axiom is not a primitive proposition here. As a hypothesis inside a proposition such an assumption is raised with the
  rest, and what it then says is about the higher type. This is PM's "merely assumed hypothetically".
- *Points 2 and 3 are about propositions with a finite proof.* That the theorems of the library have finite proofs is
  not proved; see [what a logician may ask](#what-a-logician-may-ask).

The Lean files are `PM/Types/Raise.lean` (point 1), `PM/Types/Finite.lean` (points 2 and 3) and
`PM/Types/Examples.lean`. None of their declarations uses an axiom of Lean. This is claim B16 of
[PM_CLAIMS.md](PM_CLAIMS.md). Claim B2, that each theorem is stated for arbitrary types, is another matter: there one
Lean proof serves every type, and here one derivation is turned into another.

## Which primitive propositions

PM has two methods for propositions with *apparent* variables, which are now called bound (PM calls the free ones
*real*): that of ✱9, and the "alternative method" of ✱10 (p. 144). The library's system (`QThm`) and the finite calculus
of point 2 (`QProof`) follow the second.

| In PM | In the library's system | In the finite calculus |
|---|---|---|
| ✱1·1, and ✱1·11 for functions of one or more real variables | one rule, for all formulas: from p and p ⊃ q to q. The p in the two is one formula, so its variables have the same types in both | the same |
| ✱1·2 to ✱1·6 | rules, for all formulas, with apparent variables or without | the same |
| ✱1·7, ✱1·71: ∼p and p ∨ q are elementary propositions if p and q are | no rules. ∼p and p ∨ q are formulas if p and q are | the same |
| ✱1·72: φp ∨ ψp is an elementary function if φp and ψp are elementary functions that take elementary propositions as arguments; the same for functions of several arguments | no rule, and there are no functions of propositions. φx ∨ ψx is a formula if φx and ψx are, with x of one type in both | the same |
| ✱10·1, ✱10·12 (✱9·2, ✱9·25) | rules, for a variable of any type | the same |
| ✱10·11 (✱9·13) | a rule, for a variable of any type: from a proof of φx for each value of x to (x) . φx | the same, but from one proof of φx, x being a real variable |
| ✱10·121 (✱9·14): if φx is significant, φa is so just when a is of the type of x | no rule and no theorem, but built into the syntax. Each variable has a type, and φa is a formula for the things a of that type and for nothing else | the same |
| ✱10·122 (✱9·15): if for some a there is a proposition φa, there is a function φx̂, and vice versa | no rule and no theorem. The first half is built into the syntax: φa is written by giving φx̂ an argument. The converse is not: a type may have nothing in it, and then φx̂ has no argument | the same: there may be no real variable of that type |
| ✱11·07: the two universal quantifiers interchanged, φ(x, y) itself unchanged | no rule; proved as `q11_07` | no rule, and not proved there |
| ✱12·1, ✱12·11 | rules, in the systems that have them | rules, in the proofs that may use them |
| ✱9·1, ✱9·11, "not required" in the alternative method (p. 144) | no rules. ✱9's method has a system of its own ([STAR9_FOUNDATION.md](STAR9_FOUNDATION.md)), and raising is not treated for it | no rules |
| not numbered in PM: comprehension, our reading of ✱10·122 with ✱10·24 ([TYPES_DESIGN.md](TYPES_DESIGN.md)) | a rule, in the systems that have it | no rule |

In the method of ✱9, ✱9·12 extends ✱1·1 and ✱1·11 to propositions and functions that are not elementary (p. 137). On
this page "✱1 and ✱10" means the rules of this table for these numbers.

## What putting a type for individuals does

Let a be the type. In each type built from that of individuals, a takes its place (`Ty.raise a`):

| Before | After |
|---|---|
| an individual | a thing of the type a |
| a predicative function of individuals | a predicative function of things of the type a |
| a function of such functions | a function of functions of things of the type a |
| a type of order n | a type of order n + m, where m is the order of a (`Ty.ord_raise`) |
| the same type twice; two different types | the same type twice; two different types (`Ty.raise_inj`) |

The table is PM's proviso, in the form it takes here: a function moves with its arguments, and types stay the same or
different as they were. "In order that our principle about lower and higher types may be true, it is necessary that any
relation there may be between two types occurring in a proposition should be preserved" (Vol. II, p. xiii). PM's own
example there is about types that a proposition names (Indiv, and Kl defined from it). No formula of the library names a
type; types belong to its variables.

Apart from its predicate letters a formula keeps its form (`QF.raise`). The signs that PM defines are abbreviations
here, so each goes to the same sign at the new types; Lean confirms this by computation for the connectives, ∃, formal
implication and equivalence, =, descriptions of terms, and for classes of terms and relations between terms ∈, =, ⊂, ∃!,
∩, V and xRy (`check_raise_connectives` to `check_raise_rel`). So a statement about classes of individuals becomes the
same statement about classes of things of the type a.

Predicate letters are different, because a letter such as ψ in ψx takes individuals only. A formula has to be put for
ψx, and the theorems allow any formula for each letter and each choice of its arguments. PM's case is a function
variable for each letter, with as many arguments, and of order m + 1 where the letter was of order 1. This is
`RaisedLetters`. It asks that such variables be given, for each letter one of one argument and one of two. The library
has no function variables of three arguments, and a letter with more than two loses its arguments there.

## When it holds

Point 1 speaks of every family of variables. For the new formula at a family V it is enough to have the old one at one
other family, that in which the new types are read as the old: its individuals are the things of the type a in V, and so
on (`Raised V a`). To have the old one at V itself is not enough. At the variables of our model with one individual, (x,
y) . x = y is a theorem for individuals, and for the predicative functions of individuals it is not one
(`raise_needs_every_family`).

Comprehension says that a formula of a suitable order determines a function variable equivalent to it. What is put for a
predicate letter can have too high an order for that, and this is where a condition comes from.

Let it be given what is put for the predicate letters. Then every theorem of the first system goes to a theorem of the
second exactly when the raised forms of the instances of comprehension, ✱12·1 and ✱12·11 that the first has are theorems
of the second (`QThm.raise_iff`). The rules of ✱1 and ✱10 ask nothing. This is a condition for all theorems together;
one theorem may go over where it is not met. One half of it is the induction over the steps, and the other half only
says that these instances are theorems of the first system. The cases:

| The first system | The second system | What is put for the letters | Result |
|---|---|---|---|
| ✱1 and ✱10, with or without ✱12·1 and ✱12·11 | the same, or one with more rules | any formulas | always (`QThm.raise`) |
| the same with comprehension | with ✱12·1, ✱12·11 and comprehension, in any of the four styles | any formulas | always (`QThm.raise_full`) |
| with comprehension, without ✱12·1 and ✱12·11, in one of the four styles | the same | formulas of order at most m + 1 in the count of the style, and matrices (formulas without apparent variables) where the style asks for them | always (`QThm.raise_styles`) |
| the same, in the two styles that count a real variable at its own order (p. 55) | the same | function variables, as PM describes | always (`RaisedLetters.fit`) |
| the same, in the lowest-order style that counts a real variable as an argument (p. 54) | the same | function variables | not always, even if individuals stay individuals (`not_raise_lowestOrder_asArgument`) |
| the same, in the matrix style that counts a real variable as an argument | the same | function variables | not examined |

The *style* of a system says which formulas its comprehension admits. The four styles are the readings of "predicative"
in [TYPES_DESIGN.md](TYPES_DESIGN.md). In the second row it does not matter which of the four the second system has:
with ✱12·1 and ✱12·11 its comprehension holds for every formula (`comprAny1`, `comprAny2`).

## Finite proofs

`PM/Types/Finite.lean` has formulas and proofs as finite data: variables with their types, propositional letters, fx and
f(x, y) for function variables f, ∼, ∨, (x), and proofs from ✱1·1 to ✱1·6, ✱10·1, ✱10·11, ✱10·12, ✱12·1 and ✱12·11, each
substitution written out. Classes, relations and descriptions have no sign of their own, since PM's definitions replace
them by formulas without them. There are no letters for particular functions: what is not a propositional letter is
built from function variables. In one way the calculus goes beyond PM. On p. 172 the variables are "either individuals
or matrices of some order", that is, predicative functions, for which PM writes f!x. Here a function of any order above
that of its argument may be a variable, real or apparent.

For such a proof PM's remark is a statement about what is on the page: "all our proofs can be repeated symbolically
unchanged" (Vol. II, p. xiii). The file has it in that form. One thing has to be proved first, that it does not matter
whether the types are changed before or after a variable is put for another (`QExpr.raise_ren`). An example is ✱13·15, x =
x, proved in six lines from ✱1·2, ✱1·3, ✱1·6, ✱1·1 and ✱10·11: `check_finite13_15_lines` displays the six lines at
individuals and at any type.

## Classes, relations and descriptions

"From all these various modes of extension", says Volume II, "we 'see' that whatever *can be proved* for lower types,
whether functional or extensional, can also be proved for higher types" (p. xii). So there are two ways to go up from
individuals, and PM means both.

- *From individuals to functions.* Then classes of individuals become classes of functions. This is points 1 and 2. It
  needs nothing about classes, since a class is an abbreviation in a formula.
- *From individuals to classes.* PM uses variables "whose values are classes" (p. 5). But "an expression containing a
  variable class is always an abbreviation for an expression containing a variable function" (p. 199; ✱20·01·07). So the
  class cannot simply be put for the individual, and
  PM proves the primitive propositions again for classes (✱20·6 to ✱20·71). This is point 3. The proof uses two things:
  ✱12·1 as in ✱20·112, with ✱12·11 as in ✱20·701 to ✱20·703; and that every formula that can be written treats identical
  classes alike where they stand for individuals, which is proved by going through the finite formula
  (`QExpr.atKind_congr`). For a formula of the library at large it is not a theorem, since a Lean function may tell
  identical classes apart.

In point 3 the = of a finite formula, written out by ✱13·01, is read as the identity of the classes or relations
(`ident_at_kind`, which is ✱20·19 for classes). PM concluded from ✱20 that "all propositions hitherto given apply to
classes as well as to individuals" (p. 209); rows D8 and D9 of [PM_CLAIMS.md](PM_CLAIMS.md) say what of that is proved.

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
theorem at every family is a theorem at every family after raising, and the step looks at one family at a time. In PM's
words, "*all* demonstrable propositions are in the first instance about Indiv, and when so expressed remain true if any
other type is substituted for Indiv" (Vol. II, p. xiv). Where this is seen of a proposition, PM speaks of its "permanent
truth", and adds that the idea applies "in reality to symbolic forms and not to propositions" (the same page). PM starts
there from the lowest type at which the proposition is significant; which type that is, is not asked here.

*Is a derivation in the library a proof?* Not as a page of print is. ✱10·11 there has one premiss for each value of the
variable, and a function of a variable is any Lean function. That is why points 2 and 3 are stated for proofs that are
finite data. A finite proof gives a theorem of the library at every family of variables, in a system that has ✱12·1 and
✱12·11 if the proof may use them (`QProof.toQThm`). The other direction, that what the library proves at every family
has a finite proof, is the open half of adequacy ([ROADMAP.md](ROADMAP.md), "Finite syntax and adequacy").

*If the types were written as parameters, would a proof not serve all types already?* Yes, and the library's
propositions are stated so (claim B2). The theorems here are about a proof at given types, however it was found.

*Do PM's formulas show their types?* For the most part they do not, and here they do: a finite formula carries the types
of its variables. Which types can be given to a formula printed without them is a question about significance.
[SIGNIFICANCE.md](SIGNIFICANCE.md) treats it for a small part of PM's signs.

*Is the general result more than PM says?* In one way: any formula may be put for a predicate letter. PM speaks of
functions with corresponding types. The more general statement is easier to use and has the same proof.

*Is this the axiom of typical ambiguity?* No. It is a rule for raising proofs, under the conditions above: if a formula is
a theorem at every family of variables, the raised formula is one. The axioms that E. Specker studied say more: that Φ and Φ⁺, which is Φ with all types raised by one, are equivalent, for
every sentence Φ. The library's system does not prove all such equivalences: that ∃!2 for individuals and ∃!2 for the
predicative functions of individuals are equivalent is not a theorem at every family of variables, given an individual
(`two_not_equivalent_raised`).

## Earlier work

On PM itself:

- G. Landini, *Russell's Hidden Substitutional Theory* (Oxford University Press, 1998), "The Perils of Typical
  Ambiguity", pp. 258–263. PM's principles about sameness of type, such as ✱9·131 and ✱10·121, are for him statements of
  grammar. "They are entirely avoided if the formal grammar is set out (as we have) with schematically ambiguous
  order\type indices and typical ambiguity is recast as the technique of omitting indices under conventions of
  restoration" (p. 260). This library, too, writes the types, and has no rule for ✱10·121 or ✱10·122. The theorems of
  this page are about something else: what becomes of a proof when the types change.
- B. Linsky, *The Evolution of Principia Mathematica* (Cambridge University Press, 2011), pp. 115 and 116, on the second
  edition. Its Introduction says that "There is no logical matrix of the form f!(φ!ẑ)". Linsky, who quotes it from p.
  xxxi, says that this "seems manifestly incompatible" with reading PM's formulas as typically ambiguous, and asks how
  φx in ✱10 is then to be read when x is replaced by a function. This page is about the first edition, whose p. 172 is
  quoted above, and proves nothing about the second.

On later type theories:

- For simple type theory the rule is well known. T. Forster puts it so: "whenever one has a proof of a formula Φ one
  also has a proof of Φ⁺" (["Quine's New Foundations"](https://plato.stanford.edu/entries/quine-nf/), *Stanford
  Encyclopedia of Philosophy*, section 3). S. Feferman has it as a theorem about sentences (["Typical ambiguity: trying
  to have your cake and eat it too"](https://math.stanford.edu/~feferman/papers/Ambiguity.pdf), section 3, Theorem 1).
- Specker's axioms are given here after M. Crabbé, "Ambiguity and stratification", *Fundamenta Mathematicae* 101 (1978),
  p. 11. The rule, he notes on p. 12, "already holds in type theory", and the axioms add to it.

Here the rule is proved for the library's system, which has orders and ✱12·1 and ✱12·11, with the condition under which
it holds when there is comprehension. We have not searched for an earlier proof for ramified types, and we have not read
E. Specker, "Typical ambiguity" (1962), A. Church, "Comparison of Russell's resolution of the semantical antinomies with
that of Tarski" (1976), or B. Halimi, "Generality of Logical Types", *Russell* n.s. 31 (2011), which by its abstract
treats typical ambiguity as the Prefatory Statement of Volume II describes it.

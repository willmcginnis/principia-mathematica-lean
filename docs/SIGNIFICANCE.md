# Significance

[← back to the documentation](README.md)

*Principia* (PM) prints most of its formulas without types. A formula is *significant* if it is "either true or false"
(Vol. I, p. 48), and for that the types of its parts have to fit together: "x ∈ x" is neither. "Significance is a
property of signs" (p. 50, note). In the rest of this library a formula comes with the types of its variables, so one
that is not significant cannot be written down, and nothing can be said about it. This page describes a pilot, on a
small part of PM's signs, in which it can.

The question matters most for ✱63 to ✱65. PM says there of what type a letter is, by propositions such as x ∈ t₀'α. Such
a proposition is "true whenever it is significant" (p. 419). So it is never false, and what it tells about x and α lies
in when it is significant.

**What is proved here, for these signs**

1. *When a formula can be read.* Each letter has a kind: term, class, relation, class of classes and so on. Each
   occurrence of V, Λ, 1, 2 or ι has a number, and to each number belongs one kind. V and Λ are then classes of things
   of that kind, 1 and 2 are classes of such classes, and ι relates classes of such things to such things. If with
   these kinds the parts of the formula fit together, it can be *read* (`Compat`). For ✱63·5, ✱63·16, ✱64·231, ✱65·2
   and ✱65·13 with 1 the exact condition is proved, and that the proposition is a theorem wherever it can be read
   ([table](#the-propositions-of-the-pilot)).
2. *That the signs for classes and relations are read rightly.* For V, Λ, 1, 2 and each operation PM has a proposition
   that says what it is. Fix the values of the letters. Under [some conditions](#what-each-sign-asks-of-its-parts) these
   propositions determine what each of these signs stands for, up to identity (`Meaning.unique`). Take another way of
   reading the signs, and suppose that the conditions hold for every [admissible](#what-each-sign-asks-of-its-parts)
   choice of values. Then the system proves each formula, read in that way, equivalent to the same formula as it is read
   here (`Meaning.form`).
3. *Whether the two V's of V ∈ V can be of one type.* They cannot. This formula, which we have not found in PM, can be
   read if the second V is a class of things of the kind of the first, and not otherwise. PM's word for the type that such
   a sign receives in one place is its *typical determination* (p. 421).
4. *Where inference goes wrong.* An example in which p and p ⊃ q are each true whenever they are significant, and q is
   significant and false in a model with one individual (`fallacy`). PM warns of such inferences in Vol. II, p. 35.
5. *That the conditions can be computed.* A function finds the kinds at which a formula can be read, or finds that there
   are none, and it is proved right in both cases (`find_some`, `find_none`).

**What it is not**

- *It is our definition, not PM's.* PM says what it is for a propositional function to be significant with an argument
  (p. 43). What is defined here is **kind compatibility under a fixed assignment**: with the kinds given, the parts fit.
  It says nothing more.
- *It is about few signs, and not about orders.* The signs are those in [this table](#what-each-sign-asks-of-its-parts).
  General function letters φx, classes ẑ(φz) and descriptions are not among them. So ✱63·13 and ✱63·108, which have a
  general φ or f, are not propositions of the pilot; the use that PM makes of ✱63·108 is. The propositions of ✱63 to ✱65
  are treated on [a page of their own](SIGNIFICANCE_63_65.md), those with a general φ or f one by one.
- *"Theorem" keeps its premisses.* It means: in every system with ✱12·1 and ✱12·11 ([its primitive
  propositions](TYPICAL_AMBIGUITY.md#which-primitive-propositions)), for all [admissible
  values](#what-each-sign-asks-of-its-parts) of the letters. Every letter has to have a value, one that does not occur in
  the formula too. For a letter for a term any term will do. The value of a letter for a class or a relation has to be one
  that the system proves identical with one given by a predicative function. The theorem does not say that there are such
  values.
- *It is not ✱63 to ✱65.* These chapters are not formalized yet ([PROGRESS.md](PROGRESS.md)), and nothing here counts
  for them.

The Lean files are `PM/Types/Significance.lean` (definitions, and point 2), `PM/Types/SignificancePilot.lean` (points 1,
3 and 4) and `PM/Types/TypeFinding.lean` (point 5). None of their declarations uses an axiom of Lean. This is claim B17
of [PM_CLAIMS.md](PM_CLAIMS.md).

## What each sign asks of its parts

A *kind* is a type of terms, or the classes of things of a kind, or the relations of things of one kind to things of
another. An *assignment* gives a kind to each letter, and one to each number that an occurrence of V, Λ, 1, 2 or ι
carries. Occurrences with the same number get the same kind, those with different numbers may get different ones. What
the number gives is the underlying kind: V and Λ are classes of things of that kind, 1 and 2 are classes of such
classes, and ι relates classes of such things to such things. So V ∈ V, printed without types, is one of two formulas
here, V₀ ∈ V₀ or V₀ ∈ V₁. The example is Feferman's
([below](#earlier-work)); we found no V ∈ V in Volume I. What PM does print is κ = Λ . ⊃ . s'κ = Λ (✱40·21), where "the
two Λ's are of different types" (p. 323), and next to it ✱40·22, Λ ∈ κ . ⊃ . p'κ = Λ, where they "are of the same
type". A letter has one kind throughout a formula, also when it is *apparent*, that is, bound (PM calls a free letter
*real*). Where PM prints one apparent letter in two scopes, as in (x) . φx : (x) . ψx, two letters are written here,
unless they are to be of one kind.

| Sign | What it asks | What it then is | In PM |
|---|---|---|---|
| x ∈ α | α is a class of things of the kind of x | a proposition | where α is null, the type of its members is read as "the type to which x belongs when 'x ∈ α' is significant" (p. 419) |
| x = y | x and y are of one kind | a proposition | t'x, the type of x, consists of "every y for which there is such a proposition, whether true or false, as 'y = x'" (p. 419) |
| α ⊂ β | α and β are classes of things of one kind | a proposition | from its definition, x ∈ α . ⊃ₓ . x ∈ β (✱22·01), with one x |
| ∃!α | α is a class | a proposition | from its definition, (∃x) . x ∈ α (✱24·03) |
| R ⪽ S | R and S are relations of things of the same two kinds | a proposition | from its definition, xRy . ⊃ₓ,ᵧ . xSy (✱23·01), with one x and one y |
| ∃̇!R | R is a relation | a proposition | from its definition, (∃x, y) . xRy (✱25·03) |
| xRy | R is a relation of things of the kind of x to things of the kind of y | a proposition | from its definition (✱21·01·02); any relation R "is of the same type as t₀'D'R ↑ t₀'ᗡ'R" (p. 429), and the type of the null relation is "fixed by the types of the terms concerning which the denial that it holds is significant" (p. 241) |
| ∼p, p ∨ q | that p, and q, can be read | a proposition | "'p ∨ q' and '∼p' are only significant when p and q are propositions" (pp. 147 and 148) |
| (x) . p | that p can be read, x having the kind assigned to it | a proposition | "(x) . Fx and (∃x) . Fx only apply to functions" (p. 147); that x has its kind from the assignment is ours |
| V, Λ | nothing | a class of things of the kind assigned | both are "ambiguous as to type"; Λ is "of the type next above that of an x concerning which 'x ∈ Λ' is significant and false" (p. 229) |
| 1 | nothing | a class of classes of things of the kind assigned | "ambiguous as to type: it means 'all unit classes of the type in question'" (p. 363); "1 is a class of classes" (p. 434) |
| 2 | nothing | a class of classes of things of the kind assigned | "the class of all couples of the form ι'x ∪ ι'y (where x ≠ y)" (p. 376) |
| −α | α is a class of things of some kind | a class of things of that kind | it "consists of all objects, of the type next below α, which are not members of α" (p. 217) |
| α ∪ β, α ∩ β | α and β are classes of things of one kind | a class of things of that kind | from their definitions (✱22·02·03), with one x |
| ι'x | nothing | a class of things of the kind of x | "always of the next type above that of x" (p. 420) |
| ι | nothing | a relation of classes of things of the kind assigned to things of that kind | from its definition as the R⃗ of identity (✱51·01); if R is homogeneous, R⃗ and its companion R⃖ are not, "but relate a class to objects of the type of its members" (p. 256) |
| s'κ | κ is a class of classes of things of some kind | a class of things of that kind | "It is required for the significance of p'κ and s'κ that κ should be a class of classes" (p. 319); s'κ is "of the next type below that of κ" (p. 420) |
| D'R, ᗡ'R | R is a relation | a class of things of the kind of its referents, of its relata | R "is of the same type as t₀'D'R ↑ t₀'ᗡ'R" (p. 429) |
| C'R | R is a relation of things of one kind to things of the same kind | a class of things of that kind | "the field is only significant when R is a homogeneous relation" (p. 260) |
| R''β | R is a relation, and β is a class of things of the kind of its relata | a class of things of the kind of its referents | from its definition, x̂{(∃y) . y ∈ β . xRy} (✱37·01), with one y |
| R⃗ | R is a relation | a relation of classes of things of the kind of its referents to things of the kind of its relata | if R goes "from objects of type x to objects of type y, then R⃗ must go from objects of type t'x to objects of type y" (p. 435) |
| α ↿ R, R ↾ β, α ↿ R ↾ β | R is a relation; α is a class of things of the kind of its referents, β one of the kind of its relata | a relation of the kind of R | from their definitions (✱35·01·02·03) |
| α ↑ β | α and β are classes | a relation of things of the kind of α's members to things of the kind of β's | from its definition, x̂ŷ(x ∈ α . y ∈ β) (✱35·04); any relation R "is of the same type as t₀'D'R ↑ t₀'ᗡ'R" (p. 429) |
| x ↓ y | nothing | a relation of things of the kind of x to things of the kind of y | from its definition, ι'x ↑ ι'y (✱55·01) |
| R ∩̇ S | R and S are relations of things of the same two kinds | a relation of that kind | from its definition (✱23·02), with one x and one y |
| ṡ'λ | λ is a class of relations of things of some two kinds | a relation of that kind | "should be a class of relations", PM says of λ in ✱53·21, where ṡ'λ occurs with ṗ'λ (p. 370) |
| Cl'α | α is a class of things of some kind | a class of such classes | the class of all sub-classes of α, from its definition (✱60·01), with one kind for β and α in β ⊂ α; in Cl ex'Λ = Λ ∩ Cls (✱60·33) the Λ on the right "is of higher type than the Λ on the left" (p. 408) |
| Rl'P | P is a relation | a class of relations of the kind of P | from its definition (✱61·01), with one kind for R and P in R ⪽ P; Rl'(t₀'α ↑ t₀'β) is the type of the relations "whose referents are of the type of members of α while its relata are of the type of members of β" (p. 429) |

The first three columns say what the library does, where these signs have had these types from the start. Much on this
page rests on them, so the last column says what we go by in PM. "From its definition" means that we infer the row from
PM's definition of the sign, and from what PM says of classes and relations and their members. The other signs of the
pilot are written out by PM's definitions: t'x is ι'x ∪ −ι'x (✱63·01), t₀'α is α ∪ −α (✱63·02), t²'x is t't'x (✱63·04),
and ⊃, . and ≡ are made of ∼ and ∨. A formula can be read in one way at most under an assignment (`PReads.eq_of`), so
what it says there is settled.

An apparent letter gets its kind as a real one does, from the assignment. PM's rule in Volume II is another: the types
of the real variables are assigned first, then those of the constant symbols, and "The types of the apparent variables,
if any, will then be completely determinate" (p. xv). That is not proved here for the formulas of the pilot. In (x) . x =
x, for one, the sign = carries no number, and nothing but the assignment settles the kind of x.

What a sign stands for is given by the library's own definitions (`Reads.den`). One can doubt that the link is right,
since a wrong link would also give some proposition for every formula. `Meaning.unique` answers this. PM has a
proposition for each operation that says what its members are, or what it relates to what: for ∩, ∪ and − ✱22·33·34·35,
for V and Λ ✱24·104·105, for D, ᗡ and C ✱33·13·131·132, for ↿ and ↾ ✱35·1·101·102, for s ✱40·11, for ι'x ✱51·15, for 1
✱52·11, for 2 ✱54·101, for ↑ ✱35·103, for ↓ ✱55·13, for R''β ✱37·1, for ∩̇ ✱23·33, for ṡ ✱41·11, for Cl ✱60·2, for Rl
✱61·2, for ι ✱51·1, and for R⃗ ✱32·1. In the last two α = ŷ(y = x) and α = x̂(xRy) are said here of the members of α,
as ✱20·33 allows.

Take a system with ✱12·1 and ✱12·11 and an assignment of kinds. Values for the letters are *admissible* if every letter
has one, a letter that does not occur in the formula included, and if the system proves of the value of each letter for
a class or a relation that it is identical with one given by a predicative function. Of the value of a letter for a term
nothing is asked. Take admissible values for the letters, and any other way of giving a value to each sign. Suppose that

- each letter keeps its value,
- the value of each sign meets the same requirement as the value of a letter, and
- PM's proposition about each operation is a theorem, whatever signs of the pilot its parts are.

Then the value of each sign is identical with the one it has here. If all this is so for all admissible values of the
letters, each formula says something equivalent to what it says here (`Meaning.form`). In the proposition for 2, the
ι'x, ι'y and ∪ that say what a couple is are the library's.

That is about what a sign stands for, and it leaves two things untested. The readings of ∈, =, ⊂, ∃!, xRy, ∼, ∨ and (x)
are the library's throughout. And the table above is taken for granted: another table would need another definition of
`Compat`, and `Meaning` does not say which is right.

## The propositions of the pilot

| Proposition | It can be read just when | In Lean |
|---|---|---|
| ✱63·5. x ∈ t₀'α . ≡ . α ∈ t²'x . ≡ . α ⊂ t'x . ≡ . t'x = t₀'α, and each of its four members | α is a class of things of the kind of x | `compat63_5`, `compat63_5_members` |
| ✱63·16. x ∈ t'y . ≡ . y ∈ t'x . ≡ . ∃!t'x ∩ t'y . ≡ . t'x = t'y, and each of its four members | x and y are of one kind | `compat63_16`, `compat63_16_members` |
| ✱65·2, written out: the R⃗ of t'x ↿ R ↾ t'y is t²'x ↿ R⃗ ↾ t'y | R is a relation of things of the kind of x to things of the kind of y | `compat65_2` |
| The step by ✱63·108 in its Dem. (p. 436). z ∈ α . ≡_z . w ∈ t'y . zRw : ≡ : w ∈ t'y : z ∈ α . ≡_z . w ∈ t'y . zRw | α is a class of things of the kind of z, w is of the kind of y, and R is a relation of the one kind to the other | `compat_line65_2`, `compat_part`, `part65_2` |
| The first two parts of the conclusion of ✱64·231. D'R ∈ t'D'Q . ᗡ'R ∈ t'ᗡ'Q | R and Q are relations of the same two kinds | `compat64_231_dom` |
| ✱64·231. R ∈ t'Q . ⊃ . D'R ∈ t'D'Q . ᗡ'R ∈ t'ᗡ'Q . C'R ∈ t'C'Q | R and Q are relations within one kind, the same for both | `compat64_231` |
| ✱65·13 with 1 for β. α = 1ₓ . ≡ . α = t'x ∩ 1 . ≡ . α ⊂ t'x . α = 1 | x is a class of things of some kind, α is a class of such classes, and each of the three 1's is the class of unit classes of things of that kind; 1ₓ is 1 ∩ t'x (✱65·01) | `compat65_13_one` |
| t'x ∩ 1 = 1 (p. 435) | x is a class of things of the kind that belongs to the first 1, and the second 1 is the same 1 | `compat_one` |
| V ∈ V, with two determinations | the second V is a class of things of the kind of the first | `compat_univ_mem` |
| V ∈ V with one determination; x ∈ x; t'α ≠ t₀'α | never | `not_compat_univ_self`, `not_compat_self`, `not_compat_t_ne_t0` |

Wherever one of them can be read it is a theorem (`everywhere63_5`, `everywhere63_16`, `everywhere65_2`, `step65_2`,
`everywhere64_231`, `everywhere65_13_one`, `everywhere_one`, `everywhere_univ_mem`). This holds with any signs of the
pilot in the places of the real letters, not for letters only. Exactly (`Everywhere`): in every system with ✱12·1 and
✱12·11, under every assignment at which the formula can be read, for all admissible values of all the letters, those that
do not occur in it included.

Some remarks on the table.

- ✱63·5 and ✱63·16 are proved member by member: each of the four is a theorem where it can be read, and the equivalences
  follow. PM's way is another. ✱63·16 "depends upon ✱63·11, and thence upon ✱20·8 and ✱13·3, and thence upon ✱9·14·15"
  (p. 421).
- In the step from the Dem. of ✱65·2 the theorem is the equivalence. Its left side alone says in effect that α is the
  class of the things that have the relation R to w, and that is not true whenever it is significant
  (`not_everywhere_line65_2`).
- On ✱64·231: "C'R ∈ t'C'Q" is significant only "if R and Q are homogeneous relations, which is not required by the rest
  of the proposition" (p. 429).
- In ✱65, R and α "do not stand for proper variables, but for typically ambiguous symbols" (p. 434). In the two rows on
  ✱65·2 the letter R has one kind throughout.
- On ✱65·13: "Since 1 is a class of classes, we shall have to suppose that x is a class", and "a symbol such as '1,' if
  it occurs in such a proposition as α = t'x ∩ 1, must, for significance, be determined as meaning that 1 which is of
  the same type as α" (p. 434). PM says this of the second equivalence. The row has both, and each 1 has a number of its
  own.
- On t'α and t₀'α: "We cannot assert that they denote *different* classes, since 't'α ≠ t₀'α' is not significant" (Vol.
  II, p. 35).

**✱63·108** is f(y ∈ t'x) . ⊃ . y ∈ t'x. As printed it is an implication: if what f says of "y ∈ t'x" is true, y is a
member of t'x. PM proves it from ✱63·102, that everything of the type in question is in t'x, and ✱63·107, (x) . φx :
f(φy) : ⊃ . φy. The step from the type to the truth is in ✱63·107, whose proof uses ✱10·13 and ✱10·221. As we read it,
what f(y ∈ t'x) adds is that y is of that type, because otherwise it would not be significant. For the pilot's formulas
this much can be said and proved: if "y ∈ t'x" occurs in p, and p can be read, then "y ∈ t'x" can be read and is a
theorem, whether p is true or not (`use63_108`). The step in the table is PM's use of it (`step65_2`).

## One determination or two

"It is necessary to the use of this proposition", PM says of ✱63·13 (φx . φy . ⊃ . y ∈ t'x), "that, if φẑ is a typically
ambiguous function, it should receive the same typical determination for x and for y. For example, we have always x = x
and y = y; but we must not regard these as values of one function ẑ = ẑ, because such a function is typically ambiguous.
On the other hand, x = a and y = a are values of one function ẑ = a" (pp. 420 and 421). In the pilot: x = x . y = y can
be read under every assignment, among them some under which y ∈ t'x cannot; and wherever x = a . y = a can be read, y ∈
t'x can (`remark63_13`).

## Inference

If p and p ⊃ q are theorems at one assignment, so is q (`mp_at`). If they are true *whenever they are significant*, more
has to be asked: q is then true under every assignment at which p can be read too (`mp_where`), and so q is true
whenever it is significant, if p can be read wherever q can (`mp_everywhere`). The conditions for p and for q can differ
in two ways, and PM warns of both.

- *p can be read where q cannot.* ✱10·14, (x) . φx : (x) . ψx : ⊃ . φy . ψy, "is true whenever it is significant, but it
  is not always significant when its hypothesis is significant. For the thesis demands that φ and ψ should take
  arguments of the same type, while the hypothesis does not demand this" (p. 146). With x ∈ α for φx and x ∈ β for ψx
  this is `everywhere10_14`.
- *q can be read where p cannot.* PM's example is: "it is a fallacy to infer '⊢ . ∃!Nc'α' from the (true) propositions
  '⊢ : α ∈ Nc'α . ⊃ . ∃!Nc'α' and '⊢ . α ∈ Nc'α'" (Vol. II, p. 35). The pilot has no sign Nc, for the cardinal number of
  a class, and 2 takes the place of Nc'α. The class ι'ι'x ∪ ι'Λ, whose members are ι'x and Λ, is a couple; if it is,
  there are couples; both are true whenever they are significant, the two 2's having one number and Λ another; and ∃!2
  is not (`fallacy`). The first can be read only where 2 is a class of couples of classes, and ∃!2 fails where 2 is a
  class of couples of individuals and there is only one individual. PM says so itself: ∃!2 can be proved "for any type
  except that of individuals" (Vol. II, p. xii). PM adds that the implication itself "requires that" the ambiguous sign
  "should receive the same typical determination in both its occurrences". With a number of its own for the last 2 it is
  not true whenever it is significant (`two_determinations`).

## Finding the kinds

`find p` goes through the formula and notes what each sign asks of its parts, as an equation between patterns such as
"class of u" and "relation of u to v". It then solves the equations by replacing unknowns. The result is nothing, or a
pattern for each letter and each number.

- If it is nothing, the formula can be read under no assignment (`find_none`).
- If there are patterns, the formula can be read under the assignments that come from them by putting kinds for the
  unknowns, one kind for each unknown in all the patterns, and under no others (`find_some`, `found_iff`).

So it is decidable whether a formula of the pilot is significant under some assignment (`significant_iff`). The
conditions in the table above were first proved one by one. Lean's kernel also finds them by running the function, for
example that x has a pattern u and α the pattern "class of u" for ✱63·5 (`check_found_star63_5`, and the check theorems
after it; where these name two unknowns, they do not say that the two are different). What the function does not find is
whether the formula is true.

## What a logician may ask

*Is this not what a type checker does?* Yes, as far as `find` goes. What is added is a proof that it finds exactly the
possible readings. If Lean accepts a
formula with types, that is a judgement about one term of Lean. It is no theorem about the formula as printed, about
which types it can have and which not. Here the formulas, the readings and the function are data in Lean. So it can be
proved that the condition is this and no other, that each operation is read as PM's propositions about it say, and that
a proposition is true wherever it can be read.

*What would it take for general functions?* A letter φ in φx has an order besides the type of its argument, and an order
is found from others by taking a maximum and adding. The equations are then no longer between patterns alone. Holmes
([below](#earlier-work)) treats this case for PM's propositional functions: a complete method "will require reasoning
about numerical inequalities" (p. 21). It is not done here.

*If the types were written, would these questions not vanish?* So G. Landini argues of PM's own principles about
sameness of type ([below](#earlier-work)), and in the rest of the library they have vanished: the types are written, and
a formula that is not significant cannot be written. But ✱63 to ✱65, and the remark in Volume II, p. 35, are about
formulas as PM prints them, with their types left open. For these the question remains, and it is one about signs.

*Does it depend on what exists?* Whether a formula can be read does not. Whether it is then true may: ∃!2 is the
example.

## Earlier work

Nothing on this page is claimed as new in method. We have read the following, as far as the pages given.

On PM itself:

- G. Landini, *Russell's Hidden Substitutional Theory* (Oxford University Press, 1998), pp. 258–263. "Is same type as"
  is for him "meta-linguistic" (p. 259), and PM's principles about it are statements about which formulas are well
  formed. They "are entirely avoided if the formal grammar is set out" with indices for the types (p. 260). In these
  pages he treats ✱9·131, ✱10·121 and ✱10·122. We have not found ✱63 to ✱65 there.
- G. Landini, ["Modus Ponens Denied: Whitehead's 1911 Meltdown in *Principia*'s Volume
  2"](https://bertrandrussellsociety.org/wp-content/uploads/2019/12/brsb_151_spring_2015.pdf#page=19), *Bertrand Russell
  Society Bulletin* 151 (2015), pp. 15–21. On ✱63 to ✱65: "These sections do not speak about types ... They speak about
  relative types of classes" (p. 17). He discusses PM's passage on inference (Vol. II, p. 35), and holds that to be "true
  whenever significant" is not enough for being provable (p. 18). On this page "true" means more: the formula is a
  theorem at each assignment at which it can be read.
- G. Landini, ["Principia and z-Principia: Some new work on
  Infinity"](https://bertrandrussellsociety.org/wp-content/uploads/2022/10/bulletin2022spring-1.pdf#page=24), *The
  Bertrand Russell Society Bulletin* 165 (2022), pp. 22–28. He gives definitions from ✱63 and ✱65, identifies the
  relative types with universal classes, and restores simple type indices to ✱63·01. "Relative type notations", he says,
  "must not be conflated with simple type indices which may be suppressed under conventions of typical ambiguity" (p. 24).

Our question about ✱63 to ✱65 is which assignments are necessary and sufficient for each formula, as transcribed, under
the rules stated on this page.

On finding types:

- R. Hindley, "The principal type-scheme of an object in combinatory logic", *Transactions of the American Mathematical
  Society* 146 (1969), pp. 29–60: a pattern of types from which "all the types of X (and no extra types) can be obtained
  by substituting types for variables" (p. 30; Definition 7 and Theorem 1), found by Robinson's unification. `find_some`
  is a statement of this form.
- L. Damas and R. Milner, "Principal type-schemes for functional programs", POPL 1982, pp. 207–212: the same question
  for the purely applicative part of ML, and that it is decidable whether a program has a type (p. 207).
- T. Laan, [*A formalization of the ramified type theory*](https://pure.tue.nl/ws/files/2431002/9413630.pdf) (Eindhoven,
  1994), section 3: rules by which a matrix has a ramified type in a context, after PM.
- F. Kamareddine, T. Laan and R. Nederpelt, ["Types in logic and mathematics before
  1940"](https://www.math.ucla.edu/~asl/bsl/0802/0802-001.ps), *Bulletin of Symbolic Logic* 8 (2002), pp. 185–245. For
  PM's propositional functions, with ramified types: in a given context each has one type at most (Corollary 57, p.
  226), and Theorem 69 (p. 228) says, part by part, which of them have a type in some context, up to the names of the
  variables.
- M. R. Holmes, ["Polymorphic type-checking for the ramified theory of types of Principia
  Mathematica"](https://randall-holmes.github.io/Papers/rttfinal.pdf) (2011): algorithms that find the types of PM's
  propositional functions, simple (pp. 12–14) and ramified (pp. 21–22), with a program. On p. 37 he describes, for a
  proof checker, the difficulty with inference that [Inference](#inference) is about: from P and P → Q one may only
  infer Q under the assignments of types that P → Q allows.

On ambiguous signs in one formula:

- S. Feferman, ["Typical ambiguity: trying to have your cake and eat it
  too"](https://math.stanford.edu/~feferman/papers/Ambiguity.pdf), sections 2 and 3: V ∈ V read with the second V one
  type higher, and rules for reading A ∈ B, for B a class {x | φx}, by raising B one type or two.

Holmes, Laan and his co-authors work with propositional functions. The signs of this page are those for classes and
relations, from ✱20 on, and relative types are among them. We do not know of another treatment of ✱63 to ✱65 in this
form, and we have not made a search that would show there is none.

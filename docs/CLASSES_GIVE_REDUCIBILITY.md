# If there are classes, the axiom of reducibility can be proved

[← docs](README.md) · row B12 of [PM_CLAIMS.md](PM_CLAIMS.md)

The axiom of reducibility (✱12·1) says that every function φx, however complicated, is true of the same x's as some
*predicative* function f!x, one of the lowest order that a function of x can have. (✱12·11 says the same for two
variables.) *Principia* remarks that if there are classes, this can be proved (p. 60). Take the class α of the things that
satisfy φ. Then φx is equivalent to "x belongs to α", and that is predicative. In our calculus the rule of *comprehension*
then gives us some f!x equivalent to it.

**The remark is right if "x belongs to α" is of the lowest order for x, whatever function α came from.** PM calls it "a
predicative function of x" (p. 60) and "of the first order" (p. 173). We take it to be of the lowest order for an x of any
type. If classes and relations, and with them x ∈ α and xRy, all count as one order higher, ✱12·1 is not a theorem of our
system.

*Example.* "Napoleon had all the predicates that make a great general" speaks of all predicates, so it is not itself a
predicate of Napoleon (p. 59). If there is a class of those who have all these predicates, "Napoleon belongs to it" is
true in the same case, and speaks of no predicates.

| What is assumed | Then ✱12·1 is |
|---|---|
| Every function, of any order, determines a class, or with two variables a relation. x ∈ α and xRy are of the lowest order | a theorem for every function of an argument of any type (`existence_red1`) |
| The same, but classes and relations count as one order higher, and so do x ∈ α and xRy | not a theorem (`order_of_membership`) |
| As in the first row, but comprehension does not apply to formulas in which x ∈ α or xRy occurs | not a theorem (`membership_needs_comprehension`) |
| There are classes and relations of each order. A function determines one at each order at which comprehension applies to it, and x ∈ α has the order of α, xRy that of R | not a theorem (`not_red1_of_graded`) |
| A class is a predicative function, and x ∈ α is α!x | the assumption itself, letter for letter (`tr_hasClass`) |
| Classes of things of a type are things of that type | a theorem, but so is every formula, by ∼(x ∈ x) (`classAx_inconsistent`) |

The deduction is PM's, and Landini (1998, pp. 293–294) gives it in symbols, with its two principles stated separately.
Here we prove that the assumptions are compatible, compare what they prove about functions with what ✱12·1 and ✱12·11
together prove, and give counter-examples for changed assumptions. The proofs are in Lean and use none of its axioms. One
further argument is on paper, and marked as such.

"Theorem" means: derivable whatever the variables of each type range over. "Not a theorem" means that for some function
this fails, for some choice of the ranges. In rows 2 to 4 it is not assumed that classes with the same members are
identical.

## What PM says

> if we assume the existence of classes, the axiom of reducibility can be proved. For in that case, given any function
> φẑ of whatever order, there is a class α consisting of just those objects which satisfy φẑ. Hence "φx̂" is
> equivalent to "x belongs to α." But "x belongs to α" is a statement containing no apparent variable, and is
> therefore a predicative function of x. (p. 60) […] The assumption of the axiom of reducibility is therefore a
> smaller assumption than the assumption that there are classes. (p. 61)

An apparent variable is a bound one. ✱12 adds: "assuming that there is such an entity as the class α, this statement is of
the first order, since it involves no allusion to a variable function" (p. 173).

✱12 also says how close the two assumptions are. ✱12·1 "seems to be the essence of the usual assumption of classes; at any
rate, it retains as much of classes as we have any use for", and is called "the *axiom of classes*, or the *axiom of
reducibility*" (p. 174).

In 1908 Russell had already written that membership is "of the first order", that classes "provide a method of reducing
the order of a propositional function", and that, if there are any, they "must be something radically different from
individuals" (p. 242). He had also given the axiom its two names (p. 243). That it can be *proved* if there are classes is
not said in so many words there. Goldfarb takes the article to assert it ([below](#what-others-have-said)).

## How it is stated here

**We enlarge PM's hierarchy by admitting classes, and relations, as a third kind of object.** This is our reconstruction
of "if we assume the existence of classes". PM's own system has no such objects: an individual is whatever is neither a
proposition nor a function (pp. 53, 57; compare p. 168), and classes "disappear on analysis" (p. 54). But PM mentions
the view that classes are "in some real sense objects" (p. 25), and says that if there are classes they are not
individuals (p. 173).

| Choice | Made here | PM's warrant, or ours |
|---|---|---|
| The type of a class | fixed by the type of its members; relations likewise. Classes can be members of classes and arguments of functions | "the 'type' of a class is entirely defined by the type of its members" (p. 84), said of PM's defined classes; classes of classes, p. 80, requisite (4). Not the type of the defining function, which PM uses for convenience on p. 198: ours |
| "x belongs to α" | a primitive formula without parts, x ∈ α | "a statement containing no apparent variable" (p. 60) |
| Its order, α being fixed | the lowest for x, whatever the order of φ | "of the first order" (p. 173). In the same way a fixed φ does not raise the order of φ!x (p. 55) |
| Which functions determine a class | every function, of any order, of an argument of any type; with two arguments it determines a relation | "of whatever order" (p. 60). For relations compare "any statement about two variables defines a relation between them" (p. 174) |
| What makes x ∈ α a value of a variable f!x | the rule *comprehension*: every formula that passes the order check, and has no bound variable, is equivalent to some f!x (p. 172). In the other reading of "predicative" (p. 56) it may have bound variables of lower order. There is a like rule for each higher order | PM writes "therefore", and prints no such rule. In our calculus the step needs one (result 6) |
| Whether classes with the same members are identical | each result says whether it is assumed | p. 80, requisite (2); not used in the proof on p. 60 |

The order check treats a fixed class α as p. 55 treats a fixed function: it counts at its own order. If α counted
instead as a variable argument, as in the reading of p. 54, x ∈ α would not pass the check. That reading is not built
here.

## What is proved

The theorems are in `Classes.lean`, `ClassTypes.lean`, `ExistenceOfClasses.lean` and `ClassContrasts.lean` of
`PM/Reducibility/`.

1. **The remark.** ✱12·1 is a theorem for every function if every function determines a class (`existence_red1`; for one
   function at a time, `red1_of_classes`). The same proof gives ✱12·11 from relations (`existence_red2`). That extension
   is ours; PM calls ✱12·11 "the *axiom of relations*" (p. 174).
2. **The assumptions are compatible**, also if classes with the same members are identical (`existence_consistent`). They
   hold together in a structure with two individuals and finitely many values at each type.
3. **What the assumption consists of.** It proves the same formulas as ✱12·1 and ✱12·11 together with "every
   predicative function determines a class" and its analogue for relations (`existence_iff`).
4. **The axiom is smaller.** With ✱12·1, ✱12·11, comprehension and the identity of classes with the same members, it
   is still not a theorem that there is a class of all individuals, as an object (`not_existence_of_red`). No rule of that
   system gives any class. (PM's defined class V of ✱24 is another matter.)
5. **About functions they agree.** A formula that does not mention classes or relations as objects is a theorem given
   their existence exactly if it is one given ✱12·1 and ✱12·11 (`existence_conservative`). This is about our calculus,
   with the order rule of p. 55. The variables for classes have the range of the variables for predicative functions,
   and the identity of classes with the same members is not assumed.
   [The next section](#if-classes-with-the-same-members-are-identical) assumes it.
6. **In our calculus some rule must give an f!x for formulas with x ∈ α or xRy**, and comprehension is that rule. Let
   every function determine a class, and every function of two variables a relation. Let comprehension apply as before,
   except to formulas in which x ∈ α or xRy occurs. Then, for a class α of individuals, x ∈ α need not be equivalent to
   any f!x (`membership_needs_comprehension`). The identity of classes is not assumed.
   - *Relations alone are enough for ✱12·1.* Take φx as a function of x and y, and let R be the relation it determines.
     Then φx is equivalent to xRx, which has no bound variable (`red1_of_relations`). So if comprehension applies to
     formulas with xRy, and only those with x ∈ α are excepted, ✱12·1 is still a theorem for every function
     (`existenceNoMem_red1`).
   - With no comprehension at all, even φx ⊃ φx need not be equivalent to any f!x, with or without the identity of classes
     (`not_red1_without_compr`).
7. **What changes with the order of membership.**
   - *One order higher.* Let every function still determine a class, and every function of two variables a relation. Let
     classes and relations count as one order above the lowest for their members, and x ∈ α and xRy with them. Then
     ✱12·1 is not a theorem, neither for x ∈ α itself nor for a second-order function of individuals
     (`order_of_membership`). To raise the classes alone is not enough: where xRy is of the lowest order,
     `red1_of_relations` gives ✱12·1.
   - *Classes of each order.* Let a function determine a class at each order at which comprehension applies to it, so
     perhaps at several, and let x ∈ α have the order of α. Let relations be treated alike. Then nothing is proved about
     functions that comprehension alone does not prove (`graded_conservative`; here the variables for classes of an
     order have the range of the variables for functions of that order). Again ✱12·1 is not a theorem for a second-order
     function of individuals (`not_red1_of_graded`).
   - *Orders for the classes, but none for membership,* do not have this effect. If x ∈ α is of the lowest order for every
     class, whatever order the class is given, `red1_of_classes` gives ✱12·1 for each function that determines a class.

   The identity of classes with the same members is not assumed in the first two.

PM also says that a class is "an object derived from a function and presupposing the function" (p. 65). There it is
explaining its own elimination of classes, and it concludes that a class "is neither a member of itself nor not a member
of itself" (p. 66): neither can be said with sense. It does not say that membership has the order of the determining
function. That is a separate proposal, made here for the contrast. PM's own ✱20 assumes no classes: it defines the uses
of class symbols, and gets x ∈ ẑ(ψz) . ≡ . ψx (✱20·3) from ✱12·1.

## If classes with the same members are identical

Does result 5 still hold? There are two questions.

**The Lean statement: no** (`existence_identity_not_conservative`; for classes of each order, if the lowest order is
among them, `graded_identity_not_conservative`). In it a variable for a predicative function f may also be read as a
variable for a class, which no formula written out in PM's symbols does. So "x belongs to f" is a relation between x and
f. If classes with the same members are identical, two f's to which the same x's have this relation are identical. That
proves

> (∃R) :: (f, g) :. R!(x, f) . ≡ₓ . R!(x, g) : ⊃ : f = g

for individuals x and predicative functions f and g of individuals. It mentions no classes. With ✱12·1 and ✱12·11, and
no classes, it is not a theorem. It is false in a structure with one individual and four predicative functions of it, no
two of them identical, because R can divide the four into two groups at most.

**Formulas written out in PM's symbols, with separate variables for functions and for classes: yes, by an argument on
paper that is not checked in Lean.** For classes of each order the
comparison is with comprehension alone, with the same answer, and ✱12·1 is not a theorem there.

<details>
<summary>The argument on paper</summary>

By the completeness of first-order logic with several sorts of variables, it is enough to show this. Let M be a
structure for the system with ✱12·1 and ✱12·11: a non-empty set of values for each type without classes, in which the
axioms, comprehension included, hold for all written-out formulas and all values of their free variables. Then M can be
given classes and relations, any two with the same extension being identical, without changing the truth of any formula
that does not mention them. So a formula without classes that is false in some M is also not derivable from the
existence of classes. (Conversely, what follows from ✱12·1 and ✱12·11 follows from it by result 1.)

- *Values.* Read a type of classes as a type of functions of the lowest order, as `CTy.tr` does, and a type of relations
  likewise. For each type τ we choose some of the values that M has for the type so read, and define a relation ≈
  between them, for the types of the arguments of τ before τ itself. If no classes or relations occur in τ, all values
  are chosen, and each is related only to itself. Otherwise τ is a type of functions, classes or relations. A value is
  then chosen if it has the same truth value for related arguments, and two chosen values are related if they have the
  same truth value for every chosen argument. (With two arguments, take pairs of arguments, related in each place.) The
  new structure has the chosen values as its values of type τ, related ones counting as one. No type is left without a
  value: comprehension supplies the function that is true of nothing, and it is chosen.
- *Truth.* Take a formula, and chosen values for its free variables. It is true in the new structure exactly if it is true
  in M when x ∈ α is read as α applied to x, xRy as R applied to x and y, and each quantifier is restricted to the chosen
  values of its type. The proof is by induction on the formula. In an application it does not matter which of several
  related values is taken, since a chosen function has the same truth value for related arguments, and related functions
  have the same truth value for chosen arguments. (x = y is no primitive formula here. It stands for ✱13·01.)
- *Order.* That f is chosen can be written as a formula: f has the same truth value for any two arguments that are
  chosen and related. That an argument is chosen is written in the same way, one step down in type. That two arguments
  are related is written as agreement on all chosen arguments of theirs, if classes or relations occur in their type. If
  none occur there, the two are one and the same, and one variable stands for both. So for a function of an individual
  and a class the individual is kept the same while the class varies. In these formulas only f and functions of lower
  order are applied, and only variables of lower order than f are bound. They are inserted only where a quantifier over
  f already stands. So the restricted formula passes the order check wherever the original did, and a formula without
  quantifiers stays without them.
- *The axioms.* For the restricted formula M supplies a function: by comprehension, for the class of a function of any
  order by ✱12·1, and for a relation by ✱12·11. By the point on truth it has the same truth value for related arguments,
  so it is chosen. This gives comprehension and the existence of classes and relations in the new structure. Classes of
  one type with the same members are related, so they are one value there, and identical by ✱13·01. The same holds for
  relations.
- *Formulas without classes.* Their quantifiers are not restricted, so their truth is unchanged.

*Classes of each order.* Read a class of an order as a function of that order, and start from a structure M for the system
without ✱12·1 and ✱12·11. Treat relations alike. The class of a function then comes from comprehension at the order of the
class, which applies because the restriction raises no order.

*A structure in which ✱12·1 then fails.* Let M have two individuals. Let each elementary letter have one truth value,
whatever its arguments. Let there be only two predicative functions of an individual, one true of everything and one
true of nothing, and only the two like them of two individuals. At every other type let there be all functions of the
arguments. A formula that passes the order check for a predicative function of individuals contains only elementary
letters, predicative functions of individuals and quantifiers over individuals. So its truth value does not change with
the individuals it is applied to, and comprehension holds for these functions. At the other types it holds because all
functions are there. Now a second-order function true of just one of the two individuals is not equivalent to any f!x. So
✱12·1 is false in M, and in the structure with classes made from M.

</details>

## What others have said

- **Landini** (1998, pp. 293–294) gives the deduction in symbols, for classes of individuals. From comprehension for
  classes, with no restriction on bound variables, and predicative comprehension for functions he obtains "a
  reducibility theorem schema". "Since classes are extensional entities, they are not differentiated in terms of the
  orders of the wffs of which they are extensions", he writes. So Russell holds, on his reading, that with ∈ a primitive
  relation "variables for classes would always be of the lowest possible order compatible with their type". Our result 1
  is this deduction for arguments of every type, and result 7 tests what happens when that order is changed. His
  objection that the argument "begs the question in favor of logicism" is to counting reducibility among the truths of
  logic.
- **Goldfarb** (1989, pp. 30–33) finds in Russell, in 1908 as in PM, both the implication and one order for all classes.
  When Russell "speculates about the existence of classes, he treats them as all of the same order, and he asserts that
  the existence of classes would imply the axiom of reducibility" (p. 30). If α is a class, Russell says according to
  him, "x̂ ∈ α is an elementary propositional function" (p. 33). To divide classes by order, Goldfarb argues, would need
  grounds "over and above membership" (p. 31). He writes out the form of a principle of class existence, (∃α)(x)(x ∈ α ≡
  Fx), and suggests why PM has no explicit comprehension axioms for functions: once the function is presented, "one
  needs no special principle to yield the existence of the propositional function" (p. 32). That is the step for which
  our calculus has a rule (result 6).
- **Berkelhammer** (2003, pp. 29–30) restates both of PM's remarks. The axiom is the weaker assumption, "for it does not
  require including additional objects in the system".
- **Demopoulos** (2007) accepts the first remark: "reducibility is unexceptionable if one assumes the existence of
  classes" (p. 161). He too does not divide classes by the order of their determining functions: "There is no notion of
  the order of a class, or equivalently, all classes are of the same order" (p. 163).
- **Gödel** (1944) says of classes taken as pluralities: "The place of the axiom of reducibility is now taken by the
  axiom of classes [Zermelo's Aussonderungsaxiom]" (p. 459). His classes are divided into levels as in Zermelo's set
  theory, not into the types used here. He also says that axioms such as reducibility "in essence already mean the
  existence in the data of the kind of objects to be constructed" (p. 460). Parsons objects to this, for functions as
  opposed to classes (quoted by Demopoulos, p. 174).
- **Hilbert and Ackermann** (1928) held, according to Linsky (2011, p. 181), that if definitions pick out classes that
  already exist, "the axiom of reducibility should be true already".
- **Ramsey** (1931, p. 57) says that the axiom would be true if there were "an atomic function defining every class of
  individuals", and describes a case in which it would be false. With infinitely many individuals and atomic functions he
  calls it "an empirical proposition".
- **Classes divided by level** are not new either. Feferman (1997, pp. 8–10) describes Russell's theory itself in terms
  of such classes. In Palmgren's system (2017, pp. 2–3) membership in a subset of level n is a formula of level n or
  above, and subsets of one level with the same members are equal.

*Read, at the pages cited:* Russell, "Mathematical Logic as based on the Theory of Types", *Amer. J. Math.* 30 (1908);
Ramsey, *The Foundations of Mathematics* (1931); Gödel, "Russell's Mathematical Logic" (1944), in the Cambridge reprint;
Goldfarb, "Russell's Reasons for Ramification", in Savage and Anderson (eds.), *Rereading Russell* (1989); Feferman, "The
significance of Hermann Weyl's *Das Kontinuum*" (lecture, 1997); Landini, *Russell's Hidden Substitutional Theory* (1998);
Berkelhammer, *From Reducibility to Extensionality* (2003); Demopoulos, "The 1910 *Principia*'s Theory of Functions and
Classes and the Theory of Descriptions", *EUJAP* 3 (2007); Linsky, *The Evolution of Principia Mathematica* (2011);
Palmgren, "A constructive examination of a Russell-style ramified type theory", arXiv 1704.06812.

*Not read, and likely to bear on this:* Church (1976); B. Linsky (1990) and Wahl (2011) on the axiom.

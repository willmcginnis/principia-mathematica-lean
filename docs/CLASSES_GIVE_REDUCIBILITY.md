# If there are classes, the axiom of reducibility can be proved

[← docs](README.md) · row B12 of [PM_CLAIMS.md](PM_CLAIMS.md)

The axiom of reducibility (✱12·1) says that every function φx, however complicated, is true of the same x's as some
*predicative* function f!x, one of the lowest order that a function of x can have. (✱12·11 says the same for two
variables.) *Principia* remarks that if there are classes, this can be proved (p. 60). Take the class α of the things that
satisfy φ. Then φx is equivalent to "x belongs to α", and that is predicative.

**The remark is right, provided that "x belongs to α" is of the lowest order whatever function α came from.** PM says
that it is (p. 173). If membership counts as one order higher, ✱12·1 is no longer a theorem.

*Example.* "Napoleon had all the predicates that make a great general" speaks of all predicates, so it is not itself a
predicate of Napoleon (p. 59). If there is a class of those who have all these predicates, "Napoleon belongs to it" is
true in the same case, and speaks of no predicates.

| What is assumed | Then ✱12·1 is |
|---|---|
| Every function, of any order, determines a class, and x ∈ α is of the lowest order for x | a theorem for every function of an argument of any type (`existence_red1`) |
| The same, but x ∈ α counts as one order higher | not a theorem (`order_of_membership`) |
| The same as in the first row, but no rule takes x ∈ α as a value of a variable f!x | not a theorem (`membership_needs_comprehension`) |
| A function determines a class only of its own order, and x ∈ α has that order | not a theorem (`not_red1_of_graded`) |
| A class is a predicative function, and x ∈ α is α!x | the assumption itself, letter for letter (`tr_hasClass`) |
| Classes of things of a type are things of that type | a theorem, but so is every formula, by ∼(x ∈ x) (`classAx_inconsistent`) |

**What is PM's, and what is ours.** The deduction is PM's. PM also says how close the two assumptions are: ✱12·1 "seems to be
the essence of the usual assumption of classes; at any rate, it retains as much of classes as we have any use for", and it
is called "the *axiom of classes*, or the *axiom of reducibility*" (p. 174). Others have accepted the deduction since, and
Landini (1998) gives it in symbols. Here its assumptions are stated apart and shown to be compatible, and it is shown what
changes when membership carries an order.

"Theorem" means: derivable whatever the variables of each type range over. "Not a theorem" means that for some function
this fails, for some choice of the ranges. In rows 2 to 4 it is not assumed that classes with the same members are identical.
The proofs are in `Classes.lean`, `ClassTypes.lean`, `ExistenceOfClasses.lean` and `ClassContrasts.lean` of
`PM/Reducibility/`, and use no axiom of Lean.

## What PM says

> if we assume the existence of classes, the axiom of reducibility can be proved. For in that case, given any function
> φẑ of whatever order, there is a class α consisting of just those objects which satisfy φẑ. Hence "φx̂" is
> equivalent to "x belongs to α." But "x belongs to α" is a statement containing no apparent variable, and is
> therefore a predicative function of x. (p. 60) […] The assumption of the axiom of reducibility is therefore a
> smaller assumption than the assumption that there are classes. (p. 61)

✱12 adds: "assuming that there is such an entity as the class α, this statement is of the first order, since it
involves no allusion to a variable function" (p. 173). An apparent variable is a bound one.

In 1908 Russell had already written that membership is "of the first order" and that classes, if there are any, "must be
something radically different from individuals" (p. 242), and had given the axiom its two names in the words of p. 174
(p. 243). We did not find in that article the remark that the axiom can be proved from classes.

## How it is stated here

**We enlarge PM's hierarchy by admitting classes, and relations, as a third kind of object.** This is our reconstruction of
"if we assume the existence of classes". PM's own system has no such objects: an individual is whatever is neither a
proposition nor a function (pp. 53, 57; compare p. 168), and classes "disappear on analysis" (p. 54). But PM mentions the
view that classes are "in some real sense objects" (p. 25), and says that if there are classes they are not individuals
(p. 173).

| Choice | Made here | PM's warrant, or ours |
|---|---|---|
| The type of a class | fixed by the type of its members; relations likewise. Classes can be members of classes and arguments of functions | "the 'type' of a class is entirely defined by the type of its members" (p. 84), said of PM's defined classes; classes of classes, p. 80, requisite (4). Not the type of the defining function, which PM uses for convenience on p. 198: ours |
| "x belongs to α" | a primitive formula without parts, x ∈ α | "a statement containing no apparent variable" (p. 60) |
| Its order, α being fixed | the lowest for x, whatever the order of φ | "of the first order" (p. 173). In the same way a fixed φ does not raise the order of φ!x (p. 55) |
| Which functions determine a class | every function, of any order, of an argument of any type | "of whatever order" |
| What makes x ∈ α a value of a variable f!x | a rule, *comprehension*: every formula that passes the order check, and has no bound variable, is equivalent to some f!x (p. 172). In the other reading of "predicative" (p. 56) it may have bound variables of lower order. There is a like rule for each higher order | PM writes "therefore". In our calculus the step needs a rule (result 6) |
| Whether classes with the same members are identical | each result says whether it is assumed | p. 80, requisite (2); not used in the proof on p. 60 |

The order check is that of p. 55, where a fixed α counts at its own order. On the reading of p. 54, not built here, α would
count as a variable; x ∈ α would not pass the check, and this proof would not go through.

## What is proved

1. **The remark.** ✱12·1 is a theorem for every function if every function determines a class (`existence_red1`; for one
   function at a time, `red1_of_classes`). The same proof gives ✱12·11 from relations (`existence_red2`). That extension is
   ours; PM calls ✱12·11 "the *axiom of relations*" (p. 174).
2. **The assumptions are compatible**, also if classes with the same members are identical (`existence_consistent`). They
   hold together in a structure with two individuals and finitely many values at each type.
3. **What the assumption consists of.** It proves the same formulas as ✱12·1 and ✱12·11 together with "every
   predicative function determines a class" and its analogue for relations (`existence_iff`).
4. **The axiom is smaller.** With ✱12·1, ✱12·11, comprehension and the identity of classes with the same members, it
   is still not a theorem that there is a class of all individuals, as an object (`not_existence_of_red`). No rule of that
   system gives any class. (PM's defined class V of ✱24 is another matter.)
5. **About functions they agree.** A formula that does not mention classes or relations as objects is a theorem given
   their existence exactly if it is one given ✱12·1 and ✱12·11 (`existence_conservative`). This is about our calculus, with
   the order rule of p. 55. The variables for classes have the range of the variables for predicative functions, and the
   identity of classes with the same members is not assumed. [The next section](#if-classes-with-the-same-members-are-identical)
   assumes it.
6. **In our calculus some rule must take membership as a value of a variable f!x**, and comprehension is that rule. Grant a
   class for every function, and comprehension for every admissible formula in which ∈ does not occur. Then, for a class α of
   individuals, x ∈ α need not be equivalent to any f!x (`membership_needs_comprehension`). With no comprehension at all, even φx ⊃ φx need not be
   (`not_red1_without_compr`). The first result does not assume the identity of classes; the second holds with or
   without it.
7. **What changes with the order of membership.**
   - Let every function still determine a class, and let x ∈ α count as one order above the lowest. Then ✱12·1 is not a
     theorem, neither for x ∈ α itself nor for a second-order function of individuals (`order_of_membership`).
   - Divide classes by order as well: a function determines a class only of its own order, x ∈ α has that order, and
     relations are treated alike. Then nothing is proved about functions that comprehension alone does not prove
     (`graded_conservative`), and again ✱12·1 is not a theorem for a second-order function of individuals
     (`not_red1_of_graded`).
   - Dividing the classes alone does not have this effect. If x ∈ α is of the lowest order for every class, whatever order
     the class is given, then `red1_of_classes` gives ✱12·1 for each function that determines a class.

   The identity of classes with the same members is not assumed in the first two.

PM also says that a class is "an object derived from a function and presupposing the function" (p. 65). There it is
explaining its own elimination of classes, and what it concludes is that a class cannot be a member of itself (p. 66). It
does not say that membership has the order of the determining function. That is a separate proposal, made here for the
contrast. PM's own ✱20 assumes no classes: it defines the uses of class symbols, and gets x ∈ ẑ(ψz) . ≡ . ψx (✱20·3)
from ✱12·1.

## If classes with the same members are identical

Does result 5 still hold? There are two questions.

**The Lean statement: no** (`existence_identity_not_conservative`; for classes divided by order,
`graded_identity_not_conservative`). In it a variable for a predicative function f may also be read as a variable for a
class. So "x belongs to f" is a relation between x and f. If classes with the same members are identical, two f's to which
the same x's have this relation are identical. That proves

> (∃R) :. (f, g) :. R!(x, f) . ≡ₓ . R!(x, g) : ⊃ : f = g

for individuals x and predicative functions f and g of individuals. It mentions no classes. With ✱12·1 and ✱12·11, and no
classes, it is not a theorem. It is false in a structure with one individual and four predicative functions of it, no two of
them identical, because R can divide the four into two groups at most.

**Formulas written out in PM's symbols, with separate variables for functions and for classes: yes, by an argument on
paper that is not checked in Lean.** The same holds for classes divided by order, so that ✱12·1 is not a theorem there
either.

<details>
<summary>The argument on paper</summary>

By the completeness of first-order logic with several sorts of variables, it is enough to show this. Let M be a structure
for the system with ✱12·1 and ✱12·11: a non-empty set of values for each type without classes, in which the axioms,
comprehension included, hold for all written-out formulas. Then M can be given classes, with the identity of classes, without
changing the truth of any formula that does not mention them. So a formula without classes that is false in some M is also not
derivable from the existence of classes.

- *Values.* Read a type of classes as a type of functions of the lowest order, as `CTy.tr` does. For each type τ choose
  certain values of M, and a relation ≈ between them. If classes do not occur in τ, take all values, and equality for ≈.
  Otherwise τ is a type of functions, classes or relations. Take those values that do not distinguish arguments related by
  ≈, and let two of them be related if they are true of the same chosen arguments. The new structure has as its values of
  type τ the chosen values, those related by ≈ counting as one.
- *Truth.* A formula is true in the new structure exactly if it is true in M with its quantifiers restricted to the chosen
  values. "Chosen" and ≈ can be written out with quantifiers over the types of the arguments, which are of lower order
  than τ. Equality is not needed for this, since where ≈ is equality everything is chosen, and no function distinguishes
  equal arguments. So the restriction raises no order, and a formula without quantifiers stays without them.
- *The axioms.* For the restricted formula, M supplies a function by comprehension, or by ✱12·1 for the class of a function
  of any order. It does not distinguish arguments related by ≈, because truth in the new structure depends only on the
  new values. So it is a chosen value. This gives comprehension and the existence of classes and relations. Classes with
  the same members are one value, so they are identical.
- *Formulas without classes.* Their quantifiers are not restricted, so their truth is unchanged.

For classes divided by order, read a class of an order as a function of that order, and start from a structure for the
system without ✱12·1 and ✱12·11. Classes then come from comprehension at their own order, which applies because orders are
not raised. Some such structure makes ✱12·1 false for a second-order function of individuals: otherwise it would be
derivable, against `not_qthm_12_1_nonpred_without_red`.

</details>

## What others have said

- **Landini** (1998, pp. 293–294) gives the deduction in symbols, for classes of individuals. "Since classes are extensional
  entities, they are not differentiated in terms of the orders of the wffs of which they are extensions", so that with ∈ a
  primitive relation "variables for classes would always be of the lowest possible order compatible with their type".
  From comprehension for classes, and predicative comprehension for functions, he obtains "a reducibility theorem schema".
  Our results 1 and 7 rest on the same point. He adds that the argument "begs the question in favor of logicism".
- **Berkelhammer** (2003, pp. 29–30) restates both of PM's remarks. The axiom is the weaker assumption, "for it does not
  require including additional objects in the system".
- **Demopoulos** (2007) accepts the first remark: "reducibility is unexceptionable if one assumes the existence of classes"
  (p. 161). He too does not divide classes by the order of their determining functions: "There is no notion of the order of a
  class, or equivalently, all classes are of the same order" (p. 163).
- **Gödel** (1944) says of classes taken as pluralities: "The place of the axiom of reducibility is now taken by the axiom of
  classes [Zermelo's Aussonderungsaxiom]" (p. 459). His classes are divided into levels as in Zermelo's set theory, not
  into the types used here. He also says that axioms such as reducibility "in essence already mean the existence in the data
  of the kind of objects to be constructed" (p. 460). Parsons objects to this, for functions as opposed to classes (quoted by
  Demopoulos, p. 174).
- **Hilbert and Ackermann** (1928) held, according to Linsky (2011, p. 181), that if definitions pick out classes that already
  exist, "the axiom of reducibility should be true already".
- **Ramsey** (1931, p. 57) says that the axiom would be true if there were "an atomic function defining every class of
  individuals", and describes a case in which it would be false. With infinitely many individuals and atomic functions he
  calls it "an empirical proposition".
- **Classes divided by level** are not new either. Feferman (1997, pp. 8–10) describes Russell's theory itself in terms of
  such classes. In Palmgren's system (2017, pp. 2–3) membership in a subset of level n is a formula of level n or above, and
  subsets of one level with the same members are equal.

*Read, at the pages cited:* Russell, "Mathematical Logic as based on the Theory of Types", *Amer. J. Math.* 30 (1908);
Ramsey, *The Foundations of Mathematics* (1931); Gödel, "Russell's Mathematical Logic" (1944), in the Cambridge reprint;
Feferman, "The significance of Hermann Weyl's *Das Kontinuum*" (lecture, 1997); Landini, *Russell's Hidden Substitutional
Theory* (1998); Berkelhammer, *From Reducibility to Extensionality* (2003); Demopoulos, "The 1910 *Principia*'s Theory of
Functions and Classes and the Theory of Descriptions", *EUJAP* 3 (2007); Linsky, *The Evolution of Principia Mathematica*
(2011); Palmgren, "A constructive examination of a Russell-style ramified type theory", arXiv 1704.06812.

*Not read, and likely to bear on this:* Goldfarb, "Russell's Reasons for Ramification" (1989), which Demopoulos names as a
guide; Church (1976); B. Linsky (1990) and Wahl (2011) on the axiom.

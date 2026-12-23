# If there are classes, the axiom of reducibility can be proved

[← docs](README.md) · row B12 of [PM_CLAIMS.md](PM_CLAIMS.md)

*Principia Mathematica* says so in its Introduction (pp. 60–61). **It is right, if membership in a class is a
predicative function whatever the order of the function that determines the class.** Taken that way, the existence of
classes gives ✱12·1 at every type, and the existence of relations gives ✱12·11, by PM's own proof. It is also right
that the axiom is the smaller assumption: the axiom does not prove that there is a class of all individuals. But about
functions the two prove the same, if the identity of classes with the same members is left aside. If, with the same
proviso, classes are divided into orders as functions are, the proof is lost, and ✱12·1 is not a theorem.

The proofs, in `ClassTypes.lean` and `ExistenceOfClasses.lean` of `PM/Reducibility/`, use no axiom of Lean.

## What PM says

> if we assume the existence of classes, the axiom of reducibility can be proved. For in that case, given any function
> φẑ of whatever order, there is a class α consisting of just those objects which satisfy φẑ. Hence "φx̂" is
> equivalent to "x belongs to α." But "x belongs to α" is a statement containing no apparent variable, and is
> therefore a predicative function of x. (p. 60) […] The assumption of the axiom of reducibility is therefore a
> smaller assumption than the assumption that there are classes. (p. 61)

✱12 adds: "assuming that there is such an entity as the class α, this statement is of the first order, since it
involves no allusion to a variable function"; and "if there are classes, they must be something radically different
from individuals" (p. 173). Russell had made both points in 1908, in much the same words (pp. 242–243).

## How it is stated here

| Choice | Made here | PM's warrant, or ours |
|---|---|---|
| What a class is | an object of a type of its own, one for each type of member; relations likewise. Classes can be members of classes and arguments of functions | not individuals: p. 173. Classes of classes: p. 80, requisite (4). Not functions either: our reading |
| "x belongs to α" | a primitive formula without parts, x ∈ α | "a statement containing no apparent variable" |
| Its order, α being fixed | the lowest for x, whatever the order of φ | "of the first order" (p. 173). A fixed φ does not raise the order of φ!x either (p. 55) |
| Which functions determine a class | every function, of any order, of an argument of any type | "of whatever order" |
| What makes x ∈ α a value of a variable f!x | a rule, comprehension: every matrix (p. 172), or in the other reading every function of the lowest order (p. 56), is equivalent to some f!x | PM's "therefore"; that it needs a rule is our finding |
| Classes with the same members identical | the results say whether it is assumed | p. 80, requisite (2); not used in the proof on p. 60 |

Two other statements fail. If classes are taken to be predicative functions, the assumption is ✱12·1 itself, letter
for letter (`tr_hasClass`). If classes of objects of a type are of that same type, it is contradictory, by ∼(x ∈ x)
(`classAx_inconsistent`).

## What is proved

1. **The remark.** ✱12·1 and ✱12·11 are theorems for every function, given classes and relations (`existence_red1`,
   `existence_red2`; one function at a time, `red1_of_classes`).
2. **It is consistent**, also with classes that have the same members identical (`existence_consistent`).
3. **What the assumption consists of.** It proves the same formulas as ✱12·1 and ✱12·11 together with "every
   predicative function determines a class" and its analogue for relations (`existence_iff`).
4. **The axiom is smaller.** With ✱12·1, ✱12·11, comprehension and the identity of classes with the same members, it
   is still not a theorem that there is a class of all individuals (`not_existence_of_red`).
5. **About functions they agree.** A formula that does not mention classes or relations as objects is a theorem given
   their existence exactly if it is one given ✱12·1 and ✱12·11 (`existence_conservative`). Here the identity of
   classes with the same members is not assumed; with it, we have not settled the question.
6. **PM's "therefore" is a premiss.** Without comprehension, the existence of classes does not give ✱12·1
   (`not_red1_without_compr`).
7. **Where the strength lies.** Divide classes by order: a function of an order determines a class of that order, and
   x ∈ α has the order of α. Then nothing is proved about functions that was not a theorem before
   (`graded_conservative`), and ✱12·1 is not a theorem for a second-order function of individuals, as a schema
   (`not_red1_of_graded`). Here too the identity of classes is not assumed.

PM itself says that a class is "an object derived from a function and presupposing the function" (p. 65). Whoever
concludes that the class has the order of its function is in case 7; the proof on p. 60 takes the order of x ∈ α not
to depend on it. PM assumes no classes: ✱20 defines the uses of class symbols, and gets x ∈ ẑ(ψz) . ≡ . ψx (✱20·3)
from ✱12·1.

## What others have said

In the works listed we found no formal statement of the remark.

- Demopoulos accepts it: "reducibility is unexceptionable if one assumes the existence of classes" (p. 161). His
  classes are those of the table above: "There is no notion of the order of a class, or equivalently, all classes are
  of the same order" (p. 163).
- Gödel says of classes as pluralities: "The place of the axiom of reducibility is now taken by the axiom of classes"
  (p. 459); and of axioms such as reducibility that they "in essence already mean the existence in the data of the
  kind of objects to be constructed" (p. 460). Result 5 is one way to make that precise.
- Ramsey notes that the axiom would be true if there were "an atomic function defining every class of individuals" (p.
  57).

Read: Russell, "Mathematical Logic as based on the Theory of Types", *Amer. J. Math.* 30 (1908); Ramsey, *The
Foundations of Mathematics* (1931); Gödel, "Russell's Mathematical Logic" (1944), pages of the Cambridge reprint;
Demopoulos, "The 1910 *Principia*'s Theory of Functions and Classes and the Theory of Descriptions", *EUJAP* 3 (2007).

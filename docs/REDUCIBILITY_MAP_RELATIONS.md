# Which propositions of ✱30 to ✱38 need the axioms of reducibility

[← back to the documentation](README.md)

PM proves ✱30 to ✱38, on descriptive functions and on relations, with the help of its two axioms of reducibility, ✱12·1 and ✱12·11. Take
both away, and grant only the functions that PM calls *predicative*. Which of the propositions are still theorems? That depends on what a
predicative function is, and PM can be read on this in [three ways](#what-pm-says-and-where). PM has the axioms, and none of this is an
objection to it.

In this library 471 propositions of these numbers are proved with the axioms. For each reading we take a formal system without them, which
has the logic of ✱1 to ✱11 and PM's definitions, and ask which of the 471 are theorems of it, with individuals for PM's terms, and a
variable for a predicative function in place of each letter for a class or a relation. In place of the axioms such a system grants that
every formula of a collection that we state agrees with some predicative function; PM states no such rule, and where its words do not settle
which formulas belong to the collection, the choice is ours. Every one of the 471 has been decided, and Lean, a proof checker, has checked
each decision: a proof, or a structure in which all theorems of the system are true and the proposition is false.

| What a predicative function is | Arguments are letters: not theorems | Theorems | Classes and relations may be arguments too: not theorems | Theorems |
|---|---|---|---|---|
| **1. A matrix**, that is, a function without apparent (bound) variables: "A function is said to be predicative when it is a matrix" (p. 172; so also pp. 169 and 175) | 336 | 135 | 297 | 174 |
| **2. For individuals, a first-order function**, which may have apparent variables for individuals; for other arguments, a matrix: "a predicative function of an individual is a first-order function" (p. 174; so also p. 171) | 251 | 220 | 230 | 241 |
| **3. A function whose apparent variables its arguments presuppose**: it "involves no totality except that of the possible values of the argument, and those that are presupposed by any one of the possible arguments" (Introduction, p. 57; so also pp. 54 to 56) | 14 | 457 | no second count ([why](#classes-and-relations-as-arguments)) | |

- **On the third reading, that of the Introduction, all but 14 are theorems.** [The 14](#the-14-that-fail-on-the-third-reading) are six
  propositions of ✱37, among them ✱37·351, and eight of ✱38, among them ✱38·1. At least five of the 457, ✱33·13 among them, fail where [a
  class or a function stands for an individual](#where-a-class-or-a-function-stands-for-an-individual).
- **On the first and the second, which we draw from ✱12, many more fail, by either count.** One of them is ✱33·13, x ∈ D‘R . ≡ . (∃y) . xRy,
  which is a theorem on the third reading ([why](#the-domain-of-a-relation-on-each-reading)).
- **Why there are two counts.** A matrix is "any function, of however many variables, which does not involve any apparent variables"
  (p. 169). So if F! and R! are matrices, F!(R!(x̂, y)) is a matrix in y. In our systems the argument of a function is always a letter, and
  this function cannot be written there. The second count is for systems that grant the corresponding statement about the class,
  F!{x̂(xRy)}, and the like for all classes and relations of individuals that are defined by formulas with predicative functions in which no
  quantifier is written. (A sign for a class in such a formula still stands for an expression with an apparent function, by ✱20·01.) They
  grant one thing more, which is no statement about a class: F!(φ!ẑ, x) as a function of x, F and φ being assigned. By the first count this
  is granted on the first reading and not on the second. In these systems 39 of the 336 are theorems, and 21 of the 251. The statement about
  the class agrees with the function if F! is extensional, and otherwise it need not ([more](#classes-and-relations-as-arguments)).
- **How far the figures hang on our choice.** [Another collection](#how-close-these-systems-are-to-pms-words) can give other figures. With
  the axioms the systems of the three readings, by the first count, have the same theorems (`same_with_axioms`; a name in this type is that
  of a theorem of this library).

The letters for which a variable for a predicative function is put are called *predicative* below. A function ψx is *given* if some
predicative function agrees with it, and a class or a relation is given if its defining function is.

**An example.** On p. 61 PM speaks of the assertion "that x has some one of the predicates that satisfy a function f(φ!ẑ)". Take the case in
which f is itself predicative. Then this is (∃φ) . f!(φ!ẑ) . φ!x. It has an apparent variable φ, and an individual x presupposes no totality
of functions (p. 57), so that on none of the readings is it a predicative function of x. Nor, by the first count, need it agree with one
(`not_12_1_some`). Let b₀, b₁, b₂, … be distinct individuals, and let f be true of just those functions that are true of b₀ alone, or of b₂
alone, or of b₄ alone, and so on. Then (∃φ) . f!(φ!ẑ) . φ!x is true of every second b, and of nothing else. For each reading there is a
[structure](#the-structures), a model of its system by the first count, in which f is predicative and so is each of those functions. But
there every predicative function of an individual is, from some b on, true of all the b's or of none. So no predicative function is true of
just every second b. With classes for functions, this is how the sum s‘κ is defined (✱40·02), and R‘‘κ in ✱37·351 is a class of the same
kind.

**What this shows.** The counterexamples distinguish having each class separately from having the relation that assigns it. On the second
reading the class x̂{(∃y) . xRy} is given for every predicative relation R between individuals (`dom_onIndividuals`). The relation D need
not be given (`not_D_onIndividuals`, for the first count), and by neither count is it a theorem that D‘R exists (✱33·12). They also show
how familiar laws of relations can fail even when every letter for a class or a relation is predicative, as the associative law ✱34·21 does
on the first reading, by either count.

[REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md) asks the same of ✱12 to ✱25. There all 403 propositions are theorems if
matrices are granted and a variable for a predicative function stands for each letter for a function, a class or a relation, in five
cases for individuals only. With matrices granted, what fails, fails where a letter may stand for any
function.

## The 14 that fail on the third reading

Each of these asks for a predicative function that agrees with a second-order function of an individual, that is, with one that has an
apparent variable for functions or classes: (∃φ) . f!(φ!ẑ, x) or (φ) . f!(φ!ẑ, x) (p. 56). An individual presupposes no functions, and so
the Introduction does not count these as predicative (p. 57). Neither does ✱12 (p. 171, under (3)). There is a
[structure](#the-structures), (e), that has all that the third reading grants and lacks some of them.

| | The function of an individual that need not agree with a predicative one |
|---|---|
| ✱37·351·354 | (∃α) . α ∈ κ . xRα, for a relation of individuals to classes, R in ·351 and S in ·354 |
| ✱37·71·711·712·713 | (∃α) . α ∈ κ . α = x̂(xRy), as a function of y; and likewise with R reversed |
| ✱38·1·101·11·12·13·131·21·24 | u = x ♀ y, where the value of x ♀ y is an individual c: by ✱13·01, (φ) : φ!u . ⊃ . φ!c |

- **There is a class.** In the first two rows the function says of an individual that there is a class of a certain kind. For relations
  between individuals only, the propositions that PM cites for these six are theorems on the third reading: ✱37·11, ✱37·35, ✱37·353, ✱37·65
  and ✱37·66. The six come from them when a class is put for a term, as by Q_∈ for Q in ✱37·351 (p. 302). The apparent variable is then a
  class, while the class to be formed is still one of individuals. In the second row the counterexample is the example above: κ consists of
  the class of b₀ alone, that of b₂ alone, and so on, and the class of all these b's is wanted. The function says that the class x̂(xRy) is
  a member of κ. On the third reading this class is R⃗‘y, since ✱32·11 is a theorem there, and so the function says R⃗‘y ∈ κ. It would be
  given if F!{x̂(xRy)} were for every F (`member_of_section`). Why that is not granted is said [below](#classes-and-relations-as-arguments).
- **Identity.** x♀ is ûŷ(u = x ♀ y) (✱38·01). If the values of ♀ are individuals, this relation between individuals is defined by an
  identity of individuals. PM gives the function "φ!x implies φ!a with all possible values of φ" as one that "is not a function of the
  form φ!x" (p. 54). The eight propositions fail for x ♀ y = c, whatever x and y are, where no predicative function is true of c alone.
- **How PM's own proofs reach the axioms.** The references that PM gives at these places do not name ✱12, but they lead to it. ✱37·351
  is proved from ✱37·35 (p. 302), and this by way of ✱37·33 and ✱37·1, x ∈ R‘‘β . ≡ . (∃y) . y ∈ β . xRy, from ✱20·3 (p. 296), whose
  demonstration cites ✱12·1 (p. 203). ✱38·1, u(x♀)y . ≡ . u = x ♀ y, is referred to the definition ✱38·01 alone (p. 312). But the step
  from the relation ûŷ(u = x ♀ y) to its defining function is ✱21·3, which cites ✱12·11 (p. 214). This is what the printed proofs
  depend on. That no other proof does without the axioms is what the counterexamples show, for these systems, and both axioms are away
  in them: which of the two a proposition needs is not said here.
- **PM names the general uses of the axioms**, in the theory of classes (✱20), in that of relations (✱21), and in that of identity, "if
  identity is to be defined (as we have done, in ✱13·01)", where the use "is embodied in the proof of ✱13·101" (p. 175). In Chapter II of
  the Introduction the axiom of reducibility "is equivalent to the assumption that 'any combination or disjunction of predicates is
  equivalent to a single predicate'" (p. 61), though PM doubts that this assumption "could be substituted for the axiom of reducibility in
  symbolic deductions" (pp. 61 and 62). Of the 14 propositions here it says nothing. They are particular later consequences that can fail
  when the two axioms are taken away together.
- **PM's own operations.** The signs that PM names for ♀, "∩, ∪, ∩̇, ⊍, |, ↿, ↾, ⥏" (p. 311), have classes or relations for values. The
  refutations in the last row are for operations whose values are individuals, and do not reach these signs. The map does not treat ✱38 for
  these signs by themselves, but for every ♀ that meets [the condition below](#the-operation-in-38-and-the-condition-on-it).
- **On the other readings** all 14 fail as well, if arguments are letters. If classes and relations may be arguments there, ✱37·712 and
  ✱37·713 are theorems and the other 12 are not. These two fail as well if functions of individuals may be arguments and the statements
  about classes are not granted, in the sense given [below](#classes-and-relations-as-arguments). What becomes of the other 12 then has not
  been asked.

### The operation in ✱38, and the condition on it

PM's ♀ stands for its signs ∩, ∪, | and so on, "or any functional sign to be hereafter defined and satisfying the condition (x, y) .
E!(x ♀ y)" (p. 311). Here ♀ stands for any rule that gives a letter, a class or a relation x ♀ y for x and y, if the system at hand proves
three things of it (`Double`, `PM/Star38.lean`):

- **x ♀ y exists.** This is PM's condition. We read it as (x, y) . E!(℩u)(u = x ♀ y), since PM defines E! for descriptions only (✱14·02),
  and x ♀ y is not one. On this ground Landini calls PM's formula ungrammatical ("A Note on *Principia*'s ✱38 on Operations", *Russell* 41,
  no. 2, [doi 10.15173/russell.v41i2.5046](https://doi.org/10.15173/russell.v41i2.5046)).
- **It is the same for identical x:** x = x′ . ⊃ . x ♀ y = x′ ♀ y.
- **It is the same for identical y:** y = y′ . ⊃ . x ♀ y = x ♀ y′.

The last two are ours, and PM does not print them. With the axioms they follow from the first if x and y are individuals, by ✱13·12
(`Double.ofTerms`). Without the axioms they need not. The condition says that certain propositions are theorems, and so it depends on the
system: a stronger system may prove it of more operations. In the refutations for x ♀ y = c and x ♀ y = y it is a theorem of every system,
and in that for û(x!y) of every system that grants matrices, so that ♀ is not at fault.

**With individuals for x, y and x ♀ y** and predicative α, β and κ the five other propositions of ✱38, ✱38·2·22·23·3·31, are theorems on
the third reading (`pred_38_2` to `pred_38_31`), and ✱38·2 is one on the other two readings as well, by either count. An individual x ♀ y is
one of the letters here, since nothing else names an individual in these systems. An operation given by a description, as a sum would be, is
not covered.

**The letters.** Four of these proofs depend on which letters there are for individuals: that of ✱38·2 on the first reading and those of
✱38·22·23·3 on the third. They are marked (l) in the table, and are for two kinds of supply (`Letters`).

- **All the letters are in a finite list.** Then (∃x) . φx comes to a finite disjunction, and no apparent variable is needed.
- **Or there is a change of letters** that puts one and the same letter for two of them, different letters for different ones otherwise, and
  every letter for some letter; and of any two letters it can be said whether they are the same. The numbers are such a supply: put n for
  n + 1, and leave 0 (`letters_nat`). In this case the system must still prove what it proves after any change that puts every letter for
  some letter. The systems for which these proofs are used do (`carriesAll_matrices` and the like); one in which a letter is a name with
  axioms of its own need not. From this and the condition it follows that x ♀ y = x is a theorem for all x and y, or that x ♀ y = y is, or
  that x ♀ y = c is, for one letter c (`shape_thm`).

By classical reasoning with the axiom of choice every supply is of one of these kinds. That is not proved here.

**✱38·22, ✱38·23 and ✱38·3** ask for γ = α ♀,, y as a function of γ and y. By ✱38·02 and ✱37·01 this has an apparent relation P! between
individuals, which neither γ nor y presupposes, so that as it is written the third reading does not grant it. But it agrees with a function
that is granted (`rep_opImg`). If the letters are in a list, that is the disjunction of the products y = c . γ = α ♀,, c, one for each
letter c. Otherwise there is a formula without P! for each of the three cases.

**✱38·2** is α ♀,, y = ♀y‘‘α. PM has it from the definition ✱38·03 alone, and the library proves it, with the axioms, for every ♀. The map
asks for it with the condition, as for the other propositions of ✱38. For individuals and with letters of these kinds it is then a theorem
of the system that grants the [restricted collection](#what-is-granted-in-place-of-the-axioms) of matrices and nothing else, of the system
of the first reading, and of the latter with the statements about classes (`matrices_38_2` with `letteredLow_built`, `letteredLow_matrices`
and `letteredLow_classes`). There α may be any function. Without the condition it is no theorem where matrices are granted and nothing
else: x ♀ y can then be aₙ if x is bₙ, and a₀ if x is none of the b's (`not_38_2_individuals`). It needs no condition on the second
reading, for a predicative α (`individuals_38_2`), nor on the third, for any function α (`any_38_2`).

**With a class for x, an individual for y** and one individual c for every x ♀ y the condition is met, and what becomes of ✱38·2 depends on
F!(φ!ẑ, x) as a function of x, F and φ being assigned. If this is granted, and matrices are, ✱38·2 is a theorem for this ♀ and a predicative
α (`const_38_2_class`): so on the first reading (`matrices_38_2_class`), and by the second count on both readings that have one
(`classes_38_2_class`). By the first count it is no theorem on the second and the third reading (`fails_38_2_class_double`), nor is it one
with the restricted collection of matrices alone (`individualsOnly_built`). For other ♀ of classes or relations it has not been asked where
F!(φ!ẑ, x) is granted.

## Where a class or a function stands for an individual

The library states these propositions for arguments of any types. PM's rule on p. 172 raises the orders of all the variables together. The
cases here raise some of them and leave others, and so change their relative orders, as PM does when it takes a relation of individuals to
classes such as Cnv‘R⃗ (✱37·71). On the third reading these five are not theorems for the arguments that the table names. In the count at
the top, which is for individuals, all five stand among the theorems.

| | It fails where | What need not agree with a predicative function |
|---|---|---|
| ✱33·13 | R is a relation of individuals to functions φ!ẑ | (∃φ) . R!(x, φ!ẑ), as a function of x |
| ✱38·2·22·23 | x is a class, and x ♀ y an individual c | (∃x) . x ∈ α . u(♀y)x, as a function of u |
| ✱38·3 | y is a function of functions φ!ẑ, x a function of such y, and x ♀ y is û(x!y) | γ = α ♀,, y, as a function of γ and y |

- **✱33·13** (`not_33_13_to_functions`). (∃φ) . R!(x, φ!ẑ) is a second-order function of an individual (p. 56), and "Such functions we shall
  not call predicative" (p. 171).
- **✱38·2·22·23** (`fails_38_2_class_double`, `fails_38_22_class`, `fails_38_23_class`). α ♀,, y is ♀y‘‘α (✱38·03), that is û{(∃x) . x ∈ α .
  u(♀y)x}, in which x is an apparent class. In the structure ♀y is given, as a relation of an individual to a class. The class α ♀,, y would
  be that of c alone, and no predicative function gives it. This ♀ meets [the condition](#the-operation-in-38-and-the-condition-on-it) of
  ✱38. All three fail for it on the second reading too, by the first count. On the first reading, and by the second count, ✱38·2 is a
  theorem for this ♀, and of ✱38·22·23 it has not been asked.
- **✱38·3** (`fails_38_3_functions`). It says of α♀,,, the relation of α ♀,, y to y, that α♀,,‘‘β is γ̂{(∃y) . y ∈ β . γ = α ♀,, y}. In
  γ = α ♀,, y there is again the apparent variable x. Here it is of order 3, while γ and y are of order 2, and neither of them presupposes
  it. The class û(x!y) is V or Λ, as x!y is true or false.

88 of the 457 are proved for every type. The others are proved for individuals only. We have not gone through them for further cases like
these five, and there may be some.

## The domain of a relation, on each reading

By ✱33·01, D is α̂R̂[α = x̂{(∃y) . xRy}], a relation of classes to relations, and D‘R is the class that has it to R (✱30·01). PM proves in
✱33·11, using its axioms, that D‘R is x̂{(∃y) . xRy}, and in ✱33·13 that x ∈ D‘R . ≡ . (∃y) . xRy. This is what becomes of ✱33·13 without
them, for a predicative relation R.

1. **If only matrices are predicative**, it is not a theorem that some φ!x̂ agrees with (∃y) . xRy, not even for a relation between
   individuals (`not_12_1_dom`). Neither is ✱33·13 (`not_33_13_individuals`).
2. **If first-order functions of individuals are predicative too**, the class x̂{(∃y) . xRy} is given for a relation between individuals
   (`dom_onIndividuals`). But α = x̂{(∃y) . xRy} is no matrix as a function of α and R, and D need not be given (`not_D_onIndividuals`).
   ✱33·12, E!D‘R, is not a theorem, and neither is ✱33·13 (`not_33_13_functions`).
3. **If the apparent variables that an argument presupposes are allowed**, D is given too, and ✱33·13 is a theorem for relations between
   individuals (`more_33_13`). For a relation R of individuals to functions φ!ẑ it is not (`not_33_13_to_functions`).

So ✱33·13 asks for two predicative functions. For a predicative R between individuals, and with matrices granted, they are enough
(`dom_33_13`):

- one of x that agrees with (∃y) . xRy, to have the class. If anything at all is a member of D‘R, there is one
  (`dom_given_of_mem`, which is proved with nothing granted);
- one of α and R that agrees with α = x̂{(∃y) . xRy}, to have the relation D. For a predicative α that is equivalent to x ∈ α
  . ≡ₓ . (∃y) . xRy (`clsEq_rep`), a formula with an apparent variable for individuals, as p. 57 allows for a function of α and R
  (`holds_given`).

Each can be missing by itself.

| ✱33·13, for a predicative R between individuals | Functions of classes and relations: matrices | with apparent variables for individuals |
|---|---|---|
| **Functions of individuals: matrices** | not a theorem (first reading, `not_33_13_individuals`) | not a theorem (`not_33_13_individuals`; the system is `sysOnFunctions`) |
| **with apparent variables for individuals** | not a theorem (second reading: `not_33_13_functions`; the system is `sysOnIndividuals`) | a theorem (third reading: `more_33_13`) |

The upper right system belongs to none of the three readings. It shows that the lack of the class is enough by itself, within two limits. In
it, as in the lower left one, a predicative function of an individual and a function together is a matrix. And F!{ŷ(xRy)}, a statement about
a class, is not granted for every F as a function of x. If it were, the class x̂{(∃y) . xRy} would be given in the upper right system, with
(∃y) . φ!y for F!(φ!ẑ) (`dom_of_section`).

If classes and relations may be arguments, ✱33·13 is still no theorem on the first two readings.

The second lack goes further than domains. PM defines Cnv by a formal equivalence, xQy . ≡ . yPx (✱31·01), and R⃗ and R⃖
(✱32·01·02), D, ᗡ and C (✱33·01·02·03) and R_∈ (✱37·02) by identities of classes. As a function of the classes or relations in it, such
an identity is no matrix: by ✱20·01 and ✱13·01 it has apparent variables for functions, and in the form x ∈ α . ≡ₓ . x ∈ β (✱20·43) one
for individuals, as the formal equivalence has. No matrix agrees with it in the first structure [below](#the-structures). So it may
fail that there is such a thing as the converse of P (✱31·13, `not_31_13_functions`), though for a predicative P the function yPx of x
and y is granted.

The first lack reaches the relative product, R | S = x̂ẑ{(∃y) . xRy . ySz} (✱34·01). On the first reading, by either count, the associative
law (P | Q) | R = P | (Q | R) (✱34·21) is not a theorem, for predicative P, Q and R: P | (V̇ | V̇) need not be given, and what no
predicative function gives is by ✱21·01 not identical with anything, not even with itself.

## What PM says, and where

The quotations are from the first edition (1910).

| Page | PM | Reading |
|---|---|---|
| 54 | Functions such as (y) . ψ(x, y) and (∃y) . ψ(x, y) "involve no variables except individuals. Such functions we will call '*first-order* functions.'" "We will denote any first-order function by 'φ!x̂'" | 2, 3 |
| 55 | "Among possible values of f!(φ!ẑ) will be φ!a (where a is constant), (x) . φ!x, (∃x) . φ!x, and so on." These are called "predicative functions of first-order functions" | 3 |
| 55 | Of f!(φ!ẑ, x): "If our function contains no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value to φ!ẑ." If it contains one, the assignment "gives us a second-order function of x" | 2, 3 |
| 56 | A function of one variable is *predicative* "when it is of the next order above that of its argument, *i.e.* of the lowest order compatible with its having that argument" | 3 |
| 56 | "A function of several arguments is predicative if there is one of its arguments such that, when the other arguments have values assigned to them, we obtain a predicative function of the one undetermined argument" | 3 |
| 57 | Functions "that have individuals as arguments and contain no functions as apparent variables. These are the *predicative* functions of individuals." The general statement follows, quoted above | 2, 3 |
| 169 | φ!x̂ is "an elementary function whose argument or arguments are individual. We will call such a function a *predicative function of an individual*. Such functions, together with those derived from them by generalization, will be called *first-order functions*" | 1 |
| 169 | "Let us give the name of *matrix* to any function, of however many variables, which does not involve any apparent variables" | 1, and the ground of the second count |
| 170 | "the notation 'φ!ẑ' is used for any elementary function of one variable" | 1 |
| 171 | "A second-order matrix of one variable will be called a *predicative second-order function of one variable*". (x) . φ!x is here among the second-order functions of φ!ẑ, and the examples of predicative ones are φ!a, ∼φ!a and φ!a ⊃ φ!b. A function of several variables, one of them a first-order matrix and the others first-order matrices or individuals, "will be called *predicative* if it is a matrix" | 1, 2 |
| 171 | "predicative functions of individuals have already been defined as being such as are of the first order" | 2, or 1 |
| 172 | "A function is said to be *predicative* when it is a matrix" | 1 |
| 172 | "In practice, for the reasons explained on p. 169, a function of a matrix may be regarded as capable of any argument which is a function of the same order and takes arguments of the same type" | on arguments only |
| 174 | "If f is a matrix, we write the function in the form f!u; in such a case we call f a predicative function." | 1 |
| 174 | The next sentence: "Thus a predicative function of an individual is a first-order function; and for higher types of arguments, predicative functions take the place that first-order functions take in respect of individuals" | 2, or 1 |
| 174 | "a predicative function of those variables, *i.e.* to a matrix", of functions of two variables | 1 |
| 175 | A function of the first order "is one which involves no variables except individuals, whether as apparent variables or as arguments" | on orders only |
| 175 | "A predicative function is one which contains no apparent variables, *i.e.* is a matrix" | 1 |

**The second reading is a reconstruction.** The sentences of pp. 171 and 174 on functions of individuals can be taken in two ways. If they
say only that predicative functions are among the first-order functions, they agree with the first reading, and with the sentence that
stands before the one on p. 174. If they say that the two are the same, they give the second; "take the place" on p. 174 suggests this. Page
169 gives a reason for not keeping the two apart in use: "In practice we may without risk of reflexive fallacies treat first-order functions
as a type, since the only totality they involve is that of individuals". What p. 172 allows in practice is about the arguments that a
function may have. It does not say that a predicative function agrees with each of them. The second reading is applied here to functions of
two individuals as well, although p. 174 says "to a matrix" of functions of two variables. For the class x̂{(∃y) . xRy} only what it grants
for one individual is used, and ✱33·13 is not a theorem on it either way. Of a function of φ!ẑ and x we count as predicative, on this
reading, what is a matrix, as p. 171 has it.

**On the third, assigning κ and R leaves α apparent.** (∃α) . α ∈ κ . xRα, which ✱37·351 asks for, is a predicative function of κ, R and x
together, by the second sentence quoted from p. 56: when R and x are assigned, it is one of κ. That does not make it a predicative
function of x when κ and R are assigned. It still has the apparent class α, an individual x presupposes no totality of functions or
classes, and by p. 55 the assignment gives a second-order function of x.

**In 1925** Russell states the condition by order. "No essential difficulty arises in this process so long as the apparent variables
involved in a function are not of higher order than the argument to the function", he writes in the manuscript of the Introduction to the
second edition (Linsky, *The Evolution of Principia Mathematica*, 2011, p. 242; p. xxxiv of the edition). His example is that a term
belongs to the domain of R (Linsky prints x ∈ ᗡ‘R), "which is (∃y) . xRy, may be treated without danger as if it were of the form φ!x".
"But when the apparent variable is of higher order than the argument, a new situation arises. The simplest cases are" (φ) . f!(φ!ẑ, x) and
(∃φ) . f!(φ!ẑ, x), and to make these values of φx "is like attempting to catch one's own shadow" (pp. 242 and 243). The third reading
draws its line in the same place: it grants (∃y) . xRy as a function of x, and what the 14 ask for is of the other kind. But the question
in 1925 is another. Russell's ground is that, by the new ✱8, φ₁x "may be substituted for φ!x without interfering with the truth of any
logical proposition in which φ!x is a part" (the printed text lacks "in": Linsky, n. 50). Whether some φ!x̂ agrees with (∃y) . xRy, which is
asked here, this passage does not say. We quote 1925 as Linsky has it, and have not compared the printed edition.

This page does not choose between the readings.

## What is granted in place of the axioms

As in [the map of ✱12 to ✱25](REDUCIBILITY_MAP.md#what-is-granted-in-place-of-the-axioms), the axioms ✱12·1 and ✱12·11 are taken away, and
for each formula ψx on a stated list (∃φ) : ψx . ≡ₓ . φ!x is granted, and likewise for two arguments; the arguments may be of any types. We
call this *comprehension*. *Predicative letters* are letters for classes and relations for each of which a variable for a predicative
function is put. By the first count at the top two kinds of function are not on the lists: F!(φ!ẑ, x) as a function of x, F and φ being
assigned, on the second reading and on the third; and F!{x̂(xRy)} as a function of y, and F!{ŷ(xRy)} as a function of x, on all three. The
second count is for the first two readings, and has both kinds on its lists. What PM says of them, and what depends on them, is said [at the
end of this section](#how-close-these-systems-are-to-pms-words).

| Granted | A proof (S) holds for every system that grants at least | A refutation (N) holds for every system that grants at most |
|---|---|---|
| nothing | nothing | nothing |
| **1**, matrices | a restricted collection of matrices (`Low false`), in which nothing of higher order than the argument is assigned beside it; so F!(φ!ẑ, x) as a function of x, F and φ being assigned, is not among them. ✱38·2 asks besides for [one of two things](#the-operation-in-38-and-the-condition-on-it) about the letters for individuals (`LetteredLow`) | one of three collections. **(f)**: where a class, a relation or another function is among the arguments, matrices only; functions of individuals alone are not limited (`MatricesOnly`). **(x)**: as functions of individuals, matrices only, and so for what becomes of a function of an individual and a function when the function is assigned; functions that take only functions are not limited (`MatrixIndividuals`; for ten propositions it is enough that functions of two individuals are limited, `MatrixPairs`). **(e)**: the same as (x), but with apparent variables for individuals allowed (`IndividualsOnly .first`). For a letter for any function one of these, or the last collection of row **3** (`WrittenOnly`) |
| **2**, for individuals first-order functions | the same collection, and as functions of one or of two individuals also what is written out with apparent variables for individuals, within the limits that row **3** gives (`ForIndividuals`) | (f), or the (e) of row **1** (`MatricesOnly`, `IndividualsOnly .first`) |
| **1**, if classes and relations may be arguments | what row **1** asks for (`Low false`; for ✱38·2 `LetteredLow`), and besides the [statements](#classes-and-relations-as-arguments) about classes and relations, with F!(φ!ẑ, x) as a function of x among them (`ForClasses`) | where a class, a relation or another function is among the arguments, matrices and these statements only (`ClassesOnly`). For ✱37·5·352, and for what fails of ✱38 except ✱38·31, functions of individuals are limited too: to what is made from matrices, these statements and apparent variables for individuals (`IndividualClasses`). For what fails on the first reading alone, matrices and these statements only, whatever the arguments (`MatrixClasses`) |
| **2**, if classes and relations may be arguments | what row **2** asks for (`ForIndividuals`), and besides the same statements (`ForClasses`) | the first two collections of the row above (`ClassesOnly`, `IndividualClasses`) |
| **3**, what the argument presupposes | what row **1** asks for (`Low false`), and also each formula written out with apparent variables for individuals, in which what is applied is of the order next above its arguments' at most, and predicative if it is applied to one of its arguments or to an apparent variable (`Presupposes .individuals`). For the proofs marked (p) also those with apparent variables for functions that an argument presupposes (`Presupposes .presupposed`). ✱38·22·23·3 ask besides for the same as ✱38·2 in row **1** about the letters (`Lettered`) | for predicative letters, **(e)**: as functions of one or of two individuals, what has no apparent variables but individuals, F!(φ!ẑ, x) with F and φ assigned not being counted among them; functions that take a function are not limited (`IndividualsOnly .second`). For ✱38·3 [where x and y are functions](#where-a-class-or-a-function-stands-for-an-individual), **(o)**: as functions of arguments of order 2 at most, formulas as in the middle column whose apparent variables are of no higher order than an argument; functions of arguments of higher order are not limited (`UpToTwo`; it asks also that the matrices of row **1** be granted, so that the condition on ♀ is a theorem). For a letter for any function, (e) if the proposition fails already for a predicative one, and otherwise, as functions of an individual or of an individual and something else, everything written out from matrices, with apparent variables of any type (`WrittenOnly`) |

- **Each label is a theorem about all the systems that the table allows for its column, and so about the reading's own system.** The first
  reading is the system that grants every matrix, and nothing else (`sysMatrices`). The second is `sysOnIndividuals`. The third is
  `sysWithin .presupposed`. The systems of the second count are `withClasses sysMatrices` and `withClasses sysOnIndividuals`. In the formulas
  of these systems the argument of a function is always a letter. The program that finds the labels has Lean check each label of the table
  at the top for the system itself, and it compares what the theorem of each label asks of a system with the table above.
- **All 135 theorems of the first reading are theorems of the second.** This is by the first count, as is the rest of this paragraph. The
  proofs use only the restricted collection of matrices, which is granted there too (`low_onIndividuals`); ✱38·2, for individuals, has
  another proof there (`individuals_38_2`). On the second reading 85 propositions more are theorems: a product R | S or an image R‘‘β of
  what is given is given too, for individuals, and on the first reading it need not be.
- **(e) is not a bound on everything that can be written.** A system is outside it if it grants a function of an individual with an apparent
  function variable whose scope contains an individual argument place. That is what the 14 propositions turn on.
- **A system with exactly what `Presupposes .individuals` asks for is within the bounds of the other map**: ẑ(z = a) need be no predicative
  class there (`writtenOnly_within`, `firstOrderOnly_within`), since x = a has an apparent variable for functions.

### How close these systems are to PM's words

- **An argument is always a letter.** What follows if classes and relations may be arguments, and what if functions may, is the subject of
  the [next section](#classes-and-relations-as-arguments).
- **The proofs go by what an argument presupposes, as p. 57 does; the refutations hold for orders too, as p. 56 has it.** For a function
  of φ!ẑ the third reading grants apparent variables for individuals and for functions of the type of φ!ẑ, and in general for what is of the
  type of an argument, of an argument's argument, and so on (`brings`). By order alone more would be granted: in a function of φ!ẑ also an
  apparent relation R!(x̂, ŷ) between individuals, which is of the same order. None of the 457 proofs uses such a variable. And the 14, and
  the five for other arguments, fail in the system that has them too (`sysWithin .orders`; the theorems `individualsOnly_within` and
  `upToTwo_within` hold for both).
- **Functions as apparent variables.** 41 of the 457 proofs use apparent variables for functions as well as for individuals. They are marked
  (p) in the table. The other 416 use none but those for individuals. Here "use" is meant of the formulas admitted to comprehension.
  Elsewhere in a proof a function can be an apparent variable, as it can in the proposition.
- **F!(φ!ẑ, x), with F and φ assigned.** By p. 55 this is a predicative function of x if F has no first-order function as apparent variable,
  and a second-order one if it has. On the third reading a variable F! stands for functions of both kinds, and so F!(φ!ẑ, x) is not on our
  list as a function of x. (With a formula in place of F, such as (y) . φ!y ⊃ xRy, it is.) `sysOnIndividuals` leaves it out too, though on
  the second reading F! is a matrix; the second count has it. If it were granted for every F, in addition to all that the third system
  grants, F could be (∃α) . α ∈ κ . xRα, a function of φ!ẑ and x that is the same for every φ, and R‘‘κ would be given (`img_of_section`).
  That is the step which p. 55 excludes.
- **Two systems in which it is granted for every F** (`sysAssigned`, `PM/WithoutRed/Assigned.lean`), and no statement about a class is. One
  is to be compared with the second system: in it the 251 and the 220 are the same, so that this function by itself changes none of these
  labels. The other is to be compared with the third. It grants F!(φ!ẑ, x) as a function of x, and at the same time grants less than the
  third system as functions of φ!ẑ and x, namely only formulas with apparent variables for individuals. In it the 14 fail as well,
  ✱38·22·23·3 fail with them, and the 416 proofs hold; of the other 38 marked (p) we have not asked it.
- **F!{x̂(xRy)}, a statement about the class of the terms that have R to y.** This is another thing than the assignment of p. 55. By ✱20·01
  it is (∃θ) : θ!x . ≡ₓ . xRy : F!(θ!ẑ), which has the apparent function θ whatever F is. As a function of y it is of the kind (∃φ) .
  f!(φ!ẑ, y), which PM gives for second-order functions of an individual (p. 56), and so none of the readings puts it on the list. For some
  F and R it agrees with a predicative function of y all the same. For others it need not, in the systems of the first count, on any of the
  three readings (`not_12_1_context`). The same holds of F!{ŷ(xRy)} as a function of x (`context_conv`). To put the function R!(x̂, y) itself
  for φ!x̂ in F!(φ!x̂) is a third thing. It cannot be written in these systems, and the next section says what we know of it.

### Classes and relations as arguments

**Why they are granted.** "Let us give the name of *matrix* to any function, of however many variables, which does not involve any apparent
variables" (p. 169). For a given y, R!(x̂, y) is an elementary function of x, and so a value of φ!x̂. If F! is a matrix, F!(R!(x̂, y)) has
no apparent variable, and is a matrix in y; it is one in R and in F as well. In our systems an argument is always a letter, so that this
function cannot be written in them. What can be written is F!{x̂(xRy)}, the corresponding statement about the class. By ✱20·01 it is (∃θ) :
θ!x . ≡ₓ . xRy : F!(θ!ẑ), which has the apparent function θ.

**How the two are related.** If F!(R!(x̂, y)) is true, so is F!{x̂(xRy)}. If F! is extensional, that is, if it has the same value for
functions that are true of the same things (p. 76), the two are equivalent. PM says both on p. 78, and that otherwise the statement about
the class "may sometimes be true when the original function is false". (In the library's theorems a letter with the same values stands for
R!(x̂, y): `statement_of_function` and `statement_iff_function`.) A variable F! is not confined to extensional functions. So the second count
is not a count for functions as arguments. Neither p. 169 nor p. 78 settles just what is to be granted here, and the collection is our
choice.

**What is granted.** For the second count the systems of the first two readings grant, as predicative functions of one and of two arguments
of any types, also the formulas that ∼ and ∨ build from elementary propositions, φ!x, R!(x, y), F!A and F!(A, B) (`withClasses`,
`PM/WithoutRed/Classes.lean`). Each of A and B is an argument, something given, or a class or a relation of individuals, and the class or
the relation is defined by a formula of the same kind with further places for individuals. No quantifier is written in such a formula. But
each sign for a class or a relation in it stands for an expression with an apparent function (✱20·01, ✱21·01), and such signs may stand one
within the definition of another. If a letter stands for a function that is not predicative, it is applied to given things only.

- **Statements about classes and relations** are what this adds on the first reading. If φ!(α, R) agrees with α = D‘R, for instance, then
  φ!(α, R̆) is granted as a function of α and R, and it agrees with α = ᗡ‘R.
- **On the second reading it adds F!(φ!ẑ, x) too,** as a function of x, F and φ being assigned, and so with anything else assigned in the
  place of φ!ẑ. No class is named in it. It is F!(A, B) with something given for A. ✱38·2 for a class x
  [depends on this](#the-operation-in-38-and-the-condition-on-it).

**Functions as arguments.** For two of the 39 propositions that the second count makes theorems we have asked what becomes of them if
functions of individuals are the arguments, and not classes. Since an argument is a letter, letters are chosen to stand for functions: for
each formula ψx a letter for ψx̂, and for each ψ(x, y) one for ψ(x̂, ŷ). It is asserted that such a letter has the values of its formula,
(ψx̂)!x . ≡ₓ . ψx, but only for certain formulas (`Named`, `PM/WithoutRed/Twofold.lean`). They are those that ∼, ∨ and quantifiers over
individuals build from elementary propositions, from F!A and F!(A, B), and from any formula in which no argument occurs. Each of A and B is
an argument, something given, or a function of individuals that is named in this way; and a function that is not predicative is applied to
given things only. The letter for φ!x̂ is φ itself, and that for R!(x̂, ŷ) is R. Functions of functions are given no letters. Those of
these formulas that have no quantifier are granted as predicative functions of one and of two arguments, and so F!(ψx̂) and the like where
the second count grants F!{x̂(ψx)} (`withFunctions`). With this, and without the statements about classes, ✱37·712 and ✱37·713 are not
theorems on the first two readings (`not_37_712_functions_only`, `not_37_713_functions_only`). They speak of a class κ of classes, and
κ!(R!(x̂, y)) can be false for every y where κ!{x̂(xRy)} is true for some.

**What follows.**

- **What becomes a theorem.** On the second reading 21 of the 251: ✱32·182, ✱33·18·181·182·51, ✱35·881·882,
  ✱37·24·27·271·355·7·701·708·709·712·713·72·721·79·791. On the first these 21 and 18 more, which are theorems on the second by either
  count: ✱34·35·351·361·73·84·841, ✱35·48·481, ✱37·12·262·263·321·322·323·43·431·44·441.
- **Why.** Let α = β be given as a function of α, for one class β, and let φ!(x̂, ŷ) be a matrix. Then (x) . φ!(x, y) is given as a function
  of y, since it says that x̂{x ∈ β . ≡ . φ!(x, y)} is β; and so with every quantifier over individuals. Each of D, ᗡ, C, F, R⃗, R⃖ and R_∈
  brings such an identity with it, if it is given. So there are two cases. Either none of them is given, and no description such as D‘R is
  true of anything; or everything is at hand that can be proved with apparent variables for individuals (`ForClasses.under`). The 39 hold in
  both. One is ✱33·51, x ∈ C‘R . ≡ . xFR, which fails by the first count because there F can be given without C.
- **Classes defined with apparent variables.** On the second reading a function of an individual may have apparent variables for
  individuals. The 230 fail also if, in functions of one or of two individuals, a class for the argument is defined with them. Of functions
  of an individual and a class together this has not been asked. In functions of classes and relations that reading has only matrices.
  P. 172 says that "a function of a matrix may be regarded as capable of any argument which is a function of the same order and takes
  arguments of the same type", and this allows x̂{(∃y) . xRy} for the argument of F!. It does not say that the result is a predicative
  function of R. If F!{x̂((∃y) . xRy)} were granted as one for every F, ✱33·13 would be a theorem on the second reading by the second count
  (`back_33_13`), and with it all that is proved with apparent variables for individuals.
- **On the third reading there is no second count.** There F! may have an apparent function, and then F!(R!(x̂, y)) is a second-order
  function of y (p. 56; p. 55 says the like of f!(φ!ẑ, x)). If F!{x̂(xRy)} were granted all the same as a function of y, for every F and R,
  then F!{ŷ(xRy)} would be given too, by way of the converse of R (`context_conv`), and four of the 14 would be theorems: ✱37·71 and ✱37·712
  by the first (`given_37_71`, `given_37_712`), ✱37·711 and ✱37·713 by the second (`given_37_711`, `given_37_713`). The other ten would
  still fail.
- **As functions of individuals only.** If such statements are granted for functions of individuals and no others (`withStatements`), those
  18 are theorems on the first reading, and on the second none of the 251 is. If only F!{x̂(xRy)} and F!{ŷ(xRy)} are (`withContexts`), seven
  of the 18 are: ✱37·12·262·263·43·431·44·441.
- **Not asked:** of functions of individuals as arguments, which of the other 37 are then theorems, and whether what fails by both counts
  fails then too; and what statements about classes of classes would add, such as F!{α̂(x ∈ α)} as a function of x.

## What the labels assert, and what they do not

| Label | Lean has checked |
|---|---|
| S | a proof of the proposition in every system that grants at least what the [table above](#what-is-granted-in-place-of-the-axioms) says for the column; for those marked (l), in every such system that has what [these proofs ask](#the-operation-in-38-and-the-condition-on-it) about the letters for individuals |
| N | that, whatever systems are chosen that grant at most what the column says, the proposition has no proof for some choice of variables for each type: there is a structure in which all theorems of the system are true and the proposition is false |
| – | nothing: no result is recorded |

- **An N is relative to its bound**, the one in the last column of the table above. It is marked (f), (x) or (e); by the second count it has
  no mark. (o) is for ✱38·3 where x and y are functions, and the table marks that (k). An N with matrices or more granted and no mark, in
  the columns for any function, is for the last collection of that table, everything written out from matrices.
- **An N is no objection to the proposition in PM**, which has the axioms, and proves the propositions tabulated here, with the
  corrections of the text that [FIDELITY.md](FIDELITY.md) records.
- **Letters.** "Predicative" puts a variable for a predicative function for each letter. "Any" is, for an S, any function, and
  for an N a variable of the order next above the predicative ones, or a predicative one if the proposition fails already for
  that.
- **All is counted for individuals.** An N is shown for them. An S marked (i) is a proof for relations and classes of individuals only. All
  proofs on the third reading are of this kind, except where a proof with matrices is not marked (i). A proposition marked (k) fails on the
  third reading for another [kind of argument](#where-a-class-or-a-function-stands-for-an-individual).
- **♀ in ✱38** is any rule that gives a letter, a class or a relation for x and y, not only one for which PM has a sign, if it meets [the
  condition](#the-operation-in-38-and-the-condition-on-it) in the system at hand. ✱38·2 is taken with the condition as well, though the
  library proves it, with the axioms, for any ♀.
- **What is not granted is not refuted.** ✱33·13 fails where (∃y) . xRy *need* not agree with a predicative function. For particular
  relations it can: for the universal relation, (∃y) . xRy is true of every x, as φ!x ∨ ∼φ!x is.
- **An S does not say that the classes and relations in the proposition are given.** αDR . ≡ . α = D‘R (✱33·123) is a theorem
  with matrices for predicative α and R. Where no predicative function gives D, both sides are false.
- An N speaks of these formal systems. How a derivation in PM's notation would be carried over is argued, not proved in Lean, on
  [the other page](REDUCIBILITY_MAP.md#from-pms-notation-to-these-systems).

## The structures

- **(f), `Entries`** (`PM/WithoutRed/Entries.lean`, `Absent.lean`). The individuals are the numbers, and every function of them
  is predicative. A predicative function of such functions takes its value, at each of them, from finitely many of the values of
  that function. That α is identical with a given class depends on all the values of α. So no predicative function gives the
  relation D, though every class and every relation between individuals is given by one, and ✱33·13 is false.
- **(f), `Far`** (`PM/WithoutRed/Far.lean`, `NotGiven.lean`, `NotGivenClasses.lean`, `NotGivenBoth.lean`). Many propositions hold in
  `Entries` because neither of their sides does, since D and the relations like it are not given there. In this second kind of structure one
  such relation is given and another is not. Again every function of individuals is predicative. A predicative function of classes or
  relations, or of classes of relations, has in the end one value: for some n it has one for all that is far out to the degree n. Matrices
  are of this kind if what is far out is so for each individual. What is far out is chosen. If it is the null relation and the relations of
  m to m alone, m ≥ n, then D is not given: α = x̂{(∃y) . xRy}, by which PM defines it, is true of Λ and the null relation, and not of Λ and
  one of the others. F, the relation of a term to a relation in whose field it is, is given there. With other choices R⃗ is given, and the
  class of all R⃗‘y is not; or D is, and D⃖ is not; or D and ᗡ are, and C is not.
- **(x), `Limit`** (`PM/WithoutRed/Limit.lean`). The individuals are c, a₀, a₁, a₂, … and b₀, b₁, b₂, …. A predicative function of an
  individual has at every aₙ, from some n on, the value that it has at c, and a predicative function of two individuals has this property in
  both at once. One of an individual and a function has it for each value of the function; those that take only functions are not limited.
  Matrices have the property if the functions in them do (`Limit.written_near`). The relation of each aₙ to its bₙ is predicative: near c and
  a given bₖ it is false, since no aₙ with n > k has it to bₖ. Its domain consists of the aₙ. A predicative function that is true of every aₙ
  is true of c, which is not in the domain (`Limit.no_dom`). The quantifier has lost the property.
- **(x), `Closed`** (`PM/WithoutRed/Closed.lean`), for products and images. It is made from a choice of predicative functions of one and of
  two individuals, closed under what a matrix can do. A function of an individual and a function is predicative if it is a chosen one for
  each value of the function, and so is every function that takes only functions.
  - In one choice (`NoProduct.lean`) the individuals stand in circles of three. The relation N of each to the two others of its circle is
    given. N | N, which everything has to each member of its own circle and to nothing else, is not (`not_two`).
  - In the other (`NoImage.lean`) they are those of `Limit`. M‘bₙ is aₙ, and M‘y is a₀ for every other y. So M is given, and M‘y exists for
    every y; but M‘‘V consists of the aₙ, and is not given (`not_dom_M`).
  - For the second count there is a second form. There a predicative function of a class depends on the membership of finitely many
    individuals, and one of a class and an individual besides on whether this individual is a member and on a chosen function of it; and so
    for relations. If φ(z, α) is such a function of α for each z, then F!{ẑφ(z, α)} is one too (`Closed.sound_classes`).
- **(e), `Exchange`** (`PM/WithoutRed/Exchange.lean`, `EveryReading.lean`). The individuals are the same. A predicative function of one or
  of two individuals does not tell c and the aₙ apart from some n on, and it keeps its values, from some n on, when the bₙ are exchanged
  among themselves. A quantifier over individuals does not destroy this (`Exchange.fi_firm`), since what is exchanged is among its values.
  So the class x̂{(∃y) . xRy} is given for every predicative R between individuals. Every function that takes only functions is predicative.
  For a function of an individual and a function there are two versions of the structure. In one, for the second and the third reading, all
  such functions are predicative. In the other, for the first and the second, the function of the individual that is left when the other
  argument is assigned has the property above.
  - No predicative function is true of b₀, b₂, b₄, … and of no other b, since an exchange beyond some n would make it true of a bₙ with
    an odd n (`Exchange.odd_of_even`). That is the example at the top.
  - Let aₙ have the relation R to each class in which bₙ is the only b, and let a₀ have it to all other classes as well. Every aₙ has the
    relation to some class, and c to none. A predicative function that is true of every aₙ is true of c, so none agrees with
    (∃α) . xRα, nor with the defining function of R‘‘κ, where κ is the class of all classes (`Exchange.no_picked`).
  - Nor is a predicative function true of c alone.
  - There is also a form in which the bₙ are not exchanged. There F!{x̂(xRy)} is a predicative function of y for every F and every
    predicative R (`Firm.ctx`), and the last two of these points stand.
- **(o), `Tagged`** (`PM/WithoutRed/Tagged.lean`), for ✱38·3. There is one individual. A function of one argument has a number besides its
  values, so that many functions have the same values. A predicative function of arguments of order 2 at most keeps its value, from some n
  on, when the numbers from n on of functions of order 2 are exchanged among themselves. Quantifiers over things of order 2 at most do not
  destroy this (`Tagged.firm`). Let α consist of the x that are true of just the y with one certain even number, x ♀ y being û(x!y). Then V
  is a member of α ♀,, y if the number of y is even, and not if it is odd, so that no predicative function gives α♀,, (`Tagged.no_rel`).
- **For the second count**, where classes and relations of individuals may be arguments:
  - `FiniteValues` (`PM/WithoutRed/FiniteValues.lean`). The individuals are the numbers, and every function of them is predicative. A
    predicative function of a class has one value for all classes with the same members below some n, and so it depends, near each class, on
    finitely many members; and so for relations, and for two arguments. The statements that are granted define such functions
    (`FiniteValues.sound`). That α is Λ depends on all the numbers. So α = Λ is not given, nor is any of D, ᗡ, C, F, R⃗, R⃖ and R_∈.
  - `CountableValues` (`PM/WithoutRed/CountableValues.lean`), for ✱32·2·201 and ✱33·6·61·62. Every function of classes and relations is
    there. A predicative function of these functions depends, near each of them, on as many of its values as there are individuals. So D and
    R⃗ are given. But A = R⃗ depends on the values of A for all classes, and these are more. So sg, gs, D⃖, ᗡ⃖ and C⃖ are not given.
  - `FirstOrder` (`PM/WithoutRed/FirstOrderStruct.lean`, `FirstOrderImages.lean`), for ✱37·5·352. The individuals come in pairs. What is
    predicative, of individuals, classes and relations, is defined by a first-order formula with identity and the relation P of the members
    of one pair. Let κ be the class of the classes with at most one member of each pair. P_∈ and κ are given, and P‘‘‘κ is not: a
    first-order formula does not tell the class of all members of certain pairs, finite in number but enough of them, from a class that
    lacks only finitely many pairs, and only the first is P‘‘β for a β of κ (`FirstOrder.no_image`).
  - `Uniform` (`PM/WithoutRed/Uniform.lean`), for what fails of ✱38 except ✱38·31, which `FiniteValues` refutes. The individuals are those
    of `Limit`. To the degree n, c and the aₘ with m ≥ n correspond to one another, and each individual to itself. A function corresponds to
    itself to the degree n if it has the same value for arguments that correspond, and a predicative function is one that does so from some n
    on. What F says of a class and an individual thus has one degree for all classes that correspond to themselves to that degree. Then
    F!(x̂(xRy), z) is a predicative function of y and z, and still none is true of c alone.
  - The second form of `Closed`, for what fails on the first reading alone.
- **`Twofold`** (`PM/WithoutRed/Twofold.lean`), for ✱37·712·713 with functions of individuals as arguments and without the statements about
  classes, on the first two readings. The individuals are the numbers, and a function has a mark or has none. The functions ψx̂ that have a
  letter as [above](#classes-and-relations-as-arguments) have the mark, φ!x̂ aside. A predicative function of individuals has one value for
  all numbers from some n on. A predicative function of such functions can tell those without the mark apart in any way. For those with the
  mark it keeps its value, from some n on, if the numbers from n on are exchanged among themselves. Let R be the relation of equals, and let
  κ be true of the functions without the mark that are true of one even number alone. Then κ!(R!(x̂, y)) is false for every y, and
  κ!{x̂(xRy)} is true of the even numbers y. Every member of κ is R⃗‘y for some y, but κ is R⃗‘‘γ for no class γ, since the class of the
  even numbers is not given (`Twofold.no_evens`).
- **For letters for any function**, and with nothing granted: [the structures of the other map](REDUCIBILITY_MAP.md#the-structures).

## Counts

<!-- begin counts -->
| Letters stand for | Granted as predicative | N | S | – |
|---|---|---|---|---|
| a predicative function | nothing | 427 | 14 | 30 |
| a predicative function | 1, matrices | 336 | 135 | 0 |
| a predicative function | 1, with classes and relations as arguments | 297 | 174 | 0 |
| a predicative function | 2, first-order functions of individuals | 251 | 220 | 0 |
| a predicative function | 2, with classes and relations as arguments | 230 | 241 | 0 |
| a predicative function | 3, what the argument presupposes | 14 | 457 | 0 |
| any function | nothing | 432 | 11 | 28 |
| any function | 1, matrices | 349 | 71 | 51 |
| any function | 3, what the argument presupposes | 129 | 247 | 95 |

By chapter, for predicative letters, on each of the three readings, and on the first two also with classes and relations as arguments:

| Chapter | Proofs that use the axioms | 1: N | 1: S | 1, with classes: N | S | 2: N | 2: S | 2, with classes: N | S | 3: N | 3: S |
|---|---|---|---|---|---|---|---|---|---|---|---|
| ✱30 | 22 | 0 | 22 | 0 | 22 | 0 | 22 | 0 | 22 | 0 | 22 |
| ✱31 | 25 | 12 | 13 | 12 | 13 | 12 | 13 | 12 | 13 | 0 | 25 |
| ✱32 | 38 | 35 | 3 | 34 | 4 | 35 | 3 | 34 | 4 | 0 | 38 |
| ✱33 | 69 | 63 | 6 | 59 | 10 | 63 | 6 | 59 | 10 | 0 | 69 |
| ✱34 | 53 | 49 | 4 | 43 | 10 | 22 | 31 | 22 | 31 | 0 | 53 |
| ✱35 | 97 | 33 | 64 | 29 | 68 | 27 | 70 | 25 | 72 | 0 | 97 |
| ✱36 | 23 | 6 | 17 | 6 | 17 | 4 | 19 | 4 | 19 | 0 | 23 |
| ✱37 | 131 | 126 | 5 | 102 | 29 | 76 | 55 | 62 | 69 | 6 | 125 |
| ✱38 | 13 | 12 | 1 | 12 | 1 | 12 | 1 | 12 | 1 | 8 | 5 |
| all | 471 | 336 | 135 | 297 | 174 | 251 | 220 | 230 | 241 | 14 | 457 |
<!-- end counts -->

- **For predicative letters, all of ✱30, most of ✱36 and much of ✱35 hold with matrices.** ✱30 is on descriptions; ✱35 and ✱36 are on
  relations with limited domains, and what x(α ↿ R)y says, x ∈ α . xRy (✱35·1), can be written without an apparent variable if α and R are
  given by predicative functions. The definitions of ✱31 to ✱34 and ✱37 bring in functions that cannot in general. Of ✱38 only ✱38·2 holds
  with matrices, for individuals, for each ♀ that meets [the condition](#the-operation-in-38-and-the-condition-on-it) and for letters of the
  kinds named there. By ✱38·03 it says that the class ♀y‘‘α is identical with itself, and for that it is enough that the class be given. The
  others turn on x♀, ♀y or α♀,,, which are defined by an identity (✱38·01·02).
- **By which bound they fail.** Those that fail with matrices alone for predicative letters, by the first count, do so in structures of
  three sorts, 232 of them by (f), 87 by (x) and 17 by (e). A proposition can fail by more than one. Of those marked (x), ✱37·31·311 fail
  by (f) as well, and of those marked (e), ✱37·351·354·71·711·712·713. The 232, the 17 and ✱37·31·311 fail on the second reading too: the
  251 of the table at the top. The other 85 marked (x) are theorems there. The 17 are the 14 of the third reading, and ✱38·22, ✱38·23 and
  ✱38·3 for x ♀ y = y.
- **Functions of individuals do not decide it alone.** On the first two readings ✱37·71·711·712·713 fail, by the first count, whatever
  functions of individuals are granted, for there the predicative functions of functions are matrices (`not_37_71_functions` to
  `not_37_713_functions`). In this way 240 of the 336 fail, and 240 of the 251: these four, ✱37·31·311·351·354, and those marked (f).
- **Any function.** 143 propositions that fail with matrices alone are then theorems for every function if apparent variables are
  granted too. Others still fail (N in the last row of the first table), since a letter for any function brings back what the
  other map found for classes. 100 of the 129 fail also where one of the letters is x = a, where no more is granted than
  matrices and apparent variables for individuals (`FirstOrderOnly`).

## No result recorded

For predicative letters every proposition has a result on each of the three readings, and on the first two by either count. Other columns
have cells without one. There the programs may be limited, or none of the structures may decide the proposition. The data do not say which.

<details>
<summary>The cells without a result, by what is granted and what the letters stand for</summary>

<!-- begin unrecorded -->
| Letters stand for | Granted as predicative | No result recorded |
|---|---|---|
| a predicative function | nothing | ✱30·19·37·501·51·52, ✱32·25·251, ✱33·123·124·125·32·33·34, ✱34·302·42, ✱35·431·432·461·462·471·472·473·474·68·895, ✱36·24·241·26, ✱37·76·761 |
| any function | nothing | ✱30·37·51·52, ✱32·25·251, ✱33·123·124·125·32·33·34, ✱34·302·42, ✱35·431·432·461·462·471·472·473·474·68·895, ✱36·24·241·26, ✱37·76·761 |
| any function | 1, matrices | ✱30·41·42, ✱31·23·41·51·52, ✱32·25·251·42, ✱33·123·124·125·32·33·34, ✱34·302·32·42, ✱35·15·18·413·432·453·454·471·472·473·474·641·642·643·644·68·7·71·832·89·891·892·895, ✱36·2·201·202·203·21·26·31·32·4, ✱37·77·771 |
| any function | 3, what the argument presupposes | ✱30·41·42, ✱32·1·101·132·133·2·201·21·211·22·221·23·231·24·241·25·251·3·31·32·33·34·35, ✱33·431·432·6·61·62, ✱34·12·42·62, ✱35·15·18·26·413·432·68·7·895, ✱36·2·201·202·203·26·4, ✱37·103·12·131·14·212·222·23·231·24·3·301·302·31·311·34·341·352·355·37·38·462·47·5·6·601·64·67·68·7·701·702·703·704·705·706·707·708·709·72·721·73·78·781·79·791, ✱38·22·23·3·31 |
<!-- end unrecorded -->

</details>

## How the labels are found

`scripts/reducibility_map/relations_map.py` runs the programs of [the other map](REDUCIBILITY_MAP.md#how-the-labels-are-found),
extended, and writes `data/reducibility_map_relations.json` and the tables of this page. The searches are not trusted: each
result is a theorem, stated from the library's own statement of the proposition, that Lean's kernel checks and that uses no
axiom of Lean. They stop after a fixed number of steps and not after a time, so that a run finds the same labels again.

- **For an S** there are two methods. One adapts the library's proof: each use of the axioms in it is replaced by comprehension for the
  formula in question, with apparent variables written out as a function of its places (`Frm`, `PM/WithoutRed/Presupposed.lean`), if it is on
  the list granted; an identity of classes or relations is first replaced by formal equivalence. The other simplifies the statement and
  proves the remainder by the logic of ✱1 to ✱11.
- **For an N with matrices** the proposition is simplified, by theorems, with the statement that the functions in question have
  no predicative equivalent, until a formula is left that is false in the structure (`PM/WithoutRed/Refute.lean`). In (x) the
  letters are given a few values to try: the relation of aₙ to bₙ, the class with one member, the universal class and the like. In `Far` the values
  are chosen by hand, and the contradiction with what the structure says of D and the rest is found by a program
  (`PM/WithoutRed/FromFacts.lean`).
- **For the second count** the program looks for a proof in each of the [two cases](#classes-and-relations-as-arguments) that α = Λ is given
  and that it is not, and finds 17 of the 21. 145 of the 230 refutations come from `FiniteValues`, with values for the letters that are
  listed in the program: what is true of everything, what is true of nothing, the relation of identity or a class with one member. The other
  4 proofs and 85 refutations are by hand. What fails on the first reading alone is refuted as by the first count, in the second form of
  `Closed`.
- **When a search fails**, the reason may be that it reached its limit, that it met a function that is not on the list granted, or that it
  does not treat a letter or a step. The data do not record which.
- **By hand** are besides, with matrices, the proofs of ✱31·51·52, ✱32·25·251, ✱34·42, ✱35·71, ✱35·89, ✱37·76, ✱37·761 and ✱38·2; on the
  second reading those of ✱37·12·67·68 and ✱38·2; on the third those of ✱37·14 and of `PM/WithoutRed/Given.lean` and `Renaming.lean`; the
  refutations by `Far` and `Closed`, those of ✱34·35, ✱37·43 and ✱38·31 with matrices, and all those by (e) and (o); and the proofs of the
  18 propositions that become theorems on the first reading alone (`PM/WithoutRed/Selected.lean`, `ByHand.lean`, `Domain.lean`,
  `EveryReading.lean`, `RenamingMatrices.lean`, `Tagged.lean`, `WithContexts.lean`). The program puts the library's statement of the
  proposition to each, and the kernel checks the result.
- **What a label asks of a system** is read off its theorem by the program, and compared with the
  [table of what is granted](#what-is-granted-in-place-of-the-axioms), for each proposition and column.

A label carries over: what is proved with less granted holds with more, and what is proved for any function holds for a predicative one; for
N it is the other way about. But the condition of ✱38 on ♀, and what the proofs marked (l) ask, are about what a system proves. So these are
stated again for each system, and checked there.

## The propositions

The table has the propositions of ✱30 to ✱38 whose proofs in this library use the axioms. The first five columns are the three readings, for
predicative letters. "With classes" is the second count: classes and relations may be arguments.

- N: not a theorem; S: a theorem; –: no result recorded;
- (f), (x) and (e): the bound and the structure by which the proposition fails;
- (i): a proof for individuals only;
- (p): in that proof formulas with apparent variables for functions too are admitted to comprehension;
- (l): that proof is for [two kinds of supply](#the-operation-in-38-and-the-condition-on-it) of letters for individuals: finite, or like the
  numbers;
- (k): for another kind of argument it fails.

By the second count and on the third reading all proofs are for individuals, but for those that are not marked (i) in the first column.

<details>
<summary>The 471 propositions, with their labels in the nine cases</summary>

<!-- begin propositions -->
| Proposition | 1, matrices | 1, with classes | 2, first-order for individuals | 2, with classes | 3, presupposed | Any function, 1 | Any function, 3 | Predicative, nothing granted | Any function, nothing granted |
|---|---|---|---|---|---|---|---|---|---|
| ✱30·12 | S | S | S | S | S | S | S | S | S |
| ✱30·13 | S | S | S | S | S | N | N | S | N |
| ✱30·14 | S | S | S | S | S | S | S | S | S |
| ✱30·141 | S | S | S | S | S | N | N | S | N |
| ✱30·142 | S | S | S | S | S | N | N | S | N |
| ✱30·19 | S | S | S | S | S | N | N | – | N |
| ✱30·21 | S (i) | S | S (i) | S | S | S (i) | S | N | N |
| ✱30·22 | S | S | S | S | S | S | S | S | S |
| ✱30·3 | S | S | S | S | S | S | S | N | N |
| ✱30·31 | S (i) | S | S (i) | S | S | S (i) | S | N | N |
| ✱30·32 | S | S | S | S | S | S | S | S | S |
| ✱30·33 | S | S | S | S | S | N | N | N | N |
| ✱30·341 | S | S | S | S | S | S | S | S | S |
| ✱30·35 | S | S | S | S | S | S | S | N | N |
| ✱30·36 | S | S | S | S | S | S | S | N | N |
| ✱30·37 | S (i) | S | S (i) | S | S | S (i) | S | – | – |
| ✱30·4 | S | S | S | S | S | S | S | S | S |
| ✱30·41 | S (i) | S | S (i) | S | S | – | – | N | N |
| ✱30·42 | S (i) | S | S (i) | S | S | – | – | N | N |
| ✱30·501 | S (i) | S | S (i) | S | S | S (i) | S | – | N |
| ✱30·51 | S (i) | S | S (i) | S | S | S (i) | S | – | – |
| ✱30·52 | S (i) | S | S (i) | S | S | S (i) | S | – | – |
| ✱31·1 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·101 | S | S | S | S | S | S | S | S | S |
| ✱31·11 | S | S | S | S | S | S | S | N | N |
| ✱31·111 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·12 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·13 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·131 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱31·132 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·14 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·15 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·16 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·17 | S | S | S | S | S | S | S | N | N |
| ✱31·18 | S | S | S | S | S | S | S | N | N |
| ✱31·21 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱31·22 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱31·23 | S | S | S | S | S | – | S | N | N |
| ✱31·24 | S | S | S | S | S | N | N | N | N |
| ✱31·32 | S | S | S | S | S | N | N | N | N |
| ✱31·33 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱31·34 | S (i) | S | S (i) | S | S | N | N | N | N |
| ✱31·4 | S | S | S | S | S | S | S | N | N |
| ✱31·41 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱31·5 | S | S | S | S | S | S | S | N | N |
| ✱31·51 | S | S | S | S | S | – | S | N | N |
| ✱31·52 | S | S | S | S | S | – | S | N | N |
| ✱32·1 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱32·101 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱32·11 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·111 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·12 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·121 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·13 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·131 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·132 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱32·133 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱32·14 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱32·15 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱32·16 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱32·18 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·181 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·182 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱32·19 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·2 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·201 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·21 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·211 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·22 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·221 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·23 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·231 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·24 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·241 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·25 | S | S | S | S | S | – | – | – | – |
| ✱32·251 | S | S | S | S | S | – | – | – | – |
| ✱32·3 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·31 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·32 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·33 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·34 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·35 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱32·4 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·41 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱32·42 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱33·1 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·101 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·102 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·103 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·11 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·111 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·112 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·12 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·121 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·122 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·123 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱33·124 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱33·125 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱33·13 | N (f) | N | N (f) | N | S (k) | N (f) | S | N | N |
| ✱33·131 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·132 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·14 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·15 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·151 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·152 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·16 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·161 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·17 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·18 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱33·181 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱33·182 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱33·2 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·21 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·22 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·24 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·241 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·25 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·251 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·252 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·26 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·261 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·262 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·263 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·264 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·265 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·27 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·271 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·272 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·28 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·29 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·3 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·31 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·32 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱33·33 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱33·34 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱33·35 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·351 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·352 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·4 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·41 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·42 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·43 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·431 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱33·432 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱33·44 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·45 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·46 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·47 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·48 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱33·5 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱33·51 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱33·6 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱33·61 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱33·62 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱34·1 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·11 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·12 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱34·2 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·202 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·203 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·21 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·23 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·24 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·25 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·26 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·27 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·28 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·29 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·3 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·301 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·302 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱34·31 | S | S | S | S | S | S | S | S | S |
| ✱34·32 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱34·33 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·34 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·35 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱34·351 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱34·36 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·361 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱34·37 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·38 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·4 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·41 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·42 | S | S | S | S | S | – | – | – | – |
| ✱34·5 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·51 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·52 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·53 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·531 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·54 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·55 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·56 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·6 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·62 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱34·63 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·7 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·701 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·702 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·703 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱34·73 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱34·8 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·81 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱34·82 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·83 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱34·84 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱34·841 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱34·85 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·1 | S | S | S | S | S | S | S | N | N |
| ✱35·101 | S | S | S | S | S | S | S | N | N |
| ✱35·102 | S | S | S | S | S | S | S | N | N |
| ✱35·103 | S | S | S | S | S | S | S | N | N |
| ✱35·11 | S | S | S | S | S | S | S | N | N |
| ✱35·12 | S | S | S | S | S | S | S | N | N |
| ✱35·13 | S | S | S | S | S | S | S | N | N |
| ✱35·14 | S | S | S | S | S | S | S | N | N |
| ✱35·15 | S | S | S | S | S | – | – | N | N |
| ✱35·16 | S | S | S | S | S | S | S | N | N |
| ✱35·17 | S | S | S | S | S | S | S | N | N |
| ✱35·18 | S | S | S | S | S | – | – | N | N |
| ✱35·21 | S | S | S | S | S | S | S | N | N |
| ✱35·22 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱35·23 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱35·26 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱35·31 | S | S | S | S | S | S | S | N | N |
| ✱35·32 | S | S | S | S | S | S | S | N | N |
| ✱35·33 | S | S | S | S | S | S | S | N | N |
| ✱35·34 | S | S | S | S | S | S | S | N | N |
| ✱35·35 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·351 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·352 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·354 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱35·41 | S | S | S | S | S | S | S | N | N |
| ✱35·412 | S | S | S | S | S | S | S | N | N |
| ✱35·413 | S | S | S | S | S | – | – | N | N |
| ✱35·42 | S | S | S | S | S | S | S | N | N |
| ✱35·421 | S | S | S | S | S | S | S | N | N |
| ✱35·422 | S | S | S | S | S | S | S | N | N |
| ✱35·43 | S | S | S | S | S | S | S | N | N |
| ✱35·431 | S | S | S | S | S | S | S | – | – |
| ✱35·432 | S | S | S | S | S | – | – | – | – |
| ✱35·44 | S | S | S | S | S | S | S | S | S |
| ✱35·441 | S | S | S | S | S | S | S | S | S |
| ✱35·442 | S | S | S | S | S | S | S | S | S |
| ✱35·451 | S (i) | S | S (i) | S | S | S (i) | S | N | N |
| ✱35·452 | S (i) | S | S (i) | S | S | S (i) | S | N | N |
| ✱35·453 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱35·454 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱35·46 | S | S | S | S | S | S | S | N | N |
| ✱35·461 | S | S | S | S | S | S | S | – | – |
| ✱35·462 | S | S | S | S | S | S | S | – | – |
| ✱35·471 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱35·472 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱35·473 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱35·474 | S (i) | S | S (i) | S | S | – | S | – | – |
| ✱35·48 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱35·481 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱35·51 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·52 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·53 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·61 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·62 | S (i) | S | S (i) | S | S | N | N | N | N |
| ✱35·63 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·64 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·641 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱35·642 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱35·643 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱35·644 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱35·65 | S (i) | S | S (i) | S | S | N | N | N | N |
| ✱35·66 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·671 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·672 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·68 | S (i) | S | S (i) | S | S | – | – | – | – |
| ✱35·7 | S (i) | S | S (i) | S | S | – | – | N | N |
| ✱35·71 | S | S | S | S | S | – | S | N | N |
| ✱35·75 | S (i) | S | S (i) | S | S | S (i) | S | N | N |
| ✱35·76 | S | S | S | S | S | N | N | N | N |
| ✱35·81 | S | S | S | S | S | S | S | N | N |
| ✱35·812 | S | S | S | S | S | S | S | N | N |
| ✱35·82 | S | S | S | S | S | S | S | N | N |
| ✱35·822 | S | S | S | S | S | S | S | N | N |
| ✱35·83 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·831 | S | S | S | S | S | S | S | N | N |
| ✱35·832 | S | S | S | S | S | – | S | N | N |
| ✱35·834 | S | S | S | S | S | S | S | N | N |
| ✱35·84 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·85 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·86 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·87 | S | S | S | S | S | S | S | N | N |
| ✱35·88 | S | S | S | S | S | N | N | N | N |
| ✱35·881 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱35·882 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱35·89 | S | S | S | S | S | – | S | N | N |
| ✱35·891 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱35·892 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱35·895 | S (i) | S | S (i) | S | S | – | – | – | – |
| ✱35·9 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·91 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·92 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱35·93 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·931 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·932 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·94 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·941 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱35·942 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱36·11 | S | S | S | S | S | S | S | N | N |
| ✱36·13 | S | S | S | S | S | S | S | N | N |
| ✱36·2 | S | S | S | S | S | – | – | N | N |
| ✱36·201 | S | S | S | S | S | – | – | N | N |
| ✱36·202 | S | S | S | S | S | – | – | N | N |
| ✱36·203 | S | S | S | S | S | – | – | N | N |
| ✱36·21 | S | S | S | S | S | – | S | N | N |
| ✱36·22 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱36·23 | S | S | S | S | S | S | S | N | N |
| ✱36·24 | S | S | S | S | S | S | S | – | – |
| ✱36·241 | S | S | S | S | S | S | S | – | – |
| ✱36·25 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱36·26 | S (i) | S | S (i) | S | S | – | – | – | – |
| ✱36·27 | S (i) | S | S (i) | S | S | S (i) | S | N | N |
| ✱36·28 | S | S | S | S | S | N | N | N | N |
| ✱36·29 | S | S | S | S | S | S | S | N | N |
| ✱36·3 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱36·31 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱36·32 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱36·33 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱36·34 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱36·35 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱36·4 | S (i) | S | S (i) | S | S | – | – | N | N |
| ✱37·1 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·101 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·102 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·103 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·105 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·106 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·11 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·111 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·12 | N (x) | S | S (i) | S | S (p) | N (x) | – | N | N |
| ✱37·13 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·131 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·14 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·15 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·16 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·17 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·171 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·18 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·181 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·2 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·201 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·202 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·21 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·211 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·212 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱37·22 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·221 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·222 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱37·23 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·231 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·24 | N (f) | S | N (f) | S | S (p) | N (f) | – | N | N |
| ✱37·25 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·26 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·261 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·262 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·263 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·264 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·265 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·27 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱37·271 | N (f) | S | N (f) | S | S | N (f) | S | N | N |
| ✱37·28 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·29 | S | S | S | S | S | S | S | N | N |
| ✱37·3 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·301 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·302 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·31 | N (x) | N | N (f) | N | S (p) | N (x) | – | N | N |
| ✱37·311 | N (x) | N | N (f) | N | S (p) | N (x) | – | N | N |
| ✱37·32 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·321 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·322 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·323 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·33 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·34 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·341 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·35 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·351 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱37·352 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·353 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·354 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱37·355 | N (f) | S | N (f) | S | S (p) | N (f) | – | N | N |
| ✱37·36 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·37 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·38 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·39 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·4 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·401 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·402 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·41 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·411 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·412 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·413 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·42 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·421 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·43 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·431 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·44 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·441 | N (x) | S | S (i) | S | S | N (x) | S | N | N |
| ✱37·45 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·451 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·46 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·461 | N (f) | N | N (f) | N | S | N (f) | S | N | N |
| ✱37·462 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·47 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·5 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·501 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·502 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·51 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·52 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·6 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱37·601 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱37·61 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·62 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·63 | N (x) | N | S (i) | S | S | N | N | N | N |
| ✱37·64 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱37·65 | N (x) | N | S (i) | S | S | N | N | N | N |
| ✱37·66 | N (x) | N | S (i) | S | S | N | N | N | N |
| ✱37·67 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱37·68 | N (x) | N | S (i) | S | S | N (x) | – | N | N |
| ✱37·69 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·7 | N (f) | S | N (f) | S | S | N (f) | – | N | N |
| ✱37·701 | N (f) | S | N (f) | S | S | N (f) | – | N | N |
| ✱37·702 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·703 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·704 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·705 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·706 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·707 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·708 | N (f) | S | N (f) | S | S | N (f) | – | N | N |
| ✱37·709 | N (f) | S | N (f) | S | S | N (f) | – | N | N |
| ✱37·71 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱37·711 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱37·712 | N (e) | S | N (e) | S | N (e) | N (e) | N (e) | N | N |
| ✱37·713 | N (e) | S | N (e) | S | N (e) | N (e) | N (e) | N | N |
| ✱37·72 | N (f) | S | N (f) | S | S | N (f) | – | N | N |
| ✱37·721 | N (f) | S | N (f) | S | S | N (f) | – | N | N |
| ✱37·73 | N (f) | N | N (f) | N | S | N (f) | – | N | N |
| ✱37·731 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·74 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·75 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·76 | S | S | S | S | S | S | S | – | – |
| ✱37·761 | S | S | S | S | S | S | S | – | – |
| ✱37·77 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱37·771 | S (i) | S | S (i) | S | S | – | S | N | N |
| ✱37·772 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·773 | N (f) | N | N (f) | N | S | N | N | N | N |
| ✱37·78 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·781 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
| ✱37·79 | N (f) | S | N (f) | S | S | N (f) | – | N | N |
| ✱37·791 | N (f) | S | N (f) | S | S | N (f) | – | N | N |
| ✱37·8 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·81 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱37·82 | N (x) | N | S (i) | S | S | N (x) | S | N | N |
| ✱38·1 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱38·101 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱38·11 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱38·12 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱38·13 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱38·131 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱38·2 | S (i) (l) | S (l) | S (i) | S | S (k) | S (i) (l) | S | N | N |
| ✱38·21 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱38·22 | N (e) | N | N (e) | N | S (p) (l) (k) | N (e) | – | N | N |
| ✱38·23 | N (e) | N | N (e) | N | S (p) (l) (k) | N (e) | – | N | N |
| ✱38·24 | N (e) | N | N (e) | N | N (e) | N (e) | N (e) | N | N |
| ✱38·3 | N (e) | N | N (e) | N | S (p) (l) (k) | N (e) | – | N | N |
| ✱38·31 | N (f) | N | N (f) | N | S (p) | N (f) | – | N | N |
<!-- end propositions -->

</details>

## Sources

The quotations of 1910 are from Project Gutenberg's transcription; the references to ✱12·1 and ✱12·11 were compared with the printed
pages 203, 214, 302 and 312. That of 1925 is given as Linsky prints it. Landini's reading, on which PM has no comprehension but the
axioms, is discussed on [the other page](REDUCIBILITY_MAP.md#what-is-granted-in-place-of-the-axioms), which also lists what was not
opened. Nothing here is claimed to be new.

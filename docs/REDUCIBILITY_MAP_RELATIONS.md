# Which propositions of ✱30 to ✱38 need the axioms of reducibility

[← back to the documentation](README.md)

PM proves ✱30 to ✱38, on descriptive functions and on relations, with the help of its two axioms of reducibility, ✱12·1 and ✱12·11. Take
both away, and grant only the functions that PM calls *predicative*. Which of the propositions are still theorems? That depends on what a
predicative function is, and PM can be read on this in [three ways](#what-pm-says-and-where).

**With individuals for PM's terms, and a variable for a predicative function in place of each letter for a class or a relation, the system
that we take for the Introduction's reading proves 454 of the 471 propositions whose proofs in this library use the axioms. We have shown
that [14 are not](#the-14-that-fail-on-the-third-reading) theorems of it, among them ✱37·351 and ✱38·1. Three have no recorded result.**
✱33·13, x ∈ D‘R . ≡ . (∃y) . xRy, is a theorem of that system, and of neither of the two that we draw from ✱12. In those two many
more propositions have no recorded result. With the axioms the three readings give the same theorems (`same_with_axioms`; a name in this
type is that of a theorem of this library, which Lean has checked). PM has the axioms, and none of this is an objection to it.

Letters for which such a variable is put are called *predicative* below. A class or a relation is *given* if its defining function agrees
with some predicative function.

For each reading we take a formal system with the logic of ✱1 to ✱11 and PM's definitions. We leave out the axioms, and grant comprehension
for a stated collection of formulas: for each of them there is a φ! that agrees with it at every argument. This is our addition, and what we
say of a reading is meant of its system. The systems have [two restrictions](#how-close-these-systems-are-to-pms-words), on which the result
can depend:

- The second and the third system have no general rule by which F!(φ!ẑ, x), F and φ being assigned, is a predicative function of x.
- A statement F!{x̂(xRy)} about the class of the terms that have the relation R to y is not in general granted as a predicative function of
  y, in any of the three, nor is F!{ŷ(xRy)} as one of x. If the third system granted the first for every F and R, the second would be
  given too, by way of the converse of R (`context_conv`), and four of the 14 would be theorems of it: ✱37·71 and ✱37·712 by the first
  (`given_37_71`, `given_37_712`), ✱37·711 and ✱37·713 by the second (`given_37_711`, `given_37_713`).

| Reading used to choose the formulas admitted to comprehension, subject to these restrictions | Not theorems | Theorems | No result recorded |
|---|---|---|---|
| **1. A matrix**, that is, a function without apparent (bound) variables: "A function is said to be predicative when it is a matrix" (p. 172; so also pp. 169 and 175) | 244 | 113 | 114 |
| **2. For individuals, a first-order function**, which may have apparent variables for individuals; for other arguments, a matrix: "a predicative function of an individual is a first-order function" (p. 174; so also p. 171) | 202 | 114 | 155 |
| **3. A function whose apparent variables its arguments presuppose**: it "involves no totality except that of the possible values of the argument, and those that are presupposed by any one of the possible arguments" (Introduction, p. 57; so also pp. 54 to 56) | 14 | 454 | 3 |

*No result recorded* means that the map records neither a Lean proof nor a Lean refutation for these arguments in this system. Where a class
or a function stands for an individual, more can fail. For the third reading we have
[five such refutations](#where-a-class-or-a-function-stands-for-an-individual), that of ✱33·13 among them, and the table does not count
these.

**Two things to know about the first two rows.**

- **✱38·2 is counted among the 244 for an operation that we exclude from the rest of ✱38.** The refutation takes an x ♀ y for which
  x = x′ . ⊃ . x ♀ y = x′ ♀ y is not a theorem. For the other propositions of ✱38 the library sets a condition: that x ♀ y exists, and is the
  same for identical x and for identical y. For individuals, a predicative α and the numbers 0, 1, 2, … as letters for individuals, ✱38·2
  is a theorem of the system that grants a restricted collection of matrices, if that system proves this of x ♀ y
  ([below](#when-the-operation-meets-the-condition)).
- **The argument of a function is always a letter in these systems.** A matrix such as F!(R!(x̂, y)), as a function of y, cannot be
  written in them. This limit is ours and not PM's. Some of the propositions listed as failing on the first two readings are theorems if
  statements about classes and relations of individuals, defined without apparent variables, are granted
  ([below](#how-close-these-systems-are-to-pms-words)).

**An example.** On p. 61 PM speaks of the assertion "that x has some one of the predicates that satisfy a function f(φ!ẑ)". Take the case in
which f is itself predicative. Then this is (∃φ) . f!(φ!ẑ) . φ!x. It has an apparent variable φ, and an individual x presupposes no totality
of functions (p. 57), so that on none of the readings is it a predicative function of x. Nor need it agree with one (`not_12_1_some`). Let
b₀, b₁, b₂, … be distinct individuals, and let f be true of just those functions that are true of b₀ alone, or of b₂ alone, or of b₄ alone,
and so on. Then (∃φ) . f!(φ!ẑ) . φ!x is true of every second b, and of nothing else. For each reading there is a
[structure](#the-structures), a model of its system, in which f is predicative and so is each of those functions. But there every
predicative function of an individual is, from some b on, true of all the b's or of none. So no predicative function is true of just every
second b. With classes for functions, this is how the sum s‘κ is defined (✱40·02), and R‘‘κ in ✱37·351 is a class of the same kind.

**What this shows.** The counterexamples distinguish having each class separately from having the relation that assigns it. On the second
reading the class x̂{(∃y) . xRy} is given for every predicative relation R between individuals (`dom_onIndividuals`). The relation D need
not be given (`not_D_onIndividuals`), and D‘R need not exist (✱33·12). They also show how familiar laws of relations can fail even when
every letter for a class or a relation is predicative, as the associative law ✱34·21 does on the first.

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
  given if F!{x̂(xRy)} were for every F (`member_of_section`). Why that is not granted is said
  [below](#how-close-these-systems-are-to-pms-words).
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
  these signs by themselves. ♀ stands here for any rule that gives a letter, a class or a relation for two symbols, if x ♀ y exists, and is
  the same for identical x and for identical y. That is a condition which the library sets, and in each refutation it is a theorem.
- **On the other readings.** All 14 fail on the first and on the second as well.

For individuals ✱38·31 is a theorem on the third reading (`pred_38_31`), and so is ✱38·2 (`pred_38_2`). For ✱38·22, ✱38·23 and ✱38·3 the
table records no result there, but ✱38·3 is a theorem for every ♀ for which γ = α ♀,, y is given as a function of γ and y (`given_38_3`),
as it is for x ♀ y = c (`given_38_3_const`).

## Where a class or a function stands for an individual

The library states these propositions for arguments of any types. PM's rule on p. 172 raises the orders of all the variables together. The
cases here raise some of them and leave others, and so change their relative orders, as PM does when it takes a relation of individuals to
classes such as Cnv‘R⃗ (✱37·71). On the third reading these five are not theorems for the arguments that the table names. In the count at
the top, which is for individuals, ✱33·13 and ✱38·2 stand among the theorems, and the other three among those without a result.

| | It fails where | What need not agree with a predicative function |
|---|---|---|
| ✱33·13 | R is a relation of individuals to functions φ!ẑ | (∃φ) . R!(x, φ!ẑ), as a function of x |
| ✱38·2·22·23 | x is a class, and x ♀ y an individual c | (∃x) . x ∈ α . u(♀y)x, as a function of u |
| ✱38·3 | y is a function of functions φ!ẑ, x a function of such y, and x ♀ y is û(x!y) | γ = α ♀,, y, as a function of γ and y |

- **✱33·13** (`not_33_13_to_functions`). (∃φ) . R!(x, φ!ẑ) is a second-order function of an individual (p. 56), and "Such functions we shall
  not call predicative" (p. 171).
- **✱38·2·22·23** (`fails_38_2_class`, `fails_38_22_class`, `fails_38_23_class`). α ♀,, y is ♀y‘‘α (✱38·03), that is
  û{(∃x) . x ∈ α . u(♀y)x}, in which x is an apparent class. In the structure ♀y is given, as a relation of an individual to a class. The
  class α ♀,, y would be that of c alone, and no predicative function gives it.
- **✱38·3** (`fails_38_3_functions`). It says of α♀,,, the relation of α ♀,, y to y, that α♀,,‘‘β is γ̂{(∃y) . y ∈ β . γ = α ♀,, y}. In
  γ = α ♀,, y there is again the apparent variable x. Here it is of order 3, while γ and y are of order 2, and neither of them presupposes
  it. The class û(x!y) is V or Λ, as x!y is true or false.

82 of the 454 are proved for every type. The others are proved for individuals only. We have not gone through them for further cases like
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

The second lack goes further than domains. PM defines Cnv by a formal equivalence, xQy . ≡ . yPx (✱31·01), and R⃗ and R⃖
(✱32·01·02), D, ᗡ and C (✱33·01·02·03) and R_∈ (✱37·02) by identities of classes. As a function of the classes or relations in it, such
an identity is no matrix: by ✱20·01 and ✱13·01 it has apparent variables for functions, and in the form x ∈ α . ≡ₓ . x ∈ β (✱20·43) one
for individuals, as the formal equivalence has. No matrix agrees with it in the first structure [below](#the-structures). So it may
fail that there is such a thing as the converse of P (✱31·13, `not_31_13_functions`), though for a predicative P the function yPx of x
and y is granted.

The first lack reaches the relative product, R | S = x̂ẑ{(∃y) . xRy . ySz} (✱34·01). On the first reading the associative law
(P | Q) | R = P | (Q | R) (✱34·21) is not a theorem, for predicative P, Q and R: P | (V̇ | V̇) need not be given, and what no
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
for each formula ψx on a stated list (∃φ) : ψx . ≡ₓ . φ!x is granted, and likewise for two arguments. We call this *comprehension*.
*Predicative letters* are letters for classes and relations for each of which a variable for a predicative function is put. Two kinds
of function are not on the lists: F!(φ!ẑ, x) as a function of x, F and φ being assigned, on the second reading and on the third; and on all
three F!{x̂(xRy)} as a function of y, and F!{ŷ(xRy)} as a function of x. What PM says of them, and what depends on them, is said
[at the end of this section](#how-close-these-systems-are-to-pms-words).

| Granted | For a proof (S), at least | For a refutation (N), at most |
|---|---|---|
| nothing | nothing | nothing |
| **1**, matrices | a restricted collection of matrices, without F!(φ!ẑ, x) for a function of x (`Low false`) | one of three bounds. **(f)**: as predicative functions of classes, relations and other functions, matrices only; functions of individuals are not limited (`MatricesOnly`). **(x)**: as predicative functions of individuals, matrices only, F!(φ!ẑ, x) with F and φ assigned being one; functions that take only functions are not limited (`MatrixIndividuals`). **(e)**: the same as (x), but functions of individuals may have apparent variables for individuals (`IndividualsOnly .first`) |
| **2**, for individuals first-order functions | the same; for ✱38·2 also P‘‘α for predicative P and α, between individuals | (f), or the (e) of the row above |
| **3**, what the argument presupposes | also each formula written out with apparent variables for individuals, in which what is applied is of the order next above its arguments' at most, and predicative if it is applied to one of its arguments or to an apparent variable (`Presupposes .individuals`). For the proofs marked (p) also those with apparent variables for functions that an argument presupposes (`Presupposes .presupposed`) | for predicative letters, **(e)**: as predicative functions of one or of two individuals, functions with no apparent variables but individuals, among which F!(φ!ẑ, x) with F and φ assigned is not counted; functions that take a function are not limited (`IndividualsOnly .second`). For ✱38·3 [above](#where-a-class-or-a-function-stands-for-an-individual), **(o)**: as predicative functions of arguments of order 2 at most, formulas as in the middle column whose apparent variables are of no higher order than an argument; functions of arguments of higher order are not limited (`UpToTwo`, which also asks for the matrices of row 1, so that the condition on ♀ is a theorem). For a letter for any function, (e) if the proposition fails already for a predicative one, and otherwise everything written out from matrices, with apparent variables of any type (`WrittenOnly`) |

- **Each label is a theorem about all the systems within its bound, and so about the reading's own system.** The first reading is the system
  that grants every matrix, and nothing else (`sysMatrices`). The second is `sysOnIndividuals`. The third is `sysWithin .presupposed`. In
  the formulas of these systems the argument of a function is always a variable. The program that finds the labels has Lean check each label
  of the table at the top for the system itself.
- **All 113 proofs recorded here on the first reading hold on the second.** They use only the restricted collection of matrices, which is
  granted there too (`low_onIndividuals`). ✱38·2 is a theorem besides (`onIndividuals_38_2`).
- **(e) is not a bound on everything that can be written.** A system is outside it if it grants a function of an individual with an apparent
  function variable whose scope contains an individual argument place. That is what the 14 propositions turn on.
- **A system with exactly what `Presupposes .individuals` asks for is within the bounds of the other map**: ẑ(z = a) need be no predicative
  class there (`writtenOnly_within`, `firstOrderOnly_within`), since x = a has an apparent variable for functions.

### How close these systems are to PM's words

- **The proofs go by what an argument presupposes, as p. 57 does; the refutations hold for orders too, as p. 56 has it.** For a function
  of φ!ẑ the third reading grants apparent variables for individuals and for functions of the type of φ!ẑ, and in general for what is of the
  type of an argument, of an argument's argument, and so on (`brings`). By order alone more would be granted: in a function of φ!ẑ also an
  apparent relation R!(x̂, ŷ) between individuals, which is of the same order. None of the 454 proofs uses such a variable. And the 14, and
  the five for other arguments, fail in the system that has them too (`sysWithin .orders`; the theorems `individualsOnly_within` and
  `upToTwo_within` hold for both).
- **Functions as apparent variables.** 40 of the 454 proofs use apparent variables for functions as well as for individuals. They are marked
  (p) in the table. The other 414 use none but those for individuals. Here "use" is meant of the formulas admitted to comprehension.
  Elsewhere in a proof a function can be an apparent variable, as it can in the proposition.
- **F!(φ!ẑ, x), with F and φ assigned.** By p. 55 this is a predicative function of x if F has no first-order function as apparent variable,
  and a second-order one if it has. On the third reading a variable F! stands for functions of both kinds, and so F!(φ!ẑ, x) is not on our
  list as a function of x. (With a formula in place of F, such as (y) . φ!y ⊃ xRy, it is.) `sysOnIndividuals` leaves it out too, though on
  the second reading F! is a matrix. If it were granted for every F, in addition to all that the third system grants, F could be
  (∃α) . α ∈ κ . xRα, a function of φ!ẑ and x that is the same for every φ, and R‘‘κ would be given (`img_of_section`). That is the step
  which p. 55 excludes.
- **Two systems in which it is granted for every F** (`sysAssigned`, `PM/WithoutRed/Assigned.lean`). One is to be compared with the second
  system: in it the 202 and the 114 are the same. The other is to be compared with the third. It grants F!(φ!ẑ, x) as a function of x, and
  at the same time grants less than the third system as functions of φ!ẑ and x, namely only formulas with apparent variables for
  individuals. In it the 14 fail as well, ✱38·22·23·3 fail with them for individuals, and the 414 proofs hold; of the 40 marked (p) this
  release records no such result.
- **F!{x̂(xRy)}, a statement about the class of the terms that have R to y.** This is another thing than the assignment of p. 55. By ✱20·01
  it is (∃θ) : θ!x . ≡ₓ . xRy : F!(θ!ẑ), which has the apparent function θ whatever F is. As a function of y it is of the kind
  (∃φ) . f!(φ!ẑ, y), which PM gives for second-order functions of an individual (p. 56), and so none of the readings puts it on the list.
  For some F and R it agrees with a predicative function of y all the same. For others it need not, on any of the three readings
  (`not_12_1_context`). The same holds of F!{ŷ(xRy)} as a function of x (`context_conv`). To put the function R!(x̂, y) itself for φ!x̂ in
  F!(φ!x̂) would be a third thing. An argument is always a variable in these systems, so that this cannot be written in them.
- **That limit is ours, not PM's.** PM calls a matrix "any function, of however many variables, which does not involve any apparent
  variables" (p. 169). If F! and R! are matrices, F!(R!(x̂, y)) has no apparent variable, and so is a matrix in y. What can be written in
  our systems is F!{x̂(xRy)}. The two agree if F! is extensional, that is, if it has one value for functions that are true of the same things.
  PM makes the statement about a class so that it is extensional even where F! is not, and says that it may then be true when F! is false
  of the function itself (p. 78).
- **What follows on the first two readings if statements about classes are granted.** Take the formulas that ∼ and ∨ build from elementary
  propositions, φ!x, R!(x, y), F!A and F!(A, B), where A and B may also be classes or relations of individuals that such a formula defines.
  Grant them, besides what the reading grants, as predicative functions of one and of two arguments of any types. Then, for individuals and
  predicative letters, some of the propositions listed as failing on these readings are theorems, ✱37·712 and ✱37·713 among them on both.
  Lean has checked this, and the proofs are not in this release. For a system in which F!(R!(x̂, y)) itself can be written this release
  records no result.
- **What follows if F!{x̂(xRy)} is granted as a function of y.** On the third reading ✱37·71 and ✱37·712 are theorems for every κ and R
  for which κ!{x̂(xRy)} is given as a function of y, and ✱37·711 and ✱37·713 for every κ and R for which κ!{ŷ(xRy)} is given as a function
  of x (`given_37_71`, `given_37_711`, `given_37_712`, `given_37_713`). So these four of the 14 are theorems of a system that grants such
  statements for every F and R in addition to all that the third system grants. For the other ten this release records no such result. On
  the first two readings ✱37·71 and ✱37·711 fail all the same, whatever functions of individuals are granted, since R⃗ and R⃖ need not be
  given where the predicative functions of functions are matrices (`not_37_71_functions`, `not_37_711_functions`). In this way 187 of the
  244 fail, and 187 of the 202: these two and those marked (f). For the other 57 and 15 this release records no such result. The
  structures (x) and (e), by which they are refuted, do not settle it. In both every function of functions is predicative, and in neither
  does every such statement agree with a predicative function: in (x) F!{ŷ(xRy)} need not if F!(φ!ẑ) is (∃y) . φ!y, and (e) is the
  structure by which `not_12_1_context` is proved.

## What the labels assert, and what they do not

| Label | Lean has checked |
|---|---|
| S | a proof of the proposition in every system that grants at least what the column says |
| N | that, whatever systems are chosen that grant at most what the column says, the proposition has no proof for some choice of variables for each type: there is a structure in which all theorems of the system are true and the proposition is false |
| – | nothing: no result is recorded |

- **An N is relative to its bound**, the one in the last column of the table above. It is marked (f), (x) or (e). (o) is for ✱38·3 where x
  and y are functions, and the table marks that (k).
- **An N is no objection to the proposition in PM**, which has the axioms, and proves the propositions tabulated here, with the
  corrections of the text that [FIDELITY.md](FIDELITY.md) records.
- **Letters.** "Predicative" puts a variable for a predicative function for each letter. "Any" is, for an S, any function, and
  for an N a variable of the order next above the predicative ones, or a predicative one if the proposition fails already for
  that.
- **All is counted for individuals.** An N is shown for them. An S marked (i) is a proof for relations and classes of individuals only. All
  proofs on the third reading are of this kind, except where a proof with matrices is not marked (i). A proposition marked (k) fails on the
  third reading for another [kind of argument](#where-a-class-or-a-function-stands-for-an-individual).
- **♀ in ✱38 is any rule that gives a letter, a class or a relation for two symbols**, not only one for which PM has a sign, if it
  satisfies the condition that the library sets for it: x ♀ y exists, and is the same for identical x and for identical y. For individuals
  x ♀ y is itself a letter. An operation given by a description, such as a sum, is not treated in this map. In the refutations for x ♀ y =
  c and x ♀ y = y that condition is a theorem of every system, and in that for û(x!y) of every system that grants matrices, so that ♀ is
  not at fault. The library sets no condition for ✱38·2, and the refutation with matrices makes use of that
  ([below](#when-the-operation-meets-the-condition)).
- **What is not granted is not refuted.** ✱33·13 fails where (∃y) . xRy *need* not agree with a predicative function. For particular
  relations it can: for the universal relation, (∃y) . xRy is true of every x, as φ!x ∨ ∼φ!x is.
- **An S does not say that the classes and relations in the proposition are given.** αDR . ≡ . α = D‘R (✱33·123) is a theorem
  with matrices for predicative α and R. Where no predicative function gives D, both sides are false.
- An N speaks of these formal systems. How a derivation in PM's notation would be carried over is argued, not proved in Lean, on
  [the other page](REDUCIBILITY_MAP.md#from-pms-notation-to-these-systems).

### When the operation meets the condition

✱38·2 is α ♀,, y = ♀y‘‘α. PM has it from the definition ✱38·03 alone, and the library proves it, with the axioms, for every ♀. So the
program that finds the labels asks for it with no condition on ♀. The refutation (`not_38_2_individuals`) takes x ♀ y = aₙ if x is bₙ, and
x ♀ y = a₀ if x is none of these. For this ♀ it is not a theorem that x ♀ y is the same for identical x.

Now let ♀ meet the condition of the chapter in the system that grants the restricted collection of matrices and no more
(`sysBuilt false`). That is, let it be a theorem of this system that x ♀ y exists, and that it is the same for identical x and for
identical y. Take the numbers 0, 1, 2, … as the letters for individuals. Then ✱38·2 is a theorem of this system for individuals and a
predicative α. Here x ♀ y is always one of the letters, so that the condition leaves three cases: it is a theorem that x ♀ y is x, or that
it is y, or that it is c, for one letter c and all x and y. In each case the class α ♀,, y is given. For the system that grants all
matrices (`sysMatrices`), with the condition taken in that system, the same holds, and there α may be any function. Lean has checked both,
and the proofs are not in this release.

All this is for individuals. Let x be a class instead, and x ♀ y one individual c, whatever x and y are. This ♀ meets the condition, and
still ✱38·2 is [not a theorem](#where-a-class-or-a-function-stands-for-an-individual) of the system with the restricted collection: the
refutation `fails_38_2_class` is for this ♀, and that system is within its bound (`individualsOnly_built`).

So every label N of ✱38·2 on this page, all of them for individuals, is for a ♀ without the condition, and the counts, the 244 at the top
among them, take it so.

## The structures

- **(f), `Entries`** (`PM/WithoutRed/Entries.lean`, `Absent.lean`). The individuals are the numbers, and every function of them
  is predicative. A predicative function of such functions takes its value, at each of them, from finitely many of the values of
  that function. That α is identical with a given class depends on all the values of α. So no predicative function gives the
  relation D, though every class and every relation between individuals is given by one, and ✱33·13 is false.
- **(x), `Limit`** (`PM/WithoutRed/Limit.lean`). The individuals are c, a₀, a₁, a₂, … and b₀, b₁, b₂, …. A predicative function
  of an individual has at every aₙ, from some n on, the value that it has at c, and a predicative function of two individuals
  has this property in both at once. Matrices have the property if the functions in them do (`Limit.written_near`). The relation
  of each aₙ to its bₙ is predicative: near c and a given bₖ it is false, since no aₙ with n > k has it to bₖ. Its domain
  consists of the aₙ. A predicative function that is true of every aₙ is true of c, which is not in the domain (`Limit.no_dom`).
  The quantifier has lost the property.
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
- **(o), `Tagged`** (`PM/WithoutRed/Tagged.lean`), for ✱38·3. There is one individual. A function of one argument has a number besides its
  values, so that many functions have the same values. A predicative function of arguments of order 2 at most keeps its value, from some n
  on, when the numbers from n on of functions of order 2 are exchanged among themselves. Quantifiers over things of order 2 at most do not
  destroy this (`Tagged.firm`). Let α consist of the x that are true of just the y with one certain even number, x ♀ y being û(x!y). Then V
  is a member of α ♀,, y if the number of y is even, and not if it is odd, so that no predicative function gives α♀,, (`Tagged.no_rel`).
- **For letters for any function**, and with nothing granted: [the structures of the other map](REDUCIBILITY_MAP.md#the-structures).

## Counts

<!-- begin counts -->
| Letters stand for | Granted as predicative | N | S | – |
|---|---|---|---|---|
| a predicative function | nothing | 395 | 14 | 62 |
| a predicative function | 1, matrices | 244 | 113 | 114 |
| a predicative function | 2, first-order functions of individuals | 202 | 114 | 155 |
| a predicative function | 3, what the argument presupposes | 14 | 454 | 3 |
| any function | nothing | 403 | 11 | 57 |
| any function | 1, matrices | 264 | 70 | 137 |
| any function | 3, what the argument presupposes | 129 | 246 | 96 |

By chapter, for predicative letters, on each of the three readings:

| Chapter | Proofs that use the axioms | 1: N | 1: S | 1: – | 2: N | 2: S | 2: – | 3: N | 3: S | 3: – |
|---|---|---|---|---|---|---|---|---|---|---|
| ✱30 | 22 | 0 | 22 | 0 | 0 | 22 | 0 | 0 | 22 | 0 |
| ✱31 | 25 | 12 | 11 | 2 | 12 | 11 | 2 | 0 | 25 | 0 |
| ✱32 | 38 | 28 | 0 | 10 | 28 | 0 | 10 | 0 | 38 | 0 |
| ✱33 | 69 | 56 | 6 | 7 | 56 | 6 | 7 | 0 | 69 | 0 |
| ✱34 | 53 | 32 | 2 | 19 | 22 | 2 | 29 | 0 | 53 | 0 |
| ✱35 | 97 | 21 | 53 | 23 | 18 | 53 | 26 | 0 | 97 | 0 |
| ✱36 | 23 | 4 | 16 | 3 | 4 | 16 | 3 | 0 | 23 | 0 |
| ✱37 | 131 | 78 | 3 | 50 | 50 | 3 | 78 | 6 | 125 | 0 |
| ✱38 | 13 | 13 | 0 | 0 | 12 | 1 | 0 | 8 | 2 | 3 |
| all | 471 | 244 | 113 | 114 | 202 | 114 | 155 | 14 | 454 | 3 |
<!-- end counts -->

- **For predicative letters, all of ✱30, most of ✱36 and much of ✱35 hold with matrices.** ✱30 is on descriptions; ✱35 and ✱36 are on
  relations with limited domains, and what x(α ↿ R)y says, x ∈ α . xRy (✱35·1), can be written without an apparent variable if α and R are
  given by predicative functions. The definitions of ✱31 to ✱34 and ✱37 bring in functions that cannot in general. The table records
  thirteen failures with matrices in ✱38, where x♀ is defined by an identity (✱38·01). In twelve of them ♀ meets the condition of the
  chapter. For ✱38·2 it does not, and [what holds with the condition](#when-the-operation-meets-the-condition) is said above.
- **By which structure they fail.** Those that fail with matrices alone for predicative letters do so in one of three structures, 185 of
  them by (f), 42 by (x) and 17 by (e). They are tried in the order (e) if there is a refutation by hand, (f), (x), so a proposition counted
  under one may fail by another too, as ✱37·71 and ✱37·711, which are counted under (e), do by (f). The 185 and the 17 fail on the second
  reading as well: the 202 of the table at the top. The 17 are the 14 of the third reading, and ✱38·22, ✱38·23 and ✱38·3 for x ♀ y = y.
- **Any function.** 93 propositions that fail with matrices alone are then theorems for every function if apparent variables are
  granted too. Others still fail (N in the last row of the first table), since a letter for any function brings back what the
  other map found for classes. 100 of the 129 fail also where one of the letters is x = a, where no more is granted than
  matrices and apparent variables for individuals (`FirstOrderOnly`).

## No result recorded

Where a cell has no result, that may be because the programs are limited, or because none of the structures decides the proposition. The
data do not say which.

<details>
<summary>The cells without a result, by what is granted and what the letters stand for</summary>

<!-- begin unrecorded -->
| Letters stand for | Granted as predicative | No result recorded |
|---|---|---|
| a predicative function | nothing | ✱30·19·37·501·51·52, ✱32·182·2·25·251, ✱33·123·124·125·18·181·182·32·33·34·6, ✱34·23·302·4·41·42·5·51·54·55·6·73·8·81, ✱35·431·432·461·462·471·472·473·474·48·68·881·895, ✱36·22·24·241·26·35, ✱37·24·262·27·321·322·323·352·355·5·708·709·76·761 |
| a predicative function | 1, matrices | ✱31·51·52, ✱32·182·2·201·22·221·24·241·25·251·42, ✱33·18·181·182·51·6·61·62, ✱34·23·302·351·361·4·41·42·5·51·52·54·55·6·62·73·8·81·84·841, ✱35·26·471·472·473·474·48·481·62·65·68·71·881·882·891·892·895·92·93·931·932·94·941·942, ✱36·22·26·35, ✱37·103·12·24·262·263·27·271·321·322·323·35·352·353·355·39·431·44·441·45·451·47·5·6·601·61·63·64·65·66·67·68·69·7·701·702·703·706·707·708·709·72·721·73·731·74·75·77·771·79·791 |
| a predicative function | 2, first-order functions of individuals | ✱31·51·52, ✱32·182·2·201·22·221·24·241·25·251·42, ✱33·18·181·182·51·6·61·62, ✱34·1·21·23·24·25·26·27·28·29·302·34·35·351·361·4·41·42·5·51·52·54·55·6·62·73·8·81·84·841, ✱35·22·23·26·354·471·472·473·474·48·481·62·65·68·71·881·882·891·892·895·92·93·931·932·94·941·942, ✱36·22·26·35, ✱37·1·103·105·106·12·13·17·171·2·201·202·21·211·212·22·221·222·24·262·263·264·27·271·31·311·321·322·323·33·35·352·353·355·39·412·413·42·421·43·431·44·441·45·451·47·5·6·601·61·62·63·64·65·66·67·68·69·7·701·702·703·706·707·708·709·72·721·73·731·74·75·77·771·79·791·8·81·82 |
| a predicative function | 3, what the argument presupposes | ✱38·22·23·3 |
| any function | nothing | ✱30·37·51·52, ✱32·182·2·25·251, ✱33·123·124·125·18·181·182·32·33·34·6, ✱34·23·302·4·41·42·5·51·54·55·6·73·8·81, ✱35·431·432·461·462·471·472·473·474·68·895, ✱36·22·24·241·26·35, ✱37·262·27·321·322·323·352·355·5·708·709·76·761 |
| any function | 1, matrices | ✱30·41·42, ✱31·23·41·51·52, ✱32·182·2·201·22·221·24·241·25·251·42, ✱33·123·124·125·18·181·182·32·33·34·51·6·61·62, ✱34·23·302·32·351·361·4·41·42·5·51·52·54·55·6·62·73·8·81·84·841, ✱35·15·18·26·413·432·453·454·471·472·473·474·48·481·641·642·643·644·68·7·71·832·881·882·89·891·892·895·93·931·932·94·941·942, ✱36·2·201·202·203·21·22·26·31·32·35·4, ✱37·103·12·24·262·263·27·271·321·322·323·35·352·353·355·39·431·44·441·45·451·47·5·6·601·61·64·67·68·69·7·701·702·703·706·707·708·709·72·721·73·77·771·79·791 |
| any function | 3, what the argument presupposes | ✱30·41·42, ✱32·1·101·132·133·2·201·21·211·22·221·23·231·24·241·25·251·3·31·32·33·34·35, ✱33·431·432·6·61·62, ✱34·12·42·62, ✱35·15·18·26·413·432·68·7·895, ✱36·2·201·202·203·26·4, ✱37·103·12·131·14·212·222·23·231·24·3·301·302·31·311·34·341·352·355·37·38·462·47·5·6·601·64·67·68·7·701·702·703·704·705·706·707·708·709·72·721·73·78·781·79·791, ✱38·2·22·23·3·31 |
<!-- end unrecorded -->

</details>

- **On the first reading** the programs decided the proposition by none of the structures within the limit, or it has a letter that they
  do not treat, such as one for a function whose values are classes. For the second this table records only what follows from the results
  for the first, and the separate result for ✱38·2.
- **On the third, for predicative letters**, there is none for ✱38·22, ✱38·23 and ✱38·3 ([above](#the-14-that-fail-on-the-third-reading)). 17
  propositions of ✱37 for which the programs reached no proof, and ✱38·2 and ✱38·31, were proved by hand (`PM/WithoutRed/Given.lean`).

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
  letters are given a few values to try: the relation of aₙ to bₙ, the class with one member, the universal class and the like.
- **When a search fails**, the reason may be that it reached its limit, that it met a function that is not on the list granted, or that it
  does not treat a letter or a step. The data do not record which.
- **By hand** are the proofs of ✱35·89, ✱37·76 and ✱37·761 with matrices, that of ✱38·2 on the second reading, those of ✱37·14 and of
  `PM/WithoutRed/Given.lean` on the third, the refutations of ✱34·35, ✱37·43, ✱38·2 and ✱38·31 with matrices, and all those by (e) and (o)
  (`PM/WithoutRed/Selected.lean`, `Domain.lean`, `EveryReading.lean`, `Tagged.lean`). The program puts the library's statement of the
  proposition to each, and the kernel checks the result.

A label carries over: what is proved with less granted holds with more, and what is proved for any function holds for a
predicative one; for N it is the other way about.

## The propositions

The table has the propositions of ✱30 to ✱38 whose proofs in this library use the axioms. The first three columns are the three readings, for
predicative letters.

- (f), (x) and (e): the bound and the structure by which the proposition fails;
- (i): a proof for individuals only;
- (p): in that proof formulas with apparent variables for functions too are admitted to comprehension;
- (k): for another kind of argument it fails;
- in the row of ✱38·2 every N is for a ♀ [without the condition of the chapter](#when-the-operation-meets-the-condition);
- –: no result recorded.

<details>
<summary>The 471 propositions, with their labels in the seven cases</summary>

<!-- begin propositions -->
| Proposition | 1, matrices | 2, first-order for individuals | 3, presupposed | Any function, 1 | Any function, 3 | Predicative, nothing granted | Any function, nothing granted |
|---|---|---|---|---|---|---|---|
| ✱30·12 | S | S | S | S | S | S | S |
| ✱30·13 | S | S | S | N | N | S | N |
| ✱30·14 | S | S | S | S | S | S | S |
| ✱30·141 | S | S | S | N | N | S | N |
| ✱30·142 | S | S | S | N | N | S | N |
| ✱30·19 | S | S | S | N | N | – | N |
| ✱30·21 | S (i) | S (i) | S | S (i) | S | N | N |
| ✱30·22 | S | S | S | S | S | S | S |
| ✱30·3 | S | S | S | S | S | N | N |
| ✱30·31 | S (i) | S (i) | S | S (i) | S | N | N |
| ✱30·32 | S | S | S | S | S | S | S |
| ✱30·33 | S | S | S | N | N | N | N |
| ✱30·341 | S | S | S | S | S | S | S |
| ✱30·35 | S | S | S | S | S | N | N |
| ✱30·36 | S | S | S | S | S | N | N |
| ✱30·37 | S (i) | S (i) | S | S (i) | S | – | – |
| ✱30·4 | S | S | S | S | S | S | S |
| ✱30·41 | S (i) | S (i) | S | – | – | N | N |
| ✱30·42 | S (i) | S (i) | S | – | – | N | N |
| ✱30·501 | S (i) | S (i) | S | S (i) | S | – | N |
| ✱30·51 | S (i) | S (i) | S | S (i) | S | – | – |
| ✱30·52 | S (i) | S (i) | S | S (i) | S | – | – |
| ✱31·1 | N (f) | N (f) | S | N | N | N | N |
| ✱31·101 | S | S | S | S | S | S | S |
| ✱31·11 | S | S | S | S | S | N | N |
| ✱31·111 | N (f) | N (f) | S | N | N | N | N |
| ✱31·12 | N (f) | N (f) | S | N | N | N | N |
| ✱31·13 | N (f) | N (f) | S | N | N | N | N |
| ✱31·131 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱31·132 | N (f) | N (f) | S | N | N | N | N |
| ✱31·14 | N (f) | N (f) | S | N | N | N | N |
| ✱31·15 | N (f) | N (f) | S | N | N | N | N |
| ✱31·16 | N (f) | N (f) | S | N | N | N | N |
| ✱31·17 | S | S | S | S | S | N | N |
| ✱31·18 | S | S | S | S | S | N | N |
| ✱31·21 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱31·22 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱31·23 | S | S | S | – | S | N | N |
| ✱31·24 | S | S | S | N | N | N | N |
| ✱31·32 | S | S | S | N | N | N | N |
| ✱31·33 | N (f) | N (f) | S | N | N | N | N |
| ✱31·34 | S (i) | S (i) | S | N | N | N | N |
| ✱31·4 | S | S | S | S | S | N | N |
| ✱31·41 | S (i) | S (i) | S | – | S | N | N |
| ✱31·5 | S | S | S | S | S | N | N |
| ✱31·51 | – | – | S | – | S | N | N |
| ✱31·52 | – | – | S | – | S | N | N |
| ✱32·1 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱32·101 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱32·11 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·111 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·12 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·121 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·13 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·131 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·132 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱32·133 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱32·14 | N (f) | N (f) | S | N | N | N | N |
| ✱32·15 | N (f) | N (f) | S | N | N | N | N |
| ✱32·16 | N (f) | N (f) | S | N | N | N | N |
| ✱32·18 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·181 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·182 | – | – | S | – | S | – | – |
| ✱32·19 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·2 | – | – | S (p) | – | – | – | – |
| ✱32·201 | – | – | S (p) | – | – | N | N |
| ✱32·21 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·211 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·22 | – | – | S (p) | – | – | N | N |
| ✱32·221 | – | – | S (p) | – | – | N | N |
| ✱32·23 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·231 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·24 | – | – | S (p) | – | – | N | N |
| ✱32·241 | – | – | S (p) | – | – | N | N |
| ✱32·25 | – | – | S (p) | – | – | – | – |
| ✱32·251 | – | – | S (p) | – | – | – | – |
| ✱32·3 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·31 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·32 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·33 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·34 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·35 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱32·4 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·41 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱32·42 | – | – | S | – | S | N | N |
| ✱33·1 | N (f) | N (f) | S | N | N | N | N |
| ✱33·101 | N (f) | N (f) | S | N | N | N | N |
| ✱33·102 | N (f) | N (f) | S | N | N | N | N |
| ✱33·103 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·11 | N (f) | N (f) | S | N | N | N | N |
| ✱33·111 | N (f) | N (f) | S | N | N | N | N |
| ✱33·112 | N (f) | N (f) | S | N | N | N | N |
| ✱33·12 | N (f) | N (f) | S | N | N | N | N |
| ✱33·121 | N (f) | N (f) | S | N | N | N | N |
| ✱33·122 | N (f) | N (f) | S | N | N | N | N |
| ✱33·123 | S (i) | S (i) | S | – | S | – | – |
| ✱33·124 | S (i) | S (i) | S | – | S | – | – |
| ✱33·125 | S (i) | S (i) | S | – | S | – | – |
| ✱33·13 | N (f) | N (f) | S (k) | N (f) | S | N | N |
| ✱33·131 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·132 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·14 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·15 | N (f) | N (f) | S | N | N | N | N |
| ✱33·151 | N (f) | N (f) | S | N | N | N | N |
| ✱33·152 | N (f) | N (f) | S | N | N | N | N |
| ✱33·16 | N (f) | N (f) | S | N | N | N | N |
| ✱33·161 | N (f) | N (f) | S | N | N | N | N |
| ✱33·17 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·18 | – | – | S | – | S | – | – |
| ✱33·181 | – | – | S | – | S | – | – |
| ✱33·182 | – | – | S | – | S | – | – |
| ✱33·2 | N (f) | N (f) | S | N | N | N | N |
| ✱33·21 | N (f) | N (f) | S | N | N | N | N |
| ✱33·22 | N (f) | N (f) | S | N | N | N | N |
| ✱33·24 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·241 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·25 | N (f) | N (f) | S | N | N | N | N |
| ✱33·251 | N (f) | N (f) | S | N | N | N | N |
| ✱33·252 | N (f) | N (f) | S | N | N | N | N |
| ✱33·26 | N (f) | N (f) | S | N | N | N | N |
| ✱33·261 | N (f) | N (f) | S | N | N | N | N |
| ✱33·262 | N (f) | N (f) | S | N | N | N | N |
| ✱33·263 | N (f) | N (f) | S | N | N | N | N |
| ✱33·264 | N (f) | N (f) | S | N | N | N | N |
| ✱33·265 | N (f) | N (f) | S | N | N | N | N |
| ✱33·27 | N (f) | N (f) | S | N | N | N | N |
| ✱33·271 | N (f) | N (f) | S | N | N | N | N |
| ✱33·272 | N (f) | N (f) | S | N | N | N | N |
| ✱33·28 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·29 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·3 | N (f) | N (f) | S | N | N | N | N |
| ✱33·31 | N (f) | N (f) | S | N | N | N | N |
| ✱33·32 | S (i) | S (i) | S | – | S | – | – |
| ✱33·33 | S (i) | S (i) | S | – | S | – | – |
| ✱33·34 | S (i) | S (i) | S | – | S | – | – |
| ✱33·35 | N (f) | N (f) | S | N | N | N | N |
| ✱33·351 | N (f) | N (f) | S | N | N | N | N |
| ✱33·352 | N (f) | N (f) | S | N | N | N | N |
| ✱33·4 | N (f) | N (f) | S | N | N | N | N |
| ✱33·41 | N (f) | N (f) | S | N | N | N | N |
| ✱33·42 | N (f) | N (f) | S | N | N | N | N |
| ✱33·43 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·431 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱33·432 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱33·44 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·45 | N (f) | N (f) | S | N | N | N | N |
| ✱33·46 | N (f) | N (f) | S | N | N | N | N |
| ✱33·47 | N (f) | N (f) | S | N | N | N | N |
| ✱33·48 | N (f) | N (f) | S | N | N | N | N |
| ✱33·5 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱33·51 | – | – | S | – | S | N | N |
| ✱33·6 | – | – | S (p) | – | – | – | – |
| ✱33·61 | – | – | S (p) | – | – | N | N |
| ✱33·62 | – | – | S (p) | – | – | N | N |
| ✱34·1 | N (x) | – | S | N (x) | S | N | N |
| ✱34·11 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·12 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱34·2 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·202 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·203 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·21 | N (x) | – | S | N (x) | S | N | N |
| ✱34·23 | – | – | S | – | S | – | – |
| ✱34·24 | N (x) | – | S | N (x) | S | N | N |
| ✱34·25 | N (x) | – | S | N (x) | S | N | N |
| ✱34·26 | N (x) | – | S | N (x) | S | N | N |
| ✱34·27 | N (x) | – | S | N (x) | S | N | N |
| ✱34·28 | N (x) | – | S | N (x) | S | N | N |
| ✱34·29 | N (x) | – | S | N (x) | S | N | N |
| ✱34·3 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·301 | N (f) | N (f) | S | N | N | N | N |
| ✱34·302 | – | – | S | – | S | – | – |
| ✱34·31 | S | S | S | S | S | S | S |
| ✱34·32 | S (i) | S (i) | S | – | S | N | N |
| ✱34·33 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·34 | N (x) | – | S | N (x) | S | N | N |
| ✱34·35 | N (x) | – | S | N (x) | S | N | N |
| ✱34·351 | – | – | S | – | S | N | N |
| ✱34·36 | N (f) | N (f) | S | N | N | N | N |
| ✱34·361 | – | – | S | – | S | N | N |
| ✱34·37 | N (f) | N (f) | S | N | N | N | N |
| ✱34·38 | N (f) | N (f) | S | N | N | N | N |
| ✱34·4 | – | – | S | – | S | – | – |
| ✱34·41 | – | – | S | – | S | – | – |
| ✱34·42 | – | – | S | – | – | – | – |
| ✱34·5 | – | – | S | – | S | – | – |
| ✱34·51 | – | – | S | – | S | – | – |
| ✱34·52 | – | – | S | – | S | N | N |
| ✱34·53 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·531 | N (f) | N (f) | S | N | N | N | N |
| ✱34·54 | – | – | S | – | S | – | – |
| ✱34·55 | – | – | S | – | S | – | – |
| ✱34·56 | N (f) | N (f) | S | N | N | N | N |
| ✱34·6 | – | – | S | – | S | – | – |
| ✱34·62 | – | – | S | – | – | N | N |
| ✱34·63 | N (f) | N (f) | S | N | N | N | N |
| ✱34·7 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·701 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·702 | N (f) | N (f) | S | N | N | N | N |
| ✱34·703 | N (f) | N (f) | S | N | N | N | N |
| ✱34·73 | – | – | S | – | S | – | – |
| ✱34·8 | – | – | S | – | S | – | – |
| ✱34·81 | – | – | S | – | S | – | – |
| ✱34·82 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·83 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱34·84 | – | – | S | – | S | N | N |
| ✱34·841 | – | – | S | – | S | N | N |
| ✱34·85 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱35·1 | S | S | S | S | S | N | N |
| ✱35·101 | S | S | S | S | S | N | N |
| ✱35·102 | S | S | S | S | S | N | N |
| ✱35·103 | S | S | S | S | S | N | N |
| ✱35·11 | S | S | S | S | S | N | N |
| ✱35·12 | S | S | S | S | S | N | N |
| ✱35·13 | S | S | S | S | S | N | N |
| ✱35·14 | S | S | S | S | S | N | N |
| ✱35·15 | S | S | S | – | – | N | N |
| ✱35·16 | S | S | S | S | S | N | N |
| ✱35·17 | S | S | S | S | S | N | N |
| ✱35·18 | S | S | S | – | – | N | N |
| ✱35·21 | S | S | S | S | S | N | N |
| ✱35·22 | N (x) | – | S | N (x) | S | N | N |
| ✱35·23 | N (x) | – | S | N (x) | S | N | N |
| ✱35·26 | – | – | S | – | – | N | N |
| ✱35·31 | S | S | S | S | S | N | N |
| ✱35·32 | S | S | S | S | S | N | N |
| ✱35·33 | S | S | S | S | S | N | N |
| ✱35·34 | S | S | S | S | S | N | N |
| ✱35·35 | N (f) | N (f) | S | N | N | N | N |
| ✱35·351 | N (f) | N (f) | S | N | N | N | N |
| ✱35·352 | N (f) | N (f) | S | N | N | N | N |
| ✱35·354 | N (x) | – | S | N (x) | S | N | N |
| ✱35·41 | S | S | S | S | S | N | N |
| ✱35·412 | S | S | S | S | S | N | N |
| ✱35·413 | S | S | S | – | – | N | N |
| ✱35·42 | S | S | S | S | S | N | N |
| ✱35·421 | S | S | S | S | S | N | N |
| ✱35·422 | S | S | S | S | S | N | N |
| ✱35·43 | S | S | S | S | S | N | N |
| ✱35·431 | S | S | S | S | S | – | – |
| ✱35·432 | S | S | S | – | – | – | – |
| ✱35·44 | S | S | S | S | S | S | S |
| ✱35·441 | S | S | S | S | S | S | S |
| ✱35·442 | S | S | S | S | S | S | S |
| ✱35·451 | S (i) | S (i) | S | S (i) | S | N | N |
| ✱35·452 | S (i) | S (i) | S | S (i) | S | N | N |
| ✱35·453 | S (i) | S (i) | S | – | S | N | N |
| ✱35·454 | S (i) | S (i) | S | – | S | N | N |
| ✱35·46 | S | S | S | S | S | N | N |
| ✱35·461 | S | S | S | S | S | – | – |
| ✱35·462 | S | S | S | S | S | – | – |
| ✱35·471 | – | – | S | – | S | – | – |
| ✱35·472 | – | – | S | – | S | – | – |
| ✱35·473 | – | – | S | – | S | – | – |
| ✱35·474 | – | – | S | – | S | – | – |
| ✱35·48 | – | – | S | – | S | – | N |
| ✱35·481 | – | – | S | – | S | N | N |
| ✱35·51 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱35·52 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱35·53 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱35·61 | N (f) | N (f) | S | N | N | N | N |
| ✱35·62 | – | – | S | N | N | N | N |
| ✱35·63 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱35·64 | N (f) | N (f) | S | N | N | N | N |
| ✱35·641 | S (i) | S (i) | S | – | S | N | N |
| ✱35·642 | S (i) | S (i) | S | – | S | N | N |
| ✱35·643 | S (i) | S (i) | S | – | S | N | N |
| ✱35·644 | S (i) | S (i) | S | – | S | N | N |
| ✱35·65 | – | – | S | N | N | N | N |
| ✱35·66 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱35·671 | N (f) | N (f) | S | N | N | N | N |
| ✱35·672 | N (f) | N (f) | S | N | N | N | N |
| ✱35·68 | – | – | S | – | – | – | – |
| ✱35·7 | S (i) | S (i) | S | – | – | N | N |
| ✱35·71 | – | – | S | – | S | N | N |
| ✱35·75 | S (i) | S (i) | S | S (i) | S | N | N |
| ✱35·76 | S | S | S | N | N | N | N |
| ✱35·81 | S | S | S | S | S | N | N |
| ✱35·812 | S | S | S | S | S | N | N |
| ✱35·82 | S | S | S | S | S | N | N |
| ✱35·822 | S | S | S | S | S | N | N |
| ✱35·83 | N (f) | N (f) | S | N | N | N | N |
| ✱35·831 | S | S | S | S | S | N | N |
| ✱35·832 | S | S | S | – | S | N | N |
| ✱35·834 | S | S | S | S | S | N | N |
| ✱35·84 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱35·85 | N (f) | N (f) | S | N | N | N | N |
| ✱35·86 | N (f) | N (f) | S | N | N | N | N |
| ✱35·87 | S | S | S | S | S | N | N |
| ✱35·88 | S | S | S | N | N | N | N |
| ✱35·881 | – | – | S | – | S | – | N |
| ✱35·882 | – | – | S | – | S | N | N |
| ✱35·89 | S | S | S | – | S | N | N |
| ✱35·891 | – | – | S | – | S | N | N |
| ✱35·892 | – | – | S | – | S | N | N |
| ✱35·895 | – | – | S | – | – | – | – |
| ✱35·9 | N (f) | N (f) | S | N | N | N | N |
| ✱35·91 | N (f) | N (f) | S | N | N | N | N |
| ✱35·92 | – | – | S | N | N | N | N |
| ✱35·93 | – | – | S | – | S | N | N |
| ✱35·931 | – | – | S | – | S | N | N |
| ✱35·932 | – | – | S | – | S | N | N |
| ✱35·94 | – | – | S | – | S | N | N |
| ✱35·941 | – | – | S | – | S | N | N |
| ✱35·942 | – | – | S | – | S | N | N |
| ✱36·11 | S | S | S | S | S | N | N |
| ✱36·13 | S | S | S | S | S | N | N |
| ✱36·2 | S | S | S | – | – | N | N |
| ✱36·201 | S | S | S | – | – | N | N |
| ✱36·202 | S | S | S | – | – | N | N |
| ✱36·203 | S | S | S | – | – | N | N |
| ✱36·21 | S | S | S | – | S | N | N |
| ✱36·22 | – | – | S | – | S | – | – |
| ✱36·23 | S | S | S | S | S | N | N |
| ✱36·24 | S | S | S | S | S | – | – |
| ✱36·241 | S | S | S | S | S | – | – |
| ✱36·25 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱36·26 | – | – | S | – | – | – | – |
| ✱36·27 | S (i) | S (i) | S | S (i) | S | N | N |
| ✱36·28 | S | S | S | N | N | N | N |
| ✱36·29 | S | S | S | S | S | N | N |
| ✱36·3 | N (f) | N (f) | S | N | N | N | N |
| ✱36·31 | S (i) | S (i) | S | – | S | N | N |
| ✱36·32 | S (i) | S (i) | S | – | S | N | N |
| ✱36·33 | N (f) | N (f) | S | N | N | N | N |
| ✱36·34 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱36·35 | – | – | S | – | S | – | – |
| ✱36·4 | S (i) | S (i) | S | – | – | N | N |
| ✱37·1 | N (x) | – | S | N (x) | S | N | N |
| ✱37·101 | N (f) | N (f) | S | N | N | N | N |
| ✱37·102 | N (f) | N (f) | S | N | N | N | N |
| ✱37·103 | – | – | S (p) | – | – | N | N |
| ✱37·105 | N (x) | – | S | N (x) | S | N | N |
| ✱37·106 | N (x) | – | S | N (x) | S | N | N |
| ✱37·11 | N (f) | N (f) | S | N | N | N | N |
| ✱37·111 | N (f) | N (f) | S | N | N | N | N |
| ✱37·12 | – | – | S (p) | – | – | N | N |
| ✱37·13 | N (x) | – | S | N (x) | S | N | N |
| ✱37·131 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱37·14 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱37·15 | N (f) | N (f) | S | N | N | N | N |
| ✱37·16 | N (f) | N (f) | S | N | N | N | N |
| ✱37·17 | N (x) | – | S | N (x) | S | N | N |
| ✱37·171 | N (x) | – | S | N (x) | S | N | N |
| ✱37·18 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·181 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·2 | N (x) | – | S | N (x) | S | N | N |
| ✱37·201 | N (x) | – | S | N (x) | S | N | N |
| ✱37·202 | N (x) | – | S | N (x) | S | N | N |
| ✱37·21 | N (x) | – | S | N (x) | S | N | N |
| ✱37·211 | N (x) | – | S | N (x) | S | N | N |
| ✱37·212 | N (x) | – | S | N (x) | – | N | N |
| ✱37·22 | N (x) | – | S | N (x) | S | N | N |
| ✱37·221 | N (x) | – | S | N (x) | S | N | N |
| ✱37·222 | N (x) | – | S | N (x) | – | N | N |
| ✱37·23 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·231 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·24 | – | – | S (p) | – | – | – | N |
| ✱37·25 | N (f) | N (f) | S | N | N | N | N |
| ✱37·26 | N (f) | N (f) | S | N | N | N | N |
| ✱37·261 | N (f) | N (f) | S | N | N | N | N |
| ✱37·262 | – | – | S | – | S | – | – |
| ✱37·263 | – | – | S | – | S | N | N |
| ✱37·264 | N (x) | – | S | N (x) | S | N | N |
| ✱37·265 | N (f) | N (f) | S | N | N | N | N |
| ✱37·27 | – | – | S | – | S | – | – |
| ✱37·271 | – | – | S | – | S | N | N |
| ✱37·28 | N (f) | N (f) | S | N | N | N | N |
| ✱37·29 | S | S | S | S | S | N | N |
| ✱37·3 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·301 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·302 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·31 | N (x) | – | S (p) | N (x) | – | N | N |
| ✱37·311 | N (x) | – | S (p) | N (x) | – | N | N |
| ✱37·32 | N (f) | N (f) | S | N | N | N | N |
| ✱37·321 | – | – | S | – | S | – | – |
| ✱37·322 | – | – | S | – | S | – | – |
| ✱37·323 | – | – | S | – | S | – | – |
| ✱37·33 | N (x) | – | S | N (x) | S | N | N |
| ✱37·34 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱37·341 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱37·35 | – | – | S | – | S | N | N |
| ✱37·351 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱37·352 | – | – | S (p) | – | – | – | – |
| ✱37·353 | – | – | S | – | S | N | N |
| ✱37·354 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱37·355 | – | – | S (p) | – | – | – | – |
| ✱37·36 | N (f) | N (f) | S | N | N | N | N |
| ✱37·37 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱37·38 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·39 | – | – | S | – | S | N | N |
| ✱37·4 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·401 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·402 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·41 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·411 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·412 | N (x) | – | S | N (x) | S | N | N |
| ✱37·413 | N (x) | – | S | N (x) | S | N | N |
| ✱37·42 | N (x) | – | S | N (x) | S | N | N |
| ✱37·421 | N (x) | – | S | N (x) | S | N | N |
| ✱37·43 | N (x) | – | S | N (x) | S | N | N |
| ✱37·431 | – | – | S | – | S | N | N |
| ✱37·44 | – | – | S | – | S | N | N |
| ✱37·441 | – | – | S | – | S | N | N |
| ✱37·45 | – | – | S | – | S | N | N |
| ✱37·451 | – | – | S | – | S | N | N |
| ✱37·46 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·461 | N (f) | N (f) | S | N (f) | S | N | N |
| ✱37·462 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·47 | – | – | S (p) | – | – | N | N |
| ✱37·5 | – | – | S (p) | – | – | – | – |
| ✱37·501 | N (f) | N (f) | S | N | N | N | N |
| ✱37·502 | N (f) | N (f) | S | N | N | N | N |
| ✱37·51 | N (f) | N (f) | S | N | N | N | N |
| ✱37·52 | N (f) | N (f) | S | N | N | N | N |
| ✱37·6 | – | – | S | – | – | N | N |
| ✱37·601 | – | – | S | – | – | N | N |
| ✱37·61 | – | – | S | – | S | N | N |
| ✱37·62 | N (x) | – | S | N (x) | S | N | N |
| ✱37·63 | – | – | S | N | N | N | N |
| ✱37·64 | – | – | S | – | – | N | N |
| ✱37·65 | – | – | S | N | N | N | N |
| ✱37·66 | – | – | S | N | N | N | N |
| ✱37·67 | – | – | S | – | – | N | N |
| ✱37·68 | – | – | S | – | – | N | N |
| ✱37·69 | – | – | S | – | S | N | N |
| ✱37·7 | – | – | S | – | – | N | N |
| ✱37·701 | – | – | S | – | – | N | N |
| ✱37·702 | – | – | S | – | – | N | N |
| ✱37·703 | – | – | S | – | – | N | N |
| ✱37·704 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱37·705 | N (f) | N (f) | S | N (f) | – | N | N |
| ✱37·706 | – | – | S | – | – | N | N |
| ✱37·707 | – | – | S | – | – | N | N |
| ✱37·708 | – | – | S | – | – | – | – |
| ✱37·709 | – | – | S | – | – | – | – |
| ✱37·71 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱37·711 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱37·712 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱37·713 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱37·72 | – | – | S | – | – | N | N |
| ✱37·721 | – | – | S | – | – | N | N |
| ✱37·73 | – | – | S | – | – | N | N |
| ✱37·731 | – | – | S | N | N | N | N |
| ✱37·74 | – | – | S | N | N | N | N |
| ✱37·75 | – | – | S | N | N | N | N |
| ✱37·76 | S | S | S | S | S | – | – |
| ✱37·761 | S | S | S | S | S | – | – |
| ✱37·77 | – | – | S | – | S | N | N |
| ✱37·771 | – | – | S | – | S | N | N |
| ✱37·772 | N (f) | N (f) | S | N | N | N | N |
| ✱37·773 | N (f) | N (f) | S | N | N | N | N |
| ✱37·78 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·781 | N (f) | N (f) | S (p) | N (f) | – | N | N |
| ✱37·79 | – | – | S | – | – | N | N |
| ✱37·791 | – | – | S | – | – | N | N |
| ✱37·8 | N (x) | – | S | N (x) | S | N | N |
| ✱37·81 | N (x) | – | S | N (x) | S | N | N |
| ✱37·82 | N (x) | – | S | N (x) | S | N | N |
| ✱38·1 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱38·101 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱38·11 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱38·12 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱38·13 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱38·131 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱38·2 | N (x) | S (i) | S (k) | N (x) | – | N | N |
| ✱38·21 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱38·22 | N (e) | N (e) | – (k) | N (e) | – | N | N |
| ✱38·23 | N (e) | N (e) | – (k) | N (e) | – | N | N |
| ✱38·24 | N (e) | N (e) | N (e) | N (e) | N (e) | N | N |
| ✱38·3 | N (e) | N (e) | – (k) | N (e) | – | N | N |
| ✱38·31 | N (f) | N (f) | S (p) | N (f) | – | N | N |
<!-- end propositions -->

</details>

## Sources

The quotations of 1910 are from Project Gutenberg's transcription; the references to ✱12·1 and ✱12·11 were compared with the printed
pages 203, 214, 302 and 312. That of 1925 is given as Linsky prints it. Landini's reading, on which PM has no comprehension but the
axioms, is discussed on [the other page](REDUCIBILITY_MAP.md#what-is-granted-in-place-of-the-axioms), which also lists what was not
opened. Nothing here is claimed to be new.

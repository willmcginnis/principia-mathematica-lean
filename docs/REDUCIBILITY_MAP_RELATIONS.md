# Which propositions of ✱30 to ✱38 need the axioms of reducibility

[← back to the documentation](README.md)

PM proves ✱30 to ✱38, on descriptive functions and on relations, with the help of its two axioms of reducibility, ✱12·1 and ✱12·11. Take
both away, and grant only the functions that PM calls *predicative*. Which of the propositions are still theorems? That depends on what a
predicative function is. PM gives two accounts of it, one in the Introduction and one in ✱12, and its Preface says that the explanation of
types in ✱12 "is stricter and is that which is assumed throughout the rest of the book" (p. viii). We compare the two, and with them a reading
of our own ([the passages](#what-pm-says-and-where)). PM has the axioms, and none of this is an objection to it.

In this library 471 propositions of these numbers are proved with the axioms. For each reading there is a formal system without them. It has
the logic of ✱1 to ✱11 and PM's definitions, and in place of the axioms it grants that the formulas of a stated collection agree with
predicative functions. We ask which of the 471 are theorems of it, with individuals for PM's terms and a variable for a predicative function
in place of each letter for a class or a relation. All are decided, and Lean, a proof checker, has checked each answer: a proof, or a
structure in which all theorems of the system are true and the proposition is false.

| What a predicative function is | First count: not theorems | Theorems | [Second count](#why-there-are-two-counts): not theorems | Theorems |
|---|---|---|---|---|
| **1.** PM in ✱12: a matrix. "A function is said to be predicative when it is a matrix" (p. 172) | 336 | 135 | 297 | 174 |
| **2.** Our reconstruction from pp. 171 and 174: a matrix, but for individuals a first-order function. "Thus a predicative function of an individual is a first-order function" (p. 174) | 251 | 220 | 230 | 241 |
| **3.** PM in the Introduction: a function "which involves no totality except that of the possible values of the argument, and those that are presupposed by any one of the possible arguments" (p. 57) | 14 | 457 | none | |

So how much of these chapters rests on the axioms depends on what is taken for "predicative". In our systems 14 of the 471 propositions are
lost without them on the Introduction's account, 336 on that of ✱12, and 251 on our reconstruction. The second count grants more on the first
two readings, above all statements about classes and relations.

- **On the third reading all but 14 are theorems.** [The 14](#the-14-that-fail-on-the-third-reading) are six propositions of ✱37, among them
  ✱37·351, and eight of ✱38, among them ✱38·1. The eight are for an operation ♀ on individuals, and not for PM's own signs ∩, ∪, |.
- **On the first and the second many more fail, by either count.** One is ✱33·13, x ∈ D‘R . ≡ . (∃y) . xRy, which is a theorem on the third
  reading ([why](#the-domain-of-a-relation)).
- **The figures hang in part on [our choice](#what-is-our-choice)** of what is granted. With the two axioms added, the systems of the three
  readings have the same theorems as the axioms alone (`same_with_axioms`; a name in this type is that of a theorem, a definition or a
  file of this library).

This page has two parts. The first, down to the [table of the propositions](#the-propositions), is for readers of PM. It speaks of what holds
and what fails. The second, [Exactly what is granted](#exactly-what-is-granted), has the conditions, each of them once, beside its definition
in Lean. The systems of the three readings are its items 5, 6 and 7, and the second count is item 8.

For ✱40 to ✱81 the question is asked in [REDUCIBILITY_MAP_40_TO_81.md](REDUCIBILITY_MAP_40_TO_81.md). The Introduction's readings cover the
whole range; for ✱40 to ✱43 its data file has all three. [REDUCIBILITY_AT_THE_LOWEST_TYPES.md](REDUCIBILITY_AT_THE_LOWEST_TYPES.md) says from
what the 14 follow, with the failures of ✱40 to ✱81.

## An example

PM says that the axiom "is equivalent to the assumption that 'any combination or disjunction of predicates is equivalent to a single
predicate'" (p. 61). It takes the assertion "that x has some one of the predicates that satisfy a function f(φ!ẑ)". Let f be predicative.
Then this is (∃φ) . f!(φ!ẑ) . φ!x. It has an apparent variable φ, and an individual x presupposes no totality of functions (p. 57), so that on
none of the three readings is it itself a predicative function of x. Without the axiom it need not agree with one either (`not_12_1_some`).

Let b₀, b₁, b₂, … be distinct individuals, and let f! be true of just those functions that are true of b₀ alone, or of b₂ alone, or of b₄
alone, and so on. The assertion is then true of b₀, b₂, b₄, … and of nothing else. For the system of each reading, by the first count, there
is a structure in which its theorems are true, in which this f! is there and so are those functions, and in which a predicative function that
is true of b₀, b₂, b₄, … is true of some b with an odd number too (`Exchange.odd_of_even`). So there no predicative function agrees with the
assertion.

Put classes for the functions. The assertion then says that x is a member of a member of the class κ whose members are the class of b₀ alone,
that of b₂ alone, and so on. That is how the sum s‘κ is defined (✱40·02), and R‘‘κ in ✱37·351 is a class of the same kind.

## The 14 that fail on the third reading

The refutations of these 14 are alike. In each a second-order function of an individual agrees with no predicative function. It has an apparent
variable for functions or classes, as in (∃φ) . f!(φ!ẑ, x) or (φ) . f!(φ!ẑ, x) (p. 56). An individual presupposes no functions, and so the
Introduction does not count such a function as predicative (p. 57). Neither does ✱12 (p. 171, under (3)).

| | The function of an individual that need not agree with a predicative one |
|---|---|
| ✱37·351·354 | (∃α) . α ∈ κ . xRα, for a relation of individuals to classes, R in ·351 and S in ·354 |
| ✱37·71·711·712·713 | (∃α) . α ∈ κ . α = x̂(xRy), as a function of y; and likewise with R reversed |
| ✱38·1·101·11·12·13·131·21·24 | u = x ♀ y, as a function of u, where the value of x ♀ y is an individual c: by ✱13·01, (φ) : φ!u . ⊃ . φ!c |

✱37·712 and ✱37·713 ask only that there be some class γ with κ = R⃗‘‘γ, or κ = R⃖‘‘γ. The function in the second row is the one by which PM
finds it (✱37·65·66). In the refutation no γ will do.

- **There is a class.** In the first two rows the function says of an individual that there is a class of a certain kind. PM refers these six
  to ✱37·11, ✱37·35, ✱37·353, ✱37·65 and ✱37·66 (pp. 302, 303 and 309). For relations between individuals those five are theorems on the third
  reading. The six come from them when a class is put for a term, as by Q_∈ for Q in ✱37·351. The apparent variable is then a class, while the
  class to be formed is still one of individuals.
- **Identity.** In the third row the function is an identity of individuals. PM gives "φ!x implies φ!a with all possible values of φ" as one
  that "is not a function of the form φ!x" (p. 54). The eight fail for x ♀ y = c, one individual whatever x and y are, in a structure in which
  no predicative function is true of c alone. This says nothing of the signs that PM names for ♀, "∩, ∪, ∩̇, ⊍, |, ↿, ↾, ⥏" (p. 311), which have
  classes or relations for values. For ∩ between two predicative classes of individuals ✱38·1 is a theorem on the third reading
  (`inter_38_1`).
- **How PM's own proofs reach the axioms.** What PM prints beside these 14 does not name ✱12, but it leads there. ✱37·351 is proved from
  ✱37·35 (p. 302), and this by way of ✱37·33 and ✱37·1 from ✱20·3 (p. 296), whose demonstration cites ✱12·1 (p. 203). ✱38·1 is referred to the
  definition ✱38·01 alone (p. 312). But the step from the relation ûŷ(u = x ♀ y) to the function that defines it is ✱21·3, which cites ✱12·11
  (p. 214).
- **On the first two readings** all 14 fail as well, by the first count. By the second, ✱37·712 and ✱37·713 are theorems and the other 12 are
  not.

## The domain of a relation

By ✱33·01 D is α̂R̂[α = x̂{(∃y) . xRy}], a relation of classes to relations, and D‘R is the class that has it to R (✱30·01). With its axioms PM
proves that D‘R exists (✱33·12), and that x ∈ D‘R . ≡ . (∃y) . xRy (✱33·13). Without them, too, x ∈ D‘R implies two things: that a
predicative function of x agrees with (∃y) . xRy, so that there is the class (`dom_given_of_mem`), and that one of α and R agrees with
α = x̂{(∃y) . xRy}, so that there is the relation D (`desc_D`). For a predicative R between individuals, by the first count:

| Reading | (∃y) . xRy, as a function of x | E!D‘R (✱33·12) | ✱33·13 |
|---|---|---|---|
| 1 | need not agree with a predicative function (`not_12_1_dom`) | not a theorem | not a theorem (`not_33_13_individuals`) |
| 2 | agrees with one (`dom_onIndividuals`) | not a theorem | not a theorem (`not_33_13_functions`) |
| 3 | agrees with one (`dom_given`) | a theorem | a theorem (`more_33_13`) |

By the second count neither proposition is a theorem on the first two readings.

- **On the second reading there is each such class, and need not be the relation D** (`not_D_onIndividuals`): the identity α = x̂{(∃y) . xRy} has
  apparent variables, and is no matrix as a function of α and R. The same holds of the definitions of Cnv (✱31·01), R⃗ and R⃖ (✱32·01·02), ᗡ and
  C (✱33·02·03) and R_∈ (✱37·02). So on the first two readings E!Cnv‘P (✱31·13) is not a theorem, though for every predicative P there is a
  predicative function of x and y that agrees with yPx (`conv_given`).
- **On the first reading a product need not be given either.** R | S is x̂ẑ{(∃y) . xRy . ySz} (✱34·01), and the associative law
  (P | Q) | R = P | (Q | R) (✱34·21) is not a theorem, by either count. On the second reading it is one.

## What PM says, and where

The quotations are from the first edition (1910).

| Page | PM | Reading |
|---|---|---|
| viii | "The explanation of the hierarchy of types in the Introduction differs slightly from that given in ✱12 of the body of the work. The later explanation is stricter and is that which is assumed throughout the rest of the book" | 1, not 3 |
| 54 | Functions such as (y) . ψ(x, y) and (∃y) . ψ(x, y) "involve no variables except individuals. Such functions we will call '*first-order* functions.'" "We will denote any first-order function by 'φ!x̂'" | 2, 3 |
| 55 | "Among possible values of f!(φ!ẑ) will be φ!a (where a is constant), (x) . φ!x, (∃x) . φ!x, and so on." These are called "predicative functions of first-order functions" | 3 |
| 55 | Of f!(φ!ẑ, x): "If our function contains no first-order function as apparent variable, we shall obtain a predicative function of x if we assign a value to φ!ẑ." If it contains one, the assignment "gives us a second-order function of x" | 2, 3 |
| 56 | A function of one variable is *predicative* "when it is of the next order above that of its argument, *i.e.* of the lowest order compatible with its having that argument" | 3 |
| 56 | "A function of several arguments is predicative if there is one of its arguments such that, when the other arguments have values assigned to them, we obtain a predicative function of the one undetermined argument" | 3 |
| 57 | Functions "that have individuals as arguments and contain no functions as apparent variables. These are the *predicative* functions of individuals." The general statement follows, quoted above | 2, 3 |
| 169 | φ!x̂ is "an elementary function whose argument or arguments are individual. We will call such a function a *predicative function of an individual*. Such functions, together with those derived from them by generalization, will be called *first-order functions*" | 1 |
| 169 | "Let us give the name of *matrix* to any function, of however many variables, which does not involve any apparent variables" | 1, and the ground of the second count |
| 171 | "A second-order matrix of one variable will be called a *predicative second-order function of one variable*". Examples are φ!a, ∼φ!a and φ!a ⊃ φ!b. A function of several variables, one of them a first-order matrix and the others first-order matrices or individuals, "will be called *predicative* if it is a matrix" | 1, 2 |
| 171 | "predicative functions of individuals have already been defined as being such as are of the first order" | 2, or 1 |
| 172 | "A function is said to be *predicative* when it is a matrix" | 1 |
| 172 | "In practice, for the reasons explained on p. 169, a function of a matrix may be regarded as capable of any argument which is a function of the same order and takes arguments of the same type" | on arguments only |
| 174 | "If f is a matrix, we write the function in the form f!u; in such a case we call f a predicative function." | 1 |
| 174 | The next sentence: "Thus a predicative function of an individual is a first-order function; and for higher types of arguments, predicative functions take the place that first-order functions take in respect of individuals" | 2, or 1 |
| 174 | "a predicative function of those variables, *i.e.* to a matrix", of functions of two variables | 1 |
| 175 | "A predicative function is one which contains no apparent variables, *i.e.* is a matrix" | 1 |

**The second reading is a reconstruction.** PM states the first (pp. 172 and 175) and the third (p. 57), and not the second. The sentences of
pp. 171 and 174 on functions of individuals can be taken in two ways. If they say only that predicative functions are among the first-order
functions, they agree with the first reading: with p. 169, where predicative functions of individuals are elementary, and with the sentence that
stands before the one on p. 174. If they say that the two are the same, they give the part of the second reading that is about one individual.
The rest of it is our choice. We apply it to functions of two individuals as well, although p. 174 says "to a matrix" of functions of two
variables. And for functions of functions we keep to matrices, although "take the place" on p. 174 would then allow apparent variables there too,
as p. 56 does.

**Which reading is PM's?** The Preface puts ✱12 before the Introduction, and so the first reading before the third. How ✱12 is to be taken for
functions of individuals it does not say. The page has the figures for all three.

**P. 56 goes by order, and p. 57 by what is presupposed.** Our third system follows p. 57 and admits functions of one or two arguments. If its
restriction on apparent variables were replaced by the order restriction of p. 56, no label would change (item 31). PM also allows functions
of three arguments. An idle third argument can supply a totality the other two do not presuppose. For ✱73 we have examined [holding constant a
third argument](REDUCIBILITY_MAP_40_TO_81.md#similar-classes-the-28) of no higher order than one of the others.

**On the third, assigning κ and R leaves α apparent.** (∃α) . α ∈ κ . xRα, which ✱37·351 asks for, is a predicative function of κ, R and x
together, by the second sentence quoted from p. 56: when R and x are assigned, it is one of κ. That does not make it a predicative function of
x when κ and R are assigned. By p. 55 the assignment gives a second-order function of x.

## Why there are two counts

By p. 169 a matrix is a function "which does not involve any apparent variables". Suppose that F! and R! are matrices. For a given y, R!(x̂, y)
is then an elementary function of x, and F!(R!(x̂, y)) is a matrix in y. In our systems the argument of a function is always a letter, so that
this function cannot be written in them. What can be written is F!{x̂(xRy)}, the statement about the class of the terms that have R to y. By
✱20·01 it says that F! is true of some predicative function that agrees with R!(x̂, y). If F! is extensional, the two are equivalent, and if not,
the statement about the class "may sometimes be true when the original function is false" (p. 78).

The second count is for the systems of the first two readings with more granted, above all such statements about classes and relations of
individuals (item 8). Then 39 of the 336 are theorems, and 21 of the 251.

- **On the second reading the 21 are** ✱32·182, ✱33·18·181·182·51, ✱35·881·882, ✱37·24·27·271·355·7·701·708·709·712·713·72·721·79·791.
- **On the first the 39 are** these 21 and 18 more, which are theorems on the second by either count: ✱34·35·351·361·73·84·841, ✱35·48·481,
  ✱37·12·262·263·321·322·323·43·431·44·441.
- **It is a count for statements about classes,** not for functions as arguments. For ✱37·712 and ✱37·713 we have asked what becomes of them if
  functions of individuals may be arguments and these statements are not granted. Then neither is a theorem on the first two readings
  (item 30). For the other 37 of the 39 this has not been asked.
- **On the third reading there is none.** There F! may itself have an apparent function, and F!(R!(x̂, y)) is then a second-order function of y
  (p. 56). What would follow if the statement about the class were granted there all the same is in item 31.

## What is our choice

- **The rule.** PM states no rule that the formulas of a collection agree with predicative functions. Landini holds that it has none but the
  axioms ([the other page](REDUCIBILITY_MAP.md#what-is-granted-in-place-of-the-axioms)).
- **The collections,** where PM's words do not settle which formulas belong to them. Another choice can give other figures, and item 31 has
  examples.
- **The second reading,** as said above, and the second count.
- **♀ in ✱38.** PM's ♀ stands for its signs, "or any functional sign to be hereafter defined and satisfying the condition (x, y) . E!(x ♀ y)"
  (p. 311). In the labels S and N of ✱38, for proofs and refutations alike, x, y and x ♀ y are individuals, and ♀ meets this condition, as we read
  it, and two that PM does not print (item 29). ✱38·2 is taken with them too. An individual x ♀ y is one of the letters, so that an operation
  given by a description, as a sum would be, is not covered.

## What is not shown

- **Nothing against PM.** It has the axioms, and proves the propositions tabulated here, with the corrections of the text that
  [FIDELITY.md](FIDELITY.md) records.
- **Which of the two axioms a proposition needs.** Both are away together.
- **What is not granted is not refuted.** ✱33·13 fails where (∃y) . xRy *need* not agree with a predicative function. For some relations it
  does: for the universal relation (∃y) . xRy is true of every x, as φ!x ∨ ∼φ!x is.
- **A theorem need not say that its classes and relations are given.** αDR . ≡ . α = D‘R (✱33·123) is one on the first reading, where no
  predicative function need give D. Where none does, both sides are false.
- **The results are for individuals.** 88 of the 457 are proved for arguments of any type, and the others for individuals. PM's rule on p. 172
  raises the orders of all the variables together. To raise some and leave others changes their relative orders, as when PM takes a relation of
  individuals to classes such as Cnv‘R⃗ (✱37·71). On the third reading these five are not theorems for the arguments named. ✱33·11 and ✱34·1
  are not theorems either, if they are asserted for all types: where all is granted that p. 56 calls predicative, ✱33·11 so asserted gives
  ✱12·1 back, and ✱34·1 both axioms ([REDUCIBILITY_AT_ALL_TYPES.md](REDUCIBILITY_AT_ALL_TYPES.md)). There may be more: we have not looked
  for them.

  | | It fails where |
  |---|---|
  | ✱33·13 | R is a relation of individuals to functions φ!ẑ (`not_33_13_to_functions`) |
  | ✱38·2·22·23 | x is a class, y an individual, and x ♀ y one individual c (`fails_38_2_class_double`, `fails_38_22_class`, `fails_38_23_class`) |
  | ✱38·3 | y is a function of functions φ!ẑ, x a function of such y, and x ♀ y is û(x!y) (`fails_38_3_functions`) |

- **✱38 for PM's own signs.** The labels S and N of ✱38 are for operations on individuals. The theorem on ∩ named above is not in the table.
- **Four proofs of ✱38 ask something of the supply of letters** for individuals (item 16): that of ✱38·2 on the first reading and those of
  ✱38·22·23·3 on the third.
- **All this is about formal systems.** How a derivation in PM's notation would be carried over is argued, not proved in Lean, on
  [the other page](REDUCIBILITY_MAP.md#from-pms-notation-to-these-systems). That page asks the same of ✱12 to ✱25.

## The propositions

The table has the propositions of ✱30 to ✱38 whose proofs in this library use the axioms. In its first five columns the letters stand for
predicative functions, and "with classes" is the second count. In the next two they stand for any functions, as
[the other page](REDUCIBILITY_MAP.md#what-the-labels-assert-and-what-they-do-not) explains, and in the last two nothing is granted in place of
the axioms. N is "not a theorem", S "a theorem" and – "no result recorded". The other marks say on what a label rests:

- (f), (x) and (e): the refutation allows what item 17 names, or 18 or 19, or one of 20 to 23. In the columns "Any function, 1" and "Any
  function, 3" an N without a mark allows what 28 names.
- (i): the proof is for individuals. The 88 propositions with S and no (i) in the first column have proofs for arbitrary types. The other
  proofs by the second count and on the third reading are for individuals.
- (p) and (l): the proof asks for what item 13 names, and for what 16 names.
- (k): for another kind of argument it fails, as the table [above](#what-is-not-shown) says.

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

By chapter, N and S on the three readings, and on the first two by either count:

<!-- begin chapters -->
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
<!-- end chapters -->

## Exactly what is granted

Each condition stands here once, beside its definition in Lean, and is read off that definition clause by clause. The rest of this page, and
the headers of the Lean files, refer to it by its number or its name. A name is in the namespace `PM.WithoutRed`, and a file in
`PM/WithoutRed/`, unless another place is given.

- **System** (`Sys`, `QThm`, PM/Quant.lean). It has ✱1·1 to ✱1·6, ✱10·1, ✱10·11 and ✱10·12 for variables of every type, and PM's definitions.
  It has both ✱12·1 and ✱12·11, or neither. It may also have *comprehension*: a list of formulas ψx, for each of which it asserts (∃φ) : ψx . ≡ₓ . φx, φ
  being of a type that the list names, and a like list for two arguments.
- **Letters.** Its variables come from a *family*, which gives every type its letters and is otherwise arbitrary.
- **Types and orders** (`Ty`, `Ty.ord`, PM/Quant.lean). There are individuals, of order 0, and functions of one and of two arguments. The
  order of a predicative function is the next above the highest order of its arguments.
- **Granted.** A system *grants* ψx, as a function of x, if it has comprehension and ψx is on its list for predicative φ!; and so for two
  arguments.
- **Given** (`Rep1`, `Rep2`). ψx is *given* in a system if (∃φ) : ψx . ≡ₓ . φ!x is a theorem of it; and so for two arguments. What is granted
  is given.
- **Fixed letter.** In a function of x, or of x and y, any other letter is *fixed*. What PM calls assigning a value is putting a fixed letter.

### The formulas

- **1. Matrices** (`Written false` for one argument, `Written2 false` for two; `Written.lean`). As functions of x, whatever its type, they are
  what ∼ and ∨ build from these:
  - formulas without x and without apparent variables;
  - elementary propositions with x among their terms, x being an individual;
  - φ!x, F!(x, x), F!(x, z) and F!(z, x), for fixed letters φ! and F! for predicative functions, and a fixed letter z of any type;
  - x(z) and x(z, w), for fixed letters z and w, x being a function of any order.

  As functions of x and y they are what ∼ and ∨ build from these:
  - matrices in x alone, and matrices in y alone;
  - elementary propositions, x and y being individuals, in which for each fixed y every term is x or a fixed letter, and for each fixed x every
    term is y or a fixed letter;
  - F!(x, y) and F!(y, x), for a fixed letter F!;
  - x!y, x!(y, y), x!(y, w) and x!(w, y), for a fixed letter w, x being a predicative function; and the same with x and y exchanged.
- **2. The restricted matrices** (`Built false`, `Built2 false`; `Basic.lean`). As functions of x they are the matrices of 1 with two limits. In
  F!(x, z) and F!(z, x) the order of z is not above that of x; and in a part without x no function is applied whose order is above the next
  after that of x. As functions of x and y they are what ∼ and ∨ build from F!(x, y), F!(y, x), φ!x and ψ!y, for fixed letters F!, φ! and ψ!,
  and from matrices without x and y in which no function is applied whose order is above the next after the higher order of the two.
- **3. Formulas written out with apparent variables** (`Frm`, `Frm.Ok`, `Within`, `Within2`; `Presupposed.lean`). Such a formula has a place for
  x, or places for x and y, whatever their types. ∼, ∨ and quantifiers build it from elementary propositions and from f(t) and f(t, u), where
  f, t and u are places, apparent variables or fixed letters. It keeps to three conditions:
  - what is applied is of an order not above the next after that of x, or the higher of those of x and y;
  - what is applied to a place or to an apparent variable is predicative;
  - its apparent variables are of the types that the collection allows.

  There are three collections (`Apparent.at_`). `individuals` allows individuals. `presupposed` allows individuals, and for each argument the
  type of the argument, the types of its own arguments, the types of theirs, and so on (`brings`). `orders` allows individuals, and the types
  whose order is not above that of x, or not above that of one of x and y.
- **4. Formulas with statements about classes and relations** (`ClassForm false`; `Classes.lean`). Such a formula has places for things of any
  types. ∼ and ∨ build it from these:
  - elementary propositions, a term being a place or a fixed letter;
  - f(t) and f(t, u), where f, t and u are places or fixed letters, and f is predicative unless t and u are fixed letters;
  - F!{A} and F!{A, B}, where F! is a place or a fixed letter for a predicative function, and each of A and B is a place, a fixed letter, or a
    class of individuals or a relation between individuals that is defined by such a formula again, with one place or two more for individuals.
    F!{x̂(φx)} is read by ✱20·01 and F!{x̂ŷφ(x, y)} by ✱21·01, and in F!{A, B} the scope of A is the larger.

  No quantifier is written in it. But by ✱20·01 and ✱21·01 a sign for a class or a relation stands for an expression with an apparent function.
  *In the wide sense* (`ClassForm true`) it may have, besides, any formula without a place as a part, and elementary propositions whose terms
  depend on the places in any way.

### The systems

These have neither ✱12·1 nor ✱12·11, and grant nothing but what is said.

- **5. The first reading** (`sysMatrices`; `Written.lean`). The matrices (1), as functions of one and of two arguments of any types.
- **6. The second reading** (`sysOnIndividuals`; `Domain.lean`). As functions of one and of two individuals, the formulas written out with
  apparent variables for individuals (3, `individuals`); and as functions with a function among the arguments, the matrices (1).
- **7. The third reading** (`sysWithin .presupposed`; `Presupposed.lean`). The formulas written out with the apparent variables that the
  arguments presuppose (3, `presupposed`), as functions of one and of two arguments of any types.
- **8. The second count** (`withClasses sysMatrices` and `withClasses sysOnIndividuals`; `Classes.lean`). What the system of 5, or that of 6,
  grants; and besides the formulas with statements about classes and relations (4), as functions of one and of two arguments of any types.

The first count is for the systems of 5, 6 and 7. F!(φ!ẑ, x), as a function of the individual x for fixed F! and φ!, is on the lists of 5 and
8. In the systems of 6 and 7 it need not be given (`not_assigned`). So on the second reading the second count grants something besides
statements about classes and relations: F!(A, x) and F!(x, A), as functions of the individual x, for a fixed predicative F! and a fixed letter A
of any type that suits it, and what ∼ and ∨ build with them.

### What the proofs ask

Each of these says what a system grants *at least*. What is proved under one of them is a theorem of every system that meets it.

- **9. `Low false`** (`Basic.lean`). The system has comprehension, and grants the restricted matrices (2), as functions of one and of two
  arguments of any types.
- **10. `ForIndividuals`** (`Presupposed.lean`). It meets 9, and grants, as functions of one and of two individuals, the formulas written out
  with apparent variables for individuals (3, `individuals`).
- **11. `ForClasses`** (`Classes.lean`). It meets 9, and the formulas with statements about classes and relations (4) are given in it, as
  functions of one and of two arguments of any types.
- **12. `Presupposes .individuals`** (`Presupposed.lean`). It has comprehension, and grants the formulas written out with apparent variables for
  individuals (3, `individuals`), as functions of one and of two arguments of any types. With that it meets 9 and 10
  (`Presupposes.low`, `Presupposes.forIndividuals`).
- **13. `Presupposes .presupposed`** (`Presupposed.lean`). The same with the apparent variables that the arguments presuppose (3,
  `presupposed`). With that it meets 12 (`Presupposes.individuals`).
- **14. `LetteredLow`** (`RenamingMatrices.lean`). It meets 9, and 16.
- **15. `Lettered`** (`Renaming.lean`). It meets 13, and 16.
- **16. `Relettered`** (`Renaming.lean`), on the letters for individuals. Either they are all in a finite list, or three things are so:
  - there are two letters p and q and a change of letters that puts one letter for both, different letters for different ones otherwise, and
    every letter for some letter (`Merge`);
  - of any two letters it can be said whether they are the same;
  - if any change of letters that puts every letter for some letter is made throughout a theorem of the system, a theorem results (`Renames`).

  For three systems the condition is on the supply of letters alone (`Letters`): the letters are all in a finite list, or the first two things
  are so. Then the system of 5, and that of 8 on the first reading, meet 14, and that of 7 meets 15 (`letteredLow_matrices`,
  `letteredLow_classes`, `lettered_within`). The numbers will do as letters: put n for n + 1, and leave 0 (`letters_nat`). By classical reasoning
  with the axiom of choice every supply will do. That is not proved here.

### What the refutations allow

Each of these says that a system has neither ✱12·1 nor ✱12·11, and grants *at most* what is named, as predicative functions. None limits what
comprehension admits as a function that is not predicative.

- **17. `MatricesOnly`** (`Entries.lean`). With a function among the arguments, the matrices (1). Functions of individuals alone are not limited.
- **18. `MatrixIndividuals`** (`Limit.lean`). As functions of one and of two individuals, the matrices (1); and as a function of an individual
  and a function, what is, for each value of the function, a matrix as a function of the individual. Functions of functions alone are not
  limited.
- **19. `MatrixPairs`** (`Contexts.lean`). As functions of two individuals, the matrices (1). Other functions are not limited.
- **20. `IndividualsOnly .first`** (`Periodic.lean`). As functions of one and of two individuals, and as a function of an individual and a
  function for each value of the function, the formulas (`Fi`) that ∼, ∨ and quantifiers over individuals build from these, where t and u are
  the individual arguments or apparent individuals:
  - any formula in which no t stands;
  - any elementary proposition;
  - φ!t and R!(t, u), for fixed letters φ! and R!;
  - F!(t, z) and F!(z, t), for fixed letters F! and z, z being of any type.

  Functions of functions alone are not limited.
- **21. `IndividualsOnly .second`** (`Periodic.lean`). The same with z an individual. And functions of an individual and a function are not
  limited.
- **22. `FirstOrderOnly .first`** (`Periodic.lean`). As 20, with one thing more to build from (`Fo`): a statement f{x̂(φx)}, read by ✱20·01, where
  no t stands in f, and φ is again such a formula, with a further place.
- **23. `FirstOrderOnly .second`** (`Periodic.lean`). As 21, with the same thing more.
- **24. `ClassesOnly`** (`Classes.lean`). With a function among the arguments, the formulas of 4 in the wide sense. Functions of individuals
  alone are not limited.
- **25. `IndividualClasses`** (`Classes.lean`). As 24; and as functions of one and of two individuals, the formulas of 4 in the wide sense, or
  those (`Mc true`) that ∼, ∨ and quantifiers over individuals build from what 20 names and from F{A} and F{A, B}, where F is a matrix (1), and
  each of A and B is an individual t, a fixed letter, or a class or a relation of individuals that is defined by such a formula again.
- **26. `MatrixClasses`** (`ClosedClasses.lean`). The formulas of 4 in the wide sense, whatever the arguments.
- **27. `UpToTwo`** (`Tagged.lean`). As functions of arguments whose orders are 2 at most, the formulas of 3 with the collection `orders`.
  Functions with an argument of higher order are not limited. It asks also that the system meet 9, so that the ♀ of `fails_38_3_functions` meets
  29.
- **28. `WrittenOnly`** (`Constant.lean`). As functions of an individual, and as a function of an individual and anything else for each value of
  the other, the formulas (`Written true`) that ∼, ∨ and quantifiers over variables of any types build from what 1 names for functions of x and
  from any formula without x. Under a quantifier the formula is to be of this kind for each value of the apparent variable. Functions without an
  individual argument are not limited.

### The operation in ✱38

- **29. `Double`** (PM/Star38.lean). ♀ is any rule that gives something x ♀ y for x and y. It meets the condition in a system if three things are
  theorems of that system:
  - (x, y) . E!(℩u)(u = x ♀ y). This is our reading of PM's (x, y) . E!(x ♀ y) (p. 311). PM defines E! for descriptions only (✱14·02), and x ♀ y
    is not one; on this ground Landini calls PM's formula ungrammatical ("A Note on *Principia*'s ✱38 on Operations", *Russell* 41, no. 2,
    [doi 10.15173/russell.v41i2.5046](https://doi.org/10.15173/russell.v41i2.5046)).
  - x = x′ . ⊃ . x ♀ y = x′ ♀ y.
  - y = y′ . ⊃ . x ♀ y = x ♀ y′.

  PM does not print the last two. In a system with ✱12·1 and ✱12·11 they follow from the first if x and y are letters, for things of any types
  (`Double.ofTerms`).

  A label for ✱38 is about the ♀ that meet this, x, y and x ♀ y being individuals: S is for each of them, and N says that the proposition fails
  for one. In those marked (k), what stands for x, y and x ♀ y is in [the table above](#what-is-not-shown). For ✱38·2 the condition is needed on
  the first reading: under 18 it fails for a ♀ that does not meet it (`not_38_2_individuals`). The proofs of ✱38·2 on the second and the third
  reading do not use it (`individuals_38_2`, `any_38_2`).

### Which conditions the labels rest on

A label S is a theorem about every system, with letters from any family, that meets the conditions in the second column. A label N is a theorem
about every choice of systems, one for each family, that meet the condition in the third: for some family, the proposition is not a theorem. "9; ✱38·2: 14" means
9, but 14 for ✱38·2. The marks are those of [the table](#the-propositions).

| Column of the table | S: the proof asks for | N: the refutation allows |
|---|---|---|
| 1, matrices | 9; ✱38·2: 14 | 17 (f); 18 (x); ✱34·351·361·73·84·841, ✱35·48·481, ✱37·321·322·323: 19 (x); 22 (e); ✱37·71·711·712·713: 20 (e) |
| 1, with classes | 11; ✱38·2: 14 | 24; ✱37·5·352, ✱38·1·101·11·12·13·131·21·22·23·24·3: 25; the 67 that are theorems in the column 2, with classes: 26 |
| 2, first-order for individuals | 10 | 17 (f); 22 (e); ✱37·71·711·712·713: 20 (e) |
| 2, with classes | 10 and 11 | 24; ✱37·5·352, ✱38·1·101·11·12·13·131·21·22·23·24·3: 25 |
| 3, presupposed | 12; (p): 13; (l): 15 | 23 (e); ✱37·71·711·712·713: 21 (e) |
| 3, presupposed, where (k) says that it fails | | 23; ✱38·3: 27 |
| Any function, 1 | 9; ✱38·2: 14 | 17 (f); 18 (x); ✱34·351·361·73·84·841, ✱35·48·481, ✱37·321·322·323: 19 (x); 22 (e); ✱37·71·711·712·713: 20 (e); 28 |
| Any function, 3 | 12 | 23 (e); ✱37·71·711·712·713: 21 (e); 28 |
| Nothing granted | nothing | no comprehension; or one of 17 to 26 and 28, which such a system meets |

- A proof may ask for less than its column has. Some proofs ask for ✱1 to ✱11 alone, and hold in every system. In the column 1, with classes,
  those of the 18 named [above](#why-there-are-two-counts) ask only that a system meet 9, and that what one of two rows of 31 adds be given in it
  (`ForContexts`, `ForStatements`). A system that meets 11 does so (`ForStatements.contexts`, `ForClasses.statements`).
- The systems of 5 to 8 meet the conditions of their columns, 14 and 15 if the letters are as 16 says. Lean checks each label of the first five columns for the system itself, and the
  program compares what the theorem of each label asks with this table.
- A label N names one refutation. The proposition may fail in other ways too.

### Functions as arguments

- **30. `Named`, `withFunctions`** (`Twofold.lean`). An argument is a letter. So letters are chosen to stand for functions of individuals: for each
  formula ψx a letter for ψx̂, and for each ψ(x, y) one for ψ(x̂, ŷ) (`Names`). For functions of functions none is chosen. The formulas
  concerned (`FunForm`) are what ∼ and ∨ build from elementary propositions, a term being a place or a fixed letter, and from F(A) and F(A, B).
  There F is a place or a fixed letter; each of A and B is a place, a fixed letter, or the letter for the function that such a formula defines, with
  one place or two more for individuals; and F is predicative unless A and B do not depend on the places. So it is in the narrow kind (`FunForm`
  with `false`). In the wide kind (`FunForm` with `true`) quantifiers over individuals may stand too, and any formula without a place, and elementary propositions whose terms depend on the
  places in any way.
  - `Named` asserts that the letter for ψx̂ has the values of ψx, (ψx̂)!x . ≡ₓ . ψx, and the like for ψ(x̂, ŷ), for the formulas of the wide kind;
    and that the letter for φ!x̂ is identical with φ!, and that for R!(x̂, ŷ) with R!.
  - `withFunctions` changes a system only if it has comprehension. Then it grants what the system grants, and besides the formulas of the narrow
    kind, as functions of one and of two arguments of any types.

  With `Named` asserted, ✱37·712 and ✱37·713 are not theorems for individuals in a system that has neither ✱12·1 nor ✱12·11 and grants at most the
  formulas of the wide kind (`FunctionsOnly`; `not_37_712_functions_only`, `not_37_713_functions_only`). The systems of 5 and 6 with
  `withFunctions` are of this sort (`functionsOnly_matrices`, `functionsOnly_onIndividuals`).

### What other choices would change

- **31. Other collections.** Each row adds something to one of the systems of 5 to 8, and says which labels change.

| Added | To | Labels that change | Lean |
|---|---|---|---|
| F!{x̂(xRy)} as a function of y, and F!{ŷ(xRy)} as one of x, for predicative F! and predicative R between individuals | 7 | ✱37·71·711·712·713 become theorems. The other 10 of the 14 still fail | `withContexts`; `contexts_37_71`, `contexts_37_711`, `contexts_37_712`, `contexts_37_713` |
| the same | 5 | seven of the 336 become theorems: ✱37·12·262·263·43·431·44·441 | `withContexts` |
| the same | 6 | none | `withContexts` |
| as functions of one and of two individuals, what ∼ and ∨ build from elementary propositions, φ!t, R!(t, u) and F!{ẑ(φz)}, where φ!, R! and F! are fixed letters for predicative functions, each term, as t and u, is a place or a fixed letter, and φz is such a formula again, with a further place z | 5 | the 18 named [above](#why-there-are-two-counts) become theorems | `withStatements` |
| the same | 6 | none | `withStatements` |
| the same | 7 | what the first row says, and no more | `withStatements` |
| F!{x̂((∃y) . xRy)} as a function of R, for every predicative F! | 8, on the second reading | ✱33·13 becomes a theorem, and so does every theorem of `sysWithin .individuals`, which grants just what 12 names. P. 172 permits (∃y) . xRy, a function of x, for the argument. It does not settle whether the statement is predicative in R | `back_33_13`; `empty_of_domains`, `ForClasses.under` |
| as functions of one and of two individuals, all that 20 names, F!(φ!ẑ, x) for fixed F! and φ! among them | 6 | none | `sysAssigned false` |
| the formulas written out with the apparent variables that p. 56 allows, those of no higher order than an argument (3, `orders`) | 7 | none | `sysWithin .orders`; `presupposed_orders`, `lettered_orders`, `individualsOnly_within`, `upToTwo_within`, `writtenOnly_within` |

### The structures

Each refutation is a structure in which all theorems of the systems that meet a condition are true, and the proposition is false. The table names
the condition, and the one property of the structure that the refutations use. In `Entries`, `Far`, `FiniteValues` and `Twofold` the individuals
are the numbers 0, 1, 2, …; in `Limit`, `Exchange` and `Uniform` they are c, a₀, a₁, a₂, … and b₀, b₁, b₂, ….

| Structure | Condition | The property |
|---|---|---|
| `Entries` (`Absent.lean`) | 17 (`Entries.sound`) | For each predicative function of χ!ẑ there is an n such that it has the same value for any two χ that agree for the individuals 0 to n − 1 (`Entries.dep1`; for χ of two arguments `Entries.dep1'`). So χ!z . ≡_z . ψz, for a fixed ψ, agrees with none (`Entries.absent_clsCls`, `Entries.absent_relCls`) |
| `Far` with `Far.A` (`NotGiven.lean`) | 17 (`Far.sound`) | D, ᗡ, C, sg and gs are not given, and F is (`Far.A_D`, `Far.A_convD`, `Far.A_C`, `Far.A_sg`, `Far.A_gs`, `Far.A_F`) |
| `Far` with `Far.B` (`NotGivenClasses.lean`) | 17 | R⃗ is not given if x̂(xRy) is the class of 0 alone for some y, and is if it is so for no y (`Far.B_noTo`, `Far.B_to`); and R⃖ likewise (`Far.B_noFrom`, `Far.B_from`). R_∈ is not given if R‘‘α is that class for some α (`Far.B_noEps`) |
| `Far` with `Far.C` (`NotGivenBoth.lean`) | 17 | D⃖, ᗡ⃖ and C⃖ are not given, though D, ᗡ and C are (`Far.C_dm`, `Far.C_cd`, `Far.C_fd`, `Far.C_local`) |
| `Far` with `Far.D` (`NotGivenBoth.lean`) | 17 | One of D, ᗡ and C is not given. It is C, while D and ᗡ are (`Far.ends_facts`); or D, while ᗡ is (`Far.left_D`, `Far.left_convD`); or ᗡ, while D is (`Far.right_convD`, `Far.right_D`) |
| `Limit` (`Limit.lean`) | 18 (`Limit.sound`) | For a certain predicative R, (∃y) . xRy agrees with no predicative function of x (`Limit.no_dom`; for ✱38·2 `Limit.no_mates`) |
| `Closed` with `NoProduct.C` (`NoProduct.lean`) | 18, 19; in a second form 26 (`Closed.sound`, `Closed.sound_pairs`, `Closed.sound_classes`) | For a certain predicative N the relative product of N with itself is not given (`NoProduct.NN`) |
| `Closed` with `NoImage.C` (`NoImage.lean`) | 18; in a second form 26 | For a certain predicative R the class R‘‘V is not given (`NoImage.not_img_M`) |
| `Exchange` (`EveryReading.lean`) | 20, 21 (`Exchange.sound`) | A predicative function of an individual that is true of b₀, b₂, b₄, … is true of some b with an odd number (`Exchange.odd_of_even`) |
| `Exchange` in a second form (`EveryReading.lean`) | 22, 23 (`Exchange.sound_contexts`) | What is true of one individual c alone agrees with no predicative function (`Exchange.no_c`). For ✱37·351·354: R‘‘κ is not given for a certain predicative R and a certain κ (`Exchange.no_picked`) |
| `Tagged` (`Tagged.lean`) | 27 (`Tagged.sound`) | The relation α♀,, is not given, for the ♀ that is named for ✱38·3 [above](#what-is-not-shown) and a certain α (`Tagged.no_rel`) |
| `FiniteValues` (`FiniteValues.lean`) | 24 (`FiniteValues.sound`) | α = Λ agrees with no predicative function of α (`FiniteValues.not_empty`) |
| `CountableValues` (`CountableValues.lean`) | 24 (`CountableValues.sound`) | sg, gs, D⃖, ᗡ⃖ and C⃖ are not given (`CountableValues.no_sg`, `CountableValues.no_gs`, `CountableValues.no_dm`, `CountableValues.no_cd`, `CountableValues.no_fd`) |
| `FirstOrder` (`FirstOrderImages.lean`) | 25 (`FirstOrder.sound`) | For a certain predicative P and a certain κ, P‘‘‘κ is not given (`FirstOrder.no_image`) |
| `Uniform` (`Uniform.lean`) | 25 (`Uniform.sound`) | What is true of one individual c alone agrees with no predicative function (`Uniform.no_c`). With x ♀ y = y, nothing has the relation V♀,, to anything (`Uniform.no_left`) |
| `Twofold` (`Twofold.lean`) | `FunctionsOnly`, in 30 (`Twofold.sound`) | A predicative function of an individual that is true of 0, 2, 4, … is true of some odd number (`Twofold.odd_of_even`) |
| `constS` (`Constant.lean`) | 28 (`constS_sound`) | There are two individuals, and what 28 names has one value for both (`constS_written`) |

For what fails only where nothing is granted there are the [structures of the other page](REDUCIBILITY_MAP.md#the-structures).

### How the labels are found

`scripts/reducibility_map/relations_map.py` runs the programs of [the other page](REDUCIBILITY_MAP.md#how-the-labels-are-found), extended, and
writes `data/reducibility_map_relations.json` and the tables of this page. The searches are not trusted. Each result is a theorem, stated from
the library's own statement of the proposition, that Lean's kernel checks and that uses no axiom of Lean. Whether the words of an item above say
what its definition in Lean says, no program can tell. They were compared by reading, and the program stops if either has changed since. A
search stops after a fixed number of steps, so that a run finds the same labels again. Where it found nothing there may be a proof or a
refutation by hand; the data file says so. If there is no result, the data do not say why the search failed.

### Counts for the nine cases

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
<!-- end counts -->

<details>
<summary>The cells without a result</summary>

<!-- begin unrecorded -->
| Letters stand for | Granted as predicative | No result recorded |
|---|---|---|
| a predicative function | nothing | ✱30·19·37·501·51·52, ✱32·25·251, ✱33·123·124·125·32·33·34, ✱34·302·42, ✱35·431·432·461·462·471·472·473·474·68·895, ✱36·24·241·26, ✱37·76·761 |
| any function | nothing | ✱30·37·51·52, ✱32·25·251, ✱33·123·124·125·32·33·34, ✱34·302·42, ✱35·431·432·461·462·471·472·473·474·68·895, ✱36·24·241·26, ✱37·76·761 |
| any function | 1, matrices | ✱30·41·42, ✱31·23·41·51·52, ✱32·25·251·42, ✱33·123·124·125·32·33·34, ✱34·302·32·42, ✱35·15·18·413·432·453·454·471·472·473·474·641·642·643·644·68·7·71·832·89·891·892·895, ✱36·2·201·202·203·21·26·31·32·4, ✱37·77·771 |
| any function | 3, what the argument presupposes | ✱30·41·42, ✱32·1·101·132·133·2·201·21·211·22·221·23·231·24·241·25·251·3·31·32·33·34·35, ✱33·431·432·6·61·62, ✱34·12·42·62, ✱35·15·18·26·413·432·68·7·895, ✱36·2·201·202·203·26·4, ✱37·103·12·131·14·212·222·23·231·24·3·301·302·31·311·34·341·352·355·37·38·462·47·5·6·601·64·67·68·7·701·702·703·704·705·706·707·708·709·72·721·73·78·781·79·791, ✱38·22·23·3·31 |
<!-- end unrecorded -->

</details>

## Sources

The quotations of 1910 are from Project Gutenberg's transcription. The references to ✱12·1 and ✱12·11 were compared with the printed pages 203,
214, 302 and 312. What was not opened is listed on [the other page](REDUCIBILITY_MAP.md#sources-and-what-was-not-read). Nothing here is claimed
to be new.

# How much of the axiom of reducibility ✱30 to ✱81 use, at the lowest types

[← docs](README.md) · also [on classes](CLASSES_GIVE_REDUCIBILITY.md), [✱12–✱25](REDUCIBILITY_MAP.md), [✱30–✱38](REDUCIBILITY_MAP_RELATIONS.md),
[✱40–✱81](REDUCIBILITY_MAP_40_TO_81.md), [at all types](REDUCIBILITY_AT_ALL_TYPES.md)

We leave the axiom of reducibility out of our formalization of ✱30 to ✱81 of *Principia Mathematica*, and ask what would bring the lost propositions
back. At the lowest types it is two relative products, and on one of our two readings of "predicative" similarity as well.

The chapters are ✱30 to ✱56, ✱60 to ✱62, ✱70 to ✱74, ✱80 and ✱81, with individuals for terms, letters for classes and relations that predicative
functions define, and functions of one and two arguments. A function is *given* if some predicative function agrees with it. In place of ✱12·1 and
✱12·11 we grant that those which we read as predicative are given: two readings, after pp. 56 and 57 of the Introduction, by [a
rule](#what-the-words-mean) that it does not state. Of the 1,649 assertions counted below, 439 are then not theorems on p. 57, and 411 on p. 56. **In
every system that grants the rule, the 439 are on p. 57 all theorems if and only if these three are given, and the 411 on p. 56 if and only if the
first two are**:

- P | Q (✱34·01), for each relation P of individuals to relations between individuals, and each relation Q of such relations to individuals;
- the same one type up: P | Q, for P of relations between individuals to relations between such relations, and Q of these to those;
- sm (✱73·02), as a relation between classes of individuals. On p. 56 it is given without more, and 28 propositions of ✱73 are then theorems.

PM permits corresponding shifts of type (p. 172). [Another page](REDUCIBILITY_AT_ALL_TYPES.md) also allows compatible types to be chosen independently
for the several terms. For arguments of highest order n, grant there predicative representatives for every family of formulas of order at most n + 1.
Then ✱34·1, not one of the 439, at every compatible triple gives ✱12·11 at every bounded order. On ✱12's stricter account, by the Preface "that which
is assumed throughout the rest of the book" (p. viii), [far more fails](#what-the-words-mean).

On p. 57 sm does not follow from the two products, even if ✱12·1 is granted besides, and ✱12·11 for all functions but those of two classes of
individuals, or of such a class and an individual. On either page neither product follows from the other and sm. For sm this is due to our limit to
two arguments. In our extension of p. 57 an idle third argument, of no higher order than one of the others, may supply a totality, and is then held
constant; there sm is given. PM states neither this step nor the limit on the order. The limit is needed: without it both products would be given for
nothing, an idle relation being the third argument, and not one of the 439 would fail. The count of orders on p. 56 does not allow that. Within the
limit, what the step grants, p. 56 grants already.

## What each proposition uses

✱41·02 defines ṡ‘λ by the function `(∃R) . R ∈ λ . xRy` of x and y; by ✱21·01 it can be applied only if that function is given. *The first sum*: ṡ‘λ
is given for each class λ of relations between individuals. *The second*: it is given for each class λ of relations between such relations. On either
page the first product is given if and only if the first sum is and, besides, the class x̂(xRα), for each class α of individuals and relation R of
individuals to such classes. The second product is given if and only if the second sum is. All these are instances of ✱12·1 or ✱12·11 with parameters.

| our proof uses | propositions of the 439 |
|---|---|
| the first sum only | 394: 286 of ✱30 to ✱56, 76 of ✱60 to ✱73, 32 of ✱74 to ✱81 |
| both sums | 8: ✱41·32·33, ✱42·1·11·12·13·21·22 |
| the first sum and x̂(xRα) | 2: ✱62·44, ✱72·26 |
| the first sum and sm | 7: ✱73·25·28·3·35·841·85·87 |
| sm only, written out | 28: ✱73·04·1·11·12·13·131·14·141·15·2·21·22·23·231·24·241·26·27·33·34·43·44·45·46·47·48·5·501 |

Single propositions, granted for all their letters, give these back. ✱41·11 gives the first sum: if some R of λ holds between some x and y, it says
that ṡ‘λ does, and by ✱21·01 that is so only if the function is given; if none does, a contradictory function agrees with it. ✱41·13 does so too, and
others. ✱42·21 gives the second: let V have P to W when V = W and V ∈ λ; then C‘P is λ, and ✱42·21 asserts that C‘ṡ‘C‘P exists. ✱62·44 and ✱72·26 each
give x̂(xRα), which the two sums do not. Each of the 28 gives the printed sign sm; and that gives sm *written out*, by the formula `some one-one R has
α for its domain and β for its converse domain`, if x = y is given for individuals. ✱73·3 gives both if there is an individual. So their need of sm is
no surprise; but the other 404 need no further assumption on the similarity of classes of individuals. Our proofs of ✱73·85 and ✱73·87, forms of the
Schröder-Bernstein theorem, use the first sum besides sm. For ✱73·88, the theorem itself, the first sum alone suffices, since α sm γ in its hypothesis
is true only if the printed sign can be applied. Some need less than the table says: for 178 of the 294 the identity of individuals, which the first
sum yields, is enough, and the 32 of ✱74 to ✱81 do not give that sum back.

## The count

| | assertions | our first proof does not use the axiom | other theorems without it | not theorems, p. 57 | p. 56 |
|---|---|---|---|---|---|
| ✱30 to ✱56 | 981 | 10 | 677 | 294 | 294 |
| ✱60 to ✱73 | 489 | 0 | 376 | 113 | 85 |
| ✱74 to ✱81 | 179 | 0 | 147 | 32 | 32 |
| all | 1,649 | 10 | 1,200 | 439 | 411 |

- **For eleven of the 439 we take a special case.** The eight of ✱38, and ✱40·7, ✱40·71 and ✱72·14, are about any double function x ♀ y. We take it to
  be x, y, and a fixed individual c. For PM's examples (p. 311), which give classes and relations, they are not decided.
- ✱38·22, ✱38·23 and ✱38·3, among the 1,200, are proved under [a condition](REDUCIBILITY_MAP_RELATIONS.md) on the supply and renaming of letters.
- Twelve are [corrected](FIDELITY.md) in a sign or a letter: ✱34·12, ✱35·89, ✱56·121, ✱56·261, ✱72·23, ✱73·511, ✱74·511, ✱81·23 and, of the 439,
  ✱40·18, ✱43·491, ✱55·281 and ✱55·35.

## Why a law like ✱40·13 can fail

✱40·13 is `α ∈ κ . ⊃ . α ⊂ s‘κ`: each member of κ is part of its sum. But by ✱20·01·02 `x ∈ s‘κ` says that some predicative function agrees with
`(∃α) . α ∈ κ . x ∈ α`, and holds of x. The apparent class α puts that formula above the first order in x (✱20·071, p. 56), and our rule assures no
such function. If there is none, some member of κ is not null, or a contradictory function would agree; but `x ∈ s‘κ` is false for every x, and ✱40·13
fails. With sm the two pages part. That the printed sign can be applied to α and β is itself ✱73·1, one of the 28; for the order we look at the
formula written out, one-one being said with x = y. R is of no higher order than α and β, and p. 56 asks no more; but two classes of individuals do
not presuppose such relations, as p. 57 asks.

## What the words mean

- **The system** is our reconstruction of ✱1 to ✱11 by ✱10's alternative method, empty types being allowed, with PM's definitions and the rule.
- **The rule.** Let n be the highest order among the arguments of a function, one or two. The function is given if it has a formula in which nothing
  applied is of an order above n + 1, what is applied to a variable is predicative, and each apparent variable is an individual or, on p. 56, of order
  n at most; on p. 57, of the type of an argument, or of an argument of such a one, and so on. The Introduction speaks only of orders (p. 56) and of
  totalities "that are presupposed by any one of the possible arguments" (p. 57). The second is offered as a restatement, but in our systems, with
  functions of one and two arguments, it grants less.
- **"Not a theorem"**: false in some structure in which all theorems of the system that grants just the rule are true.
- **✱12's own account**: a function is predicative "when it is a matrix" (p. 172), without apparent variables. If only letters may stand as arguments
  in a matrix, a restriction that is ours, not PM's, then of the 471 propositions of ✱30 to ✱38 whose first proofs here use the axiom 135 are
  theorems, and of the 152 of ✱40 to ✱43 only 13. The two sums do not suffice there, by an argument on paper (at ✱42·2).
- **Not covered** are ✱63 to ✱65, and induction for a property of any order (✱90·112), which the two sums do not give. For ✱73·88 with relations of
  higher orders see [its own page](SCHROEDER_BERNSTEIN.md).

## What others have

For classes the idea, which we carry over to relations, is Crabbé's. He proved that in his theory of extensional classes sums restore simple type
theory one level below the highest type admitted, and wholly if all are ("La prédicativité dans les théories élémentaires", *Logique et Analyse* 1976,
p. 263, lemma 5, theorem 3a), and that ramified types with reducibility come to simple types ("Ramification et prédicativité", 1978, p. 416). For the
result on predicative unions at all types, see [the discussion of Crabbé and Holmes](REDUCIBILITY_AT_ALL_TYPES.md#whose-idea-it-is). Holmes says too
that ramified types, with relations, and predicative types can be interpreted in each other ("Subsystems of Quine's 'New Foundations' with
Predicativity Restrictions", 1999, p. 192). Chwistek ("The Theory of Constructive Types", 1924 and 1925) announced a sorting of PM's propositions, and
re-proved some in a theory of his own. Russell wrote in 1925, of the theory that functions of propositions are truth-functions and a function occurs
in a proposition only through its values: "It appears that everything in Vol. I remains true (though often new proofs are required)" (p. xiv; in
Linsky, *The Evolution of Principia Mathematica*, p. 217). Fitch (1939) showed that Cantor's theorem is lost, Myhill (1974) that induction at one
order does not give it at every order; we know both at second hand. We have not found a count by propositions, or a proof that the failures come to
cases of ✱12·11; Hazen's "Predicative logics" (1983) we have not read.

## In Lean

The products are `LUh` and `LBh`, sm printed `SimGiven` and written out `SimF`, the sums `HU` and `HB`, x̂(xRα) `ColsF`. In `PM/WithoutRed/TwoSteps/`
are `strength_printed_to_81` (p. 57), `strength_to_81_orders` (p. 56) and `strength_third` (our extension of p. 57), with `LU`, equivalent to `LUh` by
`luh_iff`; `lu_lbh_not_sim`, `lbh_sim_not_lu` and `lu_sim_not_lbh`, that none of the three follows from the others; `system_without_sm`; and
`third_in_orders`, with `all_to_81_any` for the step without the limit. `scripts/reducibility_map/to_star81_count.py` counts.

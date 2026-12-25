# Which propositions of ✱40 to ✱81 need the axiom of reducibility

[← docs](README.md) · before this: [✱12 to ✱25](REDUCIBILITY_MAP.md), [✱30 to ✱38](REDUCIBILITY_MAP_RELATIONS.md) · what gives back what is lost:
[REDUCIBILITY_AT_THE_LOWEST_TYPES.md](REDUCIBILITY_AT_THE_LOWEST_TYPES.md)

We examined the 1,168 propositions of ✱40 to ✱43, ✱50 to ✱56, ✱60 to ✱62, ✱70 to ✱74, ✱80 and ✱81 in our formalization of *Principia Mathematica*. With individuals
for PM's terms, and a predicative function for each letter for a class or a relation, **743 are theorems without the axioms of reducibility, ✱12·1 and ✱12·11, and
397 are not**. The other 28, all of ✱73, fail on our reading of p. 57 of the Introduction, with functions of one and two arguments. They hold on p. 56, and in [our
extension of the reading of p. 57](#similar-classes-the-28). We use our reconstruction of pp. 56 and 57, with functions of one and two arguments, and PM's contextual
definitions, eliminated in the order given below. In particular we define ι through the relation I, as in ✱51·01, and so ι‘x is the null class if no predicative
relation agrees with identity. The figures concern that reconstruction. PM itself has the axiom, and none of this is an objection to it.

**How many mention identity as a relation.** 467 of the 743 do, when PM's definitions are written out: they speak of I, J, ι, 1, 2, the couples, 1 → Cls and its kin,
or selections. That is a count of what occurs in them. Some hold whatever identity is, as ✱51·12 and ✱71·1 do. Others may hold only because their hypothesis is never
met: where no predicative relation agrees with identity, ι‘x is null, and the only one-many relation between individuals is the null relation. How many hold in this
way we have not counted. If it is granted besides that identity between individuals agrees with a predicative relation, at least 977 of the 1,168 are theorems.

| Numbers | on | propositions | theorems | not | of the theorems, mention identity as a relation | theorems if identity is granted, at least |
|---|---|---|---|---|---|---|
| ✱40 to ✱43 | sums, products, images | 152 | 63 | 89 | 0 | 63 |
| ✱50 to ✱56 | identity as a relation, 1, 2, couples | 348 | 157 | 191 | 113 | 335 |
| ✱60 to ✱62 | classes of parts, the relation ∈ | 119 | 92 | 27 | 11 | 107 |
| ✱70 to ✱72 | one-many and one-one relations | 296 | 257 | 39 | 194 | 283 |
| ✱73 | similar classes | 74 | 27 | 19 and 28 | 21 | 27 |
| ✱74 | limited relations | 86 | 66 | 20 | 49 | 69 |
| ✱80, ✱81 | selections | 93 | 81 | 12 | 79 | 93 |
| all |  | 1,168 | 743 | 397 and 28 | 467 | 977 |

## What is counted

- **Theorem**: derived in our system. We use our version of ✱10's alternative method, allowing empty types, and PM's definitions; and we grant predicative
  representatives for the one- and two-place formulas admitted by [our rule](REDUCIBILITY_AT_THE_LOWEST_TYPES.md#what-the-words-mean). PM states no such rule. **Not
  a theorem**: in some structure all theorems of the system are true and the proposition is false. **Given**: a function is given if some predicative function agrees
  with it, and a class or a relation if the function that defines it is.
- **Predicative**: a function "which involves no totality except that of the possible values of the argument, and those that are presupposed by any one of the
  possible arguments" (p. 57). It is the third reading of [the map of ✱30 to ✱38](REDUCIBILITY_MAP_RELATIONS.md#what-pm-says-and-where). If we take p. 56 instead,
  "of the next order above that of its argument", the same 743 are theorems, the same 397 are not, and the 28 are theorems. On the first reading, that of ✱12, far
  more fails: of the 152 propositions of ✱40 to ✱43 only 13 are theorems, if only letters may stand as arguments in a matrix, a restriction that is ours. For the
  later numbers we have not counted.
- **The propositions** are those of our library, which follow the text as corrected. They differ from the print of 1910 in a sign or a letter in ✱40·18, ✱43·491,
  ✱55·281·35, ✱56·121·261, ✱72·23, ✱73·511, ✱74·511 and ✱81·23. For corrected dots, and for a few that say more than the print, see [FIDELITY.md](FIDELITY.md).
- **The order of elimination.** We write out inclusion and limitation first (✱22·01, ✱35·01 to ✱35·03), and then eliminate the classes that stand in them. If instead
  each sum or product had to be given in the whole of a printed inclusion, then, by an argument on paper, ✱74·73·731·75·751·77·771·773·775 would be theorems and
  ✱40·12 would not.
- **Unit classes.** If we defined α ι x by α = ŷ(y = x), and not through I, the figures would be others. On paper, ✱51·1·13, ✱52·21, ✱71·16·17·171·172, ✱72·93·931,
  ✱74·11·12·62 and ✱81·3 would be theorems, and ✱51·12·17 and ✱52·22 would not; we have not gone through the rest. A unit class without a member is in any case no
  intention of PM's: with the axiom, ι‘x has x for its one member (✱51·15·16).
- **Special cases.** ✱40·7·71 and ✱72·14 are about any double function x ♀ y. We refute them for one, whose value is a fixed individual. PM's own examples, such as α
  ↿ R, | P and x ↓, are not covered. In ✱71·32·321·33·331·44·441·45·451 and ✱72·242·243 the letter φ or ψ stands for any function, which must have the same value for
  identical arguments where the proof needs it. In 16 propositions of ✱51 to ✱55 we have put a predicative function for it.

## Why they fail

In each case something is wanted that has a definition, but that need not be given.

- **Identity as a relation.** By ✱13·01, x = y says that y has every predicative property of x. That has a function for its apparent variable, and two individuals
  presuppose no functions. ✱71·16, R ∈ 1 → Cls . ≡ . E!!R“ᗡ‘R, is an example. Where identity is not given: if a given R holds of b and b alone, R‘b exists; but R ∈ 1
  → Cls asks that R⃗‘b be a unit class, and it is not null while ι‘b is. The data file records direct converses giving identity for 247 of the 397, 211 outright and
  36 [on a condition](#what-single-propositions-give-back). Others give it indirectly, among them ✱41·11 and ✱41·13 through [the first
  sum](REDUCIBILITY_AT_THE_LOWEST_TYPES.md#what-each-proposition-uses). Most of the 150 without such a recorded converse want something of the next kind.
- **Sums, products and images.** The function that defines s‘κ is (∃α) . α ∈ κ . x ∈ α, and x presupposes no classes. For x to be a member of s‘κ, s‘κ has besides to
  be given (✱20·01). So where it is not, ✱40·13, α ∈ κ . ⊃ . α ⊂ s‘κ, fails for a member of κ that is not null. It is the same with p‘κ, ṡ‘λ, ṗ‘λ, the image of a
  class of classes, and the sums of domains in ✱74. But ✱40·12, α ∈ κ . ⊃ . p‘κ ⊂ α, holds where p‘κ is not given, since nothing is then a member of it.
- **Sections of a relation** between individuals are given. So R⃗“β has a sum and a product even where other classes of classes have none, and ✱40·5 to ✱40·55 and
  ✱40·6 to ✱40·69 are theorems. A section of a relation of individuals to classes need not be given (✱62·44).
- **A double function with one value c.** In ✱40·7 the unit class of c is wanted, and not given; in ✱40·71, a sum. In ✱72·14 the relation of u to y when u = c is
  given, but is not a member of 1 → Cls.
- **A one-one relation.** The Schröder-Bernstein theorem, ✱73·88, and ✱73·85·87 assert that two classes are similar. In the structure that refutes them, for classes
  of individuals, the members can be paired off one with one, but no predicative relation pairs them so. They fail on all three readings of "predicative". What holds
  with relations of higher orders is on [a page of its own](SCHROEDER_BERNSTEIN.md).

## What single propositions give back

- **Identity.** If ✱51·15, say, holds for all letters, then a predicative relation agrees with identity. The same is proved of 211 of the 247 directly. The other 36
  give it back if some class of one individual is given, and not without that condition: ✱51·55·57·59, ✱52·4·41, ✱53·231·31, ✱54·55·56, ✱56·26, ✱62·53,
  ✱71·16·161·162·163·164·165·166·167·17·171·172·18·181·182·571·572·58·59, ✱72·93·931, ✱73·25·28 and ✱74·11·12·62. All but ✱73·25·28, for which our proof on the
  two-place reading of p. 57 uses "sm" besides, are each equivalent to the statement "if some class of one individual is given, identity is". In the other direction,
  234 of the 397 are shown to be theorems if identity is granted; that is not the same list.
- **Sums.** 14 propositions of ✱74 give back that each class of classes of individuals has a sum, and 3 that each class of mutually exclusive classes has one. Each
  of the 17 follows from what it gives back. None follows from identity.
- **Two relative products.** The first: if P relates individuals to relations between individuals, and Q such relations to individuals, P | Q is given. The second is
  the same one type up, for relations between such relations. All the 397 follow from these two and, for seven of ✱73 on our two-place reading of p. 57, from "sm";
  ✱73·88 follows from the first alone. And ✱41·11, ✱42·21 and ✱62·44 together give both products back ([the page on this](REDUCIBILITY_AT_THE_LOWEST_TYPES.md)). x ♀
  y is there taken to be x, y or a constant. Our proofs use the second for ✱41·32·33 and ✱42·1·11·12·13·21·22 only. The first gives identity, and the sums and
  products of classes of classes and of relations between individuals. It is ✱12·11 for functions of one form, one step down.

## Similar classes: the 28

PM defines "sm" from the condition that some one-one relation has α for its domain and β for its converse domain (✱73·01 to ✱73·03). That α sm β is equivalent to
this is itself one of the 28 (✱73·04·1). As a function of two classes of individuals the condition has an apparent relation. Two such classes do not presuppose the
relations between individuals, in the words of p. 57. In our calculus, with functions of one and two arguments, "sm" need then not be given, and Λ sm Λ (✱73·46) is
not a theorem.

This is a result about that calculus. PM speaks of functions of more arguments, "however many there may be" (p. 54). The 28 also hold in our extension of the
p. 57 reading, which allows an idle third argument to supply a totality and then fixes it at an order no higher than one of the remaining arguments. Here it is
a relation S; with S constant the condition is a function of α and β alone, and "sm" is given. PM states neither this step nor the limit on the order. The limit
is needed. Without it both relative products would be given for nothing, by an idle relation, and none of the 397 or of the 28 would fail; identity is given
even by an idle function. The count of orders on p. 56 does not allow that. Within the limit nothing is granted that p. 56 does not grant already, and so the
397 are not theorems then either. We use an idle argument also with two in all, to prove that "sm" is given at the types of ✱80·84 and ✱81·21. The extension
carries this use of an idle argument to three. By the count of orders on p. 56 "sm" is given with two arguments, and the 28 are theorems. Between classes of
classes or of relations, and at the mixed types of ✱73·51·511·62·621, "sm" is given on p. 57 as well. So ✱73·4·51·511·52·521·53·531·62·621 are theorems.

## What is not settled

- Types other than the lowest, which [another page](REDUCIBILITY_AT_ALL_TYPES.md) takes up.
- The other accounts of "predicative" for ✱50 to ✱81, but for single refutations, such as those of ✱73·88. For ✱40 to ✱43 the data file has them.
- What fails if statements about classes are granted besides as functions of individuals. The refutations of ✱40 to ✱43, but for six, and 66 of the 85 in ✱60 to ✱73
  stand then too. Of the others we have not asked it.
- Whether p. 57 is meant to allow a third argument on which nothing depends. That is a question about the text.

## What others have

For the result on predicative unions at all types, see [the discussion of Crabbé and Holmes](REDUCIBILITY_AT_ALL_TYPES.md#whose-idea-it-is). Chwistek
(1924 and 1925) announced a sorting of PM's propositions by what they need, and re-proved some under PM's numbers in a theory of types of his own, ✱73·88 among them
([more](REDUCIBILITY_AT_THE_LOWEST_TYPES.md#what-others-have)); we have read the prose of both papers and some pages of the formulas. We have not found a count by
propositions. Our rule can itself be questioned: Landini holds that PM's only comprehension principles are its reducibility schemata ([his
words](REDUCIBILITY_MAP.md#what-is-granted-in-place-of-the-axioms)).

## To look up one proposition

Those that are not theorems, by number. The numbers not listed are theorems.

<!-- lists: written by scripts/reducibility_map/map_40_to_81.py -->

**✱40** 37: ✱40·1·11·13·141·15·151·16·161·17·171·18·181·19·23·24·25·26·27·3·31·32·33·35·36·37·38·4·41·42·43·44·45·451·56·57·7·71\
**✱41** 37: ✱41·1·11·13·141·15·151·16·161·17·171·18·181·19·23·24·25·26·27·3·31·32·33·34·341·342·35·351·4·41·42·43·44·45·5·51·52·6\
**✱42** 9: ✱42·1·11·12·13·2·21·22·3·31\
**✱43** 6: ✱43·42·421·43·49·491·51\
**✱50** 33: ✱50·1·11·12·13·14·15·16·2·24·3·31·32·4·41·42·43·47·52·55·56·59·6·61·62·63·64·65·7·71·72·73·74·75\
**✱51** 42: ✱51·1·11·13·14·141·15·16·161·2·21·211·22·221·222·23·231·232·233·234·235·236·237·238·239·24·3·31·34·35·36·37·4·41·42·43·51·511·54·55·56·
57·59\
**✱52** 23: ✱52·11·12·15·16·17·171·172·173·18·181·21·31·4·41·42·43·44·46·6·601·602·61·62\
**✱53** 20: ✱53·14·15·16·17·18·181·22·221·222·23·231·25·3·301·302·31·33·34·35·4\
**✱54** 18: ✱54·21·22·25·26·3·44·441·442·443·45·451·452·46·531·54·55·56·6\
**✱55** 34: ✱55·13·132·134·2·201·202·232·233·262·28·281·282·283·3·31·32·33·34·35·36·37·4·41·42·43·431·44·521·53·572·573·6·62·621\
**✱56** 21: ✱56·103·122·13·15·151·17·18·19·191·2·21·22·26·262·27·28·281·3·31·39·4\
**✱60** 9: ✱60·37·38·52·53·54·57·6·61·62\
**✱61** 7: ✱61·37·38·52·53·54·6·62\
**✱62** 11: ✱62·3·31·43·44·5·52·53·54·55·56·57\
**✱71** 20: ✱71·16·161·162·163·164·165·166·167·17·171·172·18·181·182·52·521·571·572·58·59\
**✱72** 19: ✱72·14·17·18·181·184·185·26·3·301·302·303·32·321·322·323·34·341·93·931\
**✱73** 19: ✱73·25·28·3·35·41·42·61·611·69·7·801·81·82·83·84·841·85·87·88\
**✱74** 20: ✱74·11·12·62·63·631·632·73·731·75·751·77·771·773·775·81·811·84·841·842·843\
**✱80** 9: ✱80·43·44·45·46·9·91·92·93·94\
**✱81** 3: ✱81·212·22·3

Turning on "sm": ✱73·04·1·11·12·13·131·14·141·15·2·21·22·23·231·24·241·26·27·33·34·43·44·45·46·47·48·5·501

<!-- end of the lists -->

`python3 scripts/reducibility_map/map_40_to_81.py --show 72.93` prints what is recorded of one proposition in
[data/reducibility_map_40_to_81.json](../data/reducibility_map_40_to_81.json). Each verdict there is a theorem that Lean's kernel has accepted without any axiom of
Lean. Most names begin with `pred_` for a theorem, `fails_` for a refutation, `needs_` or `gives_` for what is given back; in some cases with `individuals_`,
`notWithin_`, `not_` or `sums_`. "sm" is `Blocks.not_given`, `given_by_third` and `given_by_orders`, and the 28 are `the28_given` and `the28_orders`; for "sm"
written out see `simF_third` and `simF_orders`; the two products are `LUh` and `LBh`, and `LU` is equivalent to the first; what the 36 give back is `UnitIdentity`,
and that its condition cannot be left out is `not_outright`; what a third argument grants is in `third_in_orders`, and what it
would grant without the limit in `all_to_81_any` and `identity_by_higher_third`.

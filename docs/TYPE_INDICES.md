# The arithmetic of type indices in ✱63

[← back to the documentation](README.md)

*Principia* (PM) writes t'x for the type of x, t₀'α for the type of the members of a class α, and t₁'κ for the type next
below t₀'κ (✱63·01, ·02, ·03). It writes t²'x for t't'x, t₂'κ for t₁'t₁'κ, and so on. On p. 421 it states a law for
these indices, without a proof:

> We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices, so that tᵐ'tₙ'κ = tᵐ⁻ⁿ'κ or
> tₙ₋ₘ'κ according as m or n is the greater.

PM proves some cases, up to t² and t₂, and says of the rest: "It is obvious that the analogues of the above propositions
will hold for t³ and t₃, t⁴ and t₄, etc. We shall not prove these analogues, but if occasion arises we shall assume
them" (p. 426).

**The law is right, for all indices and suffixes.** A formula *can be read* if the types of its parts fit together.
Wherever the identity can be read, it is a theorem in every system of this library with ✱12·1 and ✱12·11, for all
[admissible](SIGNIFICANCE_63_65.md) values of the letters. That is, every letter has a value, even one that is not in
the formula, and for each class or relation the system proves that its value is identical with one given by a
predicative function. Where there are no such values, nothing is said.

**That it is true is the easy half.** t'x, t₀'α, t₁'κ and the rest each stand for the class of everything of some one
type. So two of them of the same type are identical at once. What had to be worked out is at which types each side can
be read, and what follows when one side is put for the other.

**The two sides do not always ask the same of κ.** Take ✱63·383, t't₁'κ = t₀'κ. The left side can be read only if κ is a
class of classes, the right side if κ is any class. PM does not mention this on p. 421. It has the reasons where it
defines the signs: t₀'x "is not significant unless x is a class" (p. 419), and t₁'κ is defined by s'κ, which PM explains
for the case that "κ is a class of classes" (p. 420).

**Putting one side for the other.** Call the side that asks for more the longer one, as t't₁'κ is here.

- *At fixed types*, of the letters and of ambiguous signs such as Λ and 1, the shorter side may be put for the longer in
  any formula that can be written with the signs of [our list](SIGNIFICANCE.md#what-each-sign-asks-of-its-parts). What
  could be read still can, and the two formulas are equivalent. The longer may be put for the shorter too, if it can be
  read at these types.
- *From a theorem to a theorem.* PM leaves types open, but does not speak of all types at once: "other types cannot be
  included under one assertion-sign, because no variable can travel beyond its type" (Vol. II, p. x). Formulae with open
  types "must not be admitted unless every significant interpretation is true" (Vol. II, p. 12). In this library we ask
  for a separate theorem at every choice of types at which the formula can be read. If we have all of these with the
  shorter side, we have them all with the longer. From the longer to the shorter we get a proof only at the types at
  which the longer side can be read. The other cases need a further argument, and there the formula may fail.

For example, t't₁'κ ∼∈ 1, "the type of t₁'κ has not just one member", is a theorem wherever it can be read, if we grant
with PM that there is something of every type. t₀'κ ∼∈ 1 is not. Of a class κ of individuals it says that there is not
just one individual, and PM says that it cannot prove this (pp. 351 and 352).

**PM's letters settle a part of this.** The Greek letters used here as variables stand for classes (p. 5). The letter
alone tells no more. So in ✱63·19, t't₀'α = t'α, nothing is lost: the letter already says what the left side asks for.
In ✱63·383, ·41 and ·42 a condition is lost, for the letter does not say that κ or λ is a class of classes, or of
classes of classes. The two places in ✱64 where PM names these propositions are [not affected](#pms-own-use-of-it).

**With ι, s and Cl in the row.** ι'x is the class whose only member is x, s'κ is the class of the members of members of
κ, and Cl'α is the class of the sub-classes of α. PM already counts ι'x one type up and s'κ one type down (p. 420), and
gives t'x = t₀'ι'x and t'α = t₀'Cl'α = Cl't₀'α (p. 405). We ask when a whole row of these signs and t, t₀ and t₁ before
a letter, such as Cl't₁'κ, still gives everything of one type ([more below](#rows-with-ι-s-and-cl)).

- *When is the row one of PM's types?* Strike out each s'ι and s'Cl (✱53·02, ✱60·5), beginning next to the letter. If
  nothing is left before the letter, the row stands for the letter itself. Otherwise pass over any s and Cl in front. If
  the next sign is t, t₀ or t₁, the row stands for one of PM's types. Both identities are theorems wherever the original
  row can be read, for all admissible values in every system with ✱12·1 and ✱12·11. In every other case the row stands
  neither for the letter nor for a row of t, t₀ and t₁. If an identity between the two can be read somewhere, it is not
  a theorem at all the types at which it can be read, even if we grant that there is something of every type. A general
  identity is meant here, not agreement at one value of the letter: Cl's'κ and ι's'κ both equal κ if κ is ι'Λ, the unit
  class of the empty class, and both differ from κ if κ is Λ.
- *Do the two sides ask the same?* Not in ✱63·67 and ·68. Cl't₁'κ = t₀'κ asks on the left that κ be a class of classes,
  on the right only that it be a class; Cl't₂'κ = t₁'κ asks for one more on each side. PM's letter κ does not say that κ
  is a class of classes. The identity as a whole requires the greater depth. PM's proofs on p. 428 meet that
  requirement: they rest on ✱63·51 and ·52, which speak of α ⊂ t₁'κ and of α ⊂ t₂'λ.

So no row of t, t₀ and t₁ agrees with ι'x at every reading of the letter x. For a class α more holds. If there is
something of the type of the members of α, then ∼(ι'α = t'α) is a theorem, in the same systems and for all admissible
values: Λ and V are then two different members of t'α, and ι'α has only one member (`iota_differs`).

| | |
|---|---|
| When can tᵐ'tₙ'κ be read (m not 0)? | Just when κ is a class to the depth n + 1: for n = 0 a class, for n = 1 a class of classes, and so on. The identity on p. 421 can be read just then, too. |
| When can its right side be read? | tᵐ⁻ⁿ'κ always. tₙ₋ₘ'κ, or t₀'κ if m = n, when κ is a class to the depth n − m + 1. |
| And if the suffix stands first, as in tₘ'tⁿ'κ? | Then both sides ask for the same. Each may always be put for the other. |

κ is a *class to the depth* d if it is a class of classes of … , with "class" d times. At least d is meant: a class of
classes is also a class to the depth 1. To the depth 0, anything will do. *Can be read*, *kind*, *admissible* and *true*
are used as [on the page on ✱63 to ✱65](SIGNIFICANCE_63_65.md), and a theorem is what is true in that sense. All this
goes by [the types that this library gives to the signs](SIGNIFICANCE.md#what-each-sign-asks-of-its-parts). We took them
from PM, and nothing here can confirm them.

**Nothing of ✱63 to ✱65 counts as proved by this**, and orders are not treated. This is claim B18 of
[PM_CLAIMS.md](PM_CLAIMS.md). The Lean files are `PM/Types/IndexArithmetic.lean` and,
for ι, s and Cl, `PM/Types/RowsOfSigns.lean` and `PM/Types/RowsCompared.lean`. None of their declarations uses an axiom
of Lean.

## Rows of t, t₀ and t₁

The law is a case of something simpler. Write one or more of t, t₀ and t₁ one after the other, as in t't₁'t₀'κ. Call
this a *word*, and count 1 for t, 0 for t₀ and −1 for t₁.

- **Every word is one index.** A word before κ is identical with the single index that is its sum, wherever this
  identity can be read. That is just when the word itself can be read (`word_index`). The index 0 is t₀. PM's sentence
  leaves out the case in which neither m nor n is the greater; that it is t₀ can be seen from ✱63·383 and ✱63·42.
- **How deep κ has to be** (`reads_word`, `Word.need`). Go through the word from κ outwards and keep count of how often
  "class" is known to stand before the rest. t adds one. t₀ asks that there be one. t₁ asks for two, and takes one away.
  What is not there, κ has to supply. In t't₁'κ, t₁ asks for two and there is none, so κ has to be a class of classes.
  In t₁'t'κ, t has supplied one, so κ has to be a class.
- **Two words before one sign** can be compared, that is v'x = w'x can be read, just when they have one sum and x is
  deep enough for both. Then the identity is a theorem (`compat_one_sign`, `everywhere_words`). Two words with different
  sums never give classes of one kind.

For PM's indices this comes to the following. m and n are any numbers with the conditions stated.

| Left side | Right side | Depth that the left asks for | Depth that the right asks for | Cases in PM |
|---|---|---|---|---|
| tᵐ'tⁿ, m and n not 0 | tᵐ⁺ⁿ | 0 | 0 | ✱63·04, ·041 |
| tᵐ'tₙ, m greater | tᵐ⁻ⁿ | n + 1 | 0 | ✱63·19 |
| tⁿ'tₙ, n not 0 | t₀ | n + 1 | 1 | ✱63·383, ·42 |
| tᵐ'tₙ, n greater, m not 0 | tₙ₋ₘ | n + 1 | n − m + 1 | ✱63·41 |
| tₘ'tⁿ, n greater | tⁿ⁻ᵐ | 0 | 0 | ✱63·15, ·43 |
| tₙ'tⁿ, n not 0 | t₀ | 1 | 1 | ✱63·34 (first part), ·44 |
| tₘ'tⁿ, m greater, n not 0 | tₘ₋ₙ | m − n + 1 | m − n + 1 | |
| tₘ'tₙ | tₘ₊ₙ | m + n + 1 | m + n + 1 | ✱63·151, ·321, ·05, ·051 |

In the second, third and fourth rows the left side asks for more than the right. If n is 0, as in ✱63·19, it asks only
that κ be a class, and a Greek letter says so. If n is not 0, it asks for a class of classes at least. (`law421`,
`law421_suffix_first`, `need_sup_sup`, `need_sup_sub`, `need_sub_sup`, `need_sub_sub`, `need_diffIndex`; for all
integers at once `index_add`.)

When PM explains t₁'κ on p. 420, κ is a class of classes. t₂'κ (✱63·05, ·392, ·68) asks for a class of classes of
classes.

## One word for another

Let v and w be words with one sum, and let w ask for no more than v.

**At fixed types, w may be put for v.** This holds for any sign x, and for every formula that can be written with the
signs of [our list](SIGNIFICANCE.md#what-each-sign-asks-of-its-parts). What could be read still can, and the new formula
is equivalent to the old (`replace_word`). If v'x can be read at these types, then v may also be put for w
(`replace_back`).

*Is all of this needed?* Yes, if x is a letter and the step is to work in every such formula and at every choice of
types. For if every one with v'x can still be read with w'x, whatever the types, then the two sums are equal, and w asks
for no more than v (`replace_iff`). So each may always be put for the other just when they have one sum and ask for the
same (`replace_both`). At one choice of types less may do. If x is a class of classes, t₀'x and t't₁'x may be put for
each other in every such formula, although t't₁ asks for more than t₀.

**From a theorem to a theorem, v may be put for w.** PM says that to "assert a symbolic form" is "to assert each of the
propositional functions arising for the set of possible typical determinations which are somewhere enumerated" (Vol. II,
p. xv). PM limits the assertion to the types so far enumerated. Here we take every choice of types at which the formula
can be read. If the formula with w'x is true in all these cases, so is the formula with v'x (`everywhere_of_replace`).
For where the second can be read, the first can too, and there the two are equivalent.

From v to w one gets less. The formula with w'x is then proved only at the types at which v'x can be read
(`true_of_replace`, `replace_back`). At the others it needs an argument of its own. The two examples below show that it
can fail there. We have no rule that says for which formulas it does. PM warns of inferences between formulas with
different conditions of significance in Volume II (p. 35).

*The two examples, with ✱63·383.*

- t't₁'κ ∼∈ 1, "the type of t₁'κ has not just one member". The members of this type are classes, and of these there are
  always at least two, Λ and V, if there is something for them to be classes of. PM takes for granted that there is
  something of every type (p. 239, on ✱24·52), and we grant it here. Then t't₁'κ ∼∈ 1 is true wherever it can be read.
  t₀'κ ∼∈ 1 can also be read of a class κ of individuals. There it is not a theorem: in a structure with one individual
  it is false (`check_loss_of_truth_one`). PM says on pp. 351 and 352 that for classes two objects can be proved to
  exist, and that for individuals this cannot be proved from its primitive propositions.
- ∃!t't₁'κ is true wherever it can be read, since t₁'κ is a member, and this without granting anything. ∃!t₀'κ, which is
  ✱63·18, is not a theorem of every system of this library
  ([why](SIGNIFICANCE_63_65.md#three-propositions-that-say-that-something-exists), `check_loss_of_truth`). But since PM
  takes for granted that there is an individual, for PM ✱63·18 stands.

*A formula that can no longer be read.* Let x be an individual and κ a class of individuals. x ∈ t₀'κ can be read. x ∈
t't₁'κ cannot: it asks that x be a class, and κ a class of classes (`check_lost`).

*Shortening without loss.* For every word there is a power of t alone, or a suffix alone, or a power of t before one
suffix, that has the same sum and asks for the same. So each may always be put for the other, as t't₁'κ for t't₁'t't₁'κ
(`reduced_same`).

*The empty word.* A word has at least one step. With none its sum would be 0, like that of t₀, but t₀'α = α is not true
wherever it can be read. In a structure with one individual it is false when α is the empty class of individuals
(`check_empty_word`).

### PM's own use of it

In Volume I we found ✱63·383, ·41 and ·42 cited in ✱63 itself and in two Dem.s of ✱64 (p. 432). With the middle members,
which PM does not print, the steps are these.

| Dem. of | Steps | Depth asked of the two letters |
|---|---|---|
| ✱64·32 | t't₂'α = t't₂'β | 3 and 3 |
| | ≡ . t₁'α = t₁'β, by ✱63·41 | 2 and 2 |
| | ≡ . t'α = t'β, by ✱63·39 | 0 and 0 |
| ✱64·33 | t't₁'α = t't₂'μ | 2 and 3 |
| | ≡ . t₀'α = t₁'μ, by ✱63·383 and ·41 | 1 and 2 |
| | ≡ . t'α = t₀'μ, by ✱63·55 | 0 and 1 |

(`check_dems64`.) From line to line less is asked, and here this does no harm. An equivalence is read at one choice of
types for both its members, and at fixed types the shorter side may be put for the longer. PM also keeps the member that
asks for the most: each Dem. begins with a comparison of double indices, such as t₂₂'α = t₂₂'β, which stays in the
result and asks for all the depth that the later members need. So ✱64·32 as a whole can be read only of classes of
classes of classes, though PM's letters α and β do not say so. One cannot use it for classes of individuals. For these
PM has ✱64·3, in which there is no t₁ or t₂.

## PM's chains

"The above four propositions, together with four similar ones … give transformations which enable us to express any
relation of type, as between class and members or members of members or etc., that is likely to occur in practice" (p.
421). These are ✱63·5 to ✱63·57, equivalences such as

> ✱63·52. α ∈ t₁'λ . ≡ . α ⊂ t₂'λ . ≡ . λ ⊂ t²'α . ≡ . t'α = t₁'λ . ≡ . t²'α = t₀'λ

Each member compares two letters, bare or with a word before them. When can it be read?

1. *Write it as an identity.* For A ∈ B take t'A = B, and for A ⊂ B take t₀'A = t₀'B. The identity can be read just when
   the member can.
2. *Count.* On each side take the sum and the depth asked for, as above. A bare letter has the sum 0 and asks for
   nothing.
3. *Compare.* The letter on the right has to be as many types above the letter on the left as the sum on the left is
   greater than the sum on the right (or as many below as it is less). And each letter has to be as deep a class as its
   side asks (`Atom.compat`).

For ✱63·52 this gives:

| Member | As an identity | Sum at α | Sum at λ | Depth asked of α | Depth asked of λ |
|---|---|---|---|---|---|
| α ∈ t₁'λ | t'α = t₁'λ | 1 | −1 | 0 | 2 |
| α ⊂ t₂'λ | t₀'α = t₀'t₂'λ | 0 | −2 | 1 | 3 |
| λ ⊂ t²'α | t₀'λ = t₀'t²'α | 2 | 0 | 0 | 1 |
| t'α = t₁'λ | the same | 1 | −1 | 0 | 2 |
| t²'α = t₀'λ | the same | 2 | 0 | 0 | 1 |

The sum at α is always 2 more than the sum at λ. So the whole chain can be read just when λ is two types above α and α
is a class, as the second member asks and PM's letter says. λ is then a class of classes of classes.

*Is it then true?* Yes, if as printed both sides of =, or the right side of ∈ or ⊂, have at least one t, t₀ or t₁
(`Atom.true`). Otherwise it can fail: x = y and t'x = t'y can be read at the same types, but only the second is true of
any two things of one type.

Let all members of a chain be of this sort, about the same two letters, and let them ask for one distance between them.
Then the chain is true wherever it can be read. It can be read just when the letters have that distance and are deep
enough for every member (`Atom.chain`). This holds for any indices, t³ and t₃ included.

Lean checks that the members ask for one distance in the 20 propositions of ✱63 that are chains or implications of this
sort (`laws63_diff`; that they are the propositions of [the table](SIGNIFICANCE_63_65.md#63-relative-types-of-classes),
`laws63_table`). So where one member can be read, another can just when the letters are deep enough for that other one
(`chains63_next`). Often the distance gives the depth already. In ✱63·5, α is one type above x, so α is a class. The
table says which members ask for more depth than another member and the distance give:

| Proposition | Members that ask for more | Do PM's letters say it? |
|---|---|---|
| ✱63·39, t₁'κ = t₁'λ . ≡ . t₀'κ = t₀'λ . ≡ . t'κ = t'λ | the first asks for classes of classes, the second for classes, the third for nothing | not for the first |
| ✱63·392, the same with t₂, t₁ and t₀ | one deeper each: 3, 2 and 1 | only for the last |
| ✱63·33 and ·36 | the side with t₁: classes of classes | no |
| ✱63·55 | t₁'κ = t₂'λ asks for a class of classes κ, and t₀'κ = t₁'λ for a class κ | not for the first |
| ✱63·51, ✱63·54 | α ⊂ t₁'κ, and t₀'α = t₁'κ: α has to be a class | yes |
| ✱63·52, ✱63·57 | α ⊂ t₂'λ, and t₀'α = t₂'λ: α has to be a class | yes |
| ✱63·35, ·361, ·37, ·371 | the side with t₀: classes | yes |
| ✱63·21, ·22, ·381, ·391, ·5, ·53, ·56 | none: every member can be read where another can | |

The third column goes by p. 5, by which these letters stand for classes. The letter alone tells no more.

This is the difficulty with the reference to ✱63·39 in the proof of ✱63·391 ([three
citations](SIGNIFICANCE_63_65.md#three-citations-of-which-a-part-is-used)): its first member cannot be read at all the
types at which the other two can.

**With products, or about three things.** ✱63·2, ·23, ·38, ·384 and ·4 have a product on one side or both, and ✱63·17
and ·182 pass from two comparisons to a third. For these seven implications Lean checks the conclusions one at a time.
Each is true wherever it can be read. Where all that is supposed can be read, it can be read just when its letters are
deep enough (`products63_next`). In ✱63·4,

> α ∈ t₀'κ . κ ∈ t₀'λ . ⊃ . t₀'α = t₁'κ = t₂'λ

the right side asks that α be a class, which the left does not. In ✱63·384 it is the left side that asks for more, as in
✱63·39. In the other five each side can be read where the other can, except that the right sides of ✱63·17 and ·182
leave out one of the three letters. (Which side asks for more is read off [the
table](SIGNIFICANCE_63_65.md#63-relative-types-of-classes).)

PM says of ✱63·2 to ·23 that they "can obviously be extended to t³'x, etc." (p. 424). The rule behind these checks is
for any indices, and for a conclusion whose distance is given by one of the things supposed, or by two together
(`Atom.next_of`). For a longer succession of letters the distances can be added step by step: if x is d types above y,
and y is e above z, then x is d + e above z (`Above.trans`).

p. 420 says of things in the types of the series t'x, t²'x, … : "we can express the type of either of our two objects by
means of its relation to the other object". That is so for any two things of which one is some number of types above the
other. x is b − a types above y just when tᵃ⁺¹'x = tᵇ⁺¹'y can be read. Powers of t are enough, and they ask for no depth
(`above_iff`).

## Rows with ι, s and Cl

PM has such rows where it introduces the signs: "t'x = ι'x ∪ −ι'x = t₀'ι'x, and t'α = t₀'Cl'α = Cl't₀'α" (p. 405). It
also says how two of the signs count. ι'x "is always of the next type above that of x, and s'κ (if κ is a class of
classes) is of the next type below that of κ" (p. 420). Cl'α asks that α be a class, and is of the next type above that
of α. So count ι as t, s as t₁ and Cl as t't₀ to find the depth and the sum of a row, [as before](#rows-of-t-t₀-and-t₁)
(`reads_ops_word`, `reads_ops`). Cl's'κ, for example, has the sum 0 and asks that κ be a class of classes.

**When the row is one of PM's types**, by the rule on the first screen, it is the type whose index is the sum, and this
identity can be read just when the row can (`covered_iff`, `ops_index`, `compat_index`). ✱63·101, ·31, ·32, ·34, ·61,
·65, ·66, ·661, ·67 and ·68 are cases (`laws63_ops`). In six of them the sides ask for the same depth. In the other four
the left side asks for more (`check_sides63`):

| Proposition | Depth that the left asks for | Depth that the right asks for | Does PM's letter say it? |
|---|---|---|---|
| ✱63·65, Cl't₀'α = t'α | 1 | 0 | yes |
| ✱63·661, t'Cl'α = t²'α | 1 | 0 | yes |
| ✱63·67, Cl't₁'κ = t₀'κ | 2 | 1 | not for the left side |
| ✱63·68, Cl't₂'κ = t₁'κ | 3 | 2 | for neither side |

**s'ι and s'Cl may be struck out** at fixed types in every formula that these signs can write (`red_same`). E! is not
among them, and directly after E! this fails: for a letter α that stands for a class, E!s'ι'α can be read, and E!α
cannot (`check_e`). PM says that "E!x" is "nonsense even when x = R'y and E!R'y" (p. 294). If nothing is left, as in
s'Cl'α, the row stands for the letter itself (`letter_iff`). As above, a condition may be lost: s'Cl'x asks that x be a
class, and x does not.

**When it is neither one of PM's types nor the letter**, by the same rule, no index of PM stands for it (`new_iff`): if
the identity of the two can be read somewhere, it is not a theorem at every reading, even if there is something of every
type. ι'x, s'κ and Cl'α are such rows (`iota_new`, `sum_new`, `cl_new`), and so are rows with the sum 0 such as Cl's'κ
and ι's'κ (`zero_new`). These two are of the type of κ, but they do not stand for κ: if κ is Λ they have a member,
Cl's'Λ having Λ (✱60·3) and ι's'Λ having s'Λ (✱51·16) (`letter_iff`, `row_member`). We have no rule for when two rows of
this sort stand for the same. Two that differ after striking out can: ι'Cl't'x = ι't²'x, by ✱63·66 (`two_reduced`).

∃! and E! may stand in front of a row, but none of these eight signs in front of them, since what they give is a
proposition: ∃! asks that a class follow, and E! a description (✱14·02), as in E!ι'x, ✱51·12 (`says_iff`; which signs we
read as descriptions is said at `Sign.described`). On p. 311 PM also writes E!(x ♀ y), with α ∩ β among the examples of
x ♀ y, and gives no definition of this use. It is left out here; PM/Star38.lean reads it as E!(ιu)(u = x ♀ y).

## The double indices of ✱64

✱64 writes t₀₀'α for t'(t₀'α ↑ t₀'α), and in general puts any two indices or suffixes before the two sides of ↑: tᵐⁿ,
tₘₙ, tₘⁿ and ᵐtₙ (p. 429). In tₘⁿ the first place, for the domain, has tₘ, and the second, for the converse domain, has
tⁿ. In ᵐtₙ they have tᵐ and tₙ. In each place the arithmetic is that of ✱63, and the places do not affect each other
(`compat_double`).

So count suffixes as negative again, and let a and b be the indices in the two places. If tᶜ'x follows, c is added in
both places: the result is the type with the indices a + c and b + c before x. ✱64·312, t²²'x = t¹¹'t'x = t₀₀'t²'x, is a
case, and so are ✱64·31, ·311 and ·313. This holds for all integers a, b and c, again wherever the left side can be read
(`double_add`, `laws64_table`). A double index asks for the greater of the two depths (`deep_double`).

On p. 431 PM uses t₀'tₛⁱ'α = tₛⁱ'α, "where i and s are some index and suffix which have been defined". This holds, and
can be read just when the right side can, whether one index or a double one is meant (`index_add`, `double_t0`).

## What is not covered

- **14 of the 64 propositions of ✱63 in [the table](SIGNIFICANCE_63_65.md#63-relative-types-of-classes)**, because they
  have other signs in them or are of another form: ✱63·62, ·621 and ·63, implications with ι; ·64, with ι''β; ·16, ·18,
  ·181 and ·382, with ∃!; ·1, ·102, ·106, ·11, ·14 and ·3, with −, ∪ or an apparent variable. (`check_rest63` lists
  these and the ten with ι, s and Cl that are treated above.) The table has their kinds at the indices that PM prints.
  Nothing is said of the analogues for t³ and t₃.
- The six of ✱63 with a general φ or f. They are [on the other
  page](SIGNIFICANCE_63_65.md#the-six-with-a-general-φ-or-f).
- The chains of ✱64 between double indices and memberships (✱64·3, ·32 to ·34), as chains. Their members are treated one
  by one, by `compat_double` and `compat_words`. Of the rest of ✱64 only ·31 to ·313 are treated here, and nothing of
  ✱65.
- The places in Volumes II and III where PM uses the law, or an analogue that it says it would assume. We have not
  looked for them.

## Earlier work

- G. Landini, ["Principia and z-Principia: Some new work on
  Infinity"](https://bertrandrussellsociety.org/wp-content/uploads/2022/10/bulletin2022spring-1.pdf#page=24), *Bertrand
  Russell Society Bulletin* 165 (2022), p. 24: t'x is the universal class of the type of x, which is what the easy half
  rests on. He warns that relative types such as t'x "should never be conflated" with an index for the simple type of a
  variable. This page is about the indices of t, and gives none to the variables.
- B. Linsky, ["The Notation in *Principia Mathematica*"](https://plato.stanford.edu/entries/pm-notation/), *Stanford
  Encyclopedia of Philosophy*: t'x, t₀'α and t₁'κ, with a translation into the notation of today.
- A. Church, ["A Formulation of the Simple Theory of Types"](https://doi.org/10.2307/2266170), *Journal of Symbolic
  Logic* 5 (1940), pp. 56–57: another notation, in which every variable and constant has its type as a subscript.
- M. R. Holmes, ["Polymorphic type-checking for the ramified theory of types of Principia
  Mathematica"](https://randall-holmes.github.io/Papers/rttfinal.pdf#page=37) (2011), p. 37: P → Q may ask more of the
  types than Q does. A proof checker that infers Q from P and P → Q has to see to it that Q is not then taken at types
  for which it was not proved.

We do not know of another statement of the law together with the types at which each side can be read, and we have not
made a search that would show there is none.

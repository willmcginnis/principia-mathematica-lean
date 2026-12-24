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
Wherever the identity can be read, it is a theorem in every system of this library with ✱12·1 and ✱12·11.

**That it is true is the easy half.** t'x, t₀'α, t₁'κ and the rest each stand for the class of everything of some one
type. So two of them of the same type are identical at once. What had to be worked out is at which types each side can
be read, and what follows when one side is put for the other.

**The two sides do not always ask the same of κ.** Take ✱63·383, t't₁'κ = t₀'κ. The left side can be read only if κ is a
class of classes, the right side if κ is any class. PM does not mention this on p. 421. It has the reasons where it
defines the signs: t₀'x "is not significant unless x is a class" (p. 419), and t₁'κ is defined by s'κ, which PM explains
for the case that "κ is a class of classes" (p. 420).

**"May be put for" then has two senses, and they go in opposite directions.** Call the side that asks for more the
longer one, as t't₁'κ is here.

| | What may be put for what | The other way |
|---|---|---|
| In a formula, at given types of its letters | the shorter for the longer. What could be read still can, and the two formulas are equivalent | the new formula may be one that cannot be read at these types |
| In a theorem, asserted for all types at which it can be read | the longer for the shorter. A theorem gives a theorem | the new formula is proved only for the types at which the longer side can be read. At others it may fail |

For example, t't₁'κ ∼∈ 1, "the type of t₁'κ has not just one member", is a theorem, if we grant with PM that there is
something of every type. t₀'κ ∼∈ 1 is not. Of a class κ of individuals it says that there is not just one individual,
and PM says that it cannot prove this (pp. 351 and 352).

**PM's letters settle a part of this.** Small Greek letters stand for classes (p. 5). So in ✱63·19, t't₀'α = t'α,
nothing is lost: the letter already says what the left side asks for. In ✱63·383, ·41 and ·42 a condition is lost, for a
Greek letter does not say that κ or λ is a class of classes, or of classes of classes. The two places in ✱64 where PM
names these propositions are [not affected](#pms-own-use-of-it).

| | |
|---|---|
| When can tᵐ'tₙ'κ be read (m not 0)? | Just when κ is a class to the depth n + 1: for n = 0 a class, for n = 1 a class of classes, and so on. The identity on p. 421 can be read just then, too. |
| When can its right side be read? | tᵐ⁻ⁿ'κ always. tₙ₋ₘ'κ, or t₀'κ if m = n, when κ is a class to the depth n − m + 1. |
| And if the suffix stands first, as in tₘ'tⁿ'κ? | Then both sides ask for the same. Each may be put for the other in both senses. |

κ is a *class to the depth* d if it is a class of classes of … , with "class" d times. At least d is meant: a class of
classes is also a class to the depth 1. To the depth 0, anything will do. *Can be read*, *kind* and *true* are used as
[on the page on ✱63 to ✱65](SIGNIFICANCE_63_65.md). "Theorem" and "true" mean: for all *admissible* values of the
letters, as defined there. All this goes by [the types that this library gives to the
signs](SIGNIFICANCE.md#what-each-sign-asks-of-its-parts). We took them from PM, and nothing here can confirm them.

**Nothing of ✱63 to ✱65 counts as proved by this**, and orders are not treated. This is claim B18 of
[PM_CLAIMS.md](PM_CLAIMS.md). The Lean file is `PM/Types/IndexArithmetic.lean`. None of its declarations uses an axiom
of Lean.

## Any row of t, t₀ and t₁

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

PM introduces κ as a class of classes (p. 420). In t₂'κ (✱63·05, ·392, ·68) it has to be a class of classes of classes.

## One word for another

Let v and w be words with one sum, and let w ask for no more than v.

**In a formula, w may be put for v.** This holds for every formula that these signs can write. What could be read still
can, and the new formula is equivalent to the old (`replace_word`). For a letter x nothing less will do: if w'x can be
read in every formula in which v'x can, then the sums are equal, and w asks for no more than v (`replace_iff`). So each
may be put for the other just when they have one sum and ask for the same (`replace_both`).

**In a theorem, v may be put for w.** If a formula with w'x is true wherever it can be read, so is the formula with v'x
(`everywhere_of_replace`). For where the second can be read, the first can too, and the two are equivalent. From v to w
one gets less: the formula with w'x is then proved only for the types at which the one with v'x can be read
(`true_of_replace`). PM warns of such steps in Volume II (p. 35).

*Two examples of the difference, with ✱63·383.*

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

*Shortening without loss.* Every word can be replaced, in both senses, by a power of t alone, by a suffix alone, or by a
power of t before one suffix, so t't₁'t't₁'κ by t't₁'κ (`reduced_same`).

*The empty word.* A word has at least one step. With none its sum would be 0, like that of t₀, but t₀'α = α is not true
wherever it can be read. It is false of Λ (`check_empty_word`).

### PM's own use of it

In Volume I we found ✱63·383, ·41 and ·42 cited in ✱63 itself and in two Dem.s of ✱64, those of ✱64·32 and ✱64·33 (p.
432). There PM passes

- from t't₂'α = t't₂'β to t'α = t'β, and
- from t't₁'α = t't₂'μ to t'α = t₀'μ.

The first formula of each pair asks for more than the second. For ✱64·32 the letters have to be classes of classes of
classes in the first, and may be anything in the second (`check_dems64`).

These are examples of why the condition does no harm. Each step is an equivalence, and an equivalence is read at one set
of types for both its members: this is the first sense, a formula at given types, and there the shorter side may be put
for the longer. The condition shows in the result. ✱64·32 as a whole can be read only of classes of classes of classes,
though PM's letters α and β do not say so. One cannot use it for classes of individuals. For these PM has ✱64·3, in
which there is no t₁ or t₂.

## PM's chains

"The above four propositions, together with four similar ones … give transformations which enable us to express any
relation of type, as between class and members or members of members or etc., that is likely to occur in practice" (p.
421). These are ✱63·5 to ✱63·57, equivalences such as

> ✱63·52. α ∈ t₁'λ . ≡ . α ⊂ t₂'λ . ≡ . λ ⊂ t²'α . ≡ . t'α = t₁'λ . ≡ . t²'α = t₀'λ

Each member compares a word before one letter with a word before another. When it can be read depends on two things
(`Atom.compat`):

1. *The distance.* The one letter has to be a certain number of types above the other. In ✱63·52, λ is two types above
   α. The number is the difference of the two sums, and for ∈ one more step t is counted on the left.
2. *The depth.* Each letter has to be a class as deep as the word before it asks.

If the members of a chain ask for one distance, then the chain, whatever its indices, is true wherever it can be read.
It can be read just when the letters have that distance and are deep enough for every member (`Atom.chain`). So the
analogues for t³ and t₃ hold, which PM says it will assume.

Lean checks that the members of each chain ask for one distance in the 20 propositions of ✱63 that are chains or
implications of this sort (`laws63_diff`; that they are the propositions of [the
table](SIGNIFICANCE_63_65.md#63-relative-types-of-classes), `laws63_table`). So where one member can be read, another
can just when the letters are deep enough for that other one (`chains63_next`). Often the distance gives the depth
already. In ✱63·5, α is one type above x, so α is a class. In the other cases a member can ask for more depth than
another member and the distance give:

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

The third column goes by p. 5, where a small Greek letter stands for a class and no more is said.

This is the difficulty with the reference to ✱63·39 in the proof of ✱63·391 ([three
citations](SIGNIFICANCE_63_65.md#three-citations-of-which-a-part-is-used)): its first member cannot be read at all the
types at which the other two can.

**With products, or about three things.** ✱63·2, ·23, ·38, ·384 and ·4 have a product on one side or both, and ✱63·17
and ·182 pass from two comparisons to a third. For these seven too, what follows is true wherever it can be read. Where
all that is supposed can be read, it can be read just when its letters are deep enough (`products63_next`). In ✱63·4,

> α ∈ t₀'κ . κ ∈ t₀'λ . ⊃ . t₀'α = t₁'κ = t₂'λ

the right side asks that α be a class, which the left does not. In ✱63·384 it is the left side that asks for more, as in
✱63·39. In the other five each side can be read where the other can, except that the right sides of ✱63·17 and ·182
leave out one of the three letters. PM says of ✱63·2 to ·23 that they "can obviously be extended to t³'x, etc." (p.
424). The proof covers this: it is for any indices (`Atom.next_of`, `Atom.true`).

If x is d types above y, and y is e above z, then x is d + e above z (`Above.trans`). And p. 420 says of things in the
types of the series t'x, t²'x, … : "we can express the type of either of our two objects by means of its relation to the
other object". That is so for any two things of which one is some number of types above the other. x is b − a types
above y just when tᵃ⁺¹'x = tᵇ⁺¹'y can be read. Powers of t are enough, and they ask for no depth (`above_iff`).

## The double indices of ✱64

✱64 writes t₀₀'α for t'(t₀'α ↑ t₀'α), and in general puts any two indices or suffixes before the two sides of ↑: tᵐⁿ,
tₘₙ, tₘⁿ and ᵐtₙ (p. 429). In each of the two places the arithmetic is that of ✱63, and the places do not affect each
other (`compat_double`). So if c stands for an index or a suffix after them, it is added in both places: ✱64·312, t²²'x
= t¹¹'t'x = t₀₀'t²'x, is a case, and so are ✱64·31, ·311 and ·313. This holds for all integers a, b and c, again
wherever the left side can be read (`double_add`, `laws64_table`). A double index asks for the greater of the two depths
(`deep_double`).

On p. 431 PM uses t₀'tₛⁱ'α = tₛⁱ'α, "where i and s are some index and suffix which have been defined". This holds, and
can be read just when the right side can, whether one index or a double one is meant (`index_add`, `double_t0`).

## What is not covered

- **The other 24 of the 64 propositions of ✱63 in [the table](SIGNIFICANCE_63_65.md#63-relative-types-of-classes)**
  (`check_rest63`), because they have other signs in them: ι in ✱63·101 and ·61 to ·64; s in ·31, ·32 and the second
  part of ·34; Cl in ·65 to ·68; ∃! in ·16, ·18, ·181 and ·382; −, ∪ or an apparent variable in ·1, ·102, ·106, ·11, ·14
  and ·3. The table has their kinds at the indices that PM prints. Nothing is said of the analogues for t³ and t₃.
- The six of ✱63 with a general φ or f. They are [on the other
  page](SIGNIFICANCE_63_65.md#the-six-with-a-general-φ-or-f).
- The chains of ✱64 between double indices and memberships (✱64·3, ·32 to ·34), as chains. Their members are treated one
  by one, by `compat_double` and `compat_words`. Of the rest of ✱64 only ·31 to ·313 are treated here, and nothing of
  ✱65.
- The places in Volumes II and III where PM uses the law, or an analogue that it says it would assume. We have not
  looked for them.

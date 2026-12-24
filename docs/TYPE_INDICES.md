# The arithmetic of type indices in ✱63

[← back to the documentation](README.md)

*Principia* (PM) writes t'x for the type of x, t₀'α for the type of the members of a class α, and t₁'κ for the type next
below that (✱63·01, ·02, ·03). It writes t²'x for t't'x, t₂'κ for t₁'t₁'κ, and so on. On p. 421 it gives a law for these
indices:

> We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices, so that tᵐ'tₙ'κ = tᵐ⁻ⁿ'κ or
> tₙ₋ₘ'κ according as m or n is the greater.

PM proves some cases, up to t² and t₂, and says of the rest: "It is obvious that the analogues of the above propositions
will hold for t³ and t₃, t⁴ and t₄, etc. We shall not prove these analogues, but if occasion arises we shall assume
them" (p. 426).

**The law is right.** Lean proves it for all indices and suffixes, in every system with ✱12·1 and ✱12·11: wherever the
identity can be read, it is a theorem for all admissible values of the letters.

**Its two sides do not always ask the same of κ.** PM does not say so here, though it has the reason on p. 419: t₀'x "is
not significant unless x is a class". Take ✱63·383, t't₁'κ = t₀'κ. The left side can be read only if κ is a class of
classes. The right side can be read of any class. So the law shortens a formula rightly, but a condition on κ can be
lost.

| | |
|---|---|
| When can tᵐ'tₙ'κ be read (m not 0)? | Just when κ is a class to the depth n + 1: for n = 0 a class, for n = 1 a class of classes, and so on. The identity on p. 421 can be read just then, too. |
| When can its right side be read? | tᵐ⁻ⁿ'κ always. tₙ₋ₘ'κ, or t₀'κ if m = n, when κ is a class to the depth n − m + 1. |
| And if the suffix stands first, as in tₘ'tⁿ'κ? | Then both sides ask for the same, and nothing is lost. |
| May one side be put for the other in a formula? | The shorter for the longer, always: what could be read still can, and the two formulas are then equivalent. The longer for the shorter, in every formula, only if both ask for the same. |

*Can be read*, *kind*, *true* and *admissible* are used as [on the page on ✱63 to ✱65](SIGNIFICANCE_63_65.md): a formula
can be read if the types of its parts fit together, by [the types that this library gives to the
signs](SIGNIFICANCE.md#what-each-sign-asks-of-its-parts). We took these from PM, and nothing here can confirm them. κ is
a *class to the depth* d if it is a class of classes of … , with "class" d times. At least d is meant: a class of
classes is also a class to the depth 1. To the depth 0, anything will do.

**Nothing of ✱63 to ✱65 counts as proved by this**, and orders are not treated. This is claim B18 of
[PM_CLAIMS.md](PM_CLAIMS.md). The Lean file is `PM/Types/IndexArithmetic.lean`. None of its declarations uses an axiom
of Lean.

## Any row of t, t₀ and t₁

The law is a case of something simpler. Write any number of t, t₀ and t₁ one after the other, as in t't₁'t₀'κ. Call this
a *word*, and count 1 for t, 0 for t₀ and −1 for t₁.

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

The second, third and fourth rows are those in which something is lost. In PM's numbered cases these are ✱63·19, ·383,
·41 and ·42. (`law421`, `law421_suffix_first`, `need_sup_sub`, `need_sub_sup`, `need_sub_sub`, `need_diffIndex`; for all
integers at once `index_add`.)

The letter κ does not tell how deep it has to be. PM introduces it as a class of classes (p. 420). In t₂'κ (✱63·05,
·392, ·68) it has to be a class of classes of classes.

## One word for another

Let v and w be words with one sum, and let w ask for no more than v. Then w may be put for v in every formula that these
signs can write. What could be read still can, and the new formula is equivalent to the old (`replace_word`). For a
letter x nothing less will do: if w'x can be read in every formula in which v'x can, then the sums are equal, and w asks
for no more than v (`replace_iff`). So each may be put for the other just when they have one sum and ask for the same
(`replace_both`).

*An example of a loss.* Let x be an individual and κ a class of individuals. x ∈ t₀'κ can be read. x ∈ t't₁'κ cannot: it
asks that x be a class, and κ a class of classes (`check_lost`).

*What it means for proofs.* Let something be proved of t't₁'κ, for all types at which it can be read. Then the law gives
the same of t₀'κ, but only for those types (`true_of_replace`). An example is ∃!t't₁'κ, "the type of t₁'κ is not empty".
It is true wherever it can be read, since t₁'κ is a member. ∃!t₀'κ, which is ✱63·18, can also be read of a class κ of
individuals. There it says that there is an individual, and this is not a theorem of every system
([why](SIGNIFICANCE_63_65.md#three-propositions-that-say-that-something-exists)). So it does not follow from the first
by ✱63·383 (`check_loss_of_truth`). PM warns of such steps in Volume II (p. 35).

*Shortening without loss.* Every word can be replaced, both ways, by a power of t alone or by a power of t before one
suffix, so t't₁'t't₁'κ by t't₁'κ (`reduced_same`). By a single index it can always be replaced one way.

*The empty word* is left out of all this. Its sum is 0, like that of t₀, but t₀'α = α is not true wherever it can be
read. It is false of Λ (`check_empty_word`).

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

All members of one chain ask for the same distance. Lean checks this for the 20 propositions of ✱63 that are chains or
implications of this sort (`laws63_diff`; that they are the propositions of [the
table](SIGNIFICANCE_63_65.md#63-relative-types-of-classes), `laws63_table`). The depth can differ from member to member.
In ✱63·52, α ⊂ t₂'λ asks that α be a class, and the other four members do not. So where one member can be read, another
can just when the letters are deep enough for that other one (`chains63_next`):

| Proposition | Members that ask for more depth than another member of the chain does |
|---|---|
| ✱63·39, t₁'κ = t₁'λ . ≡ . t₀'κ = t₀'λ . ≡ . t'κ = t'λ | the first asks for classes of classes, the second for classes, the third for nothing |
| ✱63·392, the same with t₂, t₁ and t₀ | one deeper each: 3, 2 and 1 |
| ✱63·51, ✱63·54 | α ⊂ t₁'κ, and t₀'α = t₁'κ: α has to be a class |
| ✱63·52, ✱63·57 | α ⊂ t₂'λ, and t₀'α = t₂'λ: α has to be a class |
| ✱63·55 | t₁'κ = t₂'λ asks for a class of classes κ, and t₀'κ = t₁'λ for a class κ |
| ✱63·37, ·371 and the implications ·33, ·35, ·36, ·361 | the side with the lower index, and β ⊂ t₀'α in ·371 |
| ✱63·21, ·22, ·381, ·391, ·5, ·53, ·56 | none: every member can be read where another can |

This is the difficulty with the reference to ✱63·39 in the proof of ✱63·391 ([three
citations](SIGNIFICANCE_63_65.md#three-citations-of-which-a-part-is-used)): its first member cannot be read at all the
types at which the other two can.

If x is d types above y, and y is e above z, then x is d + e above z (`Above.trans`). This is the step of ✱63·4. And p.
420 says of things in the types of the series t'x, t²'x, … : "we can express the type of either of our two objects by
means of its relation to the other object". That is so for any two things of which one is some number of types above the
other. x is b − a types above y just when tᵃ⁺¹'x = tᵇ⁺¹'y can be read. Powers of t are enough, and they ask for no depth
(`above_iff`).

## The double indices of ✱64

✱64 writes t₀₀'α for t'(t₀'α ↑ t₀'α), and in general puts any two indices or suffixes before the two sides of ↑: tᵐⁿ,
tₘₙ, tₘⁿ and ᵐtₙ (p. 429). In each of the two places the arithmetic is that of ✱63, and the places do not affect each
other (`compat_double`). So if c stands for an index or a suffix after them, it is added in both places: ✱64·312,
t²²'x = t¹¹'t'x = t₀₀'t²'x, is a case, and so are ✱64·31, ·311 and ·313. This holds for all integers a, b and c, again
wherever the left side can be read (`double_add`, `laws64_table`). A double index asks for the greater of the two depths
(`deep_double`).

## What is not covered

- Words with other signs in them: ι in ✱63·101, ·61 to ·64, s in ✱63·31, ·32 and the second part of ·34, Cl in ✱63·65 to
  ·68. For these propositions [the table](SIGNIFICANCE_63_65.md#63-relative-types-of-classes) has the kinds at the
  indices that PM prints, and nothing is said of the analogues for t³ and t₃.
- ∃!t₁'κ (✱63·382) and its analogues, which depend on whether there is something of the type.
- The equivalences of ✱64 between double indices and memberships (✱64·3, ·32 to ·34), as chains. Their members are
  treated one by one, by `compat_double` and `compat_words`.
- The places in Volumes II and III where PM uses the law, or an analogue that it says it would assume. We have not
  looked for them.

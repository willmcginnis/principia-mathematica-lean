# At which types ✱63 to ✱65 can be read

[← back to the documentation](README.md)

✱63 to ✱65 of *Principia* (PM) express types relative to other types: t'x is the type of x, and t₀'α that of the members
of α. They do not give a complete assignment of types to the letters of each formula. For 109 of their 115 propositions
[a table](#63-relative-types-of-classes) here says which types of the letters are necessary and sufficient for the
formula to be read, and whether it is then true. Lean computes the types, and its kernel checks that they are right. The
other six have a general φ or f. They carry PM's step from "true" to "of the same type", and are treated [one by
one](#the-six-with-a-general-φ-or-f).

**Words used below.** A *kind* is a type of terms, or the classes of things of a kind (Cls τ), or the relations of
things of one kind to things of another (Rel τ σ). τ, σ and υ stand for any kinds, equal or not. A formula *can be read*
at given kinds if its parts then fit together. PM's *real* letters are the free ones, its *apparent* letters the bound
ones. *True* means: a theorem in every proof system of this library with ✱12·1 and ✱12·11, for all admissible values of
the letters. Values are *admissible* if every letter, even one absent from the formula, has a value, and if the system
proves of the value of each letter for a class or a relation that it is identical with one given by a predicative
function. So PM would have it: typically ambiguous formulae "must not be admitted unless every significant
interpretation is true" (Vol. II, p. 12).

**What is proved**

1. *The six.* ✱63·13 is φx . φy . ⊃ . y ∈ t'x. PM's condition is that φẑ, if it is typically ambiguous, "should receive
   the same typical determination for x and for y": the types that it leaves open are to be settled, both times in the
   same way. If φx and φy are values of φẑ under one determination, y ∈ t'x can be read and is true. If they are values
   under two, y ∈ t'x can be read just when the two give ẑ one kind. For φx . ∼φy (✱63·104) it is the same. PM's ✱63·107
   infers φy from (x) . φx and f(φy). In our reading, if (x) . φx is a theorem and φy is a value under the same
   determination, φy is a theorem for the same admissible values. To keep only the kind of ẑ is not enough
   ([example](#what-63107-needs)).
2. *The 109.* For 109 transcribed propositions Lean checks which kinds of the real letters are necessary and sufficient
   for the formula to be read, and that they settle the kinds of its apparent letters. Each can be read at some kinds,
   and 106 are true wherever they can be read. For ✱63·18, ✱63·181 and ✱63·382 the system proves each equivalent to ∃!V
   at the type in question. PM takes the existence that ✱24·52 asserts to be implicit in the use of a real variable (p.
   239).
3. *✱65.* Its eleven propositions are about "typically ambiguous symbols" (p. 434). Each occurrence of such a symbol may
   have a type of its own. Provided occurrences of the same type have the same value, all eleven propositions are true
   wherever they can be read. In ✱65·15 the R's of the two identities may then differ in type
   ([below](#65-one-symbol-with-several-determinations)).
4. *Three citations.* The Dem.s of ✱63·391, ✱64·62 and ✱64·63 each cite a proposition for a part of it. That part can be
   read at all the types they need, and the whole cannot ([below](#three-citations-of-which-a-part-is-used)).

PM's law for the indices of t, tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ with suffixes counted as negative (p. 421), is proved for all indices on
[a page of its own](TYPE_INDICES.md), with the types at which each side can be read.

**What this rests on**

- *The types that this library gives to the signs*, listed in
  [SIGNIFICANCE.md](SIGNIFICANCE.md#what-each-sign-asks-of-its-parts). We took them from PM. Nothing on this page can
  confirm them: if a rule there is not PM's, neither is what follows from it here.
- *Our reading of "typical determination"*, for which ✱63 has examples and no definition ([below](#pms-condition)).
- *The transcription.* Lean checks the formulas as they stand in the Lean file. That they are PM's it cannot check. They
  were compared with the text by a program and by eye ([below](#how-to-read-the-table)).
- *No orders.* Nothing is said about them here, nor in the rest of the pilot, the work that
  [SIGNIFICANCE.md](SIGNIFICANCE.md) describes and this page extends.

**What it adds to the rules.** The rules say sign by sign what fits together. Worked out here is which kinds a whole
formula allows, whether its real letters settle the rest, whether one side of it allows more than another, and where an
inference fails. All this is about symbols. PM says of its own propositions on types that they "acquire their importance
largely from the fact that they can be interpreted as dealing with the symbols rather than directly with the objects
denoted by the symbols" (Vol. II, p. 35).

These results concern the significance and truth of the transcriptions. The project counts no proposition of these
chapters as formalized ([PROGRESS.md](PROGRESS.md)). The proofs for 93 of the 109 repeatedly use one fact: t'x, t₀'α,
t₁'κ and the others stand, wherever they can be read, for the class of everything of their kind. Beside it they use
rules for sums, products, subrelations and witnesses.

The Lean files are `PM/Types/RangeOfSignificance.lean` (the six), `PM/Types/Star63To65.lean` (the table),
`PM/Types/Star63To65Notes.lean` (definitions, ✱65, citations), and `PM/Types/KindConditions.lean` and
`PM/Types/TrueByShape.lean` (the two checks). None of their declarations uses an axiom of Lean. This is part of claim
B17 of [PM_CLAIMS.md](PM_CLAIMS.md).

## The six with a general φ or f

φ and f are written with the signs of [this table](SIGNIFICANCE.md#what-each-sign-asks-of-its-parts), and what is proved
holds for every φ and f that these signs can write. The third column has PM's condition: x and y are put for ẑ under one
typical determination of φẑ. The fourth is about φx and φy in one formula of ours, where all but the kind of ẑ has one
determination already. There φẑ has to *fix the kind of z*: once all its other letters and signs have their kinds, it
can be read for one kind of z at most. The words are explained below the table.

| No. | As printed | With PM's condition | In one formula | In Lean |
|---|---|---|---|---|
| ✱63·13 | φx . φy . ⊃ . y ∈ t'x | If φx and φy are values of φẑ under one determination, y ∈ t'x can be read and is true. Under two, it can be read just when both give ẑ one kind. | If φẑ fixes the kind of z and φx . φy can be read, y ∈ t'x can be read and is true. | `values_of_one`, `values_of_two`; `same_type`, `same_type_iff` |
| ✱63·104 | φx . ∼φy . ⊃ . y ∈ t'x | The same. | The same, with φx . ∼φy for φx . φy. | `values_of_one`; `same_type` |
| ✱63·12 | φx ∨ ∼φx . ⊃ : φy ∨ ∼φy . ≡<sub>y</sub> . y ∈ t'x | Suppose φx is a value under a given determination, and everything in y keeps its kinds under it. Then φy is a value under it just when y ∈ t'x can be read. | If φẑ fixes the kind of z and φx can be read, φy can be read just when y ∈ t'x can. | `range_of_one`; `range_is_type` |
| ✱63·107 | (x) . φx : f(φy) : ⊃ . φy | If (x) . φx is a theorem under a determination of φẑ, and φy is a value under the same one, φy is a theorem under it. | If (x) . φx is a theorem, φẑ fixes the kind of its argument, and φy occurs in a formula that can be read, φy is a theorem. | `true_value`, `true_part_of_one`; `true_part`, `everywhere63_107` |
| ✱63·108 | f(y ∈ t'x) . ⊃ . y ∈ t'x | | If y ∈ t'x occurs in a formula that can be read, it is a theorem. | `use63_108`, `true_type_part` |
| ✱63·109 | f(y ∈ t₀'α) . ⊃ . y ∈ t₀'α | | If y ∈ t₀'α occurs in a formula that can be read, it is a theorem. | `use63_109`, `true_member_part` |

In ✱63·107 all values of the letters are kept, too: what is a theorem for some admissible values gives a theorem for the
same values. `true_type_part` and `true_member_part` have ✱63·108 and ✱63·109 as in PM's hints, from ✱63·107 with
✱63·102 and ✱63·1. They need one more letter for the apparent variable, of the kind of x, or of the kind of the members
of α.

**Names of letters.** One letter z of φẑ is marked, and it is free there. The apparent letters of φẑ have names of their
own: none of them is also free in φẑ, or occurs in what is put for z. PM does not need this rule, "there is no logical
necessity to use different letters" (p. 18). Here it matters, because an assignment gives one kind to one name
(`check_bound_names`).

### PM's condition

"It is necessary to the use of this proposition", PM says of ✱63·13, "that, if φẑ is a typically ambiguous function, it
should receive the same typical determination for x and for y. For example, we have always x = x and y = y; but we must
not regard these as values of one function ẑ = ẑ, because such a function is typically ambiguous. On the other hand, x =
a and y = a are values of one function ẑ = a, because here the presence of a renders the function typically determinate"
(pp. 420 and 421). So an ambiguous function may be used, once it has a determination, and the same one both times.

**Determination and value.** A *determination* of φẑ (`Determination`) settles what the formula leaves open: the kind of
ẑ, those of the apparent letters, and those of its V, Λ, 1, 2 and ι. The other letters keep the kinds they have. φx is a
*value* of φẑ under a determination (`Value`) if x is of the kind that this gives to ẑ, and everything in x keeps its
kinds. Then φx itself can be read under the determination (`Value.compat`). And if x is a letter other than z and
nowhere bound in φẑ, φx is a value under some determination just when it can be read, the real letters keeping their
kinds (`value_iff`). For example, V ∈ V is a value of ẑ ∈ V only if the first V may have another type than the second
(`check_value_univ`).

If φx and φy are values under one determination, x and y are of one kind. So y ∈ t'x can be read, and it is true, as
everything of the kind of x is in t'x (`values_of_one`). With two determinations y ∈ t'x can be read just when the two
give ẑ one kind (`values_of_two`). Which arguments fit a determination follows from our definition and from the rules
for reading t and ∈. That y ∈ t'x is then true is a theorem about t'x.

**When φẑ is settled.** PM's "typically determinate" can be taken in a strong sense and in a weaker one. A third notion
comes from our notation, where a V has a number and an apparent letter has a name, and to each belongs one kind.

- φẑ is *typically determinate* (`Determinate`) if it has one determination at most: when its real letters have their
  kinds, nothing in it is left open. This is how we read PM. "When the meaning has been assigned to a symbolic form and
  a propositional function thereby obtained, all ambiguity of type has vanished" (Vol. II, p. xv). This test is applied
  after deciding which occurrences must have one type. In ẑ ∈ V . a ∈ V the kind of a settles that of ẑ if the two V's
  have one number, and not if each has its own (`check_numbering`). PM's general convention does not require them to
  have one (Vol. II, p. 12).
- It is *determinate in its argument* (`DeterminateArgument`) if all its determinations give ẑ one kind. Something else
  in it may be open.
- It *fixes the kind of z* (`FixesKind`) if it can be read for one kind of z at most, once all its other letters and
  signs have their kinds, the apparent letters too.

Each asks less than the one before. If φẑ has no apparent letter and no V, Λ, 1, 2 or ι, the three are the same
(`determinate_of_fixes`). In general they differ:

| φẑ | typically determinate | in its argument | fixes the kind of z | In Lean |
|---|---|---|---|---|
| ẑ = a; ẑ = t'x ∩ 1; (∃y) . ẑRy | yes | yes | yes | `check_determinate` |
| ẑ = a . ∃!2 | no | yes | yes | `check_couples` |
| ẑ ∈ V; ẑ = 1; (∃w) . w = ẑ | no | no | yes | `check_ambiguous` |
| ẑ = ẑ | no | no | no | `check_fixesKind_examples` |

ẑ = a and ẑ = ẑ are PM's examples, and so are t'x ∩ 1 and 1: the first "is typically definite when x is given, whereas 1
is typically ambiguous" (p. 435). A formula that can be read nowhere, as ẑ ∈ ẑ, has no determination and passes all
three tests (`check_unreadable`). So the theorems also ask, where they need it, that φx or (x) . φx can be read.

For ✱63·13 and ✱63·104, whose conclusion is about types, it is enough that φẑ is determinate in its argument: then
nothing has to be asked about the determinations (`values_of_determinate`). ✱63·107 is about truth, and there more is
needed.

### What ✱63·107 needs

The step from (x) . φx to φy is right if φy is a value of φẑ under the same determination (`true_value`). Every sign of
φẑ then keeps its type. A typically determinate φẑ that can be read has only one determination. To be determinate in its
argument is not enough. Take z = a . ∃!2. The kind of z is settled by a, but the type of 2 is open. Let a be the only
individual.

- If 2 is the class of couples of classes of individuals, there are couples, since Λ and V are two such classes. Then
  (z) . z = a . ∃!2 is a theorem, and a = a . ∃!2 is one.
- If 2 is the class of couples of individuals, there are none. Then ∼(a = a . ∃!2) is a theorem.

In both cases a is of the kind of ẑ. So from (z) . φz with the first determination one may not go on to φa with the
second (`check_couples`). The proof uses the variables of the structure `oneModel`, with one individual. In every
library system over these variables with ✱12·1 and ✱12·11 the first two assertions are theorems for all admissible
values, and the negation in the second case is a theorem for all values. PM would speak of two functions: "if a symbolic
form contains symbols of ambiguous type it represents different propositional functions according as the types of its
ambiguous symbols are differently adjusted" (Vol. II, p. xv).

In one formula of ours every sign has one kind throughout. There ✱63·107 can fail in another way, if φẑ does not even
fix the kind of z. Take ∃!−ι'ẑ for φẑ, "there is something besides z", and p ∨ ∼p for f(p). If there is only one
individual, φz is true of every class of individuals and false of the individual. So from (x) . φx for classes one may
not go on to φy for an individual, though φy is significant (`not_true_part`). Here x and y are of different kinds, so
this is not a case that PM's condition allows.

### What our notation builds in

If z occurs in neither x nor y and φx . φy can be read as one formula, the two φ's have one determination already, but
for the kind of ẑ (`values_in_one_formula`). So from x ∈ V . y ∈ V we may go on to y ∈ t'x, because the two V's are one.
If each V has a number of its own, or if the second φ has another apparent letter in the place of w in (∃w) . w = ẑ, φx
. φy can be read where y ∈ t'x cannot (`check_two_determinations63_13`).

For two different letters x and y that do not occur in φẑ, the step from φx . φy to y ∈ t'x is right for all kinds of x
and y if and only if φẑ fixes the kind of z (`same_type_iff`; with one letter for both it is always right,
`check_one_letter`). This is little more than the definition. What it adds is that φx can be read just when φẑ can be
read of things of the kind of x (`compat_at`). Given a checked list of the kinds at which φẑ can be read, with z first,
no letter listed twice and no number of an ambiguous sign listed twice, `fixesKind_iff` decides whether φẑ fixes the
kind of z under every assignment. `determinate_of_settled` is a test for its being typically determinate.

### The truth of φx and φy

For the conclusion of ✱63·13 and ✱63·104, with PM's condition, it is enough that φx and φy are significant. PM derives
✱63·13 from ✱63·12, whose hypothesis φx ∨ ∼φx is true whenever it is significant, and p. 420 says it in words: "if 'φa'
is significant, then the range of significance of the function φẑ is the type of a". PM's proof of ✱63·104 goes another
way and uses the truth of φx and of ∼φy. Its hint cites ✱63·101 and ✱13·14: by the second they give x ≠ y, so y is in
−ι'x, and by the first that is a part of t'x. Ours does not follow that proof.

For ✱63·107 the truth of (x) . φx is needed. That of f(φy) is not.

### Where PM uses them, and what is not covered

Besides the six themselves, PM cites, in ✱63 to ✱65, ✱63·12, ✱63·13 or ✱63·108 in the proofs of ✱63·16, ✱63·19, ✱64·2,
✱64·231, ✱65·13 and ✱65·2, for example with xẑy for φẑ in ✱64·2. In each the function is typically determinate (`uses`,
`check_uses`).

- φ and f are not letters here, so nothing is said of formulas such as (φ) . φx, nothing of functions that these signs
  cannot write, and nothing of the order of φẑ.
- f(φy) is a formula in which φy occurs. A function of propositions in general might ignore its argument, and then f(φy)
  would show nothing about φy.
- As implications the printed ✱63·12, ·13, ·104, ·108 and ·109 are true wherever they can be read, since their
  conclusions are, whatever φ and f may be (`everywhere63_12`, `everywhere63_13`, `everywhere63_109`). That is little.
  The table above has the content: it shows when the significance of one formula guarantees that of another.

## ✱65: one symbol with several determinations

"Throughout this number, R and α do not stand for proper variables, but for typically ambiguous symbols" (p. 434). Such
a symbol need not have one type wherever it occurs. Volume II says so in general: "it must not be assumed, unless
required by the conditions of significance, that it is to receive the same typical determination in each case" (p. 12).

So in the eleven propositions of ✱65 each occurrence of the ambiguous symbol (β in ✱65·13, γ in ✱65·14, R in the others)
gets a letter here, with a kind and a value of its own. Of the values one thing is asked: occurrences of one kind have
one value. We take this as a condition on what stands for the ambiguous symbol. With it the eleven are true wherever
they can be read (`occurrences_true`). Without it ✱65·14 is not a theorem for all admissible values: its two γ's must be
of one kind, but one might be V and the other Λ (`check_one_value`). If one letter is put for all the occurrences, they
become the formulas of the table (`check_occurrences_rows`).

In ten of the eleven the formula itself requires one kind for all the occurrences (`occurrence_kinds`). ✱65·15 does not:

> x ∈ t₀'α . ⊃ . R(x) = R<sub>α</sub> . R(x<sub>y</sub>) = R<sub>(α, y)</sub>

The conclusion is a product of two identities. The R of the first relates classes of things of x's kind to things of any
kind υ. That of the second relates them to things of the kind of y. So the two may be different relations
(`check_two_determinations65_15`, `everywhere65_15`). The table gives this reading first, and after it the narrower one,
with a single relation R.

## Three propositions that say that something exists

✱63·18, ∃!t₀'α, says that there is something of the type of α's members. ✱63·382 says it with t₁'κ, and the third member
of ✱63·181 with t₀'α ∩ t₀'β. For all admissible values the system proves each equivalent to ∃!V, which is ✱24·52, at the
type in question (`exists63_18`, `exists63_382`, `exists63_181`).

- For classes and for relations ∃!V is a theorem: the universal class, and the universal relation, supply a witness
  (`exists_univ_cls`, `exists_univ_rel`).
- For things of any kind it is one if one of them is given (`exists_univ`). In a model without individuals the three are
  false, with classes of individuals for α and β and a class of such classes for κ (`not_everywhere_thing`).

PM draws a line at the same place: "For the lowest type, we can only prove the existence of at least one object: this is
proved in ✱24·52. For the next type, we can prove the existence of at least two objects, namely Λ and V" (p. 351). And
it says beside ✱24·52 where the first comes from: "The assumption that there is something is involved in the use of the
real variable, which would otherwise be meaningless" (p. 239). In the library a class α can be given without a member of
its type being given, and so the assumption stays as a condition.

PM has ✱63·18 from ✱63·1, (x) . x ∈ t₀'α, by ✱10·25. Both can be read of the same α. The Dem.s of ✱63·383, ✱63·4, ✱63·41
and ✱64·12 cite ✱63·18. These propositions themselves need nothing to exist: they are marked "shape" in the table.

## Three citations of which a part is used

If p and p ⊃ q are true whenever they are significant, we may infer q only at types at which p can be read
([SIGNIFICANCE.md, "Inference"](SIGNIFICANCE.md#inference)). PM warns of this in Volume II (p. 35). In three Dem.s of
✱63 and ✱64 the proposition cited has several parts, and one of them cannot be read at all the types at which the
conclusion can. The part that is used can.

| Proved | Can be read of | Cites | which as a whole can be read only of | The part used | In Lean |
|---|---|---|---|---|---|
| ✱63·391, t'x = t'y . ≡ . t²'x = t²'y | x and y of any one kind | ✱63·39, with t'x and t'y for κ and λ | x and y that are classes, because of t₁'t'x | ✱63·37, t₀'κ = t₀'λ . ≡ . t'κ = t'λ | `cites63_391` |
| ✱64·62, D'P ∈ t'D'Q . ᗡ'P ∈ t'ᗡ'Q . ≡ . P ∈ t'Q . ≡ . t'P = t'Q | any two relations of the same two kinds | ✱64·231 | relations within one kind, because of C'P ∈ t'C'Q | the part about D'P and ᗡ'P | `cites64_62` |
| ✱64·63, D'P ∈ t'α . ᗡ'P ∈ t'β . ≡ . t'P = t'(α ↑ β) . ≡ . P ∈ t'(α ↑ β) | α: Cls τ, β: Cls σ, P: Rel τ σ | ✱64·231, with t₀'α ↑ t₀'β for Q | the same | the same | `cites64_63` |

PM often cites a whole number for one part of it. And it says on p. 429 that only the last part of ✱64·231 requires
homogeneous relations: this "is not required by the rest of the proposition". We take this to mean that the rest may be
used without it, as in ✱64·62 and ✱64·63. These three were found by reading the Dem.s of the three chapters, and we
found no others. No program looked for them, since each depends on what is put for the letters of the proposition cited.

## How to read the table

- *It can be read just when* gives a kind for each real letter. In square brackets are the kinds of the apparent
  letters, that is, of those bound in the formula (`check_table_letters`). They follow from the others. Both are proved:
  under which assignments to all the letters the formula can be read, and for which kinds of the real letters there are
  kinds for the rest (`table_kinds`, `Row.RightKinds`). Every formula can be read at some kinds (`table_readable`). In
  ✱63·64 the sign ι is typically ambiguous too, and is settled by β. PM's rule in Volume II is that when the types of
  the real variables and of the constant symbols are assigned, those of the apparent variables "will then be completely
  determinate" (p. xv).
- PM's small Greek letters stand for classes, and its capitals for relations (p. 5). The signs alone do not say so, and
  the table goes by the signs. In one row this changes the condition: in ✱65·3 the signs allow any β. The row gives the
  condition for a class β as well.
- *Sides that ask for something else* are the hypothesis, the conclusion or the members of a chain of equivalences which
  by themselves can be read at other kinds than the whole. Often this is only because of PM's letters: t'α = t'β can be
  read of two individuals, if one does not know that α and β are classes. This too is proved (`table_kinds`).
- *True*: "shape" means that the formula passes a test of its shape alone (`Form.sure`). An implication marked "shape"
  is true because its conclusion is, whatever its hypothesis says. "Law" means that the formula does not pass the test,
  and is proved from propositions of the library. "≡ ∃!V" means that the system proves it equivalent to ∃!V at the type
  in question ([above](#three-propositions-that-say-that-something-exists)). None is left unsettled (`table_true`).
- *PM on this* has selected remarks of PM about the proposition. It is blank where we found none. General remarks are
  below, and are not repeated in the rows.
- PM's braces are written as round brackets. A letter that PM prints twice has one kind throughout a row; only for the R
  of ✱65·15 the row gives two kinds first. a = b = c is a = b . b = c, and p . ≡ . q . ≡ . r is the product of its two
  links.

The formulas in the Lean file were compared sign by sign with the ebook's by a program
(`scripts/significance_table.py`), and by eye with page images of the 1910 print, pp. 421 to 436. The program keeps the
brackets and the main connective. It also has the places where the ebook differs from the print: ✱64·23, ✱64·32, ✱64·5
and ✱65·15. The page numbers are those of the print. The authors' published errata have nothing on these pages.

**What PM says of many of them at once**

- On what ✱63 can express: "given any two objects which are members of any one of the following: the type of x, the type
  of the classes to which x belongs, the type of the classes to which these classes belong, and so on, we can express
  the type of either of our two objects by means of its relation to the other object" (p. 420).
- On adding the indices (✱63·383 and ✱63·41 to ·44): "We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count
  suffixes as negative indices, so that tᵐ'tₙ'κ = tᵐ⁻ⁿ'κ or tₙ₋ₘ'κ according as m or n is the greater" (p. 421). The
  table has the cases that PM prints. The two sides of such an identity need not ask for the same: in t't₁'κ = t₀'κ
  (✱63·383) the first can be read of a class of classes only, the second of any class.

On *✱64·24* the table adds something to PM's remark, "This proposition is only significant when R and Q are homogeneous
relations" (p. 432). They have to be relations within the same kind. And this is asked by the second and third member.
The first, R ∈ t'Q, can be read of any two things of one kind.

## ✱63, relative types of classes

<details>
<summary>Show the 64 propositions</summary>

<!-- BEGIN GENERATED 63 by scripts/significance_table.py -->

| No. | p. | As printed | It can be read just when | Sides that ask for something else | True | PM on this |
|---|---|---|---|---|---|---|
| ✱63·1 | 422 | (x) . x ∈ t₀'α | α: Cls τ; [x: τ] |  | shape | "if (x) . x ∈ τ, then τ is a type. For in that case, 'x ∈ τ' is true whenever it is significant"; the type of the members of a null α is "the type to which x belongs when 'x ∈ α' is significant" (p. 419) |
| ✱63·101 | 422 | t'x = t₀'ι'x = ι'x ∪ −ι'x | x: τ |  | shape |  |
| ✱63·102 | 422 | (y) . y ∈ t'x | x: τ; [y: τ] |  | shape | t'x consists of "every y for which there is such a proposition, whether true or false, as 'y = x'" (p. 419) |
| ✱63·103 | 422 | x ∈ t'x | x: τ |  | shape |  |
| ✱63·105 | 422 | α ⊂ t₀'α | α: Cls τ |  | shape |  |
| ✱63·106 | 422 | t₀'α = t₀'−α | α: Cls τ |  | shape |  |
| ✱63·11 | 422 | x ∈ t₀'α . ⊃ . t'x = α ∪ −α = t₀'α | x: τ, α: Cls τ |  | shape | "if x either is or is not a member of α, then the type of x is the type which contains α" (p. 420) |
| ✱63·14 | 422 | (x) . x ∈ α . ⊃ . t₀'α = α | α: Cls τ; [x: τ] |  | law |  |
| ✱63·15 | 422 | t₀'t'x = t'x | x: τ |  | shape |  |
| ✱63·151 | 422 | t₀'t₀'α = t₀'α | α: Cls τ |  | shape |  |
| ✱63·152 | 422 | x ∈ t₀'t'x | x: τ |  | shape |  |
| ✱63·16 | 423 | x ∈ t'y . ≡ . y ∈ t'x . ≡ . ∃!t'x ∩ t'y . ≡ . t'x = t'y | x: τ, y: τ |  | shape | it "is vital to the whole theory of types" (p. 421); "two ranges of significance which overlap are identical, and two different ranges of significance have no member in common" (p. 420) |
| ✱63·17 | 423 | y ∈ t'x . z ∈ t'y . ⊃ . z ∈ t'x | x: τ, y: τ, z: τ |  | shape |  |
| ✱63·18 | 423 | ∃!t₀'α | α: Cls τ |  | ≡ ∃!V | "The assumption that there is something is involved in the use of the real variable, which would otherwise be meaningless" (p. 239, on ✱24·52) |
| ✱63·181 | 423 | α ⊂ t₀'β . ≡ . β ⊂ t₀'α . ≡ . ∃!t₀'α ∩ t₀'β . ≡ . t₀'α = t₀'β | α: Cls τ, β: Cls τ |  | ≡ ∃!V | "two ranges of significance which overlap are identical, and two different ranges of significance have no member in common" (p. 420) |
| ✱63·182 | 423 | α ⊂ t₀'β . β ⊂ t₀'γ . ⊃ . α ⊂ t₀'γ | α: Cls τ, β: Cls τ, γ: Cls τ |  | shape |  |
| ✱63·19 | 423 | t't₀'α = t'α | α: Cls τ |  | shape |  |
| ✱63·191 | 424 | t₀'α ∈ t'α | α: Cls τ |  | shape |  |
| ✱63·2 | 424 | x ∈ t₀'α . α ∈ t₀'κ . ⊃ . t²'x = t'α = t₀'κ | x: τ, α: Cls τ, κ: Cls (Cls τ) |  | shape |  |
| ✱63·21 | 424 | α ⊂ t'x . ≡ . t₀'α = t'x | x: τ, α: Cls τ |  | shape |  |
| ✱63·22 | 424 | α ⊂ t'x . ≡ . x ∈ t₀'α . ≡ . t'x = t₀'α | x: τ, α: Cls τ |  | shape |  |
| ✱63·23 | 424 | α ⊂ t'x . κ ⊂ t'α . ⊃ . t²'x = t'α = t₀'κ | x: τ, α: Cls τ, κ: Cls (Cls τ) |  | shape | "Propositions of the same kind as the above can obviously be extended to t³'x, etc." (p. 424) |
| ✱63·3 | 424 | (α) . α ∈ κ . ⊃ . (x) . x ∈ s'κ | κ: Cls (Cls τ); [α: Cls τ, x: τ] | hypothesis: α: τ, κ: Cls τ | law |  |
| ✱63·31 | 424 | s'(κ ∪ −κ) = s'κ ∪ −s'κ | κ: Cls (Cls τ) |  | shape | the use of ✱10·221 in the Dem. "depends upon the fact that x ∈ s'κ occurs both in (2) and in (3)" (p. 424) |
| ✱63·32 | 424 | t₁'κ = s't₀'κ | κ: Cls (Cls τ) |  | shape | "s'κ (if κ is a class of classes) is of the next type below that of κ" (p. 420) |
| ✱63·321 | 425 | t₁'κ = t₁'t₀'κ = t₀'t₁'κ | κ: Cls (Cls τ) |  | shape |  |
| ✱63·33 | 425 | t₀'κ = t₀'λ . ⊃ . t₁'κ = t₁'λ | κ: Cls (Cls τ), λ: Cls (Cls τ) | hypothesis: κ: Cls τ, λ: Cls τ | shape |  |
| ✱63·34 | 425 | t₁'t'α = t₀'α = s't'α | α: Cls τ |  | shape |  |
| ✱63·35 | 425 | t'α = t'β . ⊃ . t₀'α = t₀'β | α: Cls τ, β: Cls τ | hypothesis: α: τ, β: τ | shape |  |
| ✱63·36 | 425 | t'κ = t'λ . ⊃ . t₁'κ = t₁'λ | κ: Cls (Cls τ), λ: Cls (Cls τ) | hypothesis: κ: τ, λ: τ | shape |  |
| ✱63·361 | 425 | t₀'α = t₀'β . ⊃ . t'α = t'β | α: Cls τ, β: Cls τ | conclusion: α: τ, β: τ | shape |  |
| ✱63·37 | 425 | t₀'α = t₀'β . ≡ . t'α = t'β | α: Cls τ, β: Cls τ | second: α: τ, β: τ | shape |  |
| ✱63·371 | 425 | β ⊂ t₀'α . ≡ . β ∈ t'α | α: Cls τ, β: Cls τ | second: α: τ, β: τ | shape |  |
| ✱63·38 | 425 | α ∈ t₀'κ . x ∈ t₀'α . ⊃ . t'x = t₀'α = t₁'κ | x: τ, α: Cls τ, κ: Cls (Cls τ) |  | shape |  |
| ✱63·381 | 425 | x ∈ t₁'κ . ⊃ . t'x = t₁'κ | x: τ, κ: Cls (Cls τ) |  | shape |  |
| ✱63·382 | 426 | ∃!t₁'κ | κ: Cls (Cls τ) |  | ≡ ∃!V |  |
| ✱63·383 | 426 | t't₁'κ = t₀'κ | κ: Cls (Cls τ) |  | shape |  |
| ✱63·384 | 426 | t₁'κ = t₁'λ . ⊃ . t₀'κ = t₀'λ . t'κ = t'λ | κ: Cls (Cls τ), λ: Cls (Cls τ) | conclusion: κ: Cls τ, λ: Cls τ | shape |  |
| ✱63·39 | 426 | t₁'κ = t₁'λ . ≡ . t₀'κ = t₀'λ . ≡ . t'κ = t'λ | κ: Cls (Cls τ), λ: Cls (Cls τ) | second: κ: Cls τ, λ: Cls τ; third: κ: τ, λ: τ | shape |  |
| ✱63·391 | 426 | t'x = t'y . ≡ . t²'x = t²'y | x: τ, y: τ |  | shape |  |
| ✱63·392 | 426 | t₂'κ = t₂'λ . ≡ . t₁'κ = t₁'λ . ≡ . t₀'κ = t₀'λ | κ: Cls (Cls (Cls τ)), λ: Cls (Cls (Cls τ)) | second: κ: Cls (Cls τ), λ: Cls (Cls τ); third: κ: Cls τ, λ: Cls τ | shape |  |
| ✱63·4 | 426 | α ∈ t₀'κ . κ ∈ t₀'λ . ⊃ . t₀'α = t₁'κ = t₂'λ | α: Cls τ, κ: Cls (Cls τ), λ: Cls (Cls (Cls τ)) | hypothesis: α: τ, κ: Cls τ, λ: Cls (Cls τ) | shape |  |
| ✱63·41 | 426 | t't₂'λ = t₁'λ | λ: Cls (Cls (Cls τ)) |  | shape |  |
| ✱63·42 | 426 | t²'t₂'λ = t₀'λ | λ: Cls (Cls (Cls τ)) |  | shape |  |
| ✱63·43 | 426 | t₁'t²'x = t'x | x: τ |  | shape |  |
| ✱63·44 | 426 | t₂'t²'α = t₀'α | α: Cls τ |  | shape | "It is obvious that the analogues of the above propositions will hold for t³ and t₃, t⁴ and t₄, etc. We shall not prove these analogues, but if occasion arises we shall assume them, referring to the corresponding propositions for t² and t₂" (p. 426) |
| ✱63·5 | 426 | x ∈ t₀'α . ≡ . α ∈ t²'x . ≡ . α ⊂ t'x . ≡ . t'x = t₀'α | x: τ, α: Cls τ |  | shape | with ✱63·51 to ·57 it gives "transformations which enable us to express any relation of type, as between class and members or members of members or etc., that is likely to occur in practice" (p. 421) |
| ✱63·51 | 427 | α ∈ t₀'κ . ≡ . α ⊂ t₁'κ . ≡ . κ ⊂ t'α . ≡ . t'α = t₀'κ | α: Cls τ, κ: Cls (Cls τ) | first, third and fourth: α: τ, κ: Cls τ | shape |  |
| ✱63·52 | 427 | α ∈ t₁'λ . ≡ . α ⊂ t₂'λ . ≡ . λ ⊂ t²'α . ≡ . t'α = t₁'λ . ≡ . t²'α = t₀'λ | α: Cls τ, λ: Cls (Cls (Cls τ)) | first, third, fourth and fifth: α: τ, λ: Cls (Cls τ) | shape |  |
| ✱63·53 | 427 | x ∈ t₀'α . ≡ . t²'x = t'α . ≡ . t'x = t₀'α | x: τ, α: Cls τ |  | shape |  |
| ✱63·54 | 427 | α ∈ t₀'κ . ≡ . t₀'α = t₁'κ . ≡ . t'α = t₀'κ . ≡ . t²'α = t'κ | α: Cls τ, κ: Cls (Cls τ) | first, third and fourth: α: τ, κ: Cls τ | shape |  |
| ✱63·55 | 427 | κ ∈ t₀'λ . ≡ . t₁'κ = t₂'λ . ≡ . t₀'κ = t₁'λ . ≡ . t'κ = t₀'λ . ≡ . t²'κ = t'λ | κ: Cls (Cls τ), λ: Cls (Cls (Cls τ)) | first, fourth and fifth: κ: τ, λ: Cls τ; third: κ: Cls τ, λ: Cls (Cls τ) | shape |  |
| ✱63·56 | 428 | x ∈ t₁'κ . ≡ . t'x = t₁'κ . ≡ . t²'x = t₀'κ | x: τ, κ: Cls (Cls τ) |  | shape |  |
| ✱63·57 | 428 | α ∈ t₁'λ . ≡ . t₀'α = t₂'λ . ≡ . t'α = t₁'λ . ≡ . t²'α = t₀'λ | α: Cls τ, λ: Cls (Cls (Cls τ)) | first, third and fourth: α: τ, λ: Cls (Cls τ) | shape |  |
| ✱63·61 | 428 | t²'x = t'ι'x | x: τ |  | shape | "ι'x is always of the next type above that of x" (p. 420) |
| ✱63·62 | 428 | x ∈ t₀'α . ⊃ . ι'x ∈ t'α . t'ι'x = t'α | x: τ, α: Cls τ |  | shape |  |
| ✱63·621 | 428 | x ∈ α . ⊃ . ι'x ∈ t'α . t'ι'x = t'α | x: τ, α: Cls τ |  | shape |  |
| ✱63·63 | 428 | x ∈ t₀'α . ⊃ . ι'ι'x ∈ t²'α . t'ι'ι'x = t²'α | x: τ, α: Cls τ |  | shape |  |
| ✱63·64 | 428 | t'β = t₀'ι''β | β: Cls τ |  | shape |  |
| ✱63·65 | 428 | Cl't₀'α = t'α | α: Cls τ |  | shape |  |
| ✱63·66 | 428 | Cl't'x = t²'x | x: τ |  | shape |  |
| ✱63·661 | 428 | t'Cl'α = t²'α | α: Cls τ |  | shape |  |
| ✱63·67 | 428 | Cl't₁'κ = t₀'κ | κ: Cls (Cls τ) |  | shape |  |
| ✱63·68 | 428 | Cl't₂'κ = t₁'κ | κ: Cls (Cls (Cls τ)) |  | shape |  |

<!-- END GENERATED 63 -->

</details>

## ✱64, relative types of relations

<details>
<summary>Show the 34 propositions</summary>

<!-- BEGIN GENERATED 64 by scripts/significance_table.py -->

| No. | p. | As printed | It can be read just when | Sides that ask for something else | True | PM on this |
|---|---|---|---|---|---|---|
| ✱64·1 | 430 | α ↑ α ∈ t₀₀'α | α: Cls τ |  | shape |  |
| ✱64·11 | 430 | t₀₀'α = t'(α ↑ α) | α: Cls τ |  | shape | t₀'α ↑ t₀'α "is of the same type as α ↑ α" (p. 429) |
| ✱64·12 | 430 | α ↑ β ∈ t'(t₀'α ↑ t₀'β) | α: Cls τ, β: Cls σ |  | shape |  |
| ✱64·13 | 431 | t'(t₀'α ↑ t₀'β) = t'(α ↑ β) | α: Cls τ, β: Cls σ |  | shape |  |
| ✱64·14 | 431 | (x, y) . x(t₀'α ↑ t₀'β)y | α: Cls τ, β: Cls σ; [x: τ, y: σ] |  | shape |  |
| ✱64·15 | 431 | (R) . R ⪽ t₀'α ↑ t₀'β | α: Cls τ, β: Cls σ; [R: Rel τ σ] |  | shape |  |
| ✱64·16 | 431 | R ⪽ t₀'α ↑ t₀'β . ≡ . R ∈ t'(t₀'α ↑ t₀'β) | α: Cls τ, β: Cls σ, R: Rel τ σ |  | shape | "By putting tₛⁱ'α (where i and s are some index and suffix which have been defined) for α and tₛ′ⁱ′'α for β, the above propositions give results applicable to any of the types defined at the beginning of this number, because of t₀'tₛⁱ'α = tₛⁱ'α" (p. 431) |
| ✱64·2 | 431 | ∃̇!R ∩̇ S . ⊃ . S ∈ t'R . t'R = t'S | R: Rel τ σ, S: Rel τ σ | conclusion: R: τ, S: τ | shape |  |
| ✱64·201 | 431 | R ⪽ S . ⊃ . R ∈ t'S . t'R = t'S | R: Rel τ σ, S: Rel τ σ | conclusion: R: τ, S: τ | shape |  |
| ✱64·21 | 431 | xRy . ⊃ . R ∈ t'(t'x ↑ t'y) | x: τ, y: σ, R: Rel τ σ |  | shape |  |
| ✱64·22 | 431 | R ∈ t'(t₀'D'R ↑ t₀'ᗡ'R) | R: Rel τ σ |  | shape | "If R is any relation, it is of the same type as t₀'D'R ↑ t₀'ᗡ'R" (p. 429) |
| ✱64·23 | 431 | t'R = t'ṡ't'R | R: Rel τ σ |  | shape |  |
| ✱64·231 | 431 | R ∈ t'Q . ⊃ . D'R ∈ t'D'Q . ᗡ'R ∈ t'ᗡ'Q . C'R ∈ t'C'Q | Q: Rel τ τ, R: Rel τ τ | hypothesis: Q: τ, R: τ | shape | "'C'R ∈ t'C'Q' will only be significant if R and Q are homogeneous relations, which is not required by the rest of the proposition" (p. 429) |
| ✱64·24 | 432 | R ∈ t'Q . ≡ . C'R ∈ t'C'Q . ≡ . t₀'C'R = t₀'C'Q | Q: Rel τ τ, R: Rel τ τ | first: Q: τ, R: τ | shape | "This proposition is only significant when R and Q are homogeneous relations" (p. 432) |
| ✱64·3 | 432 | t₀₀'α = t₀₀'β . ≡ . α ∈ t'β . ≡ . t'α = t'β . ≡ . t₀'α = t₀'β | α: Cls τ, β: Cls τ | second and third: α: τ, β: τ | shape |  |
| ✱64·31 | 432 | t¹¹'x = t₀₀'t'x | x: τ |  | shape |  |
| ✱64·311 | 432 | t₁₁'α = t₀₀'t₁'α | α: Cls (Cls τ) |  | shape |  |
| ✱64·312 | 432 | t²²'x = t¹¹'t'x = t₀₀'t²'x | x: τ |  | shape |  |
| ✱64·313 | 432 | t₂₂'α = t₁₁'t₁'α = t₀₀'t₂'α | α: Cls (Cls (Cls τ)) |  | shape |  |
| ✱64·32 | 432 | t₂₂'α = t₂₂'β . ≡ . t₁₁'α = t₁₁'β . ≡ . t₀₀'α = t₀₀'β . ≡ . t¹¹'α = t¹¹'β . ≡ . t²²'α = t²²'β . ≡ . α ∈ t'β . ≡ . t'α = t'β | α: Cls (Cls (Cls τ)), β: Cls (Cls (Cls τ)) | second: α: Cls (Cls τ), β: Cls (Cls τ); third: α: Cls τ, β: Cls τ; fourth, fifth, sixth and seventh: α: τ, β: τ | shape |  |
| ✱64·33 | 432 | α ∈ t₀'μ . ≡ . t₁₁'α = t₂₂'μ . ≡ . t₀₀'α = t₁₁'μ . ≡ . t¹¹'α = t₀₀'μ . ≡ . t²²'α = t¹¹'μ . ≡ . t'α = t₀'μ | α: Cls (Cls τ), μ: Cls (Cls (Cls τ)) | first, fourth, fifth and sixth: α: τ, μ: Cls τ; third: α: Cls τ, μ: Cls (Cls τ) | shape |  |
| ✱64·34 | 432 | α ∈ t₁'μ . ≡ . t₀₀'α = t₂₂'μ . ≡ . t¹¹'α = t₁₁'μ . ≡ . t²²'α = t₀₀'μ . ≡ . t²'α = t₀'μ | α: Cls τ, μ: Cls (Cls (Cls τ)) | first, third, fourth and fifth: α: τ, μ: Cls (Cls τ) | shape |  |
| ✱64·5 | 433 | Rl'(t₀'α ↑ t₀'β) = t'(t₀'α ↑ t₀'β) = t'(α ↑ β) | α: Cls τ, β: Cls σ |  | shape | of "relations whose referents are of the type of members of α while its relata are of the type of members of β" (p. 429) |
| ✱64·51 | 433 | x ↓ y ∈ t'(t'x ↑ t'y) | x: τ, y: σ |  | shape |  |
| ✱64·52 | 433 | x ∈ t₀'α . y ∈ t₀'β . ⊃ . x ↓ y ∈ t'(t₀'α ↑ t₀'β) | x: τ, y: σ, α: Cls τ, β: Cls σ |  | shape |  |
| ✱64·53 | 433 | x ∈ t₀'α . δ ⊂ t₀'β . ⊃ . (ι'x) ↓ δ ∈ t'(t'α ↑ t'β) | x: τ, α: Cls τ, β: Cls σ, δ: Cls σ | conclusion: x: τ, α: Cls τ, β: σ, δ: σ | shape |  |
| ✱64·54 | 433 | Rl'(t₀'α ↑ t₀'α) = t₀₀'α = t'(α ↑ α) = t₀'Rl'(α ↑ α) | α: Cls τ |  | shape |  |
| ✱64·55 | 433 | C'P ⊂ t₀'α . ≡ . P ∈ t₀₀'α | α: Cls τ, P: Rel τ τ |  | shape |  |
| ✱64·56 | 433 | Rl'(t'x ↑ t'x) = t¹¹'x | x: τ |  | shape |  |
| ✱64·57 | 433 | C'P ⊂ t'x . ≡ . P ∈ t¹¹'x | x: τ, P: Rel τ τ |  | shape |  |
| ✱64·6 | 433 | t'P = Rl'(t₀'D'P ↑ t₀'ᗡ'P) | P: Rel τ σ |  | shape |  |
| ✱64·61 | 433 | D'P ∈ t'α . ᗡ'P ∈ t'β . ⊃ . t'P = t'(α ↑ β) | α: Cls τ, β: Cls σ, P: Rel τ σ |  | shape | "If D'R and ᗡ'R are both of the same type as α, R is of the same type as t₀'α ↑ t₀'α" (p. 429) |
| ✱64·62 | 433 | D'P ∈ t'D'Q . ᗡ'P ∈ t'ᗡ'Q . ≡ . P ∈ t'Q . ≡ . t'P = t'Q | P: Rel τ σ, Q: Rel τ σ | second and third: P: τ, Q: τ | shape |  |
| ✱64·63 | 433 | D'P ∈ t'α . ᗡ'P ∈ t'β . ≡ . t'P = t'(α ↑ β) . ≡ . P ∈ t'(α ↑ β) | α: Cls τ, β: Cls σ, P: Rel τ σ |  | shape |  |

<!-- END GENERATED 64 -->

</details>

## ✱65, ambiguous symbols

<details>
<summary>Show the 11 propositions</summary>

<!-- BEGIN GENERATED 65 by scripts/significance_table.py -->

| No. | p. | As printed | It can be read just when | Sides that ask for something else | True | PM on this |
|---|---|---|---|---|---|---|
| ✱65·13 | 435 | α = β<sub>x</sub> . ≡ . α = t'x ∩ β . ≡ . α ⊂ t'x . α = β | x: τ, α: Cls τ, β: Cls τ |  | law | "β is supposed to be a typically ambiguous symbol"; a symbol such as 1 in α = t'x ∩ 1 "must, for significance, be determined as meaning that 1 which is of the same type as α" (p. 434); with 1 for β: "Since 1 is a class of classes, we shall have to suppose that x is a class" (p. 434); "t'x ∩ 1 is typically definite when x is given, whereas 1 is typically ambiguous" (p. 435); "The proposition 't'x ∩ 1 = 1' is true whenever it is significant"; "The use of the above proposition lies in its enabling us to substitute typically definite symbols for such as are typically ambiguous" (p. 435) |
| ✱65·14 | 435 | x ∈ t₀'α . ⊃ . γ(x) = γ<sub>α</sub> | x: τ, α: Cls τ, γ: Cls (Cls τ) |  | law |  |
| ✱65·15 | 435 | x ∈ t₀'α . ⊃ . R(x) = R<sub>α</sub> . R(x<sub>y</sub>) = R<sub>(α, y)</sub> | x: τ, y: σ, α: Cls τ; R: Rel (Cls τ) υ in R(x) and R<sub>α</sub>, and Rel (Cls τ) σ in R(x<sub>y</sub>) and R<sub>(α, y)</sub>. With one R throughout, R: Rel (Cls τ) σ |  | law |  |
| ✱65·16 | 435 | x ∈ t₀'α . y ∈ t₀'β . ⊃ . R(x, y) = R(x<sub>β</sub>) = R<sub>(α, β)</sub> | x: τ, y: σ, α: Cls τ, β: Cls σ, R: Rel (Cls τ) (Cls σ) |  | law |  |
| ✱65·2 | 436 | sg'(R<sub>(x, y)</sub>) = R⃗(x<sub>y</sub>) | x: τ, y: σ, R: Rel τ σ |  | law | "if R is typically defined as going from objects of type x to objects of type y, then R⃗ must go from objects of type t'x to objects of type y" (p. 435) |
| ✱65·21 | 436 | R<sub>(x, y)</sub> = (R<sub>(x, y)</sub>)<sub>(x, y)</sub> | x: τ, y: σ, R: Rel τ σ |  | law |  |
| ✱65·22 | 436 | R(x, y) = (R(x, y))(x, y) | x: τ, y: σ, R: Rel (Cls τ) (Cls σ) |  | law |  |
| ✱65·23 | 436 | R(x<sub>y</sub>) = (R(x<sub>y</sub>))(x<sub>y</sub>) | x: τ, y: σ, R: Rel (Cls τ) σ |  | law |  |
| ✱65·24 | 436 | R<sub>x</sub> = (R<sub>x</sub>)<sub>x</sub> | x: τ, R: Rel τ σ |  | law |  |
| ✱65·25 | 436 | R(x) = (R(x))(x) | x: τ, R: Rel (Cls τ) σ |  | law |  |
| ✱65·3 | 436 | R<sub>β</sub>''μ = (R''μ)<sub>β</sub> = R''μ ∩ t'β | β: τ, μ: Cls σ, R: Rel τ σ. If β is a class, β: Cls υ, μ: Cls σ, R: Rel (Cls υ) σ |  | law |  |

<!-- END GENERATED 65 -->

</details>

## The definitions

What the 27 definitions fix (`definition_kinds`): the kind of the thing defined, given the kinds of the letters.

<details>
<summary>Show the 27 definitions</summary>

<!-- BEGIN GENERATED df by scripts/significance_table.py -->

| No. | p. | As printed | Kind of the thing defined | Kinds of the letters | PM on this |
|---|---|---|---|---|---|
| ✱63·01 | 421 | t'x = ι'x ∪ −ι'x | Cls τ | x: τ | x "need not be a class, and is in fact subject to no limitation whatever" (p. 419) |
| ✱63·011 | 421 | t¹'x = t'x | Cls τ | x: τ |  |
| ✱63·02 | 421 | t₀'α = α ∪ −α | Cls τ | α: Cls τ | "'t₀'x' is not significant unless x is a class" (p. 419) |
| ✱63·03 | 421 | t₁'κ = t₀'s'κ | Cls τ | κ: Cls (Cls τ) | "t₁'κ is the type next below that in which κ is contained. Thus if κ is a class of classes of individuals, t₁'κ is the class of individuals" (p. 420) |
| ✱63·04 | 421 | t²'x = t't'x | Cls (Cls τ) | x: τ |  |
| ✱63·041 | 421 | t³'x = t't²'x | Cls (Cls (Cls τ)) | x: τ |  |
| ✱63·05 | 421 | t₂'κ = t₁'t₁'κ | Cls τ | κ: Cls (Cls (Cls τ)) |  |
| ✱63·051 | 422 | t₃'κ = t₁'t₂'κ | Cls τ | κ: Cls (Cls (Cls (Cls τ))) |  |
| ✱64·01 | 430 | t₀₀'α = t'(t₀'α ↑ t₀'α) | Cls (Rel τ τ) | α: Cls τ | "The type of t₀'α ↑ t₀'α we call t₀₀'α"; with ✱64·011 to ·041: "We thus have a means of expressing the type of any relation R in terms of the type of α, provided the types of the domain and converse domain of R are given relatively to α" (p. 429) |
| ✱64·011 | 430 | t¹¹'x = t'(t'x ↑ t'x) | Cls (Rel τ τ) | x: τ |  |
| ✱64·012 | 430 | t¹²'x = t'(t'x ↑ t²'x) | Cls (Rel τ (Cls τ)) | x: τ |  |
| ✱64·013 | 430 | t²¹'x = t'(t²'x ↑ t'x) | Cls (Rel (Cls τ) τ) | x: τ |  |
| ✱64·014 | 430 | t²²'x = t'(t²'x ↑ t²'x) | Cls (Rel (Cls τ) (Cls τ)) | x: τ |  |
| ✱64·02 | 430 | t₀₁'α = t'(t₀'α ↑ t₁'α) | Cls (Rel (Cls τ) τ) | α: Cls (Cls τ) |  |
| ✱64·021 | 430 | t₁₀'α = t'(t₁'α ↑ t₀'α) | Cls (Rel τ (Cls τ)) | α: Cls (Cls τ) |  |
| ✱64·022 | 430 | t₁₁'α = t'(t₁'α ↑ t₁'α) | Cls (Rel τ τ) | α: Cls (Cls τ) |  |
| ✱64·03 | 430 | t₀¹'α = t'(t₀'α ↑ t'α) | Cls (Rel τ (Cls τ)) | α: Cls τ |  |
| ✱64·031 | 430 | t₁¹'α = t'(t₁'α ↑ t'α) | Cls (Rel τ (Cls (Cls τ))) | α: Cls (Cls τ) |  |
| ✱64·04 | 430 | ¹t₀'α = t'(t'α ↑ t₀'α) | Cls (Rel (Cls τ) τ) | α: Cls τ |  |
| ✱64·041 | 430 | ¹t₁'α = t'(t'α ↑ t₁'α) | Cls (Rel (Cls (Cls τ)) τ) | α: Cls (Cls τ) |  |
| ✱65·01 | 435 | α<sub>x</sub> = α ∩ t'x | Cls τ | α: Cls τ, x: τ | "what α becomes when its members are determined as belonging to the type of x" (p. 434); "Thus e.g. 'Vₓ' will be everything of the same type as x, i.e. t'x; V(x) will be t't'x" (p. 434) |
| ✱65·02 | 435 | α(x) = α ∩ t't'x | Cls (Cls τ) | α: Cls (Cls τ), x: τ | "Thus e.g. 'Vₓ' will be everything of the same type as x, i.e. t'x; V(x) will be t't'x" (p. 434); "what α becomes when its members are determined as belonging to the type of t'x" (p. 434) |
| ✱65·03 | 435 | R<sub>x</sub> = (t'x) ↿ R | Rel τ σ | R: Rel τ σ, x: τ | "what R becomes when its domain is confined within the type of x" (p. 434); R "stands for a relation of ambiguous type, such as Λ̇ or V̇" (p. 434) |
| ✱65·04 | 435 | R(x) = (t²'x) ↿ R | Rel (Cls τ) σ | R: Rel (Cls τ) σ, x: τ |  |
| ✱65·1 | 435 | R<sub>(x, y)</sub> = (t'x) ↿ R ↾ (t'y) | Rel τ σ | R: Rel τ σ, x: τ, y: σ | "what R becomes when its domain and converse domain are confined respectively within the types of x and y" (p. 434) |
| ✱65·11 | 435 | R(x<sub>y</sub>) = (t²'x) ↿ R ↾ (t'y) | Rel (Cls τ) σ | R: Rel (Cls τ) σ, x: τ, y: σ |  |
| ✱65·12 | 435 | R(x, y) = (t²'x) ↿ R ↾ (t²'y) | Rel (Cls τ) (Cls σ) | R: Rel (Cls τ) (Cls σ), x: τ, y: σ | "will have the domain and converse domain confined respectively to the types of t'x and t'y" (p. 434) |

<!-- END GENERATED df -->

</details>

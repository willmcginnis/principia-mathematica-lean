# At which types ✱63 to ✱65 can be read

[← back to the documentation](README.md)

✱63 to ✱65 of *Principia* (PM) are about types, and print none. Six of their 115 propositions have a general φ or f.
They carry PM's step from "true" to "of the same type", and are treated here
[one by one](#the-six-with-a-general-φ-or-f). [A table](#63-relative-types-of-classes) has the other 109. It says at
which types of its letters each printed formula can be read, and whether it is then true. Lean computes the types, and
its kernel checks that they are right.

Words used below. A *kind* is a type of terms, or the classes of things of a kind (Cls τ), or the relations of things of
one kind to things of another (Rel τ σ). τ, σ and υ stand for any kinds, equal or not. A formula *can be read* at given
kinds if its parts then fit together. PM's *real* letters are the free ones, its *apparent* letters the bound ones. *φ*
and *f* are written with the signs listed in [SIGNIFICANCE.md](SIGNIFICANCE.md#what-each-sign-asks-of-its-parts). *True*
means: a theorem in every system with ✱12·1 and ✱12·11, for all admissible values of the letters. Values are
*admissible* if every letter has one, and if the system proves of the value of each letter for a class or a relation
that it is identical with one given by a predicative function.

**What is proved**

1. *The six.* PM's condition for φx . φy . ⊃ . y ∈ t'x (✱63·13) is that φẑ, if it is typically ambiguous, "should
   receive the same typical determination for x and for y". If it does, y ∈ t'x can be read and is true. If it has two,
   y ∈ t'x can be read just when both give ẑ one kind. For φx . ∼φy (✱63·104) it is the same. The step of ✱63·107, from
   (x) . φx to φy, is right if y is of the kind of the apparent x, and an example shows that it can fail otherwise.
2. *The 109.* Every one can be read, and its real letters determine the kinds of its apparent ones. 106 are true
   wherever they can be read. ✱63·18, ✱63·181 and ✱63·382 are true just when there is something of the type in question,
   which PM says is assumed in the use of a real variable (p. 239).
3. *Three citations.* The Dem.s of ✱63·391, ✱64·62 and ✱64·63 each cite a proposition for a part of it. That part can be
   read at all the types they need, and the whole cannot ([below](#three-citations-of-which-a-part-is-used)).

**What this rests on**

- *The types that this library gives to the signs*, listed in the page just named. If a rule there is not PM's, neither
  is what follows from it here.
- *Our reading of "typical determination"*, for which ✱63 has examples and no definition ([below](#pms-condition)).
- *No orders.* Nothing is said about them, as in the rest of the pilot (the work on that page, which this one extends).

**Nothing of ✱63 to ✱65 counts as proved.** These chapters are not formalized ([PROGRESS.md](PROGRESS.md)). And for 93
of the 109 the truth is one fact many times over: t'x, t₀'α, t₁'κ and the others stand, wherever they can be read, for
the class of everything of their kind.

The Lean files are `PM/Types/RangeOfSignificance.lean` (the six), `PM/Types/Star63To65.lean` (the table),
`PM/Types/Star63To65Notes.lean` (definitions, ambiguous letters, citations), and `PM/Types/KindConditions.lean` and
`PM/Types/TrueByShape.lean` (the two checks). None of their declarations uses an axiom of Lean. This is part of claim
B17 of [PM_CLAIMS.md](PM_CLAIMS.md).

## The six with a general φ or f

φẑ is a formula with one letter z marked. In the third column it is said to *fix the kind of z*: once all its other
letters and signs have their kinds, it can be read for one kind of z at most. How this is related to PM's condition is
said below the table. What is proved holds for every φ and f that these signs can write.

| No. | As printed | What is proved | In Lean |
|---|---|---|---|
| ✱63·13 | φx . φy . ⊃ . y ∈ t'x | If φx and φy are values of φẑ under one typical determination, y ∈ t'x can be read and is true. In one formula: if φẑ fixes the kind of z, and φx . φy can be read, the same follows. | `values_of_one`, `values_of_two`; `same_type`, `same_type_iff` |
| ✱63·104 | φx . ∼φy . ⊃ . y ∈ t'x | The same, with φx . ∼φy for φx . φy. | `values_of_one`, `same_type` |
| ✱63·12 | φx ∨ ∼φx . ⊃ : φy ∨ ∼φy . ≡<sub>y</sub> . y ∈ t'x | If φx is a value of φẑ under a given determination, φy is one just when y ∈ t'x can be read. In one formula: if φẑ fixes the kind of z and φx can be read, φy can be read just when y ∈ t'x can. | `range_of_one`; `range_is_type` |
| ✱63·107 | (x) . φx : f(φy) : ⊃ . φy | Let (x) . φx be a theorem for the values that the letters have, and y no apparent letter of φ. If y is of the kind of the apparent x, φy is a theorem for those values. So it is if φẑ fixes the kind of z and φy occurs in a formula that can be read. | `true_part_of_one`; `true_part`, `everywhere63_107` |
| ✱63·108 | f(y ∈ t'x) . ⊃ . y ∈ t'x | If y ∈ t'x occurs in a formula that can be read, it is a theorem. | `use63_108`; from ✱63·107 with ✱63·102, as in PM's hint, `true_type_part` |
| ✱63·109 | f(y ∈ t₀'α) . ⊃ . y ∈ t₀'α | If y ∈ t₀'α occurs in a formula that can be read, it is a theorem. | `use63_109`; from ✱63·107 with ✱63·1, as in PM's hint, `true_member_part` |

`true_type_part` and `true_member_part` need one letter more, for the apparent variable of ✱63·102 and ✱63·1.

### PM's condition

"It is necessary to the use of this proposition", PM says of ✱63·13, "that, if φẑ is a typically ambiguous function, it
should receive the same typical determination for x and for y. For example, we have always x = x and y = y; but we must
not regard these as values of one function ẑ = ẑ, because such a function is typically ambiguous. On the other hand, x =
a and y = a are values of one function ẑ = a, because here the presence of a renders the function typically determinate"
(pp. 420 and 421). So an ambiguous function may be used, once it has a determination, and the same one both times.

**In Lean.** A *determination* of φẑ (`Determination`) settles what the formula leaves open: the kind of ẑ, those of the
apparent letters, and those of its V, Λ, 1, 2 and ι. The other letters keep the kinds they have. φx is a *value* of φẑ
under a determination (`Value`) if x is of the kind that this gives to ẑ. If x and y are values under one determination,
they are of one kind, so y ∈ t'x can be read, and it is true, as everything of the kind of x is in t'x
(`values_of_one`). With two determinations y ∈ t'x can be read just when the two give ẑ one kind (`values_of_two`). φẑ
is *determinate* (`Determinate`) if all its determinations give ẑ one kind. ẑ = a is determinate and ẑ = ẑ is not, as PM
says (`check_ambiguous`).

**What our notation builds in.** In one formula a letter has one kind throughout, and so has a V with a given number. If
φx . φy is written in this way, the two φ's have one determination already, but for the kind of ẑ
(`values_in_one_formula`). What is still to be asked is that φẑ fix the kind of z (`FixesKind`). That is less than being
determinate. ẑ ∈ V, and (∃w) . w = ẑ, are ambiguous, and in our formulas they fix the kind of z (`check_ambiguous`).
From x ∈ V . y ∈ V we may go on to y ∈ t'x, because the two V's are one. If each V has a number of its own, or if the
second φ has another apparent letter in the place of w, φx . φy can be read where y ∈ t'x cannot
(`check_two_determinations63_13`).

**How exact it is.** If x and y do not occur in φẑ, the step from φx . φy to y ∈ t'x is right for all kinds of x and y
if and only if φẑ fixes the kind of z (`same_type_iff`). This is little more than the definition. What it adds is that
φx can be read just when φẑ can be read of things of the kind of x (`compat_at`). Whether φẑ fixes the kind of z under
every assignment of kinds can be computed (`fixesKind_iff`).

**How far this is from PM.** ✱63 explains "typical determination" by examples, and the definition here is ours. It is
about formulas in these signs, where PM speaks of any function. It says nothing of the order of φẑ. And it calls φẑ
determinate as soon as the kind of ẑ is settled, though another sign in φẑ may still be ambiguous.

**PM's uses.** Besides the six themselves, PM cites, in ✱63 to ✱65, ✱63·12, ✱63·13 or ✱63·108 in the proofs of ✱63·16,
✱63·19, ✱64·2, ✱64·231, ✱65·13 and ✱65·2, for example with xẑy for φẑ in ✱64·2. In each the function is determinate
(`uses`, `check_uses`).

### What part the truth of φx and φy plays

For the conclusion of ✱63·13 and ✱63·104, with PM's condition, it is enough that φx and φy are significant. PM derives
✱63·13 from ✱63·12, whose hypothesis φx ∨ ∼φx is true whenever it is significant, and p. 420 says it in words: "if 'φa'
is significant, then the range of significance of the function φẑ is the type of a". PM's proof of ✱63·104 goes another
way and uses the truth of φx and of ∼φy. Its hint cites ✱63·101 and ✱13·14: by the second they give x ≠ y, so y is in
−ι'x, and by the first that is a part of t'x. Ours does not follow that proof: y ∈ t'x is true here because everything of
the kind of x is in t'x.

For ✱63·107 the truth of (x) . φx is needed. That of f(φy) is not.

**✱63·107 can fail if φẑ does not fix the kind of z.** Take ∃!−ι'ẑ for φẑ, "there is something besides z". Nothing in it
fixes the kind of z. If there is only one individual, it is true of every class of individuals and false of the
individual. So from (x) . φx for classes one may not go on to φy for an individual, though φy is significant
(`not_true_part`).

### What is not covered

- φ and f are not letters here, so nothing is said of formulas such as (φ) . φx, and nothing of functions that these
  signs cannot write.
- f(φy) is a formula in which φy occurs. A function of propositions in general might ignore its argument, and then f(φy)
  would show nothing about φy.
- As implications the printed ✱63·12, ·13, ·104, ·108 and ·109 are true wherever they can be read, since their
  conclusions are, whatever φ and f may be (`everywhere63_12`, `everywhere63_13`, `everywhere63_109`). That is little.
  The content is in the table above: from which significant formula another follows to be significant.

## Three citations of which a part is used

If p and p ⊃ q are true whenever they are significant, we may infer q only at types at which p can be read
([SIGNIFICANCE.md, "Inference"](SIGNIFICANCE.md#inference)). PM warns of this in Volume II (p. 35). In three Dem.s of
✱63 and ✱64 the proposition cited has several parts, and one of them cannot be read at all the types at which the
conclusion can. The part that is used can.

| Proved | Can be read of | Cites | which as a whole can be read only of | The part used | In Lean |
|---|---|---|---|---|---|
| ✱63·391, t'x = t'y . ≡ . t²'x = t²'y | x and y of any one kind | ✱63·39, with t'x and t'y for κ and λ | x and y that are classes, because of t₁'t'x | ✱63·37, t₀'κ = t₀'λ . ≡ . t'κ = t'λ | `cites63_391` |
| ✱64·62, D'P ∈ t'D'Q . ᗡ'P ∈ t'ᗡ'Q . ≡ . P ∈ t'Q . ≡ . t'P = t'Q | any two relations of the same two kinds | ✱64·231 | relations within one kind, because of C'P ∈ t'C'Q | the part about D'P and ᗡ'P | `cites64_62` |
| ✱64·63, D'P ∈ t'α . ᗡ'P ∈ t'β . ≡ . t'P = t'(α ↑ β) . ≡ . P ∈ t'(α ↑ β) | α and β classes of things of any two kinds | ✱64·231, with t₀'α ↑ t₀'β for Q | the same | the same | `cites64_63` |

PM often cites a whole number for one part of it. And it says of ✱64·231 that the last part asks for homogeneous
relations, "which is not required by the rest of the proposition" (p. 429). We take this to mean that the rest may be
used without it, as in ✱64·62 and ✱64·63. These three were found by reading the Dem.s of the three chapters, and we
found no others. No program looked for them, since each depends on what is put for the letters of the proposition cited.

## Three propositions that say that something exists

✱63·18, ∃!t₀'α, says that there is something of the type of α's members. ✱63·382 says it with t₁'κ, and the third member
of ✱63·181 with t₀'α ∩ t₀'β. Each is equivalent to ∃!V for the type in question, by a theorem (`exists63_18`,
`exists63_382`, `exists63_181`). So the condition is exactly ✱24·52 for that one type.

- If the type is one of classes or of relations, ∃!V is a theorem (`exists_univ_cls`, `exists_univ_rel`): V itself is
  such a class.
- For individuals it is a theorem as soon as there is one (`exists_univ`). In a model without individuals the three are
  false of classes of individuals (`not_everywhere_thing`).

PM draws a line at the same place: "For the lowest type, we can only prove the existence of at least one object: this
is proved in ✱24·52. For the next type, we can prove the existence of at least two objects, namely Λ and V" (p. 351).
And it says beside ✱24·52 where the first comes from: "The assumption that there is something is involved in the use of
the real variable, which would otherwise be meaningless" (p. 239). In the library a real variable has to be given, and
so the assumption becomes a condition.

PM has ✱63·18 from ✱63·1, (x) . x ∈ t₀'α, by ✱10·25. Both can be read of the same α. The Dem.s of ✱63·383, ✱63·4, ✱63·41
and ✱64·12 cite ✱63·18. These propositions themselves need nothing to exist: they are marked "shape" in the table.

## Where the table adds to PM's remarks

- *✱64·24*: "This proposition is only significant when R and Q are homogeneous relations" (p. 432). The table adds
  that they have to be relations within the same kind, and that this holds of the second and third member. The first,
  R ∈ t'Q, can be read of any two things of one kind.
- *✱65·15*, x ∈ t₀'α . ⊃ . R(x) = R<sub>α</sub> . R(x<sub>y</sub>) = R<sub>(α, y)</sub>. "Throughout this number, R
  and α do not stand for proper variables, but for typically ambiguous symbols" (p. 434). If each occurrence of the
  ambiguous letter gets a kind of its own, then in ten of the eleven propositions of ✱65 the formula itself makes
  these kinds one. In ✱65·15 it does not: the R of the first identity may relate classes of x's kind to things of any
  kind, while that of the second relates them to things of the kind of y (`occurrence_kinds`,
  `check_two_determinations65_15`). In the table one R has one kind.

## How to read the table

- *It can be read just when* gives a kind for each real letter. In square brackets are the kinds of the apparent
  letters, which follow from the others. Both are proved: under which assignments to all the letters the formula can
  be read, and for which kinds of the real letters there are kinds for the rest (`table_kinds`, `Row.RightKinds`). In
  ✱63·64 the sign ι is typically ambiguous too, and is settled by β.
- *Sides that ask for something else* are the hypothesis, the conclusion or the members of a chain of equivalences
  which by themselves can be read at other kinds than the whole. Often this is only because PM's Greek letters stand
  for classes, which the signs alone do not say: t'α = t'β can be read of two individuals. This too is proved
  (`table_kinds`).
- *True*: "shape" means that the formula passes a test of its shape alone (`Form.sure`). An implication marked "shape"
  is true because its conclusion is, whatever its hypothesis says. "Law" means that the formula does not pass the test,
  and is proved from propositions of the library. "If something" means that it is true if there is something of the type
  in question ([above](#three-propositions-that-say-that-something-exists)). None is left unsettled (`table_true`).
- *PM on this* is what PM prints about the types in the proposition. It is blank where we found nothing.
- PM's braces are written as round brackets. A letter that PM prints twice has one kind. a = b = c is a = b . b = c,
  and p . ≡ . q . ≡ . r is the product of its two links.

The formulas in the Lean file were compared sign by sign with the ebook's by a program
(`scripts/significance_table.py`), and by eye with page images of the 1910 print, pp. 422 to 436. The program keeps
the brackets and the main connective. It also has the places where the ebook differs from the print: ✱64·23, ✱64·32,
✱64·5 and ✱65·15. The authors' published errata have nothing on these pages.

## ✱63, relative types of classes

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
| ✱63·152 | 423 | x ∈ t₀'t'x | x: τ |  | shape |  |
| ✱63·16 | 423 | x ∈ t'y . ≡ . y ∈ t'x . ≡ . ∃!t'x ∩ t'y . ≡ . t'x = t'y | x: τ, y: τ |  | shape | it "is vital to the whole theory of types" (p. 421); "two ranges of significance which overlap are identical, and two different ranges of significance have no member in common" (p. 420) |
| ✱63·17 | 423 | y ∈ t'x . z ∈ t'y . ⊃ . z ∈ t'x | x: τ, y: τ, z: τ |  | shape |  |
| ✱63·18 | 423 | ∃!t₀'α | α: Cls τ |  | if something | "The assumption that there is something is involved in the use of the real variable, which would otherwise be meaningless" (p. 239, on ✱24·52) |
| ✱63·181 | 423 | α ⊂ t₀'β . ≡ . β ⊂ t₀'α . ≡ . ∃!t₀'α ∩ t₀'β . ≡ . t₀'α = t₀'β | α: Cls τ, β: Cls τ |  | if something | "two ranges of significance which overlap are identical, and two different ranges of significance have no member in common" (p. 420) |
| ✱63·182 | 423 | α ⊂ t₀'β . β ⊂ t₀'γ . ⊃ . α ⊂ t₀'γ | α: Cls τ, β: Cls τ, γ: Cls τ |  | shape |  |
| ✱63·19 | 423 | t't₀'α = t'α | α: Cls τ |  | shape |  |
| ✱63·191 | 424 | t₀'α ∈ t'α | α: Cls τ |  | shape |  |
| ✱63·2 | 424 | x ∈ t₀'α . α ∈ t₀'κ . ⊃ . t²'x = t'α = t₀'κ | x: τ, α: Cls τ, κ: Cls (Cls τ) |  | shape |  |
| ✱63·21 | 424 | α ⊂ t'x . ≡ . t₀'α = t'x | x: τ, α: Cls τ |  | shape |  |
| ✱63·22 | 424 | α ⊂ t'x . ≡ . x ∈ t₀'α . ≡ . t'x = t₀'α | x: τ, α: Cls τ |  | shape |  |
| ✱63·23 | 424 | α ⊂ t'x . κ ⊂ t'α . ⊃ . t²'x = t'α = t₀'κ | x: τ, α: Cls τ, κ: Cls (Cls τ) |  | shape |  |
| ✱63·3 | 424 | (α) . α ∈ κ . ⊃ . (x) . x ∈ s'κ | κ: Cls (Cls τ); [α: Cls τ, x: τ] | hypothesis: α: τ, κ: Cls τ | law |  |
| ✱63·31 | 424 | s'(κ ∪ −κ) = s'κ ∪ −s'κ | κ: Cls (Cls τ) |  | shape | the use of ✱10·221 in the Dem. "depends upon the fact that x ∈ s'κ occurs both in (2) and in (3)" (p. 424) |
| ✱63·32 | 425 | t₁'κ = s't₀'κ | κ: Cls (Cls τ) |  | shape | "s'κ (if κ is a class of classes) is of the next type below that of κ" (p. 420) |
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
| ✱63·382 | 426 | ∃!t₁'κ | κ: Cls (Cls τ) |  | if something |  |
| ✱63·383 | 426 | t't₁'κ = t₀'κ | κ: Cls (Cls τ) |  | shape | "We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices" (p. 421) |
| ✱63·384 | 426 | t₁'κ = t₁'λ . ⊃ . t₀'κ = t₀'λ . t'κ = t'λ | κ: Cls (Cls τ), λ: Cls (Cls τ) | conclusion: κ: Cls τ, λ: Cls τ | shape |  |
| ✱63·39 | 426 | t₁'κ = t₁'λ . ≡ . t₀'κ = t₀'λ . ≡ . t'κ = t'λ | κ: Cls (Cls τ), λ: Cls (Cls τ) | second: κ: Cls τ, λ: Cls τ; third: κ: τ, λ: τ | shape |  |
| ✱63·391 | 426 | t'x = t'y . ≡ . t²'x = t²'y | x: τ, y: τ |  | shape |  |
| ✱63·392 | 426 | t₂'κ = t₂'λ . ≡ . t₁'κ = t₁'λ . ≡ . t₀'κ = t₀'λ | κ: Cls (Cls (Cls τ)), λ: Cls (Cls (Cls τ)) | second: κ: Cls (Cls τ), λ: Cls (Cls τ); third: κ: Cls τ, λ: Cls τ | shape |  |
| ✱63·4 | 426 | α ∈ t₀'κ . κ ∈ t₀'λ . ⊃ . t₀'α = t₁'κ = t₂'λ | α: Cls τ, κ: Cls (Cls τ), λ: Cls (Cls (Cls τ)) | hypothesis: α: τ, κ: Cls τ, λ: Cls (Cls τ) | shape |  |
| ✱63·41 | 426 | t't₂'λ = t₁'λ | λ: Cls (Cls (Cls τ)) |  | shape | "We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices" (p. 421) |
| ✱63·42 | 426 | t²'t₂'λ = t₀'λ | λ: Cls (Cls (Cls τ)) |  | shape | "We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices" (p. 421) |
| ✱63·43 | 426 | t₁'t²'x = t'x | x: τ |  | shape | "We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices" (p. 421) |
| ✱63·44 | 426 | t₂'t²'α = t₀'α | α: Cls τ |  | shape | "We shall have generally tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, where we may count suffixes as negative indices" (p. 421) |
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

## ✱64, relative types of relations

<!-- BEGIN GENERATED 64 by scripts/significance_table.py -->

| No. | p. | As printed | It can be read just when | Sides that ask for something else | True | PM on this |
|---|---|---|---|---|---|---|
| ✱64·1 | 430 | α ↑ α ∈ t₀₀'α | α: Cls τ |  | shape |  |
| ✱64·11 | 430 | t₀₀'α = t'(α ↑ α) | α: Cls τ |  | shape | t₀'α ↑ t₀'α "is of the same type as α ↑ α" (p. 429) |
| ✱64·12 | 430 | α ↑ β ∈ t'(t₀'α ↑ t₀'β) | α: Cls τ, β: Cls σ |  | shape |  |
| ✱64·13 | 431 | t'(t₀'α ↑ t₀'β) = t'(α ↑ β) | α: Cls τ, β: Cls σ |  | shape |  |
| ✱64·14 | 431 | (x, y) . x(t₀'α ↑ t₀'β)y | α: Cls τ, β: Cls σ; [x: τ, y: σ] |  | shape |  |
| ✱64·15 | 431 | (R) . R ⪽ t₀'α ↑ t₀'β | α: Cls τ, β: Cls σ; [R: Rel τ σ] |  | shape |  |
| ✱64·16 | 431 | R ⪽ t₀'α ↑ t₀'β . ≡ . R ∈ t'(t₀'α ↑ t₀'β) | α: Cls τ, β: Cls σ, R: Rel τ σ |  | shape |  |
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

## ✱65, ambiguous symbols

<!-- BEGIN GENERATED 65 by scripts/significance_table.py -->

| No. | p. | As printed | It can be read just when | Sides that ask for something else | True | PM on this |
|---|---|---|---|---|---|---|
| ✱65·13 | 435 | α = β<sub>x</sub> . ≡ . α = t'x ∩ β . ≡ . α ⊂ t'x . α = β | x: τ, α: Cls τ, β: Cls τ |  | law | "β is supposed to be a typically ambiguous symbol"; a symbol such as 1 in α = t'x ∩ 1 "must, for significance, be determined as meaning that 1 which is of the same type as α" (p. 434); "t'x ∩ 1 is typically definite when x is given, whereas 1 is typically ambiguous" (p. 435) |
| ✱65·14 | 435 | x ∈ t₀'α . ⊃ . γ(x) = γ<sub>α</sub> | x: τ, α: Cls τ, γ: Cls (Cls τ) |  | law |  |
| ✱65·15 | 435 | x ∈ t₀'α . ⊃ . R(x) = R<sub>α</sub> . R(x<sub>y</sub>) = R<sub>(α, y)</sub> | x: τ, y: σ, α: Cls τ, R: Rel (Cls τ) σ |  | law |  |
| ✱65·16 | 436 | x ∈ t₀'α . y ∈ t₀'β . ⊃ . R(x, y) = R(x<sub>β</sub>) = R<sub>(α, β)</sub> | x: τ, y: σ, α: Cls τ, β: Cls σ, R: Rel (Cls τ) (Cls σ) |  | law |  |
| ✱65·2 | 436 | sg'(R<sub>(x, y)</sub>) = R⃗(x<sub>y</sub>) | x: τ, y: σ, R: Rel τ σ |  | law | "if R is typically defined as going from objects of type x to objects of type y, then R⃗ must go from objects of type t'x to objects of type y" (p. 435) |
| ✱65·21 | 436 | R<sub>(x, y)</sub> = (R<sub>(x, y)</sub>)<sub>(x, y)</sub> | x: τ, y: σ, R: Rel τ σ |  | law |  |
| ✱65·22 | 436 | R(x, y) = (R(x, y))(x, y) | x: τ, y: σ, R: Rel (Cls τ) (Cls σ) |  | law |  |
| ✱65·23 | 436 | R(x<sub>y</sub>) = (R(x<sub>y</sub>))(x<sub>y</sub>) | x: τ, y: σ, R: Rel (Cls τ) σ |  | law |  |
| ✱65·24 | 436 | R<sub>x</sub> = (R<sub>x</sub>)<sub>x</sub> | x: τ, R: Rel τ σ |  | law |  |
| ✱65·25 | 436 | R(x) = (R(x))(x) | x: τ, R: Rel (Cls τ) σ |  | law |  |
| ✱65·3 | 436 | R<sub>β</sub>''μ = (R''μ)<sub>β</sub> = R''μ ∩ t'β | β: τ, μ: Cls σ, R: Rel τ σ |  | law |  |

<!-- END GENERATED 65 -->

## The definitions

What the 27 definitions fix (`definition_kinds`): the kind of the thing defined, given the kinds of the letters.

<!-- BEGIN GENERATED df by scripts/significance_table.py -->

| No. | p. | As printed | Kind of the thing defined | Kinds of the letters | PM on this |
|---|---|---|---|---|---|
| ✱63·01 | 421 | t'x = ι'x ∪ −ι'x | Cls τ | x: τ | x "need not be a class, and is in fact subject to no limitation whatever" (p. 419) |
| ✱63·011 | 421 | t¹'x = t'x | Cls τ | x: τ |  |
| ✱63·02 | 421 | t₀'α = α ∪ −α | Cls τ | α: Cls τ | "'t₀'x' is not significant unless x is a class" (p. 419) |
| ✱63·03 | 421 | t₁'κ = t₀'s'κ | Cls τ | κ: Cls (Cls τ) | "t₁'κ is the type next below that in which κ is contained. Thus if κ is a class of classes of individuals, t₁'κ is the class of individuals" (p. 420) |
| ✱63·04 | 421 | t²'x = t't'x | Cls (Cls τ) | x: τ |  |
| ✱63·041 | 421 | t³'x = t't²'x | Cls (Cls (Cls τ)) | x: τ |  |
| ✱63·05 | 422 | t₂'κ = t₁'t₁'κ | Cls τ | κ: Cls (Cls (Cls τ)) |  |
| ✱63·051 | 422 | t₃'κ = t₁'t₂'κ | Cls τ | κ: Cls (Cls (Cls (Cls τ))) |  |
| ✱64·01 | 430 | t₀₀'α = t'(t₀'α ↑ t₀'α) | Cls (Rel τ τ) | α: Cls τ |  |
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
| ✱65·01 | 435 | α<sub>x</sub> = α ∩ t'x | Cls τ | α: Cls τ, x: τ | "what α becomes when its members are determined as belonging to the type of x" (p. 434) |
| ✱65·02 | 435 | α(x) = α ∩ t't'x | Cls (Cls τ) | α: Cls (Cls τ), x: τ | "what α becomes when its members are determined as belonging to the type of t'x" (p. 434) |
| ✱65·03 | 435 | R<sub>x</sub> = (t'x) ↿ R | Rel τ σ | R: Rel τ σ, x: τ | "what R becomes when its domain is confined within the type of x" (p. 434) |
| ✱65·04 | 435 | R(x) = (t²'x) ↿ R | Rel (Cls τ) σ | R: Rel (Cls τ) σ, x: τ |  |
| ✱65·1 | 435 | R<sub>(x, y)</sub> = (t'x) ↿ R ↾ (t'y) | Rel τ σ | R: Rel τ σ, x: τ, y: σ | "what R becomes when its domain and converse domain are confined respectively within the types of x and y" (p. 434) |
| ✱65·11 | 435 | R(x<sub>y</sub>) = (t²'x) ↿ R ↾ (t'y) | Rel (Cls τ) σ | R: Rel (Cls τ) σ, x: τ, y: σ |  |
| ✱65·12 | 435 | R(x, y) = (t²'x) ↿ R ↾ (t²'y) | Rel (Cls τ) (Cls σ) | R: Rel (Cls τ) (Cls σ), x: τ, y: σ | "will have the domain and converse domain confined respectively to the types of t'x and t'y" (p. 434) |

<!-- END GENERATED df -->

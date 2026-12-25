import PM.Star21
/-!
  ✱30: descriptive functions (1910 print, pp. 245–250; summary pp. 245–248, numbered items
  pp. 248–250). The print has 33 numbered items: the definitions ✱30·01, ✱30·02 (p. 248) and 31
  propositions, ✱30·1 to ✱30·52. All 31 are proved here.

  "'R'y' is to mean 'the term x which has the relation R to y'" (p. 245): ✱30·01 is R'y = (ιx)(xRy). A
  description is an incomplete symbol, and ✱30·01 "means that 'R'y' may be written for '(ιx)(xRy)'
  everywhere, i.e. in indications of scope as well as elsewhere" (p. 246). In PM/Star14.lean a description
  (ιx)(φx) is written by its condition φ, given to `desc` (✱14·01, with the scope as the second argument)
  or to `exists1` (✱14·02). So R'y is here the condition x̂(xRy) itself, a formula with a hole, and it stands
  wherever the condition of (ιx)(xRy) stands:
    ✱30·01  R'y = (ιx)(xRy)       Df   (`QF.descFun R y`, `R ʻ y`)
    ✱30·02  R'S'y = R'(S'y)       Df   (`QF.descFunDesc R (S ʻ y)`, `R ʻ S ʻ y`)
    [R'y] . f(R'y)     is  `desc (R ʻ y) f`       ("the complete form", p. 246)
    E!R'y              is  `exists1 (R ʻ y)`      (p. 249, after ✱30·2)
  PM's sign is the inverted comma of R‘y; the notation uses ʻ (U+02BB), the character of the Gutenberg
  transcription. The docstrings write R'y.

  ✱30·02 "serves merely for the avoidance of brackets" (p. 246). "In interpreting R'(S'y), S'y is to be
  treated as an ordinary symbol until R'(S'y) has been eliminated by ✱30·01 and ✱14·01 or ✱14·02, and then
  the above definitions are to be applied to S'y" (p. 248). So R'(S'y) is (ιx){xR(S'y)}, with S'y in xR(S'y),
  its smallest scope: `descFunDesc R d` is the condition x̂{[d] . xRd}, for a description d of the argument.
  PM's Dem.s of ✱30·5 and ✱30·501 write their lines so ("xP(Q'z)").

  "All the conventions as to scope explained in ✱14 are to be transferred to R'x" (p. 246): an unmarked
  descriptive function has the smallest scope, so a = R'y is `desc (R ʻ y) fun z => ident a z`; of two, the
  one written first has the larger scope (p. 182), so R'y = S'y is
  `desc2 (R ʻ y) (S ʻ y) fun b c => ident b c`. ✱30·22, R'y = (ιx)(xRy), is stated with two descriptions, by
  that convention (its docstring says how it stands to ✱14·28). A relation in xRy is eliminated inside the
  description's condition, where it stands (`relHolds x R y`): the convention p. 204 states for classes,
  "the descriptions are to have a larger scope than the classes", applied to relations.

  As in PM/Star23.lean, a real relation R is a formula with two holes `R : V a → V b → QF V`, and the
  system of rules is `S`, so PM's relation S is written `S'` in Lean statements; the docstrings keep PM's
  letters. x and y may have different types, so R'y may be of another type than y.

  Statements were read from the page images of a scan of the 1910 print (pp. 247–250) and compared with the
  Gutenberg #78050 transcription. The transcription has ∃!R'y for the print's E!R'y at ✱30·12, ✱30·13, ✱30·14,
  ✱30·141, ✱30·142 and ✱30·18 (p. 248), and, in the summary's quotations (pp. 247–248), at ✱30·18, ✱30·37,
  ✱30·4 and ✱30·41. ∃! is defined for classes (✱24·03) and E! for descriptions (✱14·02); the print is followed.
  No other difference in the numbered statements was found.

  Each proof is written from PM's Dem., with differences that its docstring describes in part (in ✱30·501, for
  example, the second line differs from the print), or, where PM gives only a bracketed hint, is built from the
  hint, not always in its order; the comment on each Lean line gives PM's line or hint.
  `data/star30_ledger.json` records, per proposition, which cited propositions are used, which are not and what
  stands in their place, and which further ones the proof uses. Steps done silently are those of
  PM/Star11.lean's header and of PM/Star14.lean's.

  Names: `q30_1` is ✱30·1, and so on. P, Q, R, S are relations, as in PM; φ, ψ, χ, f are contexts of a term.
-/
namespace PM
open QF

namespace QF
variable {V : Ty → Type}
/-- ✱30·01 `R'y = (ιx)(xRy)` Df: the condition xRy of the description (ιx)(xRy), as a formula with a hole
    for x. `desc (descFun R y) f` is [R'y] . f(R'y), and `exists1 (descFun R y)` is E!R'y. -/
@[reducible] def descFun {a b : Ty} (R : V a → V b → QF V) (y : V b) : V a → QF V := fun x => relHolds x R y
/-- ✱30·02 `R'S'y = R'(S'y)` Df: R'd for a description d of the argument, given by its condition. By p. 248,
    ✱30·01 is applied first, which gives (ιx)(xRd), and then d is eliminated by ✱14·01 where it stands, with
    the scope xRd (the smallest). -/
@[reducible] def descFunDesc {a b : Ty} (R : V a → V b → QF V) (d : V b → QF V) : V a → QF V :=
  fun x => desc d fun c => relHolds x R c
end QF

/-! PM's sign for the definitions (scoped to `PM`). `R ʻ y` unfolds to `descFun R y` for a term y and to
    `descFunDesc R d` for a description d (told apart by the type of the argument), and associates to the
    right, so `R ʻ S ʻ y` is ✱30·02's R'(S'y). -/
/-- `R ʻ y`: `descFun R y` (✱30·01). -/
scoped infixr:80 " ʻ " => QF.descFun
/-- `R ʻ d`, d a description: `descFunDesc R d` (✱30·02). -/
scoped infixr:80 " ʻ " => QF.descFunDesc

variable {V : Ty → Type} {S : Sys V} {a b c : Ty}

/-! Checks of the notation: each statement is the definition it names. -/
theorem check_notation_descFun (R : V a → V b → QF V) (y : V b) : (R ʻ y) = fun x => relHolds x R y := rfl
theorem check_notation_descFunDesc (R : V a → V b → QF V) (S' : V b → V c → QF V) (z : V c) :
    (R ʻ S' ʻ z) = fun x => desc (S' ʻ z) fun w => relHolds x R w := rfl
/-- p. 246, "the complete form": `[R'y] . f(R'y) . = . [(ιx)(xRy)] . f{(ιx)(xRy)}`. -/
theorem check_star30_01_complete_form (R : V a → V b → QF V) (y : V b) (f : V a → QF V) :
    desc (R ʻ y) f = desc (fun x => relHolds x R y) f := rfl

/-! ## Further steps, each listed in the ledger where used -/

/-- (ιx)(φx) = (ιx)(φx) read as two descriptions (✱14·03), the first with the larger scope, is equivalent to
    ✱14·28's reading of it as one: `[(ιx)(φx)] . (ιx)(φx) = (ιx)(φx) . ≡ : [(ιx)(φx)] : [(ιx)(φx)] .
    (ιx)(φx) = (ιx)(φx)`. ✱14·242 gives `φx ≡ₓ x = b . ⊃ : b = b . ≡ . b = (ιx)(φx)`, and ✱5·32 puts the
    second member for the first in the product, under (∃b) by ✱10·11·281. `Reducibility` comes in by this
    route, through ✱14·242; it is not claimed that the statement needs it. -/
theorem qdescSelf [Reducibility S] (φ : V a → QF V) :
    QThm S (iff (desc φ fun b => ident b b) (desc2 φ φ fun b c => ident b c)) :=
  q10_11_281 fun b => QThm.mp (q14_242 φ (fun z => ident b z) b) (qiffMp (QL.t5_32 _ _ _))

/-- `R = S . ⊃ : xRy . ≡ₓ . xSy`: ✱21·43, and ✱10·1 at y under (x) (✱10·11·27). -/
theorem qrelEqAt [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (imp (relEq R S') (fiff (R ʻ y) (S' ʻ y))) :=
  qsyl (qiffMp (q21_43 R S'))
    (q10_11_27 fun x => q10_1 (fun y => iff (relHolds x R y) (relHolds x S' y)) y)

/-- Two propositions that each imply E and are equivalent when E holds are equivalent: from `⊢ : E . ⊃ . A ≡ B`,
    `⊢ . A ⊃ E`, `⊢ . B ⊃ E`, `⊢ . A ≡ B`. The halves of A ≡ B under E are taken by ✱3·26 and ✱3·27; A, which
    gives E and A, gives B (Comp ✱3·43, Imp ✱3·31), and B gives A in the same way. -/
theorem qiffOfUnder {E A B : QF V} (h : QThm S (imp E (iff A B))) (hA : QThm S (imp A E))
    (hB : QThm S (imp B E)) : QThm S (iff A B) :=
  qiffI (qsyl (qcomp hA (QL.t2_08 A)) (QThm.mp (qsyl h (QL.t3_26 _ _)) (QL.t3_31 _ _ _)))
    (qsyl (qcomp hB (QL.t2_08 B)) (QThm.mp (qsyl h (QL.t3_27 _ _)) (QL.t3_31 _ _ _)))

/-! ## ✱30·1–✱30·19 -/

/-- ✱30·1 `⊢ : [R'y] . f(R'y) . ≡ . [(ιx)(xRy)] . f(ιx)(xRy)` [✱4·2 . (✱30·01)] -/
theorem q30_1 (R : V a → V b → QF V) (y : V b) (f : V a → QF V) :
    QThm S (iff (desc (R ʻ y) f) (desc (fun x => relHolds x R y) f)) :=
  QL.t4_2 _                                                                       -- ✱4·2 . (✱30·01)

/-- ✱30·11 `⊢ :. [R'y] . f(R'y) . ≡ : (∃b) : xRy . ≡ₓ . x = b : fb` [✱30·1 . ✱14·1] -/
theorem q30_11 (R : V a → V b → QF V) (y : V b) (f : V a → QF V) :
    QThm S (iff (desc (R ʻ y) f)
      (ex fun b => QF.and (fiff (fun x => relHolds x R y) fun x => ident x b) (f b))) :=
  qiffTrans (q30_1 R y f) (q14_1 _ f)                                             -- ✱30·1 . ✱14·1

/-- ✱30·12 `⊢ :: E!R'y . ⊃ :. [R'y] . p ∨ χ(R'y) . ≡ : p . ∨ . [R'y] . χ(R'y)` [✱14·31] -/
theorem q30_12 [Reducibility S] (R : V a → V b → QF V) (y : V b) (χ : V a → QF V) (p : QF V) :
    QThm S (imp (exists1 (R ʻ y)) (iff (desc (R ʻ y) fun z => .or p (χ z)) (.or p (desc (R ʻ y) χ)))) :=
  q14_31 (R ʻ y) χ p                                                               -- ✱14·31

/-- ✱30·13 `⊢ :: E!R'y . ⊃ :. [R'y] . ∼χ(R'y) . ≡ . ∼{[R'y] . χ(R'y)}` [✱14·32]. ✱14·32 has ≡ after
    E!(ιx)(φx); its ⊃ half is ✱30·13. -/
theorem q30_13 [Reducibility S] (R : V a → V b → QF V) (y : V b) (χ : V a → QF V) :
    QThm S (imp (exists1 (R ʻ y)) (iff (desc (R ʻ y) fun z => .neg (χ z)) (.neg (desc (R ʻ y) χ)))) :=
  qiffMp (q14_32 (R ʻ y) χ)                                                        -- ✱14·32

/-- ✱30·14 `⊢ :: E!R'y . ⊃ :. [R'y] . p ⊃ χ(R'y) . ≡ : p . ⊃ . [R'y] . χ(R'y)` [✱14·33] -/
theorem q30_14 [Reducibility S] (R : V a → V b → QF V) (y : V b) (χ : V a → QF V) (p : QF V) :
    QThm S (imp (exists1 (R ʻ y)) (iff (desc (R ʻ y) fun z => imp p (χ z)) (imp p (desc (R ʻ y) χ)))) :=
  q14_33 (R ʻ y) χ p                                                               -- ✱14·33

/-- ✱30·141 `⊢ :: E!R'y . ⊃ :. [R'y] . χ(R'y) ⊃ p . ≡ : [R'y] . χ(R'y) . ⊃ . p` [✱14·331] -/
theorem q30_141 [Reducibility S] (R : V a → V b → QF V) (y : V b) (χ : V a → QF V) (p : QF V) :
    QThm S (imp (exists1 (R ʻ y)) (iff (desc (R ʻ y) fun z => imp (χ z) p) (imp (desc (R ʻ y) χ) p))) :=
  q14_331 (R ʻ y) χ p                                                              -- ✱14·331

/-- ✱30·142 `⊢ :: E!R'y . ⊃ :. [R'y] . p ≡ χ(R'y) . ≡ : p . ≡ . [R'y] . χ(R'y)` [✱14·332] -/
theorem q30_142 [Reducibility S] (R : V a → V b → QF V) (y : V b) (χ : V a → QF V) (p : QF V) :
    QThm S (imp (exists1 (R ʻ y)) (iff (desc (R ʻ y) fun z => iff p (χ z)) (iff p (desc (R ʻ y) χ)))) :=
  q14_332 (R ʻ y) χ p                                                              -- ✱14·332

/-- ✱30·15 `⊢ :. p : [R'y] . χ(R'y) : ≡ : [R'y] . p . χ(R'y)` [✱14·34], without E!R'y. -/
theorem q30_15 (R : V a → V b → QF V) (y : V b) (χ : V a → QF V) (p : QF V) :
    QThm S (iff (QF.and p (desc (R ʻ y) χ)) (desc (R ʻ y) fun z => QF.and p (χ z))) :=
  q14_34 (R ʻ y) χ p                                                               -- ✱14·34

/-- ✱30·16 `⊢ : [R'y] . f(R'y, S'z) . ≡ . [S'z] . f(R'y, S'z)` [✱14·113]. The description that is not marked has
    the smallest scope, f(R'y, S'z): on the left R'y has the larger scope (✱14·03), on the right S'z
    (✱14·04). ✱14·113 has the members in the other order. -/
theorem q30_16 {d : Ty} (R : V a → V b → QF V) (S' : V c → V d → QF V) (y : V b) (z : V d)
    (f : V a → V c → QF V) :
    QThm S (iff (desc2 (R ʻ y) (S' ʻ z) f) (desc2r (R ʻ y) (S' ʻ z) f)) :=
  qiffSymm (q14_113 (R ʻ y) (S' ʻ z) f)                                             -- ✱14·113

/-- ✱30·17 `⊢ :. [R'y] . f(R'y, S'z) . ≡ : (∃b, c) : xRy . ≡ₓ . x = b : xSz . ≡ₓ . x = c : f(b, c)` [✱14·112].
    The product of three factors is grouped from the right, as in ✱14·112 as formalized; ✱4·34 groups it from
    the left (equivalent by ✱4·32). -/
theorem q30_17 {d : Ty} (R : V a → V b → QF V) (S' : V c → V d → QF V) (y : V b) (z : V d)
    (f : V a → V c → QF V) :
    QThm S (iff (desc2 (R ʻ y) (S' ʻ z) f)
      (ex2 fun b c => QF.and (fiff (fun x => relHolds x R y) fun x => ident x b)
        (QF.and (fiff (fun x => relHolds x S' z) fun x => ident x c) (f b c)))) :=
  q14_112 (R ʻ y) (S' ʻ z) f                                                       -- ✱14·112

/-- ✱30·18 `⊢ :. E!R'y : (z) . φz : ⊃ . φ(R'y)` [✱14·18]: "what holds of everything holds of R'y, provided R'y
    exists" (p. 247). ✱14·18 has the hypotheses one after the other; they are joined by Imp (✱3·31). -/
theorem q30_18 (R : V a → V b → QF V) (y : V b) (φ : V a → QF V) :
    QThm S (imp (QF.and (exists1 (R ʻ y)) (.all φ)) (desc (R ʻ y) φ)) :=
  QThm.mp (q14_18 (R ʻ y) φ) (QL.t3_31 _ _ _)                                      -- ✱14·18

/-- ✱30·19 `⊢ :. R'y = b . ⊃ : ψ(R'y) . ≡ . ψb` [✱14·15] -/
theorem q30_19 [Reducibility S] (R : V a → V b → QF V) (y : V b) (ψ : V a → QF V) (b : V a) :
    QThm S (imp (desc (R ʻ y) fun z => ident z b) (iff (desc (R ʻ y) ψ) (ψ b))) :=
  q14_15 (R ʻ y) ψ b                                                               -- ✱14·15

/-! ## ✱30·2–✱30·22: the existence of R'y -/

/-- ✱30·2 `⊢ :. E!R'y . ≡ : (∃b) : xRy . ≡ₓ . x = b` [✱4·2 . ✱14·11 . (✱30·01)]: "we have to use the definition
    ✱30·01, not ✱30·1, because E!(ιx)(φx) is not of the form f(ιx)(φx)" (p. 249). E!R'y is E!(ιx)(xRy) by the
    definition (a macro), so ✱4·2 is not needed besides ✱14·11. -/
theorem q30_2 (R : V a → V b → QF V) (y : V b) :
    QThm S (iff (exists1 (R ʻ y)) (ex fun b => fiff (fun x => relHolds x R y) fun x => ident x b)) :=
  q14_11 (R ʻ y)                                                                   -- ✱14·11 . (✱30·01)

/-- ✱30·21 `⊢ :: E!R'y . ≡ :. (∃x) . xRy : xRy . zRy . ⊃_{x,z} . x = z` [✱14·203 . (✱30·01)] -/
theorem q30_21 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (iff (exists1 (R ʻ y)) (QF.and (ex fun x => relHolds x R y)
      (fimp2 (fun x z => QF.and (relHolds x R y) (relHolds z R y)) fun x z => ident x z))) :=
  q14_203 (R ʻ y)                                                                  -- ✱14·203 . (✱30·01)

/-- ✱30·22 `⊢ : E!R'y . ≡ . R'y = (ιx)(xRy)` [✱14·28 . (✱30·01)]: "we do not necessarily have R'y = (ιx)(xRy),
    which is only true when E!R'y" (p. 249). R'y and (ιx)(xRy) are written as two descriptions, so the one
    written first has the larger scope (p. 182; ✱14·03). By (✱30·01) the statement is E!(ιx)(xRy) . ≡ .
    (ιx)(xRy) = (ιx)(xRy), ✱14·28 for xRy, and ✱14·28, following PM's Dem. of it, eliminates its two occurrences
    as one (PM/Star14.lean); `qdescSelf` (✱14·242, ✱5·32) passes from that form to this one. `Reducibility`
    comes in by this route, through ✱14·242; it is not claimed that the statement needs it. The form with one
    elimination, `check_star30_22_one_description`, is proved in every system. -/
theorem q30_22 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (iff (exists1 (R ʻ y))
      (desc2 (R ʻ y) (fun x => relHolds x R y) fun b c => ident b c)) :=
  qiffTrans (q14_28 (R ʻ y)) (qdescSelf (R ʻ y))                                    -- ✱14·28 . (✱30·01)

/-- ✱30·22 with R'y and (ιx)(xRy) eliminated as one description, as ✱14·28's Dem. does: it is ✱14·28 for xRy. -/
theorem check_star30_22_one_description (R : V a → V b → QF V) (y : V b) :
    QThm S (iff (exists1 (R ʻ y)) (desc (R ʻ y) fun b => ident b b)) :=
  q14_28 (R ʻ y)

/-! ## ✱30·3–✱30·37 -/

/-- ✱30·3 `⊢ :. x = R'y . ≡ : zRy . ≡_z . z = x` [✱14·202]: "one of the most used propositions of this number"
    (p. 247). ✱14·202's chain is used end to end (`qfiffDescEq`: its links taken by ✱3·26, ✱3·27) and read from
    right to left. -/
theorem q30_3 [Reducibility S] (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (desc (R ʻ y) fun z => ident x z) (fiff (fun z => relHolds z R y) fun z => ident z x)) :=
  qiffSymm (qfiffDescEq (R ʻ y) x)                                                 -- ✱14·202

/-- ✱30·31 `⊢ :. x = R'y . ≡ : xRy : zRy . ⊃_z . z = x` [✱14·122 . ✱30·3]. The first link of ✱14·122 is taken by
    ✱3·26; it has the factors in the other order (✱4·3). -/
theorem q30_31 [Reducibility S] (R : V a → V b → QF V) (x : V a) (y : V b) :
    QThm S (iff (desc (R ʻ y) fun z => ident x z)
      (QF.and (relHolds x R y) (fimp (fun z => relHolds z R y) fun z => ident z x))) :=
  calc desc (R ʻ y) (fun z => ident x z)
      ≡ fiff (fun z => relHolds z R y) (fun z => ident z x) := q30_3 R x y         -- ✱30·3
    _ ≡ QF.and (fimp (fun z => relHolds z R y) fun z => ident z x) (relHolds x R y) :=
        QThm.mp (q14_122 (R ʻ y) x) (QL.t3_26 _ _)                                 -- ✱14·122
    _ ≡ QF.and (relHolds x R y) (fimp (fun z => relHolds z R y) fun z => ident z x) := QL.t4_3 _ _

/-- ✱30·32 `⊢ : E!R'y . ≡ . (R'y)Ry` [✱14·22] -/
theorem q30_32 [Reducibility S] (R : V a → V b → QF V) (y : V b) :
    QThm S (iff (exists1 (R ʻ y)) (desc (R ʻ y) fun z => relHolds z R y)) :=
  q14_22 (R ʻ y)                                                                   -- ✱14·22

/-- ✱30·33 `⊢ :: E!R'y . ⊃ :. ψ(R'y) : ≡ : (∃x) . xRy . ψx : ≡ : xRy . ⊃ₓ . ψx` [✱14·26]. The chain is stated as
    `A ≡ B . B ≡ C`. ✱14·26 has the first two members in the other order: its first link, taken by ✱3·26, is
    turned (✱4·21) and gives the first equivalence here; its two links together give the second by ✱4·22; and
    the two are joined by Comp (✱3·43). -/
theorem q30_33 [Reducibility S] (R : V a → V b → QF V) (y : V b) (ψ : V a → QF V) :
    QThm S (imp (exists1 (R ʻ y))
      (QF.and (iff (desc (R ʻ y) ψ) (ex fun x => QF.and (relHolds x R y) (ψ x)))
        (iff (ex fun x => QF.and (relHolds x R y) (ψ x)) (fimp (fun x => relHolds x R y) ψ)))) :=
  have h := q14_26 (R ʻ y) ψ                                                       -- ✱14·26
  qcomp (qimpIffSymm (qsyl h (QL.t3_26 _ _))) (qsyl h (QL.t4_22 _ _ _))

/-- ✱30·34 `⊢ :. xRy . ≡ₓ . xSy : ⊃ : E!R'y . ≡ . E!S'y` [✱14·271] -/
theorem q30_34 (R S' : V a → V b → QF V) (y : V b) :
    QThm S (imp (fiff (fun x => relHolds x R y) fun x => relHolds x S' y)
      (iff (exists1 (R ʻ y)) (exists1 (S' ʻ y)))) :=
  q14_271 (R ʻ y) (S' ʻ y)                                                         -- ✱14·271

/-- ✱30·341 `⊢ :. xRy . ≡ₓ . xSy : ⊃ : E!R'y . ≡ . R'y = S'y`. PM's Dem.: (1) by ✱14·21; (2) by ✱14·27 and Comm,
    the ≡ of ✱14·27 used left to right; "⊢ . (1) . (2) . ⊃ ⊢ . Prop" puts (1) under Hp by ✱2·02 and joins it with
    (2) by Comp (✱3·43). -/
theorem q30_341 [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (imp (fiff (fun x => relHolds x R y) fun x => relHolds x S' y)
      (iff (exists1 (R ʻ y)) (desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c))) :=
  have h1 : QThm S (imp (desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c) (exists1 (R ʻ y))) :=
    q14_21 (R ʻ y) fun b => desc (S' ʻ y) fun c => ident b c                       -- ✱14·21 (1)
  have h2 : QThm S (imp (fiff (R ʻ y) (S' ʻ y))
      (imp (exists1 (R ʻ y)) (desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c))) :=
    QThm.mp (qsyl (q14_27 (R ʻ y) (S' ʻ y)) (QL.t3_26 _ _)) (QL.t2_04 _ _ _)       -- ✱14·27 . Comm (2)
  qcomp h2 (QThm.mp h1 (QL.t2_02 _ _))                                            -- (1).(2)

/-- ✱30·35 `⊢ :. R = S . ⊃ : E!R'y . ≡ . E!S'y` [✱30·34 . ✱21·43]. ✱21·43 gives xRy ≡_{x,y} xSy, used at y under (x)
    by ✱10·1 with ✱10·11·27 (`qrelEqAt`). -/
theorem q30_35 [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (imp (relEq R S') (iff (exists1 (R ʻ y)) (exists1 (S' ʻ y)))) :=
  qsyl (qrelEqAt R S' y) (q30_34 R S' y)                                           -- ✱30·34 . ✱21·43

/-- ✱30·36 `⊢ : E!R'y . R = S . ⊃ . R'y = S'y` [✱14·27 . Imp . ✱21·43]. The ≡ of ✱14·27 is used left to right;
    ✱21·43's xRy ≡_{x,y} xSy at y is `qrelEqAt` (✱10·1 with ✱10·11·27), put for the antecedent under E!R'y by
    ✱2·06 (Syll); Imp is ✱3·31. -/
theorem q30_36 [Reducibility S] (R S' : V a → V b → QF V) (y : V b) :
    QThm S (imp (QF.and (exists1 (R ʻ y)) (relEq R S')) (desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c)) :=
  have h : QThm S (imp (exists1 (R ʻ y))
      (imp (relEq R S') (desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c))) :=
    qsyl (qsyl (q14_27 (R ʻ y) (S' ʻ y)) (QL.t3_26 _ _))
      (QThm.mp (qrelEqAt R S' y) (QL.t2_06 _ _ _))                                -- ✱14·27 . ✱21·43
  QThm.mp h (QL.t3_31 _ _ _)                                                      -- Imp

/-- ✱30·37 `⊢ : E!R'y . y = z . ⊃ . R'y = R'z`: "a proposition constantly referred to" (p. 247). PM's Dem.: (1) is
    ✱14·28, whose R'y = R'y is read as two descriptions here, as (2) needs (`qdescSelf`); (2) is ✱13·12 for the
    function R'y = R'ẑ of the argument, its ≡ used left to right; "⊢ . (1) . (2) . Ass": with the factors of Hp
    picked by ✱3·26, ✱3·27 and joined by Comp (✱3·43), Ass is ✱3·35. -/
theorem q30_37 [Reducibility S] (R : V a → V b → QF V) (y z : V b) :
    QThm S (imp (QF.and (exists1 (R ʻ y)) (ident y z)) (desc2 (R ʻ y) (R ʻ z) fun b c => ident b c)) :=
  let G : V b → QF V := fun w => desc2 (R ʻ y) (R ʻ w) fun b c => ident b c         -- R'y = R'ŵ
  have h1 : QThm S (imp (exists1 (R ʻ y)) (G y)) :=
    qiffMp (qiffTrans (q14_28 (R ʻ y)) (qdescSelf (R ʻ y)))                         -- ✱14·28 (1)
  have h2 : QThm S (imp (ident y z) (iff (G y) (G z))) := q13_12 G y z             -- ✱13·12 (2)
  qsyl (qcomp (qsyl (QL.t3_26 _ _) h1) (qsyl (QL.t3_27 _ _) (qsyl h2 (QL.t3_26 _ _))))
    (QL.t3_35 _ _)                                                                -- (1).(2).Ass

/-! ## ✱30·4–✱30·42 -/

/-- ✱30·4 `⊢ :. E!R'y . ⊃ : a = R'y . ≡ . aRy` [✱14·241]: "a very important proposition, of which the use is
    constant" (p. 249). ✱14·241 is used at a (✱10·1) and its ≡ turned. -/
theorem q30_4 [Reducibility S] (R : V a → V b → QF V) (u : V a) (y : V b) :
    QThm S (imp (exists1 (R ʻ y)) (iff (desc (R ʻ y) fun z => ident u z) (relHolds u R y))) :=
  qimpIffSymm (qsyl (q14_241 (R ʻ y))
    (q10_1 (fun x => iff (relHolds x R y) (desc (R ʻ y) fun z => ident x z)) u))   -- ✱14·241

/-- ✱30·41 `⊢ :. (y) . R'y = S'y . ≡ : (y) . E!R'y : R = S`. PM's Dem. (p. 250). In the line `✱14·13·142`, one half
    of x = R'y . ≡ . x = S'y is ✱14·142 (with Exp and Comm); the other is got here by ✱14·142 again, from
    S'y = R'y, which ✱14·131 gives (✱14·13 turns x = R'y, an identity with one description), so the proof uses
    ✱14·131 and not ✱14·13. In the line `(1) . ✱30·4`, ✱30·4 for S needs E!S'y, which is ✱14·21 for S'y = R'y. The
    lines act at (x, y), instantiated by ✱10·1 and generalized by ✱11·11·3. In (3), ✱10·11·27 takes ✱30·36
    to (y) . E!R'y . R = S . ⊃ . (y) . R'y = S'y, while PM's hypothesis is (y) . E!R'y : R = S; the other number
    PM cites, ✱10·35, is about (∃x). Its form for (x) is ✱10·33, whose Lean
    statement (`q10_33`, PM/Star10.lean) takes a real variable y; here the step is done instead with ✱30·36
    exported (Exp, Comm) by ✱10·11·21·27 and Imp. -/
theorem q30_41 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (iff (.all fun y => desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c)
      (QF.and (.all fun y => exists1 (R ʻ y)) (relEq R S'))) :=
  let E : V b → QF V := fun y => desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c
  have h1 : QThm S (imp (.all E) (.all fun y => exists1 (R ʻ y))) :=
    q10_11_27 fun y => q14_21 (R ʻ y) fun b => desc (S' ʻ y) fun c => ident b c     -- ✱14·21 . ✱10·11·27 (1)
  have t : ∀ y, QThm S (imp (E y) (desc2 (S' ʻ y) (R ʻ y) fun c b => ident c b)) := fun y =>
    qiffMp (q14_131 (R ʻ y) (S' ʻ y))
  have k1 : ∀ x y, QThm S (imp (E y) (iff (desc (R ʻ y) fun z => ident x z) (desc (S' ʻ y) fun z => ident x z))) :=
    fun x y => qcomp
      (QThm.mp (QThm.mp (q14_142 (R ʻ y) (S' ʻ y) x) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _))
      (qsyl (t y) (QThm.mp (QThm.mp (q14_142 (S' ʻ y) (R ʻ y) x) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)))  -- ✱14·13·142
  have k2 : ∀ x y, QThm S (imp (E y) (iff (relHolds x R y) (relHolds x S' y))) := fun x y =>
    calc relHolds x R y
        ≡[E y] desc (R ʻ y) (fun z => ident x z) :=
          qsyl (q14_21 (R ʻ y) fun b => desc (S' ʻ y) fun c => ident b c) (qimpIffSymm (q30_4 R x y))  -- (1).✱30·4
      _ ≡[E y] desc (S' ʻ y) (fun z => ident x z) := k1 x y
      _ ≡[E y] relHolds x S' y :=
          qsyl (qsyl (t y) (q14_21 (S' ʻ y) fun c => desc (R ʻ y) fun b => ident c b)) (q30_4 S' x y)  -- (1).✱30·4
  have h2 : QThm S (imp (.all E) (relEq R S')) :=
    qsyl (qiffMpr (q11_3 (.all E) _) |> QThm.mp (q11_11 fun x y => qsyl (q10_1 E y) (k2 x y)))
      (qiffMpr (q21_43 R S'))                                                      -- [✱21·43] (2)
  have h3 : QThm S (imp (QF.and (.all fun y => exists1 (R ʻ y)) (relEq R S')) (.all E)) :=
    have e : ∀ y : V b, QThm S (imp (relEq R S') (imp (exists1 (R ʻ y)) (E y))) := fun y =>
      QThm.mp (QThm.mp (q30_36 R S' y) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)           -- ✱30·36
    QThm.mp (QThm.mp (qsyl (q10_11_21 e) (q10_27 _ _)) (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)  -- [✱10·11·27·35] (3)
  qiffI (qcomp h1 h2) h3                                                          -- (1).(2).(3)

/-- ✱30·42 `⊢ :. (y) . E!R'y . ⊃ : (y) . R'y = S'y . ≡ . R = S` [✱30·41]. Of ✱30·41's two halves, the first gives
    R = S without the hypothesis (✱3·27, then ✱2·02), and the second is exported (✱3·3); the two are joined by
    Comp (✱3·43). -/
theorem q30_42 [Reducibility S] (R S' : V a → V b → QF V) :
    QThm S (imp (.all fun y => exists1 (R ʻ y))
      (iff (.all fun y => desc2 (R ʻ y) (S' ʻ y) fun b c => ident b c) (relEq R S'))) :=
  have h := q30_41 R S'                                                            -- ✱30·41
  qcomp (QThm.mp (qsyl (qiffMp h) (QL.t3_27 _ _)) (QL.t2_02 _ _))
    (QThm.mp (qiffMpr h) (QL.t3_3 _ _ _))

/-! ## ✱30·5–✱30·52: P'Q'z -/

/-- ✱30·5 `⊢ : E!P'Q'z . ⊃ . E!Q'z`. PM's Dem., one line per line; "[✱13·15]" takes bP(Q'z) from
    bP(Q'z) . ≡ . b = b (`qiff_refl_elim`), and in the last line ✱14·21, for the description Q'z in bP(Q'z), acts
    under (∃b), which is removed by ✱10·11·23. For ✱30·2 stands ✱14·11, applied to the condition xP(Q'z), since Q'z is
    a description. -/
theorem q30_5 (P : V a → V b → QF V) (Q : V b → V c → QF V) (z : V c) :
    QThm S (imp (exists1 (P ʻ Q ʻ z)) (exists1 (Q ʻ z))) :=
  let F : V a → QF V := fun x => desc (Q ʻ z) fun w => relHolds x P w               -- xP(Q'z)
  calc exists1 (P ʻ Q ʻ z)
      ≡ ex (fun b => fiff F fun x => ident x b) := q14_11 F                         -- ✱30·2
    _ ⊃ ex (fun b => iff (F b) (ident b b)) :=
        q10_11_28 fun b => q10_1 (fun x => iff (F x) (ident x b)) b                -- [✱10·1]
    _ ⊃ ex F := q10_11_28 fun b => qiff_refl_elim F b                              -- [✱13·15]
    _ ⊃ exists1 (Q ʻ z) :=
        QThm.mp (q10_11 fun x => q14_21 (Q ʻ z) fun w => relHolds x P w) (qiffMp (q10_23 _ _))  -- [✱14·21]

/-- The change of scope that the proof of ✱30·501 makes before ✱14·205 and that PM does not mention: in
    `bP(Q'z) : xP(Q'z) . ⊃ₓ . x = b` each Q'z has the smallest scope, and ✱14·205 takes one description with one
    scope. In PM's second line (∃c) takes in φb as well; here the scope is the product of these two factors, and
    φb is brought inside (∃c) afterwards (`q30_501`). For a description (ιx)(φx) and a relation P:
    `bP(ιx)(φx) : xP(ιx)(φx) . ⊃ₓ . x = b : ≡ :
    [(ιx)(φx)] : bP(ιx)(φx) : xP(ιx)(φx) . ⊃ₓ . x = b`. If φx ≡ₓ x = c, each side is bPc : xPc . ⊃ₓ . x = b
    (✱14·242 for each occurrence, ✱4·84 under (x) by ✱10·11·21·271, the factors by ✱4·38 with Comp); (∃c) is
    removed by ✱10·11·23, and each side implies E!(ιx)(φx) by ✱14·21 (`qiffOfUnder`). -/
theorem qdescScopeProd [Reducibility S] (φ : V b → QF V) (P : V a → V b → QF V) (u : V a) :
    QThm S (iff
      (QF.and (desc φ fun w => relHolds u P w)
        (fimp (fun x => desc φ fun w => relHolds x P w) fun x => ident x u))
      (desc φ fun w => QF.and (relHolds u P w) (fimp (fun x => relHolds x P w) fun x => ident x u))) :=
  let K : V b → QF V := fun w => QF.and (relHolds u P w) (fimp (fun x => relHolds x P w) fun x => ident x u)
  have h : ∀ c, QThm S (imp (fiff φ fun x => ident x c) (iff
      (QF.and (desc φ fun w => relHolds u P w)
        (fimp (fun x => desc φ fun w => relHolds x P w) fun x => ident x u)) (desc φ K))) := fun c =>
    calc QF.and (desc φ fun w => relHolds u P w)
          (fimp (fun x => desc φ fun w => relHolds x P w) fun x => ident x u)
        ≡[fiff φ fun x => ident x c] K c :=
          qsyl (qcomp (qimpIffSymm (q14_242 φ (fun w => relHolds u P w) c))
              (qsyl (q10_11_21 fun x => qsyl (qimpIffSymm (q14_242 φ (fun w => relHolds x P w) c))
                  (QL.t4_84 _ _ (ident x u))) (q10_271 _ _)))
            (QL.t4_38 _ _ _ _)
      _ ≡[fiff φ fun x => ident x c] desc φ K := q14_242 φ K c
  qiffOfUnder (QThm.mp (q10_11 h) (qiffMp (q10_23 _ _)))
    (qsyl (QL.t3_26 _ _) (q14_21 φ fun w => relHolds u P w)) (q14_21 φ K)

/-- ✱30·501 `⊢ : φ(P'Q'z) . ≡ . (∃b, c) . c = Q'z . b = P'c . φb`. PM's Dem.: its first line is ✱14·1 (the definition)
    and the first link of ✱14·122 (✱3·26), whose factors are commuted (✱4·3); the second is ✱14·205, after a
    change of scope (`qdescScopeProd`). In the print φb already stands inside (∃c) on this line; here ✱14·205 is
    used for the product without φb, so φb is still outside (∃c), and it is taken inside in the next step (✱10·35
    with φb second), which also puts b = P'c for bPc : xPc . ⊃ₓ . x = b by ✱14·122 and ✱14·202 (`qfiffDescEq`),
    PM's third line. Each acts under (∃b) (✱10·11·281), on a factor (✱4·36, with ✱4·3 for the second). The
    product of three factors is grouped from the left (✱4·34). -/
theorem q30_501 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (z : V c) (φ : V a → QF V) :
    QThm S (iff (desc (P ʻ Q ʻ z) φ) (ex2 fun u w =>
      QF.and (QF.and (desc (Q ʻ z) fun v => ident w v) (desc (P ʻ w) fun v => ident u v)) (φ u))) :=
  let F : V a → QF V := fun x => desc (Q ʻ z) fun w => relHolds x P w               -- xP(Q'z)
  let K : V a → V b → QF V := fun u w =>                                           -- bPc : xPc . ⊃ₓ . x = b
    QF.and (relHolds u P w) (fimp (fun x => relHolds x P w) fun x => ident x u)
  have k : ∀ (θ : V a → QF V) (u : V a),
      QThm S (iff (fiff θ fun x => ident x u) (QF.and (θ u) (fimp θ fun x => ident x u))) := fun θ u =>
    qiffTrans (QThm.mp (q14_122 θ u) (QL.t3_26 _ _)) (QL.t4_3 _ _)
  calc desc (P ʻ Q ʻ z) φ
      ≡ ex (fun u => QF.and (QF.and (F u) (fimp F fun x => ident x u)) (φ u)) :=
        q10_11_281 fun u => qandCongrL (φ u) (k F u)                               -- ✱14·1·122
    _ ≡ ex (fun u => QF.and (ex fun w => QF.and (desc (Q ʻ z) fun v => ident w v) (K u w)) (φ u)) :=
        q10_11_281 fun u => qandCongrL (φ u)
          (qiffTrans (qdescScopeProd (Q ʻ z) P u) (q14_205 (Q ʻ z) (K u)))         -- [✱14·205]
    _ ≡ ex2 (fun u w =>
          QF.and (QF.and (desc (Q ʻ z) fun v => ident w v) (desc (P ʻ w) fun v => ident u v)) (φ u)) :=
        q10_11_281 fun u => qiffTrans (qiffSymm (qex_and_perm _ (φ u)))
          (q10_11_281 fun w => qandCongrL (φ u) (qandCongrR _
            (qiffTrans (qiffSymm (k (P ʻ w) u)) (qfiffDescEq (P ʻ w) u))))         -- [✱14·122·202]

/-- ✱30·51 `⊢ : b = P'Q'z . ≡ . (∃c) . b = P'c . c = Q'z` [✱30·501 . ✱13·195]. ✱30·501 for φ the function b = x̂
    gives (∃b', c) . c = Q'z . b' = P'c . b = b'; ✱13·195 needs (∃b') innermost (✱11·23) and `b' = b . F b'`, so the
    last factor is put first (✱4·3) and turned by ✱13·16 (✱4·36), under the quantifiers; the factors of the
    result are commuted (✱4·3). -/
theorem q30_51 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (u : V a) (z : V c) :
    QThm S (iff (desc (P ʻ Q ʻ z) fun v => ident u v)
      (ex fun w => QF.and (desc (P ʻ w) fun v => ident u v) (desc (Q ʻ z) fun v => ident w v))) :=
  let A : V b → QF V := fun w => desc (Q ʻ z) fun v => ident w v
  let B : V a → V b → QF V := fun u' w => desc (P ʻ w) fun v => ident u' v
  calc desc (P ʻ Q ʻ z) (fun v => ident u v)
      ≡ ex2 (fun u' w => QF.and (QF.and (A w) (B u' w)) (ident u u')) :=
        q30_501 P Q z fun v => ident u v                                           -- ✱30·501
    _ ≡ ex2 (fun w u' => QF.and (QF.and (A w) (B u' w)) (ident u u')) := q11_23 _
    _ ≡ ex (fun w => QF.and (A w) (B u w)) :=
        q10_11_281 fun w => qiffTrans
          (q10_11_281 fun u' => qiffTrans (QL.t4_3 _ (ident u u')) (qandCongrL _ (q13_16 u u')))
          (q13_195 (fun u' => QF.and (A w) (B u' w)) u)                            -- ✱13·195
    _ ≡ ex (fun w => QF.and (B u w) (A w)) := q10_11_281 fun w => QL.t4_3 (A w) (B u w)

/-- ✱30·52 `⊢ : E!P'Q'z . ≡ . (∃b, c) . b = P'c . c = Q'z` [✱30·51 . ✱14·204]. ✱14·204 has P'Q'z = b, turned by
    ✱14·13, under (∃b) by ✱10·11·281. -/
theorem q30_52 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (z : V c) :
    QThm S (iff (exists1 (P ʻ Q ʻ z)) (ex2 fun u w =>
      QF.and (desc (P ʻ w) fun v => ident u v) (desc (Q ʻ z) fun v => ident w v))) :=
  qiffTrans (q14_204 (P ʻ Q ʻ z))                                                  -- ✱14·204
    (q10_11_281 fun u => qiffTrans (qiffSymm (q14_13 (P ʻ Q ʻ z) u)) (q30_51 P Q u z))  -- ✱30·51

end PM

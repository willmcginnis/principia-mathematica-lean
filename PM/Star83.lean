import PM.Star82
import PM.KindTypeClasses
/-!
  ✱83: selections from classes of classes (1910 print, pp. 531–539; summary pp. 531–532, numbered items pp. 532–539).
  The print has 54 numbered items, ✱83·1 to ✱83·904, and all are propositions. PM's S is `T` in Lean, where S names the
  system, and λ is `lam`.

  What the number is for: it puts ∈ for P in ✱80. A member R of ∈_Δ'κ picks out of each class α that is a member of κ a
  "representative" R'α (p. 531).

  State of the file: a draft. All 54 are stated; a proof that is still to be written is `sorry`.

  Types. κ and λ are classes of classes of things of any one kind, α and β classes of such things, and R, S, M and Q
  relations of such things to classes of them. ∈ is `ϵₖ` (✱62). ✱83·8 and ✱83·81 are about types; the four definitions
  of ✱63 and ✱64 that they need are in PM/KindTypeClasses.lean.

  Conditions that PM does not print. 27 of the 54 have a premise, on 34 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On R: ✱83·27 and ·271.
  - On α: ✱83·4, ·41, ·7 and ·71.
  - On κ: ✱83·12, ·13, ·43, ·44, ·55, ·56, ·57, ·58, ·72, ·73, ·74, ·8, ·81 and ·904.
  - On κ and λ: ✱83·3, ·31, ·63, ·64, ·641, ·65 and ·902.

  Scope, as in PM/Star51.lean, PM/Star80.lean and PM/Star81.lean: each printed description has the smallest printed
  proposition around it as its scope, and the one written first has the larger scope. In ∈_Δ'ι'α, ∈_Δ'(κ ∪ ι'α),
  ∈_Δ'(ι'α ∪ ι'β), Q_Δ'ᗡ'Q and ι'R'α the inner description has the scope of ✱30·02 (`QF.symFnVia`, `QF.symFnUnion`). In
  (R'α) ↓ α the description R'α stands outside the couple, as in ✱71·6 and ✱80·41. s'κ is the class that ✱40·02 defines,
  and no description.

  Brackets. R ⊍ ῐ ↾ λ is R ⊍ (ῐ ↾ λ), S ∸ ῐ ↾ λ is S ∸ (ῐ ↾ λ), and R ⊍ x ↓ α ∈ ∈_Δ'(κ ∪ ι'α) is (R ⊍ x ↓ α) ∈ ∈_Δ'(κ ∪
  ι'α).

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. No slip was found in a statement; one line of the Dem. of ✱83·74 has ∈_Δ'κ for
  D''∈_Δ'κ.

  Names: `q83_1` is ✱83·1, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k : Arg}

/-! ## ✱83·1 to ✱83·29 -/
section First
variable (R : Sym V (.rel k (.cls k))) (κ : Sym V (.cls (.cls k)))
/-- ✱83·1 `⊢ : ∃!∈_Δ'κ . ⊃ . Λ ∼∈ κ` -/
theorem q83_1 [Reducibility S] : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (Λₖ ∼∈ₖ κ)) := sorry
/-- ✱83·11 `⊢ : Λ ∈ κ . ⊃ . ∈_Δ'κ = Λ` [✱83·1 . Transp] -/
theorem q83_11 [Reducibility S] : QThm S (imp (Λₖ ∈ₖ κ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) := sorry
/-- ✱83·12 `⊢ . ∈_Δ'κ = (∈ ↾ κ)_Δ'κ` [✱80·23] κ has the premise that some φ! gives it, which PM does not print. -/
theorem q83_12 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc ((ϵₖ ↾ₖ κ)𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν) :=
  q80_23 qgivenMembership hκ
/-- ✱83·13 `⊢ : Λ ∼∈ κ . Q = ∈ ↾ κ . ⊃ . ∈_Δ'κ = Q_Δ'ᗡ'Q` [✱80·24 . ✱62·231] κ has the premise that some φ! gives it,
    which PM does not print. -/
theorem q83_13 [Reducibility S] (Q : Sym V (.rel k (.cls k)))
    {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (imp (QF.and (Λₖ ∼∈ₖ κ) (Q =ₖ ϵₖ ↾ₖ κ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) := sorry
/-- ✱83·14 `⊢ : ∃!∈_Δ'κ . Q = ∈ ↾ κ . ⊃ . ∈_Δ'κ = Q_Δ'ᗡ'Q` [✱83·1·13] Nothing is asked of κ, although ✱83·13 has a
    premise on that letter. -/
theorem q83_14 [Reducibility S] (Q : Sym V (.rel k (.cls k))) :
    QThm S (imp (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (Q =ₖ ϵₖ ↾ₖ κ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) := sorry
/-- ✱83·15 `⊢ . ∈_Δ'Λ = ι'Λ̇` [✱80·26] "Hence a product of 0 factors is 1" (p. 533). Λ is the null-class of classes. -/
theorem q83_15 [Reducibility S] :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ Λₖ) fun μ => symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k (.cls k)))) fun ν => μ =ₖ ν) :=
  q80_26 qgivenMembership
/-- ✱83·16 `⊢ : ∃!κ . ⊃ . Λ̇ ∼∈ ∈_Δ'κ` [✱80·28] -/
theorem q83_16 [Reducibility S] : QThm S (imp (∃!ₖ κ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => Λ̇ₖ ∼∈ₖ μ)) := sorry
/-- ✱83·2 `⊢ :. R ∈ ∈_Δ'κ . ⊃ : α ∈ κ . ≡ . E!R'α . ≡ . R'α ∈ α` [✱80·32 . ✱62·2] "Here R'α is the 'representative' of
    α" (p. 531). -/
theorem q83_2 [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (QF.and (iff (α ∈ₖ κ) (symE (R ʻₖ α))) (iff (symE (R ʻₖ α)) (symDesc (R ʻₖ α) fun x => x ∈ₖ α)))) := sorry
/-- ✱83·21 `⊢ : R ∈ ∈_Δ'κ . ⊃ . D'R ⊂ s'κ` [✱80·33 . ✱62·3] -/
theorem q83_21 [Reducibility S] :
    QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ sʻκ)) :=
  have h := QL.t2_08 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  qdomPut (qsyl (qselsOne h) (qmemGiven R _)) (qextSubL _) (qextGet (G := fun γ => symDomCls R ⊂ₖ γ) (qextSubR _)
    (qput (q62_3 κ)) (qsyl (q80_33 ϵₖ R κ) (qrelDom.imp R (qextSubL _))))
/-- ✱83·22 `⊢ : R ∈ ∈_Δ'κ . ⊃ . E!!R''κ . R''κ = D'R` [✱80·34] -/
theorem q83_22 [Reducibility S] : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (QF.and (E‼ₖ R ʻʻ κ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R ʻʻₖ κ =ₖ γ))) := sorry
/-- ✱83·23 `⊢ : R ∈ ∈_Δ'κ . ⊃ . D'R = x̂{(∃α) . α ∈ κ . x = R'α}` [✱80·35] -/
theorem q83_23 [Reducibility S] : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (𝐃ₖ ʻₖ R) fun γ =>
    γ =ₖ fun x => symEx fun α => QF.and (α ∈ₖ κ) (symDesc (R ʻₖ α) fun z => x =ₖ z))) := sorry
/-- ✱83·24 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . x ∈ α . ⊃ . [{R ∸ (R'α) ↓ α} ⊍ x ↓ α] ∈ ∈_Δ'κ` [✱80·41] -/
theorem q83_24 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) : QThm S (imp
    (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)) (x ∈ₖ α))
    (symDesc (R ʻₖ α) fun z => symCouple z α fun Q => symCouple x α fun M => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ =>
      (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) := sorry
/-- ✱83·25 `⊢ : ∃!∈_Δ'κ . ⊃ . ṡ'∈_Δ'κ = ∈ ↾ κ` [✱80·42] -/
theorem q83_25 [Reducibility S] :
    QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ṡʻμ =ₖ ϵₖ ↾ₖ κ)) := sorry
/-- ✱83·26 `⊢ : Q = ∈ ↾ κ . ∃!Q_Δ'κ . ⊃ . ṡ'Q_Δ'κ = Q` [✱83·12·25] -/
theorem q83_26 [Reducibility S] (Q : Sym V (.rel k (.cls k))) :
    QThm S (imp (QF.and (Q =ₖ ϵₖ ↾ₖ κ) (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))
    (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => ṡʻμ =ₖ Q)) := sorry
/-- ✱83·27 `⊢ :. R ⪽ ∈ . R ∈ 1 → Cls . ≡ : α ∈ ᗡ'R . ⊃_α . R'α ∈ α` [✱62·45 . ✱71·16] R has the premise that some φ!
    gives it, which PM does not print. -/
theorem q83_27 [Reducibility S] {R : Sym V (.rel k (.cls k))} (hR : QThm S (symGiven R)) :
    QThm S (iff (QF.and (R ⪽ₖ ϵₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
    (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun γ => α ∈ₖ γ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) := sorry
/-- ✱83·271 `⊢ :. R ∈ ∈_Δ'ᗡ'R . ≡ : α ∈ ᗡ'R . ⊃_α . R'α ∈ α` [✱83·27 . ✱80·14] R has the premise that some φ! gives it,
    which PM does not print. -/
theorem q83_271 [Reducibility S] {R : Sym V (.rel k (.cls k))} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => R ∈ₖ μ)
    (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun γ => α ∈ₖ γ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) := sorry
/-- ✱83·28 `⊢ :. R ∈ ∈_Δ'κ . ≡ : α ∈ κ . ⊃_α . R'α ∈ α : ᗡ'R = κ` [✱83·27 . ✱80·14 . ✱14·15] Nothing is asked of R and
    κ: each member asserts ᗡ'R = κ. -/
theorem q83_28 [Reducibility S] : QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (QF.and
    (symAll fun α => imp (α ∈ₖ κ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α)) (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ κ))) := sorry
/-- ✱83·29 `⊢ :. R ∈ ∈_Δ'κ . ≡ : α ∈ κ . ≡_α . R'α ∈ α : ᗡ'R = κ` [✱83·2·28] -/
theorem q83_29 [Reducibility S] : QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (QF.and
    (symAll fun α => iff (α ∈ₖ κ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α)) (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ κ))) := sorry
end First

/-! ## ✱83·3 to ✱83·44 -/
section Units
variable (κ lam : Sym V (.cls (.cls k))) (α : Sym V (.cls k))
/-- ✱83·3 `⊢ :. κ ∩ λ = Λ . ⊃ : M ∈ ∈_Δ'(κ ∪ λ) . ≡ . (∃R, S) . R ∈ ∈_Δ'κ . S ∈ ∈_Δ'λ . M = R ⊍ S` [✱80·66] κ and λ have
    the premise that some φ! gives each, which PM does not print. -/
theorem q83_3 [Reducibility S] (M : Sym V (.rel k (.cls k)))
    {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
    (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T =>
      QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T)))) :=
  sorry
/-- ✱83·31 `⊢ :. κ ∩ λ = Λ . ⊃ : R ∈ ∈_Δ'κ . S ∈ ∈_Δ'λ . ≡ . (∃M) . M ∈ ∈_Δ'(κ ∪ λ) . R = M ↾ κ . S = M ↾ λ` [✱80·67] κ
    and λ have the premise that some φ! gives each, which PM does not print. -/
theorem q83_31 [Reducibility S] (R T : Sym V (.rel k (.cls k)))
    {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
    (iff (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M =>
      QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) := sorry
/-- ✱83·4 `⊢ . ∈_Δ'ι'α = ↓α''α` [✱80·45 . ✱62·2] α has the premise that some φ! gives it, which PM does not print. -/
theorem q83_4 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => μ =ₖ (↓ₖ α) ʻʻₖ α) := sorry
/-- ✱83·41 `⊢ . ∈_Δ'ι'α sm α` [✱83·4 . ✱73·611] "This proposition shows that a cardinal product of one factor is equal
    to that one factor" (p. 533). α has the premise that some φ! gives it, which PM does not print. -/
theorem q83_41 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => symHolds μ 𝐬𝐦ₖ α) := sorry
/-- ✱83·42 `⊢ . ∈_Δ'ι''α = ι'(α ↿ ῐ) = ι'(ῐ ↾ ι''α)`. "This proposition shows that a cardinal product whose factors are
    all 1 is 1" (p. 534). -/
theorem q83_42 [Reducibility S] : QThm S (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ (ιₖ ʻʻₖ α)) fun μ => symDesc (ιₖ ʻₖ (α ↿ₖ ιₖ̆ₖ)) fun ν => μ =ₖ ν)
    (symDesc (ιₖ ʻₖ (α ↿ₖ ιₖ̆ₖ)) fun μ => symDesc (ιₖ ʻₖ (ιₖ̆ₖ ↾ₖ (ιₖ ʻʻₖ α))) fun ν => μ =ₖ ν)) := sorry
/-- ✱83·43 `⊢ : κ ⊂ 1 . ⊃ . ∈_Δ'κ = ι'(ῐ ↾ κ) = ι'(∈ ↾ κ)`. κ has the premise that some φ! gives it, which PM does not
    print. -/
theorem q83_43 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (imp (κ ⊂ₖ 𝟏ₖ) (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ιₖ ʻₖ (ιₖ̆ₖ ↾ₖ κ)) fun ν => μ =ₖ ν)
    (symDesc (ιₖ ʻₖ (ιₖ̆ₖ ↾ₖ κ)) fun μ => symDesc (ιₖ ʻₖ (ϵₖ ↾ₖ κ)) fun ν => μ =ₖ ν))) := sorry
/-- ✱83·44 `⊢ : κ ⊂ 1 . ⊃ . ∈_Δ'κ ∈ 1` [✱83·43 . ✱52·22] κ has the premise that some φ! gives it, which PM does not
    print. -/
theorem q83_44 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ ∈ₖ 𝟏ₖ)) := sorry
end Units

/-! ## ✱83·5 to ✱83·58 -/
section Changes
variable (R T : Sym V (.rel k (.cls k))) (κ lam : Sym V (.cls (.cls k))) (α : Sym V (.cls k)) (x : Sym V k)
/-- ✱83·5 `⊢ : R ∈ ∈_Δ'κ . α ∼∈ κ . x ∈ α . ⊃ . R ⊍ x ↓ α ∈ ∈_Δ'(κ ∪ ι'α)` -/
theorem q83_5 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∼∈ₖ κ)) (x ∈ₖ α))
    (symCouple x α fun Q => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ ∪ₖ β) (ιₖ ʻₖ α)) fun μ => R ⊍ₖ Q ∈ₖ μ)) := sorry
/-- ✱83·51 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . ⊃ . R ∸ (R'α) ↓ α ∈ ∈_Δ'(κ − ι'α)` [✱80·78] -/
theorem q83_51 [Reducibility S] : QThm S (imp
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ))
    (symDesc (R ʻₖ α) fun z => symCouple z α fun Q =>
      symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ α)) fun μ => R ∩̇ₖ ∸ₖQ ∈ₖ μ)) := sorry
/-- ✱83·52 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . x ∈ α . ⊃ . {R ∸ (R'α) ↓ α} ⊍ x ↓ α ∈ ∈_Δ'κ` [✱80·41] It is ✱83·24. -/
theorem q83_52 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)) (x ∈ₖ α))
    (symDesc (R ʻₖ α) fun z => symCouple z α fun Q => symCouple x α fun M => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ =>
      (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) := sorry
/-- ✱83·54 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . R ∈ ∈_Δ'κ . ⊃ . R ⊍ ῐ ↾ λ ∈ ∈_Δ'(κ ∪ λ)` -/
theorem q83_54 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam) ∈ₖ μ)) := sorry
/-- ✱83·55 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . S ∈ ∈_Δ'(κ ∪ λ) . ⊃ . S ∸ ῐ ↾ λ ∈ ∈_Δ'κ`. κ has the premise that some φ! gives it,
    which PM does not print. -/
theorem q83_55 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => T ∈ₖ μ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => T ∩̇ₖ ∸ₖ(ιₖ̆ₖ ↾ₖ lam) ∈ₖ μ)) := sorry
/-- ✱83·56 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . ⊃ . ∈_Δ'(κ ∪ λ) = M̂{(∃R) . R ∈ ∈_Δ'κ . M = R ⊍ ῐ ↾ λ}`. κ has the premise that some
    φ! gives it, which PM does not print. -/
theorem q83_56 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => μ =ₖ fun M => symEx fun R =>
      QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (M =ₖ R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam)))) := sorry
/-- ✱83·57 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . ⊃ . ∈_Δ'(κ ∪ λ) sm ∈_Δ'κ`. κ has the premise that some φ! gives it, which PM does
    not print. -/
theorem q83_57 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => symHolds μ 𝐬𝐦ₖ ν)) := sorry
/-- ✱83·58 `⊢ . ∈_Δ'κ sm ∈_Δ'(κ − 1)`. "This proposition shows that in a product any number of factors each equal to 1
    may be omitted without altering the value of the product" (p. 536). κ has the premise that some φ! gives it, which
    PM does not print. -/
theorem q83_58 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (κ −ₖ 𝟏ₖ)) fun ν => symHolds μ 𝐬𝐦ₖ ν) := sorry
end Changes

/-! ## ✱83·6 to ✱83·74 -/
section Domains
variable (R : Sym V (.rel k (.cls k))) (κ lam : Sym V (.cls (.cls k))) (α μ : Sym V (.cls k))
/-- ✱83·6 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . ⊃ . ∃!α ∩ D'R` -/
theorem q83_6 [Reducibility S] :
    QThm S (imp (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)) (symDesc (𝐃ₖ ʻₖ R) fun γ => ∃!ₖ α ∩ₖ γ)) :=
  sorry
/-- ✱83·61 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . α ∩ s'(κ − ι'α) = Λ . ⊃ . α ∩ D'R = ι'R'α` -/
theorem q83_61 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ))
      (symDesc (ιₖ ʻₖ α) fun β => α ∩ₖ sʻ(κ −ₖ β) =ₖ Λₖ))
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (symFnVia ιₖ (fun x => x) (R ʻₖ α)) fun β => α ∩ₖ γ =ₖ β)) := sorry
/-- ✱83·62 `⊢ : μ ∈ D''∈_Δ'κ . ⊃ . μ ⊂ s'κ` [✱83·21 . ✱37·63] -/
theorem q83_62 [Reducibility S] : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (μ ⊂ₖ sʻκ)) := sorry
/-- ✱83·63 `⊢ : s'κ ∩ s'λ = Λ . μ ∈ D''∈_Δ'(κ ∪ λ) . ⊃ . μ ∩ s'κ ∈ D''∈_Δ'κ . μ ∩ s'λ ∈ D''∈_Δ'λ`. κ and λ have the
    premise that some φ! gives each, which PM does not print. -/
theorem q83_63 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∩ₖ sʻκ ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => μ ∩ₖ sʻlam ∈ₖ 𝐃ₖ ʻʻₖ ν))) := sorry
/-- ✱83·64 `⊢ :. κ ∩ λ = Λ . ⊃ : μ ∈ D''∈_Δ'(κ ∪ λ) . ≡ . (∃ρ, σ) . ρ ∈ D''∈_Δ'κ . σ ∈ D''∈_Δ'λ . μ = ρ ∪ σ`. "Observe
    that the hypothesis required here is κ ∩ λ = Λ, not s'κ ∩ s'λ = Λ as in ✱83·63" (p. 537). κ and λ have the premise
    that some φ! gives each, which PM does not print. -/
theorem q83_64 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
    (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symEx fun ρ => symEx fun σ =>
      QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν))
        (μ =ₖ ρ ∪ₖ σ)))) := sorry
/-- ✱83·641 `⊢ :. s'κ ∩ s'λ = Λ . ⊃ : μ ∈ D''∈_Δ'(κ ∪ λ) . ≡ . (∃ρ, σ) . ρ ∈ D''∈_Δ'κ . σ ∈ D''∈_Δ'λ . μ = ρ ∪ σ`. κ and
    λ have the premise that some φ! gives each, which PM does not print. -/
theorem q83_641 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (sʻκ ∩ₖ sʻlam =ₖ Λₖ)
    (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symEx fun ρ => symEx fun σ =>
      QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν))
        (μ =ₖ ρ ∪ₖ σ)))) := sorry
/-- ✱83·65 `⊢ : s'κ ∩ s'λ = Λ . μ ∈ D''∈_Δ'(κ ∪ λ) . ⊃ . μ − s'κ ∈ D''∈_Δ'λ . μ − s'λ ∈ D''∈_Δ'κ`. κ and λ have the
    premise that some φ! gives each, which PM does not print. -/
theorem q83_65 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => μ −ₖ sʻκ ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ −ₖ sʻlam ∈ₖ 𝐃ₖ ʻʻₖ ν))) := sorry
/-- ✱83·66 `⊢ : ∃!∈_Δ'κ . ⊃ . s'D''∈_Δ'κ = s'κ`. "The hypothesis here cannot be dispensed with unless we assume the
    multiplicative axiom" (p. 532); nothing is proved here about that. -/
theorem q83_66 [Reducibility S] :
    QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => sʻ(𝐃ₖ ʻʻₖ μ) =ₖ sʻκ)) := sorry
/-- ✱83·7 `⊢ . D''∈_Δ'ι'α = ι''α` [✱83·4 . ✱55·261] α has the premise that some φ! gives it, which PM does not print. -/
theorem q83_7 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ ιₖ ʻʻₖ α) := sorry
/-- ✱83·71 `⊢ . D''∈_Δ'ι''α = ι'α . D'α ↿ ῐ = α`. D'α ↿ ῐ is D'(α ↿ ῐ). α has the premise that some φ! gives it, which
    PM does not print. -/
theorem q83_71 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ (ιₖ ʻʻₖ α)) fun μ => symDesc (ιₖ ʻₖ α) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ ν)
    (symDesc (𝐃ₖ ʻₖ (α ↿ₖ ιₖ̆ₖ)) fun γ => γ =ₖ α)) := sorry
/-- ✱83·72 `⊢ : κ ⊂ 1 . ⊃ . D''∈_Δ'κ = ι's'κ`. κ has the premise that some φ! gives it, which PM does not print. -/
theorem q83_72 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ιₖ ʻₖ (sʻκ)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ ν)) := sorry
/-- ✱83·73 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . ⊃ . D''∈_Δ'(κ ∪ λ) = σ̂{(∃ρ) . ρ ∈ D''∈_Δ'κ . σ = ρ ∪ s'λ}`. κ has the premise that
    some φ! gives it, which PM does not print. -/
theorem q83_73 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun σ => symEx fun ρ =>
      QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (σ =ₖ ρ ∪ₖ sʻlam))) := sorry
/-- ✱83·731 `⊢ :. λ ⊂ 1 . ⊃ : s'κ ∩ s'λ = Λ . ⊃ . κ ∩ λ = Λ` -/
theorem q83_731 [Reducibility S] : QThm S (imp (lam ⊂ₖ 𝟏ₖ) (imp (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (κ ∩ₖ lam =ₖ Λₖ))) := sorry
/-- ✱83·74 `⊢ : s'κ ∩ s'λ = Λ . λ ⊂ 1 . ⊃ . D''∈_Δ'(κ ∪ λ) sm D''∈_Δ'κ`. A line of the Dem., "μ, ν ∈ ∈_Δ'κ . ⊃ : μ ∩ s'λ
    = Λ", has no meaning in the print of 1910, since such a μ is a relation; the second edition has "μ, ν ∈ D''∈_Δ'κ"
    (p. 515). κ has the premise that some φ! gives it, which PM does not print. -/
theorem q83_74 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => symHolds (𝐃ₖ ʻʻₖ μ) 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) := sorry
end Domains

/-! ## ✱83·8 and ✱83·81: the types of ∈_Δ'κ and D''∈_Δ'κ -/
section TypesOf
/-- ✱83·8 `⊢ . ∈_Δ'κ ⊂ t₁₀'κ . ∈_Δ'κ ∈ t't₁₀'κ`. t₁₀'κ is the class of all relations of the type of those of things of
    the type of the members of members of κ to things of the type of the members of κ (`QF.symTypeOneZero`). κ has the
    premise that some φ! gives it, which PM does not print. -/
theorem q83_8 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOneZero κ fun ν => μ ⊂ₖ ν)
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOneZero κ fun ν => symTypeOf ν fun ρ => μ ∈ₖ ρ)) := sorry
/-- ✱83·81 `⊢ . D''∈_Δ'κ ⊂ t₀'κ . D''∈_Δ'κ ∈ t'κ`. "The type of D''∈_Δ'κ is the same as that of κ" (p. 532). κ has the
    premise that some φ! gives it, which PM does not print. -/
theorem q83_81 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => 𝐃ₖ ʻʻₖ μ ⊂ₖ symTypeZero κ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOf κ fun ρ => 𝐃ₖ ʻʻₖ μ ∈ₖ ρ)) :=
  have s := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership
  qandI (QThm.mp (q10_11 fun φ => qput (qtypeAny ((Arg.isKind _).red_p φ) κ))
      (qiffMpr ((s.is hκ).at ((qkfunImg 𝐃ₖ).ext (qextSubL _)))))
    (QThm.mp (qtypeOf hκ (qextMemCls _) (qtypeAny ((qkfunImg 𝐃ₖ).1 (symSelectionCls ϵₖ κ)) _))
      (qiffMpr ((s.is hκ).at (G := fun μ => symTypeOf κ fun ρ => 𝐃ₖ ʻʻₖ μ ∈ₖ ρ) (Kind.ext_desc
        (F := fun α μ => symDesc (ιₖ ʻₖ κ) fun β => 𝐃ₖ ʻʻₖ μ ∈ₖ α ∪ₖ −ₖβ) _ fun _ => Kind.ext_desc
          (F := fun β μ => 𝐃ₖ ʻʻₖ μ ∈ₖ _ ∪ₖ −ₖβ) _ fun _ => (qkfunImg 𝐃ₖ).ext (qextMem _)))))
end TypesOf

/-! ## ✱83·9 to ✱83·904 -/
section Existence
variable (α β : Sym V (.cls k))
/-- ✱83·9 `⊢ . ∃!∈_Δ'Λ` [✱83·15] -/
theorem q83_9 [Reducibility S] : QThm S (symDesc ((ϵₖ : Sym V (.rel k (.cls k)))𝚫ₖ ʻₖ Λₖ) fun μ => ∃!ₖ μ) := sorry
/-- ✱83·901 `⊢ : ∃!∈_Δ'ι'α . ≡ . ∃!α` [✱80·46 . ✱62·2] -/
theorem q83_901 [Reducibility S] :
    QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => ∃!ₖ μ) (∃!ₖ α)) := sorry
/-- ✱83·902 `⊢ : ∃!∈_Δ'(κ ∪ λ) . ≡ . ∃!∈_Δ'κ . ∃!∈_Δ'λ` [✱80·69] κ and λ have the premise that some φ! gives each, which
    PM does not print. -/
theorem q83_902 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ)
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) := sorry
/-- ✱83·903 `⊢ : ∃!∈_Δ'(ι'α ∪ ι'β) . ≡ . ∃!α . ∃!β` [✱83·901·902] -/
theorem q83_903 [Reducibility S] :
    QThm S (iff (symDesc (symFnUnion ϵₖ𝚫ₖ α β) fun μ => ∃!ₖ μ) (QF.and (∃!ₖ α) (∃!ₖ β))) := sorry
/-- ✱83·904 `⊢ : ∃!∈_Δ'(κ ∪ ι'β) . ≡ . ∃!∈_Δ'κ . ∃!β` [✱83·901·902] "✱83·9·904 lead to an inductive proof (to be given
    later) of ∃!∈_Δ'κ whenever κ is a finite class of classes none of which is Λ" (p. 539). κ has the premise that some
    φ! gives it, which PM does not print. -/
theorem q83_904 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => κ ∪ₖ γ) (ιₖ ʻₖ β)) fun μ => ∃!ₖ μ)
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (∃!ₖ β))) := sorry
end Existence
end PM

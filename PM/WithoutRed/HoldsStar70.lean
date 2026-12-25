import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.Star70
/-!
  ✱70: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star70.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱70·1 `⊢ : R ∈ α → β . ≡ . R⃗''ᗡ'R ⊂ α . R⃖''D'R ⊂ β` -/
theorem pred_70_1 : pmHolds% q70_1 := proved% 9 700
/-- ✱70·11 `⊢ :. R ∈ α → β . ≡ : y ∈ ᗡ'R . ⊃_y . R⃗'y ∈ α : x ∈ D'R . ⊃_x . R⃖'x ∈ β` -/
theorem pred_70_11 : pmHolds% q70_11 := proved% 9 700
/-- ✱70·12 `⊢ : R ∈ α → β . ≡ . R⃗''V ⊂ α ∪ ι'Λ . R⃖''V ⊂ β ∪ ι'Λ` -/
theorem pred_70_12 : pmHolds% q70_12 := proved% 9 700
/-- ✱70·13 `⊢ :. R ∈ α → β . ≡ : (y) . R⃗'y ∈ α ∪ ι'Λ : (x) . R⃖'x ∈ β ∪ ι'Λ` -/
theorem pred_70_13 : pmHolds% q70_13 := proved% 9 700
/-- ✱70·14 `⊢ :: R ∈ α → β . ≡ :. (y) : R⃗'y ∈ α . ∨ . R⃗'y = Λ :. (x) : R⃖'x ∈ β . ∨ . R⃖'x = Λ` -/
theorem pred_70_14 : pmHolds% q70_14 := proved% 9 700
/-- ✱70·15 `⊢ :. R ∈ α → β . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ α : ∃!R⃖'x . ⊃_x . R⃖'x ∈ β` -/
theorem pred_70_15 : pmHolds% q70_15 := proved% 9 700
/-- ✱70·16 `⊢ : R ∈ α → β . ≡ . D'R⃗ ⊂ α ∪ ι'Λ . D'R⃖ ⊂ β ∪ ι'Λ` -/
theorem pred_70_16 : pmHolds% q70_16 := proved% 9 700
/-- ✱70·17 `⊢ :: Λ ∈ α . ⊃ :. R ∈ α → β . ≡ : (y) . R⃗'y ∈ α : ∃!R⃖'x . ⊃_x . R⃖'x ∈ β` -/
theorem pred_70_17 : pmHolds% q70_17 := proved% 9 700
/-- ✱70·171 `⊢ :: Λ ∈ β . ⊃ :. R ∈ α → β . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ α : (x) . R⃖'x ∈ β` -/
theorem pred_70_171 : pmHolds% q70_171 := proved% 9 700
/-- ✱70·18 `⊢ :: Λ ∈ α . Λ ∈ β . ⊃ :. R ∈ α → β . ≡ : (y) . R⃗'y ∈ α : (x) . R⃖'x ∈ β` -/
theorem pred_70_18 : pmHolds% q70_18 := proved% 9 700
/-- ✱70·2 `⊢ . α → β = (α ∪ ι'Λ) → β = α → (β ∪ ι'Λ) = (α ∪ ι'Λ) → (β ∪ ι'Λ)` -/
theorem pred_70_2 : pmHolds% q70_2 := proved% 9 700
/-- ✱70·21 `⊢ . α → β = (α − ι'Λ) → β = α → (β − ι'Λ) = (α − ι'Λ) → (β − ι'Λ)` -/
theorem pred_70_21 : pmHolds% q70_21 := proved% 9 700
/-- ✱70·22 `⊢ . β → α = Cnv''(α → β)` -/
theorem pred_70_22 : pmHolds% q70_22 := proved% 9 700
/-- ✱70·3 `⊢ . α ⊂ γ . β ⊂ δ . ⊃ . α → β ⊂ γ → δ` -/
theorem pred_70_3 : pmHolds% q70_3 := proved% 9 700
/-- ✱70·31 `⊢ . (α → β) ∩ (γ → δ) = (α ∩ γ) → (β ∩ δ)` -/
theorem pred_70_31 : pmHolds% q70_31 := proved% 9 700
/-- ✱70·32 `⊢ . (α → β) ∪ (γ → δ) ⊂ (α ∪ γ) → (β ∪ δ)` -/
theorem pred_70_32 : pmHolds% q70_32 := proved% 9 700
/-- ✱70·4 `⊢ . α → Cls = R̂(R⃗''ᗡ'R ⊂ α)` -/
theorem pred_70_4 : pmHolds% q70_4 := proved% 9 700
/-- ✱70·41 `⊢ . Cls → β = R̂(R⃖''D'R ⊂ β)` -/
theorem pred_70_41 : pmHolds% q70_41 := proved% 9 700
/-- ✱70·42 `⊢ . α → β = (α → Cls) ∩ (Cls → β)` -/
theorem pred_70_42 : pmHolds% q70_42 := proved% 9 700
/-- ✱70·43 `⊢ :. R ∈ α → Cls . ≡ : y ∈ ᗡ'R . ⊃_y . R⃗'y ∈ α` -/
theorem pred_70_43 : pmHolds% q70_43 := proved% 9 700
/-- ✱70·431 `⊢ :. R ∈ Cls → β . ≡ : x ∈ D'R . ⊃_x . R⃖'x ∈ β` -/
theorem pred_70_431 : pmHolds% q70_431 := proved% 9 700
/-- ✱70·44 `⊢ : R ∈ α → Cls . ≡ . R⃗''V ⊂ α ∪ ι'Λ` -/
theorem pred_70_44 : pmHolds% q70_44 := proved% 9 700
/-- ✱70·441 `⊢ : R ∈ Cls → β . ≡ . R⃖''V ⊂ β ∪ ι'Λ` -/
theorem pred_70_441 : pmHolds% q70_441 := proved% 9 700
/-- ✱70·45 `⊢ : R ∈ α → Cls . ≡ . (y) . R⃗'y ∈ α ∪ ι'Λ` -/
theorem pred_70_45 : pmHolds% q70_45 := proved% 9 700
/-- ✱70·451 `⊢ : R ∈ Cls → β . ≡ . (x) . R⃖'x ∈ β ∪ ι'Λ` -/
theorem pred_70_451 : pmHolds% q70_451 := proved% 9 700
/-- ✱70·46 `⊢ :. R ∈ α → Cls . ≡ : (y) : R⃗'y ∈ α . ∨ . R⃗'y = Λ` -/
theorem pred_70_46 : pmHolds% q70_46 := proved% 9 700
/-- ✱70·461 `⊢ :. R ∈ Cls → β . ≡ : (x) : R⃖'x ∈ β . ∨ . R⃖'x = Λ` -/
theorem pred_70_461 : pmHolds% q70_461 := proved% 9 700
/-- ✱70·47 `⊢ :. R ∈ α → Cls . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ α` -/
theorem pred_70_47 : pmHolds% q70_47 := proved% 9 700
/-- ✱70·471 `⊢ :. R ∈ Cls → β . ≡ : ∃!R⃖'x . ⊃_x . R⃖'x ∈ β` -/
theorem pred_70_471 : pmHolds% q70_471 := proved% 9 700
/-- ✱70·48 `⊢ : R ∈ α → Cls . ≡ . D'R⃗ ⊂ α ∪ ι'Λ` -/
theorem pred_70_48 : pmHolds% q70_48 := proved% 9 700
/-- ✱70·481 `⊢ : R ∈ Cls → β . ≡ . D'R⃖ ⊂ β ∪ ι'Λ` -/
theorem pred_70_481 : pmHolds% q70_481 := proved% 9 700
/-- ✱70·5 `⊢ . Cls → α = Cnv''(α → Cls) . α → Cls = Cnv''(Cls → α)` -/
theorem pred_70_5 : pmHolds% q70_5 := proved% 9 700
/-- ✱70·54 `⊢ : ᗡ'R ∩ ᗡ'S = Λ . R, S ∈ α → Cls . ⊃ . R ⊍ S ∈ α → Cls` -/
theorem pred_70_54 : pmHolds% q70_54 := proved% 9 700
/-- ✱70·55 `⊢ : D'R ∩ D'S = Λ . R, S ∈ Cls → β . ⊃ . R ⊍ S ∈ Cls → β` -/
theorem pred_70_55 : pmHolds% q70_55 := proved% 9 700
/-- ✱70·56 `⊢ : D'R ∩ D'S = Λ . ᗡ'R ∩ ᗡ'S = Λ . R, S ∈ α → β . ⊃ . R ⊍ S ∈ α → β` -/
theorem pred_70_56 : pmHolds% q70_56 := proved% 9 700
/-- ✱70·57 `⊢ : C'R ∩ C'S = Λ . R, S ∈ α → β . ⊃ . R ⊍ S ∈ α → β` -/
theorem pred_70_57 : pmHolds% q70_57 := proved% 9 700
/-- ✱70·6 `⊢ : S ∈ α → Cls . R'''α ⊂ α ∪ ι'Λ . ⊃ . R | S ∈ α → Cls` -/
theorem pred_70_6 : pmHolds% q70_6 := proved% 9 700
/-- ✱70·61 `⊢ : R ∈ Cls → β . S̆'''β ⊂ β ∪ ι'Λ . ⊃ . R | S ∈ Cls → β` -/
theorem pred_70_61 : pmHolds% q70_61 := proved% 9 700
/-- ✱70·62 `⊢ : R ∈ α → Cls . ⊃ . R ↾ γ ∈ α → Cls` -/
theorem pred_70_62 : pmHolds% q70_62 := proved% 9 700
/-- ✱70·63 `⊢ : R ∈ Cls → β . ⊃ . δ ↿ R ∈ Cls → β` -/
theorem pred_70_63 : pmHolds% q70_63 := proved% 9 700
end PM.WithoutRed

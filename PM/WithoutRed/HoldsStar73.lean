import PM.WithoutRed.Correlators
import PM.WithoutRed.Letters
import PM.Star73
/-!
  ✱73: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star73.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱73·03 `⊢ : R ∈ α s̄m̄ β . ≡ . R ∈ 1 → 1 . α = D'R . β = ᗡ'R` -/
theorem pred_73_03 : pmHolds% q73_03 := proved% 9 700
/-- ✱73·142 `⊢ : R ↾ β ∈ α s̄m̄ β . ≡ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡ'R . α = R''β` -/
theorem pred_73_142 : pmHolds% q73_142 := proved% 9 700
/-- ✱73·301 `⊢ : R ∈ α s̄m̄ β . ≡ . R̆ ∈ β s̄m̄ α` -/
theorem pred_73_301 : pmHolds% q73_301 := proved% 9 700
/-- ✱73·31 `⊢ : α sm β . ≡ . β sm α` -/
theorem pred_73_31 : pmHolds% q73_31 := fun {V S} hS _ _ => byForms% hS 9 [Given.pairs_conv hS] 800
/-- ✱73·311 `⊢ : R ∈ α s̄m̄ β . S ∈ β s̄m̄ γ . ⊃ . R | S ∈ α s̄m̄ γ` -/
theorem pred_73_311 : pmHolds% q73_311 := proved% 9 700
/-- ✱73·32 `⊢ : α sm β . β sm γ . ⊃ . α sm γ` -/
theorem pred_73_32 : pmHolds% q73_32 := fun {V S} hS _ _ _ => byForms% hS 9 [Given.pairs_comp hS] 800
/-- ✱73·36 `⊢ :. α sm β . ⊃ : ∃!α . ≡ . ∃!β` -/
theorem pred_73_36 : pmHolds% q73_36 := proved% 9 700
/-- ✱73·37 `⊢ :. α sm β . ⊃ : γ sm α . ≡ . γ sm β` -/
theorem pred_73_37 : pmHolds% q73_37 := fun {V S} hS _ _ _ => byForms% hS 9 [Given.pairs_comp hS, Given.pairs_conv hS] 800
/-- ✱73·802 `⊢ : Hp ✱73·8 . ⊃ . R̆''p'κ ⊂ p'κ` -/
theorem pred_73_802 : pmHolds% q73_802 := proved% 9 900
/-- ✱73·86 `⊢ : ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . D'(R | S) = D'R . ᗡ'(R | S) ⊂ ᗡ'S . ᗡ'S ⊂ D'(R | S)` -/
theorem pred_73_86 : pmHolds% q73_86 := proved% 9 900
end PM.WithoutRed

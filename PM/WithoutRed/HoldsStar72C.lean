import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.Star72
/-!
  ✱72, ✱72·54 to ✱72·94: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star72.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱72·54 `⊢ : R ∈ 1 → 1 . ⊃ . Cnv'(R_∈ ↾ Cl'ᗡ'R) = (R̆)_∈ ↾ Cl'D'R` -/
theorem pred_72_54 : pmHolds% q72_54 := proved% 9 700
/-- ✱72·541 `⊢ : R ∈ 1 → 1 . S = R̆ . ⊃ . Cnv'(R_∈ ↾ D'S_∈) = S_∈ ↾ D'R_∈` -/
theorem pred_72_541 : pmHolds% q72_541 := proved% 9 700
/-- ✱72·55 `⊢ : R ∈ 1 → Cls . ⊃ . α ↿ R = R ↾ R̆''α = α ↿ R ↾ R̆''α` -/
theorem pred_72_55 : pmHolds% q72_55 := proved% 9 700
/-- ✱72·551 `⊢ : R ∈ Cls → 1 . ⊃ . R ↾ β = (R''β) ↿ R = (R''β) ↿ R ↾ β` -/
theorem pred_72_551 : pmHolds% q72_551 := proved% 9 700
/-- ✱72·57 `⊢ : Q ↾ λ ∈ 1 → Cls . λ = Q̆''μ . ⊃ . μ ∩ D'Q = Q''λ` -/
theorem pred_72_57 : pmHolds% q72_57 := proved% 9 700
/-- ✱72·59 `⊢ : R ∈ 1 → Cls . ⊃ . S | R | R̆ = S ↾ D'R` -/
theorem pred_72_59 : pmHolds% q72_59 := proved% 9 700
/-- ✱72·591 `⊢ : R ∈ Cls → 1 . ⊃ . S | R̆ | R = S ↾ ᗡ'R` -/
theorem pred_72_591 : pmHolds% q72_591 := proved% 9 700
/-- ✱72·6 `⊢ : R ∈ 1 → Cls . ᗡ'S ⊂ D'R . ⊃ . S | R | R̆ = S` -/
theorem pred_72_6 : pmHolds% q72_6 := proved% 9 700
/-- ✱72·601 `⊢ : R ∈ Cls → 1 . ᗡ'S ⊂ ᗡ'R . ⊃ . S | R̆ | R = S` -/
theorem pred_72_601 : pmHolds% q72_601 := proved% 9 700
/-- ✱72·61 `⊢ : R ∈ 1 → Cls . ᗡ'S ⊂ D'R . ⊃ . S | R | R̆ | S̆ = S | S̆` -/
theorem pred_72_61 : pmHolds% q72_61 := proved% 9 700
/-- ✱72·611 `⊢ : R ∈ Cls → 1 . ᗡ'S ⊂ ᗡ'R . ⊃ . S | R̆ | R | S̆ = S | S̆` -/
theorem pred_72_611 : pmHolds% q72_611 := proved% 9 700
/-- ✱72·62 `⊢ : R ∈ 1 → Cls . S = R | R̆ . ⊃ . S² = S . S = S̆` -/
theorem pred_72_62 : pmHolds% q72_62 := proved% 9 700
/-- ✱72·621 `⊢ :. R ∈ 1 → Cls . ⊃ : y(R̆ | R)z . ≡ . R'y = R'z` -/
theorem pred_72_621 : pmHolds% q72_621 := proved% 9 700
/-- ✱72·622 `⊢ :. R ∈ Cls → 1 . ⊃ : y(R | R̆)z . ≡ . R̆'y = R̆'z` -/
theorem pred_72_622 : pmHolds% q72_622 := proved% 9 700
/-- ✱72·63 `⊢ : R ∈ Cls → 1 . S = R | R̆ . ⊃ . S² = S . S = S̆` -/
theorem pred_72_63 : pmHolds% q72_63 := proved% 9 700
/-- ✱72·7 `⊢ : R ∈ 1 → Cls . ⊃ . R⃖ ↾ D'R ∈ 1 → 1` -/
theorem pred_72_7 : pmHolds% q72_7 := proved% 9 700
/-- ✱72·71 `⊢ : R ∈ Cls → 1 . ⊃ . R⃗ ↾ ᗡ'R ∈ 1 → 1` -/
theorem pred_72_71 : pmHolds% q72_71 := proved% 9 700
/-- ✱72·72 `⊢ : R ∈ 1 → 1 . ⊃ . R⃗ ↾ ᗡ'R, R⃖ ↾ D'R ∈ 1 → 1` -/
theorem pred_72_72 : pmHolds% q72_72 := proved% 9 700
/-- ✱72·9 `⊢ :. R ∈ 1 → Cls . S ⪽ R . ⊃ : E!S'y . ≡ . R'y = S'y . ≡ . y ∈ ᗡ'S` -/
theorem pred_72_9 : pmHolds% q72_9 := proved% 9 700
/-- ✱72·91 `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . ᗡ'(R ∸ S) = ᗡ'R − ᗡ'S` -/
theorem pred_72_91 : pmHolds% q72_91 := proved% 9 700
/-- ✱72·911 `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . D'(R ∸ S) = D'R − D'S` -/
theorem pred_72_911 : pmHolds% q72_911 := proved% 9 700
/-- ✱72·92 `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . S = R ↾ ᗡ'S` -/
theorem pred_72_92 : pmHolds% q72_92 := proved% 9 700
/-- ✱72·921 `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . S = (D'S) ↿ R` -/
theorem pred_72_921 : pmHolds% q72_921 := proved% 9 700
/-- ✱72·94 `⊢ :. R, S ∈ 1 → Cls . ⊃ : ∃̇!R ∩̇ S . ≡ . (∃y) . R'y = S'y` -/
theorem pred_72_94 : pmHolds% q72_94 := proved% 9 700
end PM.WithoutRed

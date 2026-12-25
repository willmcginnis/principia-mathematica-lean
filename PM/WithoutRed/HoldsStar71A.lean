import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.Star71
/-!
  ✱71, ✱71·01 to ✱71·232: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star71.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱71·01 `⊢ . 1 → Cls = R̂(R⃗''ᗡ'R ⊂ 1)` -/
theorem pred_71_01 : pmHolds% q71_01 := proved% 9 700
/-- ✱71·02 `⊢ . Cls → 1 = R̂(R⃖''D'R ⊂ 1)` -/
theorem pred_71_02 : pmHolds% q71_02 := proved% 9 700
/-- ✱71·03 `⊢ . 1 → 1 = R̂(R⃗''ᗡ'R ⊂ 1 . R⃖''D'R ⊂ 1)` -/
theorem pred_71_03 : pmHolds% q71_03 := proved% 9 700
/-- ✱71·04 `⊢ . 1 → 1 = (1 → Cls) ∩ (Cls → 1)` -/
theorem pred_71_04 : pmHolds% q71_04 := proved% 9 700
/-- ✱71·1 `⊢ : R ∈ 1 → Cls . ≡ . R⃗''ᗡ'R ⊂ 1` -/
theorem pred_71_1 : pmHolds% q71_1 := proved% 9 700
/-- ✱71·101 `⊢ : R ∈ Cls → 1 . ≡ . R⃖''D'R ⊂ 1` -/
theorem pred_71_101 : pmHolds% q71_101 := proved% 9 700
/-- ✱71·102 `⊢ : R ∈ 1 → 1 . ≡ . R⃗''ᗡ'R ⊂ 1 . R⃖''D'R ⊂ 1` -/
theorem pred_71_102 : pmHolds% q71_102 := proved% 9 700
/-- ✱71·103 `⊢ : R ∈ 1 → 1 . ≡ . R ∈ 1 → Cls . R ∈ Cls → 1` -/
theorem pred_71_103 : pmHolds% q71_103 := proved% 9 700
/-- ✱71·11 `⊢ : R ∈ 1 → Cls . ≡ . R⃗''V ⊂ 1 ∪ ι'Λ` -/
theorem pred_71_11 : pmHolds% q71_11 := proved% 9 700
/-- ✱71·111 `⊢ : R ∈ Cls → 1 . ≡ . R⃖''V ⊂ 1 ∪ ι'Λ` -/
theorem pred_71_111 : pmHolds% q71_111 := proved% 9 700
/-- ✱71·112 `⊢ : R ∈ 1 → 1 . ≡ . R⃗''V ⊂ 1 ∪ ι'Λ . R⃖''V ⊂ 1 ∪ ι'Λ` -/
theorem pred_71_112 : pmHolds% q71_112 := proved% 9 700
/-- ✱71·12 `⊢ : R ∈ 1 → Cls . ≡ . (y) . R⃗'y ∈ 1 ∪ ι'Λ` -/
theorem pred_71_12 : pmHolds% q71_12 := proved% 9 700
/-- ✱71·121 `⊢ : R ∈ Cls → 1 . ≡ . (x) . R⃖'x ∈ 1 ∪ ι'Λ` -/
theorem pred_71_121 : pmHolds% q71_121 := proved% 9 700
/-- ✱71·122 `⊢ :. R ∈ 1 → 1 . ≡ : (y) . R⃗'y ∈ 1 ∪ ι'Λ : (x) . R⃖'x ∈ 1 ∪ ι'Λ` -/
theorem pred_71_122 : pmHolds% q71_122 := proved% 9 700
/-- ✱71·13 `⊢ :. R ∈ 1 → Cls . ≡ : (y) : R⃗'y ∈ 1 . ∨ . R⃗'y = Λ` -/
theorem pred_71_13 : pmHolds% q71_13 := proved% 9 700
/-- ✱71·131 `⊢ :. R ∈ Cls → 1 . ≡ : (x) : R⃖'x ∈ 1 . ∨ . R⃖'x = Λ` -/
theorem pred_71_131 : pmHolds% q71_131 := proved% 9 700
/-- ✱71·132 `⊢ :: R ∈ 1 → 1 . ≡ :. (y) : R⃗'y ∈ 1 . ∨ . R⃗'y = Λ :. (x) : R⃖'x ∈ 1 . ∨ . R⃖'x = Λ` -/
theorem pred_71_132 : pmHolds% q71_132 := proved% 9 700
/-- ✱71·14 `⊢ :. R ∈ 1 → Cls . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ 1` -/
theorem pred_71_14 : pmHolds% q71_14 := proved% 9 700
/-- ✱71·141 `⊢ :. R ∈ Cls → 1 . ≡ : ∃!R⃖'x . ⊃_x . R⃖'x ∈ 1` -/
theorem pred_71_141 : pmHolds% q71_141 := proved% 9 700
/-- ✱71·142 `⊢ :. R ∈ 1 → 1 . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ 1 : ∃!R⃖'x . ⊃_x . R⃖'x ∈ 1` -/
theorem pred_71_142 : pmHolds% q71_142 := proved% 9 700
/-- ✱71·15 `⊢ : R ∈ 1 → Cls . ≡ . D'R⃗ ⊂ 1 ∪ ι'Λ` -/
theorem pred_71_15 : pmHolds% q71_15 := proved% 9 700
/-- ✱71·151 `⊢ : R ∈ Cls → 1 . ≡ . D'R⃖ ⊂ 1 ∪ ι'Λ` -/
theorem pred_71_151 : pmHolds% q71_151 := proved% 9 700
/-- ✱71·152 `⊢ : R ∈ 1 → 1 . ≡ . D'R⃗ ⊂ 1 ∪ ι'Λ . D'R⃖ ⊂ 1 ∪ ι'Λ` -/
theorem pred_71_152 : pmHolds% q71_152 := proved% 9 700
/-- ✱71·19 `⊢ : R ∈ 1 → Cls . ≡ . R | R̆ = I ↾ D'R` -/
theorem pred_71_19 : pmHolds% q71_19 := proved% 9 700
/-- ✱71·191 `⊢ : R ∈ Cls → 1 . ≡ . R̆ | R = I ↾ ᗡ'R` -/
theorem pred_71_191 : pmHolds% q71_191 := proved% 9 700
/-- ✱71·192 `⊢ : R ∈ 1 → 1 . ≡ . R | R̆ = I ↾ D'R . R̆ | R = I ↾ ᗡ'R` -/
theorem pred_71_192 : pmHolds% q71_192 := proved% 9 700
/-- ✱71·2 `⊢ . Cls → 1 = Cnv''(1 → Cls) . 1 → Cls = Cnv''(Cls → 1) . 1 → 1 = Cnv''(1 → 1)` -/
theorem pred_71_2 : pmHolds% q71_2 := proved% 9 700
/-- ✱71·21 `⊢ : R ∈ 1 → Cls . ≡ . R̆ ∈ Cls → 1` -/
theorem pred_71_21 : pmHolds% q71_21 := proved% 9 700
/-- ✱71·211 `⊢ : R ∈ Cls → 1 . ≡ . R̆ ∈ 1 → Cls` -/
theorem pred_71_211 : pmHolds% q71_211 := proved% 9 700
/-- ✱71·212 `⊢ : R ∈ 1 → 1 . ≡ . R̆ ∈ 1 → 1` -/
theorem pred_71_212 : pmHolds% q71_212 := proved% 9 700
/-- ✱71·22 `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . S ∈ 1 → Cls` -/
theorem pred_71_22 : pmHolds% q71_22 := proved% 9 700
/-- ✱71·221 `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . S ∈ Cls → 1` -/
theorem pred_71_221 : pmHolds% q71_221 := proved% 9 700
/-- ✱71·222 `⊢ : R ∈ 1 → 1 . S ⪽ R . ⊃ . S ∈ 1 → 1` -/
theorem pred_71_222 : pmHolds% q71_222 := proved% 9 700
/-- ✱71·223 `⊢ : R ∈ 1 → Cls . ⊃ . Rl'R ⊂ 1 → Cls` -/
theorem pred_71_223 : pmHolds% q71_223 := proved% 9 700
/-- ✱71·224 `⊢ : R ∈ Cls → 1 . ⊃ . Rl'R ⊂ Cls → 1` -/
theorem pred_71_224 : pmHolds% q71_224 := proved% 9 700
/-- ✱71·225 `⊢ : R ∈ 1 → 1 . ⊃ . Rl'R ⊂ 1 → 1` -/
theorem pred_71_225 : pmHolds% q71_225 := proved% 9 700
/-- ✱71·23 `⊢ : R ∈ 1 → Cls . ⊃ . R ∩̇ S ∈ 1 → Cls` -/
theorem pred_71_23 : pmHolds% q71_23 := proved% 9 700
/-- ✱71·231 `⊢ : R ∈ Cls → 1 . ⊃ . R ∩̇ S ∈ Cls → 1` -/
theorem pred_71_231 : pmHolds% q71_231 := proved% 9 700
/-- ✱71·232 `⊢ : R ∈ 1 → 1 . ⊃ . R ∩̇ S ∈ 1 → 1` -/
theorem pred_71_232 : pmHolds% q71_232 := proved% 9 700
end PM.WithoutRed

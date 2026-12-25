import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.Star72
/-!
  ✱72, ✱72·1 to ✱72·4: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star72.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱72·1 `⊢ . Λ̇ ∈ 1 → 1` -/
theorem pred_72_1 : pmHolds% q72_1 := proved% 9 700
/-- ✱72·11 `⊢ . Cnv ∈ 1 → 1` -/
theorem pred_72_11 : pmHolds% q72_11 := proved% 9 700
/-- ✱72·12 `⊢ . R⃗, R⃖ ∈ 1 → Cls` -/
theorem pred_72_12 : pmHolds% q72_12 := proved% 9 700
/-- ✱72·13 `⊢ . D ∈ 1 → Cls` -/
theorem pred_72_13 : pmHolds% q72_13 := proved% 9 700
/-- ✱72·131 `⊢ . ᗡ ∈ 1 → Cls` -/
theorem pred_72_131 : pmHolds% q72_131 := proved% 9 700
/-- ✱72·132 `⊢ . C ∈ 1 → Cls` -/
theorem pred_72_132 : pmHolds% q72_132 := proved% 9 700
/-- ✱72·15 `⊢ . P_∈ ∈ 1 → Cls` -/
theorem pred_72_15 : pmHolds% q72_15 := proved% 9 700
/-- ✱72·182 `⊢ . x ↓ y ∈ 1 → 1` -/
theorem pred_72_182 : pmHolds% q72_182 := proved% 9 700
/-- ✱72·19 `⊢ . Cl ∈ 1 → 1` -/
theorem pred_72_19 : pmHolds% q72_19 := proved% 9 700
/-- ✱72·191 `⊢ . Rl ∈ 1 → 1` -/
theorem pred_72_191 : pmHolds% q72_191 := proved% 9 700
/-- ✱72·192 `⊢ . Cl ex ∈ 1 → 1` -/
theorem pred_72_192 : pmHolds% q72_192 := proved% 9 700
/-- ✱72·193 `⊢ . Rl ex ∈ 1 → 1` -/
theorem pred_72_193 : pmHolds% q72_193 := proved% 9 700
/-- ✱72·2 `⊢ :. R, S ∈ 1 → Cls . ⊃ : x = R'S'z . ≡ . x(R | S)z . ≡ . x = (R | S)'z` -/
theorem pred_72_2 : pmHolds% q72_2 := proved% 9 700
/-- ✱72·201 `⊢ :. R, S ∈ Cls → 1 . ⊃ : z = S̆'R̆'x . ≡ . x(R | S)z . ≡ . z = (S̆ | R̆)'x` -/
theorem pred_72_201 : pmHolds% q72_201 := proved% 9 700
/-- ✱72·202 `⊢ :. R, S ∈ 1 → 1 . ⊃ : x = R'S'z . ≡ . x(R | S)z . ≡ . z = S̆'R̆'x` -/
theorem pred_72_202 : pmHolds% q72_202 := proved% 9 700
/-- ✱72·21 `⊢ :. R, S ∈ 1 → Cls . ⊃ : z ∈ S̆''ᗡ'R . ≡ . E!R'S'z . ≡ . E!(R | S)'z` -/
theorem pred_72_21 : pmHolds% q72_21 := proved% 9 700
/-- ✱72·211 `⊢ :. R, S ∈ Cls → 1 . ⊃ : x ∈ R''D'S . ≡ . E!S̆'R̆'x . ≡ . E!(S̆ | R̆)'x` -/
theorem pred_72_211 : pmHolds% q72_211 := proved% 9 700
/-- ✱72·23 `⊢ : R, S ∈ 1 → Cls . ⊃ . R''S''γ = x̂{(∃z) . z ∈ γ . x = R'S'z}` -/
theorem pred_72_23 : pmHolds% q72_23 := proved% 9 700
/-- ✱72·24 `⊢ :. R ∈ 1 → 1 . ⊃ : x ∈ D'R . ≡ . x = R'R̆'x` -/
theorem pred_72_24 : pmHolds% q72_24 := proved% 9 700
/-- ✱72·241 `⊢ :. R ∈ 1 → 1 . ⊃ : y ∈ ᗡ'R . ≡ . y = R̆'R'y` -/
theorem pred_72_241 : pmHolds% q72_241 := proved% 9 700
/-- ✱72·243 `⊢ :: R ∈ 1 → 1 . ⊃ :. z ∈ D'R . φz . ≡_z . ψ(R̆'z) : ≡ : φ(R'w) . ≡_w . w ∈ ᗡ'R . ψw` -/
theorem pred_72_243 : pmHolds% q72_243 := proved% 9 700
/-- ✱72·25 `⊢ :. R ∈ 1 → 1 : (y) . E!R'y : ⊃ . (y) . y = R̆'R'y` -/
theorem pred_72_25 : pmHolds% q72_25 := proved% 9 700
/-- ✱72·27 `⊢ . D = (∈ | D)⃗ . ᗡ = (∈ | ᗡ)⃗` -/
theorem pred_72_27 : pmHolds% q72_27 := proved% 9 700
/-- ✱72·31 `⊢ : ṡ'λ ∈ 1 → Cls . ⊃ . λ ⊂ 1 → Cls` -/
theorem pred_72_31 : pmHolds% q72_31 := proved% 9 700
/-- ✱72·311 `⊢ : ṡ'λ ∈ Cls → 1 . ⊃ . λ ⊂ Cls → 1` -/
theorem pred_72_311 : pmHolds% q72_311 := proved% 9 700
/-- ✱72·312 `⊢ : ṡ'λ ∈ 1 → 1 . ⊃ . λ ⊂ 1 → 1` -/
theorem pred_72_312 : pmHolds% q72_312 := proved% 9 700
/-- ✱72·4 `⊢ : R ∈ 1 → Cls . ⊃ . R̆''α ∩ R̆''β = R̆''(α ∩ β)` -/
theorem pred_72_4 : pmHolds% q72_4 := proved% 9 700
end PM.WithoutRed

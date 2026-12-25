import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.Star72
/-!
  ✱72, ✱72·401 to ✱72·53: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star72.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱72·401 `⊢ : R ∈ Cls → 1 . ⊃ . R''α ∩ R''β = R''(α ∩ β)` -/
theorem pred_72_401 : pmHolds% q72_401 := proved% 9 700
/-- ✱72·41 `⊢ : R ∈ 1 → Cls . α ∩ β = Λ . ⊃ . R̆''α ∩ R̆''β = Λ` -/
theorem pred_72_41 : pmHolds% q72_41 := proved% 9 700
/-- ✱72·411 `⊢ : R ∈ Cls → 1 . α ∩ β = Λ . ⊃ . R''α ∩ R''β = Λ` -/
theorem pred_72_411 : pmHolds% q72_411 := proved% 9 700
/-- ✱72·42 `⊢ : R ∈ 1 → Cls . ∃!R̆''α ∩ R̆''β . ⊃ . ∃!α ∩ β` -/
theorem pred_72_42 : pmHolds% q72_42 := proved% 9 700
/-- ✱72·421 `⊢ : R ∈ Cls → 1 . ∃!R''α ∩ R''β . ⊃ . ∃!α ∩ β` -/
theorem pred_72_421 : pmHolds% q72_421 := proved% 9 700
/-- ✱72·43 `⊢ : R ∈ 1 → Cls . R̆''α = R̆''β . ⊃ . α ∩ D'R = β ∩ D'R` -/
theorem pred_72_43 : pmHolds% q72_43 := proved% 9 700
/-- ✱72·431 `⊢ : R ∈ Cls → 1 . R''α = R''β . ⊃ . α ∩ ᗡ'R = β ∩ ᗡ'R` -/
theorem pred_72_431 : pmHolds% q72_431 := proved% 9 700
/-- ✱72·44 `⊢ : R ∈ 1 → Cls . α ⊂ D'R . β ⊂ D'R . R̆''α = R̆''β . ⊃ . α = β` -/
theorem pred_72_44 : pmHolds% q72_44 := proved% 9 700
/-- ✱72·441 `⊢ : R ∈ Cls → 1 . α ⊂ ᗡ'R . β ⊂ ᗡ'R . R''α = R''β . ⊃ . α = β` -/
theorem pred_72_441 : pmHolds% q72_441 := proved% 9 700
/-- ✱72·45 `⊢ : R ∈ 1 → Cls . ⊃ . (R̆)_∈ ↾ Cl'D'R ∈ 1 → 1` -/
theorem pred_72_45 : pmHolds% q72_45 := proved% 9 700
/-- ✱72·451 `⊢ : R ∈ Cls → 1 . ⊃ . R_∈ ↾ Cl'ᗡ'R ∈ 1 → 1` -/
theorem pred_72_451 : pmHolds% q72_451 := proved% 9 700
/-- ✱72·46 `⊢ :. R ∈ 1 → Cls . ⊃ : R̆''α = R̆''β . ≡ . α ∩ D'R = β ∩ D'R` -/
theorem pred_72_46 : pmHolds% q72_46 := proved% 9 700
/-- ✱72·461 `⊢ :. R ∈ Cls → 1 . ⊃ : R''α = R''β . ≡ . α ∩ ᗡ'R = β ∩ ᗡ'R` -/
theorem pred_72_461 : pmHolds% q72_461 := proved% 9 700
/-- ✱72·47 `⊢ :. R ∈ 1 → Cls . ⊃ : R̆''α = ᗡ'R . ≡ . D'R ⊂ α` -/
theorem pred_72_47 : pmHolds% q72_47 := proved% 9 700
/-- ✱72·471 `⊢ :. R ∈ Cls → 1 . ⊃ : R''α = D'R . ≡ . ᗡ'R ⊂ α` -/
theorem pred_72_471 : pmHolds% q72_471 := proved% 9 700
/-- ✱72·48 `⊢ :. R ∈ 1 → Cls . α, β ∈ Cl'D'R . ⊃ : R̆''α = R̆''β . ≡ . α = β` -/
theorem pred_72_48 : pmHolds% q72_48 := proved% 9 700
/-- ✱72·481 `⊢ :. R ∈ Cls → 1 . α, β ∈ Cl'ᗡ'R . ⊃ : R''α = R''β . ≡ . α = β` -/
theorem pred_72_481 : pmHolds% q72_481 := proved% 9 700
/-- ✱72·49 `⊢ :. Q ∈ 1 → Cls . ⊃ : ᗡ'(P | Q) = ᗡ'Q . ≡ . D'Q ⊂ ᗡ'P` -/
theorem pred_72_49 : pmHolds% q72_49 := proved% 9 700
/-- ✱72·491 `⊢ :. P ∈ Cls → 1 . ⊃ : D'(P | Q) = D'P . ≡ . ᗡ'P ⊂ D'Q` -/
theorem pred_72_491 : pmHolds% q72_491 := proved% 9 700
/-- ✱72·492 `⊢ :. P ∈ Cls → 1 . Q ∈ 1 → Cls . ⊃ : D'(P | Q) = D'P . ᗡ'(P | Q) = ᗡ'Q . ≡ . ᗡ'P = D'Q` -/
theorem pred_72_492 : pmHolds% q72_492 := proved% 9 700
/-- ✱72·5 `⊢ : R ∈ 1 → Cls . ⊃ . R''R̆''α = α ∩ D'R` -/
theorem pred_72_5 : pmHolds% q72_5 := proved% 9 700
/-- ✱72·501 `⊢ : R ∈ Cls → 1 . ⊃ . R̆''R''α = α ∩ ᗡ'R` -/
theorem pred_72_501 : pmHolds% q72_501 := proved% 9 700
/-- ✱72·502 `⊢ : R ∈ 1 → Cls . α ⊂ D'R . ⊃ . R''R̆''α = α` -/
theorem pred_72_502 : pmHolds% q72_502 := proved% 9 700
/-- ✱72·503 `⊢ : R ∈ Cls → 1 . α ⊂ ᗡ'R . ⊃ . R̆''R''α = α` -/
theorem pred_72_503 : pmHolds% q72_503 := proved% 9 700
/-- ✱72·504 `⊢ : λ ⊂ D'R_∈ . ⊃ . R_∈''R̆_∈''λ = λ` -/
theorem pred_72_504 : pmHolds% q72_504 := proved% 9 700
/-- ✱72·51 `⊢ : R ∈ 1 → Cls . α ⊂ D'R . β = R̆''α . ⊃ . α = R''β` -/
theorem pred_72_51 : pmHolds% q72_51 := proved% 9 700
/-- ✱72·511 `⊢ : R ∈ Cls → 1 . β ⊂ ᗡ'R . α = R''β . ⊃ . β = R̆''α` -/
theorem pred_72_511 : pmHolds% q72_511 := proved% 9 700
/-- ✱72·512 `⊢ :. R ∈ 1 → 1 . β ⊂ ᗡ'R . ⊃ : y ∈ β . ≡ . R'y ∈ R''β` -/
theorem pred_72_512 : pmHolds% q72_512 := proved% 9 700
/-- ✱72·513 `⊢ :. R ∈ 1 → 1 : (y) . E!R'y : ⊃ : y ∈ β . ≡ . R'y ∈ R''β` -/
theorem pred_72_513 : pmHolds% q72_513 := proved% 9 700
/-- ✱72·52 `⊢ :. R ∈ 1 → 1 . α ⊂ D'R . β ⊂ ᗡ'R . ⊃ : α = R''β . ≡ . β = R̆''α` -/
theorem pred_72_52 : pmHolds% q72_52 := proved% 9 700
/-- ✱72·53 `⊢ :. R ∈ 1 → 1 . ⊃ : β ⊂ ᗡ'R . α = R''β . ≡ . α ⊂ D'R . β = R̆''α` -/
theorem pred_72_53 : pmHolds% q72_53 := proved% 9 700
end PM.WithoutRed

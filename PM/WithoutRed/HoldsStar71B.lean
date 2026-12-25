import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.Star71
/-!
  ✱71, ✱71·233 to ✱71·381: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star71.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱71·233 `⊢ : R, S ∈ 1 → Cls . ⊃ . R ∩̇ S̆ ∈ 1 → 1` -/
theorem pred_71_233 : pmHolds% q71_233 := proved% 9 700
/-- ✱71·234 `⊢ : R, S ∈ Cls → 1 . ⊃ . R ∩̇ S̆ ∈ 1 → 1` -/
theorem pred_71_234 : pmHolds% q71_234 := proved% 9 700
/-- ✱71·235 `⊢ : R ∈ 1 → Cls . S ∈ Cls → 1 . ⊃ . R ∩̇ S ∈ 1 → 1` -/
theorem pred_71_235 : pmHolds% q71_235 := proved% 9 700
/-- ✱71·24 `⊢ : R, S ∈ 1 → Cls . ᗡ'R ∩ ᗡ'S = Λ . ⊃ . R ⊍ S ∈ 1 → Cls` -/
theorem pred_71_24 : pmHolds% q71_24 := proved% 9 700
/-- ✱71·241 `⊢ : R, S ∈ Cls → 1 . D'R ∩ D'S = Λ . ⊃ . R ⊍ S ∈ Cls → 1` -/
theorem pred_71_241 : pmHolds% q71_241 := proved% 9 700
/-- ✱71·242 `⊢ : R, S ∈ 1 → 1 . D'R ∩ D'S = Λ . ᗡ'R ∩ ᗡ'S = Λ . ⊃ . R ⊍ S ∈ 1 → 1` -/
theorem pred_71_242 : pmHolds% q71_242 := proved% 9 700
/-- ✱71·243 `⊢ : R, S ∈ 1 → 1 . C'R ∩ C'S = Λ . ⊃ . R ⊍ S ∈ 1 → 1` -/
theorem pred_71_243 : pmHolds% q71_243 := proved% 9 700
/-- ✱71·244 `⊢ : R, S ∈ 1 → Cls . R ↾ ᗡ'S ⪽ S . ⊃ . R ⊍ S ∈ 1 → Cls` -/
theorem pred_71_244 : pmHolds% q71_244 := proved% 9 700
/-- ✱71·245 `⊢ : R, S ∈ Cls → 1 . (D'S) ↿ R ⪽ S . ⊃ . R ⊍ S ∈ Cls → 1` -/
theorem pred_71_245 : pmHolds% q71_245 := proved% 9 700
/-- ✱71·25 `⊢ : R, S ∈ 1 → Cls . ⊃ . R | S ∈ 1 → Cls` -/
theorem pred_71_25 : pmHolds% q71_25 := proved% 9 700
/-- ✱71·251 `⊢ : R, S ∈ Cls → 1 . ⊃ . R | S ∈ Cls → 1` -/
theorem pred_71_251 : pmHolds% q71_251 := proved% 9 700
/-- ✱71·252 `⊢ : R, S ∈ 1 → 1 . ⊃ . R | S ∈ 1 → 1` -/
theorem pred_71_252 : pmHolds% q71_252 := proved% 9 700
/-- ✱71·26 `⊢ : R ∈ 1 → Cls . ⊃ . R ↾ γ ∈ 1 → Cls` -/
theorem pred_71_26 : pmHolds% q71_26 := proved% 9 700
/-- ✱71·261 `⊢ : R ∈ Cls → 1 . ⊃ . β ↿ R ∈ Cls → 1` -/
theorem pred_71_261 : pmHolds% q71_261 := proved% 9 700
/-- ✱71·27 `⊢ : R ∈ 1 → Cls . ⊃ . β ↿ R ∈ 1 → Cls` -/
theorem pred_71_27 : pmHolds% q71_27 := proved% 9 700
/-- ✱71·271 `⊢ : R ∈ Cls → 1 . ⊃ . R ↾ γ ∈ Cls → 1` -/
theorem pred_71_271 : pmHolds% q71_271 := proved% 9 700
/-- ✱71·28 `⊢ : R ∈ 1 → Cls . ⊃ . β ↿ R ↾ γ ∈ 1 → Cls` -/
theorem pred_71_28 : pmHolds% q71_28 := proved% 9 700
/-- ✱71·281 `⊢ : R ∈ Cls → 1 . ⊃ . β ↿ R ↾ γ ∈ Cls → 1` -/
theorem pred_71_281 : pmHolds% q71_281 := proved% 9 700
/-- ✱71·29 `⊢ : R ∈ 1 → 1 . ⊃ . β ↿ R, R ↾ γ, β ↿ R ↾ γ ∈ 1 → 1` -/
theorem pred_71_29 : pmHolds% q71_29 := proved% 9 700
/-- ✱71·31 `⊢ : R ∈ 1 → Cls . y ∈ ᗡ'R . ⊃ . (R'y)Ry` -/
theorem pred_71_31 : pmHolds% q71_31 := proved% 9 700
/-- ✱71·311 `⊢ : R ∈ Cls → 1 . x ∈ D'R . ⊃ . xR(R̆'x)` -/
theorem pred_71_311 : pmHolds% q71_311 := proved% 9 700
/-- ✱71·312 `⊢ : R ∈ 1 → 1 . x ∈ D'R . y ∈ ᗡ'R . ⊃ . xR(R̆'x) . (R'y)Ry` -/
theorem pred_71_312 : pmHolds% q71_312 := proved% 9 700
/-- ✱71·32 `⊢ :: R ∈ 1 → Cls . y ∈ ᗡ'R . ⊃ :. ψ(R'y) . ≡ : (∃x) . xRy . ψx : ≡ : xRy . ⊃_x . ψx` -/
theorem pred_71_32 : pmHolds% q71_32 := proved% 9 700
/-- ✱71·321 `⊢ :: R ∈ Cls → 1 . x ∈ D'R . ⊃ :. ψ(R̆'x) . ≡ : (∃y) . xRy . ψy : ≡ : xRy . ⊃_y . ψy` -/
theorem pred_71_321 : pmHolds% q71_321 := proved% 9 700
/-- ✱71·33 `⊢ :: R ∈ 1 → Cls . ⊃ :. ψ(R'y) : ≡ : (∃x) . xRy . ψx : ≡ : y ∈ ᗡ'R : xRy . ⊃_x . ψx` -/
theorem pred_71_33 : pmHolds% q71_33 := proved% 9 700
/-- ✱71·331 `⊢ :: R ∈ Cls → 1 . ⊃ :. ψ(R̆'x) . ≡ : (∃y) . xRy . ψy : ≡ : x ∈ D'R : xRy . ⊃_y . ψy` -/
theorem pred_71_331 : pmHolds% q71_331 := proved% 9 700
/-- ✱71·332 `⊢ :. R ∈ 1 → Cls . ⊃ : R'y ∈ α . ≡ . ∃!R⃗'y ∩ α . ≡ . y ∈ ᗡ'R . R⃗'y ⊂ α` -/
theorem pred_71_332 : pmHolds% q71_332 := proved% 9 700
/-- ✱71·333 `⊢ :. R ∈ Cls → 1 . ⊃ : R̆'x ∈ α . ≡ . ∃!R⃖'x ∩ α . ≡ . x ∈ D'R . R⃖'x ⊂ α` -/
theorem pred_71_333 : pmHolds% q71_333 := proved% 9 700
/-- ✱71·34 `⊢ : R ∈ 1 → Cls . R = S . y ∈ ᗡ'R . ⊃ . R'y = S'y` -/
theorem pred_71_34 : pmHolds% q71_34 := proved% 9 700
/-- ✱71·341 `⊢ : R ∈ Cls → 1 . R = S . x ∈ D'R . ⊃ . R̆'x = S̆'x` -/
theorem pred_71_341 : pmHolds% q71_341 := proved% 9 700
/-- ✱71·35 `⊢ :: R ∈ 1 → Cls . ⊃ :. y ∈ ᗡ'R ∪ ᗡ'S . ⊃_y . R'y = S'y : ≡ . R = S` -/
theorem pred_71_35 : pmHolds% q71_35 := proved% 9 700
/-- ✱71·351 `⊢ :: R ∈ Cls → 1 . ⊃ :. x ∈ D'R ∪ D'S . ⊃_x . R̆'x = S̆'x : ≡ . R = S` -/
theorem pred_71_351 : pmHolds% q71_351 := proved% 9 700
/-- ✱71·36 `⊢ :. R ∈ 1 → Cls . ⊃ : x = R'y . ≡ . xRy` -/
theorem pred_71_36 : pmHolds% q71_36 := proved% 9 700
/-- ✱71·361 `⊢ :. R ∈ Cls → 1 . ⊃ : y = R̆'x . ≡ . xRy` -/
theorem pred_71_361 : pmHolds% q71_361 := proved% 9 700
/-- ✱71·362 `⊢ :. R ∈ 1 → 1 . ⊃ : x = R'y . ≡ . xRy . ≡ . y = R̆'x` -/
theorem pred_71_362 : pmHolds% q71_362 := proved% 9 700
/-- ✱71·37 `⊢ :. R ∈ 1 → Cls . ⊃ : y ∈ R̆''α . ≡ . R'y ∈ α` -/
theorem pred_71_37 : pmHolds% q71_37 := proved% 9 700
/-- ✱71·371 `⊢ :. R ∈ Cls → 1 . ⊃ : x ∈ R''α . ≡ . R̆'x ∈ α` -/
theorem pred_71_371 : pmHolds% q71_371 := proved% 9 700
/-- ✱71·38 `⊢ : R ∈ 1 → Cls . ⊃ . R̆''(α − β) = R̆''α − R̆''β` -/
theorem pred_71_38 : pmHolds% q71_38 := proved% 9 700
/-- ✱71·381 `⊢ : R ∈ Cls → 1 . ⊃ . R''(α − β) = R''α − R''β` -/
theorem pred_71_381 : pmHolds% q71_381 := proved% 9 700
end PM.WithoutRed

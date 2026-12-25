import PM.WithoutRed.Correlators
import PM.WithoutRed.Letters
import PM.Star71
/-!
  ✱71, ✱71·4 to ✱71·701: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star71.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱71·4 `⊢ : R ∈ 1 → Cls . ⊃ . R''β = x̂{(∃y) . y ∈ β . x = R'y}` -/
theorem pred_71_4 : pmHolds% q71_4 := proved% 9 700
/-- ✱71·401 `⊢ : R ∈ Cls → 1 . ⊃ . R̆''β = ŷ{(∃x) . x ∈ β . y = R̆'x}` -/
theorem pred_71_401 : pmHolds% q71_401 := proved% 9 700
/-- ✱71·41 `⊢ : R ∈ 1 → Cls . ⊃ . D'R = x̂{(∃y) . x = R'y}` -/
theorem pred_71_41 : pmHolds% q71_41 := proved% 9 700
/-- ✱71·411 `⊢ : R ∈ Cls → 1 . ⊃ . ᗡ'R = ŷ{(∃x) . y = R̆'x}` -/
theorem pred_71_411 : pmHolds% q71_411 := proved% 9 700
/-- ✱71·42 `⊢ :: R ∈ 1 → Cls . β ⊂ ᗡ'R . ⊃ :. R''β ⊂ α . ≡ : y ∈ β . ⊃_y . R'y ∈ α` -/
theorem pred_71_42 : pmHolds% q71_42 := proved% 9 700
/-- ✱71·421 `⊢ :: R ∈ Cls → 1 . α ⊂ D'R . ⊃ :. R̆''α ⊂ β . ≡ : x ∈ α . ⊃_x . R̆'x ∈ β` -/
theorem pred_71_421 : pmHolds% q71_421 := proved% 9 700
/-- ✱71·43 `⊢ : R ∈ 1 → Cls . y ∈ α ∩ ᗡ'R . ⊃ . R'y ∈ R''α` -/
theorem pred_71_43 : pmHolds% q71_43 := proved% 9 700
/-- ✱71·431 `⊢ : R ∈ Cls → 1 . x ∈ α ∩ D'R . ⊃ . R̆'x ∈ R̆''α` -/
theorem pred_71_431 : pmHolds% q71_431 := proved% 9 700
/-- ✱71·44 `⊢ :: R ∈ 1 → Cls . α ⊂ ᗡ'R . ⊃ :. x ∈ R''α . ⊃_x . ψx : ≡ : y ∈ α . ⊃_y . ψ(R'y)` -/
theorem pred_71_44 : pmHolds% q71_44 := proved% 9 700
/-- ✱71·441 `⊢ :: R ∈ Cls → 1 . α ⊂ D'R . ⊃ :. y ∈ R̆''α . ⊃_y . ψy : ≡ : x ∈ α . ⊃_x . ψ(R̆'x)` -/
theorem pred_71_441 : pmHolds% q71_441 := proved% 9 700
/-- ✱71·45 `⊢ :. R ∈ 1 → Cls . ⊃ : (∃x) . x ∈ R''α . ψx . ≡ . (∃y) . y ∈ α . ψ(R'y)` -/
theorem pred_71_45 : pmHolds% q71_45 := proved% 9 700
/-- ✱71·451 `⊢ :. R ∈ Cls → 1 . ⊃ : (∃y) . y ∈ R̆''α . ψy . ≡ . (∃x) . x ∈ α . ψ(R̆'x)` -/
theorem pred_71_451 : pmHolds% q71_451 := proved% 9 700
/-- ✱71·46 `⊢ : R ∈ 1 → Cls . α ⊂ R''β . ⊃ . α = R''(R̆''α ∩ β)` -/
theorem pred_71_46 : pmHolds% q71_46 := proved% 9 700
/-- ✱71·461 `⊢ : R ∈ Cls → 1 . β ⊂ R̆''α . ⊃ . β = R̆''(R''β ∩ α)` -/
theorem pred_71_461 : pmHolds% q71_461 := proved% 9 700
/-- ✱71·47 `⊢ :. R ∈ 1 → Cls . ⊃ : α ⊂ R''β . ≡ . (∃γ) . γ ⊂ β . α = R''γ` -/
theorem pred_71_47 : pmHolds% q71_47 := fun {V S} hS R α β => byForms% hS 9 [given% hS Given.kC fun y => QF.and (.app1 β y) (ex fun x => QF.and (.app1 α x) (.app2 R x y))] 800
/-- ✱71·471 `⊢ :. R ∈ Cls → 1 . ⊃ : β ⊂ R̆''α . ≡ . (∃γ) . γ ⊂ α . β = R̆''γ` -/
theorem pred_71_471 : pmHolds% q71_471 := fun {V S} hS R β α => byForms% hS 9 [given% hS Given.kC fun x => QF.and (.app1 α x) (ex fun y => QF.and (.app1 β y) (.app2 R x y))] 800
/-- ✱71·48 `⊢ : R ∈ 1 → Cls . ⊃ . D'R_∈ = Cl'D'R` -/
theorem pred_71_48 : pmHolds% q71_48 := fun {V S} hS _ => byForms% hS 9 [Given.cimg hS] 800
/-- ✱71·481 `⊢ : R ∈ Cls → 1 . ⊃ . D'(R̆)_∈ = Cl'ᗡ'R` -/
theorem pred_71_481 : pmHolds% q71_481 := fun {V S} hS _ => byForms% hS 9 [Given.img hS] 800
/-- ✱71·5 `⊢ :. R ∈ 1 → Cls . ⊃ : xRy . ≡ . x = ῐ'R⃗'y` -/
theorem pred_71_5 : pmHolds% q71_5 := fun {V S} hS _ _ _ => byForms% hS 9 [Given.two hS] 800
/-- ✱71·501 `⊢ :. R ∈ Cls → 1 . ⊃ : xRy . ≡ . y = ῐ'R⃖'x` -/
theorem pred_71_501 : pmHolds% q71_501 := fun {V S} hS _ _ _ => byForms% hS 9 [Given.two hS] 800
/-- ✱71·51 `⊢ : R ∈ 1 → Cls . y ∈ ᗡ'R . ⊃ . R'y = ῐ'R⃗'y` -/
theorem pred_71_51 : pmHolds% q71_51 := proved% 9 700
/-- ✱71·511 `⊢ : R ∈ Cls → 1 . x ∈ D'R . ⊃ . R̆'x = ῐ'R⃖'x` -/
theorem pred_71_511 : pmHolds% q71_511 := proved% 9 700
/-- ✱71·53 `⊢ : R ∈ 1 → Cls . R̆'x = R̆'y . ⊃ . x = y` -/
theorem pred_71_53 : pmHolds% q71_53 := proved% 9 700
/-- ✱71·531 `⊢ : R ∈ Cls → 1 . R'y = R'z . ⊃ . y = z` -/
theorem pred_71_531 : pmHolds% q71_531 := proved% 9 700
/-- ✱71·532 `⊢ :. R ∈ 1 → 1 . ⊃ : R'y = R'z . ⊃ . y = z : R̆'x = R̆'y . ⊃ . x = y` -/
theorem pred_71_532 : pmHolds% q71_532 := proved% 9 700
/-- ✱71·54 `⊢ :: R ∈ 1 → Cls . ⊃ :. R ∈ 1 → 1 . ≡ : R'y = R'z . ⊃_{y,z} . y = z` -/
theorem pred_71_54 : pmHolds% q71_54 := proved% 9 700
/-- ✱71·55 `⊢ :: R ∈ 1 → Cls . ⊃ :. R ↾ β ∈ 1 → 1 . ≡ : y, z ∈ β . R'y = R'z . ⊃_{y,z} . y = z` -/
theorem pred_71_55 : pmHolds% q71_55 := proved% 9 700
/-- ✱71·56 `⊢ :. R ∈ 1 → 1 . y ∈ ᗡ'R . ⊃ : R'y = R'z . ≡ . y = z` -/
theorem pred_71_56 : pmHolds% q71_56 := proved% 9 700
/-- ✱71·561 `⊢ :. R ∈ 1 → 1 . x ∈ D'R . ⊃ : R̆'x = R̆'y . ≡ . x = y` -/
theorem pred_71_561 : pmHolds% q71_561 := proved% 9 700
/-- ✱71·61 `⊢ : T ∈ 1 → Cls . ⊃ . Q'''T⃗''(ᗡ'T ∩ α) = Q⃗''T''α` -/
theorem pred_71_61 : pmHolds% q71_61 := proved% 9 700
/-- ✱71·611 `⊢ : T ∈ Cls → 1 . ⊃ . Q'''T⃖''(D'T ∩ α) = Q⃗''T̆''α` -/
theorem pred_71_611 : pmHolds% q71_611 := proved% 9 700
/-- ✱71·612 `⊢ : T ∈ 1 → Cls . ⊃ . Q̆'''T⃗''(ᗡ'T ∩ α) = Q⃖''T''α` -/
theorem pred_71_612 : pmHolds% q71_612 := proved% 9 700
/-- ✱71·613 `⊢ : T ∈ Cls → 1 . ⊃ . Q̆'''T⃖''(D'T ∩ α) = Q⃖''T̆''α` -/
theorem pred_71_613 : pmHolds% q71_613 := proved% 9 700
/-- ✱71·7 `⊢ :. Q ∈ 1 → Cls . ⊃ : xP | Qz . ≡ . xP(Q'z)` -/
theorem pred_71_7 : pmHolds% q71_7 := proved% 9 700
/-- ✱71·701 `⊢ :. Q ∈ Cls → 1 . ⊃ : xQ | Pz . ≡ . (Q̆'x)Pz` -/
theorem pred_71_701 : pmHolds% q71_701 := proved% 9 700
end PM.WithoutRed

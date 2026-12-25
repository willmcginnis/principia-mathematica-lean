import PM.WithoutRed.Correlators
import PM.WithoutRed.Letters
import PM.Star62
/-!
  ✱62: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star62.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱62·1 `⊢ : x ∈ α . ≡ . x ∈ α` -/
theorem pred_62_1 : pmHolds% q62_1 := proved% 9 700
/-- ✱62·2 `⊢ . ∈⃗'α = α` -/
theorem pred_62_2 : pmHolds% q62_2 := proved% 9 700
/-- ✱62·21 `⊢ . ∈⃖'x = α̂(x ∈ α)` -/
theorem pred_62_21 : pmHolds% q62_21 := proved% 9 700
/-- ✱62·22 `⊢ . D'∈ = V` -/
theorem pred_62_22 : pmHolds% q62_22 := proved% 9 700
/-- ✱62·23 `⊢ . ᗡ'∈ = Cls − ι'Λ` -/
theorem pred_62_23 : pmHolds% q62_23 := proved% 9 700
/-- ✱62·231 `⊢ : κ ⊂ ᗡ'∈ . ≡ . Λ ∼∈ κ` -/
theorem pred_62_231 : pmHolds% q62_231 := proved% 9 700
/-- ✱62·24 `⊢ . ∈ ❘ ∈̆ = V̇` -/
theorem pred_62_24 : pmHolds% q62_24 := proved% 9 700
/-- ✱62·25 `⊢ . ∈̆ ❘ ∈ = α̂β̂{∃!(α ∩ β)}` -/
theorem pred_62_25 : pmHolds% q62_25 := proved% 9 700
/-- ✱62·26 `⊢ . R = ∈ ❘ R⃗` -/
theorem pred_62_26 : pmHolds% q62_26 := proved% 9 700
/-- ✱62·32 `⊢ . s = ∈_∈ = ∈²⃗` -/
theorem pred_62_32 : pmHolds% q62_32 := proved% 9 700
/-- ✱62·33 `⊢ . ∈⃗ = I ↾ Cls` -/
theorem pred_62_33 : pmHolds% q62_33 := proved% 9 700
/-- ✱62·34 `⊢ . P_∈ = sg'(P ❘ ∈)` -/
theorem pred_62_34 : pmHolds% q62_34 := proved% 9 700
/-- ✱62·4 `⊢ . ∈ ↾ κ = x̂α̂(x ∈ α . α ∈ κ)` -/
theorem pred_62_4 : pmHolds% q62_4 := proved% 9 700
/-- ✱62·41 `⊢ . ᗡ'∈ ↾ κ = κ − ι'Λ` -/
theorem pred_62_41 : pmHolds% q62_41 := proved% 9 700
/-- ✱62·42 `⊢ : Λ ∼∈ κ . ⊃ . ᗡ'∈ ↾ κ = κ` -/
theorem pred_62_42 : pmHolds% q62_42 := proved% 9 700
/-- ✱62·45 `⊢ :. R ⪽ ∈ . E!!R''ᗡ'R . ≡ : α ∈ ᗡ'R . ⊃_α . R'α ∈ α` -/
theorem pred_62_45 : pmHolds% q62_45 := proved% 9 700
/-- ✱62·51 `⊢ : E!ῐ'α . ⊃ . ῐ'α = ∈'α` -/
theorem pred_62_51 : pmHolds% q62_51 := fun {V S} hS _ => byForms% hS 9 [Given.two hS] 800
end PM.WithoutRed

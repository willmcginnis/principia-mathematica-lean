import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.Star60
/-!
  ✱60: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star60.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱60·1 `⊢ : κ Cl α . ≡ . κ = β̂(β ⊂ α)` -/
theorem pred_60_1 : pmHolds% q60_1 := proved% 9 700
/-- ✱60·11 `⊢ : κ Cl ex α . ≡ . κ = β̂(β ⊂ α . ∃!β)` -/
theorem pred_60_11 : pmHolds% q60_11 := proved% 9 700
/-- ✱60·12 `⊢ . Cl'α = β̂(β ⊂ α)` -/
theorem pred_60_12 : pmHolds% q60_12 := proved% 9 700
/-- ✱60·13 `⊢ . Cl ex'α = β̂(β ⊂ α . ∃!β)` -/
theorem pred_60_13 : pmHolds% q60_13 := proved% 9 700
/-- ✱60·14 `⊢ . E!Cl'α` -/
theorem pred_60_14 : pmHolds% q60_14 := proved% 9 700
/-- ✱60·15 `⊢ . E!Cl ex'α` -/
theorem pred_60_15 : pmHolds% q60_15 := proved% 9 700
/-- ✱60·2 `⊢ : β ∈ Cl'α . ≡ . β ⊂ α` -/
theorem pred_60_2 : pmHolds% q60_2 := proved% 9 700
/-- ✱60·21 `⊢ : β ∈ Cl ex'α . ≡ . β ⊂ α . ∃!β` -/
theorem pred_60_21 : pmHolds% q60_21 := proved% 9 700
/-- ✱60·22 `⊢ : β ∈ Cl ex'α . ≡ . β ∈ Cl'α . ∃!β` -/
theorem pred_60_22 : pmHolds% q60_22 := proved% 9 700
/-- ✱60·23 `⊢ : β ∈ Cl ex'α . ≡ . β ∈ Cl'α − ι'Λ` -/
theorem pred_60_23 : pmHolds% q60_23 := proved% 9 700
/-- ✱60·24 `⊢ . Cl ex'α = Cl'α − ι'Λ` -/
theorem pred_60_24 : pmHolds% q60_24 := proved% 9 700
/-- ✱60·3 `⊢ . Λ ∈ Cl'α` -/
theorem pred_60_3 : pmHolds% q60_3 := proved% 9 700
/-- ✱60·31 `⊢ . ∃!Cl'α` -/
theorem pred_60_31 : pmHolds% q60_31 := proved% 9 700
/-- ✱60·32 `⊢ . Cl'Λ = ι'Λ` -/
theorem pred_60_32 : pmHolds% q60_32 := proved% 9 700
/-- ✱60·321 `⊢ : α = Λ . ≡ . Cl'α = ι'α` -/
theorem pred_60_321 : pmHolds% q60_321 := proved% 9 700
/-- ✱60·33 `⊢ . Cl ex'Λ = Λ ∩ Cls` -/
theorem pred_60_33 : pmHolds% q60_33 := proved% 9 700
/-- ✱60·34 `⊢ . α ∈ Cl'α` -/
theorem pred_60_34 : pmHolds% q60_34 := proved% 9 700
/-- ✱60·35 `⊢ : ∃!α . ⊃ . α ∈ Cl ex'α` -/
theorem pred_60_35 : pmHolds% q60_35 := proved% 9 700
/-- ✱60·36 `⊢ : ∃!α . ⊃ . ∃!Cl ex'α` -/
theorem pred_60_36 : pmHolds% q60_36 := proved% 9 700
/-- ✱60·361 `⊢ : ∃!α . ≡ . ∃!Cl ex'α` -/
theorem pred_60_361 : pmHolds% q60_361 := proved% 9 700
/-- ✱60·362 `⊢ . Cl'ι'x = ι'Λ ∪ ι'ι'x` -/
theorem pred_60_362 : pmHolds% q60_362 := proved% 9 700
/-- ✱60·371 `⊢ : α ∈ 1 . ⊃ . Cl'α ⊂ 0 ∪ 1` -/
theorem pred_60_371 : pmHolds% q60_371 := proved% 9 700
/-- ✱60·39 `⊢ . Cl'(ι'x ∪ ι'y) = ι'Λ ∪ ι'ι'x ∪ ι'ι'y ∪ ι'(ι'x ∪ ι'y)` -/
theorem pred_60_39 : pmHolds% q60_39 := proved% 9 700
/-- ✱60·4 `⊢ : β ∈ Cl'α . γ ⊂ β . ⊃ . γ ∈ Cl'α` -/
theorem pred_60_4 : pmHolds% q60_4 := proved% 9 700
/-- ✱60·41 `⊢ : β ∈ Cl'α . ⊃ . β ∩ γ ∈ Cl'α` -/
theorem pred_60_41 : pmHolds% q60_41 := proved% 9 700
/-- ✱60·42 `⊢ : β ∈ Cl'α . γ ⊂ β . ∃!γ . ⊃ . γ ∈ Cl ex'α` -/
theorem pred_60_42 : pmHolds% q60_42 := proved% 9 700
/-- ✱60·43 `⊢ : β, γ ∈ Cl'α . ≡ . β ∪ γ ∈ Cl'α` -/
theorem pred_60_43 : pmHolds% q60_43 := proved% 9 700
/-- ✱60·44 `⊢ : β ∈ Cl'α . γ ∈ Cl ex'α . ⊃ . β ∪ γ ∈ Cl ex'α` -/
theorem pred_60_44 : pmHolds% q60_44 := proved% 9 700
/-- ✱60·45 `⊢ : ρ ∈ Cl'(α ∪ β) . ≡ . (∃γ, δ) . γ ∈ Cl'α . δ ∈ Cl'β . ρ = γ ∪ δ` -/
theorem pred_60_45 : pmHolds% q60_45 := proved% 9 700
/-- ✱60·5 `⊢ . s'Cl'α = α` -/
theorem pred_60_5 : pmHolds% q60_5 := proved% 9 700
/-- ✱60·501 `⊢ . s'Cl ex'α = α` -/
theorem pred_60_501 : pmHolds% q60_501 := proved% 9 700
/-- ✱60·51 `⊢ . p'Cl'α = Λ` -/
theorem pred_60_51 : pmHolds% q60_51 := proved% 9 700
/-- ✱60·55 `⊢ : Cl'α = Cl'β . ≡ . α = β` -/
theorem pred_60_55 : pmHolds% q60_55 := proved% 9 700
/-- ✱60·56 `⊢ : Cl ex'α = Cl ex'β . ≡ . α = β` -/
theorem pred_60_56 : pmHolds% q60_56 := proved% 9 700
/-- ✱60·7 `⊢ . Cl'α ∈ Cls²` -/
theorem pred_60_7 : pmHolds% q60_7 := proved% 9 700
/-- ✱60·71 `⊢ . Cls² = Cl'Cls` -/
theorem pred_60_71 : pmHolds% q60_71 := proved% 9 700
/-- ✱60·72 `⊢ . Cls³ = Cl'Cls²` -/
theorem pred_60_72 : pmHolds% q60_72 := proved% 9 700
end PM.WithoutRed

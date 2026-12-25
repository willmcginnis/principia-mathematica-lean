import PM.WithoutRed.ByForms
import PM.WithoutRed.Letters
import PM.Star61
/-!
  ✱61: the propositions that are theorems without the axioms of reducibility on the third reading of "predicative", for predicative
  letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). `pmHolds%` takes the statement from PM/Star61.lean (PM/WithoutRed/Letters.lean). The proofs are found by the program of
  PM/WithoutRed/ByForms.lean, and Lean's kernel checks them.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱61·1 `⊢ : λ Rl P . ≡ . λ = R̂(R ⪽ P)` -/
theorem pred_61_1 : pmHolds% q61_1 := proved% 9 700
/-- ✱61·11 `⊢ : λ Rl ex P . ≡ . λ = R̂(R ⪽ P . ∃̇!R)` -/
theorem pred_61_11 : pmHolds% q61_11 := proved% 9 700
/-- ✱61·12 `⊢ . Rl'P = R̂(R ⪽ P)` -/
theorem pred_61_12 : pmHolds% q61_12 := proved% 9 700
/-- ✱61·13 `⊢ . Rl ex'P = R̂(R ⪽ P . ∃̇!R)` -/
theorem pred_61_13 : pmHolds% q61_13 := proved% 9 700
/-- ✱61·14 `⊢ . E!Rl'P` -/
theorem pred_61_14 : pmHolds% q61_14 := proved% 9 700
/-- ✱61·15 `⊢ . E!Rl ex'P` -/
theorem pred_61_15 : pmHolds% q61_15 := proved% 9 700
/-- ✱61·2 `⊢ : R ∈ Rl'P . ≡ . R ⪽ P` -/
theorem pred_61_2 : pmHolds% q61_2 := proved% 9 700
/-- ✱61·21 `⊢ : R ∈ Rl ex'P . ≡ . R ⪽ P . ∃̇!R` -/
theorem pred_61_21 : pmHolds% q61_21 := proved% 9 700
/-- ✱61·22 `⊢ : R ∈ Rl ex'P . ≡ . R ∈ Rl'P . ∃̇!R` -/
theorem pred_61_22 : pmHolds% q61_22 := proved% 9 700
/-- ✱61·23 `⊢ : R ∈ Rl ex'P . ≡ . R ∈ Rl'P − ι'Λ̇` -/
theorem pred_61_23 : pmHolds% q61_23 := proved% 9 700
/-- ✱61·24 `⊢ . Rl ex'P = Rl'P − ι'Λ̇` -/
theorem pred_61_24 : pmHolds% q61_24 := proved% 9 700
/-- ✱61·3 `⊢ . Λ̇ ∈ Rl'P` -/
theorem pred_61_3 : pmHolds% q61_3 := proved% 9 700
/-- ✱61·31 `⊢ . ∃!Rl'P` -/
theorem pred_61_31 : pmHolds% q61_31 := proved% 9 700
/-- ✱61·32 `⊢ . Rl'Λ̇ = ι'Λ̇` -/
theorem pred_61_32 : pmHolds% q61_32 := proved% 9 700
/-- ✱61·321 `⊢ : P = Λ̇ . ≡ . Rl'P = ι'P` -/
theorem pred_61_321 : pmHolds% q61_321 := proved% 9 700
/-- ✱61·33 `⊢ . Rl ex'Λ̇ = Λ ∩ Rel` -/
theorem pred_61_33 : pmHolds% q61_33 := proved% 9 700
/-- ✱61·34 `⊢ . P ∈ Rl'P` -/
theorem pred_61_34 : pmHolds% q61_34 := proved% 9 700
/-- ✱61·35 `⊢ : ∃̇!P . ⊃ . P ∈ Rl ex'P` -/
theorem pred_61_35 : pmHolds% q61_35 := proved% 9 700
/-- ✱61·36 `⊢ : ∃̇!P . ⊃ . ∃!Rl ex'P` -/
theorem pred_61_36 : pmHolds% q61_36 := proved% 9 700
/-- ✱61·361 `⊢ : ∃̇!P . ≡ . ∃!Rl ex'P` -/
theorem pred_61_361 : pmHolds% q61_361 := proved% 9 700
/-- ✱61·362 `⊢ . Rl'(x ↓ y) = ι'Λ̇ ∪ ι'(x ↓ y)` -/
theorem pred_61_362 : pmHolds% q61_362 := proved% 9 700
/-- ✱61·371 `⊢ : R ∈ 2̇ . ⊃ . Rl'R = ι'Λ̇ ∪ ι'R` -/
theorem pred_61_371 : pmHolds% q61_371 := proved% 9 700
/-- ✱61·4 `⊢ : Q ∈ Rl'P . R ⪽ Q . ⊃ . R ∈ Rl'P` -/
theorem pred_61_4 : pmHolds% q61_4 := proved% 9 700
/-- ✱61·41 `⊢ : Q ∈ Rl'P . ⊃ . Q ∩̇ R ∈ Rl'P` -/
theorem pred_61_41 : pmHolds% q61_41 := proved% 9 700
/-- ✱61·42 `⊢ : Q ∈ Rl'P . R ⪽ Q . ∃̇!R . ⊃ . R ∈ Rl ex'P` -/
theorem pred_61_42 : pmHolds% q61_42 := proved% 9 700
/-- ✱61·43 `⊢ : Q, R ∈ Rl'P . ≡ . Q ⊍ R ∈ Rl'P` -/
theorem pred_61_43 : pmHolds% q61_43 := proved% 9 700
/-- ✱61·44 `⊢ : Q ∈ Rl'P . R ∈ Rl ex'P . ⊃ . Q ⊍ R ∈ Rl ex'P` -/
theorem pred_61_44 : pmHolds% q61_44 := proved% 9 700
/-- ✱61·5 `⊢ . ṡ'Rl'P = P` -/
theorem pred_61_5 : pmHolds% q61_5 := proved% 9 700
/-- ✱61·501 `⊢ . ṡ'Rl ex'P = P` -/
theorem pred_61_501 : pmHolds% q61_501 := proved% 9 700
/-- ✱61·51 `⊢ . ṗ'Rl'P = Λ̇` -/
theorem pred_61_51 : pmHolds% q61_51 := proved% 9 700
/-- ✱61·55 `⊢ : Rl'P = Rl'Q . ≡ . P = Q` -/
theorem pred_61_55 : pmHolds% q61_55 := proved% 9 700
/-- ✱61·56 `⊢ : Rl ex'P = Rl ex'Q . ≡ . P = Q` -/
theorem pred_61_56 : pmHolds% q61_56 := proved% 9 700
/-- ✱61·7 `⊢ . Rl'P ∈ Cl'Rel` -/
theorem pred_61_7 : pmHolds% q61_7 := proved% 9 700
end PM.WithoutRed

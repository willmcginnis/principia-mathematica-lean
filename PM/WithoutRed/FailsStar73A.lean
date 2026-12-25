import PM.WithoutRed.IfItHeld
import PM.Star73
/-!
  ✱73, for predicative letters and individuals: propositions that fail in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If one held, identity of individuals would be given. ✱73·7 is in PM/WithoutRed/FailsOtherKinds.lean.
-/
namespace PM.WithoutRed
open QF Exchange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱73·25 `⊢ :. (y) . E!R'y : y, z ∈ β . R'y = R'z . ⊃_{y,z} . y = z : ⊃ . R''β sm β`: R holds of b and everything; β is ι‘b. Then identity of individuals is given -/
theorem gives_73_25 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q73_25 S R β) (imp (RowAt R b) (imp (UnitOf β b) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_73_25 : pmFails% q73_25 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 rowB unitB) (gives_73_25 S23.is rowB unitB b0) is_rowB) is_unitB)
/-- ✱73·28 `⊢ :: y, z ∈ β . ⊃_{y,z} : R'y = R'z . ≡ . y = z :. ⊃ . R''β sm β . R ↾ β ∈ (R''β) s̄m̄ β`: R holds of b and everything; β is ι‘b. Then identity of individuals is given -/
theorem gives_73_28 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q73_28 S R β) (imp (RowAt R b) (imp (UnitOf β b) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_73_28 : pmFails% q73_28 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 rowB unitB) (gives_73_28 S23.is rowB unitB b0) is_rowB) is_unitB)
/-- ✱73·3 `⊢ . α sm α . I ↾ α ∈ α s̄m̄ α`: α is universal. Then identity of individuals is given -/
theorem gives_73_3 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q73_3 S α) (imp (Wholly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_73_3 : pmFails% q73_3 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 allB) (gives_73_3 S23.is allB b0) is_allB)
/-- ✱73·35 `⊢ . D'sm = ᗡ'sm = Cls`: Then identity of individuals is given -/
theorem gives_73_35 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  (b : V .ind) :
    QThm S (imp (pmForm% q73_35 S)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_73_35 : pmFails% q73_35 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23) (gives_73_35 S23.is b0))
/-- ✱73·41 `⊢ . ι''α sm α . ι ↾ α ∈ (ι''α) s̄m̄ α`: α is universal. Then identity of individuals is given -/
theorem gives_73_41 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q73_41 S α) (imp (Wholly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_73_41 : pmFails% q73_41 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 allB) (gives_73_41 S23.is allB b0) is_allB)
/-- ✱73·42 `⊢ : α ⊂ 1 . ⊃ . α sm ῐ''α`: α is ι‘Λ. Then identity of individuals is given -/
theorem gives_73_42 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 (Ty.pred1 .ind))) (b : V .ind) :
    QThm S (imp (pmForm% q73_42 S α) (imp (NullOnly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_73_42 : pmFails% q73_42 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 nullC) (gives_73_42 S23.is nullC b0) is_nullC)
/-- ✱73·61 `⊢ . x ↓''α sm α . (x ↓) ↾ α ∈ (x ↓''α) s̄m̄ α`: α is universal. Then identity of individuals is given -/
theorem gives_73_61 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q73_61 S x α) (imp (Wholly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_73_61 : pmFails% q73_61 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 b0 allB) (gives_73_61 S23.is b0 allB b0) is_allB)
/-- ✱73·611 `⊢ . ↓ x''α sm α . (↓ x) ↾ α ∈ (↓ x''α) s̄m̄ α`: α is universal. Then identity of individuals is given -/
theorem gives_73_611 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q73_611 S x α) (imp (Wholly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_73_611 : pmFails% q73_611 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 b0 allB) (gives_73_611 S23.is b0 allB b0) is_allB)
/-- ✱73·69 `⊢ : R ∈ α s̄m̄ β . α ∩ γ = Λ . β ∩ γ = Λ . ⊃ . R ⊍ I ↾ γ ∈ (α ∪ γ) s̄m̄ (β ∪ γ)`: R is null; α is null; β is null; γ is universal. Then identity of individuals is given -/
theorem gives_73_69 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (α : V (Ty.pred1 .ind)) (β : V (Ty.pred1 .ind)) (γ : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q73_69 S R α β γ) (imp (Nowhere2 R) (imp (Nowhere1 α) (imp (Nowhere1 β) (imp (Wholly γ) (IdGiven b)))))) := held% hS 9 [] 800
theorem fails_73_69 : pmFails% q73_69 := fun _ hS h => id_not_given _ (holds_imp.mp (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h W23 no2B no1B no1B allB) (gives_73_69 S23.is no2B no1B no1B allB b0) is_no2B) is_no1B) is_no1B) is_allB)
end PM.WithoutRed

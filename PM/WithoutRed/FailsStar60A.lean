import PM.WithoutRed.IfItHeld
import PM.Star60
/-!
  ✱60, for predicative letters and individuals: propositions that fail in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If one held, identity of individuals would be given.
-/
namespace PM.WithoutRed
open QF Exchange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱60·37 `⊢ . Cl ex'ι'x = ι'ι'x`: Then identity of individuals is given -/
theorem gives_60_37 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (b : V .ind) :
    QThm S (imp (pmForm% q60_37 S x)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_60_37 : pmFails% q60_37 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23 b0) (gives_60_37 S23.is b0 b0))
/-- ✱60·38 `⊢ : α ∈ 1 . ≡ . Cl ex'α = ι'α`: α is null. Then identity of individuals is given -/
theorem gives_60_38 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q60_38 S α) (imp (Nowhere1 α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_60_38 : pmFails% q60_38 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 no1B) (gives_60_38 S23.is no1B b0) is_no1B)
/-- ✱60·6 `⊢ : x ∈ α . ⊃ . ι'x ∈ Cl ex'α`: α is universal. Then identity of individuals is given -/
theorem gives_60_6 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q60_6 S x α) (imp (Wholly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_60_6 : pmFails% q60_6 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 b0 allB) (gives_60_6 S23.is b0 allB b0) is_allB)
/-- ✱60·61 `⊢ . ι''α ⊂ Cl ex'α`: α is universal. Then identity of individuals is given -/
theorem gives_60_61 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q60_61 S α) (imp (Wholly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_60_61 : pmFails% q60_61 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 allB) (gives_60_61 S23.is allB b0) is_allB)
/-- ✱60·62 `⊢ : x, y ∈ α . ⊃ . ι'x ∪ ι'y ∈ Cl ex'α`: α is universal. Then identity of individuals is given -/
theorem gives_60_62 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (y : V .ind) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q60_62 S x y α) (imp (Wholly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_60_62 : pmFails% q60_62 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 b0 b0 allB) (gives_60_62 S23.is b0 b0 allB b0) is_allB)
end PM.WithoutRed

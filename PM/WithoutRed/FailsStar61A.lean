import PM.WithoutRed.IfItHeld
import PM.Star61
/-!
  ✱61, for predicative letters and individuals: propositions that fail in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If one held, identity of individuals would be given.
-/
namespace PM.WithoutRed
open QF Exchange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱61·37 `⊢ . Rl ex'(x ↓ y) = ι'(x ↓ y)`: Then identity of individuals is given -/
theorem gives_61_37 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (y : V .ind) (b : V .ind) :
    QThm S (imp (pmForm% q61_37 S x y)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_61_37 : pmFails% q61_37 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23 b0 b0) (gives_61_37 S23.is b0 b0 b0))
/-- ✱61·38 `⊢ : R ∈ 2̇ . ≡ . Rl ex'R = ι'R`: R is null. Then identity of individuals is given -/
theorem gives_61_38 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q61_38 S R) (imp (Nowhere2 R) (IdGiven b))) := held% hS 9 [] 800
theorem fails_61_38 : pmFails% q61_38 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 no2B) (gives_61_38 S23.is no2B b0) is_no2B)
/-- ✱61·6 `⊢ : xPy . ⊃ . x ↓ y ∈ Rl ex'P`: R is universal. Then identity of individuals is given -/
theorem gives_61_6 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (R : V (Ty.pred2 .ind .ind)) (y : V .ind) (b : V .ind) :
    QThm S (imp (pmForm% q61_6 S x R y) (imp (Wholly2 R) (IdGiven b))) := held% hS 9 [] 800
theorem fails_61_6 : pmFails% q61_6 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 b0 allB2 b0) (gives_61_6 S23.is b0 allB2 b0 b0) is_allB2)
/-- ✱61·62 `⊢ : xPy . zPw . ⊃ . x ↓ y ⊍ z ↓ w ∈ Rl ex'P`: R is universal. Then identity of individuals is given -/
theorem gives_61_62 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (z : V .ind) (R : V (Ty.pred2 .ind .ind)) (y : V .ind) (w : V .ind) (b : V .ind) :
    QThm S (imp (pmForm% q61_62 S x z R y w) (imp (Wholly2 R) (IdGiven b))) := held% hS 9 [] 800
theorem fails_61_62 : pmFails% q61_62 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 b0 b0 allB2 b0 b0) (gives_61_62 S23.is b0 b0 allB2 b0 b0 b0) is_allB2)
end PM.WithoutRed

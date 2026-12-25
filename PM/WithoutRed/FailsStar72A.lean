import PM.WithoutRed.IfItHeld
import PM.Star72
/-!
  ✱72, for predicative letters and individuals: propositions that fail in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If one held, identity of individuals would be given.
-/
namespace PM.WithoutRed
open QF Exchange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱72·17 `⊢ . I ∈ 1 → 1`: Then identity of individuals is given -/
theorem gives_72_17 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  (b : V .ind) :
    QThm S (imp (pmForm% q72_17 S)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_72_17 : pmFails% q72_17 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23) (gives_72_17 S23.is b0))
/-- ✱72·18 `⊢ . ι ∈ 1 → 1`: Then identity of individuals is given -/
theorem gives_72_18 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  (b : V .ind) :
    QThm S (imp (pmForm% q72_18 S)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_72_18 : pmFails% q72_18 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23) (gives_72_18 S23.is b0))
/-- ✱72·181 `⊢ . ῐ ∈ 1 → 1`: Then identity of individuals is given -/
theorem gives_72_181 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  (b : V .ind) :
    QThm S (imp (pmForm% q72_181 S)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_72_181 : pmFails% q72_181 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23) (gives_72_181 S23.is b0))
/-- ✱72·184 `⊢ . x ↓, ↓ x ∈ 1 → 1`: Then identity of individuals is given -/
theorem gives_72_184 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (y : V .ind) (b : V .ind) :
    QThm S (imp (pmForm% q72_184 S x y)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_72_184 : pmFails% q72_184 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23 b0 b0) (gives_72_184 S23.is b0 b0 b0))
/-- ✱72·93 `⊢ :. R ∈ 1 → Cls . R ⪽ S . ≡ : y ∈ ᗡ'R . ⊃_y . (R'y)Sy`: R holds of b and b only; S is universal. Then identity of individuals is given -/
theorem gives_72_93 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (T : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q72_93 S R T) (imp (SqOf R b) (imp (Wholly2 T) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_72_93 : pmFails% q72_93 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 sqB allB2) (gives_72_93 S23.is sqB allB2 b0) is_sqB) is_allB2)
/-- ✱72·931 `⊢ :. R ∈ Cls → 1 . R ⪽ S . ≡ : x ∈ D'R . ⊃_x . xS(R̆'x)`: R holds of b and b only; S is universal. Then identity of individuals is given -/
theorem gives_72_931 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (T : V (Ty.pred2 .ind .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q72_931 S R T) (imp (SqOf R b) (imp (Wholly2 T) (IdGiven b)))) := held% hS 9 [] 800
theorem fails_72_931 : pmFails% q72_931 := fun _ hS h => id_not_given _ (holds_imp.mp (refute (hS _) (letters% h W23 sqB allB2) (gives_72_931 S23.is sqB allB2 b0) is_sqB) is_allB2)
end PM.WithoutRed

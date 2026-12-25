import PM.WithoutRed.IfItHeld
import PM.Star62
/-!
  ✱62, for predicative letters and individuals: propositions that fail in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If one held, identity of individuals would be given.
-/
namespace PM.WithoutRed
open QF Exchange
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱62·5 `⊢ . ῐ ⪽ ∈`: Then identity of individuals is given -/
theorem gives_62_5 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  (b : V .ind) :
    QThm S (imp (pmForm% q62_5 S)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_62_5 : pmFails% q62_5 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23) (gives_62_5 S23.is b0))
/-- ✱62·52 `⊢ : E!∈'α . ≡ . α ∈ 1 . ≡ . E!ῐ'α`: α is ι‘b. Then identity of individuals is given -/
theorem gives_62_52 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q62_52 S α) (imp (UnitOf α b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_62_52 : pmFails% q62_52 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 unitB) (gives_62_52 S23.is unitB b0) is_unitB)
/-- ✱62·53 `⊢ : E!∈'α . ⊃ . ∈'α = ῐ'α`: α is ι‘b. Then identity of individuals is given -/
theorem gives_62_53 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q62_53 S α) (imp (UnitOf α b) (IdGiven b))) := held% hS 9 [] 800
theorem fails_62_53 : pmFails% q62_53 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 unitB) (gives_62_53 S23.is unitB b0) is_unitB)
/-- ✱62·54 `⊢ : α ∈ 1 . ⊃ . ∈'α = ῐ'α`: α is null. Then identity of individuals is given -/
theorem gives_62_54 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q62_54 S α) (imp (Nowhere1 α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_62_54 : pmFails% q62_54 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 no1B) (gives_62_54 S23.is no1B b0) is_no1B)
/-- ✱62·55 `⊢ : κ ⊂ 1 . ⊃ . ∈ ↾ κ = ῐ ↾ κ`: κ is ι‘Λ. Then identity of individuals is given -/
theorem gives_62_55 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (b : V .ind) :
    QThm S (imp (pmForm% q62_55 S κ) (imp (NullOnly κ) (IdGiven b))) := held% hS 9 [] 800
theorem fails_62_55 : pmFails% q62_55 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 nullC) (gives_62_55 S23.is nullC b0) is_nullC)
/-- ✱62·56 `⊢ . ∈ ↾ ι''α = ῐ ↾ ι''α = α ↿ ῐ`: α is universal. Then identity of individuals is given -/
theorem gives_62_56 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Ty.pred1 .ind)) (b : V .ind) :
    QThm S (imp (pmForm% q62_56 S α) (imp (Wholly α) (IdGiven b))) := held% hS 9 [] 800
theorem fails_62_56 : pmFails% q62_56 := fun _ hS h => id_not_given _ (refute (hS _) (letters% h W23 allB) (gives_62_56 S23.is allB b0) is_allB)
/-- ✱62·57 `⊢ . ῐ = ∈ ↾ 1`: Then identity of individuals is given -/
theorem gives_62_57 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  (b : V .ind) :
    QThm S (imp (pmForm% q62_57 S)  (IdGiven b)) := held% hS 9 [] 800
theorem fails_62_57 : pmFails% q62_57 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23) (gives_62_57 S23.is b0))
end PM.WithoutRed

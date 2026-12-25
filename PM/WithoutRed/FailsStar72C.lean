import PM.WithoutRed.IfItHeld
import PM.WithoutRed.Closure
import PM.Star72
/-!
  ✱72·185, for predicative letters and individuals: it fails in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If it held, identity of individuals would be given.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
include hS
/-- if identity is not given, some class is neither null nor universal -/
theorem proper : QThm S (imp (.neg (IdentGiven V)) (ex fun α : V (Ty.pred1 .ind) => QF.and (ex fun x => .app1 α x) (ex fun y => .neg (.app1 α y)))) := byForms% hS 9 [Given.two hS, Given.apart (S := S)] 600
theorem gives_72_185 (x b : V .ind) : QThm S (imp (pmForm% q72_185 S x) (IdGiven b)) := held% hS 9 [proper hS, AnyKind.has_univ hS.low] 900
end
open Exchange in
/-- ✱72·185: x is b₀. If identity is not given, every inhabited class has the same image under ↓x. -/
theorem fails_72_185 : pmFails% q72_185 := fun _ hS h => id_not_given _ (refute' (hS _) (letters% h W23 b0) (gives_72_185 S23.is b0 b0))
end PM.WithoutRed

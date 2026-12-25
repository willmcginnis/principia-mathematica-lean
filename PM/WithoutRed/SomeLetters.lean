import PM.WithoutRed.IfItHeld
import PM.WithoutRed.Principles
/-!
  That there are letters as some converses suppose them. A converse such as `gives_62_55` says of a letter κ that, if κ is the class of the null class alone, identity between individuals follows from ✱62·55 for κ. So it
  follows from ✱62·55 for all letters if there is such a κ, by ✱10·1 and ✱10·23; and that there is one is a theorem of every system that grants what the third reading does. `some_Wholly` and so on say it for the conditions
  of PM/WithoutRed/IfItHeld.lean that are of this kind. The conditions `UnitOf`, `SqOf`, `RowAt` and `ColAt` are not: a system need not give a class of one individual (PM/WithoutRed/NoUnitClass.lean).
  scripts/reducibility_map/Map40to81.lean leaves a condition out of what a converse supposes if there is a theorem on it here, and compares the statement of that theorem with the condition.
-/
namespace PM.WithoutRed
open QF
set_option maxRecDepth 100000
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
include hS
theorem some_Wholly : QThm S (ex fun α : V (Ty.pred1 .ind) => Wholly α) := given% hS (.cls (.ind .ind)) fun _ => T
theorem some_Nowhere1 : QThm S (ex fun α : V (Ty.pred1 .ind) => Nowhere1 α) := given% hS (.cls (.ind .ind)) fun _ => .neg T
theorem some_Wholly2 : QThm S (ex fun R : V (Ty.pred2 .ind .ind) => Wholly2 R) := given% hS (.rel (.ind .ind) (.ind .ind)) fun _ _ => T
theorem some_Nowhere2 : QThm S (ex fun R : V (Ty.pred2 .ind .ind) => Nowhere2 R) := given% hS (.rel (.ind .ind) (.ind .ind)) fun _ _ => .neg T
open Sem in
theorem some_NullOnly : QThm S (ex fun κ : V (Ty.pred1 (Ty.pred1 .ind)) => NullOnly κ) := derive% hS (
  have r (χ : _) := (forall_congr' fun x => Read.neg.trans (not_congr Read.app1) : _ ↔ ∀ x, ¬ x ε χ)
  have ⟨κ, h⟩ := comp1 ‹Good _› (k := .cls (.ind .ind)) (.all .ind (.neg (.app1 (.place (.s .z)) (.place .z)))) rfl r fun _ _ s => forall_congr' fun x => not_congr (s x)
  Read.ex.mpr ⟨κ, fun γ => Read.iff.mpr ((r γ).trans ((h γ).symm.trans (app_cls κ γ).symm))⟩)
end PM.WithoutRed

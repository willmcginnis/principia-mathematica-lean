import PM.WithoutRed.TwoSteps.Match
import PM.WithoutRed.GrantedIdentity
/-!
  `HU` gives identity in the form in which PM/WithoutRed/GrantedIdentity.lean asks for it.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem QF
namespace PM.WithoutRed
@[reducible] def IdentGivenF (V : Ty → Type) : QF V := ex fun i : V (Rl .ind) => .all fun x => .all fun y => iff (ident x y) (.app2 i x y)
namespace Sem
@[reducible] def idgR (M : PStruct) : Prop := ∃ i : M.den (Rl .ind), ∀ x y : M.den .ind, Idr x y ↔ M.ap2 i x y
end Sem
end PM.WithoutRed
yields idg_of_hu : | HU ⊢ IdentGivenF at idgR by (exact have ⟨i, hi⟩ := idt_of_sums ‹Good _› h1; ⟨i, fun x y => (idr_iff x y).trans (hi x y).symm⟩)
theorem PM.WithoutRed.identGiven_of_hu {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) : QThm S (imp (HU V) (IdentGiven V)) := idg_of_hu hS

import PM.WithoutRed.TwoSteps.SimBridge
/-!
  ✱73·3 gives back that "sm" is given between classes of individuals: "α sm α", as ✱21·01 has it, says so.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem
namespace PM.WithoutRed
open QF
@[reducible] def Back73_3 (V : Ty → Type) : QF V := imp (.all fun α : V (Ty.pred1 .ind) => QF.and (symHolds (Arg.app (.cls Sem.kI) α) 𝐬𝐦ₖ (Arg.app (.cls Sem.kI) α)) (𝐈ₖ ↾ₖ (Arg.app (.cls Sem.kI) α) ∈ₖ (Arg.app (.cls Sem.kI) α) 𝐬𝐦̄ₖ (Arg.app (.cls Sem.kI) α))) (SimF V)
end PM.WithoutRed
given_by_first Back73_3 by (
  have g := ‹Good _›
  obtain ⟨a, _⟩ := class% fun _ => False
  exact fun h => simR_of g (h a).1.1)

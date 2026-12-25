import PM.WithoutRed.TwoSteps.SimOnly73
import PM.WithoutRed.TwoSteps.Back73a
import PM.WithoutRed.Deduce
import PM.WithoutRed.FailsStar73A
/-!
  "sm" is given between classes of individuals: `SimGiven` says it with PM's sign, `SimF` with the definition written out for one-one relations up to identity. `SimF` gives `SimGiven`. The other way is had where
  `HU` is given; where identity between individuals is not given, only Λ has a correlator by ✱70 and ✱71, and the printed sign is given of itself (`bares_given`, SimOnly73.lean).

  ✱73·3, α sm α, gives back `SimF` without `HU` where there is an individual, since it gives identity too.
-/
namespace PM.WithoutRed
open QF
@[reducible] def Printed (V : Ty → Type) : QF V := symGiven (𝐬𝐦ₖ : Arg.Sym V (.rel Sem.kC Sem.kC))
@[reducible] def BackSimF (V : Ty → Type) : QF V := imp (Printed V) (SimF V)
end PM.WithoutRed
open PM PM.WithoutRed PM.WithoutRed.Sem
given_by_sim Printed by (exact simG_of ‹Good _› s) by (exact bares_given ‹Good _›)
given_by_first BackSimF by (exact fun h => simR_of ‹Good _› h)
given_by_identity Back73_3 by (
  have g := ‹Good _›
  obtain ⟨a, _⟩ := class% fun _ => False
  exact fun h => simR_of g (h a).1.1) by (exact absurd s ‹_›)
namespace PM.WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}
/-- the printed form from `SimF` -/
theorem printed_of_simF (hS : Presupposes .presupposed S) : QThm S (imp (SimF V) (SimGiven V)) := Printed_of_sim hS
/-- and back, from `HU` -/
theorem simF_of_printed (hS : Presupposes .presupposed S) : QThm S (imp (HU V) (imp (SimGiven V) (SimF V))) := BackSimF_of_hu hS
theorem identity_of_identGiven : QThm S (imp (IdentGiven V) (Identity V)) := by
  refine FollowsFrom.done ?_
  take h
  name i k := h
  refine .ex_i i ?_
  take x y
  exact .iff_i ((k.at_ x).at_ y).r ((k.at_ x).at_ y).l
/-- ✱73·3 for all α gives back `SimF`, if there is an individual b. -/
theorem simF_of_73_3 (hS : Presupposes .presupposed S) (b : V .ind) (h : ∀ α : V (Ty.pred1 .ind), QThm S (QF.and (symHolds (PM.Arg.app (.cls Sem.kI) α) 𝐬𝐦ₖ (PM.Arg.app (.cls Sem.kI) α))
    (𝐈ₖ ↾ₖ (PM.Arg.app (.cls Sem.kI) α) ∈ₖ (PM.Arg.app (.cls Sem.kI) α) 𝐬𝐦̄ₖ (PM.Arg.app (.cls Sem.kI) α)))) : QThm S (SimF V) :=
  have some_ : QThm S (ex fun s : V (Ty.pred1 .ind) => Wholly s) := given% hS (.cls (.ind .ind)) fun _ => T
  have i : QThm S (IdGiven b) := QThm.mp some_ (qiffMp (q10_23 _ _) |> QThm.mp (q10_11 fun s => QThm.mp (h s) (gives_73_3 hS s b)))
  QThm.mp (q10_11 h) (QThm.mp (QThm.mp (QThm.mp i (QL.t3_26 _ _)) identity_of_identGiven) (Back73_3_of_identity hS))
end PM.WithoutRed

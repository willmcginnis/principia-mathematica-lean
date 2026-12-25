import PM.WithoutRed.IfItHeld
import PM.WithoutRed.Closure
import PM.WithoutRed.RowMissing
import PM.Star73
/-!
  ✱73·841, for predicative letters and individuals: ✱73·85 follows from it where κ is the class of ✱73·8 (`gives_73_841`). And that ✱73·85 and ✱73·87 are not theorems, for the library's own statements,
  from PM/WithoutRed/SchroederBernstein.lean; docs/SCHROEDER_BERNSTEIN.md.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
section
open Rows
theorem gives_73_841 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Arg.cls (.cls (.ind .ind))).ty) : QThm S (imp (pmForm% q73_841 S R β κ) (imp (Chains R β κ) (prop_73_85 R β))) :=
  have h : QThm S (imp (Chains R β κ) (imp (ifPart% (prop_73_85 R β)) (ifPart% (pmForm% q73_841 S R β κ)))) := byForms% hS 9 [] 1200
  QThm.mp h (byLogic% 1500)
theorem letters_73_85 : pmFailsIndividuals% q73_85 := fun Sf hS h => fails_73_85 .second Sf hS fun V R β => letters% h V R β
theorem letters_73_87 : pmFailsIndividuals% q73_87 := fun Sf hS h => fails_73_87 .second Sf hS fun V R T => letters% h V R T
end
end PM.WithoutRed

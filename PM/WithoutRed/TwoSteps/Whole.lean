import PM.WithoutRed.TwoSteps.Strength
import PM.WithoutRed.HoldsClosed
import PM.WithoutRed.HoldsStar40
import PM.WithoutRed.HoldsStar43
import PM.WithoutRed.HoldsStar43Classes
import PM.WithoutRed.Star50Granted
import PM.WithoutRed.Star51Granted
import PM.WithoutRed.Star52Granted
import PM.WithoutRed.Star53Granted
import PM.WithoutRed.Star54Granted
import PM.WithoutRed.Star55Granted
import PM.WithoutRed.Star55Products
import PM.WithoutRed.Star55Sums
import PM.WithoutRed.Star56Granted
import PM.WithoutRed.Star56Pairs
/-!
  ✱40 to ✱56 whole: the 220 propositions that are theorems without the axiom of reducibility, beside the 280 of the 294 that are in these chapters.

  Of ✱30 to ✱38 this has the 14 among the 294. That 457 others are theorems is checked separately by a program, scripts/reducibility_map/Map.lean,
  without giving the 457 a single theorem like `Holds` (docs/REDUCIBILITY_MAP_RELATIONS.md). The proofs of ✱38·22, ✱38·23 and ✱38·3 ask the condition
  on the supply and renaming of letters that docs/REDUCIBILITY_MAP_RELATIONS.md states (`Lettered`).
-/
namespace PM
namespace WithoutRed
provable Holds40 "the propositions of ✱40 that are theorems" 40
provable Holds41 "the propositions of ✱41 that are theorems" 41
provable Holds43 "the propositions of ✱43 that are theorems" 43
provable Holds50 "the propositions of ✱50 that are theorems" 50
provable Holds51 "the propositions of ✱51 that are theorems" 51
provable Holds52 "the propositions of ✱52 that are theorems" 52
provable Holds53 "the propositions of ✱53 that are theorems" 53
provable Holds54 "the propositions of ✱54 that are theorems" 54
provable Holds55 "the propositions of ✱55 that are theorems" 55
provable Holds56 "the propositions of ✱56 that are theorems" 56
variable {V : Ty → Type} {S : Sys V}
/-- The 220 propositions of ✱40 to ✱56 that are theorems of every system that grants what p. 57 grants -/
def Holds (S : Sys V) : Prop := Holds40 S ∧ Holds41 S ∧ Holds43 S ∧ Holds50 S ∧ Holds51 S ∧ Holds52 S ∧ Holds53 S ∧ Holds54 S ∧ Holds55 S ∧ Holds56 S
/-- All 500 propositions of ✱40 to ✱56, and the 14 of ✱30 to ✱38 among the 294, are theorems if and only if `HU` and `HB` are; and 220 of them are in any case. -/
theorem strength_whole (hS : Presupposes .presupposed S) : (Holds S ∧ The294 S) ↔ (QThm S (HU V) ∧ QThm S (HB V)) :=
  ⟨fun h => (strength hS).mp h.2, fun h => ⟨⟨Holds40_given hS, Holds41_given hS, Holds43_given hS, Holds50_given hS, Holds51_given hS, Holds52_given hS, Holds53_given hS, Holds54_given hS, Holds55_given hS, Holds56_given hS⟩, (strength hS).mpr h⟩⟩
end WithoutRed
end PM

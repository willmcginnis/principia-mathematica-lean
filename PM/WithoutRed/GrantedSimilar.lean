import PM.WithoutRed.IfItHeld
import PM.WithoutRed.Correlators
import PM.WithoutRed.Closure
import PM.Star73
/-!
  Propositions of ✱73 that hold, in every system that is as the third reading of "predicative" asks, where "sm" is given for classes of individuals (docs/REDUCIBILITY_MAP_RELATIONS.md). The others of the kind are in PM/WithoutRed/SimilarGranted.lean and SimilarGrantedB.lean.
-/
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
/-- as `proved%`, with facts about the system given by name -/
elab "provedBy% " l:num "[" fs:ident,* "]" n:num : term <= ty => do
  withOptions (fun o => maxRecDepth.set o 100000) <| forallTelescope (← instantiateMVars ty) fun xs p => do
    let some hS ← xs.findM? fun x => return (← whnfR (← inferType x)).isAppOf ``Presupposes | throwError "no premise about the system"
    let (``QThm, #[_, _, p]) := (← whnfR p).getAppFnArgs | throwError "no theorem of a system: {p}"
    let facts ← fs.getElems.mapM fun f => do mkAppM (← realizeGlobalConstNoOverloadWithInfo f) #[hS]
    mkLambdaFVars xs (← provedByForms hS p facts n.getNat 600 l.getNat)
end SpareRed
namespace PM.WithoutRed
open QF Given
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱73·04 -/
theorem granted_73_04 : pmGranted% q73_04 SimGiven := proved% 9 800
/-- ✱73·1 -/
theorem granted_73_1 : pmGranted% q73_1 SimGiven := proved% 9 800
/-- ✱73·11 -/
theorem granted_73_11 : pmGranted% q73_11 SimGiven := proved% 9 800
/-- ✱73·12 -/
theorem granted_73_12 : pmGranted% q73_12 SimGiven := proved% 9 800
/-- ✱73·131 -/
theorem granted_73_131 : pmGranted% q73_131 SimGiven := proved% 9 800
/-- ✱73·2 -/
theorem granted_73_2 : pmGranted% q73_2 SimGiven := proved% 9 800
/-- ✱73·21 -/
theorem granted_73_21 : pmGranted% q73_21 SimGiven := proved% 9 800
/-- ✱73·22 -/
theorem granted_73_22 : pmGranted% q73_22 SimGiven := proved% 9 800
/-- ✱73·23 -/
theorem granted_73_23 : pmGranted% q73_23 SimGiven := proved% 9 800
/-- ✱73·231 -/
theorem granted_73_231 : pmGranted% q73_231 SimGiven := proved% 9 800
/-- ✱73·44 -/
theorem granted_73_44 : pmGranted% q73_44 SimGiven := provedBy% 9 [Given.limit] 1200
/-- ✱73·46 -/
theorem granted_73_46 : pmGranted% q73_46 SimGiven := provedBy% 9 [Given.limit] 1200
/-- ✱73·47 -/
theorem granted_73_47 : pmGranted% q73_47 SimGiven := provedBy% 9 [Given.limit] 1200
/-- ✱73·48 -/
theorem granted_73_48 : pmGranted% q73_48 SimGiven := provedBy% 9 [Given.limit] 1200
end PM.WithoutRed

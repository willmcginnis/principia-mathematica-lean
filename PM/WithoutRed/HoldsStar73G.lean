import PM.WithoutRed.HoldsFields
/-! ✱73·621 holds in every system that is as the third reading of "predicative" asks (docs/REDUCIBILITY_MAP_RELATIONS.md), by PM/WithoutRed/HoldsFields.lean. -/
namespace PM.WithoutRed
open QF Code
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pred_73_621 : pmHolds% q73_621 := fun {V S} hS x l =>
  have r (P P' : V kB.ty) : QThm S (iff (eB P P') (.all fun u => .all fun t => iff (.app2 P t u) (.app2 P' t u))) := turned2 _ _
  have h := fields (S := S) (fun P u t => .app2 P t u) x l r (fun P => granted% hS kC fun t => ex fun u => .app2 P t u)
    (granted% hS (.rel kC kB) fun c P => QF.and (.all fun t => iff (.app1 c t) (ex fun u => .app2 P t u)) (mB l P))
  have n (A : V kC.ty → QF V) : QThm S (iff (ex fun T => NfCB (rCB T) A (mB l)) (Er eC eB rCB A (mB l))) := ex_iff fun T => nf_corCB (rCB_mindsL T) (rCB_mindsR T) (column hS T) (row' hS T) A (mB l)
  reads% hS (written% before (couples (S := S) x l) (joined (given_CB hS) (qiffMpr (n _)) h))
end PM.WithoutRed

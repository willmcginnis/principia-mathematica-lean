import PM.WithoutRed.HoldsFields
/-! ✱73·62 holds in every system that is as the third reading of "predicative" asks (docs/REDUCIBILITY_MAP_RELATIONS.md), by PM/WithoutRed/HoldsFields.lean. -/
namespace PM.WithoutRed
open QF Code
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pred_73_62 : pmHolds% q73_62 := fun {V S} hS x l =>
  have h := fields (S := S) (fun P u t => .app2 P u t) x l (fun _ _ => iff_refl' _) (fun P => granted% hS kC fun t => ex fun u => .app2 P u t)
    (granted% hS (.rel kC kB) fun c P => QF.and (.all fun t => iff (.app1 c t) (ex fun u => .app2 P u t)) (mB l P))
  have n (A : V kC.ty → QF V) : QThm S (iff (ex fun T => NfCB (rCB T) A (mB l)) (Er eC eB rCB A (mB l))) := ex_iff fun T => nf_corCB (rCB_mindsL T) (rCB_mindsR T) (column hS T) (row' hS T) A (mB l)
  reads% hS (written% joined (given_CB hS) (qiffMpr (n _)) h)
end PM.WithoutRed

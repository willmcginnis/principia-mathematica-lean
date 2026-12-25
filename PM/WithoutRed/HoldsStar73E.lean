import PM.WithoutRed.HoldsSimilar
/-! ✱73·4·52·521·53·531 hold in every system that is as the third reading of "predicative" asks (docs/REDUCIBILITY_MAP_RELATIONS.md), by PM/WithoutRed/HoldsSimilar.lean. -/
namespace PM.WithoutRed
open QF Code
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pred_73_52 : pmHolds% q73_52 := fun {_ _} hS R α =>
  have h := images hS (fun u t => .app2 R u t) α (fun d => granted% hS kC fun t => ex fun u => QF.and (.app1 d u) (.app2 R u t))
    (granted% hS (.rel kC kC) fun c d => QF.and (mC α d) (.all fun t => iff (.app1 c t) (ex fun u => QF.and (.app1 d u) (.app2 R u t))))
  reads% hS (written% qcomp (QThm.mp (given_CC hS) (QL.t2_02 _ _)) h)
theorem pred_73_53 : pmHolds% q73_53 := pred_73_52
theorem pred_73_521 : pmHolds% q73_521 := fun {_ _} hS R β =>
  have h := images hS (fun u t => .app2 R t u) β (fun d => granted% hS kC fun t => ex fun u => QF.and (.app1 d u) (.app2 R t u))
    (granted% hS (.rel kC kC) fun c d => QF.and (mC β d) (.all fun t => iff (.app1 c t) (ex fun u => QF.and (.app1 d u) (.app2 R t u))))
  reads% hS (written% qcomp (QThm.mp (given_CC hS) (QL.t2_02 _ _)) h)
theorem pred_73_531 : pmHolds% q73_531 := pred_73_521
/-! ## ✱73·4 -/
theorem pred_73_4 : pmHolds% q73_4 := fun {V S} hS l =>
  let Cv (P Q : V kB.ty) : QF V := .all fun t => .all fun u => iff (.app2 P u t) (.app2 Q t u)
  have one (a b c : QF V) : QThm S (imp (iff a b) (imp (iff a c) (iff b c))) := i_one a b c
  have q' : QThm S (Er eB eB rB (fun P => ex fun Q => QF.and (mB l Q) (Cv P Q)) (mB l)) := by
    refine FollowsFrom.done (er_of (T := fun P Q => QF.and (mB l Q) (Cv P Q)) (.and_i (.and_i (.and_i ?_ ?_) ?_) ?_) (granted% hS (.rel kB kB) fun P Q => QF.and (mB l Q) (.all fun t => .all fun u => iff (.app2 P u t) (.app2 Q t u))))
    · take Q P P' h h' u t
      exact .mp (.use (i_two _ _ _) ((h.r.at_ t).at_ u)) ((h'.r.at_ t).at_ u)
    · take P Q Q' h h' t u
      exact .mp (.use (one _ _ _) ((h.r.at_ t).at_ u)) ((h'.r.at_ t).at_ u)
    · take P
      exact .self''
    · take Q
      refine .iff_i ?_ ?_
      · take h
        name P p := .of (granted% hS kB fun u t => .app2 Q t u)
        refine .ex_i P (.and_i h ?_)
        take t u
        exact .use (i_flip _ _) ((p.at_ u).at_ t)
      · take h
        name P p := h
        exact p.l
  have a := QThm.mp q' (qiffMpr (ex_iff fun T => nf_cor eB_ident eB_ident (rB_mindsL T) (rB_mindsR T) _ (mB l)))
  have b : QThm S (QF.and (.all fun P => imp (ex fun Q => QF.and (Cv P Q) (mB l Q)) (ex fun Q => .all fun Q' => iff (QF.and (Cv P Q') (mB l Q')) (eB Q' Q)))
      (.all fun P => iff (ex fun Q => QF.and (mB l Q) (Cv P Q)) (ex fun Q => QF.and (Cv P Q) (mB l Q)))) := by
    refine FollowsFrom.done (.and_i ?_ ?_)
    · take P h
      name Q h := h
      refine .ex_i Q ?_
      take Q'
      refine .iff_i ?_ ?_
      · take h' t u
        exact .mp (.use (one _ _ _) ((h'.l.at_ t).at_ u)) ((h.l.at_ t).at_ u)
      · take h'
        refine .and_i ?_ ((((FollowsFrom.of (mB_minds l)).at_ Q).at_ Q').mp ((((FollowsFrom.of eB_ident).l.r.at_ Q').at_ Q).mp h') |>.mp h.r)
        take t u
        have i := ((((FollowsFrom.of eB_ident).l.r.at_ Q').at_ Q).mp h')
        exact .mp (.use (i_right _ _ _) ((i.at_ t).at_ u)) ((h.l.at_ t).at_ u)
    · take P
      refine .iff_i ?_ ?_
      · take h
        name Q h := h
        exact .ex_i Q (.and_i h.r h.l)
      · take h
        name Q h := h
        exact .ex_i Q (.and_i h.r h.l)
  reads% hS (written% qandI (qandI (given_BB hS) a) b)
end PM.WithoutRed

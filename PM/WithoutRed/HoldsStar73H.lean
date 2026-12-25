import PM.WithoutRed.SimilarGivenC
/-! ✱73·51·511 hold in every system that is as the third reading of "predicative" asks (docs/REDUCIBILITY_MAP_RELATIONS.md): "sm" is given (PM/WithoutRed/SimilarGivenC.lean), and so is the correlator. -/
namespace PM.WithoutRed.Code
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {V : Ty → Type} {S : Sys V} {e : QF V}
/-- T ∈ (A) s̄m̄ (H) as it comes out: that the converse domain of T is given is asserted besides. -/
abbrev NfCU (T : V kC.ty → V .ind → QF V) (A : V kC.ty → QF V) (H : V .ind → QF V) : QF V :=
  QF.and (QF.and (QF.and (QF.and (ex fun c : V kC.ty => .all fun t => iff (ex fun x => T x t) (.app1 c t)) (Units eC T)) (Rows1 T)) (Dom T A)) (Cdom T H)
theorem nf_pc {T : V kC.ty → V .ind → QF V} (l : QThm S (MindsL eC T)) (A : V kC.ty → QF V) (H : V kC.ty) : QThm S (iff (NfCU T A (.app1 H)) (Pc T A (.app1 H))) := by
  refine FollowsFrom.done (.iff_i ?_ ?_)
  · take u
    exact .and_i (.and_i (.and_i (of_units (.of eC_ident) u.l.l.l.r) u.l.l.r) u.l.r) u.r
  · take u
    exact .and_i (.and_i (.and_i (.and_i (.ex_i H (eqv_symm (A := .app1 H) (B := fun t => ex fun x => T x t) u.r)) (units_of (.of eC_ident) (.of l) u.l.l.l)) u.l.l.r) u.l.r) u.r
theorem rCU_mindsL (T : V (Arg.rel kC kI).ty) : QThm S (MindsL eC (rCU T)) := q11_11 fun x x' => q10_11 fun y => QThm.mp (AnyKind.app2_un1 (S := S) (k := kC) (m := kI) T x x' y) (byLogic% 500)
theorem given_CU (hS : Presupposes .presupposed S) : QThm S (symGiven (𝐬𝐦ₖ : Arg.Sym V (.rel (.cls kC) kC))) :=
  reads% hS (written% rep_iff (fun A H => ex_iff fun T => nf_pc (rCU_mindsL T) (mC A) H) (similarCU hS))
/-- r is one-many, and each member of α has r to something. What t has r to is a one-one function of t in α. -/
theorem sections (r : V .ind → V .ind → QF V) (α : V kC.ty) (g : ∀ t, QThm S (ex fun c : V kC.ty => .all fun u => iff (r t u) (.app1 c u)))
    (g' : QThm S (ex fun U : V (Arg.rel kC kI).ty => .all fun c => .all fun t => iff (QF.and (.app1 α t) (.all fun u => iff (.app1 c u) (r t u))) (rCU U c t))) :
    QThm S (imp (QF.and (.all fun u => imp (ex fun t => r t u) (.all fun t => .all fun t' => imp (r t u) (imp (r t' u) (AnyKind.EqI t t')))) (.all fun t => imp (.app1 α t) (ex fun u => r t u)))
      (ex fun T : V (Arg.rel kC kI).ty => NfCU (rCU T) (fun c => ex fun t => QF.and (.app1 α t) (.all fun u => iff (.app1 c u) (r t u))) (.app1 α))) := by
  have p : QThm S (imp (QF.and (.all fun u => imp (ex fun t => r t u) (.all fun t => .all fun t' => imp (r t u) (imp (r t' u) (AnyKind.EqI t t')))) (.all fun t => imp (.app1 α t) (ex fun u => r t u)))
      (Ep (fun c => ex fun t => QF.and (.app1 α t) (.all fun u => iff (.app1 c u) (r t u))) (.app1 α))) := by
    refine FollowsFrom.done ?_
    take h
    name U w := FollowsFrom.of g'
    refine .ex_i U (pc_same (T := fun c t => QF.and (.app1 α t) (.all fun u => iff (.app1 c u) (r t u))) (.and_i (.and_i (.and_i ?_ ?_) ?_) ?_) w (.of (q10_11 fun _ => iff_refl' _)) (.of (q10_11 fun _ => iff_refl' _)))
    · take t c c' k k' u
      exact .mp (.use (i_two _ _ _) (k.r.at_ u)) (k'.r.at_ u)
    · take κ v
      name c v := v
      name t₀ v₀ := v.l
      refine .inl (.and_i (.ex_i t₀ ((v.r.at_ t₀).back v₀)) ?_)
      take t t' k k'
      have k := (v.r.at_ t).to k
      have k' := (v.r.at_ t').to k'
      name u q := (h.r.at_ t).mp k.l
      exact (((h.l.at_ u).mp (.ex_i t q)).at_ t).at_ t' |>.mp q |>.mp ((k'.r.at_ u).to ((k.r.at_ u).back q))
    · take c
      exact .self''
    · take t
      refine .iff_i ?_ ?_
      · take v
        name c k := FollowsFrom.of (g t)
        refine .ex_i c (.and_i v ?_)
        take u
        exact .use (i_flip _ _) (k.at_ u)
      · take v
        name c k := v
        exact k.l
  exact qsyl p (qiffMpr (ex_iff fun T => nf_pc (rCU_mindsL T) _ α))
end PM.WithoutRed.Code
namespace PM.WithoutRed
open QF Code
theorem pred_73_51 : pmHolds% q73_51 := fun {_ _} hS R α =>
  have h := sections (fun t u => .app2 R t u) α (fun t => granted% hS kC fun u => .app2 R t u) (granted% hS (.rel kC kI) fun c t => QF.and (.app1 α t) (.all fun u => iff (.app1 c u) (.app2 R t u)))
  reads% hS (written% qcomp (QThm.mp (given_CU hS) (QL.t2_02 _ _)) h)
theorem pred_73_511 : pmHolds% q73_511 := fun {_ _} hS R α =>
  have h := sections (fun t u => .app2 R u t) α (fun t => granted% hS kC fun u => .app2 R u t) (granted% hS (.rel kC kI) fun c t => QF.and (.app1 α t) (.all fun u => iff (.app1 c u) (.app2 R u t)))
  reads% hS (written% qcomp (QThm.mp (given_CU hS) (QL.t2_02 _ _)) h)
end PM.WithoutRed

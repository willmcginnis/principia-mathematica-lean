import PM.WithoutRed.HoldsSimilar
/-!
  For ✱73·62·621 (docs/REDUCIBILITY_MAP_RELATIONS.md): "sm" between a class of classes and a class of relations is given on the third reading of "predicative", and the class of the converse domains of the couples x ↓ y in λ
  is similar to λ.
-/
namespace PM.WithoutRed.Code
open QF
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {V : Ty → Type} {S : Sys V} {e : QF V}
/-- T ∈ 1 → 1 as it comes out here: a class that is what has T to P is the unit class of something, and conversely -/
abbrev Given1 (T : V kC.ty → V kB.ty → QF V) : QF V :=
  .all fun κ : V (Arg.cls kC).ty => imp (ex fun P => QF.and (ex fun c => T c P) (.all fun c => iff (mC κ c) (T c P))) (ex fun c₀ => .all fun c => iff (mC κ c) (eC c c₀))
abbrev Given2 (T : V kC.ty → V kB.ty → QF V) : QF V :=
  .all fun κ : V (Arg.cls kB).ty => imp (ex fun c => QF.and (ex fun P => T c P) (.all fun P => iff (mB κ P) (T c P))) (ex fun P₀ => .all fun P => iff (mB κ P) (eB P P₀))
abbrev NfCB (T : V kC.ty → V kB.ty → QF V) (A : V kC.ty → QF V) (H : V kB.ty → QF V) : QF V := QF.and (QF.and (QF.and (Given1 T) (Given2 T)) (Dom T A)) (Cdom T H)
theorem nf_corCB {T : V kC.ty → V kB.ty → QF V} (l : QThm S (MindsL eC T)) (r : QThm S (MindsL eB fun y x => T x y)) (g : ∀ P, QThm S (ex fun κ => .all fun c => iff (T c P) (mC κ c)))
    (g' : ∀ c, QThm S (ex fun κ => .all fun P => iff (T c P) (mB κ P))) (A : V kC.ty → QF V) (H : V kB.ty → QF V) : QThm S (iff (NfCB T A H) (Cor eC eB T A H)) := by
  refine FollowsFrom.done (.iff_i ?_ ?_)
  · take u
    refine .and_i (.and_i (.and_i ?_ ?_) u.l.r) u.r
    · refine of_units (.of eC_ident) ?_
      take P k
      name κ h := FollowsFrom.of (g P)
      name c o := (u.l.l.l.at_ κ).mp (.ex_i P (.and_i k (eqv_symm h)))
      exact .ex_i c (eqv_trans h o)
    · refine of_units (.of eB_ident) ?_
      take c k
      name κ h := FollowsFrom.of (g' c)
      name P o := (u.l.l.r.at_ κ).mp (.ex_i c (.and_i k (eqv_symm h)))
      exact .ex_i P (eqv_trans h o)
  · take u
    refine .and_i (.and_i (.and_i ?_ ?_) u.l.r) u.r
    · take κ k
      name P k := k
      name c o := ((units_of (.of eC_ident) (.of l) u.l.l.l).at_ P).mp k.l
      exact .ex_i c (eqv_trans k.r o)
    · take κ k
      name c k := k
      name P o := ((units_of (.of eB_ident) (.of r) u.l.l.r).at_ c).mp k.l
      exact .ex_i P (eqv_trans k.r o)
variable (hS : Presupposes .presupposed S)
include hS
/-- What has T to P is a class; what c has T to is a class. (A class c presupposes no relation P; but P may stand in an idle place.) -/
theorem column (T : V (Arg.rel kC kB).ty) (P : V kB.ty) : QThm S (ex fun κ => .all fun c => iff (rCB T c P) (mC κ c)) :=
  given% hS (.cls kC) fun c => ex fun χ : V kC.ty => QF.and (.all fun t => iff (.app1 χ t) (.app1 c t)) (ex fun π : V kB.ty => QF.and (.all fun t => .all fun u => iff (.app2 π t u) (.app2 P t u)) (.app2 T χ π))
theorem row' (T : V (Arg.rel kC kB).ty) (c : V kC.ty) : QThm S (ex fun κ => .all fun P => iff (rCB T c P) (mB κ P)) :=
  given% hS (.cls kB) fun P => ex fun χ : V kC.ty => QF.and (.all fun t => iff (.app1 χ t) (.app1 c t)) (ex fun π : V kB.ty => QF.and (.all fun t => .all fun u => iff (.app2 π t u) (.app2 P t u)) (.app2 T χ π))
theorem given_CB : QThm S (symGiven (𝐬𝐦ₖ : Arg.Sym V (.rel (.cls kC) (.cls kB)))) :=
  reads% hS (written% rep_iff (fun A H => ex_iff fun T => nf_corCB (rCB_mindsL T) (rCB_mindsR T) (column hS T) (row' hS T) (mC A) (mB H)) (similarCB hS))
omit hS in
/-- p P u t says that P holds of u and t, or of t and u. If each P in λ is a couple of x and something, the class of the things t to which something has P is a one-one function of P. -/
theorem fields (p : V kB.ty → V .ind → V .ind → QF V) (x : V .ind) (l : V (Arg.cls kB).ty) (s : ∀ P P', QThm S (iff (eB P P') (.all fun u => .all fun t => iff (p P u t) (p P' u t))))
    (g : ∀ P : V kB.ty, QThm S (ex fun c : V kC.ty => .all fun t => iff (ex fun u => p P u t) (.app1 c t)))
    (g' : QThm S (ex fun U : V (Arg.rel kC kB).ty => .all fun c => .all fun P => iff (QF.and (.all fun t => iff (.app1 c t) (ex fun u => p P u t)) (mB l P)) (rCB U c P))) :
    QThm S (imp (.all fun P => imp (mB l P) (ex fun a => .all fun u => .all fun t => iff (p P u t) (QF.and (AnyKind.EqI u x) (AnyKind.EqI t a))))
      (QF.and (Er eC eB rCB (fun c => ex fun P => QF.and (mB l P) (.all fun t => iff (.app1 c t) (ex fun u => p P u t))) (mB l))
        (QF.and (QF.and (Given1 fun c P => QF.and (.all fun t => iff (.app1 c t) (ex fun u => p P u t)) (mB l P))
          (.all fun P => imp (mB l P) (ex fun P₀ => .all fun P' => iff (QF.and (.all fun t => iff (ex fun u => p P u t) (ex fun u => p P' u t)) (mB l P')) (eB P' P₀))))
          (.all fun c : V kC.ty => iff (ex fun P => QF.and (mB l P) (.all fun t => iff (.app1 c t) (ex fun u => p P u t))) (ex fun P => QF.and (.all fun t => iff (.app1 c t) (ex fun u => p P u t)) (mB l P)))))) := by
  -- two couples with the same second term
  have half {e : QF V} (h : FollowsFrom S e (.all fun P => imp (mB l P) (ex fun a => .all fun u => .all fun t => iff (p P u t) (QF.and (AnyKind.EqI u x) (AnyKind.EqI t a))))) {P P' : V kB.ty}
      (k : FollowsFrom S e (mB l P)) (k' : FollowsFrom S e (mB l P')) (f : FollowsFrom S e (.all fun t => iff (ex fun u => p P u t) (ex fun u => p P' u t))) : FollowsFrom S e (eB P P') := by
    refine .use (qiffMpr (s P P')) ?_
    name a i := (h.at_ P).mp k
    name a' i' := (h.at_ P').mp k'
    take u t
    refine .iff_i ?_ ?_
    · take v
      name w v' := (f.at_ t).to (.ex_i u v)
      exact ((i'.at_ u).at_ t).back (.and_i (((i.at_ u).at_ t).to v).l (((i'.at_ w).at_ t).to v').r)
    · take v
      name w v' := (f.at_ t).back (.ex_i u v)
      exact ((i.at_ u).at_ t).back (.and_i (((i'.at_ u).at_ t).to v).l (((i.at_ w).at_ t).to v').r)
  have c2 {e : QF V} (T U W : V .ind → QF V) (h : FollowsFrom S e (.all fun t => iff (T t) (U t))) (h' : FollowsFrom S e (.all fun t => iff (T t) (W t))) : FollowsFrom S e (.all fun t => iff (U t) (W t)) := by
    take t
    exact .mp (.use (i_one _ _ _) (h.at_ t)) (h'.at_ t)
  have fx {e : QF V} {P P' : V kB.ty} (h : FollowsFrom S e (eB P P')) : FollowsFrom S e (.all fun t => iff (ex fun u => p P u t) (ex fun u => p P' u t)) := by
    have h' := FollowsFrom.use (qiffMp (s P P')) h
    take t
    refine .iff_i ?_ ?_
    · take v
      name u v := v
      exact .ex_i u (((h'.at_ u).at_ t).to v)
    · take v
      name u v := v
      exact .ex_i u (((h'.at_ u).at_ t).back v)
  have q {e : QF V} (h : FollowsFrom S e (.all fun P => imp (mB l P) (ex fun a => .all fun u => .all fun t => iff (p P u t) (QF.and (AnyKind.EqI u x) (AnyKind.EqI t a))))) : FollowsFrom S e (Cor eC eB (fun c P => QF.and (.all fun t => iff (.app1 c t) (ex fun u => p P u t)) (mB l P)) (fun c => ex fun P => QF.and (mB l P) (.all fun t => iff (.app1 c t) (ex fun u => p P u t))) (mB l)) := by
    refine .and_i (.and_i (.and_i ?_ ?_) ?_) ?_
    · take P c c' k k'
      take t
      exact .mp (.use (i_two _ _ _) (k.l.at_ t)) (k'.l.at_ t)
    · take c P P' k k'
      exact half h k.r k'.r (c2 _ _ _ k.l k'.l)
    · take c
      refine .iff_i ?_ ?_
      · take k
        name P k := k
        exact .ex_i P (.and_i k.r k.l)
      · take k
        name P k := k
        exact .ex_i P (.and_i k.r k.l)
    · take P
      refine .iff_i ?_ ?_
      · take k
        name c o := FollowsFrom.of (g P)
        exact .ex_i c (.and_i (eqv_symm o) k)
      · take k
        name c k := k
        exact k.r
  refine FollowsFrom.done ?_
  take h
  refine .and_i (er_of (q h) g') (.and_i (.and_i ?_ ?_) (q h).l.r)
  · take κ k
    name P k := k
    name c o := k.l
    refine .ex_i c (eqv_trans k.r ?_)
    take c'
    refine .iff_i ?_ ?_
    · take u
      exact col (q h) u o
    · take u
      refine .and_i ?_ o.r
      exact eqv_trans (A := .app1 c') (B := .app1 c) u o.l
  · take P k
    refine .ex_i P ?_
    take P'
    refine .iff_i ?_ ?_
    · take u
      exact half h u.r k (eqv_symm (A := fun t => ex fun u => p P u t) (B := fun t => ex fun u => p P' u t) u.l)
    · take u
      have u' := (((FollowsFrom.of eB_ident).l.r.at_ P').at_ P).mp u
      exact .and_i (fx u') ((((FollowsFrom.of (mB_minds l)).at_ P).at_ P').mp u' |>.mp k)
omit hS
theorem turned2 (p q : V .ind → V .ind → QF V) : QThm S (iff (.all fun t => .all fun u => iff (p t u) (q t u)) (.all fun u => .all fun t => iff (p t u) (q t u))) := by
  refine FollowsFrom.done (.iff_i ?_ ?_)
  · take h u t
    exact (h.at_ t).at_ u
  · take h t u
    exact (h.at_ u).at_ t
theorem couples (x : V .ind) (l : V (Arg.cls kB).ty) : QThm S (imp (.all fun P => imp (mB l P) (ex fun a => .all fun t => .all fun u => iff (.app2 P t u) (QF.and (AnyKind.EqI t a) (AnyKind.EqI u x))))
    (.all fun P => imp (mB l P) (ex fun a => .all fun u => .all fun t => iff (.app2 P t u) (QF.and (AnyKind.EqI u x) (AnyKind.EqI t a))))) := by
  have c (a b d : QF V) : QThm S (imp (iff a (QF.and b d)) (iff a (QF.and d b))) := byLogic% 1000
  refine FollowsFrom.done ?_
  take h P k
  name a i := (h.at_ P).mp k
  refine .ex_i a ?_
  take u t
  exact .use (c _ _ _) ((i.at_ t).at_ u)
theorem before {p q c : QF V} (h : QThm S (imp p q)) (k : QThm S (imp q c)) : QThm S (imp p c) := qsyl h k
theorem joined {p g a b c : QF V} (h : QThm S g) (k : QThm S (imp a b)) (m : QThm S (imp p (QF.and a c))) : QThm S (imp p (QF.and (QF.and g b) c)) := by
  refine FollowsFrom.done ?_
  take u
  have v := FollowsFrom.use m u
  exact .and_i (.and_i (.of h) (.use k v.l)) v.r
end PM.WithoutRed.Code

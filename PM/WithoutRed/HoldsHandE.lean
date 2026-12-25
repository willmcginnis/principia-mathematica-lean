import PM.WithoutRed.HoldsHand
import PM.Star72
/-!
  ✱72·65·66, in the same way: a relation is symmetrical and transitive if, and only if, it is R | R̆ for some R that is many-one. For R there is needed only the relation of x to the class of what x has T to.
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
/-- a relation ρ of individuals to classes: x ρ γ -/
abbrev toC (ρ : V (Arg.rel (.ind .ind) (.cls (.ind .ind))).ty) (x : V .ind) (γ : V C) : QF V := Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) ρ (Arg.app (.ind .ind) x) (Arg.app (.cls (.ind .ind)) γ)
abbrev SameC (γ δ : V C) : QF V := .all fun u => iff (.app1 γ u) (.app1 δ u)
abbrev Symmetric (T : V .ind → V .ind → QF V) : QF V := .all fun x => .all fun y => iff (T x y) (T y x)
abbrev Trans (T : V .ind → V .ind → QF V) : QF V := .all fun x => .all fun y => imp (ex fun u => QF.and (T x u) (T u y)) (T x y)
abbrev Idem (T : V .ind → V .ind → QF V) : QF V := .all fun x => .all fun y => iff (ex fun u => QF.and (T x u) (T u y)) (T x y)
/-- ρ ∈ Cls → 1 -/
abbrev ManyOneC (r : V .ind → V C → QF V) : QF V := QF.and (ex fun θ : V C => .all fun t => iff (ex fun γ => r t γ) (.app1 θ t)) (.all fun t => imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ)))
abbrev Shared (T : V .ind → V .ind → QF V) (r : V .ind → V C → QF V) : QF V := .all fun x => .all fun y => iff (T x y) (ex fun γ => QF.and (r x γ) (r y γ))
abbrev Row (T : V .ind → V .ind → QF V) (r : V .ind → V C → QF V) : QF V := .all fun t => .all fun γ => iff (QF.and (.all fun u => iff (.app1 γ u) (T t u)) (ex fun u => T t u)) (r t γ)
theorem ex_all {τ : Ty} {F : V τ → QF V} {H G : QF V} (h : ∀ v, QThm S (imp (F v) (imp H G))) : QThm S (imp H (imp (ex F) G)) := QThm.mp (ex_then h) (byLogic% 300)
theorem row_domain (T : V .ind → V .ind → QF V) (r : V .ind → V C → QF V) : QThm S (imp (Row T r) (imp (.all fun t => ex fun γ : V C => .all fun u => iff (T t u) (.app1 γ u)) (imp (ex fun θ : V C => .all fun t => iff (ex fun u => T t u) (.app1 θ t)) (ex fun θ : V C => .all fun t => iff (ex fun γ => r t γ) (.app1 θ t))))) :=
  have a (t : V .ind) (γ : V C) : QThm S (imp (.all fun γ => iff (QF.and (.all fun u => iff (.app1 γ u) (T t u)) (ex fun u => T t u)) (r t γ)) (imp (.all fun u => iff (T t u) (.app1 γ u)) (iff (ex fun γ => r t γ) (ex fun u => T t u)))) := byGuided% 2500
  have b (t : V .ind) : QThm S (imp (Row T r) (imp (.all fun t => ex fun γ : V C => .all fun u => iff (T t u) (.app1 γ u)) (iff (ex fun γ => r t γ) (ex fun u => T t u)))) :=
    QThm.mp (q10_1 (fun t => .all fun γ => iff (QF.and (.all fun u => iff (.app1 γ u) (T t u)) (ex fun u => T t u)) (r t γ)) t) (QThm.mp (q10_1 (fun t => ex fun γ : V C => .all fun u => iff (T t u) (.app1 γ u)) t) (QThm.mp (ex_then fun γ => QThm.mp (a t γ) (byLogic% 500 : QThm S (imp (imp (.all fun γ => iff (QF.and (.all fun u => iff (.app1 γ u) (T t u)) (ex fun u => T t u)) (r t γ)) (imp (.all fun u => iff (T t u) (.app1 γ u)) (iff (ex fun γ => r t γ) (ex fun u => T t u))))
      (imp (.all fun u => iff (T t u) (.app1 γ u)) (imp (.all fun γ => iff (QF.and (.all fun u => iff (.app1 γ u) (T t u)) (ex fun u => T t u)) (r t γ)) (iff (ex fun γ => r t γ) (ex fun u => T t u))))))) (open% byLogic% 3000)))
  have c (A B : V .ind → QF V) : QThm S (imp (.all fun t => iff (A t) (B t)) (imp (ex fun θ : V C => .all fun t => iff (B t) (.app1 θ t)) (ex fun θ : V C => .all fun t => iff (A t) (.app1 θ t)))) := byGuided% 900
  have d : QThm S (imp (QF.and (Row T r) (.all fun t => ex fun γ : V C => .all fun u => iff (T t u) (.app1 γ u))) (.all fun t => iff (ex fun γ => r t γ) (ex fun u => T t u))) := q10_11_21 fun t => QThm.mp (b t) (byLogic% 1000)
  QThm.mp d (QThm.mp (c (fun t => ex fun γ => r t γ) fun t => ex fun u => T t u) (byLogic% 3000))
theorem row_one (T : V .ind → V .ind → QF V) (r : V .ind → V C → QF V) (t : V .ind) : QThm S (imp (Row T r) (imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ)))) :=
  have a (γ δ : V C) : QThm S (imp (Row T r) (imp (r t δ) (iff (r t γ) (SameC γ δ)))) := open% byGuided% 2500
  QThm.mp (q10_11 fun δ => q10_11_21 fun γ => a γ δ) (byGuided% 900 : QThm S (imp (.all fun δ => imp (Row T r) (.all fun γ => imp (r t δ) (iff (r t γ) (SameC γ δ)))) (imp (Row T r) (imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ))))))
theorem row_shared (T : V .ind → V .ind → QF V) (r : V .ind → V C → QF V) (x y : V .ind) : QThm S (imp (Row T r) (imp (.all fun t => ex fun γ : V C => .all fun u => iff (T t u) (.app1 γ u)) (imp (QF.and (Trans T) (Symmetric T)) (iff (T x y) (ex fun γ => QF.and (r x γ) (r y γ)))))) :=
  have a (γ : V C) : QThm S (imp (Row T r) (imp (QF.and (Trans T) (Symmetric T)) (imp (QF.and (r x γ) (r y γ)) (T x y)))) := open% byGuided% 3000
  have b (γ : V C) : QThm S (imp (Row T r) (imp (QF.and (Trans T) (Symmetric T)) (imp (.all fun u => iff (T x u) (.app1 γ u)) (imp (T x y) (QF.and (r x γ) (r y γ)))))) := open% byGuided% 4000
  have c (A B D G : QF V) (F W : V C → QF V) : QThm S (imp (.all fun γ => imp A (imp B (imp (F γ) D))) (imp (.all fun γ => imp A (imp B (imp (W γ) (imp D (F γ))))) (imp (imp G (ex W)) (imp A (imp G (imp B (iff D (ex F)))))))) := byGuided% 1500
  QThm.mp (q10_1 (fun t => ex fun γ : V C => .all fun u => iff (T t u) (.app1 γ u)) x) (QThm.mp (q10_11 b) (QThm.mp (q10_11 a) (c _ _ _ _ _ _)))
/-- the other direction -/
theorem shared_symm (T : V .ind → V .ind → QF V) (r : V .ind → V C → QF V) : QThm S (imp (Shared T r) (Symmetric T)) := open% byGuided% 2000
theorem shared_trans (T : V .ind → V .ind → QF V) (r : V .ind → V C → QF V) : QThm S (imp (.all fun t => .all fun γ => .all fun δ => imp (SameC γ δ) (imp (r t γ) (r t δ))) (imp (ManyOneC r) (imp (Shared T r) (Trans T)))) :=
  have o (t : V .ind) (γ δ : V C) : QThm S (imp (.all fun t => imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ))) (imp (r t γ) (imp (r t δ) (SameC γ δ)))) := open% byGuided% 2500
  have u (x v y : V .ind) (γ δ : V C) : QThm S (imp (QF.and (r x γ) (r v γ)) (imp (QF.and (r v δ) (r y δ)) (imp (QF.and (.all fun t => .all fun γ => .all fun δ => imp (SameC γ δ) (imp (r t γ) (r t δ))) (QF.and (.all fun t => imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ))) (Shared T r))) (T x y)))) :=
    QThm.mp (q11_1 (fun x y => iff (T x y) (ex fun γ => QF.and (r x γ) (r y γ))) x y) (QThm.mp (q10_24 (fun γ => QF.and (r x γ) (r y γ)) δ) (QThm.mp (o v γ δ) (QThm.mp (chain2 (q10_1 (fun t => .all fun γ => .all fun δ => imp (SameC γ δ) (imp (r t γ) (r t δ))) x) (q11_1 (fun γ δ => imp (SameC γ δ) (imp (r x γ) (r x δ))) γ δ)) (open% byLogic% 6000))))
  have p (x v y : V .ind) : QThm S (imp (QF.and (T x v) (T v y)) (imp (QF.and (.all fun t => .all fun γ => .all fun δ => imp (SameC γ δ) (imp (r t γ) (r t δ))) (QF.and (.all fun t => imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ))) (Shared T r))) (T x y))) :=
    have e : QThm S (imp (ex fun γ => QF.and (r x γ) (r v γ)) (imp (ex fun δ => QF.and (r v δ) (r y δ)) (imp (QF.and (.all fun t => .all fun γ => .all fun δ => imp (SameC γ δ) (imp (r t γ) (r t δ))) (QF.and (.all fun t => imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ))) (Shared T r))) (T x y)))) := 
      ex_then fun γ => QThm.mp (ex_then fun δ => QThm.mp (u x v y γ δ) (byLogic% 500 : QThm S (imp (imp (QF.and (r x γ) (r v γ)) (imp (QF.and (r v δ) (r y δ)) (imp (QF.and (.all fun t => .all fun γ => .all fun δ => imp (SameC γ δ) (imp (r t γ) (r t δ))) (QF.and (.all fun t => imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ))) (Shared T r))) (T x y)))) (imp (QF.and (r v δ) (r y δ)) (imp (QF.and (r x γ) (r v γ)) (imp (QF.and (.all fun t => .all fun γ => .all fun δ => imp (SameC γ δ) (imp (r t γ) (r t δ))) (QF.and (.all fun t => imp (ex fun γ => r t γ) (ex fun δ => .all fun γ => iff (r t γ) (SameC γ δ))) (Shared T r))) (T x y))))))) (byLogic% 1000)
    QThm.mp (q11_1 (fun x y => iff (T x y) (ex fun γ => QF.and (r x γ) (r y γ))) x v) (QThm.mp (q11_1 (fun x y => iff (T x y) (ex fun γ => QF.and (r x γ) (r y γ))) v y) (QThm.mp e (open% byLogic% 6000)))
  QThm.mp (q10_11_21 fun x => q10_11_21 fun y => ex_all fun v => p x v y) (byLogic% 2000)
theorem idem_trans (T : V .ind → V .ind → QF V) : QThm S (imp (Symmetric T) (iff (Idem T) (Trans T))) := open% byGuided% 2500
include hS
/-- a relation T is symmetrical and transitive if, and only if, it is R | R̆ for some many-one R; here R is that of x to the class of what x has T to, for the x that have T to something -/
theorem equivalence (T : V B) : QThm S (iff (QF.and (Trans (.app2 T)) (Symmetric (.app2 T))) (ex fun ρ => QF.and (ManyOneC (toC ρ)) (Shared (.app2 T) (toC ρ)))) :=
  have g := given% hS (.rel (.ind .ind) (.cls (.ind .ind))) fun (t : V .ind) (γ : V C) => QF.and (.all fun u => iff (.app1 γ u) (.app2 T t u)) (ex fun u => .app2 T t u)
  have a (ρ : V (Arg.rel (.ind .ind) (.cls (.ind .ind))).ty) : QThm S (imp (Row (.app2 T) (toC ρ)) (imp (QF.and (Trans (.app2 T)) (Symmetric (.app2 T))) (ex fun ρ => QF.and (ManyOneC (toC ρ)) (Shared (.app2 T) (toC ρ))))) :=
    have rows : QThm S (.all fun t => ex fun γ : V C => .all fun u => iff (.app2 T t u) (.app1 γ u)) := q10_11 fun t => given% hS kC fun u => .app2 T t u
    have d := QThm.mp (given% hS kC fun t => ex fun u => .app2 T t u) (QThm.mp rows (QThm.mp (row_domain (S := S) (.app2 T) (toC ρ)) (byLogic% 1500 : QThm S (imp (imp (Row (.app2 T) (toC ρ)) (imp (.all fun t => ex fun γ : V C => .all fun u => iff (.app2 T t u) (.app1 γ u)) (imp (ex fun θ : V C => .all fun t => iff (ex fun u => .app2 T t u) (.app1 θ t)) (ex fun θ : V C => .all fun t => iff (ex fun γ => toC ρ t γ) (.app1 θ t)))))
      (imp (.all fun t => ex fun γ : V C => .all fun u => iff (.app2 T t u) (.app1 γ u)) (imp (ex fun θ : V C => .all fun t => iff (ex fun u => .app2 T t u) (.app1 θ t)) (imp (Row (.app2 T) (toC ρ)) (ex fun θ : V C => .all fun t => iff (ex fun γ => toC ρ t γ) (.app1 θ t)))))))))
    have s : QThm S (imp (QF.and (Row (.app2 T) (toC ρ)) (QF.and (Trans (.app2 T)) (Symmetric (.app2 T)))) (Shared (.app2 T) (toC ρ))) := q10_11_21 fun x => q10_11_21 fun y => QThm.mp rows (QThm.mp (row_shared (S := S) (.app2 T) (toC ρ) x y) (byLogic% 2500))
    QThm.mp (q10_24 (fun ρ => QF.and (ManyOneC (toC ρ)) (Shared (.app2 T) (toC ρ))) ρ) (QThm.mp d (QThm.mp (q10_11_21 fun t => row_one (S := S) (.app2 T) (toC ρ) t) (QThm.mp s (byLogic% 5000))))
  have b (ρ : V (Arg.rel (.ind .ind) (.cls (.ind .ind))).ty) : QThm S (imp (QF.and (ManyOneC (toC ρ)) (Shared (.app2 T) (toC ρ))) (QF.and (Trans (.app2 T)) (Symmetric (.app2 T)))) :=
    have c : QThm S (.all fun t => .all fun γ => .all fun δ => imp (SameC γ δ) (imp (toC ρ t γ) (toC ρ t δ))) := open% byForms% hS 9 [] 500
    QThm.mp (shared_symm (S := S) (.app2 T) (toC ρ)) (QThm.mp (QThm.mp c (shared_trans (S := S) (.app2 T) (toC ρ))) (byLogic% 2500))
  QThm.mp (QThm.mp g (ex_then a)) (QThm.mp (ex_then b) (byLogic% 1500))
end
/-- ✱72·66 -/
theorem pred_72_66 : pmHolds% q72_66 := fun {V S} hS T' => reads% hS (equivalence hS T')
/-- ✱72·65 -/
theorem pred_72_65 : pmHolds% q72_65 := fun {V S} hS T' =>
  have l (A A' B C : QF V) : QThm S (imp (iff (QF.and A B) C) (imp (imp B (iff A' A)) (iff (QF.and A' B) C))) := byLogic% 3000
  have h : QThm S (iff (QF.and (Idem (.app2 T')) (Symmetric (.app2 T'))) (ex fun ρ => QF.and (ManyOneC (toC ρ)) (Shared (.app2 T') (toC ρ)))) := QThm.mp (idem_trans (S := S) (.app2 T')) (QThm.mp (equivalence hS T') (l _ _ _ _))
  reads% hS h
end PM.WithoutRed

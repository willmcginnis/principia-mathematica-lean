import PM.WithoutRed.HoldsHandF
/-!
  ✱73·63, in the same way: T | U | T̆ correlates T“α with T“β.
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
open AnyKind (Idn EqI IdG)
/-- T | U | T̆ -/
abbrev Carried (T U : V .ind → V .ind → QF V) (a b : V .ind) : QF V := ex fun v => QF.and (ex fun u => QF.and (T a u) (U u v)) (T b v)
/-- the hypothesis of ✱73·63 -/
abbrev HpCarried (T U : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QF V := QF.and (QF.and (Corr U α β) (QF.and (QF.and (OneManyE (fun a u => QF.and (T a u) (α u)) EqI) (OneManyE (fun u a => QF.and (T a u) (α u)) EqI)) (QF.and (OneManyE (fun a u => QF.and (T a u) (β u)) EqI) (OneManyE (fun u a => QF.and (T a u) (β u)) EqI))))
  (.all fun u => imp (.or (α u) (β u)) (ex fun a => T a u))
theorem of_carried {T U : V .ind → V .ind → QF V} {a b : V .ind} {G : QF V} (h : ∀ u v, QThm S (imp (T a u) (imp (U u v) (imp (T b v) G)))) : QThm S (imp (Carried T U a b) G) :=
  ex_then fun v => QThm.mp (ex_then fun u => QThm.mp (h u v) (byLogic% 1000 : QThm S (imp (imp (T a u) (imp (U u v) (imp (T b v) G))) (imp (QF.and (T a u) (U u v)) (imp (T b v) G))))) (byLogic% 500)
include hS
theorem carried (T' U : V B) (α β : V C) : QThm S (imp (HpCarried (.app2 T') (.app2 U) (.app1 α) (.app1 β)) (Corr (Carried (.app2 T') (.app2 U)) (fun a => ex fun u => QF.and (.app1 α u) (.app2 T' a u)) (fun b => ex fun v => QF.and (.app1 β v) (.app2 T' b v)))) :=
  let H : QF V := HpCarried (.app2 T') (.app2 U) (.app1 α) (.app1 β)
  have i2 (x y : V .ind) : QThm S (imp (EqI x y) (Idn x y)) := QL.t3_27 _ _
  have cr (R : V B) (u c y : V .ind) : QThm S (imp (EqI c y) (iff (.app2 R u c) (.app2 R u y))) := chain2 (i2 c y) (QThm.mp (same_at_right hS R y) (q11_1 (fun u c => imp (Idn c y) (iff (.app2 R u c) (.app2 R u y))) u c))
  have cl (R : V B) (u c y : V .ind) : QThm S (imp (EqI c y) (iff (.app2 R c u) (.app2 R y u))) := chain2 (i2 c y) (QThm.mp (same_at_left hS R y) (q11_1 (fun u c => imp (Idn c y) (iff (.app2 R c u) (.app2 R y u))) u c))
  have ua (u v : V .ind) : QThm S (imp H (imp (.app2 U u v) (.app1 α u))) := QThm.mp (q10_24 (fun v => .app2 U u v) v) (QThm.mp (q10_1 (fun u => iff (.app1 α u) (ex fun v => .app2 U u v)) u) (open% byLogic% 3000))
  have ub (u v : V .ind) : QThm S (imp H (imp (.app2 U u v) (.app1 β v))) := QThm.mp (q10_24 (fun u => .app2 U u v) u) (QThm.mp (q10_1 (fun v => iff (.app1 β v) (ex fun u => .app2 U u v)) v) (open% byLogic% 3000))
  have ue (u : V .ind) : QThm S (imp H (imp (.app1 α u) (ex fun v => .app2 U u v))) := QThm.mp (q10_1 (fun u => iff (.app1 α u) (ex fun v => .app2 U u v)) u) (open% byLogic% 3000)
  have ue' (v : V .ind) : QThm S (imp H (imp (.app1 β v) (ex fun u => .app2 U u v))) := QThm.mp (q10_1 (fun v => iff (.app1 β v) (ex fun u => .app2 U u v)) v) (open% byLogic% 3000)
  have u1 (v u u' : V .ind) : QThm S (imp H (imp (.app2 U u v) (imp (.app2 U u' v) (EqI u u')))) := QThm.mp (of_one_many (S := S) (.app2 U) EqI v u u') (open% byLogic% 3000)
  have u2 (u v v' : V .ind) : QThm S (imp H (imp (.app2 U u v) (imp (.app2 U u v') (EqI v v')))) := QThm.mp (of_one_many (S := S) (fun y x => .app2 U x y) EqI u v v') (open% byLogic% 3000)
  have a1 (u a a' : V .ind) : QThm S (imp H (imp (QF.and (.app2 T' a u) (.app1 α u)) (imp (QF.and (.app2 T' a' u) (.app1 α u)) (EqI a a')))) := QThm.mp (of_one_many (S := S) (fun a u => QF.and (.app2 T' a u) (.app1 α u)) EqI u a a') (open% byLogic% 3000)
  have a2 (a u u' : V .ind) : QThm S (imp H (imp (QF.and (.app2 T' a u) (.app1 α u)) (imp (QF.and (.app2 T' a u') (.app1 α u')) (EqI u u')))) := QThm.mp (of_one_many (S := S) (fun u a => QF.and (.app2 T' a u) (.app1 α u)) EqI a u u') (open% byLogic% 3000)
  have b1 (u a a' : V .ind) : QThm S (imp H (imp (QF.and (.app2 T' a u) (.app1 β u)) (imp (QF.and (.app2 T' a' u) (.app1 β u)) (EqI a a')))) := QThm.mp (of_one_many (S := S) (fun a u => QF.and (.app2 T' a u) (.app1 β u)) EqI u a a') (open% byLogic% 3000)
  have b2 (a u u' : V .ind) : QThm S (imp H (imp (QF.and (.app2 T' a u) (.app1 β u)) (imp (QF.and (.app2 T' a u') (.app1 β u')) (EqI u u')))) := QThm.mp (of_one_many (S := S) (fun u a => QF.and (.app2 T' a u) (.app1 β u)) EqI a u u') (open% byLogic% 3000)
  have te (u : V .ind) : QThm S (imp H (imp (.or (.app1 α u) (.app1 β u)) (ex fun a => .app2 T' a u))) := QThm.mp (q10_1 (fun u => imp (.or (.app1 α u) (.app1 β u)) (ex fun a => .app2 T' a u)) u) (open% byLogic% 3000)
  have intro (a b u v : V .ind) : QThm S (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (Carried (.app2 T') (.app2 U) a b)))) :=
    QThm.mp (q10_24 (fun u => QF.and (.app2 T' a u) (.app2 U u v)) u) (QThm.mp (q10_24 (fun v => QF.and (ex fun u => QF.and (.app2 T' a u) (.app2 U u v)) (.app2 T' b v)) v) (open% byLogic% 3000))
  have o1 (b a a' : V .ind) : QThm S (imp H (imp (Carried (.app2 T') (.app2 U) a b) (imp (Carried (.app2 T') (.app2 U) a' b) (EqI a a')))) :=
    have p (u v u' v' : V .ind) : QThm S (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp (.app2 T' a' u') (imp (.app2 U u' v') (imp (.app2 T' b v') (imp H (EqI a a')))))))) :=
      QThm.mp (b2 b v v') (QThm.mp (cr U u v v') (QThm.mp (u1 v' u u') (QThm.mp (cr T' a u u') (QThm.mp (a1 u' a a') (QThm.mp (ub u v) (QThm.mp (ub u' v') (QThm.mp (ua u' v') (byLogic% 9000))))))))
    have q := of_carried (S := S) fun u v => QThm.mp (of_carried (S := S) fun u' v' => QThm.mp (p u v u' v') (byLogic% 3000 : QThm S (imp (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp (.app2 T' a' u') (imp (.app2 U u' v') (imp (.app2 T' b v') (imp H (EqI a a')))))))) (imp (.app2 T' a' u') (imp (.app2 U u' v') (imp (.app2 T' b v') (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp H (EqI a a')))))))))))
      (byLogic% 3000 : QThm S (imp (imp (Carried (.app2 T') (.app2 U) a' b) (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp H (EqI a a')))))) (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp (Carried (.app2 T') (.app2 U) a' b) (imp H (EqI a a'))))))))
    QThm.mp q (byLogic% 1000)
  have o2 (a b b' : V .ind) : QThm S (imp H (imp (Carried (.app2 T') (.app2 U) a b) (imp (Carried (.app2 T') (.app2 U) a b') (EqI b b')))) :=
    have p (u v u' v' : V .ind) : QThm S (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp (.app2 T' a u') (imp (.app2 U u' v') (imp (.app2 T' b' v') (imp H (EqI b b')))))))) :=
      QThm.mp (a2 a u u') (QThm.mp (cl U v u u') (QThm.mp (u2 u' v v') (QThm.mp (cr T' b v v') (QThm.mp (b1 v' b b') (QThm.mp (ua u v) (QThm.mp (ua u' v') (QThm.mp (ub u' v') (byLogic% 9000))))))))
    have q := of_carried (S := S) fun u v => QThm.mp (of_carried (S := S) fun u' v' => QThm.mp (p u v u' v') (byLogic% 3000 : QThm S (imp (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp (.app2 T' a u') (imp (.app2 U u' v') (imp (.app2 T' b' v') (imp H (EqI b b')))))))) (imp (.app2 T' a u') (imp (.app2 U u' v') (imp (.app2 T' b' v') (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp H (EqI b b')))))))))))
      (byLogic% 3000 : QThm S (imp (imp (Carried (.app2 T') (.app2 U) a b') (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp H (EqI b b')))))) (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (imp (Carried (.app2 T') (.app2 U) a b') (imp H (EqI b b'))))))))
    QThm.mp q (byLogic% 1000)
  have d1 (a : V .ind) : QThm S (imp H (iff (ex fun u => QF.and (.app1 α u) (.app2 T' a u)) (ex fun b => Carried (.app2 T') (.app2 U) a b))) :=
    have f (u v b : V .ind) : QThm S (imp (.app2 T' b v) (imp (.app2 U u v) (imp (.app2 T' a u) (ex fun b => Carried (.app2 T') (.app2 U) a b)))) := QThm.mp (intro a b u v) (QThm.mp (q10_24 (fun b => Carried (.app2 T') (.app2 U) a b) b) (byLogic% 3000))
    have g (u v : V .ind) : QThm S (imp (.app2 U u v) (imp H (imp (QF.and (.app1 α u) (.app2 T' a u)) (ex fun b => Carried (.app2 T') (.app2 U) a b)))) := QThm.mp (ub u v) (QThm.mp (te v) (QThm.mp (ex_then (f u v)) (byLogic% 3000)))
    have h (u : V .ind) : QThm S (imp (QF.and (.app1 α u) (.app2 T' a u)) (imp H (ex fun b => Carried (.app2 T') (.app2 U) a b))) := QThm.mp (ue u) (QThm.mp (ex_then (g u)) (byLogic% 3000))
    have k (b : V .ind) : QThm S (imp (Carried (.app2 T') (.app2 U) a b) (imp H (ex fun u => QF.and (.app1 α u) (.app2 T' a u)))) := of_carried fun u v => QThm.mp (ua u v) (QThm.mp (q10_24 (fun u => QF.and (.app1 α u) (.app2 T' a u)) u) (byLogic% 3000))
    QThm.mp (ex_then h) (QThm.mp (ex_then k) (byLogic% 2000))
  have d2 (b : V .ind) : QThm S (imp H (iff (ex fun v => QF.and (.app1 β v) (.app2 T' b v)) (ex fun a => Carried (.app2 T') (.app2 U) a b))) :=
    have f (v u a : V .ind) : QThm S (imp (.app2 T' a u) (imp (.app2 U u v) (imp (.app2 T' b v) (ex fun a => Carried (.app2 T') (.app2 U) a b)))) := QThm.mp (intro a b u v) (QThm.mp (q10_24 (fun a => Carried (.app2 T') (.app2 U) a b) a) (byLogic% 3000))
    have g (v u : V .ind) : QThm S (imp (.app2 U u v) (imp H (imp (QF.and (.app1 β v) (.app2 T' b v)) (ex fun a => Carried (.app2 T') (.app2 U) a b)))) := QThm.mp (ua u v) (QThm.mp (te u) (QThm.mp (ex_then (f v u)) (byLogic% 3000)))
    have h (v : V .ind) : QThm S (imp (QF.and (.app1 β v) (.app2 T' b v)) (imp H (ex fun a => Carried (.app2 T') (.app2 U) a b))) := QThm.mp (ue' v) (QThm.mp (ex_then (g v)) (byLogic% 3000))
    have k (a : V .ind) : QThm S (imp (Carried (.app2 T') (.app2 U) a b) (imp H (ex fun v => QF.and (.app1 β v) (.app2 T' b v)))) := of_carried fun u v => QThm.mp (ub u v) (QThm.mp (q10_24 (fun v => QF.and (.app1 β v) (.app2 T' b v)) v) (byLogic% 3000))
    QThm.mp (ex_then h) (QThm.mp (ex_then k) (byLogic% 2000))
  QThm.mp (one_many_of o1) (QThm.mp (one_many_of (w := fun b a => Carried (.app2 T') (.app2 U) a b) o2) (QThm.mp (q10_11_21 d1) (QThm.mp (q10_11_21 d2) (byLogic% 3000))))
end
/-- ✱73·63 -/
theorem pred_73_63 : pmHolds% q73_63 := fun {V S} hS T' U α β => reads% hS (carried hS T' U α β)
end PM.WithoutRed

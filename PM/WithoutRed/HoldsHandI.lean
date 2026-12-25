import PM.WithoutRed.HoldsHandD
import PM.WithoutRed.HoldsHandB
/-!
  ✱73·8·812, in the same way.
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open AnyKind (EqI)
theorem below_domain {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V B) (β : V C) (K : V C → QF V) : QThm S (imp (HpC (.app2 R) (.app1 β) K) (.all fun t => imp (QF.and (PrG K) (Pr K t)) (ex fun u => .app2 R t u))) :=
  QThm.mp (in_domain hS R β K) (byGuided% 900)
theorem domain_in {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V B) (β : V C) (K : V C → QF V) : QThm S (imp (HpC (.app2 R) (.app1 β) K) (ex fun γ : V C => QF.and (.all fun t => iff (ex fun u => .app2 R t u) (.app1 γ t)) (K γ))) :=
  QThm.mp (given% hS kC fun t => ex fun u => .app2 R t u) (ex_then fun d => QThm.mp (q10_24 (fun γ : V C => QF.and (.all fun t => iff (ex fun u => .app2 R t u) (.app1 γ t)) (K γ)) d) (QThm.mp (product_below (S := S) (.app2 R) (.app1 β) K d) (byLogic% 3000)))
/-- ✱73·8 -/
theorem pred_73_8 : pmHolds% q73_8 := fun {V S} hS R β κ => both_of (reads% hS (domain_in hS R β (cls2 κ))) (reads% hS (below_domain hS R β (cls2 κ)))
/-- ✱73·812 -/
theorem pred_73_812 : pmHolds% q73_812 := fun {V S} hS R β κ x =>
  have g := with_product (S := S) (cls2 κ) (fun p t => ex fun u => QF.and (p u) (.app2 R u t)) (fun θ => given% hS kC fun t => ex fun u => QF.and (.app1 θ u) (.app2 R u t)) (fun θ E => open% byGuided% 1500)
  have i2 (x y : V .ind) : QThm S (imp (EqI x y) (AnyKind.Idn x y)) := QL.t3_27 _ _
  have cr (u c y : V .ind) : QThm S (imp (EqI c y) (iff (.app2 R u c) (.app2 R u y))) := chain2 (i2 c y) (QThm.mp (same_at_right hS R y) (q11_1 (fun u c => imp (AnyKind.Idn c y) (iff (.app2 R u c) (.app2 R u y))) u c))
  have hX : QThm S (imp (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)) (ex fun φ : V C => .all fun t => iff (.or (Rest (.app2 R) (.app1 β) t) (QF.and (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)) (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)))) (.app1 φ t))) :=
    have a (θ : V C) (P : QF V) (r m : V .ind → QF V) : QThm S (imp (ex fun φ : V C => .all fun t => iff (.or (r t) (.app1 θ t)) (.app1 φ t)) (imp (.all fun t => iff (m t) (.app1 θ t)) (imp P (ex fun φ : V C => .all fun t => iff (.or (r t) (QF.and P (m t))) (.app1 φ t))))) := byGuided% 1500
    have b (θ : V C) := QThm.mp (given% hS kC fun t => .or (QF.and (.app1 β t) (.neg (ex fun u => .app2 R u t))) (.app1 θ t)) (a θ (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)) (Rest (.app2 R) (.app1 β)) fun t => ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t))
    QThm.mp (ex_then b) (byLogic% 500)
  have h (z : V .ind) (Y E3 : QF V) : QThm S (imp (QF.and (HpC (.app2 R) (.app1 β) (cls2 κ)) (.neg (QF.and (ex fun φ : V C => .all fun t => iff (.or (Rest (.app2 R) (.app1 β) t) (QF.and (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)) (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)))) (.app1 φ t)) (.or (Rest (.app2 R) (.app1 β) x) (QF.and (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)) (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u x)))))))
      (imp (QF.and Y (ex fun u => QF.and (QF.and E3 (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.neg (EqI u x)))) (.app2 R u z))) (QF.and E3 (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) z)) (.neg (EqI z x)))))) :=
    have o (u : V .ind) : QThm S (imp (QF.and (QF.and E3 (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.neg (EqI u x)))) (.app2 R u z)) (imp (QF.and (HpC (.app2 R) (.app1 β) (cls2 κ)) (.neg (QF.and (ex fun φ : V C => .all fun t => iff (.or (Rest (.app2 R) (.app1 β) t) (QF.and (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)) (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)))) (.app1 φ t)) (.or (Rest (.app2 R) (.app1 β) x) (QF.and (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)) (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u x)))))))
      (QF.and E3 (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) z)) (.neg (EqI z x)))))) :=
      QThm.mp (q10_24 (fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u x)) u) (QThm.mp g (QThm.mp (cr u z x) (QThm.mp (closed_product (.app2 R) (.app1 β) (cls2 κ) u z) (QThm.mp hX (byLogic% 9000)))))
    QThm.mp (ex_then o) (byLogic% 1500)
  let E3 : QF V := ex fun φ : V C => .all fun t => iff (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) t)) (.neg (EqI t x))) (.app1 φ t)
  have k := q10_11_21 fun z => h z
    (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and E3 (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.neg (EqI u x)))) (.app2 R u t)) (.app1 φ t)) E3
  reads% hS k
end PM.WithoutRed

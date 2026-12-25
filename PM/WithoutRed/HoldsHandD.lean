import PM.WithoutRed.HoldsHand
import PM.Star73
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-!
  ✱73·8 to ✱73·821, those that hold: κ is the class of the classes contained in D‘R that contain β − ᗡ‘R and what their members have to R̆. In ✱73·811·812·821 the product p‘κ stands in the hypothesis,
  and so is given there. For ✱73·821, PM's proof takes a member x from p‘κ. Here instead the class (β − ᗡ‘R) ∪ R̆“p‘κ is shown to be a member of κ, and nothing is asked of identity.
-/
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
open AnyKind (Idn EqI IdG)
abbrev Rest (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (t : V .ind) : QF V := QF.and (β t) (.neg (ex fun u => R u t))
/-- γ satisfies the condition for κ -/
abbrev ClosedFor (R : V .ind → V .ind → QF V) (β γ : V .ind → QF V) : QF V := QF.and (QF.and (.all fun t => imp (γ t) (ex fun u => R t u)) (.all fun t => imp (Rest R β t) (γ t))) (.all fun t => imp (ex fun u => QF.and (γ u) (R u t)) (γ t))
abbrev HpC (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (K : V C → QF V) : QF V := QF.and (QF.and (.all fun t => imp (ex fun u => R u t) (β t)) (.all fun t => imp (β t) (ex fun u => R t u))) (.all fun γ : V C => iff (K γ) (ClosedFor R β (.app1 γ)))
/-- p‘κ -/
abbrev Pr (K : V C → QF V) (t : V .ind) : QF V := .all fun γ : V C => imp (K γ) (.app1 γ t)
abbrev PrG (K : V C → QF V) : QF V := ex fun θ : V C => .all fun t => iff (Pr K t) (.app1 θ t)
theorem closed_product (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (K : V C → QF V) (u t : V .ind) : QThm S (imp (.all fun γ : V C => iff (K γ) (ClosedFor R β (.app1 γ))) (imp (Pr K u) (imp (R u t) (Pr K t)))) := open% byGuided% 1500
/-- the class θ′ = (β − ᗡ‘R) ∪ R̆“θ is a member of κ, where θ = p‘κ -/
theorem next_closed (R : V .ind → V .ind → QF V) (β p q : V .ind → QF V) : QThm S (imp (.all fun t => imp (β t) (ex fun u => R t u)) (imp (.all fun t => iff (QF.or (Rest R β t) (ex fun u => QF.and (p u) (R u t))) (q t)) (imp (.all fun u => .all fun t => imp (p u) (imp (R u t) (p t))) (imp (.all fun t => imp (Rest R β t) (p t)) (imp (.all fun t => imp (p t) (ex fun u => R t u)) (ClosedFor R β q)))))) := open% byGuided% 2500
theorem product_rest (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (K : V C → QF V) : QThm S (imp (.all fun γ : V C => iff (K γ) (ClosedFor R β (.app1 γ))) (.all fun t => imp (Rest R β t) (Pr K t))) := open% byGuided% 1500
theorem product_in (K : V C → QF V) (q : V C) (x : V .ind) : QThm S (imp (K q) (imp (Pr K x) (.app1 q x))) := open% byGuided% 500
theorem member_if (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (K : V C → QF V) (q : V C) : QThm S (imp (.all fun γ : V C => iff (K γ) (ClosedFor R β (.app1 γ))) (iff (K q) (ClosedFor R β (.app1 q)))) := q10_1 (fun γ : V C => iff (K γ) (ClosedFor R β (.app1 γ))) q
theorem product_below (R : V .ind → V .ind → QF V) (β : V .ind → QF V) (K : V C → QF V) (d : V C) : QThm S (imp (.all fun t => iff (ex fun u => R t u) (.app1 d t)) (imp (.all fun t => imp (ex fun u => R u t) (β t)) (imp (.all fun t => imp (β t) (ex fun u => R t u)) (imp (.all fun γ : V C => iff (K γ) (ClosedFor R β (.app1 γ))) (QF.and (K d) (.all fun t => imp (Pr K t) (ex fun u => R t u))))))) :=
  have c : QThm S (imp (.all fun t => iff (ex fun u => R t u) (.app1 d t)) (imp (.all fun t => imp (ex fun u => R u t) (β t)) (imp (.all fun t => imp (β t) (ex fun u => R t u)) (ClosedFor R β (.app1 d))))) := open% byGuided% 2500
  have e : QThm S (imp (.all fun t => iff (ex fun u => R t u) (.app1 d t)) (imp (K d) (.all fun t => imp (Pr K t) (ex fun u => R t u)))) := open% byGuided% 1500
  QThm.mp (member_if R β K d) (QThm.mp c (QThm.mp e (byLogic% 4000)))
/-- a class with the values of f in place of p‘κ, where p‘κ is given -/
theorem with_product (K : V C → QF V) (F : (V .ind → QF V) → V .ind → QF V) (g : ∀ θ : V C, QThm S (ex fun φ : V C => .all fun t => iff (F (.app1 θ) t) (.app1 φ t)))
    (h : ∀ (θ : V C) (E : QF V), QThm S (imp E (imp (.all fun t => iff (Pr K t) (.app1 θ t)) (.all fun t => iff (F (fun t => QF.and E (Pr K t)) t) (F (.app1 θ) t))))) : QThm S (imp (PrG K) (ex fun φ : V C => .all fun t => iff (F (fun t => QF.and (PrG K) (Pr K t)) t) (.app1 φ t))) :=
  have m (A B : V .ind → QF V) : QThm S (imp (.all fun t => iff (A t) (B t)) (imp (ex fun φ : V C => .all fun t => iff (B t) (.app1 φ t)) (ex fun φ : V C => .all fun t => iff (A t) (.app1 φ t)))) := byGuided% 900
  have o (θ : V C) : QThm S (imp (.all fun t => iff (Pr K t) (.app1 θ t)) (imp (PrG K) (ex fun φ : V C => .all fun t => iff (F (fun t => QF.and (PrG K) (Pr K t)) t) (.app1 φ t)))) := QThm.mp (g θ) (QThm.mp (m (F fun t => QF.and (PrG K) (Pr K t)) (F (.app1 θ))) (QThm.mp (h θ (PrG K)) (byLogic% 2000)))
  QThm.mp (ex_then o) (byLogic% 500)
include hS
theorem in_domain (R : V B) (β : V C) (K : V C → QF V) : QThm S (imp (HpC (.app2 R) (.app1 β) K) (.all fun t => imp (Pr K t) (ex fun u => .app2 R t u))) :=
  QThm.mp (given% hS kC fun t => ex fun u => .app2 R t u) (ex_then fun d => QThm.mp (product_below (S := S) (.app2 R) (.app1 β) K d) (byLogic% 3000))
/-- if p‘κ is given, each of its members is in β − ᗡ‘R or is what a member has to R̆ -/
theorem product_next (R : V B) (β : V C) (K : V C → QF V) (x : V .ind) : QThm S (imp (HpC (.app2 R) (.app1 β) K) (imp (PrG K) (imp (Pr K x) (.or (Rest (.app2 R) (.app1 β) x) (ex fun u => QF.and (Pr K u) (.app2 R u x)))))) :=
  have o (θ ι q : V C) : QThm S (imp (.all fun t => iff (QF.or (Rest (.app2 R) (.app1 β) t) (.app1 ι t)) (.app1 q t)) (imp (.all fun t => iff (ex fun u => QF.and (.app1 θ u) (.app2 R u t)) (.app1 ι t)) (imp (.all fun t => iff (Pr K t) (.app1 θ t)) (.all fun t => iff (QF.or (Rest (.app2 R) (.app1 β) t) (ex fun u => QF.and (Pr K u) (.app2 R u t))) (.app1 q t))))) :=
    have a (p r : V .ind → QF V) : QThm S (imp (.all fun t => iff (QF.or (r t) (.app1 ι t)) (.app1 q t)) (imp (.all fun t => iff (ex fun u => QF.and (.app1 θ u) (.app2 R u t)) (.app1 ι t)) (imp (.all fun t => iff (p t) (.app1 θ t)) (.all fun t => iff (QF.or (r t) (ex fun u => QF.and (p u) (.app2 R u t))) (.app1 q t))))) := byGuided% 2500
    a _ _
  have c (θ ι q : V C) : QThm S (imp (.all fun t => iff (QF.or (Rest (.app2 R) (.app1 β) t) (.app1 ι t)) (.app1 q t)) (imp (.all fun t => iff (ex fun u => QF.and (.app1 θ u) (.app2 R u t)) (.app1 ι t)) (imp (.all fun t => iff (Pr K t) (.app1 θ t)) (imp (HpC (.app2 R) (.app1 β) K) (imp (Pr K x) (.or (Rest (.app2 R) (.app1 β) x) (ex fun u => QF.and (Pr K u) (.app2 R u x)))))))) :=
    QThm.mp (q10_1 (fun t => iff (QF.or (Rest (.app2 R) (.app1 β) t) (ex fun u => QF.and (Pr K u) (.app2 R u t))) (.app1 q t)) x) (QThm.mp (product_in K q x) (QThm.mp (member_if (.app2 R) (.app1 β) K q) (QThm.mp (in_domain hS R β K) (QThm.mp (product_rest (.app2 R) (.app1 β) K) (QThm.mp (q10_11_21 fun u => q10_11_21 fun t => closed_product (.app2 R) (.app1 β) K u t)
      (QThm.mp (next_closed (.app2 R) (.app1 β) (Pr K) (.app1 q)) (QThm.mp (o θ ι q) (byLogic% 8000))))))))
  have d (θ ι : V C) := QThm.mp (given% hS kC fun t => QF.or (QF.and (.app1 β t) (.neg (ex fun u => .app2 R u t))) (.app1 ι t)) (ex_then (c θ ι))
  have e (θ : V C) := QThm.mp (given% hS kC fun t => ex fun u => QF.and (.app1 θ u) (.app2 R u t)) (ex_then (d θ))
  QThm.mp (ex_then e) (byLogic% 1500)
end
open AnyKind (EqI)
abbrev cls2 {V : Ty → Type} (κ : V (Arg.cls (.cls (.ind .ind))).ty) (γ : V C) : QF V := Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) γ)
/-- ✱73·811 -/
theorem pred_73_811 : pmHolds% q73_811 := fun {V S} hS R β κ =>
  have g := with_product (S := S) (cls2 κ) (fun p t => QF.and (p t) (.neg (Rest (.app2 R) (.app1 β) t))) (fun θ => given% hS kC fun t => QF.and (.app1 θ t) (.neg (QF.and (.app1 β t) (.neg (ex fun u => .app2 R u t))))) (fun θ E => open% byGuided% 1500)
  have h (z : V .ind) (X : QF V) : QThm S (imp (HpC (.app2 R) (.app1 β) (cls2 κ)) (imp (QF.and X (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u z)))
      (QF.and (ex fun φ : V C => .all fun t => iff (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) t)) (.neg (Rest (.app2 R) (.app1 β) t))) (.app1 φ t)) (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) z)) (.neg (Rest (.app2 R) (.app1 β) z)))))) :=
    have o (u : V .ind) : QThm S (imp (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u z)) (imp (HpC (.app2 R) (.app1 β) (cls2 κ)) (QF.and (ex fun φ : V C => .all fun t => iff (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) t)) (.neg (Rest (.app2 R) (.app1 β) t))) (.app1 φ t)) (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) z)) (.neg (Rest (.app2 R) (.app1 β) z)))))) :=
      QThm.mp (q10_24 (fun u => .app2 R u z) u) (QThm.mp g (QThm.mp (closed_product (.app2 R) (.app1 β) (cls2 κ) u z) (byLogic% 6000)))
    QThm.mp (ex_then o) (byLogic% 1500)
  reads% hS (q10_11_21 fun z => h z (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)))
/-- ✱73·821 -/
theorem pred_73_821 : pmHolds% q73_821 := fun {V S} hS R β κ x =>
  have g := with_product (S := S) (cls2 κ) (fun p t => ex fun u => QF.and (p u) (.app2 R u t)) (fun θ => given% hS kC fun t => ex fun u => QF.and (.app1 θ u) (.app2 R u t)) (fun θ E => open% byGuided% 1500)
  have e : QThm S (imp (ex fun u => QF.and (Pr (cls2 κ) u) (.app2 R u x)) (imp (PrG (cls2 κ)) (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u x)))) := ex_then fun u => QThm.mp (q10_24 (fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u x)) u) (byLogic% 1500)
  have h (X : QF V) : QThm S (imp (QF.and (HpC (.app2 R) (.app1 β) (cls2 κ)) (QF.and X (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) x)) (.neg (Rest (.app2 R) (.app1 β) x)))))
      (QF.and (ex fun φ : V C => .all fun t => iff (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u t)) (.app1 φ t)) (ex fun u => QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) u)) (.app2 R u x)))) :=
    QThm.mp g (QThm.mp e (QThm.mp (product_next hS R β (cls2 κ) x) (byLogic% 6000)))
  reads% hS (h (ex fun φ : V C => .all fun t => iff (QF.and (QF.and (PrG (cls2 κ)) (Pr (cls2 κ) t)) (.neg (Rest (.app2 R) (.app1 β) t))) (.app1 φ t)))
end PM.WithoutRed

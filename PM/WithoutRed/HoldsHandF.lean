import PM.WithoutRed.HoldsHandC
import PM.WithoutRed.HoldsHandD
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
open AnyKind (Idn EqI IdG)
/-!
  ✱73·72 and ✱73·63. For the first: w correlates α ∪ ι‘x with β ∪ ι‘y. Then α and β are correlated by the relation of a in α to b in β that holds where awb, or where awy and xwb.
-/
/-- the new correlator -/
abbrev Moved (w : V .ind → V .ind → QF V) (α β : V .ind → QF V) (x y a b : V .ind) : QF V := QF.and (QF.and (α a) (β b)) (.or (w a b) (QF.and (w a y) (w x b)))
theorem moved_one {H : QF V} {w E : V .ind → V .ind → QF V} {α β : V .ind → QF V} {x y : V .ind} (O : ∀ b a a', QThm S (imp H (imp (w a b) (imp (w a' b) (E a a'))))) (c : ∀ u v, QThm S (imp H (imp (E u v) (imp (α u) (α v))))) (n : QThm S (imp H (.neg (α x)))) (b a a' : V .ind) :
    QThm S (imp H (imp (Moved w α β x y a b) (imp (Moved w α β x y a' b) (E a a')))) :=
  QThm.mp (O b a a') (QThm.mp (O b a x) (QThm.mp (O b a' x) (QThm.mp (O y a a') (QThm.mp (c a x) (QThm.mp (c a' x) (QThm.mp n (open% byLogic% 20000)))))))
theorem moved_domain {H : QF V} {w E : V .ind → V .ind → QF V} {α β : V .ind → QF V} {x y a : V .ind} (B : ∀ u b, QThm S (imp H (imp (w u b) (.or (β b) (E b y))))) (C : ∀ u b, QThm S (imp H (imp (E b y) (imp (w u b) (w u y))))) (X : ∀ b, QThm S (imp H (imp (E b y) (ex fun c => w x c))))
    (q : QThm S (imp H (imp (w a y) (imp (w x y) (imp (α a) (α x)))))) (n : QThm S (imp H (.neg (α x)))) (D : QThm S (imp H (imp (α a) (ex fun b => w a b)))) : QThm S (imp H (iff (α a) (ex fun b => Moved w α β x y a b))) :=
  have s2 (c : V .ind) : QThm S (imp (w x c) (imp H (imp (w a y) (imp (α a) (ex fun b => Moved w α β x y a b))))) := QThm.mp (B x c) (QThm.mp (C x c) (QThm.mp q (QThm.mp n (QThm.mp (q10_24 (fun b => Moved w α β x y a b) c) (open% byLogic% 20000)))))
  have s1 (b : V .ind) : QThm S (imp (w a b) (imp H (imp (α a) (ex fun b => Moved w α β x y a b)))) := QThm.mp (B a b) (QThm.mp (C a b) (QThm.mp (X b) (QThm.mp (ex_then s2) (QThm.mp (q10_24 (fun b => Moved w α β x y a b) b) (open% byLogic% 20000)))))
  have r : QThm S (imp (ex fun b => Moved w α β x y a b) (α a)) := ex_then fun b => open% byLogic% 500
  QThm.mp (ex_then s1) (QThm.mp r (QThm.mp D (byLogic% 5000)))
theorem corr_same (m w : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QThm S (imp (.all fun a => .all fun b => iff (m a b) (w a b)) (imp (Corr m α β) (Corr w α β))) :=
  have o (m w E : V .ind → V .ind → QF V) : QThm S (imp (.all fun a => .all fun b => iff (m a b) (w a b)) (imp (OneManyE m E) (OneManyE w E))) := open% byGuided% 1500
  have d (m w : V .ind → V .ind → QF V) (α : V .ind → QF V) : QThm S (imp (.all fun a => .all fun b => iff (m a b) (w a b)) (imp (.all fun a => iff (α a) (ex fun b => m a b)) (.all fun a => iff (α a) (ex fun b => w a b)))) := byGuided% 1500
  have t : QThm S (imp (.all fun a => .all fun b => iff (m a b) (w a b)) (.all fun b => .all fun a => iff (m a b) (w a b))) := byGuided% 300
  QThm.mp t (QThm.mp (o m w EqI) (QThm.mp (o (fun y x => m x y) (fun y x => w x y) EqI) (QThm.mp (d m w α) (QThm.mp (d (fun y x => m x y) (fun y x => w x y) β) (open% byLogic% 9000)))))
theorem one_many_of {H : QF V} {w E : V .ind → V .ind → QF V} (h : ∀ b a a', QThm S (imp H (imp (w a b) (imp (w a' b) (E a a'))))) : QThm S (imp H (OneManyE w E)) :=
  q10_11_21 fun b => QThm.mp (q10_11_21 fun a => q10_11_21 fun a' => h b a a') (byLogic% 500)
theorem of_one_many (w E : V .ind → V .ind → QF V) (b a a' : V .ind) : QThm S (imp (OneManyE w E) (imp (w a b) (imp (w a' b) (E a a')))) := open% byGuided% 700
include hS
theorem taken (w : V B) (α β : V C) (x y : V .ind) : QThm S (imp (QF.and (QF.and (Corr (.app2 w) (fun u => .or (.app1 α u) (EqI u x)) (fun u => .or (.app1 β u) (EqI u y))) (.neg (.app1 α x))) (.neg (.app1 β y))) (ex fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β))) :=
  let H : QF V := QF.and (QF.and (Corr (.app2 w) (fun u => .or (.app1 α u) (EqI u x)) (fun u => .or (.app1 β u) (EqI u y))) (.neg (.app1 α x))) (.neg (.app1 β y))
  have nx : QThm S (imp H (.neg (.app1 α x))) := byLogic% 500
  have ny : QThm S (imp H (.neg (.app1 β y))) := byLogic% 500
  have O (b a a' : V .ind) : QThm S (imp H (imp (.app2 w a b) (imp (.app2 w a' b) (EqI a a')))) := QThm.mp (of_one_many (S := S) (.app2 w) EqI b a a') (open% byLogic% 2000)
  have O' (b a a' : V .ind) : QThm S (imp H (imp (.app2 w b a) (imp (.app2 w b a') (EqI a a')))) := QThm.mp (of_one_many (S := S) (fun y x => .app2 w x y) EqI b a a') (open% byLogic% 2000)
  have c (γ : V C) (u v : V .ind) : QThm S (imp H (imp (EqI u v) (imp (.app1 γ u) (.app1 γ v)))) := QThm.mp (QThm.mp (same_member hS γ) (q11_1 (fun u v => imp (EqI u v) (imp (.app1 γ u) (.app1 γ v))) u v)) (byLogic% 500)
  have dA (a : V .ind) : QThm S (imp H (iff (.or (.app1 α a) (EqI a x)) (ex fun b => .app2 w a b))) := QThm.mp (q10_1 (fun a => iff (.or (.app1 α a) (EqI a x)) (ex fun b => .app2 w a b)) a) (open% byLogic% 2000)
  have dB (b : V .ind) : QThm S (imp H (iff (.or (.app1 β b) (EqI b y)) (ex fun a => .app2 w a b))) := QThm.mp (q10_1 (fun b => iff (.or (.app1 β b) (EqI b y)) (ex fun a => .app2 w a b)) b) (open% byLogic% 2000)
  have i2 (x y : V .ind) : QThm S (imp (EqI x y) (Idn x y)) := QL.t3_27 _ _
  have rf (b y x : V .ind) : QThm S (imp (EqI b y) (EqI x x)) := QThm.mp (QThm.mp (QThm.mp AnyKind.eqI_refl (q10_1 (fun x => .all fun y => .all fun z => imp (EqI x y) (EqI z z)) b)) (q10_1 (fun y => .all fun z => imp (EqI b y) (EqI z z)) y)) (q10_1 (fun z => imp (EqI b y) (EqI z z)) x)
  have Cr (u b : V .ind) : QThm S (imp H (imp (EqI b y) (imp (.app2 w u b) (.app2 w u y)))) := QThm.mp (i2 b y) (QThm.mp (QThm.mp (same_at_right hS w y) (q11_1 (fun u c => imp (Idn c y) (iff (.app2 w u c) (.app2 w u y))) u b)) (byLogic% 2000))
  have Cl (u b : V .ind) : QThm S (imp H (imp (EqI b x) (imp (.app2 w b u) (.app2 w x u)))) := QThm.mp (i2 b x) (QThm.mp (QThm.mp (same_at_left hS w x) (q11_1 (fun u c => imp (Idn c x) (iff (.app2 w c u) (.app2 w x u))) u b)) (byLogic% 2000))
  have o1 := moved_one (β := .app1 β) (y := y) O (c α) nx
  have o2 (a b b' : V .ind) : QThm S (imp H (imp (Moved (.app2 w) (.app1 α) (.app1 β) x y a b) (imp (Moved (.app2 w) (.app1 α) (.app1 β) x y a b') (EqI b b')))) := QThm.mp (moved_one (β := .app1 α) (y := x) O' (c β) ny a b b') (open% byLogic% 9000)
  have d1 (a : V .ind) : QThm S (imp H (iff (.app1 α a) (ex fun b => Moved (.app2 w) (.app1 α) (.app1 β) x y a b))) := moved_domain (E := EqI) (fun u b => QThm.mp (q10_24 (fun a => .app2 w a b) u) (QThm.mp (dB b) (open% byLogic% 2500))) Cr (fun b => QThm.mp (rf b y x) (QThm.mp (dA x) (open% byLogic% 2500)))
    (QThm.mp (O y a x) (QThm.mp (c α a x) (open% byLogic% 2500))) nx (QThm.mp (dA a) (open% byLogic% 2500))
  have b2 (u a : V .ind) : QThm S (imp H (imp (.app2 w a u) (.or (.app1 α a) (EqI a x)))) := QThm.mp (q10_24 (fun b => .app2 w a b) u) (QThm.mp (dA a) (byLogic% 2500))
  have x2 (b : V .ind) : QThm S (imp H (imp (EqI b x) (ex fun c => .app2 w c y))) := QThm.mp (rf b x y) (QThm.mp (dB y) (byLogic% 2500))
  have q2 (b : V .ind) : QThm S (imp H (imp (.app2 w x b) (imp (.app2 w x y) (imp (.app1 β b) (.app1 β y))))) := QThm.mp (O' x b y) (QThm.mp (c β b y) (byLogic% 2500))
  have e2 (b : V .ind) : QThm S (imp H (imp (.app1 β b) (ex fun a => .app2 w a b))) := QThm.mp (dB b) (byLogic% 2500)
  have d2' (b : V .ind) := moved_domain (H := H) (α := .app1 β) (β := .app1 α) (a := b) (x := y) (y := x) (E := EqI) (w := fun y x => .app2 w x y) b2 Cl x2 (q2 b) ny (e2 b)
  have d2 (b : V .ind) : QThm S (imp H (iff (.app1 β b) (ex fun a => Moved (.app2 w) (.app1 α) (.app1 β) x y a b))) :=
    have s (F G : V .ind → QF V) (h : ∀ a, QThm S (iff (F a) (G a))) : QThm S (iff (ex F) (ex G)) := QThm.mp (q10_11 h) (byGuided% 500)
    QThm.mp (s (fun a => Moved (fun y x => .app2 w x y) (.app1 β) (.app1 α) y x b a) (fun a => Moved (.app2 w) (.app1 α) (.app1 β) x y a b) fun a => open% byLogic% 5000) (QThm.mp (d2' b) (open% byLogic% 2500))
  have all : QThm S (imp H (Corr (fun a b => Moved (.app2 w) (.app1 α) (.app1 β) x y a b) (.app1 α) (.app1 β))) :=
    QThm.mp (one_many_of o1) (QThm.mp (one_many_of (w := fun b a => Moved (.app2 w) (.app1 α) (.app1 β) x y a b) o2) (QThm.mp (q10_11_21 d1) (QThm.mp (q10_11_21 d2) (open% byLogic% 5000))))
  have g := given% hS kB fun a b => QF.and (QF.and (.app1 α a) (.app1 β b)) (.or (.app2 w a b) (QF.and (.app2 w a y) (.app2 w x b)))
  QThm.mp g (ex_then fun z => QThm.mp (q10_24 (fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β)) z) (QThm.mp (corr_same (S := S) (fun a b => Moved (.app2 w) (.app1 α) (.app1 β) x y a b) (.app2 z) (.app1 α) (.app1 β)) (QThm.mp all (byLogic% 2500))))
end
/-- ✱73·72 -/
theorem pred_73_72 : pmHolds% q73_72 := fun {V S} hS α β x y =>
  have e : QThm S (imp (ex fun w : V B => Corr (.app2 w) (fun u => .or (.app1 α u) (AnyKind.EqI u x)) (fun u => .or (.app1 β u) (AnyKind.EqI u y))) (imp (QF.and (.neg (.app1 α x)) (.neg (.app1 β y))) (ex fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β)))) := ex_then fun w => QThm.mp (taken hS w α β x y) (byLogic% 1500)
  have j (H X Y N M : QF V) : QThm S (imp (imp X (imp (QF.and N M) Y)) (imp (QF.and (QF.and (QF.and H X) N) M) (QF.and H Y))) := byLogic% 2000
  have h := QThm.mp e (j SmGiven _ _ _ _)
  reads% hS h
end PM.WithoutRed

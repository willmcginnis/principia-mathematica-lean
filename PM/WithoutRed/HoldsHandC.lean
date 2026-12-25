import PM.WithoutRed.HoldsHand
import PM.Star73
/-!
  ✱73·701·71, in the same way: the sum of two correlators whose domains, and whose converse domains, have no common member.
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
open AnyKind (Idn EqI IdG)
/-- w is a one-one relation whose domain is A and whose converse domain is B -/
abbrev Corr (w : V .ind → V .ind → QF V) (A B : V .ind → QF V) : QF V := QF.and (QF.and (QF.and (.all fun y => imp (ex fun x => w x y) (.all fun x => .all fun x' => imp (w x y) (imp (w x' y) (EqI x x')))) (.all fun x => imp (ex fun y => w x y) (.all fun y => .all fun y' => imp (w x y) (imp (w x y') (EqI y y')))))
  (.all fun x => iff (A x) (ex fun y => w x y))) (.all fun y => iff (B y) (ex fun x => w x y))
abbrev OneManyE (w E : V .ind → V .ind → QF V) : QF V := .all fun y => imp (ex fun x => w x y) (.all fun x => .all fun x' => imp (w x y) (imp (w x' y) (E x x')))
/-- The sum of two one-many relations with no common relatum is one-many. -/
theorem sum_one_many (z z' w E : V .ind → V .ind → QF V) (B D : V .ind → QF V) : QThm S (imp (.all fun x => .all fun y => iff (.or (z x y) (z' x y)) (w x y)) (imp (.all fun y => .neg (QF.and (B y) (D y))) (imp (.all fun y => iff (B y) (ex fun x => z x y)) (imp (.all fun y => iff (D y) (ex fun x => z' x y))
    (imp (OneManyE z E) (imp (OneManyE z' E) (OneManyE w E))))))) :=
  have p (y : V .ind) : QThm S (imp (.all fun x => iff (.or (z x y) (z' x y)) (w x y)) (imp (.neg (QF.and (B y) (D y))) (imp (iff (B y) (ex fun x => z x y)) (imp (iff (D y) (ex fun x => z' x y))
    (imp (imp (ex fun x => z x y) (.all fun x => .all fun x' => imp (z x y) (imp (z x' y) (E x x')))) (imp (imp (ex fun x => z' x y) (.all fun x => .all fun x' => imp (z' x y) (imp (z' x' y) (E x x')))) (imp (ex fun x => w x y) (.all fun x => .all fun x' => imp (w x y) (imp (w x' y) (E x x')))))))))) := byGuided% 2500
  have j (A1 A2 A3 A4 A5 A6 A7 : V .ind → QF V) : QThm S (imp (.all fun y => imp (A1 y) (imp (A2 y) (imp (A3 y) (imp (A4 y) (imp (A5 y) (imp (A6 y) (A7 y))))))) (imp (.all A1) (imp (.all A2) (imp (.all A3) (imp (.all A4) (imp (.all A5) (imp (.all A6) (.all A7)))))))) := byGuided% 900
  have s : QThm S (imp (.all fun x => .all fun y => iff (.or (z x y) (z' x y)) (w x y)) (.all fun y => .all fun x => iff (.or (z x y) (z' x y)) (w x y))) := byGuided% 300
  chain2 s (QThm.mp (q10_11 p) (j _ _ _ _ _ _ _))
theorem sum_domain (z z' w : V .ind → V .ind → QF V) (A C : V .ind → QF V) : QThm S (imp (.all fun x => .all fun y => iff (.or (z x y) (z' x y)) (w x y)) (imp (.all fun x => iff (A x) (ex fun y => z x y)) (imp (.all fun x => iff (C x) (ex fun y => z' x y)) (.all fun x => iff (.or (A x) (C x)) (ex fun y => w x y))))) := byGuided% 1500
theorem sum_corr (z z' w : V .ind → V .ind → QF V) (A B C D : V .ind → QF V) : QThm S (imp (.all fun x => .all fun y => iff (.or (z x y) (z' x y)) (w x y)) (imp (.all fun y => .neg (QF.and (A y) (C y))) (imp (.all fun y => .neg (QF.and (B y) (D y))) (imp (Corr z A B) (imp (Corr z' C D) (Corr w (fun x => .or (A x) (C x)) (fun y => .or (B y) (D y)))))))) :=
  have s : QThm S (imp (.all fun x => .all fun y => iff (.or (z x y) (z' x y)) (w x y)) (.all fun y => .all fun x => iff (.or (z x y) (z' x y)) (w x y))) := byGuided% 300
  QThm.mp s (QThm.mp (sum_one_many (S := S) z z' w EqI B D) (QThm.mp (sum_one_many (S := S) (fun y x => z x y) (fun y x => z' x y) (fun y x => w x y) EqI A C) (QThm.mp (sum_domain (S := S) z z' w A C) (QThm.mp (sum_domain (S := S) (fun y x => z x y) (fun y x => z' x y) (fun y x => w x y) B D) (open% byLogic% 6000)))))
theorem ex_two {α β γ : Ty} (X : V α → QF V) (Y : V β → QF V) (W : V α → V β → V γ → QF V) (G : V γ → QF V) (P : QF V) (h : ∀ z z' w, QThm S (imp (W z z' w) (imp P (imp (X z) (imp (Y z') (G w)))))) (g : ∀ z z', QThm S (ex (W z z'))) : QThm S (imp P (imp (QF.and (ex X) (ex Y)) (ex G))) :=
  have o (z : V α) (z' : V β) : QThm S (imp (Y z') (imp (X z) (imp P (ex G)))) := QThm.mp (g z z') (ex_then fun w => QThm.mp (q10_24 G w) (QThm.mp (h z z' w) (byLogic% 1500)))
  have i (z : V α) : QThm S (imp (X z) (imp (ex Y) (imp P (ex G)))) := QThm.mp (ex_then (o z)) (byLogic% 500)
  QThm.mp (ex_then i) (byLogic% 1000)
include hS
/-- ✱73·71 as it reads, but for "sm" being given -/
theorem similar_sums (α β γ δ : V C) : QThm S (imp (QF.and (.all fun x => .neg (QF.and (.app1 α x) (.app1 γ x))) (.all fun x => .neg (QF.and (.app1 β x) (.app1 δ x)))) (imp (QF.and (ex fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β)) (ex fun z : V B => Corr (.app2 z) (.app1 γ) (.app1 δ)))
    (ex fun z : V B => Corr (.app2 z) (fun x => .or (.app1 α x) (.app1 γ x)) (fun x => .or (.app1 β x) (.app1 δ x))))) :=
  ex_two _ _ (fun z z' w : V B => .all fun x => .all fun y => iff (.or (.app2 z x y) (.app2 z' x y)) (.app2 w x y)) _ _ (fun z z' w => QThm.mp (sum_corr (S := S) (.app2 z) (.app2 z') (.app2 w) (.app1 α) (.app1 β) (.app1 γ) (.app1 δ)) (byLogic% 2000)) (fun z z' => given% hS kB fun x y => .or (.app2 z x y) (.app2 z' x y))
end
/-- "sm", a relation of classes, is given -/
abbrev SmGiven {V : Ty → Type} : QF V := ex fun g : V (Arg.rel (.cls (.ind .ind)) (.cls (.ind .ind))).ty => .all fun θ : V C => .all fun η : V C => iff (ex fun z : V B => Corr (.app2 z) (.app1 θ) (.app1 η)) (Arg.app (.rel (.cls (.ind .ind)) (.cls (.ind .ind))) g (Arg.app (.cls (.ind .ind)) θ) (Arg.app (.cls (.ind .ind)) η))
/-- ✱73·71 -/
theorem pred_73_71 : pmHolds% q73_71 := fun {V S} hS α γ β δ =>
  have j (H X Y Z N M : QF V) : QThm S (imp (imp (QF.and N M) (imp (QF.and X Y) Z)) (imp (QF.and (QF.and (QF.and (QF.and H X) (QF.and H Y)) N) M) (QF.and H Z))) := byLogic% 3000
  have h := QThm.mp (similar_sums hS α β γ δ) (j SmGiven _ _ _ _ _)
  reads% hS h
/-- ✱73·701 -/
theorem pred_73_701 : pmHolds% q73_701 := fun {V S} hS R T' α γ β δ =>
  have j (X Y Z N M : QF V) : QThm S (imp (imp N (imp M (imp X (imp Y Z)))) (imp (QF.and (QF.and (QF.and X Y) N) M) Z)) := byLogic% 3000
  have h := QThm.mp (QThm.mp (q11_11 fun x y => iff_refl' _) (sum_corr (S := S) (.app2 R) (.app2 T') (fun x y => .or (.app2 R x y) (.app2 T' x y)) (.app1 α) (.app1 β) (.app1 γ) (.app1 δ))) (j _ _ _ _ _)
  reads% hS h
end PM.WithoutRed

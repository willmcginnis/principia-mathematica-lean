import PM.WithoutRed.HoldsHand
/-!
  ✱71·352·6 and ✱72·8·81·16·161·162·163·121·242, in the same way.
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
open AnyKind (Idn EqI IdG)
/-- r u if, and only if, u = v -/
abbrev Just (r : V .ind → QF V) (I : V .ind → V .ind → QF V) (v : V .ind) : QF V := .all fun u => iff (r u) (I u v)
theorem one_value (r t : V .ind → QF V) (I : V .ind → V .ind → QF V) : QThm S (imp (.all fun v => imp (r v) (Just r I v)) (iff (imp (.or (ex fun x => r x) (ex fun x => t x)) (ex fun z => QF.and (Just r I z) (Just t I z))) (.all fun x => iff (r x) (t x)))) := open% byGuided% 2500
theorem columns {H : QF V} {A : V .ind → QF V} {r t : V .ind → V .ind → QF V} (h : ∀ y, QThm S (imp H (iff (A y) (.all fun x => iff (r x y) (t x y))))) : QThm S (imp H (iff (.all A) (.all fun x => .all fun y => iff (r x y) (t x y)))) :=
  QThm.mp (q10_11 h) (byGuided% 1500)
theorem rows {H : QF V} {A : V .ind → QF V} {r t : V .ind → V .ind → QF V} (h : ∀ x, QThm S (imp H (iff (A x) (.all fun y => iff (r x y) (t x y))))) : QThm S (imp H (iff (.all fun x => .all fun y => iff (r x y) (t x y)) (.all A))) :=
  QThm.mp (q10_11 h) (byGuided% 1500)
theorem thread (A B C D : QF V) : QThm S (imp (imp B (imp C D)) (imp (imp A B) (imp C (imp A D)))) := byLogic% 1000
theorem both_of {A B D : QF V} (h : QThm S (imp A B)) (k : QThm S (imp A D)) : QThm S (imp A (QF.and B D)) := QThm.mp k (QThm.mp h (byLogic% 1000))
theorem pull {τ : Ty} (H L : QF V) (F : V τ → QF V) : QThm S (imp (.all fun z => imp H (imp L (F z))) (imp H (imp L (.all F)))) := byGuided% 500
/-- the class of what has the property E, where everything has it -/
theorem all_have {τ σ : Ty} (E W : V τ → QF V) (a : V σ → V τ → QF V) (w : ∀ γ, QThm S (W γ)) (e : ∀ γ, QThm S (E γ)) : QThm S (imp (ex fun z => .all fun γ => iff (W γ) (a z γ)) (ex fun z => .all fun γ => iff (E γ) (a z γ))) :=
  QThm.mp (q10_11 w) (QThm.mp (q10_11 e) (byGuided% 900))
theorem lift_given {τ σ : Ty} (J : QF V) (A B : V τ → QF V) (a : V σ → V τ → QF V) (h : ∀ κ t, QThm S (imp J (imp (iff (A t) (a κ t)) (iff (B t) (a κ t))))) : QThm S (imp (ex fun κ => .all fun t => iff (A t) (a κ t)) (imp J (ex fun κ => .all fun t => iff (B t) (a κ t)))) :=
  QThm.mp (q10_11 fun κ => q10_11 (h κ)) (byGuided% 900)
theorem turned1 (P : V .ind → QF V) : QThm S (imp (ex fun z : V C => .all fun x => iff (.app1 z x) (P x)) (ex fun z : V C => .all fun x => iff (P x) (.app1 z x))) := byGuided% 500
theorem turned2 (P : V .ind → V .ind → QF V) : QThm S (imp (ex fun z : V B => .all fun x => .all fun y => iff (.app2 z x y) (P x y)) (ex fun z : V B => .all fun x => .all fun y => iff (P x y) (.app2 z x y))) := byGuided% 500
/-- α is the product, and the sum, of the class whose one member is α -/
theorem unit_product (α : V C) (a : V (Arg.cls (.cls (.ind .ind))).ty → V C → QF V) : QThm S (imp (ex fun κ => .all fun γ => iff (.all fun x => iff (.app1 γ x) (.app1 α x)) (a κ γ)) (ex fun κ => .all fun x => iff (.app1 α x) (.all fun γ => imp (a κ γ) (.app1 γ x)))) := byGuided% 1500
theorem unit_sum (α : V C) (a : V (Arg.cls (.cls (.ind .ind))).ty → V C → QF V) : QThm S (imp (ex fun κ => .all fun γ => iff (.all fun x => iff (.app1 γ x) (.app1 α x)) (a κ γ)) (ex fun κ => .all fun x => iff (.app1 α x) (ex fun γ => QF.and (a κ γ) (.app1 γ x)))) := byGuided% 1500
theorem unit_product2 (R : V B) (a : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty → V B → QF V) : QThm S (imp (ex fun κ => .all fun γ => iff (.all fun x => .all fun y => iff (.app2 γ x y) (.app2 R x y)) (a κ γ)) (ex fun κ => .all fun x => .all fun y => iff (.app2 R x y) (.all fun γ => imp (a κ γ) (.app2 γ x y)))) := byGuided% 1500
theorem unit_sum2 (R : V B) (a : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty → V B → QF V) : QThm S (imp (ex fun κ => .all fun γ => iff (.all fun x => .all fun y => iff (.app2 γ x y) (.app2 R x y)) (a κ γ)) (ex fun κ => .all fun x => .all fun y => iff (.app2 R x y) (ex fun γ => QF.and (a κ γ) (.app2 γ x y)))) := byGuided% 1500
/-- two relations with the same class of referents for every argument are the same -/
theorem same_columns (r s : V .ind → V .ind → QF V) (h : ∀ w, QThm S (ex fun γ : V C => .all fun u => iff (r u w) (.app1 γ u))) :
    QThm S (iff (.all fun γ : V C => .all fun w => iff (.all fun u => iff (.app1 γ u) (r u w)) (.all fun u => iff (.app1 γ u) (s u w))) (.all fun u => .all fun w => iff (s u w) (r u w))) := QThm.mp (q10_11 h) (byGuided% 2500)
theorem same_rows' (r s : V .ind → V .ind → QF V) (h : ∀ w, QThm S (ex fun γ : V C => .all fun u => iff (r w u) (.app1 γ u))) :
    QThm S (iff (.all fun γ : V C => .all fun w => iff (.all fun u => iff (.app1 γ u) (r w u)) (.all fun u => iff (.app1 γ u) (s w u))) (.all fun u => .all fun w => iff (s u w) (r u w))) := QThm.mp (q10_11 h) (byGuided% 2500)
/-- couples x ↓ a and x ↓ b with the same relata are the same -/
theorem same_couples (r y E : V .ind → V .ind → QF V) (x a b : V .ind) : QThm S (imp (.all fun u => .all fun v => iff (r u v) (QF.and (E u x) (E v a))) (imp (.all fun u => .all fun v => iff (y u v) (QF.and (E u x) (E v b))) (imp (.all fun v => iff (ex fun u => y u v) (ex fun u => r u v)) (.all fun u => .all fun v => iff (r u v) (y u v))))) := byGuided% 2500
theorem same_couples' (r y E : V .ind → V .ind → QF V) (x a b : V .ind) : QThm S (imp (.all fun u => .all fun v => iff (r u v) (QF.and (E u a) (E v x))) (imp (.all fun u => .all fun v => iff (y u v) (QF.and (E u b) (E v x))) (imp (.all fun u => iff (ex fun v => y u v) (ex fun v => r u v)) (.all fun u => .all fun v => iff (r u v) (y u v))))) := byGuided% 2500
theorem ex_ex {α β : Ty} {X : V α → QF V} {Y : V β → QF V} {G : QF V} (h : ∀ a b, QThm S (imp (X a) (imp (Y b) G))) : QThm S (imp (ex X) (imp (ex Y) G)) :=
  ex_then fun a => QThm.mp (ex_then fun b => QThm.mp (h a b) (byLogic% 300 : QThm S (imp (imp (X a) (imp (Y b) G)) (imp (Y b) (imp (X a) G))))) (byLogic% 300)
/-- the two halves of ✱72·8 and ✱72·81: d R is the class of relata, or of referents, of R; l says that R is a λ; o that two of the λ with the same d are the same -/
theorem limited_one_one {τ : Ty} (d : V B → V .ind → QF V) (l : V B → QF V) (κ' : V τ → V C → QF V) (g : ∀ R, QThm S (ex fun θ : V C => .all fun v => iff (d R v) (.app1 θ v))) {H : QF V}
    (o : ∀ R y, QThm S (imp H (imp (QF.and (l R) (l y)) (imp (.all fun v => iff (d y v) (d R v)) (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v))))))
    (c : ∀ R y, QThm S (imp (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v)) (QF.and (imp (l y) (l R)) (.all fun v => iff (d y v) (d R v))))) :
    QThm S (imp H (QF.and (.all fun κ : V τ => imp (ex fun R => QF.and (l R) (.all fun γ : V C => iff (κ' κ γ) (QF.and (.all fun v => iff (.app1 γ v) (d R v)) (l R)))) (ex fun θ : V C => .all fun γ : V C => iff (κ' κ γ) (.all fun v => iff (.app1 γ v) (.app1 θ v))))
      (.all fun y : V B => imp (l y) (ex fun z : V B => .all fun R : V B => iff (QF.and (.all fun v => iff (d y v) (d R v)) (l R)) (.all fun u => .all fun v => iff (.app2 R u v) (.app2 z u v)))))) :=
  have p (κ : V τ) (R : V B) (θ : V C) : QThm S (imp (.all fun v => iff (d R v) (.app1 θ v)) (imp (QF.and (l R) (.all fun γ : V C => iff (κ' κ γ) (QF.and (.all fun v => iff (.app1 γ v) (d R v)) (l R)))) (.all fun γ : V C => iff (κ' κ γ) (.all fun v => iff (.app1 γ v) (.app1 θ v))))) := byGuided% 1500
  have a (κ : V τ) : QThm S (imp (ex fun R => QF.and (l R) (.all fun γ : V C => iff (κ' κ γ) (QF.and (.all fun v => iff (.app1 γ v) (d R v)) (l R)))) (ex fun θ : V C => .all fun γ : V C => iff (κ' κ γ) (.all fun v => iff (.app1 γ v) (.app1 θ v)))) :=
    ex_then fun R => QThm.mp (g R) (ex_then fun θ => QThm.mp (q10_24 (fun θ : V C => .all fun γ : V C => iff (κ' κ γ) (.all fun v => iff (.app1 γ v) (.app1 θ v))) θ) (QThm.mp (p κ R θ) (byLogic% 1500)))
  have b (y R : V B) : QThm S (imp H (imp (l y) (iff (QF.and (.all fun v => iff (d y v) (d R v)) (l R)) (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v))))) := QThm.mp (o R y) (QThm.mp (c R y) (byLogic% 3000))
  have e (y : V B) : QThm S (imp H (imp (l y) (ex fun z : V B => .all fun R : V B => iff (QF.and (.all fun v => iff (d y v) (d R v)) (l R)) (.all fun u => .all fun v => iff (.app2 R u v) (.app2 z u v))))) :=
    QThm.mp (q10_24 (fun z : V B => .all fun R : V B => iff (QF.and (.all fun v => iff (d y v) (d R v)) (l R)) (.all fun u => .all fun v => iff (.app2 R u v) (.app2 z u v))) y) (QThm.mp (QThm.mp (q10_11 (b y)) (pull (S := S) H (l y) _)) (byLogic% 1500))
  QThm.mp (q10_11 a) (QThm.mp (q10_11_21 e) (byLogic% 1000))
theorem back_again (t φ : V .ind → QF V) (r I : V .ind → V .ind → QF V) (z : V .ind) : QThm S (imp (.all fun c => I c c) (imp (.all fun y => imp (t y) (.all fun u => iff (ex fun c => QF.and (.all fun d => iff (t d) (I d c)) (r u c)) (I u z))) (imp (.all fun b => imp (I z b) (iff (φ b) (φ z)))
    (iff (ex fun b => QF.and (.all fun u => iff (ex fun c => QF.and (.all fun d => iff (t d) (I d c)) (r u c)) (I u b)) (φ b)) (QF.and (ex fun y => t y) (φ z)))))) := byGuided% 4000
include hS
theorem only_col (R : V B) (y v : V .ind) : QThm S (imp (OneMany (.app2 R)) (imp (.app2 R v y) (Only (fun u => .app2 R u y) Idn v))) := the_only hS R v y
theorem only_row (R : V B) (x v : V .ind) : QThm S (imp (OneMany fun y x => .app2 R x y) (imp (.app2 R x v) (Only (fun u => .app2 R x u) Idn v))) := the_only' hS R x v
/-- ✱71·6 at x and y; K says that the class of the couples is given -/
theorem couple_of (R : V B) (K : QF V) (k : QThm S (imp (IdG V) K)) (x y : V .ind) : QThm S (imp (OneMany (.app2 R)) (iff (.app2 R x y) (ex fun y1 => ex fun x1 => QF.and (QF.and (QF.and (.all fun u => iff (.app2 R u y1) (Idn u x1)) (ex fun u => .app2 R u y1)) K) (QF.and (EqI x x1) (EqI y y1))))) :=
  have i1 : QThm S (imp (EqI x x) (IdG V)) := QL.t3_26 _ _
  have i2 (x y : V .ind) : QThm S (imp (EqI x y) (Idn x y)) := QL.t3_27 _ _
  have e (y1 x1 : V .ind) := chain2 (q10_24 (fun x1 => QF.and (QF.and (QF.and (.all fun u => iff (.app2 R u y1) (Idn u x1)) (ex fun u => .app2 R u y1)) K) (QF.and (EqI x x1) (EqI y y1))) x1)
    (q10_24 (fun y1 => ex fun x1 => QF.and (QF.and (QF.and (.all fun u => iff (.app2 R u y1) (Idn u x1)) (ex fun u => .app2 R u y1)) K) (QF.and (EqI x x1) (EqI y y1))) y1)
  have ey : QThm S (imp (EqI x x) (EqI y y)) := QThm.mp (QThm.mp (QThm.mp AnyKind.eqI_refl (q10_1 (fun x => .all fun y => .all fun z => imp (EqI x y) (EqI z z)) x)) (q10_1 (fun y => .all fun z => imp (EqI x y) (EqI z z)) x)) (q10_1 (fun z => imp (EqI x x) (EqI z z)) y)
  have ex' : QThm S (imp (OneMany (.app2 R)) (imp (.app2 R x y) (EqI x x))) := open% byGuided% 700
  have f : QThm S (imp (.app2 R x y) (ex fun u => .app2 R u y)) := q10_24 (fun u => .app2 R u y) x
  have g : QThm S (imp (OneMany (.app2 R)) (imp (.app2 R x y) (ex fun y1 => ex fun x1 => QF.and (QF.and (QF.and (.all fun u => iff (.app2 R u y1) (Idn u x1)) (ex fun u => .app2 R u y1)) K) (QF.and (EqI x x1) (EqI y y1))))) :=
    QThm.mp k (QThm.mp (e y x) (QThm.mp f (QThm.mp ey (QThm.mp i1 (QThm.mp ex' (QThm.mp (the_only hS R x y) (open% byLogic% 4000)))))))
  have b (y1 x1 : V .ind) : QThm S (imp (QF.and (QF.and (QF.and (.all fun u => iff (.app2 R u y1) (Idn u x1)) (ex fun u => .app2 R u y1)) K) (QF.and (EqI x x1) (EqI y y1))) (.app2 R x y)) :=
    have c : QThm S (imp (Idn y y1) (iff (.app2 R x y) (.app2 R x y1))) := QThm.mp (same_at_right hS R y1) (q11_1 (fun u c => imp (Idn c y1) (iff (.app2 R u c) (.app2 R u y1))) x y)
    QThm.mp c (QThm.mp (i2 x x1) (QThm.mp (i2 y y1) (QThm.mp (q10_1 (fun u => iff (.app2 R u y1) (Idn u x1)) x) (open% byLogic% 4000))))
  QThm.mp g (QThm.mp (ex_then fun y1 => ex_then fun x1 => b y1 x1) (byLogic% 1500))
theorem member_same (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (R y : V B) : QThm S (imp (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v)) (imp (Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) lam (Arg.app (.rel (.ind .ind) (.ind .ind)) y)) (Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) lam (Arg.app (.rel (.ind .ind) (.ind .ind)) R)))) := byForms% hS 9 [] 500
/-- ✱72·24 in one direction, for the values of φ -/
theorem back_to (R : V B) (z y : V .ind) : QThm S (imp (QF.and (OneMany (.app2 R)) (OneMany fun y x => .app2 R x y)) (imp (.app2 R z y) (.all fun u => iff (ex fun c => QF.and (.all fun d => iff (.app2 R z d) (Idn d c)) (.app2 R u c)) (Idn u z)))) :=
  QThm.mp (QThm.mp (q10_11 fun c => AnyKind.idn_refl c) (QThm.mp (same_at_right hS R y) (two_steps (S := S) (.app2 R z) (.app2 R) Idn y z))) (QThm.mp (the_only hS R z y) (QThm.mp (the_only' hS R z y) (byLogic% 4000)))
theorem back_to' (R : V B) (w y : V .ind) : QThm S (imp (QF.and (OneMany (.app2 R)) (OneMany fun y x => .app2 R x y)) (imp (.app2 R y w) (.all fun u => iff (ex fun c => QF.and (.all fun d => iff (.app2 R d w) (Idn d c)) (.app2 R c u)) (Idn u w)))) :=
  QThm.mp (QThm.mp (q10_11 fun c => AnyKind.idn_refl c) (QThm.mp (same_at_left hS R y) (two_steps (S := S) (fun d => .app2 R d w) (fun u c => .app2 R c u) Idn y w))) (QThm.mp (the_only hS R y w) (QThm.mp (the_only' hS R y w) (byLogic% 4000)))
end
/-- ✱71·352 -/
theorem pred_71_352 : pmHolds% q71_352 := fun {V S} hS R T =>
  have a := columns fun y => chain2 (q10_11_21 fun v => only_col hS R y v) (one_value (S := S) (fun u => .app2 R u y) (fun u => .app2 T u y) AnyKind.Idn)
  have b := rows fun x => chain2 (q10_11_21 fun v => only_row hS R x v) (one_value (S := S) (fun u => .app2 R x u) (fun u => .app2 T x u) AnyKind.Idn)
  have j (A B C D : QF V) : QThm S (imp (imp A C) (imp (imp B D) (imp (QF.and A B) (QF.and C D)))) := byLogic% 1500
  have h := QThm.mp b (QThm.mp a (j _ _ _ _))
  reads% hS h
/-- ✱71·6 -/
theorem pred_71_6 : pmHolds% q71_6 := fun {V S} hS R =>
  have g := given% hS (.cls (.rel (.ind .ind) (.ind .ind))) fun t : V B => ex fun z => QF.and (ex fun u => .app2 R u z) (ex fun x => QF.and (.all fun u => iff (.app2 R u z) (AnyKind.EqI u x)) (.all fun u => .all fun v => iff (.app2 t u v) (QF.and (AnyKind.EqI u x) (AnyKind.EqI v z))))
  have c (J : QF V) (I : V .ind → V .ind → QF V) (E : V B → V .ind → V .ind → QF V) (t : V B) (d : QF V) : QThm S (imp J (imp (iff (ex fun z => QF.and (ex fun u => .app2 R u z) (ex fun x => QF.and (.all fun u => iff (.app2 R u z) (QF.and J (I u x))) (E t x z))) d)
      (iff (ex fun z => QF.and (ex fun u => .app2 R u z) (ex fun x => QF.and (.all fun u => iff (.app2 R u z) (I u x)) (E t x z))) d))) := byGuided% 2500
  have k := QThm.mp g (lift_given (AnyKind.IdG V) _ _ (fun κ (t : V B) => Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) κ (Arg.app (.rel (.ind .ind) (.ind .ind)) t)) fun κ t => c (AnyKind.IdG V) AnyKind.Idn (fun t x z => .all fun u => .all fun v => iff (.app2 t u v) (QF.and (AnyKind.EqI u x) (AnyKind.EqI v z))) t _)
  reads% hS (q10_11_21 fun x => q10_11_21 fun y => couple_of hS R _ k x y)
/-- ✱72·16 -/
theorem pred_72_16 : pmHolds% q72_16 := fun {V S} hS =>
  have a (α : V C) := QThm.mp (given% hS (.cls (.cls (.ind .ind))) fun γ : V C => .all fun x => iff (.app1 γ x) (.app1 α x)) (unit_product (S := S) α fun κ γ => Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) γ))
  have h := qandI (q10_11 fun y : V (Arg.cls (.cls (.ind .ind))).ty => turned1 (S := S) fun x => .all fun γ : V C => imp (Arg.app (.cls (.cls (.ind .ind))) y (Arg.app (.cls (.ind .ind)) γ)) (.app1 γ x))
    (QThm.mp (given% hS (.cls (.cls (.ind .ind))) fun γ : V C => .all fun x => iff (.app1 γ x) (.app1 γ x)) (all_have _ _ (fun z (γ : V C) => Arg.app (.cls (.cls (.ind .ind))) z (Arg.app (.cls (.ind .ind)) γ)) (fun γ => q10_11 fun x => iff_refl' _) a))
  reads% hS h
/-- ✱72·161 -/
theorem pred_72_161 : pmHolds% q72_161 := fun {V S} hS =>
  have a (α : V C) := QThm.mp (given% hS (.cls (.cls (.ind .ind))) fun γ : V C => .all fun x => iff (.app1 γ x) (.app1 α x)) (unit_sum (S := S) α fun κ γ => Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) γ))
  have h := qandI (q10_11 fun y : V (Arg.cls (.cls (.ind .ind))).ty => turned1 (S := S) fun x => ex fun γ : V C => QF.and (Arg.app (.cls (.cls (.ind .ind))) y (Arg.app (.cls (.ind .ind)) γ)) (.app1 γ x))
    (QThm.mp (given% hS (.cls (.cls (.ind .ind))) fun γ : V C => .all fun x => iff (.app1 γ x) (.app1 γ x)) (all_have _ _ (fun z (γ : V C) => Arg.app (.cls (.cls (.ind .ind))) z (Arg.app (.cls (.ind .ind)) γ)) (fun γ => q10_11 fun x => iff_refl' _) a))
  reads% hS h
/-- ✱72·162 -/
theorem pred_72_162 : pmHolds% q72_162 := fun {V S} hS =>
  have a (R : V B) := QThm.mp (given% hS (.cls (.rel (.ind .ind) (.ind .ind))) fun γ : V B => .all fun x => .all fun y => iff (.app2 γ x y) (.app2 R x y)) (unit_product2 (S := S) R fun κ γ => Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) κ (Arg.app (.rel (.ind .ind) (.ind .ind)) γ))
  have h := qandI (q10_11 fun y : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty => turned2 (S := S) fun u v => .all fun γ : V B => imp (Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) y (Arg.app (.rel (.ind .ind) (.ind .ind)) γ)) (.app2 γ u v))
    (QThm.mp (given% hS (.cls (.rel (.ind .ind) (.ind .ind))) fun γ : V B => .all fun x => .all fun y => iff (.app2 γ x y) (.app2 γ x y)) (all_have _ _ (fun z (γ : V B) => Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) z (Arg.app (.rel (.ind .ind) (.ind .ind)) γ)) (fun γ => q11_11 fun x y => iff_refl' _) a))
  reads% hS h
/-- ✱72·163 -/
theorem pred_72_163 : pmHolds% q72_163 := fun {V S} hS =>
  have a (R : V B) := QThm.mp (given% hS (.cls (.rel (.ind .ind) (.ind .ind))) fun γ : V B => .all fun x => .all fun y => iff (.app2 γ x y) (.app2 R x y)) (unit_sum2 (S := S) R fun κ γ => Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) κ (Arg.app (.rel (.ind .ind) (.ind .ind)) γ))
  have h := qandI (q10_11 fun y : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty => turned2 (S := S) fun u v => ex fun γ : V B => QF.and (Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) y (Arg.app (.rel (.ind .ind) (.ind .ind)) γ)) (.app2 γ u v))
    (QThm.mp (given% hS (.cls (.rel (.ind .ind) (.ind .ind))) fun γ : V B => .all fun x => .all fun y => iff (.app2 γ x y) (.app2 γ x y)) (all_have _ _ (fun z (γ : V B) => Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) z (Arg.app (.rel (.ind .ind) (.ind .ind)) γ)) (fun γ => q11_11 fun x y => iff_refl' _) a))
  reads% hS h
/-- ✱72·121 -/
theorem pred_72_121 : pmHolds% q72_121 := fun {V S} hS =>
  have t : QThm S (.all fun _ : V B => (T : QF V)) := q10_11 fun _ => T_thm
  have a : QThm S (.all fun y : V B => ex fun z : V B => .all fun z1 : V B => iff (.all fun γ : V C => .all fun w => iff (.all fun u => iff (.app1 γ u) (.app2 y u w)) (.all fun u => iff (.app1 γ u) (.app2 z1 u w))) (.all fun u => .all fun w => iff (.app2 z1 u w) (.app2 z u w))) := q10_11 fun y =>
    QThm.mp (q10_11 fun z1 => same_columns (S := S) (.app2 y) (.app2 z1) fun w => given% hS kC fun u => .app2 y u w) (q10_24 (fun z : V B => .all fun z1 : V B => iff (.all fun γ : V C => .all fun w => iff (.all fun u => iff (.app1 γ u) (.app2 y u w)) (.all fun u => iff (.app1 γ u) (.app2 z1 u w))) (.all fun u => .all fun w => iff (.app2 z1 u w) (.app2 z u w))) y)
  have b : QThm S (.all fun y : V B => ex fun z : V B => .all fun z1 : V B => iff (.all fun γ : V C => .all fun w => iff (.all fun u => iff (.app1 γ u) (.app2 y w u)) (.all fun u => iff (.app1 γ u) (.app2 z1 w u))) (.all fun u => .all fun w => iff (.app2 z1 u w) (.app2 z u w))) := q10_11 fun y =>
    QThm.mp (q10_11 fun z1 => same_rows' (S := S) (.app2 y) (.app2 z1) fun w => given% hS kC fun u => .app2 y w u) (q10_24 (fun z : V B => .all fun z1 : V B => iff (.all fun γ : V C => .all fun w => iff (.all fun u => iff (.app1 γ u) (.app2 y w u)) (.all fun u => iff (.app1 γ u) (.app2 z1 w u))) (.all fun u => .all fun w => iff (.app2 z1 u w) (.app2 z u w))) y)
  have h := qandI (qandI t a) (qandI t b)
  reads% hS h
/-- λ!R -/
abbrev inRel {V : Ty → Type} (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (R : V B) : QF V := Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) lam (Arg.app (.rel (.ind .ind) (.ind .ind)) R)
abbrev inCls {V : Ty → Type} (κ : V (Arg.cls (.cls (.ind .ind))).ty) (γ : V C) : QF V := Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) γ)
/-- ✱72·8 -/
theorem pred_72_8 : pmHolds% q72_8 := fun {V S} hS x lam =>
  have o (R y : V B) : QThm S (imp (.all fun z : V B => imp (inRel lam z) (ex fun a => .all fun u => .all fun v => iff (.app2 z u v) (QF.and (AnyKind.EqI u x) (AnyKind.EqI v a)))) (imp (QF.and (inRel lam R) (inRel lam y)) (imp (.all fun v => iff (ex fun u => .app2 y u v) (ex fun u => .app2 R u v)) (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v))))) :=
    QThm.mp (q10_1 (fun z : V B => imp (inRel lam z) (ex fun a => .all fun u => .all fun v => iff (.app2 z u v) (QF.and (AnyKind.EqI u x) (AnyKind.EqI v a)))) R) (QThm.mp (q10_1 (fun z : V B => imp (inRel lam z) (ex fun a => .all fun u => .all fun v => iff (.app2 z u v) (QF.and (AnyKind.EqI u x) (AnyKind.EqI v a)))) y)
      (QThm.mp (ex_ex fun a b => same_couples (S := S) (.app2 R) (.app2 y) AnyKind.EqI x a b) (byLogic% 4000)))
  have c (R y : V B) : QThm S (imp (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v)) (QF.and (imp (inRel lam y) (inRel lam R)) (.all fun v => iff (ex fun u => .app2 y u v) (ex fun u => .app2 R u v)))) :=
    have d : QThm S (imp (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v)) (.all fun v => iff (ex fun u => .app2 y u v) (ex fun u => .app2 R u v))) := byGuided% 900
    QThm.mp (member_same hS lam R y) (QThm.mp d (byLogic% 1500))
  reads% hS (limited_one_one (S := S) (fun R v => ex fun u => .app2 R u v) (inRel lam) inCls (fun R => given% hS kC fun v => ex fun u => .app2 R u v) o c)
/-- ✱72·81 -/
theorem pred_72_81 : pmHolds% q72_81 := fun {V S} hS x lam =>
  have o (R y : V B) : QThm S (imp (.all fun z : V B => imp (inRel lam z) (ex fun a => .all fun u => .all fun v => iff (.app2 z u v) (QF.and (AnyKind.EqI u a) (AnyKind.EqI v x)))) (imp (QF.and (inRel lam R) (inRel lam y)) (imp (.all fun v => iff (ex fun u => .app2 y v u) (ex fun u => .app2 R v u)) (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v))))) :=
    QThm.mp (q10_1 (fun z : V B => imp (inRel lam z) (ex fun a => .all fun u => .all fun v => iff (.app2 z u v) (QF.and (AnyKind.EqI u a) (AnyKind.EqI v x)))) R) (QThm.mp (q10_1 (fun z : V B => imp (inRel lam z) (ex fun a => .all fun u => .all fun v => iff (.app2 z u v) (QF.and (AnyKind.EqI u a) (AnyKind.EqI v x)))) y)
      (QThm.mp (ex_ex fun a b => same_couples' (S := S) (.app2 R) (.app2 y) AnyKind.EqI x a b) (byLogic% 4000)))
  have c (R y : V B) : QThm S (imp (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v)) (QF.and (imp (inRel lam y) (inRel lam R)) (.all fun v => iff (ex fun u => .app2 y v u) (ex fun u => .app2 R v u)))) :=
    have d : QThm S (imp (.all fun u => .all fun v => iff (.app2 R u v) (.app2 y u v)) (.all fun v => iff (ex fun u => .app2 y v u) (ex fun u => .app2 R v u))) := byGuided% 900
    QThm.mp (member_same hS lam R y) (QThm.mp d (byLogic% 1500))
  reads% hS (limited_one_one (S := S) (fun R v => ex fun u => .app2 R v u) (inRel lam) inCls (fun R => given% hS kC fun v => ex fun u => .app2 R v u) o c)
/-- ✱72·242 -/
theorem pred_72_242 : pmHolds% q72_242 := fun {V S} hS R φ hφ ψ hψ z w =>
  have cφ (b : V .ind) : QThm S (imp (AnyKind.Idn z b) (iff (φ (Arg.app (.ind .ind) b)) (φ (Arg.app (.ind .ind) z)))) := QThm.mp (chain2 (byForms% hS 9 [] 300 : QThm S (imp (AnyKind.Idn z b) (Kind.eq (Arg.el (.ind .ind)) (Arg.app (.ind .ind) z) (Arg.app (.ind .ind) b)))) (hφ (Arg.app (.ind .ind) z) (Arg.app (.ind .ind) b))) (byLogic% 800)
  have cψ (b : V .ind) : QThm S (imp (AnyKind.Idn w b) (iff (ψ (Arg.app (.ind .ind) b)) (ψ (Arg.app (.ind .ind) w)))) := QThm.mp (chain2 (byForms% hS 9 [] 300 : QThm S (imp (AnyKind.Idn w b) (Kind.eq (Arg.el (.ind .ind)) (Arg.app (.ind .ind) w) (Arg.app (.ind .ind) b)))) (hψ (Arg.app (.ind .ind) w) (Arg.app (.ind .ind) b))) (byLogic% 800)
  have a := QThm.mp (q10_11 cφ) (QThm.mp (q10_11_21 fun y => back_to hS R z y) (QThm.mp (QThm.mp AnyKind.idn_refl_all (back_again (S := S) (.app2 R z) (fun b => φ (Arg.app (.ind .ind) b)) (.app2 R) AnyKind.Idn z)) (thread (S := S) _ _ _ _)))
  have b := QThm.mp (q10_11 cψ) (QThm.mp (q10_11_21 fun y => back_to' hS R w y) (QThm.mp (QThm.mp AnyKind.idn_refl_all (back_again (S := S) (fun d => .app2 R d w) (fun b => ψ (Arg.app (.ind .ind) b)) (fun u c => .app2 R c u) AnyKind.Idn w)) (thread (S := S) _ _ _ _)))
  reads% hS (both_of a b)
end PM.WithoutRed

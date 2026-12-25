import PM.WithoutRed.Correlators
import PM.WithoutRed.Letters
import PM.WithoutRed.Reads
import PM.Star70
import PM.Star71
import PM.Star72
/-!
  ✱70·51·52·53, ✱71·49·491·57·168 and ✱72·22·221, for predicative letters and individuals, in every system that is as the third reading of "predicative" asks (docs/REDUCIBILITY_MAP_RELATIONS.md). These are proved by hand over the propositions with the contextual definitions written out; `reads%` (PM/WithoutRed/Reads.lean) checks that they read so.
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
open AnyKind (Idn EqI IdG)
/-- for each y there is just one x, by the identity of ✱13 -/
abbrev Tot (R : V .ind → V .ind → QF V) : QF V := .all fun y => QF.and (ex fun u => R u y) (.all fun x => .all fun x' => imp (R x y) (imp (R x' y) (Idn x x')))
/-- R ∈ 1 → Cls -/
abbrev OneMany (R : V .ind → V .ind → QF V) : QF V := .all fun y => imp (ex fun u => R u y) (.all fun x => .all fun x' => imp (R x y) (imp (R x' y) (EqI x x')))
abbrev Shares (R : V B) : QF V := .all fun x => .all fun y => iff (Idn x y) (ex fun u => QF.and (.app2 R u x) (.app2 R u y))
abbrev SameValue (R : V B) (x y : V .ind) : QF V := ex fun z => QF.and (.all fun u => iff (.app2 R u x) (Idn u z)) (.all fun u => iff (.app2 R u y) (Idn u z))
theorem shared_iff (I r : V .ind → V .ind → QF V) : QThm S (imp (.all fun c => .all fun u => .all fun v => imp (I u v) (iff (r c u) (r c v))) (imp (QF.and (.all fun y => ex fun u => r u y) (.all fun x => .all fun y => .all fun y' => imp (r x y) (imp (r x y') (I y y')))) (.all fun x => .all fun y => iff (ex fun u => QF.and (r u x) (r u y)) (I x y)))) := byGuided% 1500
/-- z = R‘‘β, for a part β of α -/
abbrev ImageOf (R : V .ind → V .ind → QF V) (z α β : V .ind → QF V) : QF V := QF.and (.all fun y => imp (β y) (α y)) (.all fun x => iff (z x) (ex fun y => QF.and (β y) (R x y)))
theorem back_image (z α β : V .ind → QF V) (R E : V .ind → V .ind → QF V) : QThm S (imp (.all fun y => imp (ex fun u => R u y) (.all fun x => .all fun x' => imp (R x y) (imp (R x' y) (E x x')))) (imp (.all fun u => .all fun v => imp (E u v) (imp (z u) (z v)))
    (imp (.all fun y => iff (QF.and (α y) (ex fun u => QF.and (z u) (R u y))) (β y)) (imp (.all fun x => imp (z x) (ex fun y => QF.and (α y) (R x y))) (QF.and (ImageOf R z α β) (imp (ex fun x => z x) (ex fun y => β y))))))) := open% byGuided% 1200
theorem image_in (z α β : V .ind → QF V) (R : V .ind → V .ind → QF V) : QThm S (imp (ImageOf R z α β) (QF.and (.all fun x => imp (z x) (ex fun y => QF.and (α y) (R x y))) (imp (ex fun y => β y) (imp (.all fun y => imp (α y) (ex fun x => R x y)) (ex fun x => z x))))) := open% byGuided% 900
theorem images_abs {τ : Ty} (P I N Q : QF V) (β A B M : V τ → QF V) : QThm S (imp (.all fun b => imp (β b) (imp Q (imp I (QF.and (QF.and (A b) (B b)) (imp N (M b)))))) (imp (.all fun b => imp (QF.and (A b) (B b)) (QF.and I (imp (M b) (imp P N)))) (imp (ex β)
    (imp (QF.and Q P) (QF.and (iff (ex fun b => QF.and (A b) (B b)) I) (iff (ex fun b => QF.and (QF.and (A b) (M b)) (B b)) (QF.and I N))))))) := byGuided% 2000
theorem both_all {τ : Ty} (H : QF V) (F G : V τ → QF V) (h : ∀ z, QThm S (imp H (QF.and (F z) (G z)))) : QThm S (imp H (QF.and (.all F) (.all G))) := QThm.mp (q10_11 h) (byGuided% 500)
/-- z is an image of a part of α if, and only if, z is contained in the image of α, for a one-many relation R -/
theorem images (α z : V .ind → QF V) (R : V .ind → V .ind → QF V) (same : QThm S (.all fun u => .all fun v => imp (EqI u v) (imp (z u) (z v)))) (g : QThm S (ex fun β : V C => .all fun y => iff (QF.and (α y) (ex fun u => QF.and (z u) (R u y))) (.app1 β y))) :
    QThm S (imp (QF.and (OneMany R) (.all fun y => imp (α y) (ex fun x => R x y))) (QF.and
      (iff (ex fun β : V C => ImageOf R z α (.app1 β)) (.all fun x => imp (z x) (ex fun y => QF.and (α y) (R x y))))
      (iff (ex fun β : V C => QF.and (QF.and (.all fun y => imp (.app1 β y) (α y)) (ex fun y => .app1 β y)) (.all fun x => iff (z x) (ex fun y => QF.and (.app1 β y) (R x y))))
        (QF.and (.all fun x => imp (z x) (ex fun y => QF.and (α y) (R x y))) (ex fun x => z x))))) :=
  have h1 (β : V C) := QThm.mp same (QThm.mp (back_image (S := S) z α (.app1 β) R EqI) (byLogic% 1500 : QThm S (imp (imp (OneMany R) (imp (.all fun u => .all fun v => imp (EqI u v) (imp (z u) (z v))) (imp (.all fun y => iff (QF.and (α y) (ex fun u => QF.and (z u) (R u y))) (.app1 β y)) (imp (.all fun x => imp (z x) (ex fun y => QF.and (α y) (R x y))) (QF.and (ImageOf R z α (.app1 β)) (imp (ex fun x => z x) (ex fun y => .app1 β y)))))))
    (imp (.all fun u => .all fun v => imp (EqI u v) (imp (z u) (z v))) (imp (.all fun y => iff (QF.and (α y) (ex fun u => QF.and (z u) (R u y))) (.app1 β y)) (imp (OneMany R) (imp (.all fun x => imp (z x) (ex fun y => QF.and (α y) (R x y))) (QF.and (ImageOf R z α (.app1 β)) (imp (ex fun x => z x) (ex fun y => .app1 β y))))))))))
  QThm.mp g (QThm.mp (q10_11 fun β : V C => image_in (S := S) z α (.app1 β) R) (QThm.mp (q10_11 h1) (images_abs _ _ _ _ _ (fun β : V C => .all fun y => imp (.app1 β y) (α y)) (fun β : V C => .all fun x => iff (z x) (ex fun y => QF.and (.app1 β y) (R x y))) (fun β : V C => ex fun y => .app1 β y))))
theorem referent {G : V .ind → QF V} {P : QF V} {r : V .ind → V .ind → QF V} {t : V .ind → QF V} (h : ∀ x y, QThm S (imp P (imp (QF.and (r x y) (t y)) (G x)))) : QThm S (imp (QF.and P (ex fun y => QF.and (ex fun x => r x y) (t y))) (ex G)) :=
  QThm.mp (q10_11 fun y => q10_11 fun x => h x y) (byGuided% 500)
/-- of two rows that are classes in A, the common part is one, if A has the common part of any two of its classes that is not null -/
theorem common_row (r s : V .ind → QF V) (A : V C → QF V) (t t' : V C) : QThm S (imp (imp (QF.and (A t) (A t')) (.or (ex fun k => QF.and (.all fun u => iff (QF.and (.app1 t u) (.app1 t' u)) (.app1 k u)) (A k)) (.all fun u => .neg (QF.and (.app1 t u) (.app1 t' u)))))
    (imp (QF.and (.all fun u => iff (r u) (.app1 t u)) (A t)) (imp (QF.and (.all fun u => iff (s u) (.app1 t' u)) (A t')) (imp (ex fun u => QF.and (r u) (s u)) (ex fun k => QF.and (.all fun u => iff (QF.and (r u) (s u)) (.app1 k u)) (A k)))))) := byGuided% 1500
theorem common_rows (r s : V .ind → QF V) (A : V C → QF V) : QThm S (imp (.all fun t => .all fun t' => imp (QF.and (A t) (A t')) (.or (ex fun k => QF.and (.all fun u => iff (QF.and (.app1 t u) (.app1 t' u)) (.app1 k u)) (A k)) (.all fun u => .neg (QF.and (.app1 t u) (.app1 t' u)))))
    (imp (QF.and (imp (ex r) (ex fun t => QF.and (.all fun u => iff (r u) (.app1 t u)) (A t))) (imp (ex s) (ex fun t' => QF.and (.all fun u => iff (s u) (.app1 t' u)) (A t')))) (imp (ex fun u => QF.and (r u) (s u)) (ex fun k => QF.and (.all fun u => iff (QF.and (r u) (s u)) (.app1 k u)) (A k))))) :=
  have m (H D G : QF V) (X Y : V C → QF V) (K : V C → V C → QF V) : QThm S (imp (.all fun t => .all fun t' => imp (K t t') (imp (X t) (imp (Y t') (imp D G)))) (imp (.all fun t => .all fun t' => K t t') (imp (QF.and (imp H (ex X)) (imp D (ex Y))) (imp D (imp H G))))) := byGuided% 1200
  have e (r s : V .ind → QF V) : QThm S (imp (ex fun u => QF.and (r u) (s u)) (QF.and (ex r) (ex s))) := byGuided% 300
  have h := QThm.mp (q10_11 fun t => q10_11 fun t' => common_row (S := S) r s A t t') (m (ex r) (ex fun u => QF.and (r u) (s u)) (ex fun k => QF.and (.all fun u => iff (QF.and (r u) (s u)) (.app1 k u)) (A k)) (fun t => QF.and (.all fun u => iff (r u) (.app1 t u)) (A t)) (fun t' => QF.and (.all fun u => iff (s u) (.app1 t' u)) (A t')) _)
  QThm.mp (e r s) (QThm.mp h (byLogic% 2000))
theorem all_rows {τ : Ty} (H : QF V) (X Y D G : V τ → QF V) (h : ∀ z, QThm S (imp H (imp (QF.and (X z) (Y z)) (imp (D z) (G z))))) : QThm S (imp H (imp (QF.and (.all X) (.all Y)) (.all fun z => imp (D z) (G z)))) :=
  QThm.mp (q10_11 h) (byGuided% 500)
/-- the referent of the referent is that of the relative product -/
theorem two_steps (t : V .ind → QF V) (r I : V .ind → V .ind → QF V) (y b : V .ind) : QThm S (imp (.all fun u => .all fun c => imp (I c y) (iff (r u c) (r u y))) (imp (.all fun c => I c c) (imp (.all fun u => iff (t u) (I u y)) (imp (.all fun u => iff (r u y) (I u b))
    (QF.and (.all fun u => iff (ex fun c => QF.and (.all fun d => iff (t d) (I d c)) (r u c)) (I u b)) (.all fun u => iff (ex fun c => QF.and (r u c) (t c)) (I u b))))))) := byGuided% 1500
/-- r u if, and only if, u = v -/
abbrev Only (r : V .ind → QF V) (I : V .ind → V .ind → QF V) (v : V .ind) : QF V := .all fun u => iff (r u) (I u v)
theorem only_this (r : V .ind → QF V) (I : V .ind → V .ind → QF V) (v : V .ind) : QThm S (imp (.all fun x => .all fun y => imp (I x y) (I y x)) (imp (.all fun x => .all fun y => .all fun z => imp (I x y) (imp (I y z) (I x z))) (imp (ex fun z => Only r I z) (imp (r v) (Only r I v))))) := open% byGuided% 1500
theorem common_value (r s : V .ind → QF V) (I : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => I x x) (imp (.all fun v => imp (r v) (Only r I v)) (imp (.all fun v => imp (s v) (Only s I v)) (iff (ex fun z => QF.and (Only r I z) (Only s I z)) (ex fun u => QF.and (r u) (s u)))))) := open% byGuided% 1500
theorem first_of {τ : Ty} (A : V τ → QF V) : QThm S (imp (ex fun z => QF.and (A z) (A z)) (ex A)) := byGuided% 300
include hS
theorem same_rows (R : V B) (x : V .ind) : QThm S (.all fun u => .all fun v => imp (Idn u v) (iff (.app2 R u x) (.app2 R v x))) := byForms% hS 9 [] 300
theorem same_args (R : V B) : QThm S (.all fun c => .all fun u => .all fun v => imp (Idn u v) (iff (.app2 R c u) (.app2 R c v))) := byForms% hS 9 [] 300
/-- If x = y says that x and y share a referent by R, identity is given, as R̆ | R. -/
theorem ident_of_shares (R : V B) : QThm S (imp (Shares R) (IdG V)) :=
  have k (K : V B) : QThm S (imp (.all fun x => .all fun y => iff (ex fun u => QF.and (.app2 R u x) (.app2 R u y)) (.app2 K x y)) (imp (Shares R) (.all fun x => .all fun y => iff (Idn x y) (.app2 K x y)))) := open% byGuided% 500
  QThm.mp (given% hS kB fun x y => ex fun u => QF.and (.app2 R u x) (.app2 R u y)) (ex_then fun K => QThm.mp (k K) (QThm.mp (QThm.mp Given.identity (q10_1 _ K)) (byLogic% 1000)))
theorem shares_of_total (R : V B) : QThm S (imp (QF.and (Tot (.app2 R)) (Tot fun y x => .app2 R x y)) (Shares R)) := open% byForms% hS 9 [] 700
theorem shares_of_values (R : V B) : QThm S (imp (.all fun x => .all fun y => iff (SameValue R x y) (Idn x y)) (Shares R)) :=
  have o (x v : V .ind) : QThm S (imp (.all fun x => .all fun y => iff (SameValue R x y) (Idn x y)) (imp (.app2 R v x) (Only (fun u => .app2 R u x) Idn v))) :=
    QThm.mp (q11_1 (fun x y => iff (SameValue R x y) (Idn x y)) x x) (QThm.mp (first_of fun z => Only (fun u => .app2 R u x) Idn z) (QThm.mp (QThm.mp AnyKind.idn_trans_all (QThm.mp (AnyKind.idn_symm_all hS.low) (only_this (S := S) (fun u => .app2 R u x) Idn v))) (QThm.mp (AnyKind.idn_refl x) (byLogic% 2000))))
  q10_11_21 fun x => q10_11_21 fun y => QThm.mp (q11_1 (fun x y => iff (SameValue R x y) (Idn x y)) x y) (QThm.mp (q10_11_21 fun v => o x v) (QThm.mp (q10_11_21 fun v => o y v) (QThm.mp (QThm.mp (q10_11 fun x => AnyKind.idn_refl x) (common_value (S := S) (fun u => .app2 R u x) (fun u => .app2 R u y) Idn)) (byLogic% 3000))))
theorem ident_of_total (R : V B) : QThm S (imp (QF.and (Tot (.app2 R)) (Tot fun y x => .app2 R x y)) (IdG V)) := chain2 (shares_of_total hS R) (ident_of_shares hS R)
theorem ident_of_values (R : V B) : QThm S (imp (.all fun x => .all fun y => iff (SameValue R x y) (Idn x y)) (IdG V)) := chain2 (shares_of_values hS R) (ident_of_shares hS R)
/-- R has just one referent for each argument, and just one argument for each referent, and identity is given -/
abbrev AllOne (J : QF V) (I R : V .ind → V .ind → QF V) : QF V := QF.and J (QF.and (.all fun y => ex fun u => R u y) (QF.and (.all fun y => .all fun x => .all fun x' => imp (R x y) (imp (R x' y) (I x x'))) (.all fun x => .all fun y => .all fun y' => imp (R x y) (imp (R x y') (I y y')))))
theorem values_all_one (R : V B) : QThm S (imp (.all fun x => .all fun y => iff (SameValue R x y) (Idn x y)) (AllOne (IdG V) Idn (.app2 R))) :=
  have e (y : V .ind) : QThm S (imp (iff (SameValue R y y) (Idn y y)) (imp (Idn y y) (imp (.all fun x => Idn x x) (ex fun u => .app2 R u y)))) := open% byGuided% 900
  have e' : QThm S (imp (.all fun x => .all fun y => iff (SameValue R x y) (Idn x y)) (.all fun y => ex fun u => .app2 R u y)) := q10_11_21 fun y => QThm.mp (q11_1 (fun x y => iff (SameValue R x y) (Idn x y)) y y) (QThm.mp (AnyKind.idn_refl y) (QThm.mp AnyKind.idn_refl_all (QThm.mp (e y) (byLogic% 1000))))
  have u (I r : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun y => imp (I x y) (I y x)) (imp (.all fun x => .all fun y => iff (I x y) (ex fun u => QF.and (r u x) (r u y))) (.all fun x => .all fun y => .all fun y' => imp (r x y) (imp (r x y') (I y y'))))) := byGuided% 900
  have o (x v v' : V .ind) : QThm S (imp (.all fun x => .all fun y => iff (SameValue R x y) (Idn x y)) (imp (.app2 R v x) (imp (.app2 R v' x) (Idn v v')))) :=
    QThm.mp (AnyKind.idn_symm hS.low v' v) (QThm.mp (q11_1 (fun x y => iff (SameValue R x y) (Idn x y)) x x) (QThm.mp (first_of fun z => Only (fun u => .app2 R u x) Idn z) (QThm.mp (QThm.mp AnyKind.idn_trans_all (QThm.mp (AnyKind.idn_symm_all hS.low) (only_this (S := S) (fun u => .app2 R u x) Idn v))) (QThm.mp (AnyKind.idn_refl x) (QThm.mp (q10_1 (fun u => iff (.app2 R u x) (Idn u v)) v') (byLogic% 3000))))))
  QThm.mp (ident_of_values hS R) (QThm.mp e' (QThm.mp (q10_11_21 fun y => q10_11_21 fun x => q10_11_21 fun x' => o y x x') (QThm.mp (chain2 (shares_of_values hS R) (QThm.mp (AnyKind.idn_symm_all hS.low) (u Idn (.app2 R)))) (byLogic% 1500))))
theorem all_one_values (R : V B) : QThm S (imp (AllOne (IdG V) Idn (.app2 R)) (.all fun x => .all fun y => iff (SameValue R x y) (Idn x y))) :=
  have o (r s : V .ind → QF V) (I : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => I x x) (imp (.all fun x => .all fun x' => imp (r x) (imp (r x') (I x x'))) (imp (.all fun u => .all fun v => imp (I u v) (iff (r u) (r v))) (.all fun v => imp (r v) (Only r I v))))) := open% byGuided% 900
  have w (x : V .ind) := QThm.mp (q10_1 (fun y => .all fun x => .all fun x' => imp (.app2 R x y) (imp (.app2 R x' y) (Idn x x'))) x) (QThm.mp (QThm.mp (same_rows hS R x) (QThm.mp AnyKind.idn_refl_all (QThm.mp (o (fun u => .app2 R u x) (fun u => .app2 R u x) Idn) (byLogic% 1500 : QThm S (imp (imp (.all fun x => Idn x x) (imp (.all fun u => .all fun x' => imp (.app2 R u x) (imp (.app2 R x' x) (Idn u x'))) (imp (.all fun u => .all fun v => imp (Idn u v) (iff (.app2 R u x) (.app2 R v x))) (.all fun v => imp (.app2 R v x) (Only (fun u => .app2 R u x) Idn v)))))
    (imp (.all fun x => Idn x x) (imp (.all fun u => .all fun v => imp (Idn u v) (iff (.app2 R u x) (.app2 R v x))) (imp (.all fun u => .all fun x' => imp (.app2 R u x) (imp (.app2 R x' x) (Idn u x'))) (.all fun v => imp (.app2 R v x) (Only (fun u => .app2 R u x) Idn v)))))))))) (byLogic% 1500 : QThm S (imp (imp (.all fun u => .all fun x' => imp (.app2 R u x) (imp (.app2 R x' x) (Idn u x'))) (.all fun v => imp (.app2 R v x) (Only (fun u => .app2 R u x) Idn v)))
      (imp (imp (.all fun y => .all fun x => .all fun x' => imp (.app2 R x y) (imp (.app2 R x' y) (Idn x x'))) (.all fun u => .all fun x' => imp (.app2 R u x) (imp (.app2 R x' x) (Idn u x')))) (imp (.all fun y => .all fun x => .all fun x' => imp (.app2 R x y) (imp (.app2 R x' y) (Idn x x'))) (.all fun v => imp (.app2 R v x) (Only (fun u => .app2 R u x) Idn v)))))))
  q10_11_21 fun x => q10_11_21 fun y => QThm.mp (w x) (QThm.mp (w y) (QThm.mp (QThm.mp AnyKind.idn_refl_all (common_value (S := S) (fun u => .app2 R u x) (fun u => .app2 R u y) Idn)) (QThm.mp (QThm.mp (same_args hS R) (shared_iff Idn (.app2 R))) (QThm.mp (q11_1 (fun x y => iff (ex fun u => QF.and (.app2 R u x) (.app2 R u y)) (Idn x y)) x y) (byLogic% 4000)))))
theorem same_member (z : V C) : QThm S (.all fun u => .all fun v => imp (EqI u v) (imp (.app1 z u) (.app1 z v))) := byForms% hS 9 [] 300
theorem same_at_right (R : V B) (y : V .ind) : QThm S (.all fun u => .all fun c => imp (Idn c y) (iff (.app2 R u c) (.app2 R u y))) := byForms% hS 9 [] 300
theorem same_at_left (R : V B) (y : V .ind) : QThm S (.all fun u => .all fun c => imp (Idn c y) (iff (.app2 R c u) (.app2 R y u))) := byForms% hS 9 [] 300
theorem the_only (R : V B) (x y : V .ind) : QThm S (imp (OneMany (.app2 R)) (imp (.app2 R x y) (.all fun u => iff (.app2 R u y) (Idn u x)))) := open% byForms% hS 9 [] 500
theorem the_only' (R : V B) (x y : V .ind) : QThm S (imp (OneMany fun y x => .app2 R x y) (imp (.app2 R x y) (.all fun u => iff (.app2 R x u) (Idn u y)))) := open% byForms% hS 9 [] 500
end
open AnyKind (Idn EqI)
/-- ✱71·168 -/
theorem pred_71_168 : pmHolds% q71_168 := fun {V S} hS R => byForms% hS 9 [opened% (ident_of_total hS R)] 700
/-- ✱71·57 -/
theorem pred_71_57 : pmHolds% q71_57 := fun {V S} hS R =>
  have a (J : QF V) (I r : V .ind → V .ind → QF V) (C : QF V) (hC : QThm S (iff C (QF.and (QF.and (.all fun z => imp (ex fun x => r x z) (.all fun x => .all fun y => imp (r x z) (imp (r y z) (QF.and J (I x y))))) (.all fun z => imp (ex fun x => r z x) (.all fun x => .all fun y => imp (r z x) (imp (r z y) (QF.and J (I x y)))))) (.all fun z => QF.and (ex fun u => r u z) (.all fun x => .all fun y => imp (r x z) (imp (r y z) (I x y)))))))
      (b : QThm S (imp (QF.and (.all fun y => ex fun u => r u y) (.all fun x => .all fun y => .all fun y' => imp (r x y) (imp (r x y') (I y y')))) J)) : QThm S (iff (AllOne J I r) C) :=
    have a1 : QThm S (imp (AllOne J I r) (QF.and (QF.and (.all fun z => imp (ex fun x => r x z) (.all fun x => .all fun y => imp (r x z) (imp (r y z) (QF.and J (I x y))))) (.all fun z => imp (ex fun x => r z x) (.all fun x => .all fun y => imp (r z x) (imp (r z y) (QF.and J (I x y)))))) (.all fun z => QF.and (ex fun u => r u z) (.all fun x => .all fun y => imp (r x z) (imp (r y z) (I x y)))))) := open% byGuided% 1500
    have a2 : QThm S (imp (QF.and (QF.and (.all fun z => imp (ex fun x => r x z) (.all fun x => .all fun y => imp (r x z) (imp (r y z) (QF.and J (I x y))))) (.all fun z => imp (ex fun x => r z x) (.all fun x => .all fun y => imp (r z x) (imp (r z y) (QF.and J (I x y)))))) (.all fun z => QF.and (ex fun u => r u z) (.all fun x => .all fun y => imp (r x z) (imp (r y z) (I x y)))))
      (QF.and (.all fun y => ex fun u => r u y) (QF.and (.all fun y => .all fun x => .all fun x' => imp (r x y) (imp (r x' y) (I x x'))) (.all fun x => .all fun y => .all fun y' => imp (r x y) (imp (r x y') (I y y')))))) := byGuided% 1500
    QThm.mp hC (QThm.mp b (QThm.mp a1 (QThm.mp a2 (byLogic% 4000))))
  have f (I : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun y => iff (ex fun u => QF.and (.app2 R u x) (.app2 R u y)) (I x y)) (.all fun x => .all fun y => iff (I x y) (ex fun u => QF.and (.app2 R u x) (.app2 R u y)))) := byGuided% 500
  have b := chain2 (QThm.mp (same_args hS R) (shared_iff Idn (.app2 R))) (chain2 (f Idn) (ident_of_shares hS R))
  have c (A B C : QF V) : QThm S (imp (imp A B) (imp (imp B A) (imp (iff B C) (iff A C)))) := byLogic% 1500
  have h := QThm.mp (a (AnyKind.IdG V) Idn (.app2 R) _ (iff_refl' _) b) (QThm.mp (all_one_values hS R) (QThm.mp (values_all_one hS R) (c _ _ _)))
  reads% hS h
/-- ✱71·49 -/
theorem pred_71_49 : pmHolds% q71_49 := fun {V S} hS R α =>
  reads% hS (both_all _ _ _ fun z : V C => images (S := S) (.app1 α) (.app1 z) (.app2 R) (same_member hS z) (given% hS kC fun y => QF.and (.app1 α y) (ex fun u => QF.and (.app1 z u) (.app2 R u y))))
/-- ✱71·491 -/
theorem pred_71_491 : pmHolds% q71_491 := fun {V S} hS R α =>
  reads% hS (both_all _ _ _ fun z : V C => images (S := S) (.app1 α) (.app1 z) (fun x y => .app2 R y x) (same_member hS z) (given% hS kC fun y => QF.and (.app1 α y) (ex fun u => QF.and (.app1 z u) (.app2 R y u))))
abbrev holdsC {V : Ty → Type} (κ : V (Arg.cls (.cls (.ind .ind))).ty) (t : V C) : QF V := Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) t)
/-- ✱70·51 -/
theorem pred_70_51 : pmHolds% q70_51 := fun {V S} hS α R T => reads% hS (all_rows _ _ _ _ _ fun z : V .ind => common_rows (S := S) (fun u => .app2 R u z) (fun u => .app2 T u z) (holdsC α))
/-- ✱70·52 -/
theorem pred_70_52 : pmHolds% q70_52 := fun {V S} hS β R T => reads% hS (all_rows _ _ _ _ _ fun z : V .ind => common_rows (S := S) (fun u => .app2 R z u) (fun u => .app2 T z u) (holdsC β))
/-- ✱70·53 -/
theorem pred_70_53 : pmHolds% q70_53 := fun {V S} hS α β R T =>
  have j (H1 H2 A1 A2 B1 B2 G1 G2 : QF V) : QThm S (imp (imp H1 (imp (QF.and A1 B1) G1)) (imp (imp H2 (imp (QF.and A2 B2) G2)) (imp (QF.and H1 H2) (imp (QF.and (QF.and A1 A2) (QF.and B1 B2)) (QF.and G1 G2))))) := byLogic% 3000
  have h := QThm.mp (all_rows _ _ _ _ _ fun z : V .ind => common_rows (S := S) (fun u => .app2 R z u) (fun u => .app2 T z u) (holdsC β)) (QThm.mp (all_rows _ _ _ _ _ fun z : V .ind => common_rows (S := S) (fun u => .app2 R u z) (fun u => .app2 T u z) (holdsC α)) (j _ _ _ _ _ _ _ _))
  reads% hS h
/-- ✱72·22 -/
theorem pred_72_22 : pmHolds% q72_22 := fun {V S} hS R T z =>
  have l (OR OT r t K L G : QF V) : QThm S (imp (imp OR (imp r K)) (imp (imp OT (imp t L)) (imp (imp L (imp K G)) (imp (QF.and OR OT) (imp (QF.and r t) G))))) := byLogic% 2000
  have g (x y : V .ind) := QThm.mp (QThm.mp (q10_11 fun c => AnyKind.idn_refl c) (QThm.mp (same_at_right hS R y) (two_steps (S := S) (fun u => .app2 T u z) (.app2 R) Idn y x))) (QThm.mp (the_only hS T y z) (QThm.mp (the_only hS R x y) (l _ _ _ _ _ _ _)))
  reads% hS (referent g)
/-- ✱72·221 -/
theorem pred_72_221 : pmHolds% q72_221 := fun {V S} hS R T z =>
  have l (OR OT r t K L G : QF V) : QThm S (imp (imp OR (imp r K)) (imp (imp OT (imp t L)) (imp (imp L (imp K G)) (imp (QF.and OT OR) (imp (QF.and r t) G))))) := byLogic% 2000
  have g (x y : V .ind) := QThm.mp (QThm.mp (q10_11 fun c => AnyKind.idn_refl c) (QThm.mp (same_at_left hS T y) (two_steps (S := S) (fun u => .app2 R z u) (fun u c => .app2 T c u) Idn y x))) (QThm.mp (the_only' hS R z y) (QThm.mp (the_only' hS T y x) (l _ _ _ _ _ _ _)))
  reads% hS (referent g)
end PM.WithoutRed

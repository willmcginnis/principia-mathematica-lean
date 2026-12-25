import PM.WithoutRed.Correlators
import PM.WithoutRed.Letters
import PM.WithoutRed.Reads
import PM.Star60
import PM.Star61
/-!
  ✱60·391 and ✱61·39·391·372·373, in the same way: what is contained in a class with one or two members, or in a relation that holds of one or two pairs.
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
/-- A part of p ∪ q, where it has all or nothing of p and all or nothing of q, is null, p, q, or p ∪ q. -/
theorem parts_of_two (z p q : V .ind → QF V) : QThm S (imp (.all fun u => .all fun v => imp (p u) (imp (p v) (imp (z u) (z v)))) (imp (.all fun u => .all fun v => imp (q u) (imp (q v) (imp (z u) (z v)))) (imp (.all fun u => imp (z u) (.or (p u) (q u)))
    (.or (.or (.or (.all fun u => .neg (z u)) (.all fun u => iff (z u) (p u))) (.all fun u => iff (z u) (q u))) (.all fun u => iff (z u) (.or (p u) (q u))))))) := byGuided% 900
theorem parts_of_two2 (z p q : V .ind → V .ind → QF V) : QThm S (imp (.all fun u => .all fun w => .all fun u' => .all fun w' => imp (p u w) (imp (p u' w') (imp (z u w) (z u' w')))) (imp (.all fun u => .all fun w => .all fun u' => .all fun w' => imp (q u w) (imp (q u' w') (imp (z u w) (z u' w')))) (imp (.all fun u => .all fun w => imp (z u w) (.or (p u w) (q u w)))
    (.or (.or (.or (.all fun u => .all fun w => .neg (z u w)) (.all fun u => .all fun w => iff (z u w) (p u w))) (.all fun u => .all fun w => iff (z u w) (q u w))) (.all fun u => .all fun w => iff (z u w) (.or (p u w) (q u w))))))) := byGuided% 1200
abbrev Whole1 (p z : V .ind → QF V) : QF V := .all fun u => .all fun v => imp (p u) (imp (p v) (imp (z u) (z v)))
abbrev Whole2 (p z : V .ind → V .ind → QF V) : QF V := .all fun u => .all fun w => .all fun u' => .all fun w' => imp (p u w) (imp (p u' w') (imp (z u w) (z u' w')))
abbrev Same2 (p q : V .ind → V .ind → QF V) : QF V := .all fun u => .all fun w => iff (p u w) (q u w)
abbrev Same1 (p q : V .ind → QF V) : QF V := .all fun u => iff (p u) (q u)
abbrev NoPair (z : V .ind → V .ind → QF V) : QF V := .all fun u => .all fun w => .neg (z u w)
abbrev NoMember (z : V .ind → QF V) : QF V := .all fun u => .neg (z u)
abbrev In2 (z p : V .ind → V .ind → QF V) : QF V := .all fun u => .all fun w => imp (z u w) (p u w)
abbrev In1 (z p : V .ind → QF V) : QF V := .all fun u => imp (z u) (p u)
abbrev OneOf2 (z p q : V .ind → V .ind → QF V) : QF V := .or (.or (.or (NoPair z) (Same2 z p)) (Same2 z q)) (Same2 z fun u w => .or (p u w) (q u w))
open AnyKind (Idn EqI)
/-- the couple of x and y, by the identity of ✱13 and ✱50 -/
abbrev pair (x y : V .ind) : V .ind → V .ind → QF V := fun u w => QF.and (EqI u x) (EqI w y)
abbrev Couple (R : V .ind → V .ind → QF V) : QF V := ex fun x => ex fun y => Same2 R (pair x y)
abbrev TwoApart (R : V .ind → V .ind → QF V) : QF V := ex fun x => ex fun y => QF.and (.neg (Idn x y)) (Same2 R (pair x y))
abbrev TwoOf (a : V .ind → QF V) : QF V := ex fun x => ex fun y => QF.and (.neg (Idn x y)) (Same1 a fun u => .or (EqI u x) (EqI u y))
abbrev UnitOrNone (z : V .ind → QF V) : QF V := .or (NoMember z) (.or (QF.and (ex z) (.all fun x => .all fun y => imp (z x) (imp (z y) (EqI x y)))) (QF.and (.neg (ex z)) (ex fun z => .neg (EqI z z))))
theorem whole_of (p q z : V .ind → V .ind → QF V) : QThm S (imp (Whole2 q z) (imp (Same2 p q) (Whole2 p z))) :=
  have h (u w u' w' : V .ind) : QThm S (imp (QF.and (Whole2 q z) (Same2 p q)) (imp (p u w) (imp (p u' w') (imp (z u w) (z u' w'))))) :=
    have h1 : QThm S (imp (Whole2 q z) (imp (q u w) (imp (q u' w') (imp (z u w) (z u' w'))))) := chain2 (q11_1 (fun u w => .all fun u' => .all fun w' => imp (q u w) (imp (q u' w') (imp (z u w) (z u' w')))) u w) (q11_1 (fun u' w' => imp (q u w) (imp (q u' w') (imp (z u w) (z u' w')))) u' w')
    have h2 : QThm S (imp (Same2 p q) (iff (p u w) (q u w))) := q11_1 (fun u w => iff (p u w) (q u w)) u w
    have h3 : QThm S (imp (Same2 p q) (iff (p u' w') (q u' w'))) := q11_1 (fun u w => iff (p u w) (q u w)) u' w'
    QThm.mp h3 (QThm.mp h2 (QThm.mp h1 (byLogic% 1500)))
  QThm.mp (q10_11_21 fun u => q10_11_21 fun w => q10_11_21 fun u' => q10_11_21 fun w' => h u w u' w') (byLogic% 300)
theorem part_of_one (z p : V .ind → V .ind → QF V) : QThm S (imp (Whole2 p z) (imp (In2 z p) (.or (NoPair z) (Same2 z p)))) := open% byGuided% 900
theorem same_same (z p q : V .ind → V .ind → QF V) : QThm S (imp (Same2 p q) (imp (Same2 z p) (Same2 z q))) := open% byGuided% 600
theorem one_in (z p q : V .ind → V .ind → QF V) : QThm S (imp (OneOf2 z p q) (In2 z fun u w => .or (p u w) (q u w))) := open% byGuided% 900
theorem parts_of_one1 (z a b : V .ind → QF V) : QThm S (imp (Same1 a b) (imp (In1 z a) (In1 z b))) := open% byGuided% 300
theorem same_same1 (z a b : V .ind → QF V) : QThm S (imp (Same1 a b) (imp (Same1 z b) (Same1 z a))) := open% byGuided% 300
theorem couple_same (z p : V .ind → V .ind → QF V) : QThm S (imp (Couple p) (imp (Same2 z p) (Couple z))) := ex_then fun x => ex_then fun y =>
  QThm.mp (chain2 (q10_24 (fun y => Same2 z (pair x y)) y) (q10_24 (fun x => ex fun y => Same2 z (pair x y)) x)) (QThm.mp (same_same z p (pair x y)) (byLogic% 500))
theorem apart_same (z p : V .ind → V .ind → QF V) : QThm S (imp (TwoApart p) (imp (Same2 z p) (TwoApart z))) := ex_then fun x => ex_then fun y =>
  QThm.mp (chain2 (q10_24 (fun y => QF.and (.neg (Idn x y)) (Same2 z (pair x y))) y) (q10_24 (fun x => ex fun y => QF.and (.neg (Idn x y)) (Same2 z (pair x y))) x)) (QThm.mp (same_same z p (pair x y)) (byLogic% 500))
include hS
theorem pair_whole (x y : V .ind) (z : V B) : QThm S (Whole2 (pair x y) (.app2 z)) := open% byForms% hS 9 [q10_11 fun x => q10_11 fun y => QThm.mp (QThm.mp (couple hS) (q11_1 (fun x y => .all fun R : V B => .all fun u => .all fun v => .all fun u' => .all fun v' =>
    imp (QF.and (Idn u x) (Idn v y)) (imp (QF.and (Idn u' x) (Idn v' y)) (imp (.app2 R u v) (.app2 R u' v')))) x y)) (q10_1 _ z)] 500
theorem unit_whole (x : V .ind) (z : V C) : QThm S (Whole1 (fun u => EqI u x) (.app1 z)) := open% byForms% hS 9 [] 400
theorem couple_whole (P z : V B) : QThm S (imp (Couple (.app2 P)) (Whole2 (.app2 P) (.app2 z))) := ex_then fun x => ex_then fun y => QThm.mp (pair_whole hS x y z) (whole_of _ _ _)
theorem apart_whole (P z : V B) : QThm S (imp (TwoApart (.app2 P)) (Whole2 (.app2 P) (.app2 z))) := ex_then fun x => ex_then fun y => QThm.mp (QThm.mp (pair_whole hS x y z) (whole_of (.app2 P) _ _)) (byLogic% 300)
theorem parts_61_391 (P Q : V B) : QThm S (imp (QF.and (Couple (.app2 P)) (Couple (.app2 Q))) (.all fun z : V B => iff (In2 (.app2 z) fun u w => .or (.app2 P u w) (.app2 Q u w)) (OneOf2 (.app2 z) (.app2 P) (.app2 Q)))) := q10_11_21 fun z =>
  QThm.mp (one_in (.app2 z) (.app2 P) (.app2 Q)) (QThm.mp (couple_whole hS Q z) (QThm.mp (couple_whole hS P z) (QThm.mp (parts_of_two2 (S := S) (.app2 z) (.app2 P) (.app2 Q)) (byLogic% 1500))))
theorem parts_61_372 (P : V B) : QThm S (imp (Couple (.app2 P)) (.all fun z : V B => imp (In2 (.app2 z) (.app2 P)) (.or (NoPair (.app2 z)) (Couple (.app2 z))))) := q10_11_21 fun z =>
  QThm.mp (couple_same (.app2 z) (.app2 P)) (QThm.mp (couple_whole hS P z) (QThm.mp (part_of_one (.app2 z) (.app2 P)) (byLogic% 1500)))
theorem parts_61_373 (P : V B) : QThm S (imp (TwoApart (.app2 P)) (.all fun z : V B => imp (In2 (.app2 z) (.app2 P)) (.or (NoPair (.app2 z)) (TwoApart (.app2 z))))) := q10_11_21 fun z =>
  QThm.mp (apart_same (.app2 z) (.app2 P)) (QThm.mp (apart_whole hS P z) (QThm.mp (part_of_one (.app2 z) (.app2 P)) (byLogic% 1500)))
theorem unit_or_none (x : V .ind) (z : V C) : QThm S (imp (Same1 (.app1 z) fun u => EqI u x) (UnitOrNone (.app1 z))) := open% byForms% hS 9 [] 600
theorem parts_60_391 (α : V C) : QThm S (imp (TwoOf (.app1 α)) (.all fun z : V C => imp (In1 (.app1 z) (.app1 α)) (.or (UnitOrNone (.app1 z)) (TwoOf (.app1 z))))) := q10_11_21 fun z => ex_then fun x => ex_then fun y =>
  have t : QThm S (imp (QF.and (.neg (Idn x y)) (Same1 (.app1 z) fun u => .or (EqI u x) (EqI u y))) (TwoOf (.app1 z))) := chain2 (q10_24 (fun y => QF.and (.neg (Idn x y)) (Same1 (.app1 z) fun u => .or (EqI u x) (EqI u y))) y) (q10_24 (fun x => ex fun y => QF.and (.neg (Idn x y)) (Same1 (.app1 z) fun u => .or (EqI u x) (EqI u y))) x)
  have n : QThm S (imp (NoMember (.app1 z)) (UnitOrNone (.app1 z))) := byLogic% 300
  have w := QThm.mp (unit_whole hS y z) (QThm.mp (unit_whole hS x z) (parts_of_two (S := S) (.app1 z) (fun u => EqI u x) (fun u => EqI u y)))
  QThm.mp t (QThm.mp n (QThm.mp (unit_or_none hS x z) (QThm.mp (unit_or_none hS y z) (QThm.mp (parts_of_one1 (.app1 z) (.app1 α) fun u => .or (EqI u x) (EqI u y)) (QThm.mp w (byLogic% 3000))))))
omit hS in
theorem pack {τ : Ty} (H K T : QF V) (f n t : V τ → QF V) : QThm S (imp (imp H K) (imp (imp T (.all fun z => imp (f z) (.or (n z) (t z)))) (imp (QF.and H T) (.all fun z => imp (f z) (QF.and K (.or (n z) (QF.and H (t z)))))))) := byGuided% 500
omit hS in
theorem sum_given {τ σ : Ty} (n T : V τ → QF V) (a : V σ → V τ → QF V) (h : ∀ κ, QThm S (ex fun s => .all fun t => iff (.or (n t) (a κ t)) (a s t))) :
    QThm S (imp (ex fun κ => .all fun t => iff (T t) (a κ t)) (ex fun s => .all fun t => iff (.or (n t) (QF.and (ex fun κ => .all fun t => iff (T t) (a κ t)) (T t))) (a s t))) :=
  have m (κ : V σ) (H : QF V) : QThm S (imp (ex fun s => .all fun t => iff (.or (n t) (a κ t)) (a s t)) (imp (.all fun t => iff (T t) (a κ t)) (imp H (ex fun s => .all fun t => iff (.or (n t) (QF.and H (T t))) (a s t))))) := byGuided% 700
  have w (κ : V σ) := QThm.mp (h κ) (m κ (ex fun κ => .all fun t => iff (T t) (a κ t)))
  QThm.mp (ex_then w) (byLogic% 300)
abbrev inFamilyB (κ : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (t : V B) : QF V := Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) κ (Arg.app (.rel (.ind .ind) (.ind .ind)) t)
abbrev inFamily (κ : V (Arg.cls (.cls (.ind .ind))).ty) (t : V C) : QF V := Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) t)
end
open Given
/-- ✱61·39 -/
theorem pred_61_39 : pmHolds% q61_39 := fun {V S} hS x z y w =>
  have F (R : V B) := QThm.mp (pair_whole hS z w R) (QThm.mp (pair_whole hS x y R) (parts_of_two2 (S := S) (.app2 R) (pair x y) (pair z w)))
  byForms% hS 9 [opened% (q10_11 F)] 700
/-- ✱61·391 -/
theorem pred_61_391 : pmHolds% q61_391 := fun {V S} hS P Q => reads% hS (parts_61_391 hS P Q)
/-- ✱61·372 -/
theorem pred_61_372 : pmHolds% q61_372 := fun {V S} hS P => reads% hS (parts_61_372 hS P)
/-- ✱61·373 -/
theorem pred_61_373 : pmHolds% q61_373 := fun {V S} hS P => 
  have h := QThm.mp (parts_61_373 hS P) (QThm.mp (sum_given (fun t : V B => NoPair (.app2 t)) (fun t => TwoApart (.app2 t)) inFamilyB fun κ => given% hS (.cls (.rel (.ind .ind) (.ind .ind))) fun t : V B => .or (.all fun u => .all fun w => .neg (.app2 t u w)) (Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) κ (Arg.app (.rel (.ind .ind) (.ind .ind)) t))) (pack (S := S) _ _ (TwoApart (.app2 P)) (fun z : V B => In2 (.app2 z) (.app2 P)) (fun z => NoPair (.app2 z)) (fun z => TwoApart (.app2 z))))
  reads% hS h
/-- ✱60·391 -/
theorem pred_60_391 : pmHolds% q60_391 := fun {V S} hS α => 
  have h := QThm.mp (parts_60_391 hS α) (QThm.mp (sum_given (fun t : V C => UnitOrNone (.app1 t)) (fun t => TwoOf (.app1 t)) inFamily fun κ => given% hS (.cls (.cls (.ind .ind))) fun t : V C => .or (.or (.all fun u => .neg (.app1 t u)) (.or (QF.and (ex fun z => .app1 t z) (.all fun x => .all fun y => imp (.app1 t x) (imp (.app1 t y) (AnyKind.EqI x y)))) (QF.and (.neg (ex fun z => .app1 t z)) (ex fun z => .neg (AnyKind.EqI z z))))) (Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) t))) (pack (S := S) _ _ (TwoOf (.app1 α)) (fun z : V C => In1 (.app1 z) (.app1 α)) (fun z => UnitOrNone (.app1 z)) (fun z => TwoOf (.app1 z))))
  reads% hS h
end PM.WithoutRed

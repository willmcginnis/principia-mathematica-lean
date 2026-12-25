import PM.WithoutRed.IfItHeld
import PM.WithoutRed.Closure
import PM.Star62
import PM.Star72
/-!
  ✱62·44, ✱72·14 and ✱72·26, for predicative letters and individuals: propositions that fail in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). In the first and the last a letter is a relation between individuals and classes.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
/-- the class of the x with ψx is given -/
abbrev ClassGiven (ψ : V .ind → QF V) : QF V := ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (ψ x) (.app1 φ x)
/-- R is the relation of the x with ψx to the universal class; of the universal class to the y with ψy, and of the null class to the others -/
abbrev ToAll (ψ : V .ind → QF V) (R : V (Arg.rel (.ind .ind) (.cls (.ind .ind))).ty) : QF V := .all fun x => .all fun θ => iff (QF.and (ψ x) (.all fun y => .app1 θ y)) (Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R x (Arg.app (.cls (.ind .ind)) θ))
abbrev AllOrNone (ψ : V .ind → QF V) (R : V (Arg.rel (.cls (.ind .ind)) (.ind .ind)).ty) : QF V := .all fun θ => .all fun y => iff (.or (QF.and (ψ y) (.all fun x => .app1 θ x)) (QF.and (.neg (ψ y)) (.all fun x => .neg (.app1 θ x)))) (Arg.app (.rel (.cls (.ind .ind)) (.ind .ind)) R (Arg.app (.cls (.ind .ind)) θ) y)
include hS
theorem gives_62_44 (ψ : V .ind → QF V) (R : V (Arg.rel (.ind .ind) (.cls (.ind .ind))).ty) : QThm S (imp (pmForm% q62_44 S R) (imp (ToAll ψ R) (ClassGiven ψ))) := held% hS 9 [] 800
/-- Whatever p is, there is one class that is V if p and Λ if not. -/
theorem one_of_two (ψ : V .ind → QF V) : QThm S (.all fun y => ex fun c : V (Ty.pred1 .ind) => .all fun θ : V (Ty.pred1 .ind) => iff (.or (QF.and (ψ y) (.all fun x => .app1 θ x)) (QF.and (.neg (ψ y)) (.all fun x => .neg (.app1 θ x)))) (.all fun x => iff (.app1 θ x) (.app1 c x))) :=
  q10_11 fun y =>
  have hA (U : V (Ty.pred1 .ind)) : QThm S (imp (.all fun x => .app1 U x) (imp (ψ y) (.all fun θ : V (Ty.pred1 .ind) => iff (.or (QF.and (ψ y) (.all fun x => .app1 θ x)) (QF.and (.neg (ψ y)) (.all fun x => .neg (.app1 θ x)))) (.all fun x => iff (.app1 θ x) (.app1 U x))))) := byGuided% 600
  have hB (U : V (Ty.pred1 .ind)) : QThm S (imp (.all fun x => .neg (.app1 U x)) (imp (.neg (ψ y)) (.all fun θ : V (Ty.pred1 .ind) => iff (.or (QF.and (ψ y) (.all fun x => .app1 θ x)) (QF.and (.neg (ψ y)) (.all fun x => .neg (.app1 θ x)))) (.all fun x => iff (.app1 θ x) (.app1 U x))))) := byGuided% 600
  have l (p : QF V) (P N G : V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all fun U => imp (P U) (imp p (G U))) (imp (.all fun U => imp (N U) (imp (.neg p) (G U))) (imp (ex P) (imp (ex N) (ex G))))) := byGuided% 600
  QThm.mp (AnyKind.has_null hS.low) (QThm.mp (AnyKind.has_univ hS.low) (QThm.mp (q10_11 hB) (QThm.mp (q10_11 hA) (l _ _ _ _))))
/-- θ is V if ψy, and Λ if not -/
abbrev VorN (ψ : V .ind → QF V) (θ : V (Ty.pred1 .ind)) (y : V .ind) : QF V := .or (QF.and (ψ y) (.all fun x => .app1 θ x)) (QF.and (.neg (ψ y)) (.all fun x => .neg (.app1 θ x)))
/-- If ∈ | R is given for such an R, ψ is, as a section of it. -/
theorem from_product (ψ : V .ind → QF V) : QThm S (.all fun P : V (Ty.pred2 .ind .ind) => imp (.all fun x => .all fun y => iff (ex fun θ : V (Ty.pred1 .ind) => QF.and (.app1 θ x) (VorN ψ θ y)) (.app2 P x y)) (ClassGiven ψ)) := q10_11 fun P =>
  have h1 (U : V (Ty.pred1 .ind)) (b y : V .ind) : QThm S (imp (.all fun x => .app1 U x) (imp (ψ y) (ex fun θ : V (Ty.pred1 .ind) => QF.and (.app1 θ b) (VorN ψ θ y)))) := byForms% hS 9 [] 400
  have h2 (b y : V .ind) : QThm S (imp (ex fun θ : V (Ty.pred1 .ind) => QF.and (.app1 θ b) (VorN ψ θ y)) (ψ y)) := byForms% hS 9 [] 400
  have l (F A : V (Ty.pred1 .ind) → QF V) (p q : QF V) (h1 : ∀ U, QThm S (imp (A U) (imp p q))) (h : QThm S (ex A)) (h2 : QThm S (imp q p)) : QThm S (iff q p) :=
    QThm.mp (QThm.mp (q10_11 h1) (QThm.mp h (byLogic% 1000 : QThm S (imp (ex A) (imp (.all fun U => imp (A U) (imp p q)) (imp p q)))))) (QThm.mp h2 (byLogic% 1000))
  have m (b y : V .ind) := l (fun _ => T) (fun U => .all fun x => .app1 U x) _ _ (fun U => h1 U b y) (AnyKind.has_univ hS.low) (h2 b y)
  have w : QThm S (imp (.all fun x => .all fun y => iff (ex fun θ : V (Ty.pred1 .ind) => QF.and (.app1 θ x) (VorN ψ θ y)) (.app2 P x y)) (.all fun y => iff (ψ y) (.app2 P y y))) :=
    AnyKind.split_all fun y => QThm.mp (m y y) (byLogic% 1500)
  have r : QThm S (imp (.all fun y => iff (ψ y) (.app2 P y y)) (ClassGiven ψ)) := byForms% hS 9 [given% hS Given.kC fun y => .app2 P y y] 400
  qsyl w r
/-- If R is the relation of the referents of ∈ | R, then ∈ | R is given, or ψ is true of nothing. -/
theorem given_or_none (ψ : V .ind → QF V) : QThm S (imp (.all fun θ : V (Ty.pred1 .ind) => .all fun y => iff (VorN ψ θ y) (.all fun x => iff (.app1 θ x) (QF.and (ex fun P : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (ex fun θ : V (Ty.pred1 .ind) => QF.and (.app1 θ x) (VorN ψ θ y)) (.app2 P x y)) (ex fun χ : V (Ty.pred1 .ind) => QF.and (.app1 χ x) (VorN ψ χ y))))) (.or (ex fun P : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (ex fun θ : V (Ty.pred1 .ind) => QF.and (.app1 θ x) (VorN ψ θ y)) (.app2 P x y)) (.all fun y => .neg (ψ y)))) :=
  have h (U : V (Ty.pred1 .ind)) (y : V .ind) : QThm S (imp (.all fun x => .app1 U x) (imp (iff (VorN ψ U y) (.all fun x => iff (.app1 U x) (QF.and (ex fun P : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (ex fun θ : V (Ty.pred1 .ind) => QF.and (.app1 θ x) (VorN ψ θ y)) (.app2 P x y)) (ex fun χ : V (Ty.pred1 .ind) => QF.and (.app1 χ x) (VorN ψ χ y))))) (imp (ψ y) (ex fun P : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (ex fun θ : V (Ty.pred1 .ind) => QF.and (.app1 θ x) (VorN ψ θ y)) (.app2 P x y))))) := byForms% hS 9 [] 400
  have l (g : QF V) (A : V (Ty.pred1 .ind) → QF V) (B : V (Ty.pred1 .ind) → V .ind → QF V) (p : V .ind → QF V) : QThm S (imp (.all fun U => .all fun y => imp (A U) (imp (B U y) (imp (p y) g))) (imp (ex A) (imp (.all fun U => .all fun y => B U y) (.or g (.all fun y => .neg (p y)))))) := byGuided% 600
  QThm.mp (AnyKind.has_univ hS.low) (QThm.mp (q11_11 h) (l _ _ _ _))
theorem gives_72_26 (ψ : V .ind → QF V) (R : V (Arg.rel (.cls (.ind .ind)) (.ind .ind)).ty) : QThm S (imp (pmForm% q72_26 S R) (imp (AllOrNone ψ R) (ClassGiven ψ))) :=
  have h1 : QThm S (imp T (imp (AllOrNone ψ R) (ifPart% (pmForm% q72_26 S R)))) := held% hS 9 [one_of_two hS ψ] 600
  have h2 : QThm S (imp (thenPart% (pmForm% q72_26 S R)) (imp (AllOrNone ψ R) (ClassGiven ψ))) :=
    held% hS 9 [from_product hS ψ, given_or_none hS ψ, AnyKind.has_null hS.low] 500
  QThm.mp h2 (QThm.mp (QThm.mp T_thm h1) (byLogic% 1500))
theorem gives_72_14 (b x y : V .ind) : QThm S (imp (pmForm% q72_14 S (fun _ _ => b) x y) (IdGiven b)) := held% hS 9 [Given.two hS] 800
end
namespace Exchange
open Limit (Pt)
/-- that x is one of the aₙ, as a formula, by a function of an individual and a class -/
def isA : W23 (Ty.pred2 .ind (Ty.pred1 .ind)) := ⟨fun x _ => ∃ n, (x : Pt) = .a n, fun _ => fun h => nomatch h⟩
abbrev ψA (x : W23 .ind) : QF W23 := .app2 isA x no1B
/-- The class of the aₙ is not given. -/
theorem no_class : ¬ holds (ClassGiven ψA) := fun h => holds_ex.mp h fun ⟨φ, k⟩ => prop1 φ fun ⟨n, i⟩ =>
  have c : ¬ holds (s := false) (r := .second) (.app1 φ (.c : Pt)) := fun h => (holds_iff.mp (k (.c : Pt))).mpr h fun ⟨_, h⟩ => nomatch h
  c ((i (.id n) (Nat.le_refl n) .c (.a n) (Nat.le_refl n)).mpr ((holds_iff.mp (k (.a n : Pt))).mp fun c => c ⟨n, rfl⟩))
def toAll : W23 (Arg.rel (.ind .ind) (.cls (.ind .ind))).ty := ⟨fun x θ => holds (s := false) (r := .second) (QF.and (ψA x) (.all fun y => .app1 θ y)), fun _ => fun h => nomatch h⟩
def allOrNone : W23 (Arg.rel (.cls (.ind .ind)) (.ind .ind)).ty :=
  ⟨fun θ y => holds (s := false) (r := .second) (.or (QF.and (ψA y) (.all fun x => .app1 θ x)) (QF.and (.neg (ψA y)) (.all fun x => .neg (.app1 θ x)))), fun _ => fun h => nomatch h⟩
theorem holds_in (θ : W23 (Ty.pred1 .ind)) (f : W23 (Ty.pred1 .ind) → QF W23) : holds (Arg.el (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) θ) f) ↔ ¬¬ ∃ χ, (∀ x : W23 .ind, holds (s := false) (r := .second) (.app1 θ x) ↔ holds (s := false) (r := .second) (.app1 χ x)) ∧ holds (f χ) :=
  PStruct.holds_el (M := struct false .second) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) θ) f
theorem is_toAll : holds (ToAll ψA toAll) := fun x θ => holds_iff.mpr ⟨fun h => (holds_in θ fun χ => .app2 toAll x χ).mpr fun c => c ⟨θ, fun _ => Iff.rfl, fun c => c h⟩,
  fun h => (struct false .second).stable _ fun c => (holds_in θ fun χ => .app2 toAll x χ).mp h fun ⟨_, e, h⟩ => h fun h => c (holds_and.mpr ⟨(holds_and.mp h).1, fun y => (e y).mpr ((holds_and.mp h).2 y)⟩)⟩
theorem is_allOrNone : holds (AllOrNone ψA allOrNone) := fun θ y => holds_iff.mpr ⟨fun h => (holds_in θ fun χ => .app2 allOrNone χ y).mpr fun c => c ⟨θ, fun _ => Iff.rfl, fun c => c h⟩,
  fun h => (struct false .second).stable _ fun c => (holds_in θ fun χ => .app2 allOrNone χ y).mp h fun ⟨_, e, h⟩ => h fun h => c fun ⟨h1, h2⟩ => h
    ⟨fun k => h1 (holds_and.mpr ⟨(holds_and.mp k).1, fun x => (e x).mpr ((holds_and.mp k).2 x)⟩), fun k => h2 (holds_and.mpr ⟨(holds_and.mp k).1, fun x l => (holds_and.mp k).2 x ((e x).mp l)⟩)⟩⟩
end Exchange
open Exchange in
/-- ✱62·44 `R ⪽ ∈ . ≡ : (α) . R⃗‘α ⊂ α`: a relation of the aₙ to the universal class is contained in ∈, and R⃗‘V is not given. -/
theorem fails_62_44 : pmFails% q62_44 := fun _ hS h => no_class (refute (hS _) (letters% h W23 toAll) (gives_62_44 S23.is ψA toAll) is_toAll)
open Exchange in
/-- ✱72·26: the referent of y is V if y is an aₙ, and Λ if it is not. -/
theorem fails_72_26 : pmFails% q72_26 := fun _ hS h => no_class (refute (hS _) (letters% h W23 allOrNone) (gives_72_26 S23.is ψA allOrNone) is_allOrNone)
/-- the function of two arguments with the one value b -/
theorem const_double {V : Ty → Type} {S : Sys V} (b : V .ind) : Double (k := .ind .ind) (l := .ind .ind) (m := .ind .ind) S (fun _ _ => b) :=
  have e : QThm S (symEq (k := .ind .ind) b b) := AnyKind.idn_refl b
  ⟨fun _ _ => QThm.mp (q10_11 fun _ => iff_refl' _) (q10_24 (fun c : V .ind => .all fun x => iff (symEq (k := .ind .ind) x b) (symEq (k := .ind .ind) x c)) b), fun _ _ _ => QThm.mp e (QL.t2_02 _ _), fun _ _ _ => QThm.mp e (QL.t2_02 _ _)⟩
open Exchange in
/-- ✱72·14: a function of two individuals of which every value is b₀ -/
theorem fails_72_14 : pmFails% q72_14 := fun _ hS h => id_not_given _ (refute' (hS _) (h W23 (fun _ _ => b0) (const_double b0) b0 b0) (gives_72_14 S23.is b0 b0 b0))
end PM.WithoutRed

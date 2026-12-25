import PM.WithoutRed.SchroederBernstein
import PM.WithoutRed.IfItHeld
/-!
  The structure of two rows (PM/WithoutRed/Rows.lean): identity of individuals is given there, and one row by itself is not. So a class of relations, or of classes, may lack its sum or
  its product (docs/REDUCIBILITY_MAP_RELATIONS.md).
-/
namespace PM.WithoutRed
open QF
section
variable {V : Ty → Type}
/-- γ is a member of κ, a class of classes; R is a member of lam, a class of relations -/
abbrev InC (κ : V (Arg.cls (.cls (.ind .ind))).ty) (γ : V (Ty.pred1 .ind)) : QF V := Arg.app (.cls (.cls (.ind .ind))) κ (Arg.app (.cls (.ind .ind)) γ)
abbrev InR (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (R : V (Ty.pred2 .ind .ind)) : QF V := Arg.app (.cls (.rel (.ind .ind) (.ind .ind))) lam (Arg.app (.rel (.ind .ind) (.ind .ind)) R)
/-- the product of κ is given: `(∃φ) : (x) : γ ∈ κ . ⊃_γ . x ∈ γ : ≡ . φ!x`; the product of lam, and its sum -/
abbrev ProductGiven (κ : V (Arg.cls (.cls (.ind .ind))).ty) : QF V := ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (.all fun γ => imp (InC κ γ) (.app1 γ x)) (.app1 φ x)
abbrev ProductGiven2 (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) : QF V := ex fun φ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.all fun R => imp (InR lam R) (.app2 R x y)) (.app2 φ x y)
abbrev SumGiven2 (lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) : QF V := ex fun φ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (ex fun R => QF.and (InR lam R) (.app2 R x y)) (.app2 φ x y)
end
namespace Rows
abbrev W3 : Ty → Type := den .second
abbrev S3 : Sys W3 := sysWithin .presupposed
theorem S3.is : Presupposes .presupposed S3 := presupposes_within _
theorem refute {S : Sys W3} (hS : IndividualsOnly .second S) {p r : QF W3} (h : QThm S p) (g : QThm S3 (imp p r)) : holds r :=
  (struct .second).holds_imp.mp (sound (individualsOnly_within _) g) (sound hS h)
theorem imp_mp {p q : QF W3} (h : holds (imp p q)) : holds p → holds q := (struct .second).holds_imp.mp h
theorem holds_idn {x y : Pt} : holds (AnyKind.Idn (V := W3) x y) ↔ ¬¬ x = y := holds_ident (r := .second) (τ := .ind)
theorem id_given : holds (IdentGiven W3) := (struct .second).holds_ex.mpr fun c => c ⟨same, fun _ _ => (struct .second).holds_iff.mpr holds_idn⟩
/-- One row is not given. -/
theorem no_row (φ : W3 (Ty.pred1 .ind)) (ha : ∀ n, holds (r := .second) (.app1 φ (.a n : Pt))) (hb : ∀ n, ¬ holds (r := .second) (.app1 φ (.b n : Pt))) : False :=
  prop1 φ fun ⟨n, h⟩ => hb (n + n) ((h n (Nat.le_refl n) (.a (n + n)) (.b (n + n)) ⟨.inr (Nat.le_refl _), (cut_ge (x := .a (n + n)) (Nat.le_add_right n n)).symm⟩).mp (ha _))
theorem no_row2 (φ : W3 (Ty.pred2 .ind .ind)) (ha : ∀ n, holds (r := .second) (.app2 φ (.a n : Pt) (.a n : Pt))) (hb : ∀ n, ¬ holds (r := .second) (.app2 φ (.b n : Pt) (.b n : Pt))) : False :=
  prop2 φ fun ⟨n, h⟩ => have m : Moved n n (.a (n + n)) (.b (n + n)) := ⟨.inr (Nat.le_refl _), (cut_ge (x := .a (n + n)) (Nat.le_add_right n n)).symm⟩
    hb (n + n) ((h n (Nat.le_refl n) _ _ _ _ m m).mp (ha _))
/-! ## Classes of classes and of relations -/
/-- the class of the classes, or relations, that agree with one of which P is true -/
def Those1 (P : W3 (Ty.pred1 .ind) → Prop) : W3 (Arg.cls (.cls (.ind .ind))).ty := ⟨P, fun _ => inv_fn _⟩
def Those2 (P : W3 (Ty.pred2 .ind .ind) → Prop) : W3 (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty := ⟨P, fun _ => inv_fn _⟩
theorem in_those1 {P : W3 (Ty.pred1 .ind) → Prop} {γ : W3 (Ty.pred1 .ind)} : holds (InC (Those1 P) γ) ↔ ¬¬ ∃ θ, (∀ x : W3 .ind, holds (r := .second) (.app1 γ x) ↔ holds (r := .second) (.app1 θ x)) ∧ ¬¬ P θ :=
  PStruct.holds_el (M := struct .second) (.cls (.ind .ind)) (Arg.app (.cls (.ind .ind)) γ) fun θ => .app1 (Those1 P) θ
theorem in_those2 {P : W3 (Ty.pred2 .ind .ind) → Prop} {R : W3 (Ty.pred2 .ind .ind)} : holds (InR (Those2 P) R) ↔ ¬¬ ∃ θ, (∀ x y : W3 .ind, holds (r := .second) (.app2 R x y) ↔ holds (r := .second) (.app2 θ x y)) ∧ ¬¬ P θ :=
  PStruct.holds_el (M := struct .second) (.rel (.ind .ind) (.ind .ind)) (Arg.app (.rel (.ind .ind) (.ind .ind)) R) fun θ => .app1 (Those2 P) θ
/-! ## The classes and relations used -/
/-- all but bₙ; identity but for bₙ; aₙ to itself only -/
def allBut (n : Nat) : W3 (Ty.pred1 .ind) := ⟨fun x => (x : Pt) ≠ .b n, fun _ c => inv_eq (r := .second) (.b n) fun ⟨m, h⟩ => c ⟨m, fun p hp x y k =>
  not_congr (not_congr (not_congr ⟨fun e => pt_stable ((h p hp x y k).mp fun c => c e), fun e => pt_stable ((h p hp x y k).mpr fun c => c e)⟩))⟩⟩
theorem firm_ident (n : Nat) {p : Nat} (hp : n + 1 ≤ p) {d : Pt} (hd : ht d = n) {x x' y y' : Pt} (h : Moved (n + 1) p x x') (h' : Moved (n + 1) p y y') : (x = y ∧ x ≠ d ↔ x' = y' ∧ x' ≠ d) ∧ (x = y ∧ x = d ↔ x' = y' ∧ x' = d) :=
  have e : x = y ↔ x' = y' := by rw [h.2, h'.2]; exact cut_eq
  have f : x = d ↔ x' = d := moved_eq (hd ▸ hp) h
  ⟨and_congr e (not_congr f), and_congr e f⟩
def identBut (n : Nat) : W3 (Ty.pred2 .ind .ind) := ⟨fun x y => (x : Pt) = y ∧ (x : Pt) ≠ .b n, fun _ c => c ⟨n + 1, fun _ hp _ _ _ _ h h' => not_congr (not_congr (firm_ident n hp rfl h h').1)⟩⟩
def identAt (n : Nat) : W3 (Ty.pred2 .ind .ind) := ⟨fun x y => (x : Pt) = y ∧ (x : Pt) = .a n, fun _ c => c ⟨n + 1, fun _ hp _ _ _ _ h h' => not_congr (not_congr (firm_ident n hp rfl h h').2)⟩⟩
abbrev buts : W3 (Arg.cls (.cls (.ind .ind))).ty := Those1 fun θ => ∃ n, θ = allBut n
abbrev identButs : W3 (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty := Those2 fun θ => ∃ n, θ = identBut n
abbrev identAts : W3 (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty := Those2 fun θ => ∃ n, θ = identAt n
theorem in_buts (n : Nat) : holds (InC buts (allBut n)) := in_those1.mpr fun c => c ⟨allBut n, fun _ => Iff.rfl, fun c => c ⟨n, rfl⟩⟩
theorem in_identButs (n : Nat) : holds (InR identButs (identBut n)) := in_those2.mpr fun c => c ⟨identBut n, fun _ _ => Iff.rfl, fun c => c ⟨n, rfl⟩⟩
theorem in_identAts (n : Nat) : holds (InR identAts (identAt n)) := in_those2.mpr fun c => c ⟨identAt n, fun _ _ => Iff.rfl, fun c => c ⟨n, rfl⟩⟩
theorem but_a (m n : Nat) : holds (r := .second) (.app1 (allBut m) (.a n : Pt)) := fun c => c (fun h : Pt.a n = Pt.b m => nomatch h)
theorem identBut_a (m n : Nat) : holds (r := .second) (.app2 (identBut m) (.a n : Pt) (.a n : Pt)) := fun c => c ⟨rfl, fun h : Pt.a n = Pt.b m => nomatch h⟩
theorem identAt_b (m n : Nat) : ¬ holds (r := .second) (.app2 (identAt m) (.b n : Pt) (.b n : Pt)) := fun h => h fun c => nomatch (c.2 : Pt.b n = Pt.a m)
/-! ## The sums and products that are not given -/
theorem no_product : ¬ holds (ProductGiven (V := W3) buts) := fun h => (struct .second).holds_ex.mp h fun ⟨φ, k⟩ =>
  no_row φ (fun n => ((struct .second).holds_iff.mp (k (.a n : Pt))).mp fun γ => (struct .second).holds_imp.mpr fun m => (struct .second).stable _ fun c => in_those1.mp m fun ⟨θ, e, m⟩ => m fun ⟨_, m⟩ =>
      c ((e (.a n : Pt)).mpr (m ▸ but_a _ _)))
    fun n h => (struct .second).holds_imp.mp (((struct .second).holds_iff.mp (k (.b n : Pt))).mpr h (allBut n)) (in_buts n) fun c => c rfl
theorem no_product2 : ¬ holds (ProductGiven2 (V := W3) identButs) := fun h => (struct .second).holds_ex.mp h fun ⟨φ, k⟩ =>
  no_row2 φ (fun n => ((struct .second).holds_iff.mp (k (.a n : Pt) (.a n : Pt))).mp fun R => (struct .second).holds_imp.mpr fun m => (struct .second).stable _ fun c => in_those2.mp m fun ⟨θ, e, m⟩ => m fun ⟨_, m⟩ =>
      c ((e (.a n : Pt) (.a n : Pt)).mpr (m ▸ identBut_a _ _)))
    fun n h => (struct .second).holds_imp.mp (((struct .second).holds_iff.mp (k (.b n : Pt) (.b n : Pt))).mpr h (identBut n)) (in_identButs n) fun c => c.2 rfl
theorem no_sum2 : ¬ holds (SumGiven2 (V := W3) identAts) := fun h => (struct .second).holds_ex.mp h fun ⟨φ, k⟩ =>
  no_row2 φ (fun n => ((struct .second).holds_iff.mp (k (.a n : Pt) (.a n : Pt))).mp ((struct .second).holds_ex.mpr fun c => c ⟨identAt n, (struct .second).holds_and.mpr ⟨in_identAts n, fun c => c ⟨rfl, rfl⟩⟩⟩))
    fun n h => (struct .second).holds_ex.mp (((struct .second).holds_iff.mp (k (.b n : Pt) (.b n : Pt))).mpr h) fun ⟨_, m⟩ => have m := (struct .second).holds_and.mp m
      in_those2.mp m.1 fun ⟨θ, e, m'⟩ => m' fun ⟨p, m'⟩ => identAt_b p n (m' ▸ (e (.b n : Pt) (.b n : Pt)).mp m.2)
/-- what the members of these are -/
theorem is_identAts : holds (r := .second) (.all fun R => imp (InR identAts R) (ex fun z => .all fun x => .all fun y => iff (QF.and (AnyKind.Idn x z) (AnyKind.Idn y z)) (.app2 R x y))) := fun R => (struct .second).holds_imp.mpr fun m => (struct .second).holds_ex.mpr fun c =>
  in_those2.mp m fun ⟨θ, e, m⟩ => m fun ⟨n, m⟩ => c ⟨(.a n : Pt), fun x y => (struct .second).holds_iff.mpr (Iff.trans ⟨fun h c => holds_idn.mp ((struct .second).holds_and.mp h).1 fun h1 => holds_idn.mp ((struct .second).holds_and.mp h).2 fun h2 => c ⟨h1.trans h2.symm, h1⟩,
    fun h => (struct .second).holds_and.mpr ⟨holds_idn.mpr fun c => h fun h => c h.2, holds_idn.mpr fun c => h fun h => c (h.1.symm.trans h.2)⟩⟩ (m ▸ e x y).symm)⟩
theorem is_identBut : holds (r := .second) (.all fun x => .all fun y => imp (.app2 (identBut 0) x y) (AnyKind.Idn x y)) := fun _ _ => (struct .second).holds_imp.mpr fun h => holds_idn.mpr fun c => h fun h => c h.1
theorem is_same : holds (r := .second) (.all fun x => .all fun y => iff (AnyKind.Idn x y) (.app2 same x y)) := fun _ _ => (struct .second).holds_iff.mpr holds_idn
/-! ## The class of ✱73·8 -/
section
variable {V : Ty → Type}
/-- γ ⊂ D‘R . β − ᗡ‘R ⊂ γ . R̆“γ ⊂ γ -/
abbrev Chain (R : V (Ty.pred2 .ind .ind)) (β γ : V (Ty.pred1 .ind)) : QF V := QF.and (QF.and (.all fun x => imp (.app1 γ x) (ex fun y => .app2 R x y)) (.all fun x => imp (QF.and (.app1 β x) (.neg (ex fun z => .app2 R z x))) (.app1 γ x)))
  (.all fun x => .all fun y => imp (.app1 γ x) (imp (.app2 R x y) (.app1 γ y)))
/-- κ is the class of these -/
abbrev Chains (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Arg.cls (.cls (.ind .ind))).ty) : QF V := .all fun γ => iff (Chain R β γ) (InC κ γ)
end
end Rows
end PM.WithoutRed

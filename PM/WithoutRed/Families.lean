import PM.WithoutRed.Classes
import PM.WithoutRed.Similar
import PM.WithoutRed.TwoRows
/-!
  A second structure with the individuals of PM/WithoutRed/TwoRows.lean, a₀, a₁, a₂, … and b₀, b₁, b₂, …: one for the systems in which classes and relations of
  individuals may stand for the arguments of predicative functions (docs/SCHROEDER_BERNSTEIN.md). PM/WithoutRed/SchroederBernsteinClasses.lean shows with it that ✱73·88 fails in them too.

  Those systems grant F!{x̂(xRy)} as a function of y, for every predicative F and R, and much else of the kind (`ClassForm`, PM/WithoutRed/Classes.lean). In the
  structure of PM/WithoutRed/Rows.lean every function of classes is predicative, and F!{x̂(xRy)} could be true of the aₙ and of nothing else. So there have to be fewer here.

  The structure. A statement P(x, y, …) about k individuals is firm (`Firm`) if, for some n and every p ≥ n, it keeps its value when the two rows are exchanged from the number
  p on, provided that none of the k individuals has a number from p to p + n − 1. A family of classes, one class θᵥ for each choice v of k individuals, is allowed if z ∈ θᵥ is firm as a
  statement about z and v; and so for relations. Of things of other types only constant families are allowed (`Dom.fam`). A predicative function is one that makes a firm statement of every allowed
  family of arguments, and has the same value for functions that are true of the same things (`Ok1`, `Ok2`). So the statement F!{x̂(xRy)} is firm because the classes x̂(xRy) are an allowed family; and firm
  statements are closed under ∼, ∨ and quantifiers over individuals. In this way everything that the systems grant has the values of a function of the structure (`classForm_good`, `mc_firm`, `sound`).

  The relation sm is given in it (`given_sim`). For if v is exchanged for v′, the members of an allowed family θᵥ are exchanged with it (`exchanged`), and if a predicative relation correlates two classes,
  the relation that comes of it by the exchange correlates what they become, and is predicative.
-/
namespace PM
namespace WithoutRed
open QF
namespace Families
open Rows (Pt ht other cut Clear cut_lt cut_ge cut_cut ht_cut eq_even cut_eq pt_stable)

/-! ## Firm statements about k individuals -/
/-- k individuals -/
def Pts : Nat → Type
  | 0 => Unit
  | k + 1 => Pt × Pts k
def Pts.get : {k : Nat} → Pos k → Pts k → Pt
  | _ + 1, none, v => v.1
  | _ + 1, some i, v => Pts.get i v.2
theorem pair_eq {k : Nat} {x y : Pt} {v w : Pts k} (h : x = y) (h' : v = w) : ((x, v) : Pts (k + 1)) = (y, w) := h ▸ h' ▸ rfl
/-- the rows exchanged from the number p on -/
def Pts.cut (p : Nat) : {k : Nat} → Pts k → Pts k
  | 0, _ => ()
  | _ + 1, v => (Rows.cut p v.1, Pts.cut p v.2)
/-- none of them has a number from p to p + n − 1 -/
def Pts.Clear (n p : Nat) : {k : Nat} → Pts k → Prop
  | 0, _ => True
  | _ + 1, v => Rows.Clear n p v.1 ∧ Pts.Clear n p v.2
theorem Pts.Clear.less {m n p : Nat} (hm : m ≤ n) : {k : Nat} → {v : Pts k} → v.Clear n p → v.Clear m p
  | 0, _, _ => trivial
  | _ + 1, _, h => ⟨h.1.less hm, h.2.less hm⟩
theorem Pts.Clear.high {n p : Nat} : {k : Nat} → {v : Pts k} → v.Clear (n + n) p → v.Clear n (p + n) ∧ v.cut (p + n) = v.cut p
  | 0, _, _ => ⟨trivial, rfl⟩
  | _ + 1, _, h => ⟨⟨h.1.high, h.2.high.1⟩, pair_eq h.1.cut_high h.2.high.2⟩
theorem Pts.get_clear {n p : Nat} : {k : Nat} → (i : Pos k) → {v : Pts k} → v.Clear n p → Rows.Clear n p (v.get i)
  | _ + 1, none, _, h => h.1
  | _ + 1, some i, _, h => Pts.get_clear i h.2
theorem Pts.get_cut {p : Nat} : {k : Nat} → (i : Pos k) → (v : Pts k) → (v.cut p).get i = Rows.cut p (v.get i)
  | _ + 1, none, _ => rfl
  | _ + 1, some i, v => Pts.get_cut i v.2
theorem Pts.Clear.cut {n p : Nat} : {k : Nat} → {v : Pts k} → v.Clear n p → (v.cut p).Clear n p
  | 0, _, _ => trivial
  | _ + 1, _, h => ⟨h.1.cut, h.2.cut⟩
theorem Pts.cut_cut (p : Nat) : {k : Nat} → (v : Pts k) → (v.cut p).cut p = v
  | 0, _ => rfl
  | _ + 1, v => pair_eq (Rows.cut_cut p v.1) (Pts.cut_cut p v.2)
/-- For some n and every p from n on, P keeps its value under the exchange from p on, for individuals that are clear of the gap of n numbers. -/
def Firm {k : Nat} (P : Pts k → Prop) : Prop := ¬¬ ∃ n, ∀ p, n ≤ p → ∀ v, v.Clear n p → (P v ↔ P (v.cut p))
section
variable {k : Nat} {P Q : Pts k → Prop}
theorem Firm.const (p : Prop) : Firm fun _ : Pts k => p := fun c => c ⟨0, fun _ _ _ _ => Iff.rfl⟩
theorem Firm.congr (h : ∀ v, P v ↔ Q v) (k : Firm P) : Firm Q := fun c => k fun ⟨n, k⟩ => c ⟨n, fun p hp v hv => (h v).symm.trans ((k p hp v hv).trans (h _))⟩
theorem Firm.not (h : Firm P) : Firm fun v => ¬ P v := fun c => h fun ⟨n, h⟩ => c ⟨n, fun p hp v hv => not_congr (h p hp v hv)⟩
theorem Firm.two {F : Prop → Prop → Prop} (hF : ∀ {p p' q q' : Prop}, (p ↔ p') → (q ↔ q') → (F p q ↔ F p' q')) (h : Firm P) (h' : Firm Q) : Firm fun v => F (P v) (Q v) :=
  fun c => h fun ⟨n, h⟩ => h' fun ⟨m, h'⟩ => c ⟨n + m, fun p hp v hv => hF (h p (Nat.le_trans (Nat.le_add_right _ _) hp) v (hv.less (Nat.le_add_right _ _)))
    (h' p (Nat.le_trans (Nat.le_add_left _ _) hp) v (hv.less (Nat.le_add_left _ _)))⟩
theorem Firm.and (h : Firm P) (h' : Firm Q) : Firm fun v => P v ∧ Q v := .two and_congr h h'
theorem Firm.imp (h : Firm P) (h' : Firm Q) : Firm fun v => P v → Q v := .two (F := fun p q => p → q) (fun h k => imp_congr h k) h h'
theorem Firm.iff (h : Firm P) (h' : Firm Q) : Firm fun v => P v ↔ Q v := .two PStruct.iff_both h h'
/-- One half of the gap, doubled, does not contain the number of z; and the exchange may begin there. -/
theorem Firm.all {P : Pts (k + 1) → Prop} (h : Firm P) : Firm fun v => ∀ z, P (z, v) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n + n, fun p hp v hv =>
    have hp : n ≤ p := Nat.le_trans (Nat.le_add_right _ _) hp
    have hq : n ≤ p + n := Nat.le_trans hp (Nat.le_add_right _ _)
    have ⟨high, e⟩ := hv.high
    have below {z : Pt} (i : ht z < p + n) : P (z, v) ↔ P (z, v.cut p) := by
      have k := h (p + n) hq (z, v) ⟨.inl i, high⟩
      have e' : Pts.cut (k := _ + 1) (p + n) (z, v) = (z, v.cut p) := pair_eq (cut_lt i) e
      rw [e'] at k
      exact k
    have above {z : Pt} (i : p + n ≤ ht z) : P (z, v) ↔ P (cut p z, v.cut p) := h p hp (z, v) ⟨.inr i, hv.less (Nat.le_add_right n n)⟩
    ⟨fun k z => match Nat.lt_or_ge (ht z) (p + n) with
      | .inl i => (below i).mp (k z)
      | .inr i => (cut_cut p z) ▸ (above ((ht_cut p z).symm ▸ i)).mp (k (cut p z)),
     fun k z => match Nat.lt_or_ge (ht z) (p + n) with
      | .inl i => (below i).mpr (k z)
      | .inr i => (above i).mpr (k (cut p z))⟩⟩
theorem Firm.ex {P : Pts (k + 1) → Prop} (h : Firm P) : Firm fun v => ¬¬ ∃ z, P (z, v) :=
  .congr (P := fun v => ¬ ∀ z, ¬ P (z, v)) (fun _ => ⟨fun h c => h fun z k => c ⟨z, k⟩, fun h c => h fun ⟨z, k⟩ => c z k⟩) h.not.all.not
end
/-- x is one of the k individuals, or does not depend on them. -/
def View {k : Nat} (x : Pts k → Pt) : Prop := (∃ c, ∀ v, x v = c) ∨ ∃ i, ∀ v, x v = v.get i
/-- σ v consists of some of the individuals v and of fixed ones. -/
def Subst {j k : Nat} (σ : Pts j → Pts k) : Prop := ∀ i : Pos k, View fun v => (σ v).get i
theorem View.fst {k : Nat} : View fun v : Pts (k + 1) => v.1 := .inr ⟨none, fun _ => rfl⟩
theorem View.const {k : Nat} (c : Pt) : View fun _ : Pts k => c := .inl ⟨c, fun _ => rfl⟩
theorem View.snd {k : Nat} {x : Pts k → Pt} : View x → View fun v : Pts (k + 1) => x v.2
  | .inl ⟨c, h⟩ => .inl ⟨c, fun v => h v.2⟩
  | .inr ⟨i, h⟩ => .inr ⟨some i, fun v => h v.2⟩
theorem View.subst {j k : Nat} {σ : Pts j → Pts k} (hσ : Subst σ) {x : Pts k → Pt} : View x → View fun v => x (σ v)
  | .inl ⟨c, h⟩ => .inl ⟨c, fun v => h (σ v)⟩
  | .inr ⟨i, h⟩ => match hσ i with
    | .inl ⟨c, k⟩ => .inl ⟨c, fun v => (h (σ v)).trans (k v)⟩
    | .inr ⟨j, k⟩ => .inr ⟨j, fun v => (h (σ v)).trans (k v)⟩
theorem Subst.id {k : Nat} : Subst fun v : Pts k => v := fun i => .inr ⟨i, fun _ => rfl⟩
theorem Subst.snd {j k : Nat} {σ : Pts j → Pts k} (h : Subst σ) : Subst fun v : Pts (j + 1) => σ v.2 := fun i => (h i).snd
theorem Subst.cons {j k : Nat} {x : Pts j → Pt} {σ : Pts j → Pts k} (hx : View x) (h : Subst σ) : Subst (k := k + 1) fun v => (x v, σ v)
  | none => hx
  | some i => h i
theorem Subst.nil {j : Nat} : Subst (k := 0) fun _ : Pts j => () := fun i => nomatch i
theorem Subst.const {j : Nat} : {k : Nat} → (u : Pts k) → Subst fun _ : Pts j => u := fun u i => .const (u.get i)
theorem View.keeps {j : Nat} {x : Pts j → Pt} : View x → ∃ m, ∀ n p, m ≤ p → ∀ v, v.Clear n p → Rows.Clear n p (x v) ∧ cut p (x v) = x (v.cut p)
  | .inl ⟨c, h⟩ => ⟨ht c + 1, fun _ _ hp v _ => ⟨h v ▸ .inl hp, (congrArg _ (h v)).trans ((cut_lt hp).trans (h _).symm)⟩⟩
  | .inr ⟨i, h⟩ => ⟨0, fun _ p _ v hv => ⟨h v ▸ v.get_clear i hv, (congrArg _ (h v)).trans ((v.get_cut i).symm.trans (h (v.cut p)).symm)⟩⟩
theorem Subst.keeps {j : Nat} : {k : Nat} → {σ : Pts j → Pts k} → Subst σ → ∃ m, ∀ n p, m ≤ p → ∀ v, v.Clear n p → (σ v).Clear n p ∧ (σ v).cut p = σ (v.cut p)
  | 0, _, _ => ⟨0, fun _ _ _ _ _ => ⟨trivial, rfl⟩⟩
  | _ + 1, _, h =>
    have ⟨m, k⟩ := (h none).keeps
    have ⟨m', k'⟩ := Subst.keeps fun i => h (some i)
    ⟨m + m', fun n p hp v hv =>
      have a := k n p (Nat.le_trans (Nat.le_add_right _ _) hp) v hv
      have b := k' n p (Nat.le_trans (Nat.le_add_left _ _) hp) v hv
      ⟨⟨a.1, b.1⟩, pair_eq a.2 b.2⟩⟩
theorem Firm.subst {j k : Nat} {P : Pts k → Prop} (h : Firm P) {σ : Pts j → Pts k} (hσ : Subst σ) : Firm fun v => P (σ v) :=
  have ⟨m, k⟩ := hσ.keeps
  fun c => h fun ⟨n, h⟩ => c ⟨n + m, fun p hp v hv =>
    have a := k n p (Nat.le_trans (Nat.le_add_left _ _) hp) v (hv.less (Nat.le_add_right _ _))
    (h p (Nat.le_trans (Nat.le_add_right _ _) hp) (σ v) a.1).trans (a.2 ▸ Iff.rfl)⟩
/-- x = y is firm. -/
theorem firm_eq : Firm fun v : Pts 2 => v.1 = v.2.1 := fun c => c ⟨0, fun _ _ _ _ => cut_eq⟩

/-! ## The structure -/
set_option genInjectivity false in
/-- The values of a type; whether they are the individuals; which have the same values; and which families of them, with k individuals for their places, are allowed. -/
structure Dom where
  T : Type
  pts : Option (Pt → T)
  eqv : T → T → Prop
  fam : (k : Nat) → (Pts k → T) → Prop
def Const {k : Nat} {T : Type} (F : Pts k → T) : Prop := ∃ c, ∀ v, F v = c
/-- What a predicative function of one argument satisfies: it has the same value for arguments with the same values, and makes a firm statement of every allowed family; -/
def Ok1 (A : Dom) (f : A.T → Prop) : Prop := (∀ x y, A.eqv x y → (¬¬ f x ↔ ¬¬ f y)) ∧ ∀ (k : Nat) (x : Pts k → A.T), A.fam k x → Firm fun v => ¬¬ f (x v)
/-- and one of two. -/
def Ok2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := (∀ x x' y y', A.eqv x x' → B.eqv y y' → (¬¬ f x y ↔ ¬¬ f x' y')) ∧
  ∀ (k : Nat) (x : Pts k → A.T) (y : Pts k → B.T), A.fam k x → B.fam k y → Firm fun v => ¬¬ f (x v) (y v)
/-- The families of predicative classes of individuals are those for which `z ∈ F v` is firm in z and v; of other functions of one argument, the constant ones; -/
def fam1 {A T : Type} (e : Option (Pt → A)) (m : Nat) (ap : T → A → Prop) (k : Nat) (F : Pts k → T) : Prop := match e, m with
  | some e, 0 => Firm fun v : Pts (k + 1) => ¬¬ ap (F v.2) (e v.1)
  | some _, _ + 1 => Const F
  | none, _ => Const F
/-- and so for two. -/
def fam2 {A B T : Type} (e : Option (Pt → A)) (e' : Option (Pt → B)) (m : Nat) (ap : T → A → B → Prop) (k : Nat) (F : Pts k → T) : Prop := match e, e', m with
  | some e, some e', 0 => Firm fun v : Pts (k + 2) => ¬¬ ap (F v.2.2) (e v.1) (e' v.2.1)
  | some _, some _, _ + 1 => Const F
  | some _, none, _ => Const F
  | none, _, _ => Const F
def dom : Ty → Dom
  | .ind => ⟨Pt, some fun x => x, fun x y => x = y, fun _ x => View x⟩
  | .fn1 a m => ⟨{ f : (dom a).T → Prop // m = 0 → Ok1 (dom a) f }, none, fun f g => ∀ x, ¬¬ f.1 x ↔ ¬¬ g.1 x, fam1 (dom a).pts m fun f x => f.1 x⟩
  | .fn2 a b m => ⟨{ f : (dom a).T → (dom b).T → Prop // m = 0 → Ok2 (dom a) (dom b) f }, none, fun f g => ∀ x y, ¬¬ f.1 x y ↔ ¬¬ g.1 x y,
      fam2 (dom a).pts (dom b).pts m fun f x y => f.1 x y⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a m} f x := Subtype.val (p := fun f : (dom a).T → Prop => m = 0 → Ok1 (dom a) f) f x
  ap2 {a b m} f x y := Subtype.val (p := fun f : (dom a).T → (dom b).T → Prop => m = 0 → Ok2 (dom a) (dom b) f) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
/-- x and y are true of the same things, or, if they are individuals, the same. -/
abbrev Eqv {a : Ty} (x y : den a) : Prop := (dom a).eqv x y
abbrev Fam {a : Ty} {k : Nat} (x : Pts k → den a) : Prop := (dom a).fam k x
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) : Ok1 (dom a) (struct.ap1 f) := Subtype.property (p := fun f : (dom a).T → Prop => 0 = 0 → Ok1 (dom a) f) f rfl
theorem prop2 {a b : Ty} (f : den (Ty.pred2 a b)) : Ok2 (dom a) (dom b) (struct.ap2 f) :=
  Subtype.property (p := fun f : (dom a).T → (dom b).T → Prop => 0 = 0 → Ok2 (dom a) (dom b) f) f rfl
theorem Eqv.refl : {a : Ty} → (x : den a) → Eqv x x
  | .ind, _ => rfl
  | .fn1 _ _, _ => fun _ => Iff.rfl
  | .fn2 _ _ _, _ => fun _ _ => Iff.rfl
theorem Eqv.symm : {a : Ty} → {x y : den a} → Eqv x y → Eqv y x
  | .ind, _, _, h => Eq.symm (α := Pt) h
  | .fn1 _ _, _, _, h => fun x => (h x).symm
  | .fn2 _ _ _, _, _, h => fun x y => (h x y).symm
theorem Eqv.trans : {a : Ty} → {x y z : den a} → Eqv x y → Eqv y z → Eqv x z
  | .ind, _, _, _, h, k => Eq.trans (α := Pt) h k
  | .fn1 _ _, _, _, _, h, k => fun x => (h x).trans (k x)
  | .fn2 _ _ _, _, _, _, h, k => fun x y => (h x y).trans (k x y)
theorem Eqv.stable : {a : Ty} → {x y : den a} → ¬¬ Eqv x y → Eqv x y
  | .ind, _, _, h => pt_stable h
  | .fn1 _ _, _, _, h => fun x => ⟨fun k c => h fun h => (h x).mp k c, fun k c => h fun h => (h x).mpr k c⟩
  | .fn2 _ _ _, _, _, h => fun x y => ⟨fun k c => h fun h => (h x y).mp k c, fun k c => h fun h => (h x y).mpr k c⟩
/-- What does not depend on the places is an allowed family. -/
theorem fam_const {k : Nat} : (a : Ty) → (c : den a) → Fam fun _ : Pts k => c
  | .ind, c => .const c
  | .fn1 .ind 0, c => (prop1 c).2 (k + 1) (fun v => v.1) .fst
  | .fn1 .ind (_ + 1), c => ⟨c, fun _ => rfl⟩
  | .fn1 (.fn1 _ _) _, c => ⟨c, fun _ => rfl⟩
  | .fn1 (.fn2 _ _ _) _, c => ⟨c, fun _ => rfl⟩
  | .fn2 .ind .ind 0, c => (prop2 c).2 (k + 2) (fun v => v.1) (fun v => v.2.1) .fst View.fst.snd
  | .fn2 .ind .ind (_ + 1), c => ⟨c, fun _ => rfl⟩
  | .fn2 .ind (.fn1 _ _) _, c => ⟨c, fun _ => rfl⟩
  | .fn2 .ind (.fn2 _ _ _) _, c => ⟨c, fun _ => rfl⟩
  | .fn2 (.fn1 _ _) _ _, c => ⟨c, fun _ => rfl⟩
  | .fn2 (.fn2 _ _ _) _ _, c => ⟨c, fun _ => rfl⟩
theorem fam_subst {j k : Nat} {σ : Pts j → Pts k} (hσ : Subst σ) : (a : Ty) → (x : Pts k → den a) → Fam x → Fam fun v => x (σ v)
  | .ind, _, h => View.subst hσ h
  | .fn1 .ind 0, _, h => Firm.subst h (σ := fun v : Pts (j + 1) => ((v.1, σ v.2) : Pts (k + 1))) (.cons .fst hσ.snd)
  | .fn1 .ind (_ + 1), _, ⟨c, h⟩ => ⟨c, fun v => h (σ v)⟩
  | .fn1 (.fn1 _ _) _, _, ⟨c, h⟩ => ⟨c, fun v => h (σ v)⟩
  | .fn1 (.fn2 _ _ _) _, _, ⟨c, h⟩ => ⟨c, fun v => h (σ v)⟩
  | .fn2 .ind .ind 0, _, h => Firm.subst h (σ := fun v : Pts (j + 2) => ((v.1, v.2.1, σ v.2.2) : Pts (k + 2))) (.cons .fst (.cons View.fst.snd hσ.snd.snd))
  | .fn2 .ind .ind (_ + 1), _, ⟨c, h⟩ => ⟨c, fun v => h (σ v)⟩
  | .fn2 .ind (.fn1 _ _) _, _, ⟨c, h⟩ => ⟨c, fun v => h (σ v)⟩
  | .fn2 .ind (.fn2 _ _ _) _, _, ⟨c, h⟩ => ⟨c, fun v => h (σ v)⟩
  | .fn2 (.fn1 _ _) _ _, _, ⟨c, h⟩ => ⟨c, fun v => h (σ v)⟩
  | .fn2 (.fn2 _ _ _) _ _, _, ⟨c, h⟩ => ⟨c, fun v => h (σ v)⟩
/-- An allowed family of functions makes a firm statement of an allowed family of arguments. -/
theorem app1_const {k : Nat} {a : Ty} {F : Pts k → den (Ty.pred1 a)} (h : Const F) {X : Pts k → den a} (hX : Fam X) : Firm fun v => ¬¬ struct.ap1 (F v) (X v) :=
  have ⟨c, h⟩ := h
  .congr (fun v => h v ▸ Iff.rfl) ((prop1 c).2 k X hX)
theorem app1_firm {k : Nat} : {a : Ty} → {F : Pts k → den (Ty.pred1 a)} → Fam F → {X : Pts k → den a} → Fam X → Firm fun v => ¬¬ struct.ap1 (F v) (X v)
  | .ind, _, h, X, hX => Firm.subst h (σ := fun v => ((X v, v) : Pts (k + 1))) (.cons hX .id)
  | .fn1 _ _, _, h, _, hX => app1_const h hX
  | .fn2 _ _ _, _, h, _, hX => app1_const h hX
theorem app2_const {k : Nat} {a b : Ty} {F : Pts k → den (Ty.pred2 a b)} (h : Const F) {X : Pts k → den a} (hX : Fam X) {Y : Pts k → den b} (hY : Fam Y) :
    Firm fun v => ¬¬ struct.ap2 (F v) (X v) (Y v) :=
  have ⟨c, h⟩ := h
  .congr (fun v => h v ▸ Iff.rfl) ((prop2 c).2 k X Y hX hY)
theorem app2_firm {k : Nat} : {a b : Ty} → {F : Pts k → den (Ty.pred2 a b)} → Fam F → {X : Pts k → den a} → Fam X → {Y : Pts k → den b} → Fam Y →
    Firm fun v => ¬¬ struct.ap2 (F v) (X v) (Y v)
  | .ind, .ind, _, h, X, hX, Y, hY => Firm.subst h (σ := fun v => ((X v, Y v, v) : Pts (k + 2))) (.cons hX (.cons hY .id))
  | .ind, .fn1 _ _, _, h, _, hX, _, hY => app2_const h hX hY
  | .ind, .fn2 _ _ _, _, h, _, hX, _, hY => app2_const h hX hY
  | .fn1 _ _, _, _, h, _, hX, _, hY => app2_const h hX hY
  | .fn2 _ _ _, _, _, h, _, hX, _, hY => app2_const h hX hY
/-- A family of functions that are not predicative is constant. -/
theorem fam_high1 {k m : Nat} : {a : Ty} → {F : Pts k → den (.fn1 a (m + 1))} → Fam F → Const F
  | .ind, _, h => h
  | .fn1 _ _, _, h => h
  | .fn2 _ _ _, _, h => h
theorem fam_high2 {k m : Nat} : {a b : Ty} → {F : Pts k → den (.fn2 a b (m + 1))} → Fam F → Const F
  | .ind, .ind, _, h => h
  | .ind, .fn1 _ _, _, h => h
  | .ind, .fn2 _ _ _, _, h => h
  | .fn1 _ _, _, _, h => h
  | .fn2 _ _ _, _, _, h => h

/-! ## Formulas with classes and relations for arguments -/
theorem nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
/-- g{ẑψz}, by ✱20·01, and g{ẑŵψ(z, w)}, by ✱21·01 -/
theorem cls_iff (ψ : den .ind → QF den) (g : den (Ty.pred1 .ind) → QF den) : holds (cls ψ g) ↔ ¬¬ ∃ θ, (∀ z, holds (.app1 θ z) ↔ holds (ψ z)) ∧ holds (g θ) :=
  struct.holds_ex.trans (not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans (and_congr (forall_congr' fun _ => struct.holds_iff) Iff.rfl))))
theorem rel_iff (ψ : den .ind → den .ind → QF den) (g : den (Ty.pred2 .ind .ind) → QF den) :
    holds (rel ψ g) ↔ ¬¬ ∃ ρ, (∀ z w, holds (.app2 ρ z w) ↔ holds (ψ z w)) ∧ holds (g ρ) :=
  struct.holds_ex.trans (not_congr (not_congr (exists_congr fun _ => struct.holds_and.trans (and_congr (forall_congr' fun _ => forall_congr' fun _ => struct.holds_iff) Iff.rfl))))
section
variable {Γ : List Ty} {a b : Ty}
def EqvE (e e' : Env den Γ) : Prop := ∀ (a : Ty) (i : Place Γ a), Eqv (i.get e) (i.get e')
def FamE {k : Nat} (e : Pts k → Env den Γ) : Prop := ∀ (a : Ty) (i : Place Γ a), Fam fun v => i.get (e v)
theorem EqvE.refl (e : Env den Γ) : EqvE e e := fun _ i => .refl (i.get e)
theorem EqvE.nil : EqvE (Γ := []) () () := fun _ i => nomatch i
theorem EqvE.cons {e e' : Env den Γ} {x y : den a} (h : Eqv x y) (k : EqvE e e') : EqvE (Γ := a :: Γ) (x, e) (y, e')
  | _, .z => h
  | _, .s i => k _ i
theorem FamE.const {k : Nat} (e : Env den Γ) : FamE fun _ : Pts k => e := fun _ i => fam_const _ (i.get e)
theorem FamE.nil {k : Nat} : FamE (Γ := []) fun _ : Pts k => () := fun _ i => nomatch i
theorem FamE.cons {k : Nat} {x : Pts k → den a} {e : Pts k → Env den Γ} (h : Fam x) (h' : FamE e) : FamE (Γ := a :: Γ) fun v => (x v, e v)
  | _, .z => h
  | _, .s i => h' _ i
theorem FamE.subst {j k : Nat} {σ : Pts j → Pts k} (hσ : Subst σ) {e : Pts k → Env den Γ} (h : FamE e) : FamE fun v => e (σ v) := fun _ i => fam_subst hσ _ _ (h _ i)
/-- φ has the same value for things with the same values, and makes a firm statement of every allowed family of values for its places. -/
def Good (φ : Env den Γ → QF den) : Prop := (∀ e e', EqvE e e' → (holds (φ e) ↔ holds (φ e'))) ∧ ∀ (k : Nat) (e : Pts k → Env den Γ), FamE e → Firm fun v => holds (φ (e v))
theorem Good.nothing {φ : Env den Γ → QF den} (p : Prop) (h : ∀ e, holds (φ e) ↔ p) : Good φ := ⟨fun e e' _ => (h e).trans (h e').symm, fun _ e _ => .congr (fun v => (h (e v)).symm) (.const p)⟩
theorem spot_eqv {X : Env den Γ → den a} (h : Spot den Γ a X) {e e' : Env den Γ} (k : EqvE e e') : Eqv (X e) (X e') := by
  cases h with
  | const c => exact .refl c
  | place i => exact k _ i
theorem spot_fam {X : Env den Γ → den a} (h : Spot den Γ a X) {k : Nat} {e : Pts k → Env den Γ} (he : FamE e) : Fam fun v => X (e v) := by
  cases h with
  | const c => exact fam_const _ c
  | place i => exact he _ i
/-- the class ẑφ(z, e), and the relation ẑŵφ(z, w, e), as functions of the structure -/
def clsOf (φ : Env den (.ind :: Γ) → QF den) (h : Good φ) (e : Env den Γ) : den (Ty.pred1 .ind) := ⟨fun z => holds (φ (z, e)), fun _ =>
  ⟨fun x y k => not_congr (not_congr (h.1 (x, e) (y, e) (.cons (a := .ind) k (.refl e)))),
   fun k x hx => .congr (fun _ => nn _) (h.2 k (fun v => (x v, e)) (.cons (a := .ind) hx (.const e)))⟩⟩
def relOf (φ : Env den (.ind :: .ind :: Γ) → QF den) (h : Good φ) (e : Env den Γ) : den (Ty.pred2 .ind .ind) := ⟨fun z w => holds (φ (z, w, e)), fun _ =>
  ⟨fun x x' y y' k k' => not_congr (not_congr (h.1 (x, y, e) (x', y', e) (.cons (a := .ind) k (.cons (a := .ind) k' (.refl e))))),
   fun k x y hx hy => .congr (fun _ => nn _) (h.2 k (fun v => (x v, y v, e)) (.cons (a := .ind) hx (.cons (a := .ind) hy (.const e))))⟩⟩
/-- What the argument A stands for, when its places are filled with e -/
def val : {a : Ty} → (A : Filler den Γ a) → (∀ φ, A.Cls φ → Good φ) → (∀ φ, A.Rel φ → Good φ) → Env den Γ → den a
  | _, .spot X _, _, _ => X
  | _, .cls φ, h, _ => clsOf φ (h φ rfl)
  | _, .rel φ, _, h => relOf φ (h φ rfl)
theorem val_eqv : {a : Ty} → (A : Filler den Γ a) → (h : ∀ φ, A.Cls φ → Good φ) → (h' : ∀ φ, A.Rel φ → Good φ) → {e e' : Env den Γ} → EqvE e e' → Eqv (val A h h' e) (val A h h' e')
  | _, .spot _ hX, _, _, _, _, k => spot_eqv hX k
  | _, .cls φ, h, _, e, e', k => fun z => not_congr (not_congr ((h φ rfl).1 (z, e) (z, e') (.cons (.refl (a := .ind) z) k)))
  | _, .rel φ, _, h, e, e', k => fun z w => not_congr (not_congr ((h φ rfl).1 (z, w, e) (z, w, e') (.cons (.refl (a := .ind) z) (.cons (.refl (a := .ind) w) k))))
theorem val_fam : {a : Ty} → (A : Filler den Γ a) → (h : ∀ φ, A.Cls φ → Good φ) → (h' : ∀ φ, A.Rel φ → Good φ) → {k : Nat} → {e : Pts k → Env den Γ} → FamE e → Fam fun v => val A h h' (e v)
  | _, .spot _ hX, _, _, _, _, he => spot_fam hX he
  | _, .cls φ, h, _, k, e, he => Firm.congr (fun _ => nn _) ((h φ rfl).2 (k + 1) (fun v => (v.1, e v.2)) (.cons (a := .ind) .fst (he.subst Subst.id.snd)))
  | _, .rel φ, _, h, k, e, he => Firm.congr (fun _ => nn _) ((h φ rfl).2 (k + 2) (fun v => (v.1, v.2.1, e v.2.2))
      (.cons (a := .ind) .fst (.cons (a := .ind) View.fst.snd (he.subst Subst.id.snd.snd))))
/-- What is said of the argument is said of that. -/
theorem put_val : {a : Ty} → (A : Filler den Γ a) → (h : ∀ φ, A.Cls φ → Good φ) → (h' : ∀ φ, A.Rel φ → Good φ) → (g : den a → QF den) → (∀ x y, Eqv x y → (holds (g x) ↔ holds (g y))) →
    (e : Env den Γ) → (holds (A.put g e) ↔ holds (g (val A h h' e)))
  | _, .spot _ _, _, _, _, _, _ => Iff.rfl
  | _, .cls φ, h, _, _, hg, e => (cls_iff _ _).trans
      ⟨fun k => struct.stable _ fun c => k fun ⟨_, i, k⟩ => c ((hg _ _ fun z => (i z).trans (nn _)).mp k), fun k c => c ⟨clsOf φ (h φ rfl) e, fun _ => (nn _).symm, k⟩⟩
  | _, .rel φ, _, h, _, hg, e => (rel_iff _ _).trans
      ⟨fun k => struct.stable _ fun c => k fun ⟨_, i, k⟩ => c ((hg _ _ fun z w => (i z w).trans (nn _)).mp k), fun k c => c ⟨relOf φ (h φ rfl) e, fun _ _ => (nn _).symm, k⟩⟩
theorem good_app1 {F : Env den Γ → den (Ty.pred1 a)} {X : Env den Γ → den a} (hF : ∀ {e e'}, EqvE e e' → Eqv (F e) (F e')) (hF' : ∀ {k : Nat} {e : Pts k → Env den Γ}, FamE e → Fam fun v => F (e v))
    (hX : ∀ {e e'}, EqvE e e' → Eqv (X e) (X e')) (hX' : ∀ {k : Nat} {e : Pts k → Env den Γ}, FamE e → Fam fun v => X (e v)) : Good fun e => .app1 (F e) (X e) :=
  ⟨fun e e' k => (hF k (X e)).trans ((prop1 (F e')).1 _ _ (hX k)), fun _ _ he => app1_firm (hF' he) (hX' he)⟩
theorem good_app2 {F : Env den Γ → den (Ty.pred2 a b)} {X : Env den Γ → den a} {Y : Env den Γ → den b} (hF : ∀ {e e'}, EqvE e e' → Eqv (F e) (F e'))
    (hF' : ∀ {k : Nat} {e : Pts k → Env den Γ}, FamE e → Fam fun v => F (e v)) (hX : ∀ {e e'}, EqvE e e' → Eqv (X e) (X e')) (hX' : ∀ {k : Nat} {e : Pts k → Env den Γ}, FamE e → Fam fun v => X (e v))
    (hY : ∀ {e e'}, EqvE e e' → Eqv (Y e) (Y e')) (hY' : ∀ {k : Nat} {e : Pts k → Env den Γ}, FamE e → Fam fun v => Y (e v)) : Good fun e => .app2 (F e) (X e) (Y e) :=
  ⟨fun e e' k => (hF k (X e) (Y e)).trans ((prop2 (F e')).1 _ _ _ _ (hX k) (hY k)), fun _ _ he => app2_firm (hF' he) (hX' he) (hY' he)⟩
theorem Good.congr {φ χ : Env den Γ → QF den} (h : ∀ e, holds (φ e) ↔ holds (χ e)) (k : Good φ) : Good χ :=
  ⟨fun e e' i => (h e).symm.trans ((k.1 e e' i).trans (h e')), fun j e he => .congr (fun v => h (e v)) (k.2 j e he)⟩
theorem classForm_good {Γ : List Ty} {φ : Env den Γ → QF den} (h : ClassForm true Γ φ) : Good φ := by
  induction h with
  | const p _ => exact .nothing (holds p) fun _ => Iff.rfl
  | any _ _ _ => exact .nothing False fun _ => Iff.rfl
  | atom _ _ => exact .nothing False fun _ => Iff.rfl
  | @app1 Γ a m f x hf hx hk =>
    match m, f, hf, hk with
    | 0, f, hf, _ => exact good_app1 (spot_eqv hf) (spot_fam hf) (spot_eqv hx) (spot_fam hx)
    | m + 1, f, hf, .inl ⟨c, hc⟩ =>
      subst hc
      exact ⟨fun e e' k => spot_eqv hf k c, fun _ e he => have ⟨d, h⟩ := fam_high1 (spot_fam hf he)
        .congr (fun v => (by show (¬¬ struct.ap1 d c) ↔ ¬¬ struct.ap1 (f (e v)) c; rw [show f (e v) = d from h v])) (.const (¬¬ struct.ap1 d c))⟩
    | _ + 1, _, _, .inr hk => cases hk
  | @app2 Γ a b m f x y hf hx hy hk =>
    match m, f, hf, hk with
    | 0, f, hf, _ => exact good_app2 (spot_eqv hf) (spot_fam hf) (spot_eqv hx) (spot_fam hx) (spot_eqv hy) (spot_fam hy)
    | m + 1, f, hf, .inl ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ =>
      subst hc; subst hc'
      exact ⟨fun e e' k => spot_eqv hf k c c', fun _ e he => have ⟨d, h⟩ := fam_high2 (spot_fam hf he)
        .congr (fun v => (by show (¬¬ struct.ap2 d c c') ↔ ¬¬ struct.ap2 (f (e v)) c c'; rw [show f (e v) = d from h v])) (.const (¬¬ struct.ap2 d c c'))⟩
    | _ + 1, _, _, .inr hk => cases hk
  | neg _ ih => exact ⟨fun e e' k => not_congr (ih.1 e e' k), fun k e he => (ih.2 k e he).not⟩
  | or _ _ ih1 ih2 => exact ⟨fun e e' k => not_congr (and_congr (not_congr (ih1.1 e e' k)) (not_congr (ih2.1 e e' k))), fun k e he => ((ih1.2 k e he).not.and (ih2.2 k e he).not).not⟩
  | @one _ _ F A hF _ _ ih1 ih2 =>
    exact .congr (fun e => (put_val A ih1 ih2 (fun x => .app1 (F e) x) (fun x y => (prop1 (F e)).1 x y) e).symm)
      (good_app1 (spot_eqv hF) (spot_fam hF) (val_eqv A ih1 ih2) (val_fam A ih1 ih2))
  | @two _ _ _ F A B hF _ _ _ _ ih1 ih2 ih3 ih4 =>
    have hB (e : Env den _) (x) : holds (B.put (fun y => .app2 (F e) x y) e) ↔ holds (.app2 (F e) x (val B ih3 ih4 e)) :=
      put_val B ih3 ih4 (fun y => .app2 (F e) x y) (fun y y' k => (prop2 (F e)).1 x x y y' (Eqv.refl x) k) e
    exact .congr (fun e => ((put_val A ih1 ih2 (fun x => B.put (fun y => .app2 (F e) x y) e)
        (fun x x' k => (hB e x).trans (((prop2 (F e)).1 x x' _ _ k (Eqv.refl _)).trans (hB e x').symm)) e).trans (hB e _)).symm)
      (good_app2 (spot_eqv hF) (spot_fam hF) (val_eqv A ih1 ih2) (val_fam A ih1 ih2) (val_eqv B ih3 ih4) (val_fam B ih3 ih4))
end
/-- Matrices among them -/
theorem written_good {a : Ty} {ψ : den a → QF den} (h : Written false ψ) : (∀ x y, Eqv x y → (holds (ψ x) ↔ holds (ψ y))) ∧ ∀ (k : Nat) (x : Pts k → den a), Fam x → Firm fun v => holds (ψ (x v)) :=
  have g := classForm_good (h.classForm (Γ := [a]) (x := fun e => e.1) (.place .z))
  ⟨fun x y k => g.1 (x, ()) (y, ()) (.cons k .nil), fun k x hx => g.2 k (fun v => (x v, ())) (.cons hx .nil)⟩
theorem written2_good {a b : Ty} {G : den a → den b → QF den} (h : Written2 false G) : (∀ x x' y y', Eqv x x' → Eqv y y' → (holds (G x y) ↔ holds (G x' y'))) ∧
    ∀ (k : Nat) (x : Pts k → den a) (y : Pts k → den b), Fam x → Fam y → Firm fun v => holds (G (x v) (y v)) :=
  have g := classForm_good (h.classForm (Γ := [a, b]) (x := fun e => e.1) (y := fun e => e.2.1) (.place .z) (.place (.s .z)))
  ⟨fun x x' y y' k k' => g.1 (x, y, ()) (x', y', ()) (.cons k (.cons k' .nil)), fun k x y hx hy => g.2 k (fun v => (x v, y v, ())) (.cons hx (.cons hy .nil))⟩

/-! ## Formulas with places for individuals, and apparent variables for individuals too -/
/-- the k individuals as values for the places of a formula -/
def vec : {k : Nat} → Pts k → Vec den k
  | 0, _ => ()
  | _ + 1, v => (v.1, vec v.2)
theorem vec_get : {k : Nat} → (i : Pos k) → (v : Pts k) → i.get (vec v) = v.get i
  | _ + 1, none, _ => rfl
  | _ + 1, some i, v => vec_get i v.2
theorem view_of {k : Nat} {X : Vec den k → den .ind} (h : ViewV den k X) : View fun v => X (vec v) := match h with
  | .const c => .const c
  | .pos i => .inr ⟨i, vec_get i⟩
theorem pos_view {k : Nat} (i : Pos k) : View fun v => i.get (V := den) (vec v) := .inr ⟨i, vec_get i⟩
section
variable {k : Nat} {a b : Ty}
/-- φ makes a firm statement. -/
def FirmV (φ : Vec den k → QF den) : Prop := Firm fun v => holds (φ (vec v))
def clsAt (φ : Vec den (k + 1) → QF den) (h : FirmV φ) (v : Pts k) : den (Ty.pred1 .ind) := ⟨fun z => holds (φ (z, vec v)), fun _ =>
  ⟨fun _ _ e => (e : _ = _) ▸ Iff.rfl, fun _ x hx => .congr (fun _ => nn _) (Firm.subst h (σ := fun w => (x w, v)) (.cons hx (.const v)))⟩⟩
def relAt (φ : Vec den (k + 2) → QF den) (h : FirmV φ) (v : Pts k) : den (Ty.pred2 .ind .ind) := ⟨fun z w => holds (φ (z, w, vec v)), fun _ =>
  ⟨fun _ _ _ _ e e' => (e : _ = _) ▸ (e' : _ = _) ▸ Iff.rfl, fun _ x y hx hy => .congr (fun _ => nn _) (Firm.subst h (σ := fun w => (x w, y w, v)) (.cons hx (.cons hy (.const v))))⟩⟩
def valS : {a : Ty} → (A : Shape den k a) → (∀ φ, A.Cls φ → FirmV φ) → (∀ φ, A.Rel φ → FirmV φ) → Pts k → den a
  | _, .term X _, _, _ => fun v => X (vec v)
  | _, .cls φ, h, _ => clsAt φ (h φ rfl)
  | _, .rel φ, _, h => relAt φ (h φ rfl)
  | _, .fixed c, _, _ => fun _ => c
theorem valS_fam : {a : Ty} → (A : Shape den k a) → (h : ∀ φ, A.Cls φ → FirmV φ) → (h' : ∀ φ, A.Rel φ → FirmV φ) → Fam (valS A h h')
  | _, .term _ hX, _, _ => view_of hX
  | _, .cls φ, h, _ => Firm.congr (fun _ => nn _) (h φ rfl)
  | _, .rel φ, _, h => Firm.congr (fun _ => nn _) (h φ rfl)
  | _, .fixed c, _, _ => fam_const _ c
theorem put_valS : {a : Ty} → (A : Shape den k a) → (h : ∀ φ, A.Cls φ → FirmV φ) → (h' : ∀ φ, A.Rel φ → FirmV φ) → (g : den a → QF den) → (∀ x y, Eqv x y → (holds (g x) ↔ holds (g y))) →
    (v : Pts k) → (holds (A.put g (vec v)) ↔ holds (g (valS A h h' v)))
  | _, .term _ _, _, _, _, _, _ => Iff.rfl
  | _, .cls φ, h, _, _, hg, v => (cls_iff _ _).trans
      ⟨fun k => struct.stable _ fun c => k fun ⟨_, i, k⟩ => c ((hg _ _ fun z => (i z).trans (nn _)).mp k), fun k c => c ⟨clsAt φ (h φ rfl) v, fun _ => (nn _).symm, k⟩⟩
  | _, .rel φ, _, h, _, hg, v => (rel_iff _ _).trans
      ⟨fun k => struct.stable _ fun c => k fun ⟨_, i, k⟩ => c ((hg _ _ fun z w => (i z w).trans (nn _)).mp k), fun k c => c ⟨relAt φ (h φ rfl) v, fun _ _ => (nn _).symm, k⟩⟩
  | _, .fixed _, _, _, _, _, _ => Iff.rfl
end
theorem mc_firm {k : Nat} {φ : Vec den k → QF den} (h : Mc true k φ) : FirmV φ := by
  induction h with
  | const p => exact .const (holds p)
  | atom _ _ => exact .const False
  | app1 f i => exact (prop1 f).2 _ _ (pos_view i)
  | app2 f i j => exact (prop2 f).2 _ _ _ (pos_view i) (pos_view j)
  | left f i z => exact (prop2 f).2 _ _ _ (pos_view i) (fam_const _ z)
  | right f z i => exact (prop2 f).2 _ _ _ (fam_const _ z) (pos_view i)
  | neg _ ih => exact Firm.not ih
  | or _ _ ih1 ih2 => exact ((Firm.not ih1).and (Firm.not ih2)).not
  | all _ _ ih => exact Firm.all ih
  | @cls _ φ F hF _ ih =>
    have h : ∀ χ, Shape.Cls (.cls φ) χ → FirmV χ := fun _ (e : _ = φ) => e ▸ ih
    exact Firm.congr (fun v => (put_valS (.cls φ) h (fun _ h => h.elim) F (written_good hF).1 v).symm) ((written_good hF).2 _ _ (valS_fam (.cls φ) h fun _ h => h.elim))
  | @rel _ φ F hF _ ih =>
    have h : ∀ χ, Shape.Rel (.rel φ) χ → FirmV χ := fun _ (e : _ = φ) => e ▸ ih
    exact Firm.congr (fun v => (put_valS (.rel φ) (fun _ h => h.elim) h F (written_good hF).1 v).symm) ((written_good hF).2 _ _ (valS_fam (.rel φ) (fun _ h => h.elim) h))
  | @two _ _ _ G A B hG _ _ _ _ ih1 ih2 ih3 ih4 =>
    have g := written2_good hG
    have hB (v) (x) : holds (B.put (G x) (vec v)) ↔ holds (G x (valS B ih3 ih4 v)) := put_valS B ih3 ih4 (G x) (fun y y' k => g.1 x x y y' (Eqv.refl x) k) v
    exact Firm.congr (fun v => ((put_valS A ih1 ih2 (fun x => B.put (G x) (vec v)) (fun x x' k => (hB v x).trans ((g.1 x x' _ _ k (Eqv.refl _)).trans (hB v x').symm)) v).trans (hB v _)).symm)
      (g.2 _ _ _ (valS_fam A ih1 ih2) (valS_fam B ih3 ih4))

/-! ## The theorems of the systems within the bound are true there -/
theorem sound {S : Sys den} (hS : IndividualClasses S) {p : QF den} (h : QThm S p) : holds p :=
  struct.sound hS.fns.red
    (fun hc => fun {a m} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hm => by
      subst hm
      have fin (k : ∃ φ, ClassForm true [a] φ ∧ ψ = fun x => φ (x, ())) : Ok1 (dom a) fun x => holds (ψ x) := by
        have ⟨φ, hφ, e⟩ := k
        subst e
        have g := classForm_good hφ
        exact ⟨fun x y k => not_congr (not_congr (g.1 (x, ()) (y, ()) (.cons k .nil))), fun k x hx => .congr (fun _ => nn _) (g.2 k (fun v => (x v, ())) (.cons hx .nil))⟩
      exact (ind_or a).elim (fun e => by
          subst e
          exact (hS.one hc ψ hψ).elim (fun k => ⟨fun _ _ e => (e : _ = _) ▸ Iff.rfl, fun _ x hx => .congr (fun _ => nn _) (Firm.subst (mc_firm k) (σ := fun v => (x v, ())) (.cons hx .nil))⟩) fin)
        fun ha => fin (hS.fns.one hc ha ψ hψ)⟩, fun x => nn (ψ x)⟩)
    (fun hc => fun {a b m} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hm => by
      subst hm
      have fin (k : ∃ φ, ClassForm true [a, b] φ ∧ ψ = fun x y => φ (x, y, ())) : Ok2 (dom a) (dom b) fun x y => holds (ψ x y) := by
        have ⟨φ, hφ, e⟩ := k
        subst e
        have g := classForm_good hφ
        exact ⟨fun x x' y y' k k' => not_congr (not_congr (g.1 (x, y, ()) (x', y', ()) (.cons k (.cons k' .nil)))),
          fun k x y hx hy => .congr (fun _ => nn _) (g.2 k (fun v => (x v, y v, ())) (.cons hx (.cons hy .nil)))⟩
      have w (hab : a = .ind → b = .ind → False) := fin (hS.fns.two hc hab ψ hψ)
      exact (ind_or a).elim (fun e => (ind_or b).elim (fun e' => by
          subst e; subst e'
          exact (hS.two hc ψ hψ).elim (fun k => ⟨fun _ _ _ _ e e' => (e : _ = _) ▸ (e' : _ = _) ▸ Iff.rfl,
            fun _ x y hx hy => .congr (fun _ => nn _) (Firm.subst (mc_firm k) (σ := fun v => (x v, y v, ())) (.cons hx (.cons hy .nil)))⟩) fin) fun hb => w fun _ => hb) fun ha => w fun e => (ha e).elim⟩,
      fun x y => nn (ψ x y)⟩) h
end Families
end WithoutRed
end PM

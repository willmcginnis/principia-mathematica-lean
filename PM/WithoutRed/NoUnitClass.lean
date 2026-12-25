import PM.WithoutRed.OneProduct
/-!
  A structure for the systems within the bounds of the third reading in which no class of one individual is given, and identity between individuals is not predicative: so `UnitIdentity`, that identity is
  predicative if some class of one individual is given, does not give `Identity` (`unit_not_identity`). Each of the propositions with a theorem `with_unit_c` follows from `UnitIdentity`, and so none of
  them gives identity without that condition.

  The individuals are the endless sequences of the two truth-values. A predicative function of one or of two individuals depends on finitely many places of its arguments (`Dep1`, `Dep2`), and this is kept
  under ∼, ∨ and quantifiers over individuals. The functions "the sequence has the value 1 at the place n" tell any two sequences apart. But where such a function is true of one sequence, it is true of others.
  Functions with an argument of another type are not restricted.
-/
namespace PM
namespace WithoutRed
open QF
namespace Sequences
abbrev Pt : Type := Nat → Bool
/-- x and y agree in the first n places -/
def Agree (n : Nat) (x y : Pt) : Prop := ∀ i, i < n → x i = y i
theorem Agree.of_le {n m : Nat} (h : n ≤ m) {x y : Pt} (a : Agree m x y) : Agree n x y := fun i k => a i (Nat.lt_of_lt_of_le k h)
set_option genInjectivity false in
/-- a type: its members, whether they are the individuals, and what it is that two of them agree up to n -/
structure Dom where
  T : Type
  ind : Bool
  same : Nat → T → T → Prop
def Dep1 (A : Dom) (f : A.T → Prop) : Prop := A.ind = true → ¬¬ ∃ n, ∀ x x', A.same n x x' → (¬¬ f x ↔ ¬¬ f x')
def Dep2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := A.ind = true → B.ind = true →
  ¬¬ ∃ n, ∀ x x' y y', A.same n x x' → B.same n y y' → (¬¬ f x y ↔ ¬¬ f x' y')
def dom : Ty → Dom
  | .ind => ⟨Pt, true, Agree⟩
  | .fn1 a k => ⟨{ f : (dom a).T → Prop // k = 0 → Dep1 (dom a) f }, false, fun _ _ _ => True⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // k = 0 → Dep2 (dom a) (dom b) f }, false, fun _ _ _ => True⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a k} f x := Subtype.val (p := fun f : (dom a).T → Prop => k = 0 → Dep1 (dom a) f) f x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom a).T → (dom b).T → Prop => k = 0 → Dep2 (dom a) (dom b) f) f x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
theorem prop1 (f : den (Ty.pred1 .ind)) : Dep1 (dom .ind) (struct.ap1 f) :=
  Subtype.property (p := fun f : Pt → Prop => 0 = 0 → Dep1 (dom .ind) f) f rfl
theorem prop2 (f : den (Ty.pred2 .ind .ind)) : Dep2 (dom .ind) (dom .ind) (struct.ap2 f) :=
  Subtype.property (p := fun f : Pt → Pt → Prop => 0 = 0 → Dep2 (dom .ind) (dom .ind) f) f rfl
/-! ## Quantifiers over individuals keep the property -/
/-- `Dep1` and `Dep2` for a formula with k places -/
def Firm {k : Nat} (φ : Vec den k → QF den) : Prop :=
  ¬¬ ∃ n : Nat, ∀ v w : Vec den k, (∀ i : Pos k, Agree n (i.get v) (i.get w)) → (holds (φ v) ↔ holds (φ w))
section
variable {k : Nat}
theorem firm_const (p : QF den) : Firm fun _ : Vec den k => p := fun c => c ⟨0, fun _ _ _ => Iff.rfl⟩
theorem firm_app1 (f : den (Ty.pred1 .ind)) (i : Pos k) : Firm fun v => .app1 f (i.get v) :=
  fun c => prop1 f rfl fun ⟨n, h⟩ => c ⟨n, fun _ _ e => h _ _ (e i)⟩
theorem firm_app2 (f : den (Ty.pred2 .ind .ind)) (i j : Pos k) : Firm fun v => .app2 f (i.get v) (j.get v) :=
  fun c => prop2 f rfl rfl fun ⟨n, h⟩ => c ⟨n, fun _ _ e => h _ _ _ _ (e i) (e j)⟩
theorem firm_left (f : den (Ty.pred2 .ind .ind)) (i : Pos k) (z : den .ind) : Firm fun v => .app2 f (i.get v) z :=
  fun c => prop2 f rfl rfl fun ⟨n, h⟩ => c ⟨n, fun _ _ e => h _ _ _ _ (e i) fun _ _ => rfl⟩
theorem firm_right (f : den (Ty.pred2 .ind .ind)) (z : den .ind) (i : Pos k) : Firm fun v => .app2 f z (i.get v) :=
  fun c => prop2 f rfl rfl fun ⟨n, h⟩ => c ⟨n, fun _ _ e => h _ _ _ _ (fun _ _ => rfl) (e i)⟩
theorem Firm.neg {φ : Vec den k → QF den} (h : Firm φ) : Firm fun v => .neg (φ v) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun v w e => not_congr (h v w e)⟩
theorem Firm.or {φ χ : Vec den k → QF den} (h : Firm φ) (h' : Firm χ) : Firm fun v => .or (φ v) (χ v) :=
  fun c => h fun ⟨n, h⟩ => h' fun ⟨m, h'⟩ => c ⟨n + m, fun v w e => not_congr (and_congr
    (not_congr (h v w fun i => (e i).of_le (Nat.le_add_right n m))) (not_congr (h' v w fun i => (e i).of_le (Nat.le_add_left m n))))⟩
theorem Firm.all {φ : Vec den (k + 1) → QF den} (h : Firm φ) : Firm fun v => .all fun z : den .ind => φ (z, v) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun v w e => forall_congr' fun z => h (z, v) (z, w) fun
    | none => fun _ _ => rfl
    | some i => e i⟩
end
theorem fi_firm {k : Nat} {φ : Vec den k → QF den} (h : Fi .second k φ) : Firm φ := by
  induction h with
  | const p => exact firm_const p
  | atom _ _ => exact fun c => c ⟨0, fun _ _ _ => Iff.rfl⟩
  | app1 f i => exact firm_app1 f i
  | app2 f i j => exact firm_app2 f i j
  | left f i z h => cases h rfl; exact firm_left f i z
  | right f z i h => cases h rfl; exact firm_right f z i
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact ih1.or ih2
  | all _ ih => exact ih.all
/-! ## The theorems of the systems within the bounds are true there -/
theorem sound {S : Sys den} (hS : IndividualsOnly .second S) {p : QF den} (h : QThm S p) : holds p :=
  have nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
  struct.sound hS.red
    (fun hc => fun {a k} ψ hψ => ⟨⟨fun x => holds (ψ x), fun hk => match a, ψ, hψ with
      | .ind, ψ, hψ => by
        subst hk
        exact fun _ c => fi_firm (hS.one hc ψ hψ) fun ⟨n, h⟩ => c ⟨n, fun x x' e => not_congr (not_congr (h (x, ()) (x', ()) fun | none => e))⟩
      | .fn1 _ _, _, _ => fun h => nomatch h
      | .fn2 _ _ _, _, _ => fun h => nomatch h⟩, fun x => nn (ψ x)⟩)
    (fun hc => fun {a b k} ψ hψ => ⟨⟨fun x y => holds (ψ x y), fun hk => match a, b, ψ, hψ with
      | .ind, .ind, ψ, hψ => by
        subst hk
        exact fun _ _ c => fi_firm (hS.two hc ψ hψ) fun ⟨n, h⟩ => c ⟨n, fun x x' y y' e e' =>
          not_congr (not_congr (h (x, y, ()) (x', y', ()) fun
            | none => e
            | some none => e'))⟩
      | .ind, .fn1 _ _, _, _ => fun _ h => nomatch h
      | .ind, .fn2 _ _ _, _, _ => fun _ h => nomatch h
      | .fn1 _ _, _, _, _ => fun h => nomatch h
      | .fn2 _ _ _, _, _, _ => fun h => nomatch h⟩, fun x y => nn (ψ x y)⟩) h
/-! ## What holds and what does not -/
/-- the sequence that differs from x at the place n and nowhere else -/
def turn (n : Nat) (x : Pt) : Pt := fun i => if i = n then !x n else x i
theorem agree_turn (n : Nat) (x : Pt) : Agree n x (turn n x) := fun _ h => (ite_eq_right (Nat.ne_of_lt h)).symm
theorem turn_at (n : Nat) (x : Pt) : turn n x n = !x n := ite_eq_left rfl
/-- the class of the sequences that have the value b at the place n -/
def has (n : Nat) (b : Bool) : den (Ty.pred1 .ind) := ⟨fun x : Pt => x n = b, fun _ _ c => c ⟨n + 1, fun x x' e =>
  have q : (x : Pt) n = (x' : Pt) n := e n (Nat.lt_succ_self n)
  not_congr (not_congr ⟨fun h => q.symm.trans h, fun h => q.trans h⟩)⟩⟩
theorem holds_ident {x y : den .ind} : holds (ident x y) ↔ ∀ n, (x : Pt) n = (y : Pt) n :=
  ⟨fun h n => Decidable.byContradiction fun c => struct.holds_imp.mp (h (has n (x n))) (fun k => k rfl) fun k => c k.symm,
   fun h f => struct.holds_imp.mpr fun m c => prop1 f rfl fun ⟨_, k⟩ => (k x y fun i _ => h i).mp m c⟩
theorem no_unit (φ : den (Ty.pred1 .ind)) (a : Pt) : ¬ ∀ x : den .ind, holds (iff (.app1 φ x) (ident x a)) := fun h => prop1 φ rfl fun ⟨n, k⟩ =>
  have at_ (x : Pt) : ¬¬ struct.ap1 φ x ↔ ∀ i, x i = a i := (struct.holds_iff.mp (h x)).trans holds_ident
  have e := (at_ (turn n a)).mp ((k a (turn n a) (agree_turn n a)).mp ((at_ a).mpr fun _ => rfl)) n
  by rw [turn_at] at e; cases h : a n <;> rw [h] at e <;> cases e
/-- There is an individual, and no class of one individual is given. -/
theorem no_unit_class : holds (QF.ex fun _ : den .ind => .all fun a => .all fun φ : den (Ty.pred1 .ind) => .neg (.all fun x => iff (.app1 φ x) (ident x a))) :=
  struct.holds_ex.mpr fun c => c ⟨(fun _ => true : Pt), fun a φ => no_unit φ a⟩
theorem unit_identity : holds (UnitIdentity den) := struct.holds_imp.mpr fun h => (struct.holds_ex.mp h fun ⟨a, h⟩ => struct.holds_ex.mp h fun ⟨φ, h⟩ => no_unit φ a h).elim
theorem no_identity : ¬ holds (Identity den) := fun h => struct.holds_ex.mp h fun ⟨i, h⟩ => prop2 i rfl rfl fun ⟨n, k⟩ =>
  let a : Pt := fun _ => true
  have at_ (y : Pt) : ¬¬ struct.ap2 i a y ↔ ∀ i, a i = y i := (struct.holds_iff.mp (h a y)).trans holds_ident
  have e := (at_ (turn n a)).mp ((k a a a (turn n a) (fun _ _ => rfl) (agree_turn n a)).mp ((at_ a).mpr fun _ => rfl)) n
  by rw [turn_at] at e; cases e
end Sequences
/-- By what the third reading grants, and by p. 56 as well, it does not follow that identity between individuals is predicative, if it is so wherever some class of one individual is given. -/
theorem unit_not_identity {Sf : (V : Ty → Type) → Sys V} (hS : ∀ V, IndividualsOnly .second (Sf V)) : ¬ ∀ V, QThm (Sf V) (imp (UnitIdentity V) (Identity V)) := fun h =>
  Sequences.no_identity (Sequences.struct.holds_imp.mp (Sequences.sound (hS _) (h _)) Sequences.unit_identity)
end WithoutRed
end PM

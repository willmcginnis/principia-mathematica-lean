import PM.WithoutRed.Induction.Forcing
import PM.WithoutRed.Induction.Formulas
/-!
  Finite chains, and truth over infinitely many of them (PM/WithoutRed/Induction/Structure.lean puts them together).

  - For each number n take the chain 0, 1, …, n + 1, and over it, for each type, the finite set of all functions of that type,
    given by truth tables (`chainS n`).
  - The conditions are the infinite sets of numbers, and a set extends those that contain it. A statement about the chains may be
    true at some and false at others. It holds at a condition if it is false throughout no infinite part of it (`lift`): one may
    read, if it is true at all but finitely many of the chains in the set.

  The values of a type over one chain are finite in number, so where a statement fails for some value, a search finds one
  (`Shp.pick`), and no axiom of choice is used.
-/
namespace PM
namespace WithoutRed
open QF

/-! ## Finite sets of values -/
set_option genInjectivity false in
/-- Shapes of finite sets that are not empty. -/
inductive Shp where
  | one | bool
  | sum : Shp → Shp → Shp
  | prod : Shp → Shp → Shp
namespace Shp
def T : Shp → Type
  | one => Unit
  | bool => Bool
  | sum A B => A.T ⊕ B.T
  | prod A B => A.T × B.T
/-- The truth tables of functions from A to R. -/
def pow : Shp → Shp → Shp
  | one, R => R
  | bool, R => prod R R
  | sum A B, R => prod (A.pow R) (B.pow R)
  | prod A B, R => A.pow (B.pow R)
def ap : (A R : Shp) → (A.pow R).T → A.T → R.T
  | one, _, f, _ => f
  | bool, _, f, true => f.1
  | bool, _, f, false => f.2
  | sum A _, R, f, .inl x => ap A R f.1 x
  | sum _ B, R, f, .inr x => ap B R f.2 x
  | prod A B, R, f, x => ap B R (ap A (B.pow R) f x.1) x.2
def lam : (A R : Shp) → (A.T → R.T) → (A.pow R).T
  | one, _, g => g ()
  | bool, _, g => (g true, g false)
  | sum A B, R, g => (lam A R fun x => g (.inl x), lam B R fun x => g (.inr x))
  | prod A B, R, g => lam A (B.pow R) fun x => lam B R fun y => g (x, y)
theorem ap_lam : (A R : Shp) → (g : A.T → R.T) → (x : A.T) → ap A R (lam A R g) x = g x
  | one, _, _, () => rfl
  | bool, _, _, true => rfl
  | bool, _, _, false => rfl
  | sum A _, R, g, .inl x => ap_lam A R (fun x => g (.inl x)) x
  | sum _ B, R, g, .inr x => ap_lam B R (fun x => g (.inr x)) x
  | prod A B, R, g, (x, y) =>
    (congrArg (fun f => ap B R f y) (ap_lam A (B.pow R) (fun x => lam B R fun y => g (x, y)) x)).trans
      (ap_lam B R (fun y => g (x, y)) y)
/-- A value at which g is false, if there is one. -/
def pick : (A : Shp) → (A.T → Bool) → A.T
  | one, _ => ()
  | bool, g => g false
  | sum A B, g => cond (g (.inl (pick A fun x => g (.inl x)))) (.inr (pick B fun x => g (.inr x))) (.inl (pick A fun x => g (.inl x)))
  | prod A B, g =>
    let x := pick A fun x => g (x, pick B fun y => g (x, y))
    (x, pick B fun y => g (x, y))
/-- What holds of the value picked holds of all. -/
theorem pick_all : (A : Shp) → (g : A.T → Bool) → g (pick A g) = true → ∀ x, g x = true
  | one, _, h, () => h
  | bool, g, h, x => by
    have h : g (g false) = true := h
    cases e : g false with
    | false => rw [e] at h; exact nomatch e.symm.trans h
    | true => rw [e] at h; cases x with
      | false => exact e
      | true => exact h
  | sum A B, g, h, x => by
    have h : g (cond (g (.inl (pick A fun x => g (.inl x)))) (.inr (pick B fun x => g (.inr x)))
      (.inl (pick A fun x => g (.inl x)))) = true := h
    cases e : g (.inl (pick A fun x => g (.inl x))) with
    | false => rw [e] at h; exact nomatch e.symm.trans h
    | true =>
      rw [e] at h
      cases x with
      | inl x => exact pick_all A (fun x => g (.inl x)) e x
      | inr x => exact pick_all B (fun x => g (.inr x)) h x
  | prod A B, g, h, (x, y) =>
    pick_all B (fun y => g (x, y)) (pick_all A (fun x => g (x, pick B fun y => g (x, y))) h x) y
/-- Equality, computed. -/
def beq : (A : Shp) → A.T → A.T → Bool
  | one, _, _ => true
  | bool, true, y => y
  | bool, false, y => !y
  | sum A _, .inl x, .inl y => beq A x y
  | sum _ B, .inr x, .inr y => beq B x y
  | sum _ _, .inl _, .inr _ => false
  | sum _ _, .inr _, .inl _ => false
  | prod A B, x, y => beq A x.1 y.1 && beq B x.2 y.2
theorem beq_refl : (A : Shp) → (x : A.T) → beq A x x = true
  | one, _ => rfl
  | bool, true => rfl
  | bool, false => rfl
  | sum A _, .inl x => beq_refl A x
  | sum _ B, .inr x => beq_refl B x
  | prod A B, x => (congr (congrArg (· && ·) (beq_refl A x.1)) (beq_refl B x.2) : (beq A x.1 x.1 && beq B x.2 x.2) = (true && true))
theorem eq_of_beq : (A : Shp) → {x y : A.T} → beq A x y = true → x = y
  | one, (), (), _ => rfl
  | bool, true, true, _ => rfl
  | bool, false, false, _ => rfl
  | sum A _, .inl _, .inl _, h => congrArg Sum.inl (eq_of_beq A h)
  | sum _ B, .inr _, .inr _, h => congrArg Sum.inr (eq_of_beq B h)
  | prod A B, (x, y), (x', y'), h =>
    have h : (beq A x x' && beq B y y') = true := h
    match e : beq A x x', e' : beq B y y' with
    | true, true => congr (congrArg Prod.mk (eq_of_beq A e)) (eq_of_beq B e')
    | true, false => nomatch (congr (congrArg (· && ·) e) e').symm.trans h
    | false, _ => nomatch (congrArg (· && beq B y y') e).symm.trans h
/-- Two tables with the same values are the same table. -/
theorem ext : (A R : Shp) → (f g : (A.pow R).T) → (∀ x, ap A R f x = ap A R g x) → f = g
  | one, _, _, _, h => h ()
  | bool, _, (_, _), (_, _), h => congr (congrArg Prod.mk (h true)) (h false)
  | sum A B, R, (f, f'), (g, g'), h => congr (congrArg Prod.mk (ext A R f g fun x => h (.inl x))) (ext B R f' g' fun x => h (.inr x))
  | prod A B, R, f, g, h => ext A (B.pow R) f g fun x => ext B R _ _ fun y => h (x, y)
/-- The chain of n + 1 members, and the place of a member in it. -/
def chain : Nat → Shp
  | 0 => one
  | n + 1 => sum one (chain n)
def num : (n : Nat) → (chain n).T → Nat
  | 0, _ => 0
  | _ + 1, .inl _ => 0
  | n + 1, .inr x => num n x + 1
def fst : (n : Nat) → (chain n).T
  | 0 => ()
  | _ + 1 => .inl ()
def last : (n : Nat) → (chain n).T
  | 0 => ()
  | n + 1 => .inr (last n)
theorem num_fst : (n : Nat) → num n (fst n) = 0
  | 0 => rfl
  | _ + 1 => rfl
theorem num_last : (n : Nat) → num n (last n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (num_last n)
theorem num_inj : (n : Nat) → {x y : (chain n).T} → num n x = num n y → x = y
  | 0, (), (), _ => rfl
  | _ + 1, .inl (), .inl (), _ => rfl
  | n + 1, .inr _, .inr _, h => congrArg Sum.inr (num_inj n (Nat.succ.inj h))
/-- Each member but the first is the next of another. -/
theorem num_pred : (n : Nat) → (x : (chain n).T) → {i : Nat} → num n x = i + 1 → ∃ y, num n y = i
  | _ + 1, .inr _, 0, _ => ⟨.inl (), rfl⟩
  | n + 1, .inr x, _ + 1, h => have ⟨y, hy⟩ := num_pred n x (Nat.succ.inj h); ⟨.inr y, congrArg (· + 1) hy⟩
end Shp

/-! ## One chain -/
/-- The values of each type over the chain 0, …, n + 1. -/
def shC (n : Nat) : Ty → Shp
  | .ind => Shp.chain (n + 1)
  | .fn1 a _ => (shC n a).pow .bool
  | .fn2 a b _ => (shC n a).pow ((shC n b).pow .bool)
/-- The finite structure over one chain: every function of every type. No elementary proposition is true. -/
def chainS (n : Nat) : QStruct where
  den τ := (shC n τ).T
  R _ _ := false
  ap1 {a _} f x := Shp.ap (shC n a) .bool f x
  ap2 {a b _} f x y := Shp.ap (shC n b) .bool (Shp.ap (shC n a) ((shC n b).pow .bool) f x) y
  A τ g := g (Shp.pick (shC n τ) g)
  hA τ g := ⟨fun h => Shp.pick_all (shC n τ) g h, fun h => h _⟩

/-! ## Conditions: the infinite sets of numbers -/
set_option genInjectivity false in
/-- A set of numbers that is not bounded. -/
structure InfSet where
  mem : Nat → Prop
  inf : ∀ m, ¬ ∀ n, m ≤ n → ¬ mem n
def infConds : Conds := ⟨InfSet, fun t s => ∀ n, t.mem n → s.mem n, fun _ _ h => h, fun h k n hn => h n (k n hn)⟩
/-- The set of all numbers. -/
def every : InfSet := ⟨fun _ => True, fun m h => h m (Nat.le_refl m) trivial⟩
/-- The part of an infinite set above m. -/
def above (t : InfSet) (m : Nat) : InfSet :=
  ⟨fun n => t.mem n ∧ m ≤ n, fun k h => t.inf ((k + m)) fun n hn ht =>
    h n (Nat.le_trans (Nat.le_add_right k m) hn) ⟨ht, Nat.le_trans (Nat.le_add_left m k) hn⟩⟩
/-- Of the two parts into which b divides an infinite set, one is infinite. -/
theorem split (t : InfSet) (b : Nat → Bool)
    (h1 : ∀ q : InfSet, (∀ n, q.mem n → t.mem n) → (∀ n, q.mem n → b n = true) → False)
    (h2 : ∀ q : InfSet, (∀ n, q.mem n → t.mem n) → (∀ n, q.mem n → b n = false) → False) : False :=
  h2 ⟨fun n => t.mem n ∧ b n = false, fun m hm =>
    h1 ⟨fun n => t.mem n ∧ b n = true, fun k hk => t.inf ((m + k)) fun n hn ht =>
      match hb : b n with
      | true => hk n (Nat.le_trans (Nat.le_add_left k m) hn) ⟨ht, hb⟩
      | false => hm n (Nat.le_trans (Nat.le_add_right m k) hn) ⟨ht, hb⟩⟩
      (fun _ h => h.1) (fun _ h => h.2)⟩ (fun _ h => h.1) (fun _ h => h.2)

/-- The truth value of a statement that is true at the chains at which b is: it holds at a set if it is false throughout no infinite
    part of it. -/
def lift (b : Nat → Bool) : FV infConds where
  val s := ∀ t : InfSet, infConds.Ext t s → ¬ ∀ n, t.mem n → b n = false
  mono h k t ht := k t fun n hn => h n (ht n hn)
  reg h t ht hf := h t ht fun r hr hv => hv r (fun _ h => h) fun n hn => hf n (hr n hn)
theorem lift_true {b : Nat → Bool} {s : InfSet} (h : ∀ n, s.mem n → b n = true) : (lift b).val s :=
  fun t ht hf => t.inf 0 fun n _ hn => nomatch (h n (ht n hn)).symm.trans (hf n hn)
theorem lift_valid {b : Nat → Bool} (h : ∀ n, b n = true) : (lift b).Valid := fun _ => lift_true fun n _ => h n
theorem lift_mono {b c : Nat → Bool} (h : ∀ n, b n = true → c n = true) {s : InfSet} (k : (lift b).val s) : (lift c).val s :=
  fun t ht hf => k t ht fun n hn => match hb : b n with
    | true => nomatch (h n hb).symm.trans (hf n hn)
    | false => rfl
theorem lift_congr {b c : Nat → Bool} (h : ∀ n, b n = c n) : FV.Eqv (lift b) (lift c) :=
  fun _ => ⟨lift_mono fun n e => (h n).symm.trans e, lift_mono fun n e => (h n).trans e⟩
theorem lift_bot : FV.Eqv FV.bot (lift fun _ => false) := fun _ => ⟨False.elim, fun h => h _ (infConds.refl _) fun _ _ => rfl⟩
theorem lift_neg (b : Nat → Bool) : FV.Eqv (lift b).neg (lift fun n => !(b n)) := fun _ =>
  ⟨fun h t ht hf => h t ht (lift_true fun n hn => match hb : b n with
      | true => rfl
      | false => nomatch (congrArg (!·) hb).symm.trans (hf n hn)),
   fun h t ht k => split t b
      (fun q hq hb => h q (fun n hn => ht n (hq n hn)) fun n hn => congrArg (!·) (hb n hn))
      (fun q hq hb => k q hq hb)⟩
theorem and_left : {a b : Bool} → (a && b) = true → a = true
  | true, _, _ => rfl
theorem and_right : {a b : Bool} → (a && b) = true → b = true
  | true, _, h => h
theorem lift_and (b c : Nat → Bool) : FV.Eqv ((lift b).and (lift c)) (lift fun n => b n && c n) := fun _ =>
  ⟨fun h t ht hf => split t b
      (fun q hq hb => h.2 q (fun n hn => ht n (hq n hn)) fun n hn =>
        (congrArg (· && c n) (hb n hn)).symm.trans (hf n (hq n hn)))
      (fun q hq hb => h.1 q (fun n hn => ht n (hq n hn)) hb),
   fun h => ⟨lift_mono (fun _ => and_left) h, lift_mono (fun _ => and_right) h⟩⟩
theorem lift_or (b c : Nat → Bool) : FV.Eqv ((lift b).or (lift c)) (lift fun n => b n || c n) :=
  (((lift_neg b).and (lift_neg c)).trans (lift_and _ _)).neg.trans ((lift_neg _).trans (lift_congr fun n =>
    match b n, c n with
    | true, true => rfl
    | true, false => rfl
    | false, true => rfl
    | false, false => rfl))
/-- That two such statements are equivalent holds at s if they have the same truth value at the chains, in the same sense. -/
theorem lift_same (b c : Nat → Bool) (s : InfSet) : FV.EqAt s (lift b) (lift c) ↔ (lift fun n => Shp.beq .bool (b n) (c n)).val s :=
  have h (b c : Nat → Bool) : FV.Eqv ((lift b).neg.or (lift c)) (lift fun n => !(b n) || c n) :=
    ((lift_neg b).or (.refl _)).trans (lift_or _ _)
  have e : ∀ x y : Bool, ((!x || y) && (!y || x)) = Shp.beq .bool x y
    | true, true => rfl
    | true, false => rfl
    | false, true => rfl
    | false, false => rfl
  FV.same_iff.symm.trans ((((h b c).and (h c b)).trans ((lift_and _ _).trans (lift_congr fun n => e (b n) (c n)))) s)
end WithoutRed
end PM

import PM.WithoutRed.Induction.Forcing
import PM.WithoutRed.Induction.Formulas
/-!
  The structure of all finite chains (PM/WithoutRed/Induction/Refuted.lean says what it is for).

  For each number n take the chain 0, 1, …, n + 1, and over it, for each type, the finite set of all functions of that type,
  given by truth tables (`chainS n`). The structure `chains N` puts these together.
  - A value of a type of order N at most (an individual among them) is a sequence of values, one for each chain.
  - A value of a type of higher order is any function whatever on the values of its arguments.
  - The conditions are the infinite sets of numbers, and a set extends those that contain it. A statement about sequences may be
    true at some chains and false at others. It holds at a condition if it is false throughout no infinite part of it (`lift`): one may
    read, if it is true at all but finitely many of the chains in the set.

  The point is `tr_wr`: a formula written out in variables of order N at most holds at a condition as the formula does at the
  chains in it, one by one. For a quantifier a counterexample has to be picked in each chain. The values of a type over one
  chain are finite in number, so the first one found will do (`Shp.pick`), and no axiom of choice is used. So such a formula
  has the values of a sequence of functions, and comprehension at a type of order N at most is sound for it (`sound`). At a
  type of higher order there is nothing to prove, since no function is missing.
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

/-! ## The structure -/
/-- A or B, by a Boolean. -/
def Sel : Bool → Type → Type → Type
  | true, A, _ => A
  | false, _, B => B
namespace Sel
variable {A B C : Type}
def elim : (b : Bool) → Sel b A B → (A → C) → (B → C) → C
  | true, x, f, _ => f x
  | false, x, _, g => g x
def inA : (b : Bool) → b = true → A → Sel b A B
  | true, _, x => x
def inB : (b : Bool) → b = false → B → Sel b A B
  | false, _, x => x
theorem elim_true : (b : Bool) → b = true → (c : A) → (x : Sel b A B) → (f : A → C) → (g : B → C) →
    elim b x f g = f (elim b x id fun _ => c)
  | true, _, _, _, _, _ => rfl
theorem elim_inA : (b : Bool) → (h : b = true) → (c : A) → (x : A) → elim b (inA (B := B) b h x) id (fun _ => c) = x
  | true, _, _, _ => rfl
theorem elim_inB : (b : Bool) → (h : b = false) → (x : B) → (f : A → C) → (g : B → C) → elim b (inB b h x) f g = g x
  | false, _, _, _, _ => rfl
end Sel

/-- The order of τ is N at most. -/
@[reducible] def lowT (N : Nat) (τ : Ty) : Bool := Nat.ble τ.ord N
theorem lowT_of {N : Nat} {τ : Ty} (h : τ.ord ≤ N) : lowT N τ = true := Nat.ble_eq_true_of_le h
theorem le_of_lowT {N : Nat} {τ : Ty} (h : lowT N τ = true) : τ.ord ≤ N := Nat.le_of_ble_eq_true h
theorem highT_of {N : Nat} {τ : Ty} (h : N < τ.ord) : lowT N τ = false :=
  match e : lowT N τ with
  | false => rfl
  | true => (Nat.not_le_of_gt h (le_of_lowT e)).elim
/-- A sequence of values of type τ, one over each chain. -/
abbrev Seq (τ : Ty) : Type := ∀ n, (chainS n).den τ
def denC (N : Nat) : Ty → Type
  | .ind => Seq .ind
  | .fn1 a j => Sel (lowT N (.fn1 a j)) (Seq (.fn1 a j)) (denC N a → FV infConds)
  | .fn2 a b j => Sel (lowT N (.fn2 a b j)) (Seq (.fn2 a b j)) (denC N a → denC N b → FV infConds)
/-- Some sequence. -/
def anySeq (τ : Ty) : Seq τ := fun n => Shp.pick (shC n τ) fun _ => true
/-- The sequence that a value is, if its type is of order N at most. -/
def seq {N : Nat} : {τ : Ty} → denC N τ → Seq τ
  | .ind, d => d
  | .fn1 _ _, d => Sel.elim _ d id fun _ => anySeq _
  | .fn2 _ _ _, d => Sel.elim _ d id fun _ => anySeq _
def ofSeq {N : Nat} : {τ : Ty} → lowT N τ = true → Seq τ → denC N τ
  | .ind, _, d => d
  | .fn1 _ _, h, d => Sel.inA _ h d
  | .fn2 _ _ _, h, d => Sel.inA _ h d
theorem seq_ofSeq {N : Nat} : {τ : Ty} → (h : lowT N τ = true) → (d : Seq τ) → seq (ofSeq (N := N) h d) = d
  | .ind, _, _ => rfl
  | .fn1 _ _, h, d => Sel.elim_inA _ h _ d
  | .fn2 _ _ _, h, d => Sel.elim_inA _ h _ d
theorem seq_at {N : Nat} {τ : Ty} (h : lowT N τ = true) (d : Seq τ) (n : Nat) : seq (ofSeq (N := N) h d) n = d n :=
  congrFun (seq_ofSeq h d) n
/-- The structure of all finite chains, with sequences for the types of order N at most. -/
def chains (N : Nat) : FStruct infConds where
  den := denC N
  ap1 f x := Sel.elim _ f (fun f => lift fun n => (chainS n).ap1 (f n) (seq x n)) fun f => f x
  ap2 f x y := Sel.elim _ f (fun f => lift fun n => (chainS n).ap2 (f n) (seq x n) (seq y n)) fun f => f x y

variable {N : Nat}
theorem ap1_low {a : Ty} {j : Nat} (h : (Ty.fn1 a j).ord ≤ N) (f : denC N (.fn1 a j)) (x : denC N a) :
    (chains N).ap1 f x = lift fun n => (chainS n).ap1 (seq f n) (seq x n) := Sel.elim_true _ (lowT_of h) (anySeq _) f _ _
theorem ap2_low {a b : Ty} {j : Nat} (h : (Ty.fn2 a b j).ord ≤ N) (f : denC N (.fn2 a b j)) (x : denC N a) (y : denC N b) :
    (chains N).ap2 f x y = lift fun n => (chainS n).ap2 (seq f n) (seq x n) (seq y n) :=
  Sel.elim_true _ (lowT_of h) (anySeq _) f _ _

/-! ## A formula in variables of order N at most, chain by chain -/
/-- The formula p has the truth value of the statement that is true at the chain n if p' n is true over that chain. -/
def Tr (p : QF (denC N)) (p' : ∀ n, QF (chainS n).den) : Prop :=
  FV.Eqv ((chains N).eval p) (lift fun n => (p' n).evalS (chainS n))
theorem Tr.neg {p : QF (denC N)} {p' : ∀ n, QF (chainS n).den} (h : Tr p p') : Tr (.neg p) fun n => .neg (p' n) :=
  (FV.Eqv.neg h).trans (lift_neg _)
theorem Tr.or {p q : QF (denC N)} {p' q' : ∀ n, QF (chainS n).den} (h : Tr p p') (k : Tr q q') : Tr (.or p q) fun n => .or (p' n) (q' n) :=
  (FV.Eqv.or h k).trans (lift_or _ _)
/-- The step at a quantifier: if the formula is false for some value over each of infinitely many chains, then the
    sequence that picks such a value over each is one value of the type, and the formula is false of it. -/
theorem Tr.all {τ : Ty} (hτ : τ.ord ≤ N) {φ : denC N τ → QF (denC N)} {φ' : ∀ n, (chainS n).den τ → QF (chainS n).den}
    (h : ∀ d, Tr (φ d) fun n => φ' n (seq d n)) : Tr (.all φ) fun n => .all (φ' n) := fun s =>
  ⟨fun k => lift_mono (fun n e => (congrArg (fun d => (φ' n d).evalS (chainS n)) (seq_at (lowT_of hτ) _ n)).symm.trans e)
      ((h (ofSeq (lowT_of hτ) fun n => Shp.pick (shC n τ) fun d => (φ' n d).evalS (chainS n)) s).mp (k _)),
   fun k d => (h d s).mpr (lift_mono (fun n e => ((chainS n).hA τ _).mp e _) k)⟩
theorem Tr.imp {p q : QF (denC N)} {p' q' : ∀ n, QF (chainS n).den} (h : Tr p p') (k : Tr q q') : Tr (imp p q) fun n => imp (p' n) (q' n) :=
  h.neg.or k
theorem Tr.and {p q : QF (denC N)} {p' q' : ∀ n, QF (chainS n).den} (h : Tr p p') (k : Tr q q') :
    Tr (QF.and p q) fun n => QF.and (p' n) (q' n) := (h.neg.or k.neg).neg
theorem Tr.ex {τ : Ty} (hτ : τ.ord ≤ N) {φ : denC N τ → QF (denC N)} {φ' : ∀ n, (chainS n).den τ → QF (chainS n).den}
    (h : ∀ d, Tr (φ d) fun n => φ' n (seq d n)) : Tr (ex φ) fun n => ex (φ' n) := (Tr.all hτ fun d => (h d).neg).neg
theorem Tr.app1 {a : Ty} {j : Nat} (h : (Ty.fn1 a j).ord ≤ N) (f : denC N (.fn1 a j)) (x : denC N a) :
    Tr (.app1 f x) fun n => .app1 (seq f n) (seq x n) := fun _ => by
  show FV.val ((chains N).ap1 f x) _ ↔ _
  rw [ap1_low h]; exact Iff.rfl
theorem Tr.app2 {a b : Ty} {j : Nat} (h : (Ty.fn2 a b j).ord ≤ N) (f : denC N (.fn2 a b j)) (x : denC N a) (y : denC N b) :
    Tr (.app2 f x y) fun n => .app2 (seq f n) (seq x n) (seq y n) := fun _ => by
  show FV.val ((chains N).ap2 f x y) _ ↔ _
  rw [ap2_low h]; exact Iff.rfl
/-- A formula true over every chain is valid. -/
theorem Tr.valid {p : QF (denC N)} {p' : ∀ n, QF (chainS n).den} (h : Tr p p') (k : ∀ n, (p' n).evalS (chainS n) = true) :
    ((chains N).eval p).Valid := fun s => (h s).mpr (lift_valid k s)

/-- The values of the variables over the chain n. -/
def envAt (n : Nat) : {Γ : List Ty} → Env (denC N) Γ → Env (chainS n).den Γ
  | [], _ => ()
  | _ :: _, v => (seq v.1 n, envAt n v.2)
def argAt (n : Nat) {Γ : List Ty} {τ : Ty} : Arg (denC N) Γ τ → Arg (chainS n).den Γ τ
  | .plc i => .plc i
  | .con c => .con (seq c n)
theorem plc_at (n : Nat) : {Γ : List Ty} → {τ : Ty} → (i : Plc Γ τ) → (v : Env (denC N) Γ) → i.get (envAt n v) = seq (i.get v) n
  | _, _, .z, _ => rfl
  | _, _, .s i, v => plc_at n i v.2
theorem arg_at (n : Nat) {Γ : List Ty} {τ : Ty} : (x : Arg (denC N) Γ τ) → (v : Env (denC N) Γ) → (argAt n x).get (envAt n v) = seq (x.get v) n
  | .plc i, v => plc_at n i v
  | .con _, _ => rfl
/-- Every formula written out in variables of order N at most is, over each chain, a formula. -/
theorem tr_wr {Γ : List Ty} {φ : Env (denC N) Γ → QF (denC N)} (h : Wr N (N + 1) φ) :
    ∃ φ' : ∀ n, Env (chainS n).den Γ → QF (chainS n).den, ∀ v, Tr (φ v) fun n => φ' n (envAt n v) := by
  induction h with
  | atom P xs => exact ⟨fun _ _ => .atom P [], fun _ => lift_bot⟩
  | app1 f x h => exact ⟨fun n e => .app1 ((argAt n f).get e) ((argAt n x).get e), fun v =>
      (Tr.app1 h _ _).trans (lift_congr fun n =>
        congrArg (QF.evalS (chainS n)) (congr (congrArg QF.app1 (arg_at n f v).symm) (arg_at n x v).symm))⟩
  | app2 f x y h => exact ⟨fun n e => .app2 ((argAt n f).get e) ((argAt n x).get e) ((argAt n y).get e), fun v =>
      (Tr.app2 h _ _ _).trans (lift_congr fun n =>
        congrArg (QF.evalS (chainS n)) (congr (congr (congrArg QF.app2 (arg_at n f v).symm) (arg_at n x v).symm) (arg_at n y v).symm))⟩
  | neg _ ih => have ⟨p, h⟩ := ih; exact ⟨fun n e => .neg (p n e), fun v => (h v).neg⟩
  | or _ _ ih1 ih2 =>
    have ⟨p, h⟩ := ih1
    have ⟨q, k⟩ := ih2
    exact ⟨fun n e => .or (p n e) (q n e), fun v => (h v).or (k v)⟩
  | all hτ _ ih =>
    have ⟨p, h⟩ := ih
    exact ⟨fun n e => .all fun z => p n (z, e), fun v => Tr.all (Nat.le_of_lt_succ hτ) fun d => h (d, v)⟩

/-! ## Soundness -/
/-- The sequence of truth tables of a sequence of formulas, of one variable and of two. -/
def tab1 {a : Ty} {j : Nat} (p : ∀ n, (chainS n).den a → QF (chainS n).den) : Seq (.fn1 a j) :=
  fun n => Shp.lam (shC n a) .bool fun x => (p n x).evalS (chainS n)
def tab2 {a b : Ty} {j : Nat} (p : ∀ n, (chainS n).den a → (chainS n).den b → QF (chainS n).den) : Seq (.fn2 a b j) :=
  fun n => Shp.lam (shC n a) ((shC n b).pow .bool) fun x => Shp.lam (shC n b) .bool fun y => (p n x y).evalS (chainS n)
theorem tab1_ap {a : Ty} {j : Nat} (p : ∀ n, (chainS n).den a → QF (chainS n).den) (n : Nat) (x : (chainS n).den a) :
    (chainS n).ap1 (tab1 (j := j) p n) x = (p n x).evalS (chainS n) := Shp.ap_lam (shC n a) .bool _ x
theorem tab2_ap {a b : Ty} {j : Nat} (p : ∀ n, (chainS n).den a → (chainS n).den b → QF (chainS n).den) (n : Nat)
    (x : (chainS n).den a) (y : (chainS n).den b) : (chainS n).ap2 (tab2 (j := j) p n) x y = (p n x y).evalS (chainS n) :=
  (congrArg (fun f => Shp.ap (shC n b) .bool f y) (Shp.ap_lam (shC n a) ((shC n b).pow .bool) _ x)).trans (Shp.ap_lam (shC n b) .bool _ y)
/-- A formula of one variable written out so has the values of a function of each type of order N at most, the formula's own
    order being whatever it is. -/
theorem rep_chain1 {a : Ty} {ψ : denC N a → QF (denC N)} (h : Wr N (N + 1) (Γ := [a]) fun v => ψ v.1) {j : Nat}
    (hj : (Ty.fn1 a j).ord ≤ N) : ∃ f : denC N (.fn1 a j), ∀ x, FV.Eqv ((chains N).eval (ψ x)) ((chains N).ap1 f x) :=
  have ⟨p, h⟩ := tr_wr h
  ⟨ofSeq (lowT_of hj) (tab1 fun n x => p n (x, ())), fun x => (h (x, ())).trans
    ((lift_congr fun n => ((congrArg (fun f => (chainS n).ap1 f (seq x n))
        (seq_at (lowT_of hj) (tab1 fun n x => p n (x, ())) n)).trans (tab1_ap _ n (seq x n))).symm).trans
      (.of_eq (ap1_low hj _ _).symm))⟩
theorem rep_chain2 {a b : Ty} {ψ : denC N a → denC N b → QF (denC N)} (h : Wr N (N + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1) {j : Nat}
    (hj : (Ty.fn2 a b j).ord ≤ N) : ∃ f : denC N (.fn2 a b j), ∀ x y, FV.Eqv ((chains N).eval (ψ x y)) ((chains N).ap2 f x y) :=
  have ⟨p, h⟩ := tr_wr h
  ⟨ofSeq (lowT_of hj) (tab2 fun n x y => p n (x, y, ())), fun x y => (h (x, y, ())).trans
    ((lift_congr fun n => ((congrArg (fun f => (chainS n).ap2 f (seq x n) (seq y n))
        (seq_at (lowT_of hj) (tab2 fun n x y => p n (x, y, ())) n)).trans (tab2_ap _ n (seq x n) (seq y n))).symm).trans
      (.of_eq (ap2_low hj _ _ _).symm))⟩
/-- Every theorem of a system of the kind `Below N`, at the structure's own variables, is true in it. -/
theorem chains_sound {S : Sys (denC N)} (hS : Below N S) {p : QF (denC N)} (h : QThm S p) : ((chains N).eval p).Valid :=
  (chains N).sound hS.red
    (fun hc {a j} ψ hψ => match e : lowT N (.fn1 a j) with
      | true => rep_chain1 (hS.one hc (le_of_lowT e) ψ hψ) (le_of_lowT e)
      | false => ⟨Sel.inB _ e fun x => (chains N).eval (ψ x), fun x => by
          show FV.Eqv _ (Sel.elim _ (Sel.inB _ e _) _ _)
          rw [Sel.elim_inB]; exact FV.Eqv.refl _⟩)
    (fun hc {a b j} ψ hψ => match e : lowT N (.fn2 a b j) with
      | true => rep_chain2 (hS.two hc (le_of_lowT e) ψ hψ) (le_of_lowT e)
      | false => ⟨Sel.inB _ e fun x y => (chains N).eval (ψ x y), fun x y => by
          show FV.Eqv _ (Sel.elim _ (Sel.inB _ e _) _ _)
          rw [Sel.elim_inB]; exact FV.Eqv.refl _⟩) h
end WithoutRed
end PM

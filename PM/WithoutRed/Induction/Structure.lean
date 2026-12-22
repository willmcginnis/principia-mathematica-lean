import PM.WithoutRed.Induction.Chains
import PM.WithoutRed.Induction.Formulas
/-!
  The structure of all finite chains (PM/WithoutRed/Induction/Refuted.lean says what it is for).

  - A value of a type of order N at most (an individual among them) is a sequence of values, one for each of the chains of
    PM/WithoutRed/Induction/Chains.lean. Two are equal at a condition if they are the same at almost all chains in it.
  - A value of a type of higher order is a function on the values of its arguments that respects their equality (`Resp1`, `Resp2`).
    Two are equal at a condition if there they have the same values. Every function that respects equality is a value, except that
    `Two` asks more of some.
  - `Two`: with g = `true`, a predicative function of two arguments has, for each value of the one, the values of a sequence in the
    other, where a predicative function of that other is of order N at most. This is for F!(φ!ẑ, x) as a predicative function
    of x (p. 55). "Has" is meant at densely many conditions.

  So identity as ✱13·01 defines it is equality in the structure (`ident_iff`), at every type, and everything that can be written out
  respects it (`wide_resp`).

  The point for comprehension is `tr_wide`: a formula in variables of order N at most holds at a condition as some statement about
  the chains does, chain by chain. For a quantifier a counterexample has to be picked in each chain (`Shp.pick`). So such a
  formula has the values of a sequence of functions, and comprehension at a type of order N at most is sound for it. At a
  type of higher order it is sound because the formula respects equality (`chains_sound`).
-/
namespace PM
namespace WithoutRed
open QF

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
def outB : (b : Bool) → b = false → Sel b A B → B
  | false, _, x => x
theorem elim_true : (b : Bool) → b = true → (c : A) → (x : Sel b A B) → (f : A → C) → (g : B → C) →
    elim b x f g = f (elim b x id fun _ => c)
  | true, _, _, _, _, _ => rfl
theorem elim_false : (b : Bool) → (h : b = false) → (x : Sel b A B) → (f : A → C) → (g : B → C) → elim b x f g = g (outB b h x)
  | false, _, _, _, _ => rfl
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
/-- An argument is of lower order than the function. -/
theorem arg_low {N : Nat} {a : Ty} {j : Nat} (h : (Ty.fn1 a j).ord ≤ N) : a.ord ≤ N :=
  Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)) h
theorem arg_low1 {N : Nat} {a b : Ty} {j : Nat} (h : (Ty.fn2 a b j).ord ≤ N) : a.ord ≤ N :=
  Nat.le_trans (Nat.le_trans (Nat.le_trans (le_max_left' _ _) (Nat.le_succ _)) (Nat.le_add_right _ _)) h
theorem arg_low2 {N : Nat} {a b : Ty} {j : Nat} (h : (Ty.fn2 a b j).ord ≤ N) : b.ord ≤ N :=
  Nat.le_trans (Nat.le_trans (Nat.le_trans (le_max_right' _ _) (Nat.le_succ _)) (Nat.le_add_right _ _)) h

/-! ## The values -/
/-- A sequence of values of type τ, one over each chain. -/
abbrev Seq (τ : Ty) : Type := ∀ n, (chainS n).den τ
/-- Some sequence. -/
def anySeq (τ : Ty) : Seq τ := fun n => Shp.pick (shC n τ) fun _ => true
set_option genInjectivity false in
/-- Values of a type, the sequence that a value is, if the type is of order N at most, and equality as a truth value. -/
structure Vals (τ : Ty) where
  D : Type
  seq : D → Seq τ
  eq : D → D → FV infConds
section
variable {a b : Ty} (A : Vals a) (B : Vals b)
/-- The function respects equality: at a condition at which x and x' are equal, it has the same truth value at both. -/
def Resp1 (f : A.D → FV infConds) : Prop := ∀ (x x' : A.D) (s : InfSet), (A.eq x x').val s → FV.EqAt s (f x) (f x')
def Resp2 (F : A.D → B.D → FV infConds) : Prop :=
  ∀ (x x' : A.D) (y y' : B.D) (s : InfSet), (A.eq x x').val s → (B.eq y y').val s → FV.EqAt s (F x y) (F x' y')
/-- At densely many conditions f has the values of a sequence of functions. -/
def SeqLike (f : A.D → FV infConds) : Prop :=
  FV.Dense fun s : infConds.C => ∃ h : ∀ n, (chainS n).den a → Bool, ∀ x, FV.EqAt s (f x) (lift fun n => h n (A.seq x n))
/-- What is asked of a function of two arguments of order above N. -/
structure Two (g : Bool) (N j : Nat) (F : A.D → B.D → FV infConds) : Prop where
  resp : Resp2 A B F
  left : g = true → j = 0 → (Ty.pred1 a).ord ≤ N → ∀ y, SeqLike A fun x => F x y
  right : g = true → j = 0 → (Ty.pred1 b).ord ≤ N → ∀ x, SeqLike B (F x)
/-- The truth value of an application, for a sequence and for a function. -/
def app1V {j : Nat} (c : Bool) (f : Sel c (Seq (.fn1 a j)) { f : A.D → FV infConds // Resp1 A f }) (x : A.D) : FV infConds :=
  Sel.elim c f (fun f => lift fun n => (chainS n).ap1 (f n) (A.seq x n)) fun f => f.1 x
def app2V {g : Bool} {N j : Nat} (c : Bool) (f : Sel c (Seq (.fn2 a b j)) { F : A.D → B.D → FV infConds // Two A B g N j F })
    (x : A.D) (y : B.D) :
    FV infConds := Sel.elim c f (fun f => lift fun n => (chainS n).ap2 (f n) (A.seq x n) (B.seq y n)) fun f => f.1 x y
end
def vals (g : Bool) (N : Nat) : (τ : Ty) → Vals τ
  | .ind => ⟨Seq .ind, id, fun x y => lift fun n => Shp.beq (shC n .ind) (x n) (y n)⟩
  | .fn1 a j => ⟨Sel (lowT N (.fn1 a j)) (Seq (.fn1 a j)) { f : (vals g N a).D → FV infConds // Resp1 (vals g N a) f },
      fun d => Sel.elim _ d id fun _ => anySeq _, fun f h => FV.all fun x => (app1V _ _ f x).same (app1V _ _ h x)⟩
  | .fn2 a b j => ⟨Sel (lowT N (.fn2 a b j)) (Seq (.fn2 a b j))
        { F : (vals g N a).D → (vals g N b).D → FV infConds // Two (vals g N a) (vals g N b) g N j F },
      fun d => Sel.elim _ d id fun _ => anySeq _, fun f h => FV.all fun x => FV.all fun y => (app2V _ _ _ f x y).same (app2V _ _ _ h x y)⟩
abbrev denC (g : Bool) (N : Nat) (τ : Ty) : Type := (vals g N τ).D

section
variable {g : Bool} {N : Nat}
def seq {τ : Ty} (d : denC g N τ) : Seq τ := (vals g N τ).seq d
def ofSeq : {τ : Ty} → lowT N τ = true → Seq τ → denC g N τ
  | .ind, _, d => d
  | .fn1 _ _, h, d => Sel.inA _ h d
  | .fn2 _ _ _, h, d => Sel.inA _ h d
theorem seq_ofSeq : {τ : Ty} → (h : lowT N τ = true) → (d : Seq τ) → seq (ofSeq (g := g) h d) = d
  | .ind, _, _ => rfl
  | .fn1 _ _, h, d => Sel.elim_inA _ h _ d
  | .fn2 _ _ _, h, d => Sel.elim_inA _ h _ d
theorem seq_at {τ : Ty} (h : lowT N τ = true) (d : Seq τ) (n : Nat) : seq (ofSeq (g := g) h d) n = d n := congrFun (seq_ofSeq h d) n
end
/-- The structure of all finite chains, with sequences for the types of order N at most. -/
def chains (g : Bool) (N : Nat) : FStruct infConds where
  den := denC g N
  ap1 f x := app1V _ _ f x
  ap2 f x y := app2V _ _ _ f x y

variable {g : Bool} {N : Nat}
section
variable {a b : Ty} {j : Nat}
theorem ap1_low (h : (Ty.fn1 a j).ord ≤ N) (f : denC g N (.fn1 a j)) (x : denC g N a) :
    (chains g N).ap1 f x = lift fun n => (chainS n).ap1 (seq f n) (seq x n) := Sel.elim_true _ (lowT_of h) (anySeq _) f _ _
theorem ap2_low (h : (Ty.fn2 a b j).ord ≤ N) (f : denC g N (.fn2 a b j)) (x : denC g N a) (y : denC g N b) :
    (chains g N).ap2 f x y = lift fun n => (chainS n).ap2 (seq f n) (seq x n) (seq y n) := Sel.elim_true _ (lowT_of h) (anySeq _) f _ _
/-- A function of order above N, as a value of its type. -/
def high1 (e : lowT N (.fn1 a j) = false) (f : { f : denC g N a → FV infConds // Resp1 (vals g N a) f }) : denC g N (.fn1 a j) :=
    Sel.inB _ e f
def high2 (e : lowT N (.fn2 a b j) = false) (f : { F : denC g N a → denC g N b → FV infConds // Two (vals g N a) (vals g N b) g N j F }) :
    denC g N (.fn2 a b j) := Sel.inB _ e f
theorem ap_high1 (e : lowT N (.fn1 a j) = false) (f : { f : denC g N a → FV infConds // Resp1 (vals g N a) f }) (x : denC g N a) :
    (chains g N).ap1 (high1 (j := j) e f) x = f.1 x := Sel.elim_inB _ e f _ _
theorem ap_high2 (e : lowT N (.fn2 a b j) = false)
    (f : { F : denC g N a → denC g N b → FV infConds // Two (vals g N a) (vals g N b) g N j F })
    (x : denC g N a) (y : denC g N b) : (chains g N).ap2 (high2 e f) x y = f.1 x y := Sel.elim_inB _ e f _ _
/-- A sequence of truth tables, as a value. -/
theorem table1 (hj : (Ty.fn1 a j).ord ≤ N) (b : ∀ n, (chainS n).den a → Bool) :
    ∃ f : denC g N (.fn1 a j), ∀ x, FV.Eqv ((chains g N).ap1 f x) (lift fun n => b n (seq x n)) :=
  ⟨ofSeq (lowT_of hj) fun n => Shp.lam (shC n a) .bool (b n), fun x => (FV.Eqv.of_eq (ap1_low hj _ _)).trans (lift_congr fun n =>
    (congrArg (fun f => (chainS n).ap1 f (seq x n)) (seq_at (lowT_of hj) _ n)).trans (Shp.ap_lam (shC n a) .bool _ _))⟩
theorem table2 (hj : (Ty.fn2 a b j).ord ≤ N) (c : ∀ n, (chainS n).den a → (chainS n).den b → Bool) :
    ∃ f : denC g N (.fn2 a b j), ∀ x y, FV.Eqv ((chains g N).ap2 f x y) (lift fun n => c n (seq x n) (seq y n)) :=
  ⟨ofSeq (lowT_of hj) fun n => Shp.lam (shC n a) ((shC n b).pow .bool) fun x => Shp.lam (shC n b) .bool (c n x), fun x y =>
    (FV.Eqv.of_eq (ap2_low hj _ _ _)).trans (lift_congr fun n =>
      (congrArg (fun f => (chainS n).ap2 f (seq x n) (seq y n)) (seq_at (lowT_of hj) _ n)).trans
        ((congrArg (fun f => Shp.ap (shC n b) .bool f (seq y n)) (Shp.ap_lam (shC n a) ((shC n b).pow .bool) _ _)).trans
            (Shp.ap_lam (shC n b) .bool _ _)))⟩
end

/-! ## Equality -/
/-- x and y are equal at the condition s. -/
def EqS {τ : Ty} (x y : denC g N τ) (s : InfSet) : Prop := ((vals g N τ).eq x y).val s
theorem EqS.mono {τ : Ty} {x y : denC g N τ} {s t : InfSet} (h : EqS x y s) (ht : infConds.Ext t s) : EqS x y t :=
    ((vals g N τ).eq x y).mono ht h
theorem eqS1 {a : Ty} {j : Nat} {f h : denC g N (.fn1 a j)} {s : InfSet} :
    EqS f h s ↔ ∀ x, FV.EqAt s ((chains g N).ap1 f x) ((chains g N).ap1 h x) :=
  ⟨fun k x => FV.same_iff.mp (k x), fun k x => FV.same_iff.mpr (k x)⟩
theorem eqS2 {a b : Ty} {j : Nat} {f h : denC g N (.fn2 a b j)} {s : InfSet} :
    EqS f h s ↔ ∀ x y, FV.EqAt s ((chains g N).ap2 f x y) ((chains g N).ap2 h x y) :=
  ⟨fun k x y => FV.same_iff.mp (k x y), fun k x y => FV.same_iff.mpr (k x y)⟩
theorem EqS.refl : {τ : Ty} → (x : denC g N τ) → (s : InfSet) → EqS x x s
  | .ind, x, s => lift_valid (fun n => Shp.beq_refl _ (x n)) s
  | .fn1 _ _, _, _ => eqS1.mpr fun _ => .refl _
  | .fn2 _ _ _, _, _ => eqS2.mpr fun _ _ => .refl _
theorem EqS.symm : {τ : Ty} → {x y : denC g N τ} → {s : InfSet} → EqS x y s → EqS y x s
  | .ind, x, _, _, h => lift_mono (fun n e => (Shp.eq_of_beq (shC n .ind) e) ▸ Shp.beq_refl (shC n .ind) (x n)) h
  | .fn1 _ _, _, _, _, h => eqS1.mpr fun x => (eqS1.mp h x).symm
  | .fn2 _ _ _, _, _, _, h => eqS2.mpr fun x y => (eqS2.mp h x y).symm
theorem EqS.trans : {τ : Ty} → {x y z : denC g N τ} → {s : InfSet} → EqS x y s → EqS y z s → EqS x z s
  | .ind, _, _, _, s, h, k => lift_mono (fun n e => (Shp.eq_of_beq (shC n .ind) (and_right e)) ▸ and_left e) ((lift_and _ _ s).mp ⟨h, k⟩)
  | .fn1 _ _, _, _, _, _, h, k => eqS1.mpr fun x => (eqS1.mp h x).trans (eqS1.mp k x)
  | .fn2 _ _ _, _, _, _, _, h, k => eqS2.mpr fun x y => (eqS2.mp h x y).trans (eqS2.mp k x y)
/-- Values of a type of order N at most are equal if they are the same at almost all chains: over a chain at which two tables differ, an
    argument at which they differ can be found. -/
theorem eq_low : {τ : Ty} → τ.ord ≤ N → {x y : denC g N τ} → {s : InfSet} →
    (EqS x y s ↔ (lift fun n => Shp.beq (shC n τ) (seq x n) (seq y n)).val s)
  | .ind, _, _, _, _ => Iff.rfl
  | .fn1 a _, hτ, f, h, s =>
    let p : ∀ n, (chainS n).den a := fun n => Shp.pick (shC n a) fun d =>
      Shp.beq .bool ((chainS n).ap1 (seq f n) d) ((chainS n).ap1 (seq h n) d)
    eqS1.trans ⟨fun k => lift_mono (fun n e =>
        have e := Shp.pick_all (shC n a) (fun d => Shp.beq .bool ((chainS n).ap1 (seq f n) d) ((chainS n).ap1 (seq h n) d))
          ((congrArg (fun d => Shp.beq .bool ((chainS n).ap1 (seq f n) d) ((chainS n).ap1 (seq h n) d))
            (seq_at (g := g) (lowT_of (arg_low hτ)) p n)).symm.trans e)
        (Shp.ext (shC n a) .bool (seq f n) (seq h n) fun d => Shp.eq_of_beq .bool (e d)) ▸ Shp.beq_refl _ _)
          ((lift_same _ _ s).mp ((FV.EqAt.rw (ap1_low hτ _ _) (ap1_low hτ _ _)).mp (k (ofSeq (lowT_of (arg_low hτ)) p)))),
      fun k _ => (FV.EqAt.rw (ap1_low hτ _ _) (ap1_low hτ _ _)).mpr
        ((lift_same _ _ s).mpr (lift_mono (fun _ e => (Shp.eq_of_beq _ e) ▸ Shp.beq_refl .bool _) k))⟩
  | .fn2 a b _, hτ, f, h, s =>
    let q (n : Nat) (d : (Shp.prod (shC n a) (shC n b)).T) : Bool :=
      Shp.beq .bool ((chainS n).ap2 (seq f n) d.1 d.2) ((chainS n).ap2 (seq h n) d.1 d.2)
    let p (n : Nat) : (Shp.prod (shC n a) (shC n b)).T := Shp.pick (.prod (shC n a) (shC n b)) (q n)
    eqS2.trans ⟨fun k => lift_mono (fun n e =>
        have e := Shp.pick_all (.prod (shC n a) (shC n b)) (q n) ((congr (congrArg (fun d d' => q n (d, d'))
          (seq_at (g := g) (lowT_of (arg_low1 hτ)) (fun n => (p n).1) n)) (seq_at (g := g) (lowT_of (arg_low2 hτ)) (fun n =>
              (p n).2) n)).symm.trans e)
        (Shp.ext (shC n a) ((shC n b).pow .bool) (seq f n) (seq h n) fun d =>
          Shp.ext (shC n b) .bool _ _ fun d' => Shp.eq_of_beq .bool (e (d, d'))) ▸ Shp.beq_refl _ _)
          ((lift_same _ _ s).mp ((FV.EqAt.rw (ap2_low hτ _ _ _) (ap2_low hτ _ _ _)).mp
            (k (ofSeq (lowT_of (arg_low1 hτ)) fun n => (p n).1) (ofSeq (lowT_of (arg_low2 hτ)) fun n => (p n).2)))),
      fun k _ _ => (FV.EqAt.rw (ap2_low hτ _ _ _) (ap2_low hτ _ _ _)).mpr
        ((lift_same _ _ s).mpr (lift_mono (fun _ e => (Shp.eq_of_beq _ e) ▸ Shp.beq_refl .bool _) k))⟩

/-- Every function of the structure respects equality, of any order. -/
theorem ap1_resp {a : Ty} {j : Nat} (f : denC g N (.fn1 a j)) {x x' : denC g N a} {s : InfSet} (h : EqS x x' s) :
    FV.EqAt s ((chains g N).ap1 f x) ((chains g N).ap1 f x') := by
  cases e : lowT N (.fn1 a j) with
  | true =>
    have hf := le_of_lowT e
    exact (FV.EqAt.rw (ap1_low hf _ _) (ap1_low hf _ _)).mpr ((lift_same _ _ s).mpr (lift_mono (fun _ e => (Shp.eq_of_beq _ e)
        ▸ Shp.beq_refl .bool _) ((eq_low (arg_low hf)).mp h)))
  | false =>
    have q (x : denC g N a) : (chains g N).ap1 f x = (Sel.outB _ e f).1 x := Sel.elim_false _ e f _ _
    exact (FV.EqAt.rw (q x) (q x')).mpr ((Sel.outB _ e f).2 x x' s h)
theorem ap2_resp {a b : Ty} {j : Nat} (f : denC g N (.fn2 a b j)) {x x' : denC g N a} {y y' : denC g N b} {s : InfSet} (h : EqS x x' s)
    (k : EqS y y' s) : FV.EqAt s ((chains g N).ap2 f x y) ((chains g N).ap2 f x' y') := by
  cases e : lowT N (.fn2 a b j) with
  | true =>
    have hf := le_of_lowT e
    exact (FV.EqAt.rw (ap2_low hf _ _ _) (ap2_low hf _ _ _)).mpr ((lift_same _ _ s).mpr (lift_mono (fun n e =>
        (Shp.eq_of_beq _ (and_left e)) ▸ (Shp.eq_of_beq _ (and_right e)) ▸ Shp.beq_refl .bool _)
      ((lift_and _ _ s).mp ⟨(eq_low (arg_low1 hf)).mp h, (eq_low (arg_low2 hf)).mp k⟩)))
  | false =>
    have q (x : denC g N a) (y : denC g N b) : (chains g N).ap2 f x y = (Sel.outB _ e f).1 x y := Sel.elim_false _ e f _ _
    exact (FV.EqAt.rw (q x y) (q x' y')).mpr ((Sel.outB _ e f).2.resp x x' y y' s h k)
theorem ap1_congr {a : Ty} {j : Nat} {f f' : denC g N (.fn1 a j)} {x x' : denC g N a} {s : InfSet} (h : EqS f f' s) (k : EqS x x' s) :
    FV.EqAt s ((chains g N).ap1 f x) ((chains g N).ap1 f' x') := (eqS1.mp h x).trans (ap1_resp f' k)
theorem ap2_congr {a b : Ty} {j : Nat} {f f' : denC g N (.fn2 a b j)} {x x' : denC g N a} {y y' : denC g N b} {s : InfSet} (h : EqS f f' s)
    (k : EqS x x' s) (l : EqS y y' s) : FV.EqAt s ((chains g N).ap2 f x y) ((chains g N).ap2 f' x' y') :=
        (eqS2.mp h x y).trans (ap2_resp f' k l)
/-- "Equal to x" is a function of the structure, of every order. -/
theorem eqTo {a : Ty} (j : Nat) (x : denC g N a) : ∃ f : denC g N (.fn1 a j), ∀ z, FV.Eqv ((chains g N).ap1 f z) ((vals g N a).eq x z) := by
  cases e : lowT N (.fn1 a j) with
  | true =>
    have ⟨f, h⟩ := table1 (g := g) (le_of_lowT e) fun n z => Shp.beq (shC n a) (seq x n) z
    exact ⟨f, fun z => (h z).trans fun _ => (eq_low (arg_low (le_of_lowT e))).symm⟩
  | false =>
    exact ⟨high1 e ⟨(vals g N a).eq x, fun z z' s h t ht => ⟨fun k => EqS.trans k (EqS.mono h ht), fun k =>
        EqS.trans k (EqS.mono h ht).symm⟩⟩,
      fun z => .of_eq (ap_high1 e _ z)⟩
/-- Identity by ✱13·01, "every predicative function that holds of x holds of y", is equality in the structure. -/
theorem ident_iff {a : Ty} {x y : denC g N a} {s : InfSet} : ((chains g N).eval (ident x y)).val s ↔ EqS x y s :=
  ⟨fun h => have ⟨f, k⟩ := eqTo 0 x
    (k y s).mp (FV.imp_elim (h f) (infConds.refl s) ((k x s).mpr (EqS.refl x s))),
   fun h f => FV.imp_intro fun t ht k => (ap1_resp f h t ht).mp k⟩

/-! ## What is written out respects equality -/
def EnvEq (s : InfSet) : {Γ : List Ty} → Env (denC g N) Γ → Env (denC g N) Γ → Prop
  | [], _, _ => True
  | _ :: _, v, w => EqS v.1 w.1 s ∧ EnvEq s v.2 w.2
theorem plc_eq {s : InfSet} : {Γ : List Ty} → {τ : Ty} → (i : Plc Γ τ) → {v w : Env (denC g N) Γ} → EnvEq s v w → EqS (i.get v) (i.get w) s
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_eq i h.2
theorem arg_eq {s : InfSet} {Γ : List Ty} {τ : Ty} : (x : Arg (denC g N) Γ τ) → {v w : Env (denC g N) Γ} → EnvEq s v w →
    EqS (x.get v) (x.get w) s
  | .plc i, _, _, h => plc_eq i h
  | .con c, _, _, _ => EqS.refl c s
/-- A formula written out, in variables of any orders, has the same truth value at equal values of its variables. -/
theorem wide_resp {q : Bool} {K M : Nat} {Γ : List Ty} {φ : Env (denC g N) Γ → QF (denC g N)} (h : Wide q K M φ) {s : InfSet} :
    ∀ {v w}, EnvEq s v w → FV.EqAt s ((chains g N).eval (φ v)) ((chains g N).eval (φ w)) := by
  induction h with
  | const p => exact fun _ => .refl _
  | atom P xs => exact fun _ => .refl _
  | app1 f x _ => exact fun e => ap1_congr (arg_eq f e) (arg_eq x e)
  | app2 f x y _ => exact fun e => ap2_congr (arg_eq f e) (arg_eq x e) (arg_eq y e)
  | left F x z _ _ => exact fun e => ap2_resp F (arg_eq x e) (EqS.refl z s)
  | right F z x _ _ => exact fun e => ap2_resp F (EqS.refl z s) (arg_eq x e)
  | neg _ ih => exact fun e => (ih e).neg
  | or _ _ ih1 ih2 => exact fun e => (ih1 e).or (ih2 e)
  | all _ _ ih => exact fun e => .all fun d => ih ⟨EqS.refl d s, e⟩
  | congr l _ ih => exact fun {v w} e => (FV.EqAt.rw (congrArg _ (l v)) (congrArg _ (l w))).mpr (ih e)
theorem out1_resp {a : Ty} {ψ : denC g N a → QF (denC g N)} : Out1 ψ → Resp1 (vals g N a) fun x => (chains g N).eval (ψ x)
  | ⟨_, _, _, h⟩, x, x', _, e => wide_resp h (v := (x, ())) (w := (x', ())) ⟨e, trivial⟩
theorem out2_resp {a b : Ty} {ψ : denC g N a → denC g N b → QF (denC g N)} : Out2 ψ →
    Resp2 (vals g N a) (vals g N b) fun x y => (chains g N).eval (ψ x y)
  | ⟨_, _, _, h⟩, x, x', y, y', _, e, k => wide_resp h (v := (x, y, ())) (w := (x', y', ())) ⟨e, k, trivial⟩

/-! ## A formula in variables of order N at most, chain by chain -/
/-- The step at a quantifier: if the statement is false for some value over each of infinitely many chains, then the
    sequence that picks such a value over each is one value of the type, and the statement is false of it. -/
theorem all_step {τ : Ty} (hτ : τ.ord ≤ N) {s : InfSet} {f : denC g N τ → FV infConds} {b : ∀ n, (chainS n).den τ → Bool}
    (h : ∀ d, FV.EqAt s (f d) (lift fun n => b n (seq d n))) : FV.EqAt s (FV.all f) (lift fun n => (chainS n).A τ (b n)) := fun t ht =>
  ⟨fun k => lift_mono (fun n e => (congrArg (b n) (seq_at (lowT_of hτ) _ n)).symm.trans e)
      ((h (ofSeq (lowT_of hτ) fun n => Shp.pick (shC n τ) (b n)) t ht).mp (k _)),
   fun k d => (h d t ht).mpr (lift_mono (fun n e => ((chainS n).hA τ _).mp e _) k)⟩
/-- The values of the variables over the chain n. -/
def envAt (n : Nat) : {Γ : List Ty} → Env (denC g N) Γ → Env (chainS n).den Γ
  | [], _ => ()
  | _ :: _, v => (seq v.1 n, envAt n v.2)
def argAt (n : Nat) {Γ : List Ty} {τ : Ty} : Arg (denC g N) Γ τ → Arg (chainS n).den Γ τ
  | .plc i => .plc i
  | .con c => .con (seq c n)
theorem plc_at (n : Nat) : {Γ : List Ty} → {τ : Ty} → (i : Plc Γ τ) → (v : Env (denC g N) Γ) → i.get (envAt n v) = seq (i.get v) n
  | _, _, .z, _ => rfl
  | _, _, .s i, v => plc_at n i v.2
theorem arg_at (n : Nat) {Γ : List Ty} {τ : Ty} : (x : Arg (denC g N) Γ τ) → (v : Env (denC g N) Γ) →
    (argAt n x).get (envAt n v) = seq (x.get v) n
  | .plc i, v => plc_at n i v
  | .con _, _ => rfl
/-- In one argument, the other assigned, a predicative function of two is, with g = `true`, a sequence at densely many
    conditions. -/
theorem seq_left {a b : Ty} (hg : g = true) (h : (Ty.pred1 a).ord ≤ N) (F : denC g N (Ty.pred2 a b)) (z : denC g N b) :
    SeqLike (vals g N a) fun x => (chains g N).ap2 F x z := by
  cases e : lowT N (Ty.pred2 a b) with
  | true => exact .of fun s => ⟨fun n x => (chainS n).ap2 (seq F n) x (seq z n), fun x => FV.Eqv.at (.of_eq (ap2_low (le_of_lowT e) F x z))⟩
  | false =>
    exact fun s k => (Sel.outB _ e F).2.left hg rfl h z s fun t ht ⟨f, l⟩ => k t ht ⟨f,
      fun x => FV.EqAt.trans (FV.Eqv.of_eq (Sel.elim_false _ e F _ _)).at (l x)⟩
theorem seq_right {a b : Ty} (hg : g = true) (h : (Ty.pred1 b).ord ≤ N) (F : denC g N (Ty.pred2 a b)) (z : denC g N a) :
    SeqLike (vals g N b) fun x => (chains g N).ap2 F z x := by
  cases e : lowT N (Ty.pred2 a b) with
  | true => exact .of fun s => ⟨fun n x => (chainS n).ap2 (seq F n) (seq z n) x, fun x => FV.Eqv.at (.of_eq (ap2_low (le_of_lowT e) F z x))⟩
  | false =>
    exact fun s k => (Sel.outB _ e F).2.right hg rfl h z s fun t ht ⟨f, l⟩ => k t ht ⟨f,
      fun x => FV.EqAt.trans (FV.Eqv.of_eq (Sel.elim_false _ e F _ _)).at (l x)⟩
/-- At densely many conditions, a formula of `Wide g N (N + 1)` holds as some statement about the chains does. A part p without the
    places is true or false throughout, at densely many conditions. -/
theorem tr_wide {Γ : List Ty} {φ : Env (denC g N) Γ → QF (denC g N)} (h : Wide g N (N + 1) φ) :
    FV.Dense fun s : infConds.C => ∃ b : ∀ n, Env (chainS n).den Γ → Bool, ∀ v,
      FV.EqAt s ((chains g N).eval (φ v)) (lift fun n => b n (envAt n v)) := by
  induction h with
  | const p => exact fun s k => k s (infConds.refl s) ⟨fun _ _ => false, fun _ t ht =>
      ⟨fun h => (k t ht ⟨fun _ _ => true, fun _ r hr => ⟨fun _ => lift_true fun _ _ => rfl,
        fun _ => ((chains g N).eval p).mono hr h⟩⟩).elim,
       fun h => ((lift_bot t).mpr h).elim⟩⟩
  | atom P xs => exact .of fun s => ⟨fun _ _ => false, fun _ => lift_bot.at⟩
  | app1 f x h => exact .of fun s => ⟨fun n e => (chainS n).ap1 ((argAt n f).get e) ((argAt n x).get e), fun v => FV.Eqv.at
      ((FV.Eqv.of_eq (ap1_low h _ _)).trans (lift_congr fun n => (congr (congrArg (chainS n).ap1 (arg_at n f v)) (arg_at n x v)).symm))⟩
  | app2 f x y h =>
    exact .of fun s => ⟨fun n e => (chainS n).ap2 ((argAt n f).get e) ((argAt n x).get e) ((argAt n y).get e), fun v => FV.Eqv.at
      ((FV.Eqv.of_eq (ap2_low h _ _ _)).trans (lift_congr fun n =>
        (congr (congr (congrArg (chainS n).ap2 (arg_at n f v)) (arg_at n x v)) (arg_at n y v)).symm))⟩
  | left F x z hg h => exact fun s k => seq_left hg h F z s fun t ht ⟨f, l⟩ => k t ht ⟨fun n e => f n ((argAt n x).get e), fun v =>
      (l (x.get v)).trans (lift_congr fun n => congrArg (f n) (arg_at n x v).symm).at⟩
  | right F z x hg h => exact fun s k => seq_right hg h F z s fun t ht ⟨f, l⟩ => k t ht ⟨fun n e => f n ((argAt n x).get e), fun v =>
      (l (x.get v)).trans (lift_congr fun n => congrArg (f n) (arg_at n x v).symm).at⟩
  | neg _ ih => exact fun s k => ih s fun t ht ⟨b, l⟩ => k t ht ⟨fun n e => !(b n e), fun v => (l v).neg.trans (lift_neg _).at⟩
  | or _ _ ih1 ih2 =>
    intro s k
    refine ih1 s fun t ht ⟨b, l⟩ => ih2 t fun r hr ⟨c, m⟩ => ?_
    exact k r (infConds.trans ht hr) ⟨fun n e => b n e || c n e, fun v => (((l v).mono hr).or (m v)).trans (lift_or _ _).at⟩
  | @all Γ τ φ hτ _ ih =>
    intro s k
    refine ih s fun t ht ⟨b, l⟩ => ?_
    exact k t ht ⟨fun n e => (chainS n).A τ fun z => b n (z, e), fun v => all_step (Nat.le_of_lt_succ hτ) fun d => l (d, v)⟩
  | congr e _ ih => exact fun s k => ih s fun t ht ⟨b, l⟩ => k t ht ⟨b, fun v => (FV.EqAt.rw (congrArg _ (e v)) rfl).mpr (l v)⟩
theorem seqLike_wide {a : Ty} {ψ : denC g N a → QF (denC g N)} (h : Wide g N (N + 1) (Γ := [a]) fun v => ψ v.1) :
    SeqLike (vals g N a) fun x => (chains g N).eval (ψ x) := fun s k =>
  tr_wide h s fun t ht ⟨b, l⟩ => k t ht ⟨fun n x => b n (x, ()), fun x => l (x, ())⟩

/-! ## Soundness -/
/-- Every theorem of a system of the kind `Below g N`, at the structure's own variables, is true in it. -/
theorem chains_sound {S : Sys (denC g N)} (hS : Below g N S) {p : QF (denC g N)} (h : QThm S p) : ((chains g N).eval p).Valid :=
  (chains g N).sound hS.red
    (fun hc {a j} ψ hψ => match e : lowT N (.fn1 a j) with
      | true => fun s k => tr_wide (hS.one hc (le_of_lowT e) ψ hψ) s fun t ht ⟨b, l⟩ =>
          have ⟨f, m⟩ := table1 (le_of_lowT e) fun n x => b n (x, ())
          k t ht ⟨f, fun x => (l (x, ())).trans (m x).symm.at⟩
      | false => .of fun _ =>
          have R : Resp1 (vals g N a) fun x => (chains g N).eval (ψ x) := out1_resp (hS.out1 hc ψ hψ)
          ⟨high1 e ⟨_, R⟩, fun x => (FV.Eqv.of_eq (ap_high1 e ⟨_, R⟩ x).symm).at⟩)
    (fun hc {a b j} ψ hψ => match e : lowT N (.fn2 a b j) with
      | true => fun s k => tr_wide (hS.two hc (le_of_lowT e) ψ hψ) s fun t ht ⟨b, l⟩ =>
          have ⟨f, m⟩ := table2 (le_of_lowT e) fun n x y => b n (x, y, ())
          k t ht ⟨f, fun x y => (l (x, y, ())).trans (m x y).symm.at⟩
      | false => .of fun _ =>
          have T : Two (vals g N a) (vals g N b) g N j fun x y => (chains g N).eval (ψ x y) := ⟨out2_resp (hS.out2 hc ψ hψ),
            fun hg hj h y => by subst hj; exact seqLike_wide (hS.left hg hc h ψ hψ y),
            fun hg hj h x => by subst hj; exact seqLike_wide (hS.right hg hc h ψ hψ x)⟩
          ⟨high2 e ⟨_, T⟩, fun x y => (FV.Eqv.of_eq (ap_high2 e ⟨_, T⟩ x y).symm).at⟩) h
end WithoutRed
end PM

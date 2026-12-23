import PM.WithoutRed.Induction.Chains
import PM.WithoutRed.AppendixB.Grammar
/-!
  A structure for the grammar of PM/WithoutRed/AppendixB/Grammar.lean in which the orders up to N see each finite chain by itself, and the
  higher orders see all the chains together.

  The chains and the truth values are those of PM/WithoutRed/Induction/Chains.lean: for each number n the chain 0, …, n + 1, and for a
  statement the infinite sets of chains on which it holds with finitely many exceptions.

  The difficulty of this grammar is that a function of low order has to be given a value for arguments of high order. It is met as follows.
  - `D a`: the values of a type a, of whatever order. An individual is a sequence of members, one from each chain. A function of a type
    is any function on all the values of its arguments that respects their equality; two functions are equal if they have the same
    values for all arguments.
  - `Low a d s`: the value d has the inner part s, where s is a sequence of truth tables, one for each chain. A function d has the inner
    part s if, for arguments that have inner parts, its values are those of s, chain by chain. For the other arguments nothing is asked of d.
  - A variable of order N at most takes the values that have an inner part (`Val`); one of higher order takes all values.

  So a function of low order may do anything at an argument of high order. This is no matter for comprehension: a formula whose given and
  apparent variables are all of order N at most, applied to an argument with an inner part, never meets a value without one (`tr`). So
  it holds chain by chain as some statement about the inner parts does, and the function it determines has an inner part. For the step at
  a quantifier each sequence of tables has to be the inner part of some value (`low_surj`).

  `sound`: what follows from `Full` is true in the structure. That is comprehension by orders with the values fixed at arguments of all
  orders, ✱13·101 for individuals and all orders, and extensionality with its condition (`ExtLow`).
-/
namespace PM
namespace AppendixB
open WithoutRed

abbrev TV : Type := FV infConds

/-! ## Truth tables over one chain -/
@[reducible] def shp (n : Nat) : STy → Shp
  | .ind => Shp.chain (n + 1)
  | .fn1 a => (shp n a).pow .bool
  | .fn2 a b => (shp n a).pow ((shp n b).pow .bool)
abbrev Tab (n : Nat) (a : STy) : Type := (shp n a).T
def at1 {n : Nat} {a : STy} (f : Tab n (.fn1 a)) (x : Tab n a) : Bool := Shp.ap (shp n a) .bool f x
def at2 {n : Nat} {a b : STy} (f : Tab n (.fn2 a b)) (x : Tab n a) (y : Tab n b) : Bool :=
  Shp.ap (shp n b) .bool (Shp.ap (shp n a) ((shp n b).pow .bool) f x) y
def tab1 {n : Nat} {a : STy} (g : Tab n a → Bool) : Tab n (.fn1 a) := Shp.lam (shp n a) .bool g
def tab2 {n : Nat} {a b : STy} (g : Tab n a → Tab n b → Bool) : Tab n (.fn2 a b) :=
  Shp.lam (shp n a) ((shp n b).pow .bool) fun x => Shp.lam (shp n b) .bool (g x)
theorem at_tab1 {n : Nat} {a : STy} (g : Tab n a → Bool) (x : Tab n a) : at1 (tab1 g) x = g x := Shp.ap_lam (shp n a) .bool g x
theorem at_tab2 {n : Nat} {a b : STy} (g : Tab n a → Tab n b → Bool) (x : Tab n a) (y : Tab n b) : at2 (tab2 g) x y = g x y :=
  (congrArg (fun f => Shp.ap (shp n b) .bool f y) (Shp.ap_lam (shp n a) ((shp n b).pow .bool) _ x)).trans (Shp.ap_lam (shp n b) .bool _ y)
def beqT {n : Nat} {a : STy} (x y : Tab n a) : Bool := Shp.beq (shp n a) x y
theorem beqT_refl {n : Nat} {a : STy} (x : Tab n a) : beqT x x = true := Shp.beq_refl _ x
theorem eq_of_beqT {n : Nat} {a : STy} {x y : Tab n a} (h : beqT x y = true) : x = y := Shp.eq_of_beq _ h
/-- "For all values in the table", computed. -/
def allT {n : Nat} {a : STy} (g : Tab n a → Bool) : Bool := g (Shp.pick (shp n a) g)
theorem allT_iff {n : Nat} {a : STy} {g : Tab n a → Bool} : allT g = true ↔ ∀ x, g x = true := ⟨Shp.pick_all _ g, fun h => h _⟩
/-- An argument at which two tables differ, if there is one. -/
def diff1 {n : Nat} {a : STy} (f h : Tab n (.fn1 a)) : Tab n a := Shp.pick (shp n a) fun x => Shp.beq .bool (at1 f x) (at1 h x)
theorem diff1_eq {n : Nat} {a : STy} {f h : Tab n (.fn1 a)} (e : Shp.beq .bool (at1 f (diff1 f h)) (at1 h (diff1 f h)) = true) :
    beqT (a := .fn1 a) f h = true :=
  have k : f = h := Shp.ext (shp n a) .bool f h fun x =>
    Shp.eq_of_beq .bool (Shp.pick_all (shp n a) (fun x => Shp.beq .bool (at1 f x) (at1 h x)) e x)
  k ▸ beqT_refl (a := .fn1 a) f
def diff2 {n : Nat} {a b : STy} (f h : Tab n (.fn2 a b)) : Tab n a × Tab n b :=
  Shp.pick (.prod (shp n a) (shp n b)) fun z => Shp.beq .bool (at2 f z.1 z.2) (at2 h z.1 z.2)
theorem diff2_eq {n : Nat} {a b : STy} {f h : Tab n (.fn2 a b)}
    (e : Shp.beq .bool (at2 f (diff2 f h).1 (diff2 f h).2) (at2 h (diff2 f h).1 (diff2 f h).2) = true) : beqT (a := .fn2 a b) f h = true :=
  have k : f = h := Shp.ext (shp n a) ((shp n b).pow .bool) f h fun x => Shp.ext (shp n b) .bool _ _ fun y =>
    Shp.eq_of_beq .bool (Shp.pick_all (.prod (shp n a) (shp n b)) (fun z => Shp.beq .bool (at2 f z.1 z.2) (at2 h z.1 z.2)) e (x, y))
  k ▸ beqT_refl (a := .fn2 a b) f
abbrev Seq (a : STy) : Type := ∀ n, Tab n a

/-! ## The values, and their equality -/
set_option genInjectivity false in
structure Dom where
  D : Type
  eq : D → D → TV
def dom : STy → Dom
  | .ind => ⟨Seq .ind, fun x y => lift fun n => beqT (x n) (y n)⟩
  | .fn1 a => ⟨{ f : (dom a).D → TV // ∀ x x' c, ((dom a).eq x x').val c → FV.EqAt c (f x) (f x') },
      fun f h => FV.all fun x => (f.1 x).same (h.1 x)⟩
  | .fn2 a b => ⟨{ f : (dom a).D → (dom b).D → TV // ∀ x x' y y' c, ((dom a).eq x x').val c → ((dom b).eq y y').val c →
        FV.EqAt c (f x y) (f x' y') },
      fun f h => FV.all fun x => FV.all fun y => (f.1 x y).same (h.1 x y)⟩
abbrev D (a : STy) : Type := (dom a).D
/-- x and y are equal at the condition c. -/
def EqD {a : STy} (x y : D a) (c : InfSet) : Prop := ((dom a).eq x y).val c
def fun1 {a : STy} (f : D (.fn1 a)) (x : D a) : TV := f.1 x
def fun2 {a b : STy} (f : D (.fn2 a b)) (x : D a) (y : D b) : TV := f.1 x y
theorem eqD1 {a : STy} {f h : D (.fn1 a)} {c : InfSet} : EqD f h c ↔ ∀ x, FV.EqAt c (fun1 f x) (fun1 h x) :=
  ⟨fun k x => FV.same_iff.mp (k x), fun k x => FV.same_iff.mpr (k x)⟩
theorem eqD2 {a b : STy} {f h : D (.fn2 a b)} {c : InfSet} : EqD f h c ↔ ∀ x y, FV.EqAt c (fun2 f x y) (fun2 h x y) :=
  ⟨fun k x y => FV.same_iff.mp (k x y), fun k x y => FV.same_iff.mpr (k x y)⟩
theorem EqD.mono {a : STy} {x y : D a} {c c' : InfSet} (h : EqD x y c) (hc : infConds.Ext c' c) : EqD x y c' := ((dom a).eq x y).mono hc h
theorem EqD.refl : {a : STy} → (x : D a) → (c : InfSet) → EqD x x c
  | .ind, x, c => lift_valid (fun n => beqT_refl (x n)) c
  | .fn1 _, _, _ => eqD1.mpr fun _ => .refl _
  | .fn2 _ _, _, _ => eqD2.mpr fun _ _ => .refl _
theorem EqD.symm : {a : STy} → {x y : D a} → {c : InfSet} → EqD x y c → EqD y x c
  | .ind, _, _, _, h => lift_mono (fun _ e => (eq_of_beqT e) ▸ beqT_refl _) h
  | .fn1 _, _, _, _, h => eqD1.mpr fun x => (eqD1.mp h x).symm
  | .fn2 _ _, _, _, _, h => eqD2.mpr fun x y => (eqD2.mp h x y).symm
theorem EqD.trans : {a : STy} → {x y z : D a} → {c : InfSet} → EqD x y c → EqD y z c → EqD x z c
  | .ind, _, _, _, c, h, k => lift_mono (fun _ e => (eq_of_beqT (and_right e)) ▸ and_left e) ((lift_and _ _ c).mp ⟨h, k⟩)
  | .fn1 _, _, _, _, _, h, k => eqD1.mpr fun x => (eqD1.mp h x).trans (eqD1.mp k x)
  | .fn2 _ _, _, _, _, _, h, k => eqD2.mpr fun x y => (eqD2.mp h x y).trans (eqD2.mp k x y)

/-! ## Inner parts -/
/-- The value d has the inner part s. -/
def Low : (a : STy) → D a → Seq a → Prop
  | .ind, d, s => ∀ n, d n = s n
  | .fn1 a, f, s => ∀ x t, Low a x t → FV.Eqv (fun1 f x) (lift fun n => at1 (s n) (t n))
  | .fn2 a b, f, s => ∀ x t y u, Low a x t → Low b y u → FV.Eqv (fun2 f x y) (lift fun n => at2 (s n) (t n) (u n))
theorem lift_eq {b b' : Nat → Bool} {c : InfSet} (h : (lift fun n => Shp.beq .bool (b n) (b' n)).val c) : FV.EqAt c (lift b) (lift b') :=
  (lift_same b b' c).mpr h
/-- "Some value of the family", with a double negation. -/
abbrev some' {I : Type} (f : I → TV) : TV := (FV.all fun i => (f i).neg).neg
theorem some_intro {I : Type} {f : I → TV} (i : I) {c : InfSet} (h : (f i).val c) : (some' f).val c := fun _ hr k =>
  k i _ (infConds.refl _) ((f i).mono hr h)
theorem some_elim {I : Type} {f : I → TV} {q : TV} {c : InfSet} (h : (some' f).val c)
    (k : ∀ i r, infConds.Ext r c → (f i).val r → q.val r) : q.val c := q.reg fun t ht hn => h t ht fun i r hr hi =>
  hn r hr (k i r (infConds.trans ht hr) hi)
/-- Every sequence of tables is the inner part of some value, and if two values with inner parts are equal at a condition, their inner
    parts are the same at almost all chains in it. -/
theorem low_both : (a : STy) → (∀ s : Seq a, ∃ d, Low a d s) ∧
    ∀ {x y : D a} {s t : Seq a} {c : InfSet}, Low a x s → Low a y t → EqD x y c → (lift fun n => beqT (s n) (t n)).val c
  | .ind => ⟨fun s => ⟨s, fun _ => rfl⟩, fun hx hy h => lift_mono (fun n e => hx n ▸ hy n ▸ e) h⟩
  | .fn1 a =>
    have ⟨sa, ea⟩ := low_both a
    ⟨fun s => ⟨⟨fun x => some' fun p : { p : D a × Seq a // Low a p.1 p.2 } => ((dom a).eq x p.1.1).and (lift fun n => at1 (s n) (p.1.2 n)),
        fun x x' c (h : EqD x x' c) _ hc => ⟨fun k => some_elim k fun p _ hr hp => some_intro p ⟨((h.mono hc).mono hr).symm.trans hp.1, hp.2⟩,
          fun k => some_elim k fun p _ hr hp => some_intro p ⟨((h.mono hc).mono hr).trans hp.1, hp.2⟩⟩⟩,
      fun x t hx c => ⟨fun k => some_elim k fun p r _ hp => lift_mono (fun _ e => (eq_of_beqT (and_right e)) ▸ and_left e)
          ((lift_and _ _ r).mp ⟨hp.2, ea hx p.2 hp.1⟩),
        fun k => some_intro (f := fun p : { p : D a × Seq a // Low a p.1 p.2 } => ((dom a).eq x p.1.1).and _) ⟨(x, t), hx⟩
          ⟨EqD.refl x c, k⟩⟩⟩,
    fun {_ _ s t c} hf hh k =>
      have ⟨d, hd⟩ := sa fun n => diff1 (s n) (t n)
      lift_mono (fun _ e => diff1_eq e) ((lift_same _ _ c).mp (((hf d _ hd).at.symm.trans (eqD1.mp k d)).trans (hh d _ hd).at))⟩
  | .fn2 a b =>
    have ⟨sa, ea⟩ := low_both a
    have ⟨sb, eb⟩ := low_both b
    ⟨fun s => ⟨⟨fun x y => some' fun p : { p : (D a × Seq a) × (D b × Seq b) // Low a p.1.1 p.1.2 ∧ Low b p.2.1 p.2.2 } =>
          (((dom a).eq x p.1.1.1).and ((dom b).eq y p.1.2.1)).and (lift fun n => at2 (s n) (p.1.1.2 n) (p.1.2.2 n)),
        fun x x' y y' c (h : EqD x x' c) (h' : EqD y y' c) _ hc =>
          ⟨fun k => some_elim k fun p _ hr hp => some_intro p
              ⟨⟨((h.mono hc).mono hr).symm.trans hp.1.1, ((h'.mono hc).mono hr).symm.trans hp.1.2⟩, hp.2⟩,
          fun k => some_elim k fun p _ hr hp => some_intro p
              ⟨⟨((h.mono hc).mono hr).trans hp.1.1, ((h'.mono hc).mono hr).trans hp.1.2⟩, hp.2⟩⟩⟩,
      fun x t y u hx hy c => ⟨fun k => some_elim k fun p r _ hp =>
          lift_mono (fun _ e => (eq_of_beqT (and_right (and_left e))) ▸ (eq_of_beqT (and_right e)) ▸ and_left (and_left e))
            ((lift_and _ _ r).mp ⟨(lift_and _ _ r).mp ⟨hp.2, ea hx p.2.1 hp.1.1⟩, eb hy p.2.2 hp.1.2⟩),
        fun k => some_intro (f := fun p : { p : (D a × Seq a) × (D b × Seq b) // Low a p.1.1 p.1.2 ∧ Low b p.2.1 p.2.2 } =>
            (((dom a).eq x p.1.1.1).and ((dom b).eq y p.1.2.1)).and _) ⟨((x, t), (y, u)), hx, hy⟩ ⟨⟨EqD.refl x c, EqD.refl y c⟩, k⟩⟩⟩,
    fun {_ _ s t c} hf hh k =>
      have ⟨d, hd⟩ := sa fun n => (diff2 (s n) (t n)).1
      have ⟨d', hd'⟩ := sb fun n => (diff2 (s n) (t n)).2
      lift_mono (fun _ e => diff2_eq e)
        ((lift_same _ _ c).mp (((hf d _ d' _ hd hd').at.symm.trans (eqD2.mp k d d')).trans (hh d _ d' _ hd hd').at))⟩
theorem low_surj {a : STy} (s : Seq a) : ∃ d, Low a d s := (low_both a).1 s
theorem low_eq {a : STy} {x y : D a} {s t : Seq a} {c : InfSet} (hx : Low a x s) (hy : Low a y t) (h : EqD x y c) :
    (lift fun n => beqT (s n) (t n)).val c := (low_both a).2 hx hy h

/-! ## The structure -/
set_option genInjectivity false in
/-- What a variable of the type a and the order o takes: a value, with an inner part if the order is N at most. -/
structure Val (N : Nat) (a : STy) (o : Ord a) where
  d : D a
  s : lev o ≤ N → { s : Seq a // Low a d s }
variable {N : Nat}
/-- The truth value of a formula. -/
def eval : BF (Val N) → TV
  | .app1 f x => fun1 f.d x.d
  | .app2 f x y => fun2 f.d x.d y.d
  | .neg p => (eval p).neg
  | .or p q => (eval p).or (eval q)
  | .all φ => FV.all fun x => eval (φ x)
/-- A value with an inner part, for a variable of any order. -/
def low {a : STy} (o : Ord a) (d : D a) (s : Seq a) (h : Low a d s) : Val N a o := ⟨d, fun _ => ⟨s, h⟩⟩
/-- Any value, for a variable of an order above N. An individual has an inner part always. -/
def high {a : STy} (o : Ord a) (h : N < lev o) (d : D a) : Val N a o := ⟨d, fun k => (Nat.not_le_of_gt h k).elim⟩
def indV (d : D .ind) : Val N .ind () := low () d d fun _ => rfl
/-- Any value, for a variable of some order. -/
def anyV : {a : STy} → D a → Any (Val N) a
  | .ind, d => ⟨(), indV d⟩
  | .fn1 _, d => ⟨N, high N (Nat.lt_succ_self N) d⟩
  | .fn2 _ _, d => ⟨N, high N (Nat.lt_succ_self N) d⟩
theorem anyV_d : {a : STy} → (d : D a) → (anyV (N := N) d).v.d = d
  | .ind, _ => rfl
  | .fn1 _, _ => rfl
  | .fn2 _ _, _ => rfl
/-- Any value, for an order that is not below N' > N. -/
theorem topV {N' : Nat} (h : N < N') : {a : STy} → (o : Ord a) → Top N' o → (d : D a) → ∃ x : Val N a o, x.d = d
  | .ind, _, _, d => ⟨indV d, rfl⟩
  | .fn1 _, k, l, d => ⟨high k (Nat.lt_of_lt_of_le h l) d, rfl⟩
  | .fn2 _ _, k, l, d => ⟨high k (Nat.lt_of_lt_of_le h l) d, rfl⟩

/-! ## Every formula written out respects equality -/
@[reducible] def EnvEq (c : InfSet) : {Γ : List STy} → Env (Val N) Γ → Env (Val N) Γ → Prop
  | [], _, _ => True
  | _ :: _, v, w => EqD v.1.v.d w.1.v.d c ∧ EnvEq c v.2 w.2
theorem EnvEq.refl (c : InfSet) : {Γ : List STy} → (v : Env (Val N) Γ) → EnvEq c v v
  | [], _ => trivial
  | _ :: _, v => ⟨EqD.refl _ c, EnvEq.refl c v.2⟩
theorem plc_eq {c : InfSet} : {Γ : List STy} → {a : STy} → (i : Plc Γ a) → {v w : Env (Val N) Γ} → EnvEq c v w →
    EqD (i.get v).v.d (i.get w).v.d c
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_eq i h.2
theorem resp {M : Nat} {Γ : List STy} {φ : Env (Val N) Γ → BF (Val N)} (h : Wr M φ) {c : InfSet} :
    ∀ {v w}, EnvEq c v w → FV.EqAt c (eval (φ v)) (eval (φ w)) := by
  induction h with
  | app1 f x => exact fun {v w} e => (eqD1.mp (plc_eq f e) _).trans ((f.get w).v.d.2 _ _ c (plc_eq x e))
  | app2 f x y => exact fun {v w} e => (eqD2.mp (plc_eq f e) _ _).trans ((f.get w).v.d.2 _ _ _ _ c (plc_eq x e) (plc_eq y e))
  | neg _ ih => exact fun e => (ih e).neg
  | or _ _ ih1 ih2 => exact fun e => (ih1 e).or (ih2 e)
  | all o _ _ ih => exact fun e => .all fun d => ih ⟨EqD.refl _ c, e⟩

/-! ## A formula in variables of order N at most, chain by chain -/
@[reducible] def TEnv (n : Nat) : List STy → Type
  | [] => Unit
  | a :: Γ => Tab n a × TEnv n Γ
@[reducible] def Plc.tab {n : Nat} : {Γ : List STy} → {a : STy} → Plc Γ a → TEnv n Γ → Tab n a
  | _, _, .z, e => e.1
  | _, _, .s i, e => i.tab e.2
/-- The variables v have the inner parts e. -/
@[reducible] def Rel : {Γ : List STy} → Env (Val N) Γ → (∀ n, TEnv n Γ) → Prop
  | [], _, _ => True
  | a :: _, v, e => Low a v.1.v.d (fun n => (e n).1) ∧ Rel v.2 fun n => (e n).2
theorem plc_rel : {Γ : List STy} → {a : STy} → (i : Plc Γ a) → {v : Env (Val N) Γ} → {e : ∀ n, TEnv n Γ} → Rel v e →
    Low a (i.get v).v.d fun n => i.tab (e n)
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_rel i h.2
/-- Variables of order N at most have inner parts. -/
theorem rel_of : {Γ : List STy} → (v : Env (Val N) Γ) → v.le N → ∃ e, Rel v e
  | [], _, _ => ⟨fun _ => (), trivial⟩
  | _ :: _, v, h =>
    have ⟨e, he⟩ := rel_of v.2 h.2
    ⟨fun n => ((v.1.v.s h.1).1 n, e n), (v.1.v.s h.1).2, he⟩
/-- The step at a quantifier: if a statement fails for some table over each of infinitely many chains, choose such a table over each. The
    sequence is the inner part of some value, and the statement fails of that. -/
theorem all_step {a : STy} {o : Ord a} (ho : lev o ≤ N) {f : Val N a o → TV} {b : ∀ n, Tab n a → Bool}
    (h : ∀ x s, Low a x.d s → FV.Eqv (f x) (lift fun n => b n (s n))) : FV.Eqv (FV.all f) (lift fun n => allT (b n)) := fun c =>
  ⟨fun k => have ⟨d, hd⟩ := low_surj fun n => Shp.pick (shp n a) (b n)
      (h (low o d _ hd) _ hd c).mp (k _),
   fun k x => (h x _ (x.s ho).2 c).mpr (lift_mono (fun _ e => allT_iff.mp e _) k)⟩
/-- A formula whose apparent variables are of order N at most holds, for variables with inner parts, as some statement about these does, chain
    by chain. -/
theorem tr {M : Nat} (hM : M ≤ N + 1) {Γ : List STy} {φ : Env (Val N) Γ → BF (Val N)} (h : Wr M φ) :
    ∃ b : ∀ n, TEnv n Γ → Bool, ∀ v e, Rel v e → FV.Eqv (eval (φ v)) (lift fun n => b n (e n)) := by
  induction h with
  | app1 f x => exact ⟨fun n e => at1 (f.tab e) (x.tab e), fun v e r => plc_rel f r _ _ (plc_rel x r)⟩
  | app2 f x y => exact ⟨fun n e => at2 (f.tab e) (x.tab e) (y.tab e), fun v e r => plc_rel f r _ _ _ _ (plc_rel x r) (plc_rel y r)⟩
  | neg _ ih => exact have ⟨b, l⟩ := ih; ⟨fun n e => !(b n e), fun v e r => (l v e r).neg.trans (lift_neg _)⟩
  | or _ _ ih1 ih2 =>
    exact have ⟨b, l⟩ := ih1; have ⟨c, m⟩ := ih2
      ⟨fun n e => b n e || c n e, fun v e r => ((l v e r).or (m v e r)).trans (lift_or _ _)⟩
  | all o ho _ ih =>
    exact have ⟨b, l⟩ := ih
      ⟨fun n e => allT fun z => b n (z, e), fun v e r => all_step (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ho hM)) fun x s hx =>
        l (⟨o, x⟩, v) (fun n => (s n, e n)) ⟨hx, r⟩⟩

/-! ## Soundness -/
theorem and_val {p q : BF (Val N)} {c : InfSet} : (eval (and p q)).val c ↔ (eval p).val c ∧ (eval q).val c :=
  ⟨fun h => have h := FV.negneg_elim h; ⟨FV.negneg_elim h.1, FV.negneg_elim h.2⟩,
   fun h => FV.negneg_intro ⟨FV.negneg_intro h.1, FV.negneg_intro h.2⟩⟩
theorem iff_val {p q : BF (Val N)} {c : InfSet} : (eval (iff p q)).val c ↔ FV.EqAt c (eval p) (eval q) :=
  and_val.trans (FV.same_iff (x := eval p) (y := eval q))
theorem allL_val {a : STy} {φ : Any (Val N) a → BF (Val N)} {c : InfSet} (h : ∀ x, (eval (φ x)).val c) :
    (o : Ord a) → (L : List (Ord a)) → (eval (allL o L φ)).val c
  | _, [] => fun _ => h _
  | _, u :: L => and_val.mpr ⟨fun _ => h _, allL_val h u L⟩
/-- What follows from formulas true in the structure is true in it. -/
theorem sound_of {A : BF (Val N) → Prop} (hA : ∀ {p}, A p → (eval p).Valid) {p : BF (Val N)} (h : BThm A p) : (eval p).Valid := by
  induction h with
  | ax h => exact hA h
  | mp _ _ ih1 ih2 => exact FV.valid_mp ih1 ih2
  | taut p => exact FV.valid_imp fun _ h => FV.ax_taut h
  | add p q => exact FV.valid_imp fun _ h => FV.ax_add h
  | perm p q => exact FV.valid_imp fun _ h => FV.ax_perm h
  | assoc p q r => exact FV.valid_imp fun _ h => FV.ax_assoc h
  | sum p q r => exact FV.valid_imp fun _ h => FV.ax_sum h
  | inst φ y => exact FV.valid_imp fun _ h => h y
  | gen _ ih => exact FV.valid_all ih
  | distrib p φ => exact FV.valid_imp fun _ h => FV.ax_distrib h

/-- Comprehension is true: at an order above N because a formula respects equality, at a lower one because besides it has an inner part. -/
theorem compr_true {p : BF (Val N)} (h : Compr 1 p) : (eval p).Valid := by
  cases h with
  | @one a k Γ ψ v o L hψ hv =>
    let d : D (.fn1 a) := ⟨fun x => eval (ψ (anyV x, v)), fun x x' c h => resp hψ
      ⟨(anyV_d (N := N) x).symm ▸ (anyV_d (N := N) x').symm ▸ h, EnvEq.refl c v⟩⟩
    have key (f : Val N (.fn1 a) k) (hf : f.d = d) (c : InfSet) :
        (eval (allL o L fun x => iff (ψ (x, v)) (ap1 ⟨k, f⟩ x))).val c := allL_val (fun x => iff_val.mpr (by
      show FV.EqAt c _ (fun1 f.d x.v.d)
      rw [hf]
      exact resp hψ ⟨(anyV_d (N := N) x.v.d).symm ▸ EqD.refl _ c, EnvEq.refl c v⟩)) o L
    refine FV.dense_ex (.of fun c => ?_)
    cases Nat.lt_or_ge N (k + 1) with
    | inl hk => exact ⟨high k hk d, key _ rfl c⟩
    | inr hk =>
      have ⟨b, l⟩ := tr (N := N) (Nat.succ_le_succ hk) hψ
      have ⟨e, he⟩ := rel_of v (Env.le_mono hk hv)
      exact ⟨low k d (fun n => tab1 fun z => b n (z, e n)) fun x t hx => (l (anyV x, v) (fun n => (t n, e n))
        ⟨(anyV_d (N := N) x).symm ▸ hx, he⟩).trans (lift_congr fun n => (at_tab1 (fun z => b n (z, e n)) (t n)).symm), key _ rfl c⟩
  | @two a b k Γ ψ v o L u K hψ hv =>
    let d : D (.fn2 a b) := ⟨fun x y => eval (ψ (anyV x, anyV y, v)), fun x x' y y' c h h' => resp hψ
      ⟨(anyV_d (N := N) x).symm ▸ (anyV_d (N := N) x').symm ▸ h, (anyV_d (N := N) y).symm ▸ (anyV_d (N := N) y').symm ▸ h', EnvEq.refl c v⟩⟩
    have key (f : Val N (.fn2 a b) k) (hf : f.d = d) (c : InfSet) :
        (eval (allL o L fun x => allL u K fun y => iff (ψ (x, y, v)) (ap2 ⟨k, f⟩ x y))).val c :=
      allL_val (fun x => allL_val (fun y => iff_val.mpr (by
        show FV.EqAt c _ (fun2 f.d x.v.d y.v.d)
        rw [hf]
        exact resp hψ ⟨(anyV_d (N := N) x.v.d).symm ▸ EqD.refl _ c, (anyV_d (N := N) y.v.d).symm ▸ EqD.refl _ c, EnvEq.refl c v⟩)) u K) o L
    refine FV.dense_ex (.of fun c => ?_)
    cases Nat.lt_or_ge N (k + 1) with
    | inl hk => exact ⟨high (a := .fn2 a b) k hk d, key _ rfl c⟩
    | inr hk =>
      have ⟨b, l⟩ := tr (N := N) (Nat.succ_le_succ hk) hψ
      have ⟨e, he⟩ := rel_of v (Env.le_mono hk hv)
      exact ⟨low (a := .fn2 a _) k d (fun n => tab2 fun z w => b n (z, w, e n)) fun x t y w hx hy =>
        (l (anyV x, anyV y, v) (fun n => (t n, w n, e n)) ⟨(anyV_d (N := N) x).symm ▸ hx, (anyV_d (N := N) y).symm ▸ hy, he⟩).trans
          (lift_congr fun n => (at_tab2 (fun z w => b n (z, w, e n)) (t n) (w n)).symm), key _ rfl c⟩

/-- Identity of individuals by ✱13·01 is equality in the structure: "equal to x" is a value with an inner part. -/
theorem ident_val {x y : Val N .ind ()} {c : InfSet} : (eval (ident x y)).val c ↔ EqD x.d y.d c := by
  let e : D (.fn1 .ind) := ⟨(dom .ind).eq x.d, fun z z' c (h : EqD z z' c) _ hc =>
    ⟨fun k => EqD.trans k (h.mono hc), fun k => EqD.trans k (h.mono hc).symm⟩⟩
  have he : Low (.fn1 .ind) e fun n => tab1 fun z => beqT (x.d n) z := fun z t hz => lift_congr fun n =>
    (congrArg (beqT (x.d n)) (hz n)).trans (at_tab1 _ _).symm
  exact ⟨fun h => FV.imp_elim (h (low 0 e _ he)) (infConds.refl c) (EqD.refl x.d c),
    fun h φ => FV.imp_intro fun t ht k => (φ.d.2 _ _ c h t ht).mp k⟩
theorem idn_true {p : BF (Val N)} (h : Idn p) : (eval p).Valid := by
  cases h with
  | mk ψ v x y hψ => exact FV.valid_imp fun c h => FV.imp_intro fun t ht => (resp hψ ⟨ident_val.mp h, EnvEq.refl c v⟩ t ht).mp

/-- Extensionality with its condition is true. If the bound for the orders is above N, P and Q agree for all values. Otherwise they agree
    in their inner parts, and the formula depends on no more. -/
theorem ext_true {p : BF (Val N)} (h : ExtLow p) : (eval p).Valid := by
  cases h with
  | @one a k l N' o P Q Γ ψ v ho hk hl hψ hv =>
    refine FV.valid_imp fun c h => FV.imp_intro fun t ht => ?_
    have h (x : Val N a o) : FV.EqAt c (fun1 P.d x.d) (fun1 Q.d x.d) := iff_val.mp (h x)
    cases Nat.lt_or_ge N N' with
    | inl hN =>
      refine (resp hψ (c := c) (v := (⟨k, P⟩, v)) (w := (⟨l, Q⟩, v)) ⟨eqD1.mpr fun d => ?_, EnvEq.refl c v⟩ t ht).mp
      have ⟨x, hx⟩ := topV hN o ho d
      exact hx ▸ h x
    | inr hN =>
      have ⟨b, m⟩ := tr (N := N) (Nat.succ_le_succ hN) hψ
      have ⟨e, he⟩ := rel_of v (Env.le_mono hN hv)
      have ⟨s, hs⟩ := P.s (Nat.le_trans hk hN)
      have ⟨s', hs'⟩ := Q.s (Nat.le_trans hl hN)
      have ⟨d, hd⟩ := low_surj fun n => diff1 (s n) (s' n)
      have q : (lift fun n => beqT (a := .fn1 a) (s n) (s' n)).val c := lift_mono (fun _ e => diff1_eq e)
        ((lift_same _ _ c).mp (((hs d _ hd).at.symm.trans (h (low o d _ hd))).trans (hs' d _ hd).at))
      refine ((((m (⟨k, P⟩, v) (fun n => (s n, e n)) ⟨hs, he⟩).at (s := c)).trans (lift_eq (lift_mono (fun n w => ?_) q))).trans
        (m (⟨l, Q⟩, v) (fun n => (s' n, e n)) ⟨hs', he⟩).symm.at t ht).mp
      exact (eq_of_beqT w) ▸ Shp.beq_refl .bool _
  | @two a b k l N' o u P Q Γ ψ v ho hu hk hl hψ hv =>
    refine FV.valid_imp fun c h => FV.imp_intro fun t ht => ?_
    have h (x : Val N a o) (y : Val N b u) : FV.EqAt c (fun2 P.d x.d y.d) (fun2 Q.d x.d y.d) := iff_val.mp (h x y)
    cases Nat.lt_or_ge N N' with
    | inl hN =>
      refine (resp hψ (c := c) (v := (⟨k, P⟩, v)) (w := (⟨l, Q⟩, v)) ⟨eqD2.mpr fun d d' => ?_, EnvEq.refl c v⟩ t ht).mp
      have ⟨x, hx⟩ := topV hN o ho d
      have ⟨y, hy⟩ := topV hN u hu d'
      exact hx ▸ hy ▸ h x y
    | inr hN =>
      have ⟨g, m⟩ := tr (N := N) (Nat.succ_le_succ hN) hψ
      have ⟨e, he⟩ := rel_of v (Env.le_mono hN hv)
      have ⟨s, hs⟩ := P.s (Nat.le_trans hk hN)
      have ⟨s', hs'⟩ := Q.s (Nat.le_trans hl hN)
      have ⟨d, hd⟩ := low_surj fun n => (diff2 (s n) (s' n)).1
      have ⟨d', hd'⟩ := low_surj fun n => (diff2 (s n) (s' n)).2
      have q : (lift fun n => beqT (a := .fn2 a b) (s n) (s' n)).val c := lift_mono (fun _ e => diff2_eq e)
        ((lift_same _ _ c).mp (((hs d _ d' _ hd hd').at.symm.trans (h (low o d _ hd) (low u d' _ hd'))).trans (hs' d _ d' _ hd hd').at))
      refine ((((m (⟨k, P⟩, v) (fun n => (s n, e n)) ⟨hs, he⟩).at (s := c)).trans (lift_eq (lift_mono (fun n w => ?_) q))).trans
        (m (⟨l, Q⟩, v) (fun n => (s' n, e n)) ⟨hs', he⟩).symm.at t ht).mp
      exact (eq_of_beqT w) ▸ Shp.beq_refl .bool _

/-- What follows from comprehension by orders, ✱13·101 for individuals and extensionality with its condition is true in the structure,
    for every N. -/
theorem sound {p : BF (Val N)} (h : BThm Full p) : (eval p).Valid := sound_of (fun h => match h with
  | .compr h => compr_true h
  | .idn h => idn_true h
  | .ext h => ext_true h) h
end AppendixB
end PM

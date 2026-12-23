import PM.WithoutRed.Induction.Refuted
import PM.WithoutRed.AppendixB.Identity
import PM.WithoutRed.AppendixB.Structure
/-!
  Without ✱13·101 for functions of classes induction fails, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean: no order of classes is
  enough.

  The system is the smaller one, `sysInd`, with what `wideInd` adds to it: apparent variables of a function's own order, and the formula
  `ExtAt 0` for extensionality. What is not a theorem of `wideInd` is not one of `sysInd` (`Provable.wide`). In it
  - ✱90·112 is not a theorem if φ is of higher order than the classes of R∗, whatever the order of R (`not_ind`), and not even for one-one
    relations of the first order (`not_oneOne`);
  - ✱89·33 and ✱89·29, for R of the first order, are not theorems for any order in place of 5 and 3 and any positive m in 5 + m and 3 + m
    (`not_89_33`, `not_89_29`), nor is ✱89·34 for λ of higher order than the classes of R∗ (`not_89_34`);
  - no single formula written out has what is asked of R∗ (`no_formula`);
  - ✱12·1 for the classes of individuals of the orders up to some N does not give induction for properties of higher order than N, if the
    classes of R∗ are of lower order than the property (`redTo_not_ind`). So of the three propositions compared in
    PM/WithoutRed/AppendixB/Identity.lean no finite number of cases gives induction for all orders;
  - ✱90·112 for R∗ with the classes of every order above some order m, granted for the relations and the properties of every order, does not
    give it for R∗ₘ (`indFrom_not_ind`). So in the third system, `sys90`, R∗₁ is not enough (`sys90_not_ind`); compare p. xliii;
  - ✱89·17, that a part of an inductive class is inductive, is not a theorem for a part of high enough order (`not_89_17`), though ✱89·12 is
    one (`p89_12`).
  So ✱13·101 for functions of classes is not a theorem either, at the classes of some order, nor `infA`, nor ✱12·1, since induction would
  follow from each (PM/WithoutRed/AppendixB/Identity.lean). PM/WithoutRed/AppendixB/Support.lean has more: they do not follow even if
  induction is added.

  The structure has the shape that Linsky describes for the types of 1910 (2011, p. 149): one model for the orders up to some order N, and
  another above it. The chains and the truth values are those of PM/WithoutRed/Induction/Chains.lean: for each number n the chain 0, …,
  n + 1, and for a statement the infinite sets of chains on which it holds with finitely many exceptions.
  - An individual is a sequence of members, one from each chain.
  - A value d has the inner part s, a sequence of truth tables, one for each chain, if for arguments that have inner parts its values are
    those of s, chain by chain (`Low`). For the other arguments nothing is asked of d but what is asked of every function: that it respects
    the equality of its arguments, on every set of chains. A variable of order N at most takes the values that have an inner part.

  A variable of high order takes the values with an inner part too, and the others besides. So the inner part of a function does not
  settle its values for all arguments. This is no matter for comprehension: an expression in variables of order N at most, applied to an
  argument with an inner part, never meets a value without one (`tr`). But two functions of classes that have the same inner part, and
  differ at a class that has none, cannot be told apart by any function of low order. They are identical by ✱13·01, and ✱13·101 is false
  of them.

  R is "next" in each chain, x the first member of each and y the last. Every class of low order that contains x and is closed under R
  contains y (`reached`). The class "some one number bounds z in all the chains" (`bounded`, PM/WithoutRed/Induction/Refuted.lean) contains
  x, is closed under R, and does not contain y. It respects equality, so it is a class of every order above N.
-/
namespace PM
namespace AppendixB
open WithoutRed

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
def allTab {n : Nat} {a : STy} (g : Tab n a → Bool) : Bool := g (Shp.pick (shp n a) g)
theorem allTab_iff {n : Nat} {a : STy} {g : Tab n a → Bool} : allTab g = true ↔ ∀ x, g x = true := ⟨Shp.pick_all _ g, fun h => h _⟩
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

/-! ## The frame -/
/-- An individual is one member from each chain. -/
def chI : Inds infConds where
  I := Seq .ind
  pt n := Shp.fst (n + 1)
  eq x y := lift fun n => beqT (x n) (y n)
  refl x c := lift_valid (fun n => beqT_refl (x n)) c
  symm h := lift_mono (fun _ e => (eq_of_beqT e) ▸ beqT_refl _) h
  trans h k := lift_mono (fun _ e => (eq_of_beqT (and_right e)) ▸ and_left e) ((lift_and _ _ _).mp ⟨h, k⟩)
/-- The value d has the inner part s. -/
def Low : (a : STy) → D chI a → Seq a → Prop
  | .ind, d, s => ∀ n, d n = s n
  | .fn1 a, f, s => ∀ x t, Low a x t → FV.Eqv (fun1 f x) (lift fun n => at1 (s n) (t n))
  | .fn2 a b, f, s => ∀ x t y u, Low a x t → Low b y u → FV.Eqv (fun2 f x y) (lift fun n => at2 (s n) (t n) (u n))
def chF (N : Nat) : Frame chI := ⟨N, fun a d => ∃ s, Low a d s, fun d => ⟨d, fun _ => rfl⟩⟩
theorem lift_eq {b b' : Nat → Bool} {c : InfSet} (h : (lift fun n => Shp.beq .bool (b n) (b' n)).val c) : FV.EqAt c (lift b) (lift b') :=
  (lift_same b b' c).mpr h
/-- Every sequence of tables is the inner part of some value, and if two values with inner parts are equal at a condition, their inner
    parts are the same at almost all chains in it. -/
theorem low_both : (a : STy) → (∀ s : Seq a, ∃ d, Low a d s) ∧
    ∀ {x y : D chI a} {s t : Seq a} {c : InfSet}, Low a x s → Low a y t → EqD x y c → (lift fun n => beqT (s n) (t n)).val c
  | .ind => ⟨fun s => ⟨s, fun _ => rfl⟩, fun hx hy h => lift_mono (fun n e => hx n ▸ hy n ▸ e) h⟩
  | .fn1 a =>
    have ⟨sa, ea⟩ := low_both a
    ⟨fun s => ⟨⟨fun x => some' fun p : { p : D chI a × Seq a // Low a p.1 p.2 } =>
          ((dom chI a).eq x p.1.1).and (lift fun n => at1 (s n) (p.1.2 n)),
        fun x x' c (h : EqD x x' c) _ hc =>
          ⟨fun k => some_elim k fun p _ hr hp => some_intro p ⟨((h.mono hc).mono hr).symm.trans hp.1, hp.2⟩,
          fun k => some_elim k fun p _ hr hp => some_intro p ⟨((h.mono hc).mono hr).trans hp.1, hp.2⟩⟩⟩,
      fun x t hx c => ⟨fun k => some_elim k fun p r _ hp => lift_mono (fun _ e => (eq_of_beqT (and_right e)) ▸ and_left e)
          ((lift_and _ _ r).mp ⟨hp.2, ea hx p.2 hp.1⟩),
        fun k => some_intro (f := fun p : { p : D chI a × Seq a // Low a p.1 p.2 } => ((dom chI a).eq x p.1.1).and _) ⟨(x, t), hx⟩
          ⟨EqD.refl x c, k⟩⟩⟩,
    fun {_ _ s t c} hf hh k =>
      have ⟨d, hd⟩ := sa fun n => diff1 (s n) (t n)
      lift_mono (fun _ e => diff1_eq e) ((lift_same _ _ c).mp (((hf d _ hd).at.symm.trans (eqD1.mp k d)).trans (hh d _ hd).at))⟩
  | .fn2 a b =>
    have ⟨sa, ea⟩ := low_both a
    have ⟨sb, eb⟩ := low_both b
    ⟨fun s => ⟨⟨fun x y => some' fun p : { p : (D chI a × Seq a) × (D chI b × Seq b) // Low a p.1.1 p.1.2 ∧ Low b p.2.1 p.2.2 } =>
          (((dom chI a).eq x p.1.1.1).and ((dom chI b).eq y p.1.2.1)).and (lift fun n => at2 (s n) (p.1.1.2 n) (p.1.2.2 n)),
        fun x x' y y' c (h : EqD x x' c) (h' : EqD y y' c) _ hc =>
          ⟨fun k => some_elim k fun p _ hr hp => some_intro p
              ⟨⟨((h.mono hc).mono hr).symm.trans hp.1.1, ((h'.mono hc).mono hr).symm.trans hp.1.2⟩, hp.2⟩,
          fun k => some_elim k fun p _ hr hp => some_intro p
              ⟨⟨((h.mono hc).mono hr).trans hp.1.1, ((h'.mono hc).mono hr).trans hp.1.2⟩, hp.2⟩⟩⟩,
      fun x t y u hx hy c => ⟨fun k => some_elim k fun p r _ hp =>
          lift_mono (fun _ e => (eq_of_beqT (and_right (and_left e))) ▸ (eq_of_beqT (and_right e)) ▸ and_left (and_left e))
            ((lift_and _ _ r).mp ⟨(lift_and _ _ r).mp ⟨hp.2, ea hx p.2.1 hp.1.1⟩, eb hy p.2.2 hp.1.2⟩),
        fun k => some_intro (f := fun p : { p : (D chI a × Seq a) × (D chI b × Seq b) // Low a p.1.1 p.1.2 ∧ Low b p.2.1 p.2.2 } =>
            (((dom chI a).eq x p.1.1.1).and ((dom chI b).eq y p.1.2.1)).and _) ⟨((x, t), (y, u)), hx, hy⟩
              ⟨⟨EqD.refl x c, EqD.refl y c⟩, k⟩⟩⟩,
    fun {_ _ s t c} hf hh k =>
      have ⟨d, hd⟩ := sa fun n => (diff2 (s n) (t n)).1
      have ⟨d', hd'⟩ := sb fun n => (diff2 (s n) (t n)).2
      lift_mono (fun _ e => diff2_eq e)
        ((lift_same _ _ c).mp (((hf d _ d' _ hd hd').at.symm.trans (eqD2.mp k d d')).trans (hh d _ d' _ hd hd').at))⟩
theorem low_surj {a : STy} (s : Seq a) : ∃ d, Low a d s := (low_both a).1 s

/-! ## An expression in variables of order N at most, chain by chain -/
variable {N : Nat}
@[reducible] def TabE (n : Nat) : List STy → Type
  | [] => Unit
  | a :: Γ => Tab n a × TabE n Γ
@[reducible] def TabS (n : Nat) : Kd → Type
  | .fm => Bool
  | .tm a => Tab n a
@[reducible] def Plc.tab {n : Nat} : {Γ : List STy} → {a : STy} → Plc Γ a → TabE n Γ → Tab n a
  | _, _, .z, e => e.1
  | _, _, .s i, e => i.tab e.2
@[reducible] def LowS : {κ : Kd} → Sem chI κ → (∀ n, TabS n κ) → Prop
  | .fm, p, b => FV.Eqv p (lift b)
  | .tm a, d, s => Low a d s
/-- The terms v have the inner parts e. -/
@[reducible] def Rel : {Γ : List STy} → TEnv (Val (chF N)) Γ → (∀ n, TabE n Γ) → Prop
  | [], _, _ => True
  | a :: _, v, e => Low a (eval v.1) (fun n => (e n).1) ∧ Rel v.2 fun n => (e n).2
theorem plc_rel : {Γ : List STy} → {a : STy} → (i : Plc Γ a) → {v : TEnv (Val (chF N)) Γ} → {e : ∀ n, TabE n Γ} → Rel v e →
    Low a (eval (i.get v)) fun n => i.tab (e n)
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_rel i h.2
theorem rel_of : {Γ : List STy} → (v : Env (Val (chF N)) Γ) → v.le N → ∃ e, Rel v.tm e
  | [], _, _ => ⟨fun _ => (), trivial⟩
  | _ :: _, v, h =>
    have ⟨s, hs⟩ := v.1.v.2 h.1
    have ⟨e, he⟩ := rel_of v.2 h.2
    ⟨fun n => (s n, e n), hs, he⟩
/-- The step at a quantifier: if a statement fails for some table over each of infinitely many chains, choose such a table over each. The
    sequence is the inner part of some value, and the statement fails of that. -/
theorem all_step {a : STy} {o : Ord a} (ho : lev o ≤ N) {f : Val (chF N) a o → FV infConds} {b : ∀ n, Tab n a → Bool}
    (h : ∀ x s, Low a x.1 s → FV.Eqv (f x) (lift fun n => b n (s n))) : FV.Eqv (FV.all f) (lift fun n => allTab (b n)) := fun c =>
  ⟨fun k => have ⟨d, hd⟩ := low_surj fun n => Shp.pick (shp n a) (b n)
      (h ⟨d, fun _ => ⟨_, hd⟩⟩ _ hd c).mp (k _),
   fun k x => have ⟨s, hs⟩ := x.2 ho; (h x s hs c).mpr (lift_mono (fun _ e => allTab_iff.mp e _) k)⟩
/-- An expression whose apparent variables are of order N at most has, for terms with inner parts, an inner part that depends on these,
    chain by chain; and a formula holds as some statement about them does. -/
theorem tr {M : Nat} (hM : M ≤ N + 1) {Γ : List STy} {κ : Kd} {φ : TEnv (Val (chF N)) Γ → Ex (Val (chF N)) κ} (h : Wr M φ) :
    ∃ b : ∀ n, TabE n Γ → TabS n κ, ∀ v e, Rel v e → LowS (eval (φ v)) fun n => b n (e n) := by
  induction h with
  | plc i => exact ⟨fun _ e => i.tab e, fun _ _ r => plc_rel i r⟩
  | abs1 h ih =>
    exact have ⟨b, l⟩ := ih
      ⟨fun n e => tab1 fun z => b n (z, e), fun v e r x t hx =>
        ((hull1_eqv (resp1 h v) x).trans (l (.var _ (anyV _ x).v, v) (fun n => (t n, e n))
        ⟨(show Low _ (anyV (chF N) x).v.1 t from (anyV_d (F := chF N) x).symm ▸ hx), r⟩)).trans
          (lift_congr fun n => (at_tab1 (fun z => b n (z, e n)) (t n)).symm)⟩
  | abs2 h ih =>
    exact have ⟨b, l⟩ := ih
      ⟨fun n e => tab2 fun z w => b n (z, w, e), fun v e r x t y u hx hy => ((hull2_eqv (resp2 h v) x y).trans
        (l (.var _ (anyV _ x).v, .var _ (anyV _ y).v, v) (fun n => (t n, u n, e n))
        ⟨(show Low _ (anyV (chF N) x).v.1 t from (anyV_d (F := chF N) x).symm ▸ hx),
         (show Low _ (anyV (chF N) y).v.1 u from (anyV_d (F := chF N) y).symm ▸ hy), r⟩)).trans
          (lift_congr fun n => (at_tab2 (fun z w => b n (z, w, e n)) (t n) (u n)).symm)⟩
  | app1 _ _ ih1 ih2 =>
    exact have ⟨f, l⟩ := ih1; have ⟨x, m⟩ := ih2
      ⟨fun n e => at1 (f n e) (x n e), fun v e r => l v e r _ _ (m v e r)⟩
  | app2 _ _ _ ih1 ih2 ih3 =>
    exact have ⟨f, l⟩ := ih1; have ⟨x, m⟩ := ih2; have ⟨y, k⟩ := ih3
      ⟨fun n e => at2 (f n e) (x n e) (y n e), fun v e r => l v e r _ _ _ _ (m v e r) (k v e r)⟩
  | neg _ ih => exact have ⟨b, l⟩ := ih; ⟨fun n e => !(b n e), fun v e r => (l v e r).neg.trans (lift_neg _)⟩
  | or _ _ ih1 ih2 =>
    exact have ⟨b, l⟩ := ih1; have ⟨c, m⟩ := ih2
      ⟨fun n e => b n e || c n e, fun v e r => ((l v e r).or (m v e r)).trans (lift_or _ _)⟩
  | all o ho _ ih =>
    exact have ⟨b, l⟩ := ih
      ⟨fun n e => allTab fun z => b n (z, e), fun v e r => all_step (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ho hM)) fun x s hx =>
        l (.var o x, v) (fun n => (s n, e n)) ⟨hx, r⟩⟩
theorem chF_closed : (chF N).Closed 1 := fun h hM v hv =>
  have ⟨_, l⟩ := tr hM h
  have ⟨e, he⟩ := rel_of v hv
  ⟨_, l v.tm e he⟩
theorem chF_blind : (chF N).Blind where
  one {_ _ a _} hψ hM f g := fun ⟨s, hs⟩ ⟨s', hs'⟩ w hw c h =>
    have ⟨_, m⟩ := tr hM hψ
    have ⟨e, he⟩ := rel_of w hw
    have ⟨d, hd⟩ := low_surj fun n => diff1 (s n) (s' n)
    have q : (lift fun n => beqT (a := .fn1 a) (s n) (s' n)).val c := lift_mono (fun _ e => diff1_eq e)
      ((lift_same _ _ c).mp (((hs d _ hd).at.symm.trans (h d ⟨_, hd⟩)).trans (hs' d _ hd).at))
    ((m (f, w.tm) (fun n => (s n, e n)) ⟨hs, he⟩).at.trans (lift_eq (lift_mono (fun _ k => (eq_of_beqT k) ▸ Shp.beq_refl .bool _) q))).trans
      (m (g, w.tm) (fun n => (s' n, e n)) ⟨hs', he⟩).symm.at
  two {_ _ a b _} hψ hM f g := fun ⟨s, hs⟩ ⟨s', hs'⟩ w hw c h =>
    have ⟨_, m⟩ := tr hM hψ
    have ⟨e, he⟩ := rel_of w hw
    have ⟨d, hd⟩ := low_surj fun n => (diff2 (s n) (s' n)).1
    have ⟨d', hd'⟩ := low_surj fun n => (diff2 (s n) (s' n)).2
    have q : (lift fun n => beqT (a := .fn2 a b) (s n) (s' n)).val c := lift_mono (fun _ e => diff2_eq e)
      ((lift_same _ _ c).mp (((hs d _ d' _ hd hd').at.symm.trans (h d d' ⟨_, hd⟩ ⟨_, hd'⟩)).trans (hs' d _ d' _ hd hd').at))
    ((m (f, w.tm) (fun n => (s n, e n)) ⟨hs, he⟩).at.trans (lift_eq (lift_mono (fun _ k => (eq_of_beqT k) ▸ Shp.beq_refl .bool _) q))).trans
      (m (g, w.tm) (fun n => (s' n, e n)) ⟨hs', he⟩).symm.at
/-- "Equal to d", for an individual d, has an inner part. -/
theorem eqTo_low (d : D chI .ind) : (chF N).Lo (.fn1 .ind) (eqTo d) := ⟨fun n => tab1 fun z => beqT (d n) z, fun _ _ hz =>
  lift_congr fun n => (congrArg (beqT (d n)) (hz n)).trans (at_tab1 _ _).symm⟩
/-- What follows from `wideInd` is true in the structure, for every N. -/
theorem wideInd_chains {p : BF (Val (chF N))} : wideInd p → (eval p).Valid := wideInd_true chF_closed eqTo_low chF_blind
/-- What is not a theorem of `wideInd` is not one of the smaller system. -/
theorem Provable.wide {p : (V : Vars) → BF V} (h : Provable sysInd p) : Provable wideInd p := fun V hV =>
  (h V hV).sub fun h => .sys (h.mono (Nat.zero_le 1))
theorem not_wideInd (N : Nat) {p : (V : Vars) → BF V} (h : ¬ (eval (p (Val (chF N)))).Valid) : ¬ Provable wideInd p :=
  not_provable chF_closed wideInd_chains h

/-! ## Induction along the chains -/
/-- The last place below m at which g is true. -/
def cut (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => cond (g m) m (cut g m)
theorem cut_le (g : Nat → Bool) : ∀ m, cut g m ≤ m
  | 0 => Nat.le_refl 0
  | m + 1 => by
    show cond (g m) m (cut g m) ≤ m + 1
    cases g m with
    | true => exact Nat.le_succ m
    | false => exact Nat.le_succ_of_le (cut_le g m)
theorem cut_spec (g : Nat → Bool) (h0 : g 0 = true) : ∀ m, g m = false → g (cut g m) = true ∧ g (cut g m + 1) = false
  | 0, h => nomatch h0.symm.trans h
  | m + 1, h => by
    show g (cond (g m) m (cut g m)) = true ∧ g (cond (g m) m (cut g m) + 1) = false
    cases e : g m with
    | true => exact ⟨e, h⟩
    | false => exact cut_spec g h0 m e
/-- Let g n i be true or false for the chain n and the place i. If g n 0 is true at almost all chains, and if g n (i n + 1) follows from
    g n (i n) at almost all chains, however the places i n ≤ m n are chosen, then g n (m n + 1) is true at almost all chains. -/
theorem chain_ind {g : Nat → Nat → Bool} {m : Nat → Nat} {c : InfSet} (h0 : (lift fun n => g n 0).val c)
    (h1 : ∀ i : Nat → Nat, (∀ n, i n ≤ m n) → ∀ r, infConds.Ext r c → (lift fun n => g n (i n)).val r →
      (lift fun n => g n (i n + 1)).val r) :
    (lift fun n => g n (m n + 1)).val c := fun t ht hf => split t (fun n => g n 0)
  (fun q hq h => h1 (fun n => cut (g n) (m n + 1)) (fun n => by
      show cond (g n (m n)) (m n) (cut (g n) (m n)) ≤ m n
      cases g n (m n) with
      | true => exact Nat.le_refl _
      | false => exact cut_le _ _) q (fun n hn => ht n (hq n hn)) (lift_true fun n hn => (cut_spec (g n) (h n hn) _ (hf n (hq n hn))).1) q
    (fun _ h => h) fun n hn => (cut_spec (g n) (h n hn) _ (hf n (hq n hn))).2)
  fun q hq h => h0 q (fun n hn => ht n (hq n hn)) h
/-- The member of a chain at the place i. -/
def elt : (m : Nat) → Nat → (Shp.chain m).T
  | 0, _ => ()
  | _ + 1, 0 => .inl ()
  | m + 1, i + 1 => .inr (elt m i)
theorem num_elt : (m i : Nat) → i ≤ m → Shp.num m (elt m i) = i
  | 0, 0, _ => rfl
  | 0, i + 1, h => (Nat.not_succ_le_zero i h).elim
  | _ + 1, 0, _ => rfl
  | m + 1, i + 1, h => congrArg (· + 1) (num_elt m i (Nat.le_of_succ_le_succ h))
theorem elt_last : (m : Nat) → elt m m = Shp.last m
  | 0 => rfl
  | m + 1 => congrArg Sum.inr (elt_last m)


/-! ## What the low orders reach, and what they do not -/
theorem beqT_of {n : Nat} {a : STy} {x y : Tab n a} (h : x = y) : beqT x y = true := h ▸ beqT_refl x
theorem beq_of {a b : Nat} (h : a = b) : Nat.beq a b = true := h ▸ beq_self a
/-- The first members, and the last. -/
abbrev x0 : Val (chF N) .ind () := ⟨fun n => Shp.fst (n + 1), fun _ => (chF N).ind _⟩
abbrev x1 : Val (chF N) .ind () := ⟨fun n => Shp.last (n + 1), fun _ => (chF N).ind _⟩
theorem ident_val {x y : Tm (Val (chF N)) .ind} {c : InfSet} : (eval (ident x y)).val c ↔ EqD (eval x) (eval y) c :=
  ⟨fun h => FV.imp_elim (h ⟨eqTo (eval x), fun _ => eqTo_low _⟩) (infConds.refl c) (EqD.refl (eval x) c),
   fun h φ => FV.imp_intro fun t ht => ((EqD.refl φ.1 c).app1 h t ht).mp⟩
section
variable {d : D chI (.fn2 .ind .ind)} (hd : Low (.fn2 .ind .ind) d nextC)
include hd
theorem next_iff (z w : D chI .ind) : FV.Eqv (fun2 d z w) (lift fun n => Nat.beq (Shp.num (n + 1) (w n)) (Shp.num (n + 1) (z n) + 1)) :=
  (hd z z w w (fun _ => rfl) (fun _ => rfl)).trans (lift_congr fun n => nextC_ap n (z n) (w n))
variable {r : Nat}
/-- "Next" in all the chains, for a variable of any order. -/
abbrev nxt (r : Nat) : Tm (Val (chF N)) (.fn2 .ind .ind) := .var r ⟨d, fun _ => ⟨nextC, hd⟩⟩
/-- "Next" is one-one. -/
theorem nxt_oneOne : (eval (and (oneMany (nxt (N := N) hd r)) (manyOne (nxt hd r)))).Valid := fun _ => and_val.mpr
  ⟨fun x y z => FV.imp_intro fun t _ h => have ⟨h, k⟩ := and_val.mp h
      ident_val.mpr (lift_mono (fun n e => beqT_of (Shp.num_inj (n + 1) (Nat.succ.inj ((Nat.eq_of_beq_eq_true (and_left e)).symm.trans
        (Nat.eq_of_beq_eq_true (and_right e))))))
        ((lift_and _ _ t).mp ⟨(next_iff hd x.1 z.1 t).mp h, (next_iff hd y.1 z.1 t).mp k⟩)),
   fun x y z => FV.imp_intro fun t _ h => have ⟨h, k⟩ := and_val.mp h
      ident_val.mpr (lift_mono (fun n e => beqT_of (Shp.num_inj (n + 1) ((Nat.eq_of_beq_eq_true (and_left e)).trans
        (Nat.eq_of_beq_eq_true (and_right e)).symm)))
        ((lift_and _ _ t).mp ⟨(next_iff hd x.1 y.1 t).mp h, (next_iff hd x.1 z.1 t).mp k⟩))⟩
/-- The first members are in its field. -/
theorem first_fld : (eval (fld (nxt (N := N) hd r) (.var () x0))).Valid := fun c => some_intro (f := fun u : Val (chF N) .ind () => eval
    (.or (.app2 (nxt hd r) (.var () x0) (.var () u)) (.app2 (nxt hd r) (.var () u) (.var () x0))))
  ⟨fun n => elt (n + 1) 1, fun _ => (chF N).ind _⟩
  (or_left ((next_iff hd _ _ c).mpr (lift_valid (fun n => beq_of ((num_elt (n + 1) 1 (Nat.succ_le_succ (Nat.zero_le n))).trans
    (congrArg (· + 1) (Shp.num_fst (n + 1)).symm))) c)))
/-- By the classes of an order N at most the last members are reached from the first. -/
theorem reached {k : Nat} (hk : k + 1 ≤ N) : (eval (anc k (nxt (N := N) hd r) (.var () x0) (.var () x1))).Valid := fun c => and_val.mpr
  ⟨first_fld hd c,
   fun μ => FV.imp_intro fun t _ h => by
    have ⟨hc, h0⟩ := and_val.mp h
    have ⟨s, hs⟩ := μ.2 hk
    refine (hs x1.1 _ (fun _ => rfl) t).mpr (lift_mono (fun n e => (congrArg (at1 (s n)) (elt_last (n + 1))).symm.trans e)
      (chain_ind (g := fun n i => at1 (s n) (elt (n + 1) i)) (m := fun n => n) ((hs x0.1 _ (fun _ => rfl) t).mp h0) fun i hi q hq hz => ?_))
    let z : Val (chF N) .ind () := ⟨fun n => elt (n + 1) (i n), fun _ => (chF N).ind _⟩
    let w : Val (chF N) .ind () := ⟨fun n => elt (n + 1) (i n + 1), fun _ => (chF N).ind _⟩
    have h1 : (eval (imp (and (.app1 (.var k μ) (.var () z)) (.app2 (nxt hd r) (.var () z) (.var () w)))
      (.app1 (.var k μ) (.var () w)))).val t := hc z w
    have h2 : (eval (.app2 (nxt hd r) (.var () z) (.var () w))).val q := (next_iff hd z.1 w.1 q).mpr (lift_valid (fun n =>
      beq_of ((num_elt (n + 1) (i n + 1) (Nat.succ_le_succ (hi n))).trans
        (congrArg (· + 1) (num_elt (n + 1) (i n) (Nat.le_succ_of_le (hi n))).symm))) q)
    exact (hs w.1 _ (fun _ => rfl) q).mp (FV.imp_elim h1 hq (and_val.mpr ⟨(hs z.1 _ (fun _ => rfl) q).mpr hz, h2⟩))⟩
/-- Induction from the first members to the last fails for a property that at the condition c has the values of "bounded". -/
theorem here_false {ψ : Tm (Val (chF N)) .ind → BF (Val (chF N))} {c : InfSet}
    (hψ : ∀ z : Val (chF N) .ind (), FV.EqAt c (eval (ψ (.var () z))) (bounded (g := false) (N := 0) z.1))
    (k : (eval (Here (nxt hd r) ψ (.var () x0) (.var () x1))).val c) : False :=
  bounded_last (g := false) (N := 0) ((hψ _ c (infConds.refl c)).mp (FV.imp_elim k (infConds.refl c)
    (and_val.mpr ⟨fun z w => FV.imp_intro fun t ht e => have ⟨e1, e2⟩ := and_val.mp e
      (hψ w t ht).mpr (bounded_step (g := false) (N := 0) ((hψ z t ht).mp e1) ((next_iff hd z.1 w.1 t).mp e2)),
      (hψ _ c (infConds.refl c)).mpr (bounded_first c)⟩)))
end
/-- "Bounded", for a variable of any order above N. -/
abbrev bnd {i : Nat} (h : N ≤ i) : Val (chF N) (.fn1 .ind) i :=
  ⟨⟨bounded (g := false) (N := 0), bounded_resp⟩, fun k => (Nat.not_succ_le_self _ (Nat.le_trans k h)).elim⟩
theorem next_ex : ∃ d : D chI (.fn2 .ind .ind), Low (.fn2 .ind .ind) d nextC := low_surj (a := .fn2 .ind .ind) nextC

/-! ## No order is enough -/
section
variable {k i : Nat}
/-- ✱90·112 is not a theorem of `wideInd` for φ of higher order than the classes of R∗, whatever the order of R. -/
theorem not_ind (r : Nat) (h : k < i) : ¬ Provable wideInd fun _ => p90_112 r k i := not_wideInd (k + 1) fun H =>
  have ⟨_, hd⟩ := next_ex
  here_false hd (r := r) (c := every) (fun _ => .refl _) (FV.imp_elim (H every ⟨_, fun _ => ⟨_, hd⟩⟩ x0 x1) (infConds.refl _)
    (reached hd (Nat.le_refl _) every) (bnd h))
/-- Not even for one-one relations of the first order. -/
theorem not_oneOne (h : k < i) : ¬ Provable wideInd fun _ => oneOne k i := not_wideInd (k + 1) fun H =>
  have ⟨_, hd⟩ := next_ex
  here_false hd (r := 0) (c := every) (fun _ => .refl _) (FV.imp_elim (FV.imp_elim (H every ⟨_, fun _ => ⟨_, hd⟩⟩) (infConds.refl _)
    (nxt_oneOne hd every) x0 x1) (infConds.refl _) (reached hd (Nat.le_refl _) every) (bnd h))
theorem compr0 {V : Vars} {p : BF V} (h : Compr 0 p) : BThm True wideInd p := .ax (.sys (.compr (h.mono (Nat.zero_le 1))))
/-- ✱89·34 is not a theorem of `wideInd` for λ of any order i + 1 above that of R∗, which is k + 1 for Russell's 5. -/
theorem not_89_34 (h : k < i) : ¬ Provable wideInd fun _ => p89_34 k i := fun H => not_ind 0 h fun V hV => of_p89_34 compr0 (H V hV)
/-- ✱89·33, `R∗₍ₖ₊ₘ₎ = R∗ₖ`, is not a theorem of `wideInd` for any order k + 1 in place of Russell's 5, and m > 0. -/
theorem not_89_33 (k : Nat) {m : Nat} (hm : 0 < m) : ¬ Provable wideInd fun _ => p89_33 k m := fun H =>
  not_ind 0 (Nat.lt_add_of_pos_right hm) fun V hV => of_p89_33 (H V hV)
/-- ✱89·29, the same for one-many and many-one relations, is not a theorem of `wideInd` for any order k + 1 in place of Russell's 3. -/
theorem not_89_29 (k : Nat) {m : Nat} (hm : 0 < m) : ¬ Provable wideInd fun _ => p89_29 k m := fun H =>
  not_oneOne (Nat.lt_add_of_pos_right hm) fun V hV => of_p89_29 (H V hV)

/-- What is asked of a formula T(z, x, R) in place of xR∗z, for one-one R: x is reached from itself if it is in the field, and what comes
    next after a term reached is reached. -/
abbrev Steps {V : Vars} (T : TEnv V [.ind, .ind, .fn2 .ind .ind] → BF V) : BF V := .all (a := .fn2 .ind .ind) 0 fun R => allI fun x =>
  imp (and (oneMany (.var 0 R)) (manyOne (.var 0 R)))
    (and (imp (fld (.var 0 R) x) (T (x, x, .var 0 R, ()))) (Closed (.var 0 R) fun z => T (z, x, .var 0 R, ())))
/-- And that induction holds for the properties of the order i + 1. -/
abbrev IndFor {V : Vars} (i : Nat) (T : TEnv V [.ind, .ind, .fn2 .ind .ind] → BF V) : BF V := .all (a := .fn2 .ind .ind) 0 fun R =>
  imp (and (oneMany (.var 0 R)) (manyOne (.var 0 R))) (allI fun x => allI fun y => imp (T (y, x, .var 0 R, ())) (AllHere i (.var 0 R) x y))
/-- No formula T with just these three free variables, written out in variables of any orders, has both as theorems of `wideInd`, if i is
    not less than the orders of its apparent variables (all of them less than M, and M ≤ i + 1). In the structure with N = i the formula has
    an inner part, so what `Steps` says carries it from the first members to the last. -/
theorem no_formula (T : (V : Vars) → TEnv V [.ind, .ind, .fn2 .ind .ind] → BF V) {M : Nat} (hT : ∀ V, Wr M (T V)) (hM : M ≤ i + 1)
    (h1 : Provable wideInd fun V => Steps (T V)) (h2 : Provable wideInd fun V => IndFor i (T V)) : False := by
  have hV := val_some (F := chF i) chF_closed
  have s1 := sound_of wideInd_chains (h1 (Val (chF i)) hV)
  have s2 := sound_of wideInd_chains (h2 (Val (chF i)) hV)
  have ⟨d, hd⟩ := next_ex
  let R : Val (chF i) (.fn2 .ind .ind) 0 := ⟨d, fun _ => ⟨nextC, hd⟩⟩
  have ⟨b, l⟩ := tr (N := i) hM (hT (Val (chF i)))
  have lz (z : Val (chF i) .ind ()) : FV.Eqv (eval (T _ (.var () z, .var () x0, .var 0 R, ())))
      (lift fun n => b n (z.1 n, Shp.fst (n + 1), nextC n, ())) :=
    l (.var () z, .var () x0, .var 0 R, ()) (fun n => (z.1 n, Shp.fst (n + 1), nextC n, ())) ⟨fun _ => rfl, fun _ => rfl, hd, trivial⟩
  have hs := and_val.mp (FV.imp_elim (s1 every R x0) (infConds.refl _) (nxt_oneOne hd (r := 0) every))
  -- the first members are in the field of R, so they are reached
  have t0 := (lz x0 every).mp (FV.imp_elim hs.1 (infConds.refl _) (first_fld hd (r := 0) every))
  have t1 : (lift fun n => b n (elt (n + 1) (n + 1), Shp.fst (n + 1), nextC n, ())).val every := by
    refine chain_ind (g := fun n j => b n (elt (n + 1) j, Shp.fst (n + 1), nextC n, ())) (m := fun n => n) t0 fun j hj q hq hz => ?_
    let z : Val (chF i) .ind () := ⟨fun n => elt (n + 1) (j n), fun _ => (chF i).ind _⟩
    let w : Val (chF i) .ind () := ⟨fun n => elt (n + 1) (j n + 1), fun _ => (chF i).ind _⟩
    have h3 : (eval (.app2 (.var 0 R) (.var () z) (.var () w))).val q := (next_iff hd z.1 w.1 q).mpr (lift_valid (fun n =>
      beq_of ((num_elt (n + 1) (j n + 1) (Nat.succ_le_succ (hj n))).trans
        (congrArg (· + 1) (num_elt (n + 1) (j n) (Nat.le_succ_of_le (hj n))).symm))) q)
    exact (lz w q).mp (FV.imp_elim (hs.2 z w) hq (and_val.mpr ⟨(lz z q).mpr hz, h3⟩))
  have tl : (eval (T _ (.var () (x1 (N := i)), .var () x0, .var 0 R, ()))).val every :=
    (lz x1 every).mpr (lift_mono (fun n e => (congrArg (fun z => b n (z, Shp.fst (n + 1), nextC n, ())) (elt_last (n + 1))).symm.trans e)
        t1)
  exact here_false hd (r := 0) (c := every) (fun _ => .refl _) (FV.imp_elim (FV.imp_elim (s2 every R) (infConds.refl _)
    (nxt_oneOne hd (r := 0) every) x0 x1) (infConds.refl _) tl (bnd (Nat.le_refl i)))
end

/-! ## A finite part of ✱12·1 -/
/-- What `wideInd` has, and ✱12·1 for the functions of one individual, of the orders up to N. ✱12·11, for relations, is not added. -/
inductive redTo (N : Nat) {V : Vars} : BF V → Prop where
  | sys {p : BF V} : wideInd p → redTo N p
  | red {n : Nat} : n < N → redTo N (red 0 n)
theorem red_true {n : Nat} (h : n + 1 ≤ N) : (eval (F := chF N) (red 0 n)).Valid := fun _ χ =>
  some_intro (f := fun ψ : Val (chF N) (.fn1 .ind) 0 => eval (allI fun x => iff (.app1 (.var n χ) x) (.app1 (.var 0 ψ) x)))
    ⟨χ.1, fun _ => χ.2 h⟩ fun _ => iff_val.mpr (.refl _)
/-- It does not give induction for the properties of an order above N, by R∗ of any order below that of the property. In the structure all
    orders up to that of R∗ and up to N have the same values. `infA 0 n` follows from `red 0 n` (`infA_of_red`), and `p13_101 .ind 0 n` from
    `infA 0 n`. So no finite part of the one family or of the other gives induction for the properties of every order. The whole of either
    does (`ind_of_infA`, `ind_of_p13_101`). -/
theorem redTo_not_ind (N r : Nat) {k i : Nat} (h : k < i) (hN : N ≤ i) : ¬ Provable (redTo N) fun _ => p90_112 r k i :=
  not_provable (F := chF i) chF_closed
    (fun | .sys h => wideInd_chains h | .red h => red_true (Nat.le_trans h hN)) fun H =>
    have ⟨_, hd⟩ := next_ex
    here_false hd (r := r) (c := every) (fun _ => .refl _) (FV.imp_elim (H every ⟨_, fun _ => ⟨_, hd⟩⟩ x0 x1) (infConds.refl _)
      (reached hd h every) (bnd (Nat.le_refl i)))

/-! ## Induction granted for the higher orders of classes -/
/-- What `wideInd` has, and ✱90·112 for R∗ with classes of every order above n + 1, for the relations and the properties of every order. -/
inductive indFrom (n : Nat) {V : Vars} : BF V → Prop where
  | sys {p : BF V} : wideInd p → indFrom n p
  | ind {k : Nat} (h : n < k) (r i : Nat) : indFrom n (p90_112 r k i)
/-- A variable of an order above N takes every value. So what holds of all the classes of such an order holds of those of every order. -/
theorem ind_high {k : Nat} (h : N ≤ k) (r i : Nat) : (eval (F := chF N) (p90_112 r k i)).Valid := fun _ _ _ _ =>
  FV.imp_intro fun _ _ hx μ => (and_val.mp hx).2 ⟨μ.1, fun l => (Nat.not_succ_le_self _ (Nat.le_trans l h)).elim⟩
/-- It does not give induction by R∗ with the classes of the order n + 1 for the properties of any higher order, -/
theorem indFrom_not_ind (r : Nat) {n i : Nat} (h : n < i) : ¬ Provable (indFrom n) fun _ => p90_112 r n i :=
  not_provable (F := chF (n + 1)) chF_closed (fun | .sys h => wideInd_chains h | .ind h r i => ind_high h r i) fun H =>
    have ⟨_, hd⟩ := next_ex
    here_false hd (r := r) (c := every) (fun _ => .refl _) (FV.imp_elim (H every ⟨_, fun _ => ⟨_, hd⟩⟩ x0 x1) (infConds.refl _)
      (reached hd (Nat.le_refl _) every) (bnd h))
/-- and in the third system R∗ with the classes of the first order is not enough. -/
theorem sys90_not_ind (r : Nat) {i : Nat} (h : 0 < i) : ¬ Provable sys90 fun _ => p90_112 r 0 i := fun H =>
  indFrom_not_ind r h fun V hV => (H V hV).sub fun
    | .sys h => .sys (.sys (h.mono (Nat.zero_le 1)))
    | .ind hk _ i => .ind hk _ i

/-! ## A part of an inductive class -/
theorem or_eqv {p q p' q' : FV infConds} (h : FV.Eqv p p') (k : FV.Eqv q q') : FV.Eqv (p.or q) (p'.or q') := h.or k
theorem num_le : (n : Nat) → (x : (Shp.chain n).T) → Shp.num n x ≤ n
  | 0, _ => Nat.le_refl 0
  | _ + 1, .inl _ => Nat.zero_le _
  | n + 1, .inr x => Nat.succ_le_succ (num_le n x)
/-- The class of the first i members, over one chain. -/
def firstC (n i : Nat) : Tab n (.fn1 .ind) := tab1 fun x => Nat.ble (Shp.num (n + 1) x + 1) i
theorem at_firstC (n i : Nat) (x : Tab n .ind) : at1 (firstC n i) x = Nat.ble (Shp.num (n + 1) x + 1) i := at_tab1 _ x
/-- With the member at the place i added, it is the class of the first i + 1. -/
theorem firstC_succ (n i : Nat) (hi : i ≤ n + 1) (x : Tab n .ind) :
    (at1 (firstC n i) x || beqT x (elt (n + 1) i : Tab n .ind)) = at1 (firstC n (i + 1)) x := by
  rw [at_firstC, at_firstC]
  cases Nat.lt_or_ge (Shp.num (n + 1) x) i with
  | inl l => rw [Nat.ble_eq_true_of_le l, Nat.ble_eq_true_of_le (Nat.le_succ_of_le l)]; rfl
  | inr l =>
    cases Nat.eq_or_lt_of_le l with
    | inl l =>
      have e : x = elt (n + 1) i := Shp.num_inj (n + 1) (l.symm.trans (num_elt (n + 1) i hi).symm)
      rw [beqT_of (a := .ind) e, Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.le_of_eq l.symm))]
      cases Nat.ble (Shp.num (n + 1) x + 1) i <;> rfl
    | inr l =>
      have h1 {j : Nat} (h : j ≤ Shp.num (n + 1) x) : Nat.ble (Shp.num (n + 1) x + 1) j = false :=
        match e : Nat.ble (Shp.num (n + 1) x + 1) j with
        | false => rfl
        | true => (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_of_ble_eq_true e) h)).elim
      have h2 : beqT x (elt (n + 1) i : Tab n .ind) = false :=
        match e : beqT x (elt (n + 1) i : Tab n .ind) with
        | false => rfl
        | true => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq l ((congrArg (Shp.num (n + 1)) (eq_of_beqT e)).trans (num_elt (n + 1) i hi)))).elim
      rw [h1 (Nat.le_of_lt l), h1 l, h2]; rfl
/-- Λ and η ∪ ι‘y have the inner parts one expects. -/
theorem nul_low : Low (.fn1 .ind) (eval (nul (V := Val (chF N)))) fun n => firstC n 0 := fun x _ _ =>
  (sign1 (F := chF N) (φ := fun v : TEnv (Val (chF N)) [.ind] => .neg (ident v.1 v.1))
    (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z)).neg ()
    (.var () ⟨x, fun _ => (chF N).ind x⟩)).trans fun c =>
  ⟨fun h => (h c (infConds.refl c) (ident_val.mpr (EqD.refl _ c))).elim, fun h => (h c (infConds.refl c) fun n _ => at_firstC n 0 _).elim⟩
theorem adj_low {η : Tm (Val (chF N)) (.fn1 .ind)} {i : Nat → Nat} (hη : Low (.fn1 .ind) (eval η) fun n => firstC n (i n))
    (hi : ∀ n, i n ≤ n + 1)
    {y : Tm (Val (chF N)) .ind} (hy : ∀ n, (eval y : D chI .ind) n = elt (n + 1) (i n)) :
    Low (.fn1 .ind) (eval (adj η y)) fun n => firstC n (i n + 1) := fun x t hx =>
  (sign1 (F := chF N) (φ := fun v : TEnv (Val (chF N)) [.ind, .fn1 .ind, .ind] => .or (.app1 v.2.1 v.1) (ident v.1 v.2.2.1))
    ((Wr.app1 .v1 .v0).or (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .s (.s .z)))) (η, y, ())
      (.var () ⟨x, fun _ => (chF N).ind x⟩)).trans
  ((or_eqv (hη x t hx) (fun _ => ident_val : FV.Eqv _ (lift fun n => beqT (x n) ((eval y : D chI .ind) n)))).trans ((lift_or _ _).trans
    (lift_congr fun n => (congrArg (at1 (firstC n (i n)) (t n) || ·) (congr (congrArg beqT (hx n)) (hy n))).trans
      (firstC_succ n (i n) (hi n) (t n)))))
/-- In the structure all individuals together are an inductive class: over each chain they can be added to the null class one by one. -/
theorem all_induct {j p g : Nat} (hj : j + 1 ≤ N) {γ : Val (chF N) (.fn1 .ind) g} (hγ : Low (.fn1 .ind) γ.1 fun n => firstC n (n + 2)) :
    (eval (Induct j p (.var g γ))).Valid := fun _ μ => FV.imp_intro fun t _ h => by
  have ⟨h0, h1⟩ := and_val.mp h
  have ⟨b, hb⟩ := μ.2 hj
  refine (hb _ _ hγ t).mpr (chain_ind (g := fun n i => at1 (b n) (firstC n i)) (m := fun n => n + 1) ((hb _ _ nul_low t).mp h0)
    fun i hi q hq hz => ?_)
  have ⟨d, hd⟩ := low_surj (a := .fn1 .ind) fun n => firstC n (i n)
  let η : Val (chF N) (.fn1 .ind) p := ⟨d, fun _ => ⟨_, hd⟩⟩
  let y : Val (chF N) .ind () := ⟨fun n => elt (n + 1) (i n), fun _ => (chF N).ind _⟩
  have h2 : (eval (imp (.app1 (.var j μ) (.var p η)) (.app1 (.var j μ) (adj (.var p η) (.var () y))))).val t := h1 η y
  exact (hb _ _ (adj_low (η := .var p η) hd hi (y := .var () y) fun _ => rfl) q).mp (FV.imp_elim h2 hq ((hb _ _ hd q).mpr hz))
/-- ✱89·17 is not a theorem of `wideInd`, with the order 3 or a higher one for "inductive", if α is of higher order than that; γ may be of
    any order. In the structure all individuals together are an inductive class, and the class of those that are bounded in all the chains
    has not the members of a class of the second order, as ✱89·12 would require. -/
theorem not_89_17 {j p g i : Nat} (hj : 2 ≤ j) (h : j < i) : ¬ Provable wideInd fun _ => p89_17 j p g i := not_wideInd i fun H =>
  have ⟨d, hd⟩ := low_surj (a := .fn1 .ind) fun n => firstC n (n + 2)
  have ⟨_, hR⟩ := next_ex
  let γ : Val (chF i) (.fn1 .ind) g := ⟨d, fun _ => ⟨_, hd⟩⟩
  let α : Val (chF i) (.fn1 .ind) i := bnd (Nat.le_refl i)
  have hs : (eval (allI fun x => imp (.app1 (.var i α) x) (.app1 (.var g γ) x))).Valid := fun _ x => FV.imp_intro fun t _ _ =>
    (hd x.1 x.1 (fun _ => rfl) t).mpr
      (lift_valid (fun n => (at_firstC n (n + 2) _).trans (Nat.ble_eq_true_of_le (Nat.succ_le_succ (num_le (n + 1) _)))) t)
  have hα : (eval (Induct j p (.var i α))).Valid := FV.valid_mp (fun c => and_val.mpr ⟨all_induct h hd c, hs c⟩) (fun c => H c γ α)
  have h2 : (eval (Second (.var i α))).Valid := sound_of (E := True) (A := Add wideInd (Induct j p (.var i α)))
    (fun h => h.elim wideInd_chains fun h => h ▸ hα) (p89_12 (fun h => wk (compr0 h)) hj p _ hyp)
  h2 every every (infConds.refl _) fun μ t _ k => here_false hR (r := 0) (c := t) (ψ := fun z => .app1 (.var 1 μ) z)
    (fun z => (iff_val.mp (k z)).symm) ((and_val.mp (reached hR (r := 0) (k := 1) (Nat.le_of_lt (Nat.lt_of_le_of_lt hj h)) t)).2 μ)
end AppendixB
end PM

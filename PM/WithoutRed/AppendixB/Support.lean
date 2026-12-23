import PM.WithoutRed.AppendixB.Identity
import PM.WithoutRed.AppendixB.Structure
/-!
  How much the larger system has, and how little induction needs, in the grammar of PM/WithoutRed/AppendixB/Grammar.lean.

  The individuals are the numbers. A function has bounded support if for some m it is unchanged when any two numbers from m upwards are
  interchanged. A class of numbers has it when it is finite or has a finite complement; the class of the even numbers has not.

  In the first structure (`sF N`) a variable of order N at most takes the functions with bounded support, and one of higher order takes
  every function. What an expression in low variables stands for has bounded support, whatever its apparent variables are, since an
  interchange of numbers leaves the whole structure as it is (`equi`). "Equal to d" has it if d has. So comprehension and ✱13·101 at every
  type are true there, for every N, while the even numbers have not the members of any class of low order. Hence for the larger system
  - it is consistent, and the orders do not run together: it is not a theorem that every class of the order n has the members of some class
    of the order m, for any m < n (`sysAll_not_red`); for m = 1 that is ✱12·1. Nor is `(α) . fα . ⊃ . fβ` a theorem, for every f of the
    first order and α of any order below that of β (`sysAll_not_infA`). So ✱13·101 at every type is less than ✱12·1 and less than `infA`;
  - induction needs classes of the order of R at least: for R of higher order than the classes of R∗ it is not a theorem (`sysAll_not_ind`).
  All this holds with apparent variables of any orders allowed in comprehension (`Sys s` for every s), and the first two with `ExtAt 1` too,
  for m = 1 (`wideAll_not_red`, `wideAll_not_infA`).

  In the second structure (`tF N`) a function of low order has bounded support as far as arguments of low order are concerned, and at the
  others nothing is asked of it but that it respects equality (`Rl`). There what `wideInd` has is true, and induction for all orders is
  true as well, for relations R that are not of higher order than the classes of R∗ (`ind_true`): "reached from x" has bounded support if
  R has. But "of low order", as a function of classes, is identical by ✱13·01 with the function that holds of every class, and does not
  hold of the even numbers. So
  - ✱13·101 for functions of classes, `infA` and ✱12·1 do not follow in the smaller system from induction for all orders (`not_p13_101`,
    `not_infA`, `not_red`). None of them is the exact price of induction;
  - nor does ✱89·104 of Appendix B follow, as a proposition about every class of classes κ of the first order (`not_89_104`).
-/
namespace PM
namespace AppendixB
open WithoutRed

/-! ## Interchanges of numbers -/
def natI : Inds unitConds where
  I := Nat
  pt := 0
  eq x y := FV.pv (x = y)
  refl _ _ := fun n => n rfl
  symm h := fun n => h fun e => n e.symm
  trans h k := fun n => h fun e => k fun e' => n (e.trans e')
/-- p for q, and q for p. -/
def sw (p q x : Nat) : Nat := if x = p then q else if x = q then p else x
theorem sw_1 (p q : Nat) : sw p q p = q := ite_eq_left rfl
theorem sw_2 (p q : Nat) : sw p q q = p := match Nat.decEq q p with
  | .isTrue h => (ite_eq_left h).trans h
  | .isFalse h => (ite_eq_right h).trans (ite_eq_left rfl)
theorem sw_ne {p q x : Nat} (h : x ≠ p) (k : x ≠ q) : sw p q x = x := (ite_eq_right h).trans (ite_eq_right k)
theorem sw_inv (p q x : Nat) : sw p q (sw p q x) = x := match Nat.decEq x p, Nat.decEq x q with
  | .isTrue h, _ => by rw [h, sw_1, sw_2]
  | .isFalse _, .isTrue k => by rw [k, sw_2, sw_1]
  | .isFalse h, .isFalse k => by rw [sw_ne h k, sw_ne h k]
theorem sw_comm {p q r s : Nat} (h1 : p ≠ r) (h2 : p ≠ s) (h3 : q ≠ r) (h4 : q ≠ s) (x : Nat) : sw p q (sw r s x) = sw r s (sw p q x) :=
  match Nat.decEq x p, Nat.decEq x q, Nat.decEq x r, Nat.decEq x s with
  | .isTrue h, _, _, _ => by rw [h, sw_ne h1 h2, sw_1, sw_ne h3 h4]
  | .isFalse _, .isTrue h, _, _ => by rw [h, sw_ne h3 h4, sw_2, sw_ne h1 h2]
  | .isFalse _, .isFalse _, .isTrue h, _ => by rw [h, sw_1, sw_ne h2.symm h4.symm, sw_ne h1.symm h3.symm, sw_1]
  | .isFalse _, .isFalse _, .isFalse _, .isTrue h => by rw [h, sw_2, sw_ne h1.symm h3.symm, sw_ne h2.symm h4.symm, sw_2]
  | .isFalse h, .isFalse h', .isFalse k, .isFalse k' => by rw [sw_ne k k', sw_ne h h', sw_ne k k']
/-- The interchange, for the values of every type. It respects equality. -/
def acP (p q : Nat) : (a : STy) → { g : D natI a → D natI a // ∀ {x y : D natI a} {c : unitConds.C}, EqD x y c → EqD (g x) (g y) c }
  | .ind => ⟨sw p q, fun h n => h fun e => n (congrArg (sw p q) e)⟩
  | .fn1 a => ⟨fun f => ⟨fun x => f.1 ((acP p q a).1 x), fun _ _ c h => f.2 _ _ c ((acP p q a).2 h)⟩,
      fun h => eqD1.mpr fun _ => eqD1.mp h _⟩
  | .fn2 a b => ⟨fun f => ⟨fun x y => f.1 ((acP p q a).1 x) ((acP p q b).1 y),
        fun _ _ _ _ c h k => f.2 _ _ _ _ c ((acP p q a).2 h) ((acP p q b).2 k)⟩,
      fun h => eqD2.mpr fun _ _ => eqD2.mp h _ _⟩
abbrev ac (p q : Nat) {a : STy} (x : D natI a) : D natI a := (acP p q a).1 x
theorem ac_eq {p q : Nat} {a : STy} {x y : D natI a} {c : unitConds.C} (h : EqD x y c) : EqD (ac p q x) (ac p q y) c := (acP p q a).2 h
theorem ac_inv (p q : Nat) : {a : STy} → (x : D natI a) → (c : unitConds.C) → EqD (ac p q (ac p q x)) x c
  | .ind, x, _ => fun n => n (sw_inv p q x)
  | .fn1 _, f, c => eqD1.mpr fun x => (EqD.refl f c).app1 (ac_inv p q x c)
  | .fn2 _ _, f, c => eqD2.mpr fun x y => (EqD.refl f c).app2 (ac_inv p q x c) (ac_inv p q y c)
theorem ac_comm {p q r s : Nat} (h1 : p ≠ r) (h2 : p ≠ s) (h3 : q ≠ r) (h4 : q ≠ s) : {a : STy} → (x : D natI a) → (c : unitConds.C) →
    EqD (ac p q (ac r s x)) (ac r s (ac p q x)) c
  | .ind, x, _ => fun n => n (sw_comm h1 h2 h3 h4 x)
  | .fn1 _, f, c => eqD1.mpr fun x => (EqD.refl f c).app1 (ac_comm h1 h2 h3 h4 x c).symm
  | .fn2 _ _, f, c => eqD2.mpr fun x y => (EqD.refl f c).app2 (ac_comm h1 h2 h3 h4 x c).symm (ac_comm h1 h2 h3 h4 y c).symm

/-! ## An interchange leaves the structure as it is -/
section
variable {F : Frame natI} {p q : Nat}
/-- The values of w are those of v with p and q interchanged. -/
@[reducible] def AcE (p q : Nat) : {Γ : List STy} → TEnv (Val F) Γ → TEnv (Val F) Γ → Prop
  | [], _, _ => True
  | _ :: _, v, w => EqD (ac p q (eval v.1)) (eval w.1) () ∧ AcE p q v.2 w.2
@[reducible] def AcS (p q : Nat) : {κ : Kd} → Sem natI κ → Sem natI κ → Prop
  | .fm, x, y => FV.EqAt (P := unitConds) () x y
  | .tm _, x, y => EqD (ac p q x) y ()
theorem plc_ac : {Γ : List STy} → {a : STy} → (i : Plc Γ a) → {v w : TEnv (Val F) Γ} → AcE p q v w →
    EqD (ac p q (eval (i.get v))) (eval (i.get w)) ()
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_ac i h.2
theorem any_ac {a : STy} (x : D natI a) : EqD (ac p q (anyV F (ac p q x)).v.1) (anyV F x).v.1 () :=
  (anyV_d (F := F) x).symm ▸ (anyV_d (F := F) (ac p q x)).symm ▸ ac_inv p q x ()
/-- If the values of low variables stay among those of low variables, an expression goes over into itself. -/
theorem equi (hF : ∀ {a : STy} {d : D natI a}, F.Lo a d → F.Lo a (ac p q d)) {M : Nat} {Γ : List STy} {κ : Kd}
    {φ : TEnv (Val F) Γ → Ex (Val F) κ} (h : Wr M φ) : ∀ {v w}, AcE p q v w → AcS p q (eval (φ v)) (eval (φ w)) := by
  induction h with
  | plc i => exact fun e => plc_ac i e
  | abs1 h ih =>
    exact fun {v w} e => eqD1.mpr fun y => ((hull1_eqv (resp1 h v) (ac p q y)).at.trans
      (ih (v := (.var _ (anyV F (ac p q y)).v, v)) (w := (.var _ (anyV F y).v, w)) ⟨any_ac y, e⟩)).trans (hull1_eqv (resp1 h w) y).symm.at
  | abs2 h ih =>
    exact fun {v w} e => eqD2.mpr fun y z => ((hull2_eqv (resp2 h v) (ac p q y) (ac p q z)).at.trans
      (ih (v := (.var _ (anyV F (ac p q y)).v, .var _ (anyV F (ac p q z)).v, v)) (w := (.var _ (anyV F y).v, .var _ (anyV F z).v, w))
        ⟨any_ac y, any_ac z, e⟩)).trans (hull2_eqv (resp2 h w) y z).symm.at
  | app1 _ _ ih1 ih2 => exact fun e => ((EqD.refl _ _).app1 (ac_inv p q _ ())).symm.trans ((ih1 e).app1 (ih2 e))
  | app2 _ _ _ ih1 ih2 ih3 =>
    exact fun e => ((EqD.refl _ _).app2 (ac_inv p q _ ()) (ac_inv p q _ ())).symm.trans ((ih1 e).app2 (ih2 e) (ih3 e))
  | neg _ ih => exact fun e => (ih e).neg
  | or _ _ ih1 ih2 => exact fun e => (ih1 e).or (ih2 e)
  | all o _ _ ih =>
    exact fun {v w} e t ht =>
      ⟨fun k y => (ih (v := (.var o ⟨ac p q y.1, fun h => hF (y.2 h)⟩, v)) (w := (.var o y, w)) ⟨ac_inv p q y.1 (), e⟩ t ht).mp (k _),
       fun k x => (ih (v := (.var o x, v)) (w := (.var o ⟨ac p q x.1, fun h => hF (x.2 h)⟩, w)) ⟨EqD.refl _ _, e⟩ t ht).mpr (k _)⟩
end

/-! ## Bounded support -/
def Su (a : STy) (d : D natI a) : Prop := ∃ m : Nat, ∀ p q, m ≤ p → m ≤ q → EqD (ac p q d) d ()
theorem su_ind (d : D natI .ind) : Su .ind d := ⟨Nat.succ d, fun _ _ hp hq n => n (sw_ne (Nat.ne_of_lt hp) (Nat.ne_of_lt hq))⟩
theorem ne_above {p m r : Nat} (h : p + m ≤ r) (hm : 0 < m) : r ≠ p := fun e => Nat.lt_irrefl r
    (Nat.lt_of_lt_of_le (e ▸ Nat.lt_add_of_pos_right hm) h)
theorem su_ac {a : STy} {d : D natI a} (p q : Nat) : Su a d → Su a (ac p q d) := fun ⟨m, h⟩ =>
  ⟨p + (q + (m + 1)), fun r s hr hs => by
    have h1 {r : Nat} (hr : p + (q + (m + 1)) ≤ r) : r ≠ p ∧ r ≠ q ∧ m ≤ r :=
      have k := Nat.le_trans (Nat.le_add_left _ _) hr
      ⟨ne_above hr (Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_left _ _)), ne_above k (Nat.succ_pos m),
        Nat.le_trans (Nat.le_trans (Nat.le_succ m) (Nat.le_add_left _ _)) k⟩
    have ⟨r1, r2, r3⟩ := h1 hr
    have ⟨s1, s2, s3⟩ := h1 hs
    exact (ac_comm r1 r2 s1 s2 d ()).trans (ac_eq (h r s r3 s3))⟩
/-- Terms with bounded support have it together. -/
theorem env_su {F : Frame natI} : {Γ : List STy} → (v : TEnv (Val F) Γ) → (∀ {a : STy} (i : Plc Γ a), Su a (eval (i.get v))) →
    ∃ m : Nat, ∀ p q, m ≤ p → m ≤ q → AcE p q v v
  | [], _, _ => ⟨0, fun _ _ _ _ => trivial⟩
  | _ :: _, v, h =>
    have ⟨m, hm⟩ := h .z
    have ⟨m', hm'⟩ := env_su v.2 fun i => h (.s i)
    ⟨m + m', fun p q hp hq => ⟨hm p q (Nat.le_trans (Nat.le_add_right _ _) hp) (Nat.le_trans (Nat.le_add_right _ _) hq),
      hm' p q (Nat.le_trans (Nat.le_add_left _ _) hp) (Nat.le_trans (Nat.le_add_left _ _) hq)⟩⟩
theorem low_plc {F : Frame natI} : {Γ : List STy} → {a : STy} → (i : Plc Γ a) → {v : Env (Val F) Γ} → v.le F.N → F.Lo a (eval (i.get v.tm))
  | _, _, .z, v, h => v.1.v.2 h.1
  | _, _, .s i, _, h => low_plc i h.2

/-! ## The larger system, and what it has not -/
def sF (N : Nat) : Frame natI := ⟨N, Su, su_ind⟩
variable {N : Nat}
theorem sF_closed (s : Nat) : (sF N).Closed s := fun h _ v hv =>
  have ⟨m, hm⟩ := env_su v.tm fun i => low_plc i hv
  ⟨m, fun p q hp hq => equi (F := sF N) (su_ac p q) h (hm p q hp hq)⟩
/-- "Equal to d" has bounded support if d has. -/
theorem su_eqTo (a : STy) (d : D natI a) : Su a d → Su (.fn1 a) (eqTo d) := fun ⟨m, h⟩ => ⟨m, fun p q hp hq => eqD1.mpr fun x _ _ =>
  ⟨fun k => ((h p q hp hq).symm.trans (ac_eq k)).trans (ac_inv p q x ()), fun k => (h p q hp hq).symm.trans (ac_eq k)⟩⟩
theorem sys_support {s : Nat} {p : BF (Val (sF N))} : Sys s (fun _ => True) p → (eval p).Valid
  | .compr h => compr_true (sF_closed s) h
  | .leib _ h => leib_true (sF_closed s) (su_eqTo _) h

def even : Nat → Bool
  | 0 => true
  | n + 1 => !(even n)
/-- The class of the even numbers. -/
def evens : D natI (.fn1 .ind) := ⟨fun x => FV.pv (even x = true), fun _ _ _ h _ _ =>
  ⟨fun k n => h fun e => k fun k => n (e ▸ k), fun k n => h fun e => k fun k => n (e ▸ k)⟩⟩
theorem parity (m : Nat) : ∃ p q, m ≤ p ∧ m ≤ q ∧ even p = true ∧ even q = false := match e : even m with
  | true => ⟨m, m + 1, Nat.le_refl m, Nat.le_succ m, e, congrArg (!·) e⟩
  | false => ⟨m + 1, m, Nat.le_succ m, Nat.le_refl m, congrArg (!·) e, e⟩
theorem not_su_evens : ¬ Su (.fn1 .ind) evens := fun ⟨m, h⟩ =>
  have ⟨p, q, hp, hq, ep, eq⟩ := parity m
  (eqD1.mp (h p q hp hq) p () trivial).mpr (fun n => n ep) fun k => nomatch eq.symm.trans ((congrArg even (sw_1 p q)).symm.trans k)
/-- "Has bounded support", as a function of classes, is among the functions with bounded support. -/
def suF : D natI (.fn1 (.fn1 .ind)) := ⟨fun α => FV.pv (Su (.fn1 .ind) α), fun _ _ _ (h : EqD _ _ _) _ _ =>
  have k {α β : D natI (.fn1 .ind)} (h : EqD α β ()) : Su _ α → Su _ β := fun ⟨m, k⟩ =>
    ⟨m, fun p q hp hq => ((ac_eq h.symm).trans (k p q hp hq)).trans h⟩
  ⟨fun l n => l fun l => n (k h l), fun l n => l fun l => n (k h.symm l)⟩⟩
theorem su_suF : Su _ suF := ⟨0, fun p q _ _ => eqD1.mpr fun α _ _ => ⟨fun l n => l fun l => n (by
    have ⟨m, k⟩ := su_ac p q l
    exact ⟨m, fun r s hr hs => ((ac_eq (ac_inv p q α ()).symm).trans (k r s hr hs)).trans (ac_inv p q α ())⟩), fun l n => l fun l => n
      (su_ac p q l)⟩⟩
/-- Any value, for a variable of an order above N. -/
abbrev hiV {F : Frame natI} {a : STy} {n : Nat} (h : F.N ≤ n) (d : D natI (.fn1 a)) : Val F (.fn1 a) n :=
  ⟨d, fun k => (Nat.not_succ_le_self _ (Nat.le_trans k h)).elim⟩
theorem infA_false {m n : Nat} (hm : m + 1 ≤ N) (hn : N ≤ n) : ¬ (eval (F := sF N) (infA m n)).Valid := fun H =>
  FV.imp_elim (H () ⟨suF, fun _ => su_suF⟩ (hiV hn evens)) (unitConds.refl ()) (fun α n => n (α.2 hm)) not_su_evens
section
variable {m n : Nat}
/-- `(α) . fα . ⊃ . fβ` is not a theorem of the larger system for β of higher order than α, whatever apparent variables are allowed in
    comprehension. For α of the first order and β of the second it is what the implication (A) says, for every g! of the first order. -/
theorem sysAll_not_infA (s : Nat) (h : m < n) : ¬ Provable (Sys s fun _ => True) fun _ => infA m n :=
  not_provable (F := sF (m + 1)) (sF_closed 1) sys_support (infA_false (Nat.le_refl _) h)
/-- So it is not a theorem of it that every class of the order n + 1 has the members of some class of the order m + 1, m < n. For m = 0 that
    is ✱12·1 for functions of individuals. -/
theorem sysAll_not_red (s : Nat) (h : m < n) : ¬ Provable (Sys s fun _ => True) fun _ => red m n := fun H =>
  sysAll_not_infA s h fun V hV => infA_of_red trivial (H V hV)
/-- The same for `wideAll`, for α of the first order. -/
theorem wideAll_not_infA (h : 0 < n) : ¬ Provable wideAll fun _ => infA 0 n :=
  not_provable (F := sF 1) (sF_closed 1) (wideAll_true (sF_closed 1) su_eqTo (Nat.le_refl 1)) (infA_false (Nat.le_refl 1) h)
theorem wideAll_not_red (h : 0 < n) : ¬ Provable wideAll fun _ => red 0 n := fun H =>
  wideAll_not_infA h fun V hV => infA_of_red trivial (H V hV)
end

/-- "If u is even, v is." -/
def evR : D natI (.fn2 .ind .ind) := ⟨fun u v => FV.pv (even u = true → even v = true), fun _ _ _ _ _ h k _ _ =>
  ⟨fun l n => h fun e => k fun e' => l fun l => n fun i => e' ▸ l (e.symm ▸ i), fun l n => h fun e => k fun e' => l fun l => n fun i =>
    e'.symm ▸ l (e ▸ i)⟩⟩
/-- ✱90·112 is not a theorem of the larger system for relations R of higher order than the classes of R∗, if φ is of higher order too,
    whatever apparent variables are allowed in comprehension. In the structure let R be "if u is even, v is". A class with bounded support
    that contains 0 and is closed under R contains all even numbers, so by an interchange an odd one, and so every number. The class of the
    even numbers is closed under R and does not contain 1. -/
theorem sysAll_not_ind (s : Nat) {r k i : Nat} (hr : k < r) (hi : k < i) : ¬ Provable (Sys s fun _ => True) fun _ => p90_112 r k i :=
  not_provable (F := sF (k + 1)) (sF_closed 1) sys_support fun H => by
    let R : Val (sF (k + 1)) (.fn2 .ind .ind) r := ⟨evR, fun h => (Nat.not_succ_le_self _ (Nat.le_trans h hr)).elim⟩
    let x (j : Nat) : Val (sF (k + 1)) .ind () := ⟨(j : Nat), fun _ => su_ind _⟩
    have h1 : (eval (AllHere k (.var r R) (.var () (x 0)) (.var () (x 1)))).Valid := fun _ μ => FV.imp_intro fun _ _ h => by
      have ⟨hc, h0⟩ := and_val.mp h
      have ⟨m, hm⟩ := μ.2 (Nat.le_refl _)
      have ⟨p, q, hp, hq, ep, eq⟩ := parity m
      have c (u v : Nat) (h : even u = true → even v = true) (l : (fun1 μ.1 u).val ()) : (fun1 μ.1 v).val () :=
        FV.imp_elim (hc (x u) (x v)) (unitConds.refl ()) (and_val.mpr ⟨l, fun n => n h⟩)
      have hq' : (fun1 μ.1 (sw p q p)).val () := (eqD1.mp (hm p q hp hq) p () trivial).mpr (c 0 p (fun _ => ep) h0)
      exact c q 1 (fun e => nomatch eq.symm.trans e) (sw_1 p q ▸ hq')
    have h2 : (eval (anc k (.var r R) (.var () (x 0)) (.var () (x 1)))).Valid := fun c => and_val.mpr
      ⟨some_intro (f := fun u : Val (sF (k + 1)) .ind () => eval
        (.or (.app2 (.var r R) (.var () (x 0)) (.var () u)) (.app2 (.var r R) (.var () u) (.var () (x 0)))))
        (x 0) (or_left fun n => n fun e => e), h1 c⟩
    exact FV.imp_elim (FV.imp_elim (H () R (x 0) (x 1)) (unitConds.refl ()) (h2 ()) (hiV hi evens)) (unitConds.refl ())
      (and_val.mpr ⟨fun u v => FV.imp_intro fun _ _ h => fun n => (and_val.mp h).1 fun a => (and_val.mp h).2 fun b => n (b a),
        fun n => n rfl⟩) fun e => nomatch e

/-! ## A structure in which induction holds and ✱13·101 does not -/
theorem ac_same (p : Nat) : {a : STy} → (x : D natI a) → (c : unitConds.C) → EqD (ac p p x) x c
  | .ind, x, _ => fun n => n (match Nat.decEq x p with
    | .isTrue h => h ▸ sw_1 x x
    | .isFalse h => sw_ne h h)
  | .fn1 _, f, c => eqD1.mpr fun x => (EqD.refl f c).app1 (ac_same p x c)
  | .fn2 _ _, f, c => eqD2.mpr fun x y => (EqD.refl f c).app2 (ac_same p x c) (ac_same p y c)
/-- f and g have the same values for arguments that are alike, also when two numbers from some m upwards are interchanged in the argument of
    f. A value is taken by the variables of low order if it is alike to itself. -/
def Rl : (a : STy) → D natI a → D natI a → Prop
  | .ind, x, y => EqD x y ()
  | .fn1 a, f, g => ∃ m : Nat, ∀ p q, m ≤ p → m ≤ q → ∀ x y, Rl a x y → FV.EqAt (P := unitConds) () (fun1 f (ac p q x)) (fun1 g y)
  | .fn2 a b, f, g => ∃ m : Nat, ∀ p q, m ≤ p → m ≤ q → ∀ x y z w, Rl a x y → Rl b z w →
      FV.EqAt (P := unitConds) () (fun2 f (ac p q x) (ac p q z)) (fun2 g y w)
structure Laws (a : STy) : Prop where
  symm : ∀ {x y : D natI a}, Rl a x y → Rl a y x
  trans : ∀ {x y z : D natI a}, Rl a x y → Rl a y z → Rl a x z
  act : ∀ (p q : Nat) {x y : D natI a}, Rl a x y → Rl a (ac p q x) (ac p q y)
theorem above3 {p q m r : Nat} (h : p + (q + (m + 1)) ≤ r) : r ≠ p ∧ r ≠ q ∧ m ≤ r :=
  have k := Nat.le_trans (Nat.le_add_left _ _) h
  ⟨ne_above h (Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_left _ _)), ne_above k (Nat.succ_pos m),
    Nat.le_trans (Nat.le_trans (Nat.le_succ m) (Nat.le_add_left _ _)) k⟩
theorem laws : (a : STy) → Laws a
  | .ind => ⟨EqD.symm, EqD.trans, fun _ _ => ac_eq⟩
  | .fn1 a =>
    have A := laws a
    ⟨fun {f _} ⟨m, h⟩ => ⟨m, fun p q hp hq _ y r => (h p q hp hq _ _ (A.act p q (A.symm r))).symm.trans
      ((EqD.refl f ()).app1 (ac_inv p q y ()))⟩,
     fun {_ g _} ⟨m, h⟩ ⟨m', k⟩ => ⟨m, fun p q hp hq x y r =>
       ((h p q hp hq x y r).trans ((EqD.refl g ()).app1 (ac_same m' y ()).symm)).trans
        (k m' m' (Nat.le_refl _) (Nat.le_refl _) y y (A.trans (A.symm r) r))⟩,
     fun p q {f _} ⟨m, h⟩ => ⟨p + (q + (m + 1)), fun r s hr hs x _ k =>
        have ⟨r1, r2, r3⟩ := above3 hr
        have ⟨s1, s2, s3⟩ := above3 hs
        ((EqD.refl f ()).app1 (ac_comm r1 r2 s1 s2 x ()).symm).trans (h r s r3 s3 _ _ (A.act p q k))⟩⟩
  | .fn2 a b =>
    have A := laws a
    have B := laws b
    ⟨fun {f _} ⟨m, h⟩ => ⟨m, fun p q hp hq _ y _ w r s => (h p q hp hq _ _ _ _ (A.act p q (A.symm r)) (B.act p q (B.symm s))).symm.trans
        ((EqD.refl f ()).app2 (ac_inv p q y ()) (ac_inv p q w ()))⟩,
     fun {_ g _} ⟨m, h⟩ ⟨m', k⟩ => ⟨m, fun p q hp hq x y z w r s =>
        ((h p q hp hq x y z w r s).trans ((EqD.refl g ()).app2 (ac_same m' y ()).symm (ac_same m' w ()).symm)).trans
          (k m' m' (Nat.le_refl _) (Nat.le_refl _) y y w w (A.trans (A.symm r) r) (B.trans (B.symm s) s))⟩,
     fun p q {f _} ⟨m, h⟩ => ⟨p + (q + (m + 1)), fun r s hr hs x _ z _ k l =>
        have ⟨r1, r2, r3⟩ := above3 hr
        have ⟨s1, s2, s3⟩ := above3 hs
        ((EqD.refl f ()).app2 (ac_comm r1 r2 s1 s2 x ()).symm (ac_comm r1 r2 s1 s2 z ()).symm).trans
          (h r s r3 s3 _ _ _ _ (A.act p q k) (B.act p q l))⟩⟩
theorem Rl.app1 {a : STy} {f g : D natI (.fn1 a)} {x y : D natI a} : Rl _ f g → Rl a x y →
    FV.EqAt (P := unitConds) () (fun1 f x) (fun1 g y) :=
  fun ⟨m, h⟩ r => ((EqD.refl f ()).app1 (ac_same m x ()).symm).trans (h m m (Nat.le_refl _) (Nat.le_refl _) x y r)
theorem Rl.app2 {a b : STy} {f g : D natI (.fn2 a b)} {x y : D natI a} {z w : D natI b} : Rl _ f g → Rl a x y → Rl b z w →
    FV.EqAt (P := unitConds) () (fun2 f x z) (fun2 g y w) :=
  fun ⟨m, h⟩ r s => ((EqD.refl f ()).app2 (ac_same m x ()).symm (ac_same m z ()).symm).trans
    (h m m (Nat.le_refl _) (Nat.le_refl _) x y z w r s)
/-- What is alike stays so when two high numbers are interchanged in the one. -/
theorem rl_move : {a : STy} → {x y : D natI a} → Rl a x y → ∃ m : Nat, ∀ p q, m ≤ p → m ≤ q → Rl a (ac p q x) y
  | .ind, x, _, h => have ⟨m, k⟩ := su_ind x; ⟨m, fun p q hp hq => (k p q hp hq).trans h⟩
  | .fn1 a, _, _, h =>
    have ⟨m, k⟩ := h
    have ⟨m', k'⟩ := (laws _).trans ((laws _).symm h) h
    ⟨m, fun p q hp hq => ⟨m', fun r s hr hs _ y l => (k p q hp hq _ _ ((laws a).act r s l)).trans
      (k' r s hr hs y y ((laws a).trans ((laws a).symm l) l))⟩⟩
  | .fn2 a b, _, _, h =>
    have ⟨m, k⟩ := h
    have ⟨m', k'⟩ := (laws _).trans ((laws _).symm h) h
    ⟨m, fun p q hp hq => ⟨m', fun r s hr hs _ y _ w l l' => (k p q hp hq _ _ _ _ ((laws a).act r s l) ((laws b).act r s l')).trans
      (k' r s hr hs y y w w ((laws a).trans ((laws a).symm l) l) ((laws b).trans ((laws b).symm l') l'))⟩⟩
def tF (N : Nat) : Frame natI := ⟨N, fun a d => Rl a d d, fun d => EqD.refl d ()⟩
@[reducible] def RlE : {Γ : List STy} → TEnv (Val (tF N)) Γ → TEnv (Val (tF N)) Γ → Prop
  | [], _, _ => True
  | a :: _, v, w => Rl a (eval v.1) (eval w.1) ∧ RlE v.2 w.2
@[reducible] def RlS : {κ : Kd} → Sem natI κ → Sem natI κ → Prop
  | .fm, x, y => FV.EqAt (P := unitConds) () x y
  | .tm a, x, y => Rl a x y
theorem plc_rl : {Γ : List STy} → {a : STy} → (i : Plc Γ a) → {v w : TEnv (Val (tF N)) Γ} → RlE v w → Rl a (eval (i.get v)) (eval (i.get w))
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_rl i h.2
/-- Terms for the values of v with p and q interchanged. -/
@[reducible] def acT (p q : Nat) : {Γ : List STy} → TEnv (Val (tF N)) Γ → TEnv (Val (tF N)) Γ
  | [], _ => ()
  | _ :: _, v => (.var _ (anyV (tF N) (ac p q (eval v.1))).v, acT p q v.2)
theorem acT_ac (p q : Nat) : {Γ : List STy} → (v : TEnv (Val (tF N)) Γ) → AcE p q v (acT p q v)
  | [], _ => trivial
  | _ :: _, v => ⟨(anyV_d (F := tF N) (ac p q (eval v.1))).symm ▸ EqD.refl (ac p q (eval v.1)) (), acT_ac p q v.2⟩
theorem acT_move : {Γ : List STy} → {v w : TEnv (Val (tF N)) Γ} → RlE v w → ∃ m : Nat, ∀ p q, m ≤ p → m ≤ q → RlE (acT p q v) w
  | [], _, _, _ => ⟨0, fun _ _ _ _ => trivial⟩
  | _ :: _, v, _, h =>
    have ⟨m, k⟩ := rl_move h.1
    have ⟨m', k'⟩ := acT_move h.2
    ⟨m + m', fun p q hp hq => ⟨show Rl _ (anyV (tF N) (ac p q (eval v.1))).v.1 _ from (anyV_d (F := tF N) (ac p q (eval v.1))).symm ▸
        k p q (Nat.le_trans (Nat.le_add_right _ _) hp) (Nat.le_trans (Nat.le_add_right _ _) hq),
      k' p q (Nat.le_trans (Nat.le_add_left _ _) hp) (Nat.le_trans (Nat.le_add_left _ _) hq)⟩⟩
theorem any_rl {a : STy} {x y : D natI a} (h : Rl a x y) : Rl a (anyV (tF N) x).v.1 (anyV (tF N) y).v.1 :=
  (anyV_d (F := tF N) x).symm ▸ (anyV_d (F := tF N) y).symm ▸ h
/-- An expression with low apparent variables has values that are alike, for terms that are. -/
theorem rl_fund {M : Nat} (hM : M ≤ N + 1) {Γ : List STy} {κ : Kd} {φ : TEnv (Val (tF N)) Γ → Ex (Val (tF N)) κ} (h : Wr M φ) :
    ∀ {v w}, RlE v w → RlS (eval (φ v)) (eval (φ w)) := by
  have hF {p q : Nat} {a : STy} {d : D natI a} (h : (tF N).Lo a d) : (tF N).Lo a (ac p q d) := (laws a).act p q h
  induction h with
  | plc i => exact fun e => plc_rl i e
  | abs1 h ih =>
    exact fun {v w} e =>
      have ⟨m, k⟩ := acT_move e
      ⟨m, fun p q hp hq x y r => ((hull1_eqv (resp1 h v) (ac p q x)).at.trans
        ((equi hF h (v := (.var _ (anyV (tF N) (ac p q x)).v, v)) (w := (.var _ (anyV (tF N) x).v, acT p q v))
          ⟨any_ac x, acT_ac p q v⟩).trans
          (ih (v := (.var _ (anyV (tF N) x).v, acT p q v)) (w := (.var _ (anyV (tF N) y).v, w)) ⟨any_rl r, k p q hp hq⟩))).trans
        (hull1_eqv (resp1 h w) y).symm.at⟩
  | abs2 h ih =>
    exact fun {v w} e =>
      have ⟨m, k⟩ := acT_move e
      ⟨m, fun p q hp hq x y z u r s => ((hull2_eqv (resp2 h v) (ac p q x) (ac p q z)).at.trans
        ((equi hF h (v := (.var _ (anyV (tF N) (ac p q x)).v, .var _ (anyV (tF N) (ac p q z)).v, v))
            (w := (.var _ (anyV (tF N) x).v, .var _ (anyV (tF N) z).v, acT p q v)) ⟨any_ac x, any_ac z, acT_ac p q v⟩).trans
          (ih (v := (.var _ (anyV (tF N) x).v, .var _ (anyV (tF N) z).v, acT p q v))
            (w := (.var _ (anyV (tF N) y).v, .var _ (anyV (tF N) u).v, w))
            ⟨any_rl r, any_rl s, k p q hp hq⟩))).trans (hull2_eqv (resp2 h w) y u).symm.at⟩
  | app1 _ _ ih1 ih2 => exact fun e => Rl.app1 (ih1 e) (ih2 e)
  | app2 _ _ _ ih1 ih2 ih3 => exact fun e => Rl.app2 (ih1 e) (ih2 e) (ih3 e)
  | neg _ ih => exact fun e => (ih e).neg
  | or _ _ ih1 ih2 => exact fun e => (ih1 e).or (ih2 e)
  | all o ho _ ih =>
    exact fun {v w} e => .all fun x => ih (v := (.var o x, v)) (w := (.var o x, w)) ⟨x.2 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ho hM)), e⟩
theorem rl_env : {Γ : List STy} → (v : Env (Val (tF N)) Γ) → v.le N → RlE v.tm v.tm
  | [], _, _ => trivial
  | _ :: _, v, h => ⟨v.1.v.2 h.1, rl_env v.2 h.2⟩
theorem tF_closed : (tF N).Closed 1 := fun h hM v hv => rl_fund hM h (rl_env v hv)
theorem tF_blind : (tF N).Blind where
  one hψ hM _ _ := fun ⟨m, k⟩ _ w hw _ h => rl_fund hM hψ ⟨⟨m, fun p q hp hq x y r => (k p q hp hq x y r).trans
    (h y ((laws _).trans ((laws _).symm r) r))⟩, rl_env w hw⟩
  two hψ hM _ _ := fun ⟨m, k⟩ _ w hw _ h => rl_fund hM hψ ⟨⟨m, fun p q hp hq x y z u r s => (k p q hp hq x y z u r s).trans
    (h y u ((laws _).trans ((laws _).symm r) r) ((laws _).trans ((laws _).symm s) s))⟩, rl_env w hw⟩
/-- For classes of individuals, alike to itself is: of bounded support. -/
theorem rl_of_su {d : D natI (.fn1 .ind)} : Su _ d → Rl (.fn1 .ind) d d := fun ⟨m, h⟩ => ⟨m, fun p q hp hq x _ r =>
  (eqD1.mp (h p q hp hq) x).trans ((EqD.refl d ()).app1 r)⟩
theorem su_of_rl {d e : D natI (.fn1 .ind)} (h : Rl (.fn1 .ind) d e) : Su _ d :=
  have ⟨m, k⟩ := (laws _).trans h ((laws _).symm h)
  ⟨m, fun p q hp hq => eqD1.mpr fun x => k p q hp hq x x (EqD.refl x ())⟩
theorem su_of_rl2 {d : D natI (.fn2 .ind .ind)} : Rl (.fn2 .ind .ind) d d → Su _ d := fun ⟨m, k⟩ =>
  ⟨m, fun p q hp hq => eqD2.mpr fun x y => k p q hp hq x x y y (EqD.refl x ()) (EqD.refl y ())⟩
theorem wideInd_support {p : BF (Val (tF N))} : wideInd p → (eval p).Valid :=
  wideInd_true tF_closed (fun d => rl_of_su (su_eqTo .ind d (su_ind d))) tF_blind
/-- What is reached from x by all classes of one order, whatever that order, is a class of bounded support if R has it. -/
theorem reach_low {r i : Nat} (R : Val (tF N) (.fn2 .ind .ind) r) (hR : (tF N).Lo _ R.1) (x : Val (tF N) .ind ()) :
    (tF N).Lo _ (eval (reachS i (.var r R) (.var () x))) :=
  have ⟨m, hm⟩ := su_of_rl2 hR
  have ⟨m', hm'⟩ := su_ind x.1
  rl_of_su ⟨m + m', fun p q hp hq => equi (F := tF N) (fun {a _} h => (laws a).act p q h) (v := (.var r R, .var () x, ()))
    (w := (.var r R, .var () x, ()))
      (Wr.abs1 (φ := fun v : TEnv (Val (tF N)) [.ind, .fn2 .ind .ind, .ind] => AllHere i v.2.1 v.2.2.1 v.1) wr_reach)
    ⟨hm p q (Nat.le_trans (Nat.le_add_right _ _) hp) (Nat.le_trans (Nat.le_add_right _ _) hq),
     hm' p q (Nat.le_trans (Nat.le_add_left _ _) hp) (Nat.le_trans (Nat.le_add_left _ _) hq), trivial⟩⟩
/-- So in the structure induction holds for all orders, if R is not of higher order than the classes of R∗. -/
theorem ind_true {r k : Nat} (hr : r ≤ k) (i : Nat) : (eval (F := tF N) (p90_112 r k i)).Valid := fun _ R x y => FV.imp_intro fun t _ h =>
  let μ : Val (tF N) (.fn1 .ind) k :=
    ⟨eval (reachS i (.var r R) (.var () x)), fun hk => reach_low R (R.2 (Nat.le_trans (Nat.succ_le_succ hr) hk)) x⟩
  have h1 : (eval (imp (Here (.var r R) (fun z => .app1 (reachS i (.var r R) (.var () x)) z) (.var () x) (.var () y))
      (AllHere i (.var r R) (.var () x) (.var () y)))).val t := sound_of (E := True) (A := fun _ => False) False.elim allHere_of_reachS t
  have h2 := (resp (M := 1) (φ := fun v : TEnv (Val (tF N)) [.fn1 .ind, .fn2 .ind .ind, .ind, .ind] => Here v.2.1 (fun z => .app1 v.1 z)
    v.2.2.1 v.2.2.2.1)
      (wr_here Nat.one_pos .z (.s .z) (.s (.s .z)) (.s (.s (.s .z)))) (v := (.var k μ, .var r R, .var () x, .var () y, ()))
      (w := (reachS i (.var r R) (.var () x), .var r R, .var () x, .var () y, ())) ⟨EqD.refl μ.1 t, TEq.refl t _⟩ t (unitConds.refl t)).mp
      ((and_val.mp h).2 μ)
  FV.imp_elim h1 (unitConds.refl t) h2

/-- What `wideInd` has, and ✱90·112 for the properties of every order, for all relations R that are not of higher order than the
    classes of R∗. -/
inductive withInd {V : Vars} : BF V → Prop where
  | sys {p : BF V} : wideInd p → withInd p
  | ind {r k : Nat} (h : r ≤ k) (i : Nat) : withInd (p90_112 r k i)
/-- So it has ✱89·34, ✱89·33 and ✱89·29, with any orders for Russell's 5 and 3. -/
theorem withInd_89_34 (k i : Nat) : Provable withInd fun _ => p89_34 k i := fun _ _ =>
  p89_34_of (fun h => .ax (.sys (.sys (.compr (h.mono (Nat.zero_le 1)))))) (.ax (.ind (Nat.zero_le k) i))
theorem withInd_89_33 (k m : Nat) : Provable withInd fun _ => p89_33 k m := fun _ _ =>
  p89_33_of (fun h => .ax (.sys (.sys (.compr (h.mono (Nat.zero_le 1)))))) (.ax (.ind (Nat.zero_le k) _))
theorem withInd_89_29 (k m : Nat) : Provable withInd fun _ => p89_29 k m := fun V hV => p89_29_of (withInd_89_33 k m V hV)
/-- What is a theorem of `wideInd` is one of this system. So what is not a theorem of this system is not one of `wideInd` either, nor of
    `sysInd`. -/
theorem Provable.with {p : (V : Vars) → BF V} (h : Provable wideInd p) : Provable withInd p := fun V hV => (h V hV).sub .sys
theorem withInd_true {p : BF (Val (tF N))} : withInd p → (eval p).Valid
  | .sys h => wideInd_support h
  | .ind h i => ind_true h i
/-- The function that holds of every class, and "has bounded support": they are alike, and differ at the even numbers. -/
def allF : D natI (.fn1 (.fn1 .ind)) := ⟨fun _ => FV.pv True, fun _ _ _ _ => .refl _⟩
theorem rl_all_su : Rl _ allF suF := ⟨0, fun _ _ _ _ _ _ r _ _ => ⟨fun _ n => n (su_of_rl ((laws _).symm r)), fun _ n => n trivial⟩⟩
theorem rl_all : Rl _ allF allF := (laws _).trans rl_all_su ((laws _).symm rl_all_su)
theorem rl_su : Rl _ suF suF := (laws _).trans ((laws _).symm rl_all_su) rl_all_su
section
variable {m n : Nat}
/-- ✱13·101 for functions of classes, `P = Q . ⊃ : Pβ . ⊃ . Qβ`, does not follow from what `wideInd` has together with induction for all
    orders, if β is of higher order than P and Q. For r = 0 the equation is that of ✱13·01. (For β of no higher order than they it is a
    theorem of both systems, `p13_101_low`.) -/
theorem not_p13_101 {r : Nat} (h : r < n) : ¬ Provable withInd fun _ => p13_101 .ind r n :=
  not_provable (F := tF (r + 1)) tF_closed withInd_true fun H =>
    FV.imp_elim (FV.imp_elim (H () ⟨allF, fun _ => rl_all⟩ ⟨suF, fun _ => rl_su⟩ (hiV h evens)) (unitConds.refl ())
      fun F => FV.imp_intro fun t ht => (Rl.app1 (F.2 (Nat.le_refl _)) rl_all_su t ht).mp) (unitConds.refl ())
        (fun n => n trivial) not_su_evens
/-- Nor does `(α) . fα . ⊃ . fβ`, for every f of the first order, and β of higher order than α. -/
theorem not_infA (h : m < n) : ¬ Provable withInd fun _ => infA m n :=
  not_provable (F := tF (m + 1)) tF_closed withInd_true fun H =>
    FV.imp_elim (H () ⟨suF, fun _ => rl_su⟩ (hiV h evens)) (unitConds.refl ()) (fun α n => n (su_of_rl (α.2 (Nat.le_refl _)))) not_su_evens
/-- Nor, for m < n, that every class of the order n + 1 has the members of some class of the order m + 1; for m = 0 that is ✱12·1 for
    functions of individuals. -/
theorem not_red (h : m < n) : ¬ Provable withInd fun _ => red m n := fun H => not_infA h fun V hV => infA_of_red trivial (H V hV)
/-- Nor does ✱89·104 of Appendix B, as a proposition about every class of classes κ of the first order, if the classes of R∗ are of the
    second order or of a higher one: it would give ✱13·101 for functions of classes (`p13_101_of_89_104`). -/
theorem not_89_104 {k : Nat} (h : 0 < k) : ¬ Provable withInd fun _ => p89_104 k := fun H => not_p13_101 h fun V hV =>
  p13_101_of_89_104 trivial (fun h => .ax (.sys (.sys (.compr h)))) (fun h => .ax (.sys (.sys (.leib rfl h)))) (H V hV)
/-- Nor does Landini's principle. -/
theorem not_extLandini : ¬ ∀ V : Vars, (∀ a o, Nonempty (V a o)) → ∀ {p : BF V}, ExtLandini p → BThm True withInd p := fun H =>
  not_red Nat.one_pos fun V hV => red_of_landini (H V hV) 1
end
end AppendixB
end PM

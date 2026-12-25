import PM.WithoutRed.AppendixB.Support
import PM.WithoutRed.AppendixB.Refuted
/-!
  The axiom of infinity added to the systems of PM/WithoutRed/AppendixB/Grammar.lean. Neither induction in the smaller system, nor `infA` or
  ✱12·1 in the larger, becomes a theorem by it.

  Without cardinal numbers it can be said of the individuals in two ways, and `WithInf` adds both:
  - some one-one relation of the first order holds from every individual to some individual, and to some individual from none (`infRel`);
  - the class of all individuals is not inductive, whatever the orders of μ and η in the definition of that word (`infCls`).

  1. The larger system. Neither `infA m n` nor ✱12·1 follows (`largerInf_not_infA`, `largerInf_not_red`), with apparent variables of any
     orders in comprehension. The structure is that of PM/WithoutRed/AppendixB/Support.lean, with interchanges of odd numbers only. Then
     "x is even and y = x + 2, or x is odd and y = x" is a relation of the first order.
  2. The smaller system. No order of classes is enough for R∗ (`inf_not_ind`), not even for one-one relations (`inf_not_oneOne`). In the
     structure of PM/WithoutRed/AppendixB/Refuted.lean each chain is finite. Here every chain is that of all numbers 0, 1, 2, …, and for
     tables over it there are all functions of these numbers, of functions of them, and so on. An individual is a sequence of numbers, R is
     "next" at each place of the sequence, x is 0, 0, 0, … and y is 1, 2, 3, ….
     A quantifier asks for a counterexample at each place, and here there may be infinitely many to choose from. So the theorem has a
     hypothesis that the others have not: a function that picks one, and that functions with the same values are equal (`Choices`). Lean's
     axioms `propext`, `Quot.sound` and `Classical.choice` give it; it is stated here so that no theorem of this library uses them for this.
-/
namespace PM
namespace AppendixB
open WithoutRed

/-! ## The axiom of infinity, of individuals -/
section
variable {V : Vars}
abbrev infRel : BF V := ex (a := .fn2 .ind .ind) 0 fun R => and (and (oneMany (.var 0 R)) (manyOne (.var 0 R)))
  (and (allI fun x => exInd fun y => .app2 (.var 0 R) x y) (exInd fun x => allI fun y => .neg (.app2 (.var 0 R) y x)))
/-- x̂(x = x). -/
abbrev uni : Tm V (.fn1 .ind) := .abs1 fun o x => ident (.var o x) (.var o x)
abbrev infCls (j p : Nat) : BF V := .neg (Induct j p uni)
end
/-- What the system S has, and the axiom of infinity in both forms. -/
inductive WithInf (S : {V : Vars} → BF V → Prop) {V : Vars} : BF V → Prop where
  | sys {p : BF V} : S p → WithInf S p
  | rel : WithInf S infRel
  | cls (j p : Nat) : WithInf S (infCls j p)

/-! ## The larger system: interchanges of odd numbers -/
abbrev od (p : Nat) : Nat := 2 * p + 1
theorem od_ne {p q : Nat} (h : p ≠ q) : od p ≠ od q := fun e => h (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) (Nat.succ.inj e))
theorem od_gt (p : Nat) : p < od p := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right p p) (Nat.le_of_eq (Nat.two_mul p).symm))
/-- Unchanged when any two odd numbers from some point on are interchanged. -/
def SuO (a : STy) (d : D natI a) : Prop := ∃ m : Nat, ∀ p q, m ≤ p → m ≤ q → EqD (ac (od p) (od q) d) d ()
theorem suO_ind (d : D natI .ind) : SuO .ind d := ⟨Nat.succ d, fun p q hp hq n => n (sw_ne
  (Nat.ne_of_lt (Nat.lt_trans hp (od_gt p))) (Nat.ne_of_lt (Nat.lt_trans hq (od_gt q))))⟩
theorem suO_ac {a : STy} {d : D natI a} (p q : Nat) : SuO a d → SuO a (ac (od p) (od q) d) := fun ⟨m, h⟩ =>
  ⟨p + (q + (m + 1)), fun r s hr hs =>
    have ⟨r1, r2, r3⟩ := above3 hr
    have ⟨s1, s2, s3⟩ := above3 hs
    (ac_comm (od_ne r1) (od_ne r2) (od_ne s1) (od_ne s2) d ()).trans (ac_eq (h r s r3 s3))⟩
theorem env_suO {F : Frame natI} : {Γ : List STy} → (v : TEnv (Val F) Γ) → (∀ {a : STy} (i : Plc Γ a), SuO a (eval (i.get v))) →
    ∃ m : Nat, ∀ p q, m ≤ p → m ≤ q → AcE (od p) (od q) v v
  | [], _, _ => ⟨0, fun _ _ _ _ => trivial⟩
  | _ :: _, v, h =>
    have ⟨m, hm⟩ := h .z
    have ⟨m', hm'⟩ := env_suO v.2 fun i => h (.s i)
    ⟨m + m', fun p q hp hq => ⟨hm p q (Nat.le_trans (Nat.le_add_right _ _) hp) (Nat.le_trans (Nat.le_add_right _ _) hq),
      hm' p q (Nat.le_trans (Nat.le_add_left _ _) hp) (Nat.le_trans (Nat.le_add_left _ _) hq)⟩⟩
def oF (N : Nat) : Frame natI := ⟨N, SuO, suO_ind⟩
section
variable {N : Nat}
theorem oF_closed (s : Nat) : (oF N).Closed s := fun h _ v hv =>
  have ⟨m, hm⟩ := env_suO v.tm fun i => low_plc i hv
  ⟨m, fun p q hp hq => equi (F := oF N) (suO_ac p q) h (hm p q hp hq)⟩
theorem suO_eqTo (a : STy) (d : D natI a) : SuO a d → SuO (.fn1 a) (eqTo d) := fun ⟨m, h⟩ => ⟨m, fun p q hp hq => eqD1.mpr fun x _ _ =>
  ⟨fun k => ((h p q hp hq).symm.trans (ac_eq k)).trans (ac_inv _ _ x ()), fun k => (h p q hp hq).symm.trans (ac_eq k)⟩⟩
theorem oF_true {s : Nat} {p : BF (Val (oF N))} : Sys s (fun _ => True) p → (eval p).Valid
  | .compr h => compr_true (oF_closed s) h
  | .leib _ h => leib_true (oF_closed s) (suO_eqTo _) h
theorem even_two (p : Nat) : even (2 * p) = true := by
  induction p with
  | zero => rfl
  | succ p ih => show (!(!(even (2 * p)))) = true; rw [ih]; rfl
theorem even_od (p : Nat) : even (od p) = false := by show (!(even (2 * p))) = false; rw [even_two]; rfl
theorem sw_even {p q x : Nat} (h : even x = true) : sw (od p) (od q) x = x :=
  sw_ne (fun e => nomatch h.symm.trans ((congrArg even e).trans (even_od p)))
      (fun e => nomatch h.symm.trans ((congrArg even e).trans (even_od q)))
theorem even_sw (p q x : Nat) : even (sw (od p) (od q) x) = even x := match e : even x with
  | true => (congrArg even (sw_even e)).trans e
  | false => match Nat.decEq x (od p), Nat.decEq x (od q) with
    | .isTrue h, _ => by rw [h, sw_1]; exact even_od q
    | .isFalse _, .isTrue k => by rw [k, sw_2]; exact even_od p
    | .isFalse h, .isFalse k => by rw [sw_ne h k]; exact e
/-- x is even and y = x + 2, or x is odd and y = x. -/
def stpF (x : Nat) : Nat := cond (even x) (x + 2) x
def stp (x y : Nat) : Prop := y = stpF x
theorem stp_sw (p q x y : Nat) (h : stp x y) : stp (sw (od p) (od q) x) (sw (od p) (od q) y) := by
  show sw (od p) (od q) y = cond (even (sw (od p) (od q) x)) (sw (od p) (od q) x + 2) (sw (od p) (od q) x)
  rw [even_sw, show y = cond (even x) (x + 2) x from h]
  cases e : even x with
  | true => exact (sw_even (x := x + 2) (by show (!(!(even x))) = true; rw [e]; rfl)).trans (congrArg (· + 2) (sw_even e).symm)
  | false => rfl
def stR : D natI (.fn2 .ind .ind) := ⟨fun x y => FV.pv (stp x y), fun _ _ _ _ _ h k _ _ =>
  ⟨fun l n => h fun e => k fun e' => l fun l => n (e ▸ e' ▸ l), fun l n => h fun e => k fun e' => l fun l => n (e.symm ▸ e'.symm ▸ l)⟩⟩
theorem suO_stR : SuO _ stR := ⟨0, fun p q _ _ => eqD2.mpr fun x y _ _ =>
  ⟨fun l n => l fun l => n (by have h := stp_sw p q _ _ l; exact (sw_inv (od p) (od q) x) ▸ (sw_inv (od p) (od q) y) ▸ h),
   fun l n => l fun l => n (stp_sw p q x y l)⟩⟩
theorem ident_oF {x y : Tm (Val (oF N)) .ind} : (eval (ident x y)).val () ↔ EqD (eval x) (eval y) () :=
  ⟨fun h => FV.imp_elim (h ⟨eqTo (eval x), fun _ => suO_eqTo _ _ (suO_ind _)⟩) (unitConds.refl ()) (EqD.refl (eval x) ()),
   fun h φ => FV.imp_intro fun t ht => ((EqD.refl φ.1 ()).app1 h t ht).mp⟩
theorem even_add2 {x : Nat} (h : even x = true) : even (x + 2) = true := by show (!(!(even x))) = true; rw [h]; rfl
theorem stp_inj {x y z : Nat} (h : stp x z) (k : stp y z) : x = y := by
  have h : z = cond (even x) (x + 2) x := h
  have k : z = cond (even y) (y + 2) y := k
  have ne {p : Prop} (h : false = true) : p := nomatch h
  match e : even x, e' : even y with
  | true, true => rw [e] at h; rw [e'] at k; exact Nat.succ.inj (Nat.succ.inj (h.symm.trans k))
  | true, false => rw [e] at h; rw [e'] at k; exact ne (e'.symm.trans ((congrArg even (k.symm.trans h)).trans (even_add2 e)))
  | false, true => rw [e] at h; rw [e'] at k; exact ne (e.symm.trans ((congrArg even (h.symm.trans k)).trans (even_add2 e')))
  | false, false => rw [e] at h; rw [e'] at k; exact h.symm.trans k
theorem stp_zero (y : Nat) (h : stp y 0) : False := by
  have h : 0 = cond (even y) (y + 2) y := h
  cases e : even y with
  | true => rw [e] at h; exact nomatch h
  | false => rw [e] at h; exact nomatch (congrArg even h).trans e
theorem infRel_oF : (eval (F := oF N) infRel).Valid := fun _ => by
  let R : Val (oF N) (.fn2 .ind .ind) 0 := ⟨stR, fun _ => suO_stR⟩
  refine some_intro (f := fun R : Val (oF N) (.fn2 .ind .ind) 0 => eval (and (and (oneMany (.var 0 R)) (manyOne (.var 0 R)))
    (and (allI fun x => exInd fun y => .app2 (.var 0 R) x y) (exInd fun x => allI fun y => .neg (.app2 (.var 0 R) y x))))) R
      (and_val.mpr ⟨and_val.mpr ⟨fun x y z => FV.imp_intro fun _ _ h => ident_oF.mpr fun n => (and_val.mp h).1 fun a =>
        (and_val.mp h).2 fun b => n (stp_inj a b), fun x y z => FV.imp_intro fun _ _ h => ident_oF.mpr fun n => (and_val.mp h).1 fun a =>
        (and_val.mp h).2 fun b => n ((show y.1 = _ from a).trans (show z.1 = _ from b).symm)⟩, and_val.mpr ⟨fun x => ?_, ?_⟩⟩)
  · exact some_intro (f := fun y : Val (oF N) .ind () => eval (.app2 (.var 0 R) (.var () x) (.var () y)))
      ⟨stpF x.1, fun _ => suO_ind _⟩ (show ¬ ¬ stp x.1 (stpF x.1) from fun n => n rfl)
  · exact some_intro (f := fun x : Val (oF N) .ind () => eval (allI fun y => .neg (.app2 (.var 0 R) y (.var () x))))
      ⟨(0 : Nat), fun _ => suO_ind _⟩ fun y _ _ h => h fun h => stp_zero y.1 h
/-- "Some number is above every member of α." -/
def finO : D natI (.fn1 (.fn1 .ind)) :=
    ⟨fun α => FV.pv (∃ m : Nat, ∀ z : Nat, m ≤ z → ¬ (fun1 α z).val ()), fun _ _ _ (h : EqD _ _ _) _ _ =>
  have k {α β : D natI (.fn1 .ind)} (h : EqD α β ()) : (∃ m : Nat, ∀ z : Nat, m ≤ z → ¬ (fun1 α z).val ()) →
      ∃ m : Nat, ∀ z : Nat, m ≤ z → ¬ (fun1 β z).val () := fun ⟨m, l⟩ => ⟨m, fun z hz b => l z hz ((eqD1.mp h z () trivial).mpr b)⟩
  ⟨fun l n => l fun l => n (k h l), fun l n => l fun l => n (k h.symm l)⟩⟩
theorem suO_finO : SuO _ finO := ⟨0, fun p q _ _ => eqD1.mpr fun α _ _ => by
  have k (β : D natI (.fn1 .ind)) : (∃ m : Nat, ∀ z : Nat, m ≤ z → ¬ (fun1 β z).val ()) →
      ∃ m : Nat, ∀ z : Nat, m ≤ z → ¬ (fun1 (ac (od p) (od q) β) z).val () := fun ⟨m, l⟩ => ⟨od p + (od q + (m + 1)), fun z hz b => by
    have ⟨h1, h2, h3⟩ := above3 hz
    have e : sw (od p) (od q) z = z := sw_ne h1 h2
    exact l z h3 (e ▸ b)⟩
  have k' (β : D natI (.fn1 .ind)) : (∃ m : Nat, ∀ z : Nat, m ≤ z → ¬ (fun1 (ac (od p) (od q) β) z).val ()) →
      ∃ m : Nat, ∀ z : Nat, m ≤ z → ¬ (fun1 β z).val () := fun h =>
    have ⟨m, l⟩ := k _ h
    ⟨m, fun z hz b => l z hz ((eqD1.mp (ac_inv (od p) (od q) β ()) z () trivial).mpr b)⟩
  exact ⟨fun l n => l fun l => n (k' α l), fun l n => l fun l => n (k α l)⟩⟩
theorem uni_oF (z : Nat) : (fun1 (eval (uni (V := Val (oF N)))) z).val () :=
  (sign1 (F := oF N) (φ := fun v : TEnv (Val (oF N)) [.ind] => ident v.1 v.1) (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z)) ()
    (.var () ⟨z, fun _ => suO_ind z⟩) ()).mpr (ident_oF.mpr (EqD.refl (J := natI) (a := .ind) z ()))
theorem nul_oF (z : Nat) : ¬ (fun1 (eval (nul (V := Val (oF N)))) z).val () := fun h =>
  (sign1 (F := oF N) (φ := fun v : TEnv (Val (oF N)) [.ind] => .neg (ident v.1 v.1))
      (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z)).neg ()
    (.var () ⟨z, fun _ => suO_ind z⟩) ()).mp h () trivial (ident_oF.mpr (EqD.refl (J := natI) (a := .ind) z ()))
theorem adj_oF {η : Tm (Val (oF N)) (.fn1 .ind)} {y : Val (oF N) .ind ()} {z : Nat} (h : (fun1 (eval (adj η (.var () y))) z).val ())
    (h1 : ¬ (fun1 (eval η) z).val ()) (h2 : z ≠ y.1) : False :=
  (sign1 (F := oF N) (φ := fun v : TEnv (Val (oF N)) [.ind, .fn1 .ind, .ind] => .or (.app1 v.2.1 v.1) (ident v.1 v.2.2.1))
    ((Wr.app1 .v1 .v0).or (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .s (.s .z)))) (η, .var () y, ())
      (.var () ⟨z, fun _ => suO_ind z⟩) ()).mp h () trivial ⟨fun _ _ k => h1 k, fun _ _ k => ident_oF.mp k fun e => h2 e⟩
theorem infCls_oF (j p : Nat) : (eval (F := oF N) (infCls j p)).Valid := fun _ _ _ h => by
  let μ : Val (oF N) (.fn1 (.fn1 .ind)) j := ⟨finO, fun _ => suO_finO⟩
  have hb : (eval (Her p (.var j μ))).val () := and_val.mpr ⟨fun n => n ⟨0, fun z _ => nul_oF z⟩, fun η y => FV.imp_intro fun _ _ k n =>
    k fun ⟨m, l⟩ =>
      let y0 : Nat := y.1
      n ⟨m + (y0 + 1), fun z hz b => adj_oF (η := .var p η) (y := y) b (l z (Nat.le_trans (Nat.le_add_right _ _) hz))
        (Nat.ne_of_gt (Nat.le_trans (Nat.le_add_left (y0 + 1) m) hz))⟩⟩
  exact FV.imp_elim (h μ) (unitConds.refl ()) hb fun ⟨m, l⟩ => l m (Nat.le_refl m) (uni_oF m)
end
/-- The numbers 2p + 1 with p even: not a value of low order. -/
def fours : D natI (.fn1 .ind) := ⟨fun x => FV.pv (∃ p, x = od p ∧ even p = true), fun _ _ _ h _ _ =>
  ⟨fun k n => h fun e => k fun k => n (e ▸ k), fun k n => h fun e => k fun k => n (e ▸ k)⟩⟩
theorem not_suO_fours : ¬ SuO (.fn1 .ind) fours := fun ⟨m, h⟩ =>
  have ⟨p, q, hp, hq, ep, eq⟩ := parity m
  (eqD1.mp (h p q hp hq) (od p) () trivial).mpr (fun n => n ⟨p, rfl, ep⟩) fun ⟨r, k, er⟩ =>
    have e : od q = od r := (sw_1 (od p) (od q)).symm.trans k
    nomatch eq.symm.trans ((congrArg even (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 1) (Nat.succ.inj e) : q = r)).trans er)
def suOF : D natI (.fn1 (.fn1 .ind)) := ⟨fun α => FV.pv (SuO (.fn1 .ind) α), fun _ _ _ (h : EqD _ _ _) _ _ =>
  have k {α β : D natI (.fn1 .ind)} (h : EqD α β ()) : SuO _ α → SuO _ β := fun ⟨m, k⟩ =>
    ⟨m, fun p q hp hq => ((ac_eq h.symm).trans (k p q hp hq)).trans h⟩
  ⟨fun l n => l fun l => n (k h l), fun l n => l fun l => n (k h.symm l)⟩⟩
theorem suO_suOF : SuO _ suOF := ⟨0, fun p q _ _ => eqD1.mpr fun α _ _ => ⟨fun l n => l fun l => n (by
    have ⟨m, k⟩ := suO_ac p q l
    exact ⟨m, fun r s hr hs => ((ac_eq (ac_inv _ _ α ()).symm).trans (k r s hr hs)).trans (ac_inv _ _ α ())⟩), fun l n => l fun l => n
      (suO_ac p q l)⟩⟩
/-- With the axiom of infinity `(α) . fα . ⊃ . fβ` is not a theorem of the larger system for β of higher order than α, whatever apparent
    variables are allowed in comprehension; nor is ✱12·1, for m = 0, or its like for m > 0. -/
theorem largerInf_not_infA (s : Nat) {m n : Nat} (h : m < n) : ¬ Provable (WithInf (Sys s fun _ => True)) fun _ => infA m n :=
  not_provable (F := oF (m + 1)) (oF_closed 1) (fun | .sys h => oF_true h | .rel => infRel_oF | .cls j p => infCls_oF j p) fun H =>
    FV.imp_elim (H () ⟨suOF, fun _ => suO_suOF⟩ (hiV h fours)) (unitConds.refl ()) (fun α n => n (α.2 (Nat.le_refl _))) not_suO_fours
theorem largerInf_not_red (s : Nat) {m n : Nat} (h : m < n) : ¬ Provable (WithInf (Sys s fun _ => True)) fun _ => red m n := fun H =>
  largerInf_not_infA s h fun V hV => infA_of_red trivial (H V hV)

/-! ## The smaller system: what is used besides -/
set_option genInjectivity false in
/-- Functions with the same values are equal; and for every g : α → Bool `pick` gives a place where g is false, if there is one. -/
structure Choices where
  ext : ∀ {α β : Type} {f g : α → β}, (∀ x, f x = g x) → f = g
  pick : {α : Type} → α → (α → Bool) → α
  pick_all : ∀ {α : Type} (d : α) (g : α → Bool), g (pick d g) = true → ∀ x, g x = true
/-- The numbers, all functions of them to the two truth values, all functions of these, and so on. -/
@[reducible] def FT : STy → Type
  | .ind => Nat
  | .fn1 a => FT a → Bool
  | .fn2 a b => FT a → FT b → Bool
def dflt : (a : STy) → FT a
  | .ind => (0 : Nat)
  | .fn1 _ => fun _ => false
  | .fn2 _ _ => fun _ _ => false
section
variable (S : Choices)
/-- "For all values", computed. -/
def allB {a : STy} (g : FT a → Bool) : Bool := g (S.pick (dflt a) g)
theorem allB_iff {a : STy} {g : FT a → Bool} : allB S g = true ↔ ∀ x, g x = true := ⟨S.pick_all _ g, fun h => h _⟩
/-- A place where two functions differ, if there is one, and equality, computed. -/
def dif1 {a : STy} (f h : FT (.fn1 a)) : FT a := S.pick (dflt a) fun x => Shp.beq .bool (f x) (h x)
def dif2 {a b : STy} (f h : FT (.fn2 a b)) : FT a × FT b := S.pick (dflt a, dflt b) fun z => Shp.beq .bool (f z.1 z.2) (h z.1 z.2)
def eqB : {a : STy} → FT a → FT a → Bool
  | .ind, x, y => Nat.beq x y
  | .fn1 _, f, h => Shp.beq .bool (f (dif1 S f h)) (h (dif1 S f h))
  | .fn2 _ _, f, h => Shp.beq .bool (f (dif2 S f h).1 (dif2 S f h).2) (h (dif2 S f h).1 (dif2 S f h).2)
theorem eqB_refl : {a : STy} → (x : FT a) → eqB S x x = true
  | .ind, x => beq_self x
  | .fn1 _, _ => Shp.beq_refl .bool _
  | .fn2 _ _, _ => Shp.beq_refl .bool _
theorem of_eqB : {a : STy} → {x y : FT a} → eqB S x y = true → x = y
  | .ind, _, _, h => Nat.eq_of_beq_eq_true h
  | .fn1 a, f, h, e => S.ext fun x => Shp.eq_of_beq .bool (S.pick_all (dflt a) (fun x => Shp.beq .bool (f x) (h x)) e x)
  | .fn2 a b, f, h, e => S.ext fun x => S.ext fun y =>
      Shp.eq_of_beq .bool (S.pick_all (dflt a, dflt b) (fun z => Shp.beq .bool (f z.1 z.2) (h z.1 z.2)) e (x, y))
end

/-! ## The frame -/
abbrev Sq (a : STy) : Type := Nat → FT a
/-- An individual is a sequence of numbers. -/
def nI : Inds infConds where
  I := Nat → Nat
  pt _ := 0
  eq x y := lift fun n => Nat.beq (x n) (y n)
  refl x c := lift_valid (fun n => beq_self (x n)) c
  symm h := lift_mono (fun _ e => (Nat.eq_of_beq_eq_true e) ▸ beq_self _) h
  trans h k := lift_mono (fun _ e => (Nat.eq_of_beq_eq_true (and_right e)) ▸ and_left e) ((lift_and _ _ _).mp ⟨h, k⟩)
/-- The value d has the inner part s, a function at each place of the sequences. -/
def Lw : (a : STy) → D nI a → Sq a → Prop
  | .ind, d, s => ∀ n, d n = s n
  | .fn1 a, f, s => ∀ x t, Lw a x t → FV.Eqv (fun1 f x) (lift fun n => s n (t n))
  | .fn2 a b, f, s => ∀ x t y u, Lw a x t → Lw b y u → FV.Eqv (fun2 f x y) (lift fun n => s n (t n) (u n))
def nF (N : Nat) : Frame nI := ⟨N, fun a d => ∃ s, Lw a d s, fun d => ⟨d, fun _ => rfl⟩⟩
/-- The function with the inner part s that holds of nothing but what is equal to a value with an inner part. -/
def can {a : STy} (s : Sq (.fn1 a)) : D nI (.fn1 a) :=
  ⟨fun x => some' fun p : { p : D nI a × Sq a // Lw a p.1 p.2 } => ((dom nI a).eq x p.1.1).and (lift fun n => s n (p.1.2 n)),
    fun _ _ _ (h : EqD _ _ _) _ hc =>
      ⟨fun k => some_elim k fun p _ hr hp => some_intro p ⟨((h.mono hc).mono hr).symm.trans hp.1, hp.2⟩,
       fun k => some_elim k fun p _ hr hp => some_intro p ⟨((h.mono hc).mono hr).trans hp.1, hp.2⟩⟩⟩
section
variable (S : Choices)
include S
theorem lw_both : (a : STy) → (∀ s : Sq a, ∃ d, Lw a d s) ∧
    ∀ {x y : D nI a} {s t : Sq a} {c : InfSet}, Lw a x s → Lw a y t → EqD x y c → (lift fun n => eqB S (s n) (t n)).val c
  | .ind => ⟨fun s => ⟨s, fun _ => rfl⟩, fun hx hy h => lift_mono (fun n e => hx n ▸ hy n ▸ e) h⟩
  | .fn1 a =>
    have ⟨sa, ea⟩ := lw_both a
    ⟨fun s => ⟨can s, fun x t hx c => ⟨fun k => some_elim k fun p r _ hp => lift_mono (fun _ e => (of_eqB S (and_right e)) ▸ and_left e)
          ((lift_and _ _ r).mp ⟨hp.2, ea hx p.2 hp.1⟩),
        fun k => some_intro (f := fun p : { p : D nI a × Sq a // Lw a p.1 p.2 } => ((dom nI a).eq x p.1.1).and _) ⟨(x, t), hx⟩
          ⟨EqD.refl x c, k⟩⟩⟩,
    fun {_ _ s t c} hf hh k =>
      have ⟨d, hd⟩ := sa fun n => dif1 S (s n) (t n)
      (lift_same _ _ c).mp (((hf d _ hd).at.symm.trans (eqD1.mp k d)).trans (hh d _ hd).at)⟩
  | .fn2 a b =>
    have ⟨sa, ea⟩ := lw_both a
    have ⟨sb, eb⟩ := lw_both b
    ⟨fun s => ⟨⟨fun x y => some' fun p : { p : (D nI a × Sq a) × (D nI b × Sq b) // Lw a p.1.1 p.1.2 ∧ Lw b p.2.1 p.2.2 } =>
          (((dom nI a).eq x p.1.1.1).and ((dom nI b).eq y p.1.2.1)).and (lift fun n => s n (p.1.1.2 n) (p.1.2.2 n)),
        fun x x' y y' c (h : EqD x x' c) (h' : EqD y y' c) _ hc =>
          ⟨fun k => some_elim k fun p _ hr hp => some_intro p
              ⟨⟨((h.mono hc).mono hr).symm.trans hp.1.1, ((h'.mono hc).mono hr).symm.trans hp.1.2⟩, hp.2⟩,
          fun k => some_elim k fun p _ hr hp => some_intro p
              ⟨⟨((h.mono hc).mono hr).trans hp.1.1, ((h'.mono hc).mono hr).trans hp.1.2⟩, hp.2⟩⟩⟩,
      fun x t y u hx hy c => ⟨fun k => some_elim k fun p r _ hp =>
          lift_mono (fun _ e => (of_eqB S (and_right (and_left e))) ▸ (of_eqB S (and_right e)) ▸ and_left (and_left e))
            ((lift_and _ _ r).mp ⟨(lift_and _ _ r).mp ⟨hp.2, ea hx p.2.1 hp.1.1⟩, eb hy p.2.2 hp.1.2⟩),
        fun k => some_intro (f := fun p : { p : (D nI a × Sq a) × (D nI b × Sq b) // Lw a p.1.1 p.1.2 ∧ Lw b p.2.1 p.2.2 } =>
            (((dom nI a).eq x p.1.1.1).and ((dom nI b).eq y p.1.2.1)).and _) ⟨((x, t), (y, u)), hx, hy⟩
              ⟨⟨EqD.refl x c, EqD.refl y c⟩, k⟩⟩⟩,
    fun {_ _ s t c} hf hh k =>
      have ⟨d, hd⟩ := sa fun n => (dif2 S (s n) (t n)).1
      have ⟨d', hd'⟩ := sb fun n => (dif2 S (s n) (t n)).2
      (lift_same _ _ c).mp (((hf d _ d' _ hd hd').at.symm.trans (eqD2.mp k d d')).trans (hh d _ d' _ hd hd').at)⟩
theorem lw_surj {a : STy} (s : Sq a) : ∃ d, Lw a d s := (lw_both S a).1 s
theorem can_low {a : STy} (s : Sq (.fn1 a)) : Lw (.fn1 a) (can s) s := fun x t hx c =>
  ⟨fun k => some_elim k fun p r _ hp => lift_mono (fun _ e => (of_eqB S (and_right e)) ▸ and_left e)
      ((lift_and _ _ r).mp ⟨hp.2, (lw_both S a).2 hx p.2 hp.1⟩),
    fun k => some_intro (f := fun p : { p : D nI a × Sq a // Lw a p.1 p.2 } => ((dom nI a).eq x p.1.1).and _) ⟨(x, t), hx⟩
        ⟨EqD.refl x c, k⟩⟩
end

/-! ## Expressions in variables of low order, place by place -/
section
variable {N : Nat}
@[reducible] def FE : List STy → Type
  | [] => Unit
  | a :: Γ => FT a × FE Γ
@[reducible] def FS : Kd → Type
  | .fm => Bool
  | .tm a => FT a
@[reducible] def fget : {Γ : List STy} → {a : STy} → Plc Γ a → FE Γ → FT a
  | _, _, .z, e => e.1
  | _, _, .s i, e => fget i e.2
@[reducible] def LwS : {κ : Kd} → Sem nI κ → (Nat → FS κ) → Prop
  | .fm, p, b => FV.Eqv p (lift b)
  | .tm a, d, s => Lw a d s
@[reducible] def RelN : {Γ : List STy} → TEnv (Val (nF N)) Γ → (Nat → FE Γ) → Prop
  | [], _, _ => True
  | a :: _, v, e => Lw a (eval v.1) (fun n => (e n).1) ∧ RelN v.2 fun n => (e n).2
theorem plc_relN : {Γ : List STy} → {a : STy} → (i : Plc Γ a) → {v : TEnv (Val (nF N)) Γ} → {e : Nat → FE Γ} → RelN v e →
    Lw a (eval (i.get v)) fun n => fget i (e n)
  | _, _, .z, _, _, h => h.1
  | _, _, .s i, _, _, h => plc_relN i h.2
theorem relN_of : {Γ : List STy} → (v : Env (Val (nF N)) Γ) → v.le N → ∃ e, RelN v.tm e
  | [], _, _ => ⟨fun _ => (), trivial⟩
  | _ :: _, v, h =>
    have ⟨s, hs⟩ := v.1.v.2 h.1
    have ⟨e, he⟩ := relN_of v.2 h.2
    ⟨fun n => (s n, e n), hs, he⟩
theorem eqTo_lw (d : D nI .ind) : (nF N).Lo (.fn1 .ind) (eqTo d) := ⟨fun n z => Nat.beq (d n) z, fun _ _ hz =>
  lift_congr fun n => congrArg (Nat.beq (d n)) (hz n)⟩
variable (S : Choices)
include S
/-- If a statement fails for some value at each of infinitely many places, pick such a value at each. -/
theorem all_stepN {a : STy} {o : Ord a} (ho : lev o ≤ N) {f : Val (nF N) a o → FV infConds} {b : Nat → FT a → Bool}
    (h : ∀ x s, Lw a x.1 s → FV.Eqv (f x) (lift fun n => b n (s n))) : FV.Eqv (FV.all f) (lift fun n => allB S (b n)) := fun c =>
  ⟨fun k => have ⟨d, hd⟩ := lw_surj S fun n => S.pick (dflt a) (b n)
      (h ⟨d, fun _ => ⟨_, hd⟩⟩ _ hd c).mp (k _),
   fun k x => have ⟨s, hs⟩ := x.2 ho; (h x s hs c).mpr (lift_mono (fun _ e => (allB_iff S).mp e _) k)⟩
theorem trN {M : Nat} (hM : M ≤ N + 1) {Γ : List STy} {κ : Kd} {φ : TEnv (Val (nF N)) Γ → Ex (Val (nF N)) κ} (h : Wr M φ) :
    ∃ b : FE Γ → FS κ, ∀ v e, RelN v e → LwS (eval (φ v)) fun n => b (e n) := by
  induction h with
  | plc i => exact ⟨fun e => fget i e, fun _ _ r => plc_relN i r⟩
  | abs1 h ih =>
    exact have ⟨b, l⟩ := ih
      ⟨fun e z => b (z, e), fun v e r x t hx => (hull1_eqv (resp1 h v) x).trans (l (.var _ (anyV _ x).v, v) (fun n => (t n, e n))
        ⟨(show Lw _ (anyV (nF N) x).v.1 t from (anyV_d (F := nF N) x).symm ▸ hx), r⟩)⟩
  | abs2 h ih =>
    exact have ⟨b, l⟩ := ih
      ⟨fun e z w => b (z, w, e), fun v e r x t y u hx hy => (hull2_eqv (resp2 h v) x y).trans
        (l (.var _ (anyV _ x).v, .var _ (anyV _ y).v, v) (fun n => (t n, u n, e n))
        ⟨(show Lw _ (anyV (nF N) x).v.1 t from (anyV_d (F := nF N) x).symm ▸ hx),
         (show Lw _ (anyV (nF N) y).v.1 u from (anyV_d (F := nF N) y).symm ▸ hy), r⟩)⟩
  | app1 _ _ ih1 ih2 =>
    exact have ⟨f, l⟩ := ih1; have ⟨x, m⟩ := ih2
      ⟨fun e => (f e) (x e), fun v e r => l v e r _ _ (m v e r)⟩
  | app2 _ _ _ ih1 ih2 ih3 =>
    exact have ⟨f, l⟩ := ih1; have ⟨x, m⟩ := ih2; have ⟨y, k⟩ := ih3
      ⟨fun e => (f e) (x e) (y e), fun v e r => l v e r _ _ _ _ (m v e r) (k v e r)⟩
  | neg _ ih => exact have ⟨b, l⟩ := ih; ⟨fun e => !(b e), fun v e r => (l v e r).neg.trans (lift_neg _)⟩
  | or _ _ ih1 ih2 =>
    exact have ⟨b, l⟩ := ih1; have ⟨c, m⟩ := ih2
      ⟨fun e => b e || c e, fun v e r => ((l v e r).or (m v e r)).trans (lift_or _ _)⟩
  | all o ho _ ih =>
    exact have ⟨b, l⟩ := ih
      ⟨fun e => allB S fun z => b (z, e), fun v e r => all_stepN S (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ho hM)) fun x s hx =>
        l (.var o x, v) (fun n => (s n, e n)) ⟨hx, r⟩⟩
theorem nF_closed : (nF N).Closed 1 := fun h hM v hv =>
  have ⟨_, l⟩ := trN S hM h
  have ⟨e, he⟩ := relN_of v hv
  ⟨_, l v.tm e he⟩
theorem nF_blind : (nF N).Blind where
  one hψ hM f g := fun ⟨s, hs⟩ ⟨s', hs'⟩ w hw c h =>
    have ⟨_, m⟩ := trN S hM hψ
    have ⟨e, he⟩ := relN_of w hw
    have ⟨d, hd⟩ := lw_surj S fun n => dif1 S (s n) (s' n)
    have q : (lift fun n => eqB S (s n) (s' n)).val c :=
      (lift_same _ _ c).mp (((hs d _ hd).at.symm.trans (h d ⟨_, hd⟩)).trans (hs' d _ hd).at)
    ((m (f, w.tm) (fun n => (s n, e n)) ⟨hs, he⟩).at.trans (lift_eq (lift_mono (fun _ k => (of_eqB S k) ▸ Shp.beq_refl .bool _) q))).trans
      (m (g, w.tm) (fun n => (s' n, e n)) ⟨hs', he⟩).symm.at
  two hψ hM f g := fun ⟨s, hs⟩ ⟨s', hs'⟩ w hw c h =>
    have ⟨_, m⟩ := trN S hM hψ
    have ⟨e, he⟩ := relN_of w hw
    have ⟨d, hd⟩ := lw_surj S fun n => (dif2 S (s n) (s' n)).1
    have ⟨d', hd'⟩ := lw_surj S fun n => (dif2 S (s n) (s' n)).2
    have q : (lift fun n => eqB S (s n) (s' n)).val c :=
      (lift_same _ _ c).mp (((hs d _ d' _ hd hd').at.symm.trans (h d d' ⟨_, hd⟩ ⟨_, hd'⟩)).trans (hs' d _ d' _ hd hd').at)
    ((m (f, w.tm) (fun n => (s n, e n)) ⟨hs, he⟩).at.trans (lift_eq (lift_mono (fun _ k => (of_eqB S k) ▸ Shp.beq_refl .bool _) q))).trans
      (m (g, w.tm) (fun n => (s' n, e n)) ⟨hs', he⟩).symm.at
theorem wideInd_numbers {p : BF (Val (nF N))} : wideInd p → (eval p).Valid := wideInd_true (nF_closed S) eqTo_lw (nF_blind S)
end

/-! ## "Next", the first place and the last -/
section
variable {N : Nat}
abbrev sucS : Sq (.fn2 .ind .ind) := fun _ x y => Nat.beq y (x + 1)
abbrev n0 : Val (nF N) .ind () := ⟨fun _ => (0 : Nat), fun _ => (nF N).ind _⟩
abbrev n1 : Val (nF N) .ind () := ⟨fun n => n + 1, fun _ => (nF N).ind _⟩
theorem ident_nF {x y : Tm (Val (nF N)) .ind} {c : InfSet} : (eval (ident x y)).val c ↔ EqD (eval x) (eval y) c :=
  ⟨fun h => FV.imp_elim (h ⟨eqTo (eval x), fun _ => eqTo_lw _⟩) (infConds.refl c) (EqD.refl (eval x) c),
   fun h φ => FV.imp_intro fun t ht => ((EqD.refl φ.1 c).app1 h t ht).mp⟩
/-- "Some one number bounds z at nearly all places." -/
def bnds (x : D nI .ind) : FV infConds := (FV.all fun m : Nat => (lift fun n => Nat.ble (x n) m).neg).neg
theorem bnds_resp : Resp1 (J := nI) (a := .ind) bnds := by
  have h {x x' : D nI .ind} {s : InfSet} (h : EqD x x' s) (k : (bnds x).val s) : (bnds x').val s := fun t ht hw =>
    k t ht fun m q hq hz => hw m q hq (lift_mono (fun n e => (Nat.eq_of_beq_eq_true (and_right e)) ▸ and_left e)
      ((lift_and _ _ q).mp ⟨hz, h.mono (infConds.trans ht hq)⟩))
  exact fun {x x' s} e t ht => ⟨h (e.mono ht), h (e.mono ht).symm⟩
theorem bnds_first : (bnds (n0 (N := N)).1).Valid := fun _ t _ k => k 0 t (infConds.refl t) (lift_true fun _ _ => rfl)
theorem bnds_step {z w : D nI .ind} {s : InfSet} (h : (bnds z).val s) (k : (lift fun n => Nat.beq (w n) (z n + 1)).val s) :
    (bnds w).val s :=
  fun t ht hw => h t ht fun m q hq hz => hw (m + 1) q hq (lift_mono (fun n e => by
      have e1 : w n = z n + 1 := Nat.eq_of_beq_eq_true (and_right e)
      exact Nat.ble_eq_true_of_le (e1 ▸ Nat.succ_le_succ (Nat.le_of_ble_eq_true (and_left e))))
    ((lift_and _ _ q).mp ⟨hz, (lift _).mono (infConds.trans ht hq) k⟩))
theorem bnds_last {s : InfSet} (h : (bnds (n1 (N := N)).1).val s) : False :=
  h s (infConds.refl s) fun m t _ k => k (above t m) (fun _ h => h.1) fun n hn =>
    match e : Nat.ble (n + 1) m with
    | false => e
    | true => (Nat.not_succ_le_self n (Nat.le_trans (Nat.le_of_ble_eq_true e) hn.2)).elim
variable {d : D nI (.fn2 .ind .ind)} (hd : Lw (.fn2 .ind .ind) d sucS)
include hd
theorem suc_iff (z w : D nI .ind) : FV.Eqv (fun2 d z w) (lift fun n => Nat.beq (w n) (z n + 1)) := hd z z w w (fun _ => rfl) (fun _ => rfl)
abbrev sucV (r : Nat) : Tm (Val (nF N)) (.fn2 .ind .ind) := .var r ⟨d, fun _ => ⟨sucS, hd⟩⟩
theorem suc_oneOne {r : Nat} : (eval (and (oneMany (sucV (N := N) hd r)) (manyOne (sucV hd r)))).Valid := fun _ => and_val.mpr
  ⟨fun x y z => FV.imp_intro fun t _ h => have ⟨h, k⟩ := and_val.mp h
      ident_nF.mpr (lift_mono (fun _ e => beq_of (Nat.succ.inj ((Nat.eq_of_beq_eq_true (and_left e)).symm.trans
        (Nat.eq_of_beq_eq_true (and_right e))))) ((lift_and _ _ t).mp ⟨(suc_iff hd x.1 z.1 t).mp h, (suc_iff hd y.1 z.1 t).mp k⟩)),
   fun x y z => FV.imp_intro fun t _ h => have ⟨h, k⟩ := and_val.mp h
      ident_nF.mpr (lift_mono (fun _ e => beq_of ((Nat.eq_of_beq_eq_true (and_left e)).trans
        (Nat.eq_of_beq_eq_true (and_right e)).symm)) ((lift_and _ _ t).mp ⟨(suc_iff hd x.1 y.1 t).mp h, (suc_iff hd x.1 z.1 t).mp k⟩))⟩
theorem reachedN {k r : Nat} (hk : k + 1 ≤ N) : (eval (anc k (sucV (N := N) hd r) (.var () n0) (.var () n1))).Valid := fun c => and_val.mpr
  ⟨some_intro (f := fun u : Val (nF N) .ind () => eval
    (.or (.app2 (sucV hd r) (.var () n0) (.var () u)) (.app2 (sucV hd r) (.var () u) (.var () n0))))
      ⟨fun _ => (1 : Nat), fun _ => (nF N).ind _⟩ (or_left ((suc_iff hd _ _ c).mpr (lift_valid (fun _ => rfl) c))),
   fun μ => FV.imp_intro fun t _ h => by
    have ⟨hc, h0⟩ := and_val.mp h
    have ⟨s, hs⟩ := μ.2 hk
    refine (hs n1.1 _ (fun _ => rfl) t).mpr (chain_ind (g := fun n i => s n i) (m := fun n => n) ((hs n0.1 _ (fun _ => rfl) t).mp h0)
      fun i _ q hq hz => ?_)
    let z : Val (nF N) .ind () := ⟨i, fun _ => (nF N).ind _⟩
    let w : Val (nF N) .ind () := ⟨fun n => i n + 1, fun _ => (nF N).ind _⟩
    have h1 : (eval (imp (and (.app1 (.var k μ) (.var () z)) (.app2 (sucV hd r) (.var () z) (.var () w)))
      (.app1 (.var k μ) (.var () w)))).val t := hc z w
    have h2 : (eval (.app2 (sucV hd r) (.var () z) (.var () w))).val q := (suc_iff hd z.1 w.1 q).mpr
        (lift_valid (fun n => beq_self (i n + 1)) q)
    exact (hs w.1 _ (fun _ => rfl) q).mp (FV.imp_elim h1 hq (and_val.mpr ⟨(hs z.1 _ (fun _ => rfl) q).mpr hz, h2⟩))⟩
abbrev bndsV {i : Nat} (h : N ≤ i) : Val (nF N) (.fn1 .ind) i := ⟨⟨bnds, fun _ _ _ e => bnds_resp e⟩, fun k =>
  (Nat.not_succ_le_self _ (Nat.le_trans k h)).elim⟩
theorem here_falseN {i r : Nat} (hi : N ≤ i) {c : InfSet}
    (k : (eval (Here (sucV hd r) (fun z => .app1 (.var i (bndsV hi)) z) (.var () n0) (.var () n1))).val c) : False :=
  bnds_last (N := N) (FV.imp_elim k (infConds.refl c) (and_val.mpr ⟨fun z w => FV.imp_intro fun t _ e => have ⟨e1, e2⟩ := and_val.mp e
    bnds_step (z := z.1) (w := w.1) e1 ((suc_iff hd z.1 w.1 t).mp e2), bnds_first (N := N) c⟩))
end

/-! ## Infinity there, and no order is enough -/
section
variable (S : Choices) {N : Nat}
include S
theorem infRel_nF : (eval (F := nF N) infRel).Valid := fun c => by
  have ⟨d, hd⟩ := lw_surj S (a := .fn2 .ind .ind) sucS
  refine some_intro (f := fun R : Val (nF N) (.fn2 .ind .ind) 0 => eval (and (and (oneMany (.var 0 R)) (manyOne (.var 0 R)))
    (and (allI fun x => exInd fun y => .app2 (.var 0 R) x y) (exInd fun x => allI fun y => .neg (.app2 (.var 0 R) y x)))))
      ⟨d, fun _ => ⟨sucS, hd⟩⟩ (and_val.mpr ⟨suc_oneOne hd (r := 0) c, and_val.mpr ⟨fun x => ?_, ?_⟩⟩)
  · exact some_intro (f := fun y : Val (nF N) .ind () => eval (.app2 (sucV hd 0) (.var () x) (.var () y)))
      ⟨fun n => (x.1 n : Nat) + 1, fun _ => (nF N).ind _⟩ ((suc_iff hd x.1 (fun n => (x.1 n : Nat) + 1) c).mpr
        (lift_valid (fun n => beq_self ((x.1 n : Nat) + 1)) c))
  · exact some_intro (f := fun x : Val (nF N) .ind () => eval (allI fun y => .neg (.app2 (sucV hd 0) y (.var () x)))) n0
      fun y t ht h => ((suc_iff hd y.1 (n0 (N := N)).1 t).mp h) t (infConds.refl t) fun n _ => rfl
/-- "No member of α is m or above", and "some number is above every member of α", computed. -/
def noneB (α : FT (.fn1 .ind)) (m : Nat) : Bool := allB S (a := .ind) fun z => !(Nat.ble m z) || !(α z)
def finB (α : FT (.fn1 .ind)) : Bool := !(allB S (a := .ind) fun m => !(noneB S α m))
theorem noneB_iff {α : FT (.fn1 .ind)} {m : Nat} : noneB S α m = true ↔ ∀ z : Nat, m ≤ z → α z = false :=
  (allB_iff S).trans ⟨fun h z hz => by
    have h : (!(Nat.ble m z) || !(α z)) = true := h z
    rw [Nat.ble_eq_true_of_le hz] at h
    cases e : α z with
    | false => rfl
    | true => rw [e] at h; exact (nomatch h), fun h z => by
    show (!(Nat.ble m z) || !(α z)) = true
    cases e : Nat.ble m z with
    | false => rfl
    | true => rw [h z (Nat.le_of_ble_eq_true e)]; rfl⟩
theorem finB_iff {α : FT (.fn1 .ind)} : finB S α = true ↔ ∃ m : Nat, ∀ z : Nat, m ≤ z → α z = false := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ => ?_⟩
  · -- the number picked is one
    let m : Nat := S.pick (dflt .ind) fun m => !(noneB S α m)
    have h : (!(!(noneB S α m))) = true := h
    cases e : noneB S α m with
    | true => exact ⟨m, (noneB_iff S).mp e⟩
    | false => rw [e] at h; exact nomatch h
  · show (!(allB S (a := .ind) fun m => !(noneB S α m))) = true
    cases e : allB S (a := .ind) fun m => !(noneB S α m) with
    | false => rfl
    | true =>
      have k : (!(noneB S α m)) = true := (allB_iff S).mp e m
      rw [(noneB_iff S).mpr h] at k
      exact nomatch k
theorem infCls_nF (j p : Nat) : (eval (F := nF N) (infCls j p)).Valid := fun _ t _ h => by
  let μ : Val (nF N) (.fn1 (.fn1 .ind)) j := ⟨can fun _ => finB S, fun _ => ⟨_, can_low S _⟩⟩
  have hμ : Lw (.fn1 (.fn1 .ind)) μ.1 fun _ => finB S := can_low S _
  have nl : Lw (.fn1 .ind) (eval (nul (V := Val (nF N)))) fun _ _ => false := fun x _ _ =>
    (sign1 (F := nF N) (φ := fun v : TEnv (Val (nF N)) [.ind] => .neg (ident v.1 v.1))
      (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z)).neg () (.var () ⟨x, fun _ => (nF N).ind x⟩)).trans fun c =>
    ⟨fun h => (h c (infConds.refl c) (ident_nF.mpr (EqD.refl _ c))).elim, fun h => (h c (infConds.refl c) fun _ _ => rfl).elim⟩
  have vl : Lw (.fn1 .ind) (eval (uni (V := Val (nF N)))) fun _ _ => true := fun x _ _ =>
    (sign1 (F := nF N) (φ := fun v : TEnv (Val (nF N)) [.ind] => ident v.1 v.1)
      (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .z)) () (.var () ⟨x, fun _ => (nF N).ind x⟩)).trans fun c =>
    ⟨fun _ => lift_valid (fun _ => rfl) c, fun _ => ident_nF.mpr (EqD.refl _ c)⟩
  have hb : (eval (Her p (.var j μ))).val t := and_val.mpr
      ⟨(hμ _ _ nl t).mpr (lift_valid (fun _ => (finB_iff S).mpr ⟨0, fun _ _ => rfl⟩) t),
    fun η y => FV.imp_intro fun u _ k => some_elim (f := fun p : { p : D nI (.fn1 .ind) × Sq (.fn1 .ind) // Lw _ p.1 p.2 } =>
        ((dom nI (.fn1 .ind)).eq η.1 p.1.1).and (lift fun n => finB S (p.1.2 n))) k fun q r _ hq => by
      -- η is equal at r to a value with an inner part that is finite at nearly all places; so is η ∪ ι‘y
      let η' : Val (nF N) (.fn1 .ind) p := ⟨q.1.1, fun _ => ⟨_, q.2⟩⟩
      have hw : Wr (V := Val (nF N)) 2 fun v : TEnv (Val (nF N)) [.fn1 .ind, .ind] => adj v.1 v.2.1 := wr_adj (Nat.lt_succ_self 1) .z
          (.s .z)
      have e1 : EqD (eval (adj (.var p η) (.var () y))) (eval (adj (.var p η') (.var () y))) r :=
        resp hw (c := r) (v := (.var p η, .var () y, ())) (w := (.var p η', .var () y, ())) ⟨hq.1, EqD.refl _ r, trivial⟩
      have l1 : Lw (.fn1 .ind) (eval (adj (.var p η') (.var () y))) fun n z => q.1.2 n z || Nat.beq z (y.1 n) := fun x t' hx =>
        (sign1 (F := nF N) (φ := fun v : TEnv (Val (nF N)) [.ind, .fn1 .ind, .ind] => .or (.app1 v.2.1 v.1) (ident v.1 v.2.2.1))
          ((Wr.app1 .v1 .v0).or (wr_ident (Nat.lt_succ_self 1) (x := .z) (y := .s (.s .z)))) (.var p η', .var () y, ())
            (.var () ⟨x, fun _ => (nF N).ind x⟩)).trans
        ((or_eqv (q.2 x t' hx) (fun _ => ident_nF : FV.Eqv _ (lift fun n => Nat.beq (x n) (y.1 n)))).trans ((lift_or _ _).trans
          (lift_congr fun n => congrArg (q.1.2 n (t' n) || ·) (congrArg (Nat.beq · (y.1 n)) (hx n)))))
      refine ((EqD.refl μ.1 r).app1 e1 r (infConds.refl r)).mpr ((hμ _ _ l1 r).mpr (lift_mono (fun n e => ?_) hq.2))
      have ⟨m, hm⟩ := (finB_iff S).mp e
      let b : Nat := y.1 n
      refine (finB_iff S).mpr ⟨m + (b + 1), fun z hz => ?_⟩
      have h1 : q.1.2 n z = false := hm z (Nat.le_trans (Nat.le_add_right _ _) hz)
      have h2 : Nat.beq z b = false := match e : Nat.beq z b with
        | false => rfl
        | true => (Nat.ne_of_gt (Nat.le_trans (Nat.le_add_left (b + 1) m) hz) (Nat.eq_of_beq_eq_true e)).elim
      show (q.1.2 n z || Nat.beq z b) = false
      rw [h1, h2]; rfl⟩
  exact (hμ _ _ vl t).mp (FV.imp_elim (h μ) (infConds.refl t) hb) t (infConds.refl t) fun _ _ => match e : finB S (fun _ : Nat => true) with
    | false => e
    | true => have ⟨m, l⟩ := (finB_iff S).mp e; nomatch l m (Nat.le_refl m)
/-- With the axiom of infinity in both forms, and what `wideInd` has, ✱90·112 is still not a theorem for one-one relations of the first
    order and properties of higher order than the classes of R∗. -/
theorem inf_not_oneOne {k i : Nat} (h : k < i) : ¬ Provable (WithInf wideInd) fun _ => oneOne k i :=
  not_provable (F := nF (k + 1)) (nF_closed S) (fun | .sys h => wideInd_numbers S h | .rel => infRel_nF S | .cls j p => infCls_nF S j p)
      fun H =>
    have ⟨_, hd⟩ := lw_surj S (a := .fn2 .ind .ind) sucS
    here_falseN hd (r := 0) (c := every) h (FV.imp_elim (FV.imp_elim (H every ⟨_, fun _ => ⟨_, hd⟩⟩) (infConds.refl _)
      (suc_oneOne hd (r := 0) every) n0 n1) (infConds.refl _) (reachedN hd (Nat.le_refl _) every) (bndsV h))
/-- So it is not one for all relations of the first order. -/
theorem inf_not_ind {k i : Nat} (h : k < i) : ¬ Provable (WithInf wideInd) fun _ => p90_112 0 k i := fun H =>
  inf_not_oneOne S h fun V hV => oneOne_of (H V hV)
end
end AppendixB
end PM

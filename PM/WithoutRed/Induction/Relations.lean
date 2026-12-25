import PM.WithoutRed.Induction.Chains
import PM.WithoutRed.Induction.Extensional
import PM.WithoutRed.Induction.Grant
import PM.WithoutRed.Induction.MapWritten
import PM.WithoutRed.Induction.Page55
/-!
  ✱89·29 and ✱89·33 with ✱12·1 and without ✱12·11.

  With ✱12·1 every order of classes reaches the same terms, so ✱89·29 and ✱89·33 are theorems if = is read as "is reached by the one if and
  only if by the other" (PM/WithoutRed/Induction/Grant.lean). Printed is an equation between relations. By ✱21·01 it says among other
  things that some predicative function of x and y has the values of xR∗ₖy. Whether ✱12·1 is enough for that depends on which formulas
  determine a predicative relation. With ✱12·1 each xR∗ₖy has the values of xR∗₁y, and in xR∗₁y there is an apparent variable of the
  first order, which is the order of a predicative relation between individuals.

  - Where a relation may have apparent variables of its own order, as in `sysOwn` and in `sys55`, xR∗₁y determines a predicative
    relation (`own_anc_rep`, `s55_anc_rep`). There ✱89·29 and ✱89·33 as printed are theorems with ✱12·1 alone, for all orders, and so is
    R∗ₖ = R∗ₖ, the case m = 0 (`own_12_1_alone`, `s55_12_1_alone`).
  - Where every apparent variable in a relation has to be of lower order than the relation, they need not be. `sysRed1` is such a system.
    It has ✱12·1 at every formula written out (`red1_12_1`), and comprehension by orders for functions of two arguments. ✱89·34, and
    ✱89·29 and ✱89·33 read as equivalences, are theorems of it for all orders (`red1_89`). ✱89·29 and ✱89·33 as printed are not
    (`red1_not_89_29`, `red1_not_89_33`), also with ✱13·101 for functions of every order and extensionality. Not even R∗ₖ = R∗ₖ is one.

  The structure for `sysRed1` has the numbers for individuals, and every property of them, so induction holds in it. A predicative
  relation F!(x, y) between individuals has to depend on finitely many properties of x and on finitely many of y (`FewProps`). What is
  written out with such relations and individuals alone as apparent variables is of that kind again (`few_wr`). "y = x" is not: of any
  finite number of properties some two numbers have the same (`same_two`). R is the relation "y = 0". It is many-one. What it reaches
  from x is x and 0.
-/
namespace PM
namespace WithoutRed
open QF

section
variable {V : Ty → Type}
/-- ✱12·1 at every formula written out, and comprehension by orders for functions of two arguments. -/
def styleRed1 : Style V where
  adm1 _ ψ := Out1 ψ
  adm2 {a b} j ψ := Wr (Ty.fn2 a b j).ord (Ty.fn2 a b j).ord (Γ := [a, b]) fun v => ψ v.1 v.2.1
abbrev sysRed1 : Sys V := Sys.predicative styleRed1
theorem orders_red1 : Orders (sysRed1 (V := V)) := { compr := rfl, one := fun _ h => ⟨false, _, _, h.wide⟩, two := fun _ h => h }
theorem red1_12_1 {a : Ty} (ψ : V a → QF V) (h : Out1 ψ) : Rep1 (sysRed1 (V := V)) ψ := .compr1 rfl _ h
theorem red1_89 (j m i : Nat) : QThm (sysRed1 (V := V)) (p89_29' j m) ∧ QThm (sysRed1 (V := V)) (p89_33' j m) ∧
    QThm (sysRed1 (V := V)) (p89_34 j i) :=
  have h : Red (sysRed1 (V := V)) .ind := fun _ g => red1_12_1 _ ⟨false, _, 0, .app1 (.con g) (.plc .z) (Nat.le_refl _)⟩
  ⟨p89_29_of_red orders_red1.toOrders1 h j m, p89_33_of_red orders_red1.toOrders1 h j m, p89_34_of_red orders_red1.toOrders1 h j i⟩
end

/-! ## The structure -/
/-- x and x' have the same of the properties in the list. -/
def Agree {A : Type} : List (A → Prop) → A → A → Prop
  | [], _, _ => True
  | p :: L, x, x' => (p x ↔ p x') ∧ Agree L x x'
theorem Agree.refl {A : Type} : (L : List (A → Prop)) → (x : A) → Agree L x x
  | [], _ => trivial
  | _ :: L, x => ⟨Iff.rfl, Agree.refl L x⟩
theorem Agree.parts {A : Type} : (L M : List (A → Prop)) → {x x' : A} → Agree (L ++ M) x x' → Agree L x x' ∧ Agree M x x'
  | [], _, _, _, h => ⟨trivial, h⟩
  | _ :: L, M, _, _, h => ⟨⟨h.1, (Agree.parts L M h.2).1⟩, (Agree.parts L M h.2).2⟩
/-- F(x, y) depends on finitely many properties of x, whatever y is, and on finitely many of y, whatever x is. -/
structure FewProps {A B : Type} (F : A → B → FV unitConds) : Prop where
  left : ∃ L : List (A → Prop), ∀ x x', Agree L x x' → ∀ y, FV.EqAt () (F x y) (F x' y)
  right : ∃ L : List (B → Prop), ∀ y y', Agree L y y' → ∀ x, FV.EqAt () (F x y) (F x y')
set_option genInjectivity false in
/-- Values, and their equality as a truth value. -/
structure EqV where
  D : Type
  eq : D → D → FV unitConds
/-- The individuals are the numbers. The functions are those that respect equality; predicative relations between individuals are `FewProps`. -/
def relV : Ty → EqV
  | .ind => ⟨Nat, fun x y => .pv (x = y)⟩
  | .fn1 a _ => ⟨{ f : (relV a).D → FV unitConds // ∀ x x', ((relV a).eq x x').val () → FV.EqAt () (f x) (f x') },
      fun f h => FV.all fun x => (f.1 x).same (h.1 x)⟩
  | .fn2 a b k => ⟨{ F : (relV a).D → (relV b).D → FV unitConds // (∀ x x' y y', ((relV a).eq x x').val () → ((relV b).eq y y').val () →
        FV.EqAt () (F x y) (F x' y')) ∧ ((Ty.fn2 a b k).ord ≤ 1 → FewProps F) },
      fun F H => FV.all fun x => FV.all fun y => (F.1 x y).same (H.1 x y)⟩
def relS : FStruct unitConds where
  den τ := (relV τ).D
  ap1 f x := f.1 x
  ap2 F x y := F.1 x y
theorem relV_refl : {τ : Ty} → (x : relS.den τ) → ((relV τ).eq x x).val ()
  | .ind, _ => fun n => n rfl
  | .fn1 _ _, _ => fun _ => FV.same_iff.mpr (.refl _)
  | .fn2 _ _ _, _ => fun _ _ => FV.same_iff.mpr (.refl _)
theorem relV_symm : {τ : Ty} → {x y : relS.den τ} → ((relV τ).eq x y).val () → ((relV τ).eq y x).val ()
  | .ind, _, _, h => fun n => h fun e => n e.symm
  | .fn1 _ _, _, _, h => fun x => FV.same_iff.mpr (FV.same_iff.mp (h x)).symm
  | .fn2 _ _ _, _, _, h => fun x y => FV.same_iff.mpr (FV.same_iff.mp (h x y)).symm
theorem relV_trans : {τ : Ty} → {x y z : relS.den τ} → ((relV τ).eq x y).val () → ((relV τ).eq y z).val () → ((relV τ).eq x z).val ()
  | .ind, _, _, _, h, k => fun n => h fun e => k fun e' => n (e.trans e')
  | .fn1 _ _, _, _, _, h, k => fun x => FV.same_iff.mpr ((FV.same_iff.mp (h x)).trans (FV.same_iff.mp (k x)))
  | .fn2 _ _ _, _, _, _, h, k => fun x y => FV.same_iff.mpr ((FV.same_iff.mp (h x y)).trans (FV.same_iff.mp (k x y)))
def relEqv : Equality relS where
  eq {τ} x y _ := ((relV τ).eq x y).val ()
  refl x _ := relV_refl x
  resp1 f _ _ _ h := f.2 _ _ h
  resp2 F _ _ _ _ _ h k := F.2.1 _ _ _ _ h k
  ext1 := ⟨fun k x => FV.same_iff.mp (k x), fun k x => FV.same_iff.mpr (k x)⟩
  ext2 := ⟨fun k x y => FV.same_iff.mp (k x y), fun k x y => FV.same_iff.mpr (k x y)⟩
  eqTo {a} x := ⟨⟨(relV a).eq x, fun _ _ h _ _ => ⟨fun k => relV_trans k h, fun k => relV_trans k (relV_symm h)⟩⟩, fun _ _ => Iff.rfl⟩

/-! ## Formulas of the first order -/
/-- A formula with individuals alone as places and apparent variables, in functions of the first order, depends on finitely many
    properties of its variables. -/
theorem few_wr {Γ : List Ty} {φ : Env relS.den Γ → QF relS.den} (h : Wr 1 1 φ) : (∀ τ, Plc Γ τ → τ = .ind) →
    ∃ L : List (Nat → Prop), ∀ v w, (∀ i : Plc Γ .ind, Agree L (i.get v) (i.get w)) → FV.EqAt () (relS.eval (φ v)) (relS.eval (φ w)) := by
  have arg {Γ : List Ty} {L : List (Nat → Prop)} {v w : Env relS.den Γ} (e : ∀ i : Plc Γ .ind, Agree L (i.get v) (i.get w)) :
      (x : Operand relS.den Γ .ind) → Agree L (x.get v) (x.get w)
    | .plc i => e i
    | .con c => .refl L c
  have no {n : Nat} : ¬ n + 1 ≤ 0 := Nat.not_succ_le_zero _
  induction h with
  | atom P xs => exact fun _ => ⟨[], fun _ _ _ => .refl _⟩
  | @app1 Γ a k f x hk =>
    intro hΓ
    have ha : a.ord ≤ 0 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ k) hk)
    match a, f, x, ha with
    | .fn1 _ _, _, _, h => exact (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    | .fn2 _ _ _, _, _, h => exact (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    | .ind, .plc i, _, _ => exact nomatch hΓ _ i
    | .ind, .con f, x, _ => exact ⟨[fun n => (f.1 n).val ()], fun v w e _ _ => (arg e x).1⟩
  | @app2 Γ a b k f x y hk =>
    intro hΓ
    have hm : max a.ord b.ord ≤ 0 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ k) hk)
    match a, b, f, x, y, Nat.le_trans (le_max_left' _ _) hm, Nat.le_trans (le_max_right' _ _) hm with
    | .fn1 _ _, _, _, _, _, h, _ => exact (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    | .fn2 _ _ _, _, _, _, _, h, _ => exact (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    | .ind, .fn1 _ _, _, _, _, _, h => exact (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    | .ind, .fn2 _ _ _, _, _, _, _, h => exact (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    | .ind, .ind, .plc i, _, _, _, _ => exact nomatch hΓ _ i
    | .ind, .ind, .con F, x, y, _, _ =>
      have ⟨⟨L, hL⟩, ⟨M, hM⟩⟩ := F.2.2 hk
      exact ⟨L ++ M, fun v w e => (hL _ _ (Agree.parts L M (arg e x)).1 _).trans (hM _ _ (Agree.parts L M (arg e y)).2 _)⟩
  | neg _ ih => exact fun hΓ => have ⟨L, hL⟩ := ih hΓ; ⟨L, fun v w e => (hL v w e).neg⟩
  | or _ _ ih1 ih2 =>
    intro hΓ
    have ⟨L, hL⟩ := ih1 hΓ
    have ⟨M, hM⟩ := ih2 hΓ
    exact ⟨L ++ M, fun v w e => (hL v w fun i => (Agree.parts L M (e i)).1).or (hM v w fun i => (Agree.parts L M (e i)).2)⟩
  | @all Γ τ φ hτ _ ih =>
    intro hΓ
    match τ, φ, Nat.le_of_lt_succ hτ, ih with
    | .fn1 _ _, _, h, _ => exact (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    | .fn2 _ _ _, _, h, _ => exact (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
    | .ind, φ, _, ih =>
      have ⟨L, hL⟩ := ih fun | _, .z => rfl | _, .s i => hΓ _ i
      exact ⟨L, fun v w e => .all fun d => hL (d, v) (d, w) fun | .z => .refl L d | .s i => e i⟩
theorem few_two {ψ : relS.den .ind → relS.den .ind → QF relS.den} (h : Wr 1 1 (Γ := [.ind, .ind]) fun v => ψ v.1 v.2.1) :
    FewProps fun x y => relS.eval (ψ x y) :=
  have ⟨L, hL⟩ := few_wr h fun | _, .z => rfl | _, .s .z => rfl
  ⟨⟨L, fun x x' e y => hL (x, y, ()) (x', y, ()) fun | .z => e | .s .z => .refl L y⟩,
   ⟨L, fun y y' e x => hL (x, y, ()) (x, y', ()) fun | .z => .refl L x | .s .z => e⟩⟩
theorem relS_sound {p : QF relS.den} (h : QThmWith sysRed1 Ext p) : (relS.eval p).Valid :=
  relS.with_sound (fun h => relS.sound (S := sysRed1) rfl
    (fun _ {_ _} ψ hψ => .of fun _ => ⟨⟨fun x => relS.eval (ψ x), fun _ _ => relEqv.out1_resp hψ⟩, fun _ => .refl _⟩)
    (fun _ {a b k} ψ hψ => .of fun _ => ⟨⟨fun x y => relS.eval (ψ x y), fun _ _ _ _ => relEqv.out2_resp ⟨false, _, _, hψ.wide⟩, fun hk =>
      have no {n : Nat} : ¬ n + 1 ≤ 0 := Nat.not_succ_le_zero _
      have hm : max a.ord b.ord + k ≤ 0 := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm _ k 1)) hk)
      match a, b, k, ψ, hψ, Nat.le_trans (Nat.le_trans (le_max_left' _ _) (Nat.le_add_right _ _)) hm,
          Nat.le_trans (Nat.le_trans (le_max_right' _ _) (Nat.le_add_right _ _)) hm, Nat.le_trans (Nat.le_add_left _ _) hm with
      | .fn1 _ _, _, _, _, _, h, _, _ => (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
      | .fn2 _ _ _, _, _, _, _, h, _, _ => (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
      | .ind, .fn1 _ _, _, _, _, _, h, _ => (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
      | .ind, .fn2 _ _ _, _, _, _, _, h, _ => (no (Nat.le_trans (Nat.le_add_right _ _) h)).elim
      | .ind, .ind, _ + 1, _, _, _, _, h => (no h).elim
      | .ind, .ind, 0, _, hψ, _, _, _ => few_two hψ⟩, fun _ _ => .refl _⟩) h) relEqv.ext_true h

/-! ## The relation y = 0, and what it reaches -/
/-- Of the numbers in an infinite set some two have the same of finitely many properties, and the first is not 0. -/
theorem same_two : (L : List (Nat → Prop)) → (t : InfSet) →
    (∀ x x', x ≠ x' → 0 < x → t.mem x → t.mem x' → Agree L x x' → False) → False
  | [], t, h => t.inf 1 fun x hx hm => t.inf (x + 1) fun x' hx' hm' => h x x' (Nat.ne_of_lt hx') hx hm hm' trivial
  | p :: L, t, h =>
    same_two L ⟨fun n => t.mem n ∧ ¬ p n, fun m hm =>
      same_two L ⟨fun n => t.mem n ∧ p n, fun k hk => t.inf (m + k) fun n hn ht =>
          hm n (Nat.le_trans (Nat.le_add_right m k) hn) ⟨ht, fun hp => hk n (Nat.le_trans (Nat.le_add_left k m) hn) ⟨ht, hp⟩⟩⟩
        fun x x' ne pos hx hx' a => h x x' ne pos hx.1 hx'.1 ⟨⟨fun _ => hx'.2, fun _ => hx.2⟩, a⟩⟩
      fun x x' ne pos hx hx' a => h x x' ne pos hx.1 hx'.1 ⟨⟨fun k => (hx.2 k).elim, fun k => (hx'.2 k).elim⟩, a⟩
/-- xRy if y = 0. -/
def toZero : relS.den (Ty.pred2 .ind .ind) := ⟨fun _ (y : Nat) => .pv (y = 0),
  fun _ _ _ _ _ e _ _ => ⟨fun h n => h fun h => e fun e => n (e.symm.trans h), fun h n => h fun h => e fun e => n (e.trans h)⟩,
  fun _ => ⟨⟨[], fun _ _ _ _ => .refl _⟩, ⟨[fun y : Nat => y = 0], fun _ _ e _ _ _ =>
    ⟨fun h n => h fun h => n (e.1.mp h), fun h n => h fun h => n (e.1.mpr h)⟩⟩⟩⟩
theorem zero_self (i : Nat) (x : relS.den .ind) : (relS.eval (anc (a := .ind) i toZero x x)).val () := relS.and_intro
  (fun _ _ k => k (0 : Nat) () trivial fun _ _ k => k.1 () trivial fun n => n rfl)
  (fun _ => FV.imp_intro fun _ _ e => (relS.and_elim e).2)
theorem zero_other (i : Nat) {x y : Nat} (h : x ≠ y) (h0 : y ≠ 0) :
    ¬ (relS.eval (anc (V := relS.den) (a := .ind) i toZero x y)).val () := fun k =>
  let μ : relS.den (.fn1 .ind i) := ⟨fun z : Nat => .pv (z ≠ y), fun _ _ e _ _ =>
    ⟨fun h n => h fun h => e fun e => n (e ▸ h), fun h n => h fun h => e fun e => n (e ▸ h)⟩⟩
  FV.imp_elim ((relS.and_elim k).2 μ) (t := ()) trivial (relS.and_intro
    (fun _ _ => FV.imp_intro fun _ _ e n => (relS.and_elim e).2 fun e => n fun ew => h0 (ew.symm.trans e)) (fun n => n h)) fun k => k rfl
theorem zero_manyOne : (relS.eval (manyOne (a := .ind) toZero)).val () := fun _ _ _ => FV.imp_intro fun _ _ e => relEqv.ident_iff.mpr
  fun n => (relS.and_elim e).1 fun h => (relS.and_elim e).2 fun k => n (h.trans k.symm)
/-- No predicative relation has the values of what R reaches, so the equation is true of no two orders, the same order included. -/
theorem zero_not_eq (i j : Nat) : ¬ (relS.eval (relEq (anc (a := .ind) i toZero) (anc (a := .ind) j toZero))).val () := fun h =>
  h () trivial fun φ _ _ k =>
    have e (x y : relS.den .ind) := relS.iff_elim (((relS.and_elim k).1) x y)
    have ⟨L, hL⟩ := (φ.2.2 (Nat.le_refl 1)).left
    same_two L every fun x x' ne pos _ _ a => zero_other i (x := x') (y := x) ne.symm (Nat.ne_of_gt pos)
      ((e x' x () trivial).mp ((hL x x' a x () trivial).mp ((e x x () trivial).mpr (zero_self i x))))
/-- ✱89·33 as printed is not a theorem of `sysRed1`, for any orders, with ✱13·101 for functions of every order and extensionality
    added; nor is R∗ₖ = R∗ₖ. -/
theorem red1_not_89_33 (j m : Nat) : ¬ ∀ V, QThmWith (sysRed1 (V := V)) Ext (p89_33 j m) := fun h =>
  zero_not_eq (j + m) j (relS_sound (h relS.den) () toZero)
/-- Nor is ✱89·29. -/
theorem red1_not_89_29 (j m : Nat) : ¬ ∀ V, QThmWith (sysRed1 (V := V)) Ext (p89_29 j m) := fun h =>
  zero_not_eq (j + m) j (FV.imp_elim (relS_sound (h relS.den) () toZero) (t := ()) trivial (FV.ax_add zero_manyOne))

/-! ## In `sysOwn` and `sys55` ✱12·1 alone is enough -/
section
variable {V : Ty → Type} {S : Sys V}
/-- ✱12·1 at every formula written out, as further primitive propositions. ✱12·11 is not among them. -/
inductive Ax12_1 : QF V → Prop where
  | one {a : Ty} (ψ : V a → QF V) (h : Out1 ψ) : Ax12_1 (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)
/-- With them, what is reached by the classes of one order is reached by those of any other. -/
theorem reach_12_1 (hS : Orders1 S) (i j : Nat) (R : V (Ty.pred2 .ind .ind)) (x y : V .ind) :
    QThmWith S Ax12_1 (imp (anc i R x y) (anc j R x y)) :=
  Der.andIntro (Γ := [anc i R x y]) (.left .hyp) (.allIntro fun μ =>
    have h : QThmWith S Ax12_1 (ex (τ := .fn1 .ind i) fun f => fiff (fun z => .app1 μ z) fun x => .app1 f x) :=
      .mp (.ax (.one (fun z => .app1 μ z) ⟨false, _, 0, .app1 (.con μ) (.plc .z) (Nat.le_refl _)⟩))
        (.base (repAt_mono_imp hS (Nat.zero_le i) fun z => .app1 μ z))
    show QThmWith S Ax12_1 (imp (anc i R x y) (Here R (fun z => .app1 μ z) x y)) from .mp h (.base (anc_rep_imp i R x y _)))
/-- If some predicative relation has the values of xR∗₁y, then the equation of ✱21·01 holds, with ✱12·1, of R∗ for any two orders. -/
theorem relEq_12_1 (hS : Orders1 S) (R : V (Ty.pred2 .ind .ind)) (h : Rep2 S (anc (a := .ind) 0 R)) (i j : Nat) :
    QThmWith S Ax12_1 (relEq (anc (a := .ind) i R) (anc (a := .ind) j R)) :=
  relEq_of_rep
    (Arity.rep_congr (.two .ind .ind 0) (Γ := []) (χ := fun p => anc 0 R p.1 p.2) (χ' := fun p => anc i R p.1 p.2)
      (fun (x, y) => .iffIntro (reach_12_1 hS i 0 R x y) (reach_12_1 hS 0 i R x y)) (.base h))
    (.gen fun x => .gen fun y => Der.iffIntro (Γ := []) (reach_12_1 hS i j R x y) (reach_12_1 hS j i R x y))
/-- In `sysOwn` some predicative relation has the values of xR∗₁y, by comprehension: the apparent function variable is of the first order,
    and `sysOwn` admits such a one in a relation of the first order. -/
theorem own_anc_rep (R : V (Ty.pred2 .ind .ind)) : Rep2 (sysOwn (V := V)) (anc (a := .ind) 0 R) :=
  .compr2 rfl _ ((anc_written (V := V) (g := false) 0).put (Δ := [.ind, .ind]) fun
    | _, .z => .con R | _, .s .z => .plc .z | _, .s (.s .z) => .plc (.s .z))
/-- So it is in `sys55`: xR∗₁y is of the kind admitted there in each of x and y, the other being assigned. -/
theorem s55_anc_rep (R : V (Ty.pred2 .ind .ind)) : Rep2 (sys55 (V := V)) (anc (a := .ind) 0 R) :=
  .compr2 rfl _ ⟨(anc_written (V := V) (g := true) 0).put (Δ := [.ind, .ind]) fun
      | _, .z => .con R | _, .s .z => .plc .z | _, .s (.s .z) => .plc (.s .z),
    fun _ => ⟨fun y => (anc_written (V := V) (g := true) 0).put (Δ := [.ind]) fun
        | _, .z => .con R | _, .s .z => .plc .z | _, .s (.s .z) => .con y,
      fun x => (anc_written (V := V) (g := true) 0).put (Δ := [.ind]) fun
        | _, .z => .con R | _, .s .z => .con x | _, .s (.s .z) => .plc .z⟩⟩
/-- With ✱12·1 added, and without ✱12·11, ✱89·29 and ✱89·33 as printed are theorems of `sysOwn`, for all orders. With m = 0 the second is
    R∗ₖ = R∗ₖ. Neither ✱13·101 for functions of every order nor extensionality is used. -/
theorem own_12_1_alone (j m : Nat) : QThmWith (sysOwn (V := V)) Ax12_1 (p89_29 j m) ∧ QThmWith (sysOwn (V := V)) Ax12_1 (p89_33 j m) :=
  have h := relEq_12_1 (V := V) orders_own.toOrders1
  ⟨.gen fun R => Der.lift [_] (h R (own_anc_rep R) _ _), .gen fun R => h R (own_anc_rep R) _ _⟩
/-- And of `sys55`. -/
theorem s55_12_1_alone (j m : Nat) : QThmWith (sys55 (V := V)) Ax12_1 (p89_29 j m) ∧ QThmWith (sys55 (V := V)) Ax12_1 (p89_33 j m) :=
  have h := relEq_12_1 (V := V) orders_55
  ⟨.gen fun R => Der.lift [_] (h R (s55_anc_rep R) _ _), .gen fun R => h R (s55_anc_rep R) _ _⟩
end
end WithoutRed
end PM

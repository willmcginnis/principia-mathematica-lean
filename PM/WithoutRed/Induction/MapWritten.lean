import PM.WithoutRed.Induction.NoDefinition
import PM.WithoutRed.Induction.Grant
import PM.WithoutRed.Induction.Limits
import PM.WithoutRed.Selected
/-!
  A comprehension in which induction returns, with neither ✱12·1 nor ✱12·11 assumed: that of the map's widest system, `sysWritten`
  (PM/WithoutRed/Constant.lean).

  `sysWritten` counts as predicative every function of x written out in predicative function variables, whatever its apparent
  variables. So x = a, (φ) . F!(φ!ẑ, x) and (∃φ) . F!(φ!ẑ, x), which PM calls second-order functions (pp. 55, 171), have predicative
  equivalents there (`widest_p56_all` and `widest_p56_ex` for the last two), and F!(φ!ẑ, x) has one as a function of x for every F!. For all
  such functions this comprehension is ✱12·1. It is not PM's rule for orders (p. 56), and the system is not of the kind `Below g N`.

  A part without x may be any formula whatever, also under a quantifier. So (∃z) . z = x . ψz is among these functions for every ψ,
  whatever its order and its apparent variables. With ✱13·101 for functions of every order it is equivalent to ψx. So then ✱12·1 and ✱12·11
  are back, for every formula written out (`written_12_1_ext`, `written_12_11_ext`), and induction with them. Induction by classes of the
  first order holds for every property written out (`written_induction_ext`), and what these reach is reached by the classes of every order
  (`written_reach_ext`). If the system has comprehension by orders besides, ✱89·29, ✱89·33 and ✱89·34 are theorems of it for all
  orders, though neither axiom is assumed (`both_89`; it is consistent, by `ext_consistent`). For ✱89·34, and for the two others as
  equivalences, ✱13·101 is not needed then: F! is any function of its order and F!(φ!ẑ, x) always predicative in x, and that is ✱12·1 for
  functions of every order (`both_red`, by Grant.lean). So what Refuted.lean, NoDefinition.lean and Page55.lean say of their systems
  cannot be said of every system that lacks the axiom. It depends on which formulas count as predicative.

  In `sysWritten` alone:
  - Induction by classes of the first order holds for every property ψ, but for the terms identical with the first
    (`written_induction`): if xR∗₁y, and ψ is closed under R and holds of x, then y = x or ψy.
  - ✱89·33 is still not a theorem for m > 0 (`written_not_89`), but for another reason: two individuals that are identical by ✱13·01 may
    differ in a function that is not predicative (PM, p. 177). ✱13·101 for functions of every order takes that reason away.
-/
namespace PM
namespace WithoutRed
open QF

section
variable {V : Ty → Type} {S : Sys V} {a b : Ty}
/-- PM brings every function of x that is not predicative to one of two forms (p. 56). The one, (φ) . F!(φ!û, x), has a predicative
    equivalent in `sysWritten` by its comprehension, with nothing granted besides; φ! may be of any order. -/
theorem widest_p56_all (i : Nat) (F : V (Ty.pred2 (PT i) .ind)) : Rep1 (sysWritten (V := V)) (allP i F) :=
  written_12_1 allWritten_sys (.all rfl fun φ => .right F φ)
/-- So has the other, (∃φ) . F!(φ!û, x). -/
theorem widest_p56_ex (i : Nat) (F : V (Ty.pred2 (PT i) .ind)) : Rep1 (sysWritten (V := V)) (exP i F) :=
  written_12_1 allWritten_sys (.neg (.all rfl fun φ => .neg (.right F φ)))
/-! ## Induction in the system, without ✱13·101 -/
/-- `w = x . ∨ : u = w . ⊃ᵤ . ψu`, a function of w that is written out in predicative function variables but for ψu. -/
abbrev up (ψ : V a → QF V) (x w : V a) : QF V := .or (ident w x) (.all fun u => imp (ident u w) (ψ u))
theorem up_written (ψ : V a → QF V) (x : V a) : Written true (up ψ x) :=
  .or (.ident x) (.all rfl fun _ => .or (.neg (.all rfl fun φ => .or (.const nofun) (.app1 φ))) (.const nofun))
theorem cases3 {K A B Q : QF V} (h : QThm S (imp K (imp A Q))) (k : QThm S (imp K (imp B Q))) : QThm S (imp K (imp (.or A B) Q)) :=
  QThm.mp k (QThm.mp h (liftThm (complete (F.imp (F.imp (.var "p") (F.imp (.var "q") (.var "s"))) (F.imp (F.imp (.var "p")
      (F.imp (.var "r") (.var "s")))
    (F.imp (.var "p") (F.imp (.or (.var "q") (.var "r")) (.var "s"))))) rfl) (subst4 K A B Q)))
theorem refl_id (x : V a) : QThm S (ident x x) := q10_11 fun _ => QL.t2_08 _
theorem useClosed {K : QF V} (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (z u : V a) (hc : QThm S (imp K (Closed R ψ)))
    (h1 : QThm S (imp K (ψ z))) (h2 : QThm S (imp K (.app2 R z u))) : QThm S (imp K (ψ u)) :=
  mpE (qsyl hc (qsyl (q10_1 _ z) (q10_1 _ u))) (qcomp h1 h2)
theorem up_closed (hS : AllWritten S) (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (x : V a) :
    QThm S (imp (QF.and (Closed R ψ) (ψ x)) (Closed R (up ψ x))) :=
  q10_11_21 fun z => q10_11_21 fun w => curryE (qsyl (q10_11_21 fun u => curryE
    (let e : QF V := QF.and (Closed R ψ) (ψ x)
     let H : QF V := QF.and e (QF.and (up ψ x z) (.app2 R z w))
     let K : QF V := QF.and H (ident u w)
     have ke : QThm S (imp K e) := fstE (QL.t3_26 _ _)
     have ku : QThm S (imp K (.app2 R z u)) :=
       mpE (sndE (mono_rep_neg (fun w => .app2 R z w) (written_12_1 hS (.neg (.right R z))) u w)) (fstE (sndE (QL.t3_27 _ _)))
     have hf : QThm S (imp K (up ψ x z)) := fstE (sndE (QL.t3_26 _ _))
     have A : QThm S (imp K (imp (ident z x) (ψ u))) := curryE
       (useClosed R ψ x u (fstE (qsyl ke (QL.t3_26 _ _))) (fstE (qsyl ke (QL.t3_27 _ _)))
         (mpE (sndE (mono_rep (fun z => .app2 R z u) (written_12_1 hS (.left R u)) z x)) (fstE ku)))
     have B : QThm S (imp K (imp (.all fun u => imp (ident u z) (ψ u)) (ψ u))) := curryE
       (useClosed R ψ z u (fstE (qsyl ke (QL.t3_26 _ _))) (sndE (mpE (q10_1 (fun u => imp (ident u z) (ψ u)) z) (underE _ (refl_id z))))
           (fstE ku))
     mpE (cases3 A B) hf)) (QThm.add _ _))
/-- In a system with comprehension for the written formulas, whatever is reached from x by classes of the first order has every
    property ψ that is closed under R and holds of x, or is identical with x. ψ is any formula, of any order. -/
theorem written_induction (hS : AllWritten S) (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (x y : V a) :
    QThm S (imp (QF.and (anc 0 R x y) (QF.and (Closed R ψ) (ψ x))) (.or (ident y x) (ψ y))) :=
  have h1 := anc_rep 0 R x y (up ψ x) (written_12_1 hS (up_written ψ x))
  have h2 : QThm S (imp (QF.and (anc 0 R x y) (QF.and (Closed R ψ) (ψ x))) (up ψ x y)) :=
    mpE (fstE h1) (qcomp (sndE (up_closed hS R ψ x)) (underE _ (QThm.mp (refl_id x) (QL.t2_2 _ _))))
  qsyl h2 (QThm.mp (mpE (q10_1 (fun u => imp (ident u y) (ψ u)) y) (underE _ (refl_id y))) (QThm.sum _ _ _))

/-! ## With ✱13·101 for functions of every order: ✱12·1 and ✱12·11 are back -/
/-- `z = x . ψz . ⊃ . ψx`, by ✱13·101 at ψ; the converse with ✱13·15, at x for z. -/
theorem written_12_1_ext (hS : AllWritten S) (ψ : V a → QF V) (hψ : Out1 ψ) :
    QThmWith S Ext (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x) :=
  have hχ : Written true fun x => ex fun z => QF.and (ident z x) (ψ z) :=
    .neg (.all rfl fun _ => .neg (.neg (.or (.neg (.all rfl fun φ => .or (.const nofun) (.app1 φ))) (.const nofun))))
  Arity.rep_congr (.one a 0) (Γ := []) (χ := fun x => ex fun z => QF.and (ident z x) (ψ z)) (fun x =>
      .iffIntro (.exIntro x (.andIntro (.thm (refl_id x)) .hyp))
        (.exElim .hyp fun z => .mp (.mp (.lift _ (.ax (.ident ψ hψ z x))) (.left .hyp)) (.right .hyp)))
    (.base (written_12_1 hS hχ))
theorem written_12_11_ext (hS : AllWritten S) (ψ : V a → V b → QF V) (hψ : Out2 ψ) :
    QThmWith S Ext (ex (τ := Ty.pred2 a b) fun f => fiff2 ψ fun x y => .app2 f x y) :=
  have ⟨g, N, M, h⟩ := hψ
  have hχ : Written2 true fun x y => ex fun z => ex fun w => QF.and (QF.and (ident z x) (ident w y)) (ψ z w) :=
    .neg (.all rfl fun _ => .neg (.neg (.all rfl fun _ => .neg (.neg (.or
      (.neg (.neg (.or (.neg (.fst (.all rfl fun φ => .or (.const nofun) (.app1 φ))))
        (.neg (.snd (.all rfl fun φ => .or (.const nofun) (.app1 φ)))))))
      (.neg (.fst (.const nofun))))))))
  Arity.rep_congr (.two a b 0) (Γ := []) (χ := fun p => ex fun z => ex fun w => QF.and (QF.and (ident z p.1) (ident w p.2)) (ψ z w))
    (χ' := fun p => ψ p.1 p.2) (fun (x, y) =>
      .iffIntro (.exIntro x (.exIntro y (.andIntro (.andIntro (.thm (refl_id x)) (.thm (refl_id y))) .hyp)))
        (.exElim .hyp fun z => .exElim .hyp fun w =>
          .mp (.mp (.lift _ (.ax (.ident (ψ x) ⟨g, N, M, h.put (Δ := [b]) fun | _, .z => .con x | _, .s .z => .plc .z⟩ w y)))
              (.right (.left .hyp)))
            (.mp (.mp (.lift _ (.ax (.ident (fun z => ψ z w) ⟨g, N, M, h.put (Δ := [a]) fun | _, .z => .plc .z | _, .s .z => .con w⟩ z x)))
              (.left (.left .hyp))) (.right .hyp))))
    (.base (.compr2 hS.compr _ (hS.b2 _ hχ)))
/-- Induction by classes of the first order holds there for every property ψ that can be written out, of any order. -/
theorem written_induction_ext (hS : AllWritten S) (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (hψ : Out1 ψ) (x y : V a) :
    QThmWith S Ext (imp (anc 0 R x y) (Here R ψ x y)) := .mp (written_12_1_ext hS ψ hψ) (.base (anc_rep_imp 0 R x y ψ))
/-- So there whatever is reached by classes of the first order is reached by those of every order. -/
theorem written_reach_ext (hS : AllWritten S) (i : Nat) (R : V (Ty.pred2 a a)) (x y : V a) :
    QThmWith S Ext (imp (anc 0 R x y) (anc i R x y)) :=
  Der.andIntro (Γ := [anc 0 R x y]) (.left .hyp) (.allIntro fun μ =>
    written_induction_ext hS R (fun z => .app1 μ z) ⟨false, _, 0, .app1 (.con μ) (.plc .z) (Nat.le_refl _)⟩ x y)
end

/-! ## Comprehension by orders besides -/
section
variable {V : Ty → Type}
/-- The formulas of `sysWritten` at the predicative types, and comprehension by orders at every type. -/
def styleBoth : Style V where
  adm1 {a} j ψ := (j = 0 ∧ Written true ψ) ∨ Wr (Ty.fn1 a j).ord (Ty.fn1 a j).ord (Γ := [a]) fun v => ψ v.1
  adm2 {a b} j ψ := (j = 0 ∧ Written2 true ψ) ∨ Wr (Ty.fn2 a b j).ord (Ty.fn2 a b j).ord (Γ := [a, b]) fun v => ψ v.1 v.2.1
abbrev sysBoth : Sys V := Sys.predicative styleBoth
theorem both_written : AllWritten (sysBoth (V := V)) := ⟨rfl, fun _ h => .inl ⟨rfl, h⟩, fun _ h => .inl ⟨rfl, h⟩⟩
theorem both_orders : Orders (sysBoth (V := V)) := { compr := rfl, one := fun _ h => .inr h, two := fun _ h => .inr h }
/-- F!(z, x) is predicative in x there for every F!, and F! is any function of its order. So ✱12·1 is back for functions of every order
    (`red_of_grant`), without ✱13·101. -/
theorem both_red (a : Ty) : Red (sysBoth (V := V)) a := red_of_grant both_orders fun _ F z => written_12_1 both_written (.right F z)
/-- `ψ(x, y) . ≡_{x,y} . χ(x, y) . ⊃ . x̂ŷψ(x, y) = x̂ŷχ(x, y)` if ψ has a predicative equivalent (one half of ✱21·15). -/
theorem relEq_of_rep {S : Sys V} {A : QF V → Prop} {a b : Ty} {ψ χ : V a → V b → QF V}
    (h : QThmWith S A (ex (τ := Ty.pred2 a b) fun f => fiff2 ψ fun x y => .app2 f x y)) (k : QThmWith S A (fiff2 ψ χ)) :
    QThmWith S A (relEq ψ χ) :=
  have el {Γ : List (QF V)} {F G : V a → V b → QF V} (h : Der S A Γ (fiff2 F G)) (x : V a) (y : V b) : Der S A Γ (iff (F x y) (G x y)) :=
    .allElim (φ := fun y => iff (F x y) (G x y)) (.allElim (φ := fun x => .all fun y => iff (F x y) (G x y)) h x) y
  Der.exElim (Γ := []) h fun f =>
    have e := el (Γ := [fiff2 ψ fun x y => .app2 f x y]) .hyp
    have l := el (Der.lift [fiff2 ψ fun x y => .app2 f x y] k)
    .exIntro f (.andIntro (.allIntro fun x => .allIntro fun y => .iffIntro (.iffMpr (.weak (e x y)) .hyp) (.iffMp (.weak (e x y)) .hyp))
      (.exIntro f (.andIntro (.allIntro fun x => .allIntro fun y =>
          .iffIntro (.iffMp (.weak (l x y)) (.iffMpr (.weak (e x y)) .hyp)) (.iffMp (.weak (e x y)) (.iffMpr (.weak (l x y)) .hyp)))
        (.thm (refl_id f)))))
/-- A system without ✱12·1 and ✱12·11 of which, with ✱13·101 for functions of every order, PM's ✱89·29, ✱89·33 and ✱89·34 are theorems,
    for all orders. So whether they are turns on the comprehension that is granted in place of the axioms. ✱13·101 is used for the
    equations: that some predicative function of x and y has the values of xR∗ₖy (`written_12_11_ext`). -/
theorem both_89 (j m : Nat) : QThmWith (sysBoth (V := V)) Ext (p89_29 j m) ∧ QThmWith (sysBoth (V := V)) Ext (p89_33 j m) ∧
    QThmWith (sysBoth (V := V)) Ext (p89_34 j (j + m)) :=
  have h1 := both_orders.toOrders1 (V := V)
  have eq (R : V (Ty.pred2 .ind .ind)) : QThmWith (sysBoth (V := V)) Ext (relEq (anc (j + m) R) (anc j R)) :=
    relEq_of_rep (written_12_11_ext both_written _ ⟨false, j + m + 1, j + m + 1 + 1,
        (anc_written (j + m)).put (Δ := [.ind, .ind]) fun | _, .z => .con R | _, .s .z => .plc .z | _, .s (.s .z) => .plc (.s .z)⟩)
      (.base (q11_11 fun x y => qiffI (reach_of_red h1 (both_red _) _ _ R x y) (reach_of_red h1 (both_red _) _ _ R x y)))
  ⟨.gen fun R => Der.lift [_] (eq R), .gen eq, .base (p89_34_of_red h1 (both_red _) j (j + m))⟩
end

/-! ## A structure for `sysWritten`: individuals 0, 1, 2, of which 0 and 1 have the same predicative functions -/
set_option genInjectivity false in
/-- Values of a type, and a relation between them that functions of low order respect. -/
structure DE where
  D : Type
  E : D → D → Prop
/-- `some _` are 0 and 1; `none` is 2. A function of x of order k above the lowest does not distinguish 0 from 1 if k < i. -/
def de (i : Nat) : Ty → DE
  | .ind => ⟨Option Bool, fun x y => x.isSome = y.isSome⟩
  | .fn1 a k => ⟨{ f : (de i a).D → Prop // k < i → ∀ x y, (de i a).E x y → (f x ↔ f y) }, Eq⟩
  | .fn2 a b k => ⟨{ f : (de i a).D → (de i b).D → Prop // k = 0 → (∀ x x' y, (de i a).E x x' → (f x y ↔ f x' y)) ∧
      ∀ x y y', (de i b).E y y' → (f x y ↔ f x y') }, Eq⟩
def idStruct (i : Nat) : FStruct unitConds where
  den τ := (de i τ).D
  ap1 f x := .pv (f.1 x)
  ap2 f x y := .pv (f.1 x y)
/-- The formula is true. -/
abbrev Hd (i : Nat) (p : QF (idStruct i).den) : Prop := ((idStruct i).eval p).val ()
/-- No formula written out in predicative function variables tells 0 from 1. -/
theorem written_inv {i : Nat} (hi : 0 < i) {q : Bool} {a : Ty} {ψ : (idStruct i).den a → QF (idStruct i).den} (h : Written q ψ) :
    ∀ x y, (de i a).E x y → (Hd i (ψ x) ↔ Hd i (ψ y)) := by
  have nn {p q : Prop} (h : p ↔ q) : ¬¬p ↔ ¬¬q := not_congr (not_congr h)
  have u {x : FV unitConds} (s : Unit) : x.val s ↔ x.val () := Iff.rfl
  induction h with
  | const _ => exact fun _ _ _ => Iff.rfl
  | atom _ _ => exact fun _ _ _ => Iff.rfl
  | app1 f => exact fun x y e => nn (f.2 hi x y e)
  | left f z => exact fun x y e => nn ((f.2 rfl).1 x y z e)
  | right f z => exact fun x y e => nn ((f.2 rfl).2 z x y e)
  | both f => exact fun x y e => nn (((f.2 rfl).1 x y x e).trans ((f.2 rfl).2 y x y e))
  | arg1 z => intro x y e; cases (show x = y from e); exact Iff.rfl
  | arg2 z w => intro x y e; cases (show x = y from e); exact Iff.rfl
  | neg _ ih => exact fun x y e => ⟨fun k t ht hy => k t ht ((ih x y e).mpr hy), fun k t ht hx => k t ht ((ih x y e).mp hx)⟩
  | or _ _ ih1 ih2 => exact fun x y e =>
      ⟨fun k t ht hy => k t ht ⟨fun r hr hx => hy.1 r hr ((ih1 x y e).mp hx), fun r hr hx => hy.2 r hr ((ih2 x y e).mp hx)⟩,
       fun k t ht hy => k t ht ⟨fun r hr hx => hy.1 r hr ((ih1 x y e).mpr hx), fun r hr hx => hy.2 r hr ((ih2 x y e).mpr hx)⟩⟩
  | all _ _ ih => exact fun x y e => ⟨fun k d => (ih d x y e).mp (k d), fun k d => (ih d x y e).mpr (k d)⟩
theorem idStruct_sound {i : Nat} (hi : 0 < i) {p : QF (idStruct i).den} (h : QThm sysWritten p) : ((idStruct i).eval p).Valid :=
  (idStruct i).sound (S := sysWritten) rfl
    (fun _ {_ _} ψ hψ => .of fun _ => ⟨⟨fun x => Hd i (ψ x), fun _ => written_inv hi hψ.2⟩, fun _ => (FV.Eqv.at FV.pv_val)⟩)
    (fun _ {_ _ _} ψ hψ => .of fun _ => ⟨⟨fun x y => Hd i (ψ x y), fun _ =>
      ⟨fun x x' y e => written_inv hi (hψ.2.sections.1 y) x x' e, fun x y y' e => written_inv hi (hψ.2.sections.2 x) y y' e⟩⟩,
          fun _ _ => (FV.Eqv.at FV.pv_val)⟩) h
/-- 0R2, 1R2 and no more. -/
def r2 (i : Nat) : (idStruct i).den (Ty.pred2 .ind .ind) := ⟨fun x y => x.isSome = true ∧ y.isSome = false, fun _ =>
  ⟨fun x x' _ e => Eq.subst (motive := fun b => ((x : Option Bool).isSome = true ∧ _) ↔ (b = true ∧ _))
      (show (x : Option Bool).isSome = (x' : Option Bool).isSome from e) Iff.rfl,
    fun _ y y' e => Eq.subst (motive := fun b => (_ ∧ (y : Option Bool).isSome = false) ↔ (_ ∧ b = false))
      (show (y : Option Bool).isSome = (y' : Option Bool).isSome from e) Iff.rfl⟩⟩
theorem id_of {i : Nat} (hi : 0 < i) {x y : Option Bool} (e : x.isSome = y.isSome) : Hd i (ident (V := (idStruct i).den) (a := .ind) x y) :=
  fun φ => FV.imp_intro fun _ _ h n => h fun h => n ((φ.2 hi x y e).mp h)
/-- `xR∗ₖy . ⊃ . xR∗ₘy` is not a theorem of `sysWritten`, for m > k. -/
theorem written_not_reach {j i : Nat} (h : j < i) : ¬ ∀ V, QThm (sysWritten (V := V)) (reach j i) := fun H => by
  have hi : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le j) h
  have h0 := idStruct_sound hi (H (idStruct i).den) () (r2 i) (some true) (some false)
  have one : Hd i (QF.and (oneMany (r2 i)) (manyOne (r2 i))) := (idStruct i).and_intro
    (fun x y z => FV.imp_intro fun _ _ e => by
      have ⟨e1, e2⟩ := (idStruct i).and_elim e
      exact FV.reg _ fun _ _ k => e1 fun e1 => e2 fun e2 => k () trivial (id_of hi (e1.1.trans e2.1.symm)))
    (fun x y z => FV.imp_intro fun _ _ e => by
      have ⟨e1, e2⟩ := (idStruct i).and_elim e
      exact FV.reg _ fun _ _ k => e1 fun e1 => e2 fun e2 => k () trivial (id_of hi (e1.2.trans e2.2.symm)))
  have low : Hd i (anc j (r2 i) (some true) (some false)) := (idStruct i).and_intro
    (fun _ _ k => k none () trivial (fun _ _ k => k.1 () trivial fun n => n ⟨rfl, rfl⟩))
    (fun μ => FV.imp_intro fun _ _ e n => ((idStruct i).and_elim e).2 fun e => n ((μ.2 h (some true) (some false) rfl).mp e))
  have hh := FV.imp_elim (FV.imp_elim h0 (t := ()) trivial one) (t := ()) trivial low
  let m : (idStruct i).den (.fn1 .ind i) := ⟨fun x => x ≠ some false, fun k => (Nat.lt_irrefl _ k).elim⟩
  have := FV.imp_elim (((idStruct i).and_elim hh).2 m) (t := ()) trivial ((idStruct i).and_intro
    (fun z w => FV.imp_intro fun _ _ e n => ((idStruct i).and_elim e).2 fun e => n fun k => by cases k; exact nomatch e.2)
    (fun n => n (by intro k; cases k)))
  exact this fun k => k rfl
/-- Nor is ✱89·33, the equation read as an equivalence, whatever order it starts from and for every m > 0. -/
theorem written_not_89 (j m : Nat) (hm : 0 < m) : ¬ ∀ V, QThm (sysWritten (V := V)) (p89_33' j m) := fun h =>
  written_not_reach (Nat.lt_add_of_pos_right hm : j < j + m) fun V => QThm.mp (h V)
    (q10_11_27 fun R => q10_11_21 fun x => q10_11_21 fun y =>
      qsyl (q11_1 (fun x y => iff (anc (j + m) R x y) (anc j R x y)) x y) (qsyl (QL.t3_27 _ _) (QL.t2_02 _ _)))
end WithoutRed
end PM

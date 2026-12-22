import PM.WithoutRed.Induction.Refuted
import PM.WithoutRed.Selected
/-!
  The map's widest system, `sysWritten` (PM/WithoutRed/Constant.lean), and induction.

  `sysWritten` counts as predicative every formula written out in predicative function variables, a part without x being any formula
  whatever, also under a quantifier. So (∃z) . z = x . ψz is predicative there for every ψ, of any order. This is no reading of
  PM's orders, and the system is not of the kind `Below g N`. What holds in it:
  - Induction by classes of the first order, for every property ψ, but for the terms identical with the first (`written_induction`):
    if xR∗₁y, ψ is closed under R and holds of x, then y = x or ψy.
  - ✱89·33 is still not a theorem (`written_not_89`), but for a reason that has nothing to do with induction: two individuals that are
    identical by ✱13·01 may differ in a function that is not predicative (PM, p. 177).
  - With ✱13·101 added for functions of every order, that reason is gone, and what is reached by classes of the first order is
    reached by classes of every order (`written_reach_ext`).

  So the systems of Refuted.lean and Page55.lean, which stay refuted with ✱13·101 added, are the ones that say something of induction.
-/
namespace PM
namespace WithoutRed
open QF

/-! ## Induction in the system -/
section
variable {V : Ty → Type} {S : Sys V} {a : Ty}
/-- `w = x . ∨ : u = w . ⊃ᵤ . ψu`, a function of w that is written out in predicative function variables but for ψu. -/
abbrev up (_ : V (Ty.pred2 a a)) (ψ : V a → QF V) (x w : V a) : QF V := .or (ident w x) (.all fun u => imp (ident u w) (ψ u))
theorem up_written (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (x : V a) : Written true (up R ψ x) :=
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
    QThm S (imp (QF.and (Closed R ψ) (ψ x)) (Closed R (up R ψ x))) :=
  q10_11_21 fun z => q10_11_21 fun w => curryE (qsyl (q10_11_21 fun u => curryE
    (let e : QF V := QF.and (Closed R ψ) (ψ x)
     let H : QF V := QF.and e (QF.and (up R ψ x z) (.app2 R z w))
     let K : QF V := QF.and H (ident u w)
     have ke : QThm S (imp K e) := fstE (QL.t3_26 _ _)
     have ku : QThm S (imp K (.app2 R z u)) :=
       mpE (sndE (mono_rep_neg (fun w => .app2 R z w) (written_12_1 hS (.neg (.right R z))) u w)) (fstE (sndE (QL.t3_27 _ _)))
     have hf : QThm S (imp K (up R ψ x z)) := fstE (sndE (QL.t3_26 _ _))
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
  have h1 := anc_rep 0 R x y (up R ψ x) (written_12_1 hS (up_written R ψ x))
  have h2 : QThm S (imp (QF.and (anc 0 R x y) (QF.and (Closed R ψ) (ψ x))) (up R ψ x y)) :=
    mpE (fstE h1) (qcomp (sndE (up_closed hS R ψ x)) (underE _ (QThm.mp (refl_id x) (QL.t2_2 _ _))))
  qsyl h2 (QThm.mp (mpE (q10_1 (fun u => imp (ident u y) (ψ u)) y) (underE _ (refl_id y))) (QThm.sum _ _ _))
/-- With ✱13·101 besides, for functions of every order, induction by classes of the first order holds there for every property ψ that can
    be written out, of any order. -/
theorem written_induction_ext (hS : AllWritten S) (R : V (Ty.pred2 a a)) (ψ : V a → QF V) (hψ : Out1 ψ) (x y : V a) :
    From S Ext (imp (anc 0 R x y) (Here R ψ x y)) :=
  have ⟨g, N, M, h⟩ := hψ
  have h1 : QThm S (imp (QF.and (anc 0 R x y) (QF.and (Closed R ψ) (ψ x))) (QF.and (ψ x) (.or (ident y x) (ψ y)))) :=
    qcomp (sndE (QL.t3_27 _ _)) (written_induction hS R ψ x y)
  have h2 : QThm S (imp (imp (ident y x) (imp (.neg (ψ y)) (.neg (ψ x)))) (imp (QF.and (ψ x) (.or (ident y x) (ψ y))) (ψ y))) :=
    liftThm (complete (F.imp (F.imp (.var "p") (F.imp (.neg (.var "q")) (.neg (.var "r"))))
        (F.imp (F.and (.var "r") (.or (.var "p") (.var "q"))) (.var "q"))) rfl)
      (subst4 (ident y x) (ψ y) (ψ x) (ψ x))
  .mp (.syll (.thm h1) (.mp (.ax (.ident (fun z => .neg (ψ z)) ⟨g, N, M, h.neg⟩ y x)) (.thm h2))) (.thm (QL.t3_3 _ _ _))
/-- So there whatever is reached by classes of the first order is reached by those of every order. -/
theorem written_reach_ext (hS : AllWritten S) (i : Nat) (R : V (Ty.pred2 a a)) (x y : V a) : From S Ext (imp (anc 0 R x y) (anc i R x y)) :=
  have h : From S Ext (imp (anc 0 R x y) (.all (τ := .fn1 a i) fun μ => Here R (fun z => .app1 μ z) x y)) :=
    .mp (.gen fun μ => written_induction_ext hS R (fun z => .app1 μ z) ⟨false, _, 0, .app1 (.con μ) (.plc .z) (Nat.le_refl _)⟩ x y)
      (.thm (.distrib _ _))
  .mp h (.thm (QThm.mp (QL.t3_26 _ _) (curryE (QL.t3_43 _ _ _))))
end

/-! ## A structure for `sysWritten`: individuals 0, 1, 2, of which 0 and 1 have the same predicative functions -/
/-- One condition: the truth values are then those of ordinary logic, up to a double negation. -/
def unitConds : Conds := ⟨Unit, fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩
def pv (p : Prop) : FV unitConds := ⟨fun _ => ¬¬p, fun _ h => h, fun h n => h () trivial fun _ _ k => k n⟩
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
  ap1 f x := pv (f.1 x)
  ap2 f x y := pv (f.1 x y)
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
theorem pv_val {p : FV unitConds} : FV.Eqv p (pv (p.val ())) := fun _ => ⟨fun h n => n h, fun h => p.reg fun _ _ k => h fun hv =>
    k () trivial hv⟩
theorem idStruct_sound {i : Nat} (hi : 0 < i) {p : QF (idStruct i).den} (h : QThm sysWritten p) : ((idStruct i).eval p).Valid :=
  (idStruct i).sound (S := sysWritten) rfl
    (fun _ {_ _} ψ hψ => .of fun _ => ⟨⟨fun x => Hd i (ψ x), fun _ => written_inv hi hψ.2⟩, fun _ => pv_val.at⟩)
    (fun _ {_ _ _} ψ hψ => .of fun _ => ⟨⟨fun x y => Hd i (ψ x y), fun _ =>
      ⟨fun x x' y e => written_inv hi (hψ.2.sections.1 y) x x' e, fun x y y' e => written_inv hi (hψ.2.sections.2 x) y y' e⟩⟩,
          fun _ _ => pv_val.at⟩) h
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
/-- Nor is ✱89·33, the equation read as an equivalence, for any numbers. -/
theorem written_not_89 (j m : Nat) (hm : 0 < m) : ¬ ∀ V, QThm (sysWritten (V := V)) (p89_33' j m) := fun h =>
  written_not_reach (Nat.lt_add_of_pos_right hm : j < j + m) fun V => QThm.mp (h V)
    (q10_11_27 fun R => q10_11_21 fun x => q10_11_21 fun y =>
      qsyl (q11_1 (fun x y => iff (anc (j + m) R x y) (anc j R x y)) x y) (qsyl (QL.t3_27 _ _) (QL.t2_02 _ _)))
end WithoutRed
end PM

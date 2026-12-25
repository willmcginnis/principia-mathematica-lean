import PM.WithoutRed.Families
import PM.WithoutRed.SchroederBernstein
/-!
  The Schröder-Bernstein theorem, ✱73·88, without the axioms of reducibility, where classes and relations of individuals may stand for the arguments of predicative functions
  (docs/SCHROEDER_BERNSTEIN.md).

  In no system within the bound `IndividualClasses` (PM/WithoutRed/Classes.lean) is it a theorem for classes of individuals (`classes_fail_73_88`). The systems of the first and of the second reading of
  "predicative", with the statements about classes and relations added (`withClasses`), are within it (`first_reading_with_classes`, `second_reading_with_classes`).

  The structure is that of PM/WithoutRed/Families.lean; the classes and relations are those of PM/WithoutRed/SchroederBernstein.lean. It is to be shown that sm is given there: if it were not, α sm β
  would be false for all α and β, and the theorem would be true because its hypothesis is false. The signs by which PM defines sm are shown to be given too, so that α sm β has its intended meaning (`PStruct.holds_sim`). Most of them have a defining function with apparent variables for individuals, and such statements are firm. The two that need an argument of their own are
  - D⃖ and ᗡ⃖, relations of classes of relations to classes: λ = R̂(α = D‘R) is firm as a statement about α, for each λ, since it implies that λ is true of identity confined to α, which has the domain α and
    no other (`firm_relata`);
  - sm itself, which has the apparent variable R for relations: a relation that correlates α with β becomes, by the exchange of the rows, one that correlates what α and β become (`firm_sim`).
-/
namespace PM
namespace WithoutRed
open QF
namespace Families
open Rows (Pt ht other cut Clear cut_lt cut_ge cut_cut ht_cut eq_even cut_eq pt_stable next Even2)
open Arg (Sym)
open PStruct (Given Plain given_app given_cls given_rel eq_app holds_el Mem Rel I K L IsDom IsCdom OneL OneR Corr SimSigns SimClasses iff_both mem_of_given rel_of_given)

/-! ## Identity -/
theorem firm_eqv {k : Nat} : {a : Ty} → (x : den a) → (X : Pts k → den a) → Fam X → Firm fun v => Eqv x (X v)
  | .ind, x, X, hX => Firm.subst firm_eq (σ := fun v => ((x, X v, ()) : Pts 2)) (.cons (.const x) (.cons hX .nil))
  | .fn1 _ (_ + 1), x, _, hX => have ⟨c, h⟩ := fam_high1 hX; .congr (fun v => h v ▸ Iff.rfl) (.const (Eqv x c))
  | .fn2 _ _ (_ + 1), x, _, hX => have ⟨c, h⟩ := fam_high2 hX; .congr (fun v => h v ▸ Iff.rfl) (.const (Eqv x c))
  | .fn1 .ind 0, x, X, hX => Firm.all (P := fun w : Pts (k + 1) => ¬¬ struct.ap1 x w.1 ↔ ¬¬ struct.ap1 (X w.2) w.1) ((app1_firm (fam_const _ x) (a := .ind) .fst).iff (app1_firm (fam_subst Subst.id.snd _ _ hX) (a := .ind) .fst))
  | .fn1 (.fn1 _ _) 0, x, _, ⟨c, h⟩ => .congr (fun v => h v ▸ Iff.rfl) (.const (Eqv x c))
  | .fn1 (.fn2 _ _ _) 0, x, _, ⟨c, h⟩ => .congr (fun v => h v ▸ Iff.rfl) (.const (Eqv x c))
  | .fn2 .ind .ind 0, x, X, hX => Firm.all (P := fun w : Pts (k + 1) => ∀ z : Pt, ¬¬ struct.ap2 x w.1 z ↔ ¬¬ struct.ap2 (X w.2) w.1 z) (Firm.all (P := fun w : Pts (k + 2) => ¬¬ struct.ap2 x w.2.1 w.1 ↔ ¬¬ struct.ap2 (X w.2.2) w.2.1 w.1)
      ((app2_firm (fam_const _ x) (a := .ind) (b := .ind) View.fst.snd .fst).iff (app2_firm (fam_subst Subst.id.snd.snd _ _ hX) (a := .ind) (b := .ind) View.fst.snd .fst)))
  | .fn2 .ind (.fn1 _ _) 0, x, _, ⟨c, h⟩ => .congr (fun v => h v ▸ Iff.rfl) (.const (Eqv x c))
  | .fn2 .ind (.fn2 _ _ _) 0, x, _, ⟨c, h⟩ => .congr (fun v => h v ▸ Iff.rfl) (.const (Eqv x c))
  | .fn2 (.fn1 _ _) _ 0, x, _, ⟨c, h⟩ => .congr (fun v => h v ▸ Iff.rfl) (.const (Eqv x c))
  | .fn2 (.fn2 _ _ _) _ 0, x, _, ⟨c, h⟩ => .congr (fun v => h v ▸ Iff.rfl) (.const (Eqv x c))
/-- `(φ) : φ!x . ⊃ . φ!y` (✱13·01) is true of individuals if they are the same, and of functions if they are true of the same things. -/
theorem holds_ident {a : Ty} {x y : den a} : holds (ident x y) ↔ Eqv x y :=
  ⟨fun h => .stable (struct.holds_imp.mp (h ⟨fun z => Eqv x z, fun _ => ⟨fun _ _ k => not_congr (not_congr ⟨fun h => Eqv.trans h k, fun h => Eqv.trans h (Eqv.symm k)⟩), fun _ X hX => (firm_eqv x X hX).not.not⟩⟩)
      fun c => c (Eqv.refl x)), fun h φ => struct.holds_imp.mpr ((prop1 φ).1 x y h).mp⟩
theorem el_congr (k : Arg) (X : Sym den k) {f g : den k.ty → QF den} (h : ∀ φ, holds (f φ) ↔ holds (g φ)) : holds (Arg.el k X f) ↔ holds (Arg.el k X g) :=
  (holds_el (M := struct) k X f).trans ((not_congr (not_congr (exists_congr fun φ => and_congr Iff.rfl (h φ)))).trans (holds_el (M := struct) k X g).symm)
instance : struct.Alike where
  given {k} p {_ _} h := match k, p with
    | .cls k, _ => fun _ => el_congr k _ fun χ => holds_ident.mp h χ
    | .rel k l, _ => fun _ _ => el_congr k _ fun χ => el_congr l _ fun ξ => holds_ident.mp h χ ξ
theorem ident_ind {x y : den .ind} : holds (ident x y) ↔ ¬¬ x = y := holds_ident.trans ⟨fun h c => c h, pt_stable⟩

/-! ## When a sign is given -/
/-- What gives the symbol of θ is true of the same things as θ. -/
def Same (k : Arg) : Prop := ∀ θ χ : den k.ty, Given (M := struct) k (Arg.app k θ) χ → Eqv θ χ
theorem Same.cls {k : Arg} (s : Same k) (φ : den (Arg.cls k).ty) (x : den k.ty) : holds (Arg.app (.cls k) φ (Arg.app k x)) ↔ ¬¬ struct.ap1 φ x :=
  (holds_el (M := struct) k (Arg.app k x) _).trans
    ⟨fun h c => h fun ⟨χ, g, h⟩ => ((prop1 φ).1 x χ (s x χ g)).mpr h c, fun h c => c ⟨x, given_app k x, h⟩⟩
theorem Same.rel {k l : Arg} (s : Same k) (s' : Same l) (φ : den (Arg.rel k l).ty) (x : den k.ty) (y : den l.ty) : holds (Arg.app (.rel k l) φ (Arg.app k x) (Arg.app l y)) ↔ ¬¬ struct.ap2 φ x y :=
  (holds_el (M := struct) k (Arg.app k x) _).trans
    ⟨fun h c => h fun ⟨χ, g, h⟩ => (holds_el (M := struct) l (Arg.app l y) _).mp h fun ⟨ξ, g', h⟩ => ((prop2 φ).1 x χ y ξ (s x χ g) (s' y ξ g')).mpr h c,
     fun h c => c ⟨x, given_app k x, (holds_el (M := struct) l (Arg.app l y) _).mpr fun c => c ⟨y, given_app l y, h⟩⟩⟩
theorem eqv_of_given : (k : Arg) → Same k
  | .ind _, θ, _, h => (h : θ = _) ▸ Eqv.refl θ
  | .cls k, θ, χ, h => fun x => ((eqv_of_given k).cls θ x).symm.trans ((h x).trans ((eqv_of_given k).cls χ x))
  | .rel k l, θ, χ, h => fun x y => ((eqv_of_given k).rel (eqv_of_given l) θ x y).symm.trans ((h x y).trans ((eqv_of_given k).rel (eqv_of_given l) χ x y))
/-- A class is given if its defining function comes to a P that has the same value for things with the same values, and makes firm statements of allowed families; -/
theorem give1 {k : Arg} (X : Sym den (.cls k)) (P : den k.ty → Prop) (val : ∀ θ, holds (X (Arg.app k θ)) ↔ P θ) (ext : ∀ {θ χ}, Eqv θ χ → P θ → P χ)
    (firm : ∀ (j : Nat) (x : Pts j → den k.ty), Fam x → Firm fun v => P (x v)) : ∃ φ, Given (M := struct) (.cls k) X φ :=
  ⟨⟨P, fun _ => ⟨fun _ _ h => not_congr (not_congr ⟨ext h, ext (Eqv.symm h)⟩), fun j x hx => (firm j x hx).not.not⟩⟩, given_cls fun θ χ h =>
    ((val θ).trans ⟨ext (eqv_of_given k θ χ h), ext (Eqv.symm (eqv_of_given k θ χ h))⟩).trans ⟨fun h c => c h, fun h => (val χ).mp (struct.stable _ fun c => h fun h => c ((val χ).mpr h))⟩⟩
/-- and so is a relation. -/
theorem give2 {k l : Arg} (X : Sym den (.rel k l)) (P : den k.ty → den l.ty → Prop) (val : ∀ θ η, holds (X (Arg.app k θ) (Arg.app l η)) ↔ P θ η)
    (ext : ∀ {θ χ η ζ}, Eqv θ χ → Eqv η ζ → P θ η → P χ ζ) (firm : ∀ (j : Nat) (x : Pts j → den k.ty) (y : Pts j → den l.ty), Fam x → Fam y → Firm fun v => P (x v) (y v)) :
    ∃ φ, Given (M := struct) (.rel k l) X φ :=
  ⟨⟨P, fun _ => ⟨fun _ _ _ _ h h' => not_congr (not_congr ⟨ext h h', ext (Eqv.symm h) (Eqv.symm h')⟩), fun j x y hx hy => (firm j x y hx hy).not.not⟩⟩, given_rel fun θ χ η ζ h h' =>
    have e := eqv_of_given k θ χ h
    have e' := eqv_of_given l η ζ h'
    ((val θ η).trans ⟨ext e e', ext (Eqv.symm e) (Eqv.symm e')⟩).trans ⟨fun h c => c h, fun h => (val χ ζ).mp (struct.stable _ fun c => h fun h => c ((val χ ζ).mpr h))⟩⟩

/-! ## Firm statements about classes and relations -/
section
variable {k : Nat}
/-- x ∈ α, and xρy, where x and y are among the individuals or fixed -/
theorem firm_mem {j : Nat} {α : Pts k → den (Ty.pred1 .ind)} (h : Fam α) {σ : Pts j → Pts k} (hσ : Subst σ) {x : Pts j → Pt} (hx : View x) : Firm fun w => Mem (M := struct) (α (σ w)) (x w) :=
  app1_firm (fam_subst hσ _ _ h) (a := .ind) hx
theorem firm_rel {j : Nat} {ρ : Pts k → den (Ty.pred2 .ind .ind)} (h : Fam ρ) {σ : Pts j → Pts k} (hσ : Subst σ) {x y : Pts j → Pt} (hx : View x) (hy : View y) :
    Firm fun w => Rel (M := struct) (ρ (σ w)) (x w) (y w) := app2_firm (fam_subst hσ _ _ h) (a := .ind) (b := .ind) hx hy
theorem firm_same {x y : Pts k → Pt} (hx : View x) (hy : View y) : Firm fun v => ¬¬ x v = y v := (Firm.subst firm_eq (σ := fun v => ((x v, y v, ()) : Pts 2)) (.cons hx (.cons hy .nil))).not.not
variable {ρ : Pts k → den (Ty.pred2 .ind .ind)} (hρ : Fam ρ) {α : Pts k → den (Ty.pred1 .ind)} (hα : Fam α)
include hρ
theorem firm_oneL : Firm fun v => OneL (M := struct) (ρ v) :=
  Firm.all (P := fun w : Pts (k + 1) => ∀ x' y, Rel (M := struct) (ρ w.2) w.1 y → Rel (M := struct) (ρ w.2) x' y → ¬¬ w.1 = x')
    (Firm.all (P := fun w : Pts (k + 2) => ∀ y, Rel (M := struct) (ρ w.2.2) w.2.1 y → Rel (M := struct) (ρ w.2.2) w.1 y → ¬¬ w.2.1 = w.1)
      (Firm.all (P := fun w : Pts (k + 3) => Rel (M := struct) (ρ w.2.2.2) w.2.2.1 w.1 → Rel (M := struct) (ρ w.2.2.2) w.2.1 w.1 → ¬¬ w.2.2.1 = w.2.1)
        ((firm_rel hρ Subst.id.snd.snd.snd View.fst.snd.snd .fst).imp ((firm_rel hρ Subst.id.snd.snd.snd View.fst.snd .fst).imp (firm_same View.fst.snd.snd View.fst.snd)))))
theorem firm_oneR : Firm fun v => OneR (M := struct) (ρ v) :=
  Firm.all (P := fun w : Pts (k + 1) => ∀ y y', Rel (M := struct) (ρ w.2) w.1 y → Rel (M := struct) (ρ w.2) w.1 y' → ¬¬ y = y')
    (Firm.all (P := fun w : Pts (k + 2) => ∀ y', Rel (M := struct) (ρ w.2.2) w.2.1 w.1 → Rel (M := struct) (ρ w.2.2) w.2.1 y' → ¬¬ w.1 = y')
      (Firm.all (P := fun w : Pts (k + 3) => Rel (M := struct) (ρ w.2.2.2) w.2.2.1 w.2.1 → Rel (M := struct) (ρ w.2.2.2) w.2.2.1 w.1 → ¬¬ w.2.1 = w.1)
        ((firm_rel hρ Subst.id.snd.snd.snd View.fst.snd.snd View.fst.snd).imp ((firm_rel hρ Subst.id.snd.snd.snd View.fst.snd.snd .fst).imp (firm_same View.fst.snd .fst)))))
include hα
theorem firm_dom : Firm fun v => IsDom (M := struct) (ρ v) (α v) :=
  Firm.all (P := fun w : Pts (k + 1) => Mem (M := struct) (α w.2) w.1 ↔ ¬¬ ∃ y, Rel (M := struct) (ρ w.2) w.1 y) ((firm_mem hα Subst.id.snd .fst).iff
    (Firm.ex (P := fun w : Pts (k + 2) => Rel (M := struct) (ρ w.2.2) w.2.1 w.1) (firm_rel hρ Subst.id.snd.snd View.fst.snd .fst)))
theorem firm_cdom : Firm fun v => IsCdom (M := struct) (ρ v) (α v) :=
  Firm.all (P := fun w : Pts (k + 1) => Mem (M := struct) (α w.2) w.1 ↔ ¬¬ ∃ x, Rel (M := struct) (ρ w.2) x w.1) ((firm_mem hα Subst.id.snd .fst).iff
    (Firm.ex (P := fun w : Pts (k + 2) => Rel (M := struct) (ρ w.2.2) w.1 w.2.1) (firm_rel hρ Subst.id.snd.snd .fst View.fst.snd)))
end
theorem firm_unit {k : Nat} {θ : Pts k → den (Ty.pred1 .ind)} (h : Fam θ) {y : Pts k → Pt} (hy : View y) : Firm fun v => ∀ x : Pt, Mem (M := struct) (θ v) x ↔ ¬¬ x = y v :=
  Firm.all (P := fun w : Pts (k + 1) => Mem (M := struct) (θ w.2) w.1 ↔ ¬¬ w.1 = y w.2) ((firm_mem h Subst.id.snd .fst).iff (firm_same .fst hy.snd))
theorem firm_at {k : Nat} (ρ : den (Ty.pred2 .ind .ind)) {θ : Pts k → den (Ty.pred1 .ind)} (h : Fam θ) {y : Pts k → Pt} (hy : View y) :
    Firm fun v => ∀ x : Pt, Mem (M := struct) (θ v) x ↔ Rel (M := struct) ρ x (y v) :=
  Firm.all (P := fun w : Pts (k + 1) => Mem (M := struct) (θ w.2) w.1 ↔ Rel (M := struct) ρ w.1 (y w.2)) ((firm_mem h Subst.id.snd .fst).iff (firm_rel (ρ := fun _ : Pts 0 => ρ) (fam_const _ ρ) .nil .fst hy.snd))
theorem firm_from {k : Nat} (ρ : den (Ty.pred2 .ind .ind)) {θ : Pts k → den (Ty.pred1 .ind)} (h : Fam θ) {x : Pts k → Pt} (hx : View x) :
    Firm fun v => ∀ y : Pt, Mem (M := struct) (θ v) y ↔ Rel (M := struct) ρ (x v) y :=
  Firm.all (P := fun w : Pts (k + 1) => Mem (M := struct) (θ w.2) w.1 ↔ Rel (M := struct) ρ (x w.2) w.1) ((firm_mem h Subst.id.snd .fst).iff (firm_rel (ρ := fun _ : Pts 0 => ρ) (fam_const _ ρ) .nil hx.snd .fst))
theorem dom_ext {ρ ρ' : den (Ty.pred2 .ind .ind)} {α α' : den (Ty.pred1 .ind)} (h : Eqv α α') (k : Eqv ρ ρ') (d : IsDom (M := struct) ρ α) : IsDom (M := struct) ρ' α' :=
  fun x => (h x).symm.trans ((d x).trans (not_congr (not_congr (exists_congr fun y => k x y))))
theorem cdom_ext {ρ ρ' : den (Ty.pred2 .ind .ind)} {α α' : den (Ty.pred1 .ind)} (h : Eqv α α') (k : Eqv ρ ρ') (d : IsCdom (M := struct) ρ α) : IsCdom (M := struct) ρ' α' :=
  fun y => (h y).symm.trans ((d y).trans (not_congr (not_congr (exists_congr fun x => k x y))))
theorem oneL_ext {ρ ρ' : den (Ty.pred2 .ind .ind)} (k : Eqv ρ ρ') (h : OneL (M := struct) ρ) : OneL (M := struct) ρ' := fun x x' y r r' => h x x' y ((k x y).mpr r) ((k x' y).mpr r')
theorem oneR_ext {ρ ρ' : den (Ty.pred2 .ind .ind)} (k : Eqv ρ ρ') (h : OneR (M := struct) ρ) : OneR (M := struct) ρ' := fun x y y' r r' => h x y y' ((k x y).mpr r) ((k x y').mpr r')

/-! ## D⃖ and ᗡ⃖ -/
/-- identity confined to α -/
def within (α : den (Ty.pred1 .ind)) : den (Ty.pred2 .ind .ind) := ⟨fun x y => (x : Pt) = y ∧ Mem (M := struct) α x, fun _ =>
  ⟨fun _ _ _ _ e e' => (e : _ = _) ▸ (e' : _ = _) ▸ Iff.rfl, fun _ x y hx hy => ((Firm.subst firm_eq (σ := fun v => ((x v, y v, ()) : Pts 2)) (.cons hx (.cons hy .nil))).and
    (firm_mem (α := fun _ : Pts 0 => α) (fam_const _ α) .nil hx)).not.not⟩⟩
theorem fam_within {k : Nat} {α : Pts k → den (Ty.pred1 .ind)} (h : Fam α) : Fam fun v => within (α v) :=
  ((Firm.subst firm_eq (σ := fun w : Pts (k + 2) => ((w.1, w.2.1, ()) : Pts 2)) (.cons .fst (.cons View.fst.snd .nil))).and (firm_mem h Subst.id.snd.snd .fst)).not.not
theorem within_dom (α : den (Ty.pred1 .ind)) : IsDom (M := struct) (within α) α := fun x => ⟨fun h c => c ⟨x, fun c => c ⟨rfl, h⟩⟩, fun h c => h fun ⟨_, h⟩ => h fun h => h.2 c⟩
theorem within_cdom (α : den (Ty.pred1 .ind)) : IsCdom (M := struct) (within α) α := fun x => ⟨fun h c => c ⟨x, fun c => c ⟨rfl, h⟩⟩, fun h c => h fun ⟨_, h⟩ => h fun ⟨e, h⟩ => h fun h => c (e ▸ h)⟩
/-- `λ = R̂(RDα)`, D being "the domain is" or "the converse domain is", is firm as a statement about α. -/
theorem firm_relata (D : den (Ty.pred2 .ind .ind) → den (Ty.pred1 .ind) → Prop) (h1 : ∀ α, D (within α) α) (h2 : ∀ {ρ α α'}, D ρ α → D ρ α' → Eqv α α') (h3 : ∀ {ρ α α'}, Eqv α α' → D ρ α → D ρ α')
    (lam : den (Ty.pred1 (Ty.pred2 .ind .ind))) {k : Nat} {α : Pts k → den (Ty.pred1 .ind)} (h : Fam α) : Firm fun v => ∀ ρ, D ρ (α v) ↔ ¬¬ struct.ap1 lam ρ :=
  have step {α α' : den (Ty.pred1 .ind)} (i : ¬¬ struct.ap1 lam (within α) → ¬¬ struct.ap1 lam (within α')) (s : ∀ ρ, D ρ α ↔ ¬¬ struct.ap1 lam ρ) : ∀ ρ, D ρ α' ↔ ¬¬ struct.ap1 lam ρ :=
    have e : Eqv α α' := h2 ((s _).mpr (i ((s _).mp (h1 α)))) (h1 α')
    fun ρ => (⟨h3 (Eqv.symm e), h3 e⟩ : D ρ α' ↔ D ρ α).trans (s ρ)
  fun c => app1_firm (fam_const _ lam) (fam_within h) fun ⟨n, i⟩ => c ⟨n, fun p hp v hv => ⟨step (i p hp v hv).mp, step (i p hp v hv).mpr⟩⟩

/-! ## The signs -/
theorem given_same : ∃ φ, Given (M := struct) (.rel I I) 𝐈ₖ φ := give2 _ (fun x y => (x : Pt) = y) (fun _ _ => holds_ident)
  (fun e e' h => (Eq.symm (α := Pt) e).trans (Eq.trans (α := Pt) h e')) fun _ x y hx hy => Firm.subst firm_eq (σ := fun v => ((x v, y v, ()) : Pts 2)) (.cons hx (.cons hy .nil))
theorem given_domain : ∃ φ, Given (M := struct) (.rel K L) 𝐃ₖ φ := give2 _ (fun α ρ => IsDom (M := struct) ρ α) PStruct.dom_val (fun h k => dom_ext h k) fun _ _ _ hα hρ => firm_dom hρ hα
theorem given_converse : ∃ φ, Given (M := struct) (.rel K L) ᗡₖ φ := give2 _ (fun α ρ => IsCdom (M := struct) ρ α) PStruct.cdom_val (fun h k => cdom_ext h k) fun _ _ _ hα hρ => firm_cdom hρ hα
theorem holds_dom (α : den (Ty.pred1 .ind)) (ρ : den (Ty.pred2 .ind .ind)) : holds (symHolds (Arg.app K α) 𝐃ₖ (Arg.app L ρ)) ↔ IsDom (M := struct) ρ α :=
  have ⟨_, d⟩ := given_domain
  (rel_of_given d (given_app K α) (given_app L ρ)).trans (PStruct.dom_val α ρ)
theorem holds_cdom (α : den (Ty.pred1 .ind)) (ρ : den (Ty.pred2 .ind .ind)) : holds (symHolds (Arg.app K α) ᗡₖ (Arg.app L ρ)) ↔ IsCdom (M := struct) ρ α :=
  have ⟨_, d⟩ := given_converse
  (rel_of_given d (given_app K α) (given_app L ρ)).trans (PStruct.cdom_val α ρ)
theorem given_iota : ∃ φ, Given (M := struct) (.rel K I) ιₖ φ := give2 _ (fun θ y => ∀ x : Pt, Mem (M := struct) θ x ↔ ¬¬ x = (y : Pt)) (fun θ y => PStruct.iota_val ident_ind given_same θ y)
  (fun e e' h x => (e x).symm.trans ((h x).trans ((show _ = _ from e') ▸ Iff.rfl))) fun _ _ _ hθ hy => firm_unit hθ hy
theorem given_ref (ρ : den (Ty.pred2 .ind .ind)) : ∃ φ, Given (M := struct) (.rel K I) (symReferents (Arg.app L ρ)) φ :=
  give2 _ (fun θ y => ∀ x, Mem (M := struct) θ x ↔ Rel (M := struct) ρ x y) (fun θ y => PStruct.ref_val ρ θ y)
    (fun e e' h x => (e x).symm.trans ((h x).trans ((show _ = _ from e') ▸ Iff.rfl))) fun _ _ _ hθ hy => firm_at ρ hθ hy
theorem given_rela (ρ : den (Ty.pred2 .ind .ind)) : ∃ φ, Given (M := struct) (.rel K I) (symRelata (Arg.app L ρ)) φ :=
  give2 _ (fun θ x => ∀ y, Mem (M := struct) θ y ↔ Rel (M := struct) ρ x y) (fun θ x => PStruct.rela_val ρ θ x)
    (fun e e' h y => (e y).symm.trans ((h y).trans ((show _ = _ from e') ▸ Iff.rfl))) fun _ _ _ hθ hx => firm_from ρ hθ hx
theorem signs : SimSigns struct where
  ident := ident_ind
  same := given_same
  dom := given_domain
  cdom := given_converse
  ofDom := give2 _ (fun lam α => ∀ ρ, IsDom (M := struct) ρ α ↔ ¬¬ struct.ap1 lam ρ)
    (fun lam α => eq_app.trans (forall_congr' fun ρ => iff_both (holds_dom α ρ) ((eqv_of_given L).cls lam ρ)))
    (fun e e' h ρ => (⟨dom_ext (Eqv.symm e') (Eqv.refl ρ), dom_ext e' (Eqv.refl ρ)⟩ : IsDom (M := struct) ρ _ ↔ IsDom (M := struct) ρ _).trans ((h ρ).trans (e ρ)))
    fun _ _ _ hlam hα => have ⟨c, h⟩ := hlam
      .congr (fun v => h v ▸ Iff.rfl) (firm_relata (fun ρ α => IsDom (M := struct) ρ α) within_dom (fun h h' x => (h x).trans (h' x).symm) (fun e => dom_ext e (Eqv.refl _)) c hα)
  ofCdom := give2 _ (fun lam α => ∀ ρ, IsCdom (M := struct) ρ α ↔ ¬¬ struct.ap1 lam ρ)
    (fun lam α => eq_app.trans (forall_congr' fun ρ => iff_both (holds_cdom α ρ) ((eqv_of_given L).cls lam ρ)))
    (fun e e' h ρ => (⟨cdom_ext (Eqv.symm e') (Eqv.refl ρ), cdom_ext e' (Eqv.refl ρ)⟩ : IsCdom (M := struct) ρ _ ↔ IsCdom (M := struct) ρ _).trans ((h ρ).trans (e ρ)))
    fun _ _ _ hlam hα => have ⟨c, h⟩ := hlam
      .congr (fun v => h v ▸ Iff.rfl) (firm_relata (fun ρ α => IsCdom (M := struct) ρ α) within_cdom (fun h h' x => (h x).trans (h' x).symm) (fun e => cdom_ext e (Eqv.refl _)) c hα)
  withDom α := give1 _ (fun ρ => IsDom (M := struct) ρ α) (holds_dom α) (fun e => dom_ext (Eqv.refl α) e) fun _ _ hρ => firm_dom hρ (fam_const _ α)
  withCdom α := give1 _ (fun ρ => IsCdom (M := struct) ρ α) (holds_cdom α) (fun e => cdom_ext (Eqv.refl α) e) fun _ _ hρ => firm_cdom hρ (fam_const _ α)
  iota := given_iota
  one := give1 _ (fun α => ¬¬ ∃ y : Pt, ∀ x : Pt, Mem (M := struct) α x ↔ ¬¬ x = y) (PStruct.one_val ident_ind given_same given_iota)
    (fun e h c => h fun ⟨y, h⟩ => c ⟨y, fun x => (e x).symm.trans (h x)⟩)
    fun k θ hθ => Firm.ex (P := fun w : Pts (k + 1) => ∀ x : Pt, Mem (M := struct) (θ w.2) x ↔ ¬¬ x = w.1) (firm_unit (fam_subst Subst.id.snd _ _ hθ) .fst)
  ref := given_ref
  rela := given_rela
  refs ρ γ := give1 _ (fun α => ¬¬ ∃ y, Mem (M := struct) γ y ∧ ∀ x, Mem (M := struct) α x ↔ Rel (M := struct) ρ x y) (fun α => PStruct.refs_val (given_ref ρ) α γ)
    (fun e h c => h fun ⟨y, m, h⟩ => c ⟨y, m, fun x => (e x).symm.trans (h x)⟩)
    fun k θ hθ => Firm.ex (P := fun w : Pts (k + 1) => Mem (M := struct) γ w.1 ∧ ∀ x : Pt, Mem (M := struct) (θ w.2) x ↔ Rel (M := struct) ρ x w.1)
      ((firm_mem (α := fun _ : Pts 0 => γ) (fam_const _ γ) .nil .fst).and (firm_at ρ (fam_subst Subst.id.snd _ _ hθ) .fst))
  relas ρ γ := give1 _ (fun α => ¬¬ ∃ x, Mem (M := struct) γ x ∧ ∀ y, Mem (M := struct) α y ↔ Rel (M := struct) ρ x y) (fun α => PStruct.relas_val (given_rela ρ) α γ)
    (fun e h c => h fun ⟨x, m, h⟩ => c ⟨x, m, fun y => (e y).symm.trans (h y)⟩)
    fun k θ hθ => Firm.ex (P := fun w : Pts (k + 1) => Mem (M := struct) γ w.1 ∧ ∀ y : Pt, Mem (M := struct) (θ w.2) y ↔ Rel (M := struct) ρ w.1 y)
      ((firm_mem (α := fun _ : Pts 0 => γ) (fam_const _ γ) .nil .fst).and (firm_from ρ (fam_subst Subst.id.snd _ _ hθ) .fst))
  at_ ρ y := ⟨⟨fun x => struct.ap2 ρ x y, fun _ => ⟨fun _ _ e => (e : _ = _) ▸ Iff.rfl, fun _ x hx => (prop2 ρ).2 _ x (fun _ => y) hx (.const y)⟩⟩, fun _ => Iff.rfl⟩
  from_ ρ x := ⟨⟨fun y => struct.ap2 ρ x y, fun _ => ⟨fun _ _ e => (e : _ = _) ▸ Iff.rfl, fun _ y hy => (prop2 ρ).2 _ (fun _ => x) y (.const x) hy⟩⟩, fun _ => Iff.rfl⟩
/-- Every predicative relation has a domain and a converse domain. -/
theorem has_dom (ρ : den (Ty.pred2 .ind .ind)) : ∃ γ, IsDom (M := struct) ρ γ :=
  ⟨⟨fun x => ¬¬ ∃ y, Rel (M := struct) ρ x y, fun _ => ⟨fun _ _ e => (e : _ = _) ▸ Iff.rfl, fun _ _ hx =>
    (Firm.ex (firm_rel (ρ := fun _ : Pts 0 => ρ) (fam_const _ ρ) .nil hx.snd .fst)).not.not⟩⟩, fun _ => ⟨fun h c => h fun h => h c, fun h c => c h⟩⟩
theorem has_cdom (ρ : den (Ty.pred2 .ind .ind)) : ∃ γ, IsCdom (M := struct) ρ γ :=
  ⟨⟨fun y => ¬¬ ∃ x, Rel (M := struct) ρ x y, fun _ => ⟨fun _ _ e => (e : _ = _) ▸ Iff.rfl, fun _ _ hy =>
    (Firm.ex (firm_rel (ρ := fun _ : Pts 0 => ρ) (fam_const _ ρ) .nil .fst hy.snd)).not.not⟩⟩, fun _ => ⟨fun h c => h fun h => h c, fun h c => c h⟩⟩
theorem oneOne_val (ρ : den (Ty.pred2 .ind .ind)) : holds ((𝟏ₖ ⟶ₖ 𝟏ₖ : Sym den (.cls L)) (Arg.app L ρ)) ↔ OneL (M := struct) ρ ∧ OneR (M := struct) ρ :=
  (signs.holds_oneOne ρ).trans ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨fun c => c (has_cdom ρ), h.1⟩, ⟨fun c => c (has_dom ρ), h.2⟩⟩⟩
theorem given_oneOne : ∃ φ, Given (M := struct) (.cls L) (𝟏ₖ ⟶ₖ 𝟏ₖ) φ := give1 _ _ oneOne_val (fun e h => ⟨oneL_ext e h.1, oneR_ext e h.2⟩) fun _ _ h => (firm_oneL h).and (firm_oneR h)
theorem given_left (α : den (Ty.pred1 .ind)) : ∃ φ, Given (M := struct) (.cls L) (fun R : Sym den L => symDesc (symFn (symRelata 𝐃ₖ) (Arg.app K α)) fun μ => symMem R μ) φ :=
  give1 _ _ (signs.holds_ofDom α) (fun e => dom_ext (Eqv.refl α) e) fun _ _ hρ => firm_dom hρ (fam_const _ α)
theorem given_right (β : den (Ty.pred1 .ind)) : ∃ φ, Given (M := struct) (.cls L) (fun R : Sym den L => symDesc (symFn (symRelata ᗡₖ) (Arg.app K β)) fun μ => symMem R μ) φ :=
  give1 _ _ (signs.holds_ofCdom β) (fun e => cdom_ext (Eqv.refl β) e) fun _ _ hρ => firm_cdom hρ (fam_const _ β)
/-- An intersection of two classes of relations is given if they are. -/
theorem given_inter {X Y : Sym den (.cls L)} {P Q : den (Ty.pred2 .ind .ind) → Prop} (hX : ∃ φ, Given (M := struct) (.cls L) X φ) (hY : ∃ φ, Given (M := struct) (.cls L) Y φ)
    (vX : ∀ ρ, holds (X (Arg.app L ρ)) ↔ P ρ) (vY : ∀ ρ, holds (Y (Arg.app L ρ)) ↔ Q ρ) (eP : ∀ {ρ ρ'}, Eqv ρ ρ' → P ρ → P ρ') (eQ : ∀ {ρ ρ'}, Eqv ρ ρ' → Q ρ → Q ρ')
    (fP : ∀ (j : Nat) (ρ : Pts j → den (Ty.pred2 .ind .ind)), Fam ρ → Firm fun v => P (ρ v)) (fQ : ∀ (j : Nat) (ρ : Pts j → den (Ty.pred2 .ind .ind)), Fam ρ → Firm fun v => Q (ρ v)) :
    (∀ ρ, holds (symInter X Y (Arg.app L ρ)) ↔ P ρ ∧ Q ρ) ∧ ∃ φ, Given (M := struct) (.cls L) (symInter X Y) φ :=
  have ⟨_, x⟩ := hX
  have ⟨_, y⟩ := hY
  have v (ρ) : holds (symInter X Y (Arg.app L ρ)) ↔ P ρ ∧ Q ρ :=
    struct.holds_and.trans (and_congr ((mem_of_given x (given_app L ρ)).trans (vX ρ)) ((mem_of_given y (given_app L ρ)).trans (vY ρ)))
  ⟨v, give1 _ _ v (fun e h => ⟨eP e h.1, eQ e h.2⟩) fun j ρ h => (fP j ρ h).and (fQ j ρ h)⟩
theorem given_both (α : den (Ty.pred1 .ind)) :
    (∀ ρ, holds (symInter (𝟏ₖ ⟶ₖ 𝟏ₖ) (fun R : Sym den L => symDesc (symFn (symRelata 𝐃ₖ) (Arg.app K α)) fun μ => symMem R μ) (Arg.app L ρ)) ↔
      (OneL (M := struct) ρ ∧ OneR (M := struct) ρ) ∧ IsDom (M := struct) ρ α) ∧
    ∃ φ, Given (M := struct) (.cls L) (symInter (𝟏ₖ ⟶ₖ 𝟏ₖ) fun R : Sym den L => symDesc (symFn (symRelata 𝐃ₖ) (Arg.app K α)) fun μ => symMem R μ) φ :=
  given_inter given_oneOne (given_left α) oneOne_val (signs.holds_ofDom α) (fun e h => ⟨oneL_ext e h.1, oneR_ext e h.2⟩) (fun e => dom_ext (Eqv.refl α) e)
    (fun _ _ h => (firm_oneL h).and (firm_oneR h)) fun _ _ hρ => firm_dom hρ (fam_const _ α)
theorem classes : SimClasses struct where
  oneOne := given_oneOne
  left := given_left
  right := given_right
  both α := (given_both α).2
  corr α β := (given_inter (given_both α).2 (given_right β) (given_both α).1 (signs.holds_ofCdom β) (fun e h => ⟨⟨oneL_ext e h.1.1, oneR_ext e h.1.2⟩, dom_ext (Eqv.refl α) e h.2⟩)
    (fun e => cdom_ext (Eqv.refl β) e) (fun _ _ h => ((firm_oneL h).and (firm_oneR h)).and (firm_dom h (fam_const _ α))) fun _ _ hρ => firm_cdom hρ (fam_const _ β)).2

/-! ## sm -/
/-- An exchange may be put before another. -/
theorem cut_comm (p q : Nat) (x : Pt) : cut p (cut q x) = cut q (cut p x) := match Nat.lt_or_ge (ht x) p, Nat.lt_or_ge (ht x) q with
  | .inl h, _ => (cut_lt ((ht_cut q x).symm ▸ h)).trans (congrArg (cut q) (cut_lt h).symm)
  | .inr _, .inl k => (congrArg (cut p) (cut_lt k)).trans (cut_lt ((ht_cut p x).symm ▸ k)).symm
  | .inr h, .inr k => (cut_ge ((ht_cut q x).symm ▸ h)).trans ((congrArg other ((cut_ge k).trans (cut_ge h).symm)).trans (cut_ge ((ht_cut p x).symm ▸ k)).symm)
theorem Pts.cut_comm (p q : Nat) : {k : Nat} → (v : Pts k) → (v.cut q).cut p = (v.cut p).cut q
  | 0, _ => rfl
  | _ + 1, v => pair_eq (Families.cut_comm p q v.1) (Pts.cut_comm p q v.2)
theorem Pts.Clear.turn {n p q : Nat} : {k : Nat} → {v : Pts k} → v.Clear n p → (v.cut q).Clear n p
  | 0, _, _ => trivial
  | _ + 1, v, h => ⟨h.1.elim (fun h => .inl ((ht_cut q v.1).symm ▸ h)) fun h => .inr ((ht_cut q v.1).symm ▸ h), h.2.turn⟩
/-- A firm statement about the individuals exchanged is a firm statement about the individuals. -/
theorem Firm.turn {k : Nat} {P : Pts k → Prop} (h : Firm P) (q : Nat) : Firm fun v => P (v.cut q) :=
  fun c => h fun ⟨n, h⟩ => c ⟨n, fun p hp v hv => (h p hp (v.cut q) hv.turn).trans (Pts.cut_comm p q v ▸ Iff.rfl)⟩
/-- ρ with the rows exchanged from the number q on -/
def turned (ρ : den (Ty.pred2 .ind .ind)) (q : Nat) : den (Ty.pred2 .ind .ind) := ⟨fun x y => struct.ap2 ρ (cut q x) (cut q y), fun _ =>
  ⟨fun _ _ _ _ e e' => (e : _ = _) ▸ (e' : _ = _) ▸ Iff.rfl, fun _ x y hx hy =>
    Firm.subst (Firm.turn (P := fun w : Pts 2 => Rel (M := struct) ρ w.1 w.2.1) ((prop2 ρ).2 2 (fun w => w.1) (fun w => w.2.1) .fst View.fst.snd) q)
      (σ := fun v => ((x v, y v, ()) : Pts 2)) (.cons hx (.cons hy .nil))⟩⟩
theorem turned_corr {ρ : den (Ty.pred2 .ind .ind)} {q : Nat} {α α' β β' : den (Ty.pred1 .ind)} (h : ∀ x : Pt, Mem (M := struct) α x ↔ Mem (M := struct) α' (cut q x))
    (h' : ∀ x : Pt, Mem (M := struct) β x ↔ Mem (M := struct) β' (cut q x)) (c : Corr (M := struct) ρ α β) : Corr (M := struct) (turned ρ q) α' β' where
  left := fun x x' y r r' => fun n => c.left (cut q x) (cut q x') (cut q y) r r' fun e => n (cut_eq.mpr e)
  right := fun x y y' r r' => fun n => c.right (cut q x) (cut q y) (cut q y') r r' fun e => n (cut_eq.mpr e)
  dom := fun x => (((h (cut q x)).trans (iff_of_eq (congrArg (fun z => Mem (M := struct) α' z) (cut_cut q x)))).symm.trans (c.dom (cut q x))).trans
    ⟨fun h n => h fun ⟨y, r⟩ => n ⟨cut q y, show Rel (M := struct) ρ (cut q x) (cut q (cut q y)) from (cut_cut q y).symm ▸ r⟩, fun h n => h fun ⟨y, r⟩ => n ⟨cut q y, r⟩⟩
  cdom := fun y => (((h' (cut q y)).trans (iff_of_eq (congrArg (fun z => Mem (M := struct) β' z) (cut_cut q y)))).symm.trans (c.cdom (cut q y))).trans
    ⟨fun h n => h fun ⟨x, r⟩ => n ⟨cut q x, show Rel (M := struct) ρ (cut q (cut q x)) (cut q y) from (cut_cut q x).symm ▸ r⟩, fun h n => h fun ⟨x, r⟩ => n ⟨cut q x, r⟩⟩
/-- If the exchange of v from p on makes v′ of it, and v is clear of a gap of n + n numbers, the members of α v become those of α v′ by the exchange from p + n on. -/
theorem exchanged {k n p : Nat} (hp : n ≤ p) {α : Pts k → den (Ty.pred1 .ind)} (h : ∀ p, n ≤ p → ∀ w : Pts (k + 1), w.Clear n p → (Mem (M := struct) (α w.2) w.1 ↔ Mem (M := struct) (α (w.cut p).2) (w.cut p).1))
    {v : Pts k} (hv : v.Clear (n + n) p) (z : Pt) : Mem (M := struct) (α v) z ↔ Mem (M := struct) (α (v.cut p)) (cut (p + n) z) :=
  match Nat.lt_or_ge (ht z) (p + n) with
  | .inl i => (h (p + n) (Nat.le_trans hp (Nat.le_add_right _ _)) (z, v) ⟨.inl i, hv.high.1⟩).trans
      (show Mem (M := struct) (α (v.cut (p + n))) _ ↔ _ from hv.high.2 ▸ Iff.rfl)
  | .inr i => (h p hp (z, v) ⟨.inr i, hv.less (Nat.le_add_right n n)⟩).trans
      (show Mem (M := struct) (α (v.cut p)) (cut p z) ↔ _ from ((cut_ge (Nat.le_trans (Nat.le_add_right _ _) i)).trans (cut_ge i).symm) ▸ Iff.rfl)
/-- α sm β is firm, for allowed families of α and β. -/
theorem firm_sim {k : Nat} {α β : Pts k → den (Ty.pred1 .ind)} (hα : Fam α) (hβ : Fam β) : Firm fun v => ¬¬ ∃ ρ, Corr (M := struct) ρ (α v) (β v) :=
  have hα : Firm fun w : Pts (k + 1) => Mem (M := struct) (α w.2) w.1 := hα
  have hβ : Firm fun w : Pts (k + 1) => Mem (M := struct) (β w.2) w.1 := hβ
  fun c => hα fun ⟨n, hα⟩ => hβ fun ⟨m, hβ⟩ => c ⟨n + m + (n + m), fun p hp _ hv =>
    have hp : n + m ≤ p := Nat.le_trans (Nat.le_add_right _ _) hp
    have a := exchanged hp (fun p hp w hw => hα p (Nat.le_trans (Nat.le_add_right _ _) hp) w (hw.less (Nat.le_add_right _ _))) hv
    have b := exchanged hp (fun p hp w hw => hβ p (Nat.le_trans (Nat.le_add_left _ _) hp) w (hw.less (Nat.le_add_left _ _))) hv
    have back {γ γ' : den (Ty.pred1 .ind)} (h : ∀ z : Pt, Mem (M := struct) γ z ↔ Mem (M := struct) γ' (cut (p + (n + m)) z)) (z : Pt) :
        Mem (M := struct) γ' z ↔ Mem (M := struct) γ (cut (p + (n + m)) z) := ((h _).trans ((cut_cut _ z).symm ▸ Iff.rfl)).symm
    ⟨fun h c => h fun ⟨_, h⟩ => c ⟨_, turned_corr a b h⟩, fun h c => h fun ⟨_, h⟩ => c ⟨_, turned_corr (back a) (back b) h⟩⟩⟩
theorem given_sim : ∃ φ, Given (M := struct) (.rel K K) 𝐬𝐦ₖ φ := give2 _ (fun α β => ¬¬ ∃ ρ, Corr (M := struct) ρ α β)
  (fun α β => struct.holds_ex.trans (not_congr (not_congr (exists_congr fun ρ => PStruct.mem_corr signs classes α β ρ))))
  (fun e e' h c => h fun ⟨ρ, h⟩ => c ⟨ρ, h.of e e'⟩) fun _ _ _ hα hβ => firm_sim hα hβ

/-! ## The counterexample -/
theorem firm_not_b0 {k : Nat} {x : Pts k → Pt} (hx : View x) : Firm fun v => ¬ x v = .b 0 := (Firm.subst firm_eq (σ := fun v => ((x v, .b 0, ()) : Pts 2)) (.cons hx (.cons (.const _) .nil))).not
theorem firm_ht : Firm fun v : Pts 1 => ht v.1 ≠ 0 := fun c => c ⟨0, fun p _ v _ => not_congr (iff_of_eq (congrArg (· = 0) (ht_cut p v.1).symm))⟩
theorem firm_next : Firm fun v : Pts 2 => v.2.1 = next v.1 := fun c => c ⟨1, fun _ _ _ hv => Rows.next_even hv.2.1⟩
/-- the relation to the next individual, and identity confined to those that are not b₀ -/
def nextRel : den (Ty.pred2 .ind .ind) := ⟨fun x y => (y : Pt) = next x, fun _ => ⟨fun _ _ _ _ e e' => (e : _ = _) ▸ (e' : _ = _) ▸ Iff.rfl,
  fun _ x y hx hy => (Firm.subst firm_next (σ := fun v => ((x v, y v, ()) : Pts 2)) (.cons hx (.cons hy .nil))).not.not⟩⟩
def sameRel : den (Ty.pred2 .ind .ind) := ⟨fun x y => (x : Pt) = y ∧ (x : Pt) ≠ .b 0, fun _ => ⟨fun _ _ _ _ e e' => (e : _ = _) ▸ (e' : _ = _) ▸ Iff.rfl,
  fun _ x y hx hy => ((Firm.subst firm_eq (σ := fun v => ((x v, y v, ()) : Pts 2)) (.cons hx (.cons hy .nil))).and (firm_not_b0 hx)).not.not⟩⟩
/-- all the individuals, all but b₀, and all but a₀ and b₀ -/
def all : den (Ty.pred1 .ind) := ⟨fun _ => True, fun _ => ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => .const _⟩⟩
def most : den (Ty.pred1 .ind) := ⟨fun x => (x : Pt) ≠ .b 0, fun _ => ⟨fun _ _ e => (e : _ = _) ▸ Iff.rfl, fun _ _ hx => (firm_not_b0 hx).not.not⟩⟩
def later : den (Ty.pred1 .ind) := ⟨fun x => ht x ≠ 0, fun _ => ⟨fun _ _ e => (e : _ = _) ▸ Iff.rfl,
  fun _ x hx => (Firm.subst firm_ht (σ := fun v => ((x v, ()) : Pts 1)) (.cons hx .nil)).not.not⟩⟩
theorem even_rel (ρ : den (Ty.pred2 .ind .ind)) : Even2 fun x y : Pt => Rel (M := struct) ρ x y :=
  fun c => (prop2 ρ).2 2 (fun w => w.1) (fun w => w.2.1) .fst View.fst.snd fun ⟨n, h⟩ => c ⟨n, fun p hp x y hx hy => h p hp (x, y, ()) ⟨hx, hy, trivial⟩⟩
theorem counterexample : PStruct.Counterexample struct all most later nextRel sameRel where
  signs := signs
  classes := classes
  sim := given_sim
  first := ⟨Rows.next_correlates.left, Rows.next_correlates.right, Rows.next_correlates.dom, Rows.next_correlates.cdom⟩
  second := ⟨Rows.same_correlates.left, Rows.same_correlates.right, Rows.same_correlates.dom, Rows.same_correlates.cdom⟩
  part := fun _ h c => h fun h => c fun e => h (e ▸ rfl)
  part' := fun _ _ c => c trivial
  none := fun ρ h => Rows.not_correlates (even_rel ρ) ⟨h.left, h.right, h.dom, h.cdom⟩
  none' := fun ρ h => Rows.not_correlates' (even_rel ρ) ⟨h.left, h.right, h.dom, h.cdom⟩
end Families

/-! ## What is not a theorem -/
section
variable (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, IndividualClasses (Sf V))
include hS
/-- ✱73·88, the Schröder-Bernstein theorem, is not a theorem for predicative classes of individuals; -/
theorem classes_fail_73_88 : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (Sf V) (prop_73_88 α β γ δ) := fun h =>
  Families.counterexample.false_73_88 (Families.sound (hS _) (h Families.den _ _ _ _))
/-- nor is ✱73·87, -/
theorem classes_fail_73_87 : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)), QThm (Sf V) (prop_73_87 R T) := fun h =>
  Families.counterexample.false_73_87 (Families.sound (hS _) (h Families.den _ _))
/-- nor ✱73·85, -/
theorem classes_fail_73_85 : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)), QThm (Sf V) (prop_73_85 R β) := fun h =>
  Families.counterexample.false_73_85 (Families.sound (hS _) (h Families.den _ _))
/-- nor ✱73·88 with the correlations written out. -/
theorem classes_fail_written : ¬ ∀ (V : Ty → Type) (R T : V (Ty.pred2 .ind .ind)) (α β γ δ : V (Ty.pred1 .ind)), QThm (Sf V) (written_73_88 R T α β γ δ) := fun h =>
  Families.counterexample.false_written (Families.sound (hS _) (h Families.den _ _ _ _ _ _))
end
/-- The first reading, matrices, with classes and relations of individuals for arguments -/
theorem first_reading_with_classes : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (withClasses (sysMatrices (V := V))) (prop_73_88 α β γ δ) :=
  classes_fail_73_88 _ fun _ => individualClasses_matrices
/-- The second, first-order functions of individuals, with the same -/
theorem second_reading_with_classes : ¬ ∀ (V : Ty → Type) (α β γ δ : V (Ty.pred1 .ind)), QThm (withClasses (sysOnIndividuals (V := V))) (prop_73_88 α β γ δ) :=
  classes_fail_73_88 _ fun _ => individualClasses_onIndividuals
end WithoutRed
end PM

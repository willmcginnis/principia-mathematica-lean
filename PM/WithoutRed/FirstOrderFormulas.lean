import PM.WithoutRed.Classes
import PM.WithoutRed.Periodic
/-!
  First-order formulas with places for individuals, classes and relations, for the structure of PM/WithoutRed/FirstOrderStruct.lean (docs/REDUCIBILITY_MAP_RELATIONS.md).

  The individuals come in pairs. The formulas are built by ∼, ∧ and (∃z), z being an individual, from `x = y`, from the statement that x and y are of one pair, and from `x ∈ α` and
  `xRy`, where x and y are places or given, and α and R places (`Fo`). If such formulas define what is put for the places, the result is again such a formula (`Fo.subst`).
-/
namespace PM
namespace WithoutRed
open QF
namespace FirstOrder
open Far (Eqv)
theorem Eqv.ex' {T : Type} {P Q : T → Prop} (h : ∀ y, Eqv (P y) (Q y)) : Eqv (∃ y, P y) (∃ y, Q y) :=
  ⟨fun c ⟨y, q⟩ => (h y).mp (fun p => c ⟨y, p⟩) q, fun c ⟨y, p⟩ => (h y).mpr (fun q => c ⟨y, q⟩) p⟩
/-- the individuals: two to each number -/
abbrev I : Type := Nat × Bool
-- No injectivity lemmas are generated in these files: none is used.
set_option genInjectivity false in
/-- what a place may bring into a formula: an individual, a class and a relation -/
structure Rv where
  p : I
  u : I → Prop
  w : I → I → Prop
def Rv.Same (r r' : Rv) : Prop := r.p = r'.p ∧ (∀ z, Eqv (r.u z) (r'.u z)) ∧ ∀ z w, Eqv (r.w z w) (r'.w z w)
theorem Rv.Same.refl (r : Rv) : r.Same r := ⟨rfl, fun _ => Eqv.refl _, fun _ _ => Eqv.refl _⟩
theorem Rv.Same.symm {r r' : Rv} (h : r.Same r') : r'.Same r := ⟨h.1.symm, fun z => (h.2.1 z).symm, fun z w => (h.2.2 z w).symm⟩
theorem Rv.Same.trans {r r' s : Rv} (h : r.Same r') (k : r'.Same s) : r.Same s := ⟨h.1.trans k.1, fun z => (h.2.1 z).trans (k.2.1 z), fun z w => (h.2.2 z w).trans (k.2.2 z w)⟩
/-- an individual alone -/
def pt (z : I) : Rv := ⟨z, fun _ => False, fun _ _ => False⟩
def cons {J : Type} (z : I) (r : J → Rv) : Option J → Rv
  | none => pt z
  | some j => r j
set_option genInjectivity false in
/-- a place or a given individual -/
inductive Tm (J : Type) where
  | const (c : I) : Tm J
  | var (j : J) : Tm J
def Tm.val {J : Type} : Tm J → (J → Rv) → I
  | .const c, _ => c
  | .var j, r => (r j).p
def Tm.map {J K : Type} (f : J → K) : Tm J → Tm K
  | .const c => .const c
  | .var j => .var (f j)
/-- the first-order functions of a system of values -/
inductive Fo : (J : Type) → ((J → Rv) → Prop) → Prop where
  | const {J : Type} (P : Prop) : Fo J fun _ => P
  | eq {J : Type} (s t : Tm J) : Fo J fun r => s.val r = t.val r
  | sim {J : Type} (s t : Tm J) : Fo J fun r => (s.val r).1 = (t.val r).1
  | un {J : Type} (j : J) (t : Tm J) : Fo J fun r => (r j).u (t.val r)
  | bin {J : Type} (j : J) (s t : Tm J) : Fo J fun r => (r j).w (s.val r) (t.val r)
  | neg {J : Type} {φ : (J → Rv) → Prop} : Fo J φ → Fo J fun r => ¬ φ r
  | and {J : Type} {φ χ : (J → Rv) → Prop} : Fo J φ → Fo J χ → Fo J fun r => φ r ∧ χ r
  | ex {J : Type} {φ : (Option J → Rv) → Prop} : Fo (Option J) φ → Fo J fun r => ∃ z, φ (cons z r)
  | congr {J : Type} {φ χ : (J → Rv) → Prop} : (∀ r, Eqv (φ r) (χ r)) → Fo J φ → Fo J χ
theorem Tm.val_same {J : Type} (t : Tm J) {r r' : J → Rv} (h : ∀ j, (r j).Same (r' j)) : t.val r = t.val r' := match t with
  | .const _ => rfl
  | .var j => (h j).1
theorem cons_same {J : Type} (z : I) {r r' : J → Rv} (h : ∀ j, (r j).Same (r' j)) : ∀ j, (cons z r j).Same (cons z r' j)
  | none => .refl _
  | some j => h j
theorem Fo.to {J : Type} {φ χ : (J → Rv) → Prop} (h : Fo J φ) (e : ∀ r, Eqv (φ r) (χ r)) : Fo J χ := .congr e h
theorem tr1 (P : I → Prop) {x y : I} (e : x = y) : Eqv (P x) (P y) := e ▸ Eqv.refl _
theorem tr2 (P : I → I → Prop) {x y z w : I} (e : x = y) (k : z = w) : Eqv (P x z) (P y w) := e ▸ k ▸ Eqv.refl _
theorem Fo.ext {J : Type} {φ : (J → Rv) → Prop} (h : Fo J φ) : ∀ {r r' : J → Rv}, (∀ j, (r j).Same (r' j)) → Eqv (φ r) (φ r') := by
  induction h with
  | const P => exact fun _ => Eqv.refl P
  | eq s t => exact fun h => .of ⟨fun e => (s.val_same h).symm.trans (e.trans (t.val_same h)), fun e => (s.val_same h).trans (e.trans (t.val_same h).symm)⟩
  | sim s t => exact fun h => .of ⟨fun e => (congrArg Prod.fst (s.val_same h)).symm.trans (e.trans (congrArg Prod.fst (t.val_same h))),
      fun e => (congrArg Prod.fst (s.val_same h)).trans (e.trans (congrArg Prod.fst (t.val_same h)).symm)⟩
  | un j t => exact fun h => ((h j).2.1 _).trans (tr1 _ (t.val_same h))
  | bin j s t => exact fun h => ((h j).2.2 _ _).trans (tr2 _ (s.val_same h) (t.val_same h))
  | neg _ ih => exact fun h => (ih h).neg
  | and _ _ ih1 ih2 => exact fun h => (ih1 h).and (ih2 h)
  | ex _ ih => exact fun h => Eqv.ex' fun z => ih (cons_same z h)
  | congr e _ ih => exact fun h => (e _).symm.trans ((ih h).trans (e _))
theorem Tm.val_map {J K : Type} (f : J → K) (t : Tm J) (r : K → Rv) : (t.map f).val r = t.val fun j => r (f j) := match t with
  | .const _ => rfl
  | .var _ => rfl
theorem Fo.map {J : Type} {φ : (J → Rv) → Prop} (h : Fo J φ) : ∀ {K : Type} (f : J → K), Fo K fun r => φ fun j => r (f j) := by
  induction h with
  | const P => exact fun _ => .const P
  | eq s t => exact fun f => .congr (fun r => .of (s.val_map f r ▸ t.val_map f r ▸ Iff.rfl)) (.eq (s.map f) (t.map f))
  | sim s t => exact fun f => .congr (fun r => .of (s.val_map f r ▸ t.val_map f r ▸ Iff.rfl)) (.sim (s.map f) (t.map f))
  | un j t => exact fun f => .congr (fun r => .of (t.val_map f r ▸ Iff.rfl)) (.un (f j) (t.map f))
  | bin j s t => exact fun f => .congr (fun r => .of (s.val_map f r ▸ t.val_map f r ▸ Iff.rfl)) (.bin (f j) (s.map f) (t.map f))
  | neg _ ih => exact fun f => .neg (ih f)
  | and _ _ ih1 ih2 => exact fun f => .and (ih1 f) (ih2 f)
  | ex h ih => exact fun f => (Fo.ex (ih (Option.map f))).to fun r => Eqv.ex' fun z => h.ext fun | none => .refl _ | some _ => .refl _
  | congr e _ ih => exact fun f => .congr (fun _ => e _) (ih f)
/-- an individual, a class and a relation that such formulas give for each system of values -/
def Df (K : Type) (ρ : (K → Rv) → Rv) : Prop := ∃ (t : Tm K) (θ : (Option K → Rv) → Prop) (β : (Option (Option K) → Rv) → Prop), Fo _ θ ∧ Fo _ β ∧
  ∀ r, (ρ r).p = t.val r ∧ (∀ z, Eqv ((ρ r).u z) (θ (cons z r))) ∧ ∀ z w, Eqv ((ρ r).w z w) (β (cons w (cons z r)))
theorem Df.var {K : Type} (j : K) : Df K fun r => r j :=
  ⟨.var j, _, _, .un (some j) (.var none), .bin (some (some j)) (.var (some none)) (.var none), fun _ => ⟨rfl, fun _ => Eqv.refl _, fun _ _ => Eqv.refl _⟩⟩
theorem Df.map {K K' : Type} {ρ : (K → Rv) → Rv} (h : Df K ρ) (f : K → K') : Df K' fun r => ρ fun k => r (f k) :=
  have ⟨t, _, _, h1, h2, h⟩ := h
  ⟨t.map f, _, _, h1.map (Option.map f), h2.map (Option.map (Option.map f)), fun r => ⟨(h _).1.trans (t.val_map f r).symm, fun z => ((h _).2.1 z).trans (h1.ext fun | none => .refl _ | some _ => .refl _),
    fun z w => ((h _).2.2 z w).trans (h2.ext fun | none => .refl _ | some none => .refl _ | some (some _) => .refl _)⟩⟩
theorem Df.point {K : Type} (c : I) : Df K fun _ => pt c := ⟨.const c, _, _, .const False, .const False, fun _ => ⟨rfl, fun _ => Eqv.refl _, fun _ _ => Eqv.refl _⟩⟩
def dflt : I := (0, false)
theorem Df.cls {K : Type} {θ : (Option K → Rv) → Prop} (h : Fo _ θ) : Df K fun r => ⟨dflt, fun z => θ (cons z r), fun _ _ => False⟩ :=
  ⟨.const dflt, _, _, h, .const False, fun _ => ⟨rfl, fun _ => Eqv.refl _, fun _ _ => Eqv.refl _⟩⟩
theorem Df.rel {K : Type} {β : (Option (Option K) → Rv) → Prop} (h : Fo _ β) : Df K fun r => ⟨dflt, fun _ => False, fun z w => β (cons w (cons z r))⟩ :=
  ⟨.const dflt, _, _, .const False, h, fun _ => ⟨rfl, fun _ => Eqv.refl _, fun _ _ => Eqv.refl _⟩⟩
theorem Df.congr {K : Type} {ρ ρ' : (K → Rv) → Rv} (e : ∀ r, (ρ' r).Same (ρ r)) (h : Df K ρ) : Df K ρ' :=
  have ⟨t, _, _, h1, h2, h⟩ := h
  ⟨t, _, _, h1, h2, fun r => ⟨(e r).1.trans (h r).1, fun z => ((e r).2.1 z).trans ((h r).2.1 z), fun z w => ((e r).2.2 z w).trans ((h r).2.2 z w)⟩⟩
theorem Df.to {K : Type} {ρ ρ' : (K → Rv) → Rv} (h : Df K ρ) (e : ∀ r, (ρ' r).Same (ρ r)) : Df K ρ' := .congr e h
theorem Fo.at_ {K : Type} {θ : (Option K → Rv) → Prop} (h : Fo _ θ) (t : Tm K) : Fo K fun r => θ (cons (t.val r) r) :=
  (Fo.ex (.and (.eq (.var none) (t.map some)) h)).to fun r =>
    have e (z : I) : (t.map some).val (cons z r) = t.val r := t.val_map some (cons z r)
    ⟨fun c p => c ⟨t.val r, (e _).symm, p⟩, fun c ⟨z, k, p⟩ => c (((k.trans (e z) : z = t.val r)) ▸ p)⟩
/-- What is put for the places of a first-order function by such formulas gives one again. -/
theorem Fo.subst' {J : Type} {φ : (J → Rv) → Prop} (h : Fo J φ) : ∀ (K : Type) (σ : J → (K → Rv) → Rv), (∀ j, Df K (σ j)) → Fo K fun r => φ fun j => σ j r := by
  have tm {J K : Type} (σ : J → (K → Rv) → Rv) (hσ : ∀ j, Df K (σ j)) (t : Tm J) : ∃ t' : Tm K, ∀ r, t.val (fun j => σ j r) = t'.val r := match t with
    | .const c => ⟨.const c, fun _ => rfl⟩
    | .var j => have ⟨t, _, _, _, _, h⟩ := hσ j; ⟨t, fun r => (h r).1⟩
  induction h with
  | const P => exact fun _ _ _ => .const P
  | eq s t => exact fun K σ hσ => have ⟨s', hs⟩ := tm σ hσ s; have ⟨t', ht⟩ := tm σ hσ t; .congr (fun r => .of (hs r ▸ ht r ▸ Iff.rfl)) (.eq s' t')
  | sim s t => exact fun K σ hσ => have ⟨s', hs⟩ := tm σ hσ s; have ⟨t', ht⟩ := tm σ hσ t; .congr (fun r => .of (hs r ▸ ht r ▸ Iff.rfl)) (.sim s' t')
  | un j t => exact fun K σ hσ => have ⟨t', ht⟩ := tm σ hσ t; have ⟨_, _, _, h1, _, h⟩ := hσ j; (h1.at_ t').to fun r => ((h r).2.1 _).symm.trans (tr1 _ (ht r).symm)
  | bin j s t => exact fun K σ hσ => have ⟨s', hs⟩ := tm σ hσ s; have ⟨t', ht⟩ := tm σ hσ t; have ⟨_, _, _, _, h2, h⟩ := hσ j
                                 ((h2.at_ (t'.map some)).at_ s').to fun r => (h2.ext (cons_same_at t' s' r)).trans (((h r).2.2 _ _).symm.trans (tr2 _ (hs r).symm (ht r).symm))
  | neg _ ih => exact fun K σ hσ => .neg (ih K σ hσ)
  | and _ _ ih1 ih2 => exact fun K σ hσ => .and (ih1 K σ hσ) (ih2 K σ hσ)
  | ex h ih => exact fun K σ hσ => (Fo.ex (ih (Option K) (fun | none => fun r => r none | some j => fun r => σ j fun k => r (some k)) fun | none => .var none | some j => (hσ j).map some)).to
                 fun r => Eqv.ex' fun z => h.ext fun | none => .refl _ | some _ => .refl _
  | congr e _ ih => exact fun K σ hσ => .congr (fun _ => e _) (ih K σ hσ)
where
  cons_same_at {K : Type} (t s : Tm K) (r : K → Rv) (j : Option (Option K)) :
      (cons ((t.map some).val (cons (s.val r) r)) (cons (s.val r) r) j).Same (cons (t.val r) (cons (s.val r) r) j) := match j with
    | none => (t.val_map some (cons (s.val r) r) : _ = t.val r) ▸ .refl _
    | some _ => .refl _
theorem Fo.subst {J K : Type} {φ : (J → Rv) → Prop} (h : Fo J φ) (σ : J → (K → Rv) → Rv) (hσ : ∀ j, Df K (σ j)) : Fo K fun r => φ fun j => σ j r := h.subst' K σ hσ
end FirstOrder
end WithoutRed
end PM

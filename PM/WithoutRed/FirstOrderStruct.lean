import PM.WithoutRed.FirstOrderFormulas
import PM.WithoutRed.EveryReading
/-!
  A structure in which the predicative functions of classes and relations of individuals are defined by first-order formulas (docs/REDUCIBILITY_MAP_RELATIONS.md).

  A class or a relation of individuals is there if a formula of PM/WithoutRed/FirstOrderFormulas.lean defines it, and a predicative function of classes and relations of individuals if
  such a formula with places for them defines it. What a system within the bound `IndividualClasses` (PM/WithoutRed/Classes.lean) proves is true here (`FirstOrder.sound`). The systems
  of the first and of the second reading, with classes and relations of individuals for the arguments of their predicative functions, are within it.
-/
namespace PM
namespace WithoutRed
open QF
namespace FirstOrder
open Far (Eqv)
set_option genInjectivity false in
/-- the values of a type; when two are the same; what one brings into a formula; when one may stand for another in a function that is given by a first-order formula for each
    value of its other arguments; and the individuals among them, if it is their type -/
structure Side where
  T : Type
  same : T → T → Prop
  raw : T → Rv
  fix : T → T → Prop
  ofI : Option (I → T)
def isZero : Nat → Bool
  | 0 => true
  | _ + 1 => false
def F1 (A : Side) (k : Nat) : Type := { f : A.T → Prop // k = 0 → (∀ x x', A.same x x' → Eqv (f x) (f x')) ∧
  ∀ x₀, ∃ ψ, Fo Unit ψ ∧ ∀ x, A.fix x₀ x → Eqv (f x) (ψ fun _ => A.raw x) }
def F2 (A B : Side) (k : Nat) : Type := { f : A.T → B.T → Prop // k = 0 → (∀ x x' y y', A.same x x' → B.same y y' → Eqv (f x y) (f x' y')) ∧
  ∀ x₀ y₀, ∃ ψ, Fo Bool ψ ∧ ∀ x y, A.fix x₀ x → B.fix y₀ y → Eqv (f x y) (ψ fun b => cond b (A.raw x) (B.raw y)) }
/-- Classes and relations of individuals, if predicative, bring themselves into a formula, and any may stand for any; a function of another type is given. -/
def side : Ty → Side
  | .ind => ⟨I, Eq, pt, fun _ _ => True, some id⟩
  | .fn1 a k => ⟨F1 (side a) k, fun f g => ∀ x, Eqv (f.1 x) (g.1 x),
      fun f => ⟨dflt, fun z => (side a).ofI.elim False fun i => cond (isZero k) (f.1 (i z)) False, fun _ _ => False⟩,
      fun f g => (side a).ofI.elim (∀ x, Eqv (f.1 x) (g.1 x)) fun _ => cond (isZero k) True (∀ x, Eqv (f.1 x) (g.1 x)), none⟩
  | .fn2 a b k => ⟨F2 (side a) (side b) k, fun f g => ∀ x y, Eqv (f.1 x y) (g.1 x y),
      fun f => ⟨dflt, fun _ => False, fun z w => (side a).ofI.elim False fun i => (side b).ofI.elim False fun j => cond (isZero k) (f.1 (i z) (j w)) False⟩,
      fun f g => (side a).ofI.elim (∀ x y, Eqv (f.1 x y) (g.1 x y)) fun _ => (side b).ofI.elim (∀ x y, Eqv (f.1 x y) (g.1 x y)) fun _ => cond (isZero k) True (∀ x y, Eqv (f.1 x y) (g.1 x y)), none⟩
def struct : PStruct := ⟨fun a => (side a).T, fun f x => f.1 x, fun f x y => f.1 x y⟩
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
abbrev C : Ty := Ty.pred1 .ind
abbrev L : Ty := Ty.pred2 .ind .ind
theorem high1 : (a : Ty) → (k : Nat) → (a = .ind ∧ k = 0) ∨ ∀ f g : den (.fn1 a k), (side (.fn1 a k)).fix f g → ∀ x, Eqv (f.1 x) (g.1 x)
  | .ind, 0 => .inl ⟨rfl, rfl⟩
  | .ind, _ + 1 => .inr fun _ _ h => h
  | .fn1 _ _, _ => .inr fun _ _ h => h
  | .fn2 _ _ _, _ => .inr fun _ _ h => h
theorem high2 : (a b : Ty) → (k : Nat) → (a = .ind ∧ b = .ind ∧ k = 0) ∨ ∀ f g : den (.fn2 a b k), (side (.fn2 a b k)).fix f g → ∀ x y, Eqv (f.1 x y) (g.1 x y)
  | .ind, .ind, 0 => .inl ⟨rfl, rfl, rfl⟩
  | .ind, .ind, _ + 1 => .inr fun _ _ h => h
  | .ind, .fn1 _ _, _ => .inr fun _ _ h => h
  | .ind, .fn2 _ _ _, _ => .inr fun _ _ h => h
  | .fn1 _ _, _, _ => .inr fun _ _ h => h
  | .fn2 _ _ _, _, _ => .inr fun _ _ h => h
theorem same_refl : (a : Ty) → (x : den a) → (side a).same x x
  | .ind, _ => rfl
  | .fn1 _ _, _ => fun _ => Eqv.refl _
  | .fn2 _ _ _, _ => fun _ _ => Eqv.refl _
theorem fix_refl : (a : Ty) → (x : den a) → (side a).fix x x
  | .ind, _ => trivial
  | .fn1 a k, _ => match a, k with
    | .ind, 0 => trivial
    | .ind, _ + 1 => fun _ => Eqv.refl _
    | .fn1 _ _, _ => fun _ => Eqv.refl _
    | .fn2 _ _ _, _ => fun _ => Eqv.refl _
  | .fn2 a b k, _ => match a, b, k with
    | .ind, .ind, 0 => trivial
    | .ind, .ind, _ + 1 => fun _ _ => Eqv.refl _
    | .ind, .fn1 _ _, _ => fun _ _ => Eqv.refl _
    | .ind, .fn2 _ _ _, _ => fun _ _ => Eqv.refl _
    | .fn1 _ _, _, _ => fun _ _ => Eqv.refl _
    | .fn2 _ _ _, _, _ => fun _ _ => Eqv.refl _
/-- What a fixed thing brings into a formula is given by a formula. -/
theorem raw_df {K : Type} : (a : Ty) → (x : den a) → Df K fun _ => (side a).raw x
  | .ind, x => .point x
  | .fn1 a k, f => match a, k, f with
    | .ind, 0, f => have ⟨_, hψ, e⟩ := (f.2 rfl).2 dflt
      (Df.cls (hψ.map fun _ => none)).to fun _ => ⟨rfl, fun z => e z trivial, fun _ _ => Eqv.refl _⟩
    | .ind, _ + 1, _ => .point dflt
    | .fn1 _ _, _, _ => .point dflt
    | .fn2 _ _ _, _, _ => .point dflt
  | .fn2 a b k, f => match a, b, k, f with
    | .ind, .ind, 0, f => have ⟨_, hψ, e⟩ := (f.2 rfl).2 dflt dflt
      (Df.rel (hψ.map fun b => cond b (some none) none)).to fun _ => ⟨rfl, fun _ => Eqv.refl _, fun z w => (e z w trivial trivial).trans (hψ.ext fun | true => .refl _ | false => .refl _)⟩
    | .ind, .ind, _ + 1, _ => .point dflt
    | .ind, .fn1 _ _, _, _ => .point dflt
    | .ind, .fn2 _ _ _, _, _ => .point dflt
    | .fn1 _ _, _, _, _ => .point dflt
    | .fn2 _ _ _, _, _, _ => .point dflt

theorem eqv_of_eq {P Q : Prop} (h : P = Q) : Eqv P Q := h ▸ Eqv.refl _
/-! ## Functions of the values for places -/
set_option genInjectivity false in
structure Pl (Γ : List Ty) where
  {a : Ty}
  i : Place Γ a
section
variable {Γ : List Ty} {a b : Ty}
def rawE (e : Env den Γ) : Pl Γ → Rv := fun p => (side p.a).raw (p.i.get e)
def FixE (e₀ e : Env den Γ) : Prop := ∀ (a : Ty) (i : Place Γ a), (side a).fix (i.get e₀) (i.get e)
def SameE (e e' : Env den Γ) : Prop := ∀ (a : Ty) (i : Place Γ a), (side a).same (i.get e) (i.get e')
/-- φ has the same value for the same things, and, for given functions of functions, it is a first-order function of the individuals, classes and relations. -/
def Good (φ : Env den Γ → Prop) : Prop := (∀ e e', SameE e e' → Eqv (φ e) (φ e')) ∧ ∀ e₀, ∃ ψ, Fo (Pl Γ) ψ ∧ ∀ e, FixE e₀ e → Eqv (φ e) (ψ (rawE e))
def GoodX (X : Env den Γ → den a) : Prop := (∀ e e', SameE e e' → (side a).same (X e) (X e')) ∧
  ∀ e₀, (∀ e, FixE e₀ e → (side a).fix (X e₀) (X e)) ∧ ∃ ρ, Df (Pl Γ) ρ ∧ ∀ e, FixE e₀ e → ((side a).raw (X e)).Same (ρ (rawE e))
theorem GoodX.spot {X : Env den Γ → den a} (h : Spot den Γ a X) : GoodX X := by
  cases h with
  | const c => exact ⟨fun _ _ _ => same_refl a c, fun _ => ⟨fun _ _ => fix_refl a c, _, raw_df a c, fun _ _ => .refl _⟩⟩
  | place i => exact ⟨fun _ _ h => h a i, fun _ => ⟨fun _ h => h a i, _, .var ⟨i⟩, fun _ _ => .refl _⟩⟩
theorem Good.const (P : Prop) : Good fun _ : Env den Γ => P := ⟨fun _ _ _ => Eqv.refl P, fun _ => ⟨_, .const P, fun _ _ => Eqv.refl P⟩⟩
theorem Good.neg {φ : Env den Γ → Prop} (h : Good φ) : Good fun e => ¬ φ e :=
  ⟨fun _ _ k => (h.1 _ _ k).neg, fun e₀ => have ⟨_, hψ, e⟩ := h.2 e₀; ⟨_, .neg hψ, fun _ k => (e _ k).neg⟩⟩
theorem Good.and {φ χ : Env den Γ → Prop} (h : Good φ) (k : Good χ) : Good fun e => φ e ∧ χ e :=
  ⟨fun _ _ l => (h.1 _ _ l).and (k.1 _ _ l), fun e₀ => have ⟨_, h1, e1⟩ := h.2 e₀; have ⟨_, h2, e2⟩ := k.2 e₀; ⟨_, .and h1 h2, fun _ l => (e1 _ l).and (e2 _ l)⟩⟩
theorem Good.congr {φ χ : Env den Γ → Prop} (e : ∀ x, Eqv (φ x) (χ x)) (h : Good φ) : Good χ :=
  ⟨fun _ _ k => (e _).symm.trans ((h.1 _ _ k).trans (e _)), fun e₀ => have ⟨_, hψ, k⟩ := h.2 e₀; ⟨_, hψ, fun _ l => (e _).symm.trans (k _ l)⟩⟩
theorem Good.app1 {k : Nat} {f : Env den Γ → den (.fn1 a k)} {x : Env den Γ → den a} (hf : GoodX f) (hx : GoodX x) (hk : (∃ c, ∀ e, x e = c) ∨ k = 0) : Good fun e => (f e).1 (x e) := by
  refine ⟨fun e e' h => (hf.1 _ _ h (x e)).trans (hk.elim (fun ⟨_, h⟩ => eqv_of_eq (congrArg (f e').1 ((h e).trans (h e').symm))) fun hk => ((f e').2 hk).1 _ _ (hx.1 _ _ h)), fun e₀ => ?_⟩
  have ⟨ff, ρ, hρ, hr⟩ := hf.2 e₀
  have ⟨fx, σ, hσ, hs⟩ := hx.2 e₀
  refine (high1 a k).elim (fun ⟨ha, h0⟩ => ?_) fun high => ?_
  · subst ha; subst h0
    exact ⟨_, (Fo.un (J := Bool) true (.var false)).subst (fun b => cond b ρ σ) (fun | true => hρ | false => hσ), fun e he => ((hr e he).2.1 (x e)).trans (tr1 _ (hs e he).1)⟩
  · exact hk.elim (fun ⟨c, h⟩ => ⟨_, .const ((f e₀).1 c), fun e he => (eqv_of_eq (congrArg (f e).1 (h e))).trans (high _ _ (ff e he) c).symm⟩) fun hk =>
      have ⟨_, hψ, e1⟩ := ((f e₀).2 hk).2 (x e₀)
      ⟨_, hψ.subst (fun _ => σ) (fun _ => hσ), fun e he => (high _ _ (ff e he) (x e)).symm.trans ((e1 _ (fx e he)).trans (hψ.ext fun _ => hs e he))⟩
theorem Good.app2 {k : Nat} {f : Env den Γ → den (.fn2 a b k)} {x : Env den Γ → den a} {y : Env den Γ → den b} (hf : GoodX f) (hx : GoodX x) (hy : GoodX y)
    (hk : ((∃ c, ∀ e, x e = c) ∧ ∃ c, ∀ e, y e = c) ∨ k = 0) : Good fun e => (f e).1 (x e) (y e) := by
  refine ⟨fun e e' h => (hf.1 _ _ h (x e) (y e)).trans (hk.elim (fun ⟨⟨_, h⟩, ⟨_, h'⟩⟩ => eqv_of_eq (_root_.congr (congrArg (f e').1 ((h e).trans (h e').symm)) ((h' e).trans (h' e').symm))) fun hk => ((f e').2 hk).1 _ _ _ _ (hx.1 _ _ h) (hy.1 _ _ h)), fun e₀ => ?_⟩
  have ⟨ff, ρ, hρ, hr⟩ := hf.2 e₀
  have ⟨fx, σ, hσ, hs⟩ := hx.2 e₀
  have ⟨fy, τ, hτ, ht⟩ := hy.2 e₀
  refine (high2 a b k).elim (fun ⟨ha, hb, h0⟩ => ?_) fun high => ?_
  · subst ha; subst hb; subst h0
    exact ⟨_, (Fo.bin (J := Option Bool) none (.var (some true)) (.var (some false))).subst (fun | none => ρ | some b => cond b σ τ) (fun | none => hρ | some true => hσ | some false => hτ),
      fun e he => ((hr e he).2.2 (x e) (y e)).trans (tr2 _ (hs e he).1 (ht e he).1)⟩
  · exact hk.elim (fun ⟨⟨c, h⟩, ⟨d, h'⟩⟩ => ⟨_, .const ((f e₀).1 c d), fun e he => (eqv_of_eq (_root_.congr (congrArg (f e).1 (h e)) (h' e))).trans (high _ _ (ff e he) c d).symm⟩) fun hk =>
      have ⟨_, hψ, e1⟩ := ((f e₀).2 hk).2 (x e₀) (y e₀)
      ⟨_, hψ.subst (fun b => cond b σ τ) (fun | true => hσ | false => hτ), fun e he => (high _ _ (ff e he) (x e) (y e)).symm.trans ((e1 _ _ (fx e he) (fy e he)).trans
        (hψ.ext fun | true => hs e he | false => ht e he))⟩
/-! ẑφ(z, …) and ẑŵφ(z, w, …) -/
def dropA : {a : Ty} → Place (.ind :: Γ) a → Option (Pl Γ)
  | _, .z => none
  | _, .s i => some ⟨i⟩
def dropB : {a : Ty} → Place (.ind :: Γ) a → Option (Option (Pl Γ))
  | _, .z => none
  | _, .s i => some (some ⟨i⟩)
def dropC : {a : Ty} → Place (.ind :: .ind :: Γ) a → Option (Option (Pl Γ))
  | _, .z => some none
  | _, .s i => dropB i
def drop1 (p : Pl (.ind :: Γ)) : Option (Pl Γ) := dropA p.i
def drop2 (p : Pl (.ind :: .ind :: Γ)) : Option (Option (Pl Γ)) := dropC p.i
def putA {K : Type} (k : K) (e : Env den Γ) : {a : Ty} → Place (.ind :: Γ) a → (K → Rv) → Rv
  | _, .z => fun r => r k
  | a, .s i => fun _ => (side a).raw (i.get e)
def putC (e : Env den Γ) : {a : Ty} → Place (.ind :: .ind :: Γ) a → (Bool → Rv) → Rv
  | _, .z => fun r => r true
  | _, .s i => putA false e i
def put1 (e : Env den Γ) (p : Pl (.ind :: Γ)) : (Unit → Rv) → Rv := putA () e p.i
def put2 (e : Env den Γ) (p : Pl (.ind :: .ind :: Γ)) : (Bool → Rv) → Rv := putC e p.i
theorem raw_drop1 (z : I) (e : Env den Γ) (p : Pl (.ind :: Γ)) : (rawE (Γ := .ind :: Γ) (z, e) p).Same (cons z (rawE e) (drop1 p)) :=
  have k : ∀ {a : Ty} (i : Place (.ind :: Γ) a), (rawE (Γ := .ind :: Γ) (z, e) ⟨i⟩).Same (cons z (rawE e) (dropA i)) := fun | .z => .refl _ | .s _ => .refl _
  k p.i
theorem raw_drop2 (z w : I) (e : Env den Γ) (p : Pl (.ind :: .ind :: Γ)) : (rawE (Γ := .ind :: .ind :: Γ) (z, w, e) p).Same (cons w (cons z (rawE e)) (drop2 p)) :=
  have k : ∀ {a : Ty} (i : Place (.ind :: Γ) a), (rawE (Γ := .ind :: Γ) (w, e) ⟨i⟩).Same (cons w (cons z (rawE e)) (dropB i)) := fun | .z => .refl _ | .s _ => .refl _
  have l : ∀ {a : Ty} (i : Place (.ind :: .ind :: Γ) a), (rawE (Γ := .ind :: .ind :: Γ) (z, w, e) ⟨i⟩).Same (cons w (cons z (rawE e)) (dropC i)) := fun | .z => .refl _ | .s i => k i
  l p.i
theorem raw_put1 (z : I) (e : Env den Γ) (p : Pl (.ind :: Γ)) : (rawE (Γ := .ind :: Γ) (z, e) p).Same (put1 e p fun _ => pt z) :=
  have k : ∀ {a : Ty} (i : Place (.ind :: Γ) a), (rawE (Γ := .ind :: Γ) (z, e) ⟨i⟩).Same (putA () e i fun _ => pt z) := fun | .z => .refl _ | .s _ => .refl _
  k p.i
theorem raw_put2 (z w : I) (e : Env den Γ) (p : Pl (.ind :: .ind :: Γ)) : (rawE (Γ := .ind :: .ind :: Γ) (z, w, e) p).Same (put2 e p fun b => cond b (pt z) (pt w)) :=
  have k : ∀ {a : Ty} (i : Place (.ind :: Γ) a), (rawE (Γ := .ind :: Γ) (w, e) ⟨i⟩).Same (putA false e i fun b => cond b (pt z) (pt w)) := fun | .z => .refl _ | .s _ => .refl _
  have l : ∀ {a : Ty} (i : Place (.ind :: .ind :: Γ) a), (rawE (Γ := .ind :: .ind :: Γ) (z, w, e) ⟨i⟩).Same (putC e i fun b => cond b (pt z) (pt w)) := fun | .z => .refl _ | .s i => k i
  l p.i
theorem putA_df {K : Type} (k : K) (e : Env den Γ) : {a : Ty} → (i : Place (.ind :: Γ) a) → Df K (putA k e i)
  | _, .z => .var k
  | _, .s _ => raw_df _ _
theorem put1_df (e : Env den Γ) (p : Pl (.ind :: Γ)) : Df Unit (put1 e p) := putA_df () e p.i
theorem put2_df (e : Env den Γ) (p : Pl (.ind :: .ind :: Γ)) : Df Bool (put2 e p) :=
  have l : ∀ {a : Ty} (i : Place (.ind :: .ind :: Γ) a), Df Bool (putC e i) := fun | .z => .var true | .s i => putA_df false e i
  l p.i
theorem fix1 {z z' : I} {e e' : Env den Γ} (h : FixE e e') : FixE (Γ := .ind :: Γ) (z, e) (z', e')
  | _, .z => trivial
  | _, .s i => h _ i
theorem fix2 {z z' w w' : I} {e e' : Env den Γ} (h : FixE e e') : FixE (Γ := .ind :: .ind :: Γ) (z, w, e) (z', w', e') := fix1 (Γ := .ind :: Γ) (fix1 h)
theorem same1 {z : I} {e e' : Env den Γ} (h : SameE e e') : SameE (Γ := .ind :: Γ) (z, e) (z, e')
  | _, .z => rfl
  | _, .s i => h _ i
theorem same2 {z w : I} {e e' : Env den Γ} (h : SameE e e') : SameE (Γ := .ind :: .ind :: Γ) (z, w, e) (z, w, e') := same1 (Γ := .ind :: Γ) (same1 h)
theorem fixE_refl (e : Env den Γ) : FixE e e := fun a i => fix_refl a (i.get e)
def clOf (φ : Env den (.ind :: Γ) → Prop) (h : Good φ) (e : Env den Γ) : den C := ⟨fun z => φ (z, e), fun _ => ⟨fun _ _ k => k ▸ Eqv.refl _, fun x₀ =>
  have ⟨_, hψ, e1⟩ := h.2 (x₀, e)
  ⟨_, hψ.subst (put1 e) (put1_df e), fun z _ => (e1 (z, e) (fix1 (fixE_refl e))).trans (hψ.ext (raw_put1 z e))⟩⟩⟩
theorem GoodX.cls {φ : Env den (.ind :: Γ) → Prop} (h : Good φ) : GoodX (clOf φ h) :=
  ⟨fun e e' k z => h.1 (z, e) (z, e') (same1 k), fun e₀ => ⟨fun _ _ => trivial,
    have ⟨_, hψ, e1⟩ := h.2 (dflt, e₀)
    ⟨_, Df.cls (hψ.map drop1), fun e he => ⟨rfl, fun z => (e1 (z, e) (fix1 he)).trans (hψ.ext (raw_drop1 z e)), fun _ _ => Eqv.refl _⟩⟩⟩⟩
def reOf (φ : Env den (.ind :: .ind :: Γ) → Prop) (h : Good φ) (e : Env den Γ) : den L := ⟨fun z w => φ (z, w, e), fun _ => ⟨fun _ _ _ _ k l => k ▸ l ▸ Eqv.refl _, fun x₀ y₀ =>
  have ⟨_, hψ, e1⟩ := h.2 (x₀, y₀, e)
  ⟨_, hψ.subst (put2 e) (put2_df e), fun z w _ _ => (e1 (z, w, e) (fix2 (fixE_refl e))).trans (hψ.ext (raw_put2 z w e))⟩⟩⟩
theorem GoodX.rel {φ : Env den (.ind :: .ind :: Γ) → Prop} (h : Good φ) : GoodX (reOf φ h) :=
  ⟨fun e e' k z w => h.1 (z, w, e) (z, w, e') (same2 k), fun e₀ => ⟨fun _ _ => trivial,
    have ⟨_, hψ, e1⟩ := h.2 (dflt, dflt, e₀)
    ⟨_, Df.rel (hψ.map drop2), fun e he => ⟨rfl, fun _ => Eqv.refl _, fun z w => (e1 (z, w, e) (fix2 he)).trans (hψ.ext (raw_drop2 z w e))⟩⟩⟩⟩
end
end FirstOrder
/-! ## What a system within the bound `IndividualClasses` proves is true there -/
namespace FirstOrder
open Far (Eqv)
variable {a b : Ty}
theorem ext1 (F : den (Ty.pred1 a)) {x y : den a} (h : (side a).same x y) : Eqv (F.1 x) (F.1 y) := (F.2 rfl).1 x y h
theorem ext2 (F : den (Ty.pred2 a b)) {x x' : den a} {y y' : den b} (h : (side a).same x x') (k : (side b).same y y') : Eqv (F.1 x y) (F.1 x' y') := (F.2 rfl).1 x x' y y' h k
theorem cls_iff (g : den .ind → QF den) (G : den C → QF den) (θ : den C) (hθ : ∀ z, holds (g z) ↔ θ.1 z)
    (hG : ∀ χ : den C, (∀ z, Eqv (θ.1 z) (χ.1 z)) → Eqv (holds (G θ)) (holds (G χ))) : Eqv (holds (cls g G)) (holds (G θ)) :=
  have e (z) : holds (iff (.app1 θ z) (g z)) := struct.holds_iff.mpr ⟨fun h => struct.stable _ fun c => h fun h => c ((hθ z).mpr h), fun h c => c ((hθ z).mp h)⟩
  ⟨fun c p => c (struct.holds_ex.mpr fun k => k ⟨θ, struct.holds_and.mpr ⟨e, p⟩⟩), fun c h => struct.holds_ex.mp h fun ⟨χ, h⟩ =>
    have H (z) := struct.holds_iff.mp ((struct.holds_and.mp h).1 z)
    (hG χ fun z => ⟨fun c p => c ((hθ z).mp ((H z).mp fun n => n p)), fun c p => (H z).mpr ((hθ z).mpr p) c⟩).mp c (struct.holds_and.mp h).2⟩
theorem rel_iff (g : den .ind → den .ind → QF den) (G : den L → QF den) (θ : den L) (hθ : ∀ z w, holds (g z w) ↔ θ.1 z w)
    (hG : ∀ χ : den L, (∀ z w, Eqv (θ.1 z w) (χ.1 z w)) → Eqv (holds (G θ)) (holds (G χ))) : Eqv (holds (rel g G)) (holds (G θ)) :=
  have e (z w) : holds (iff (.app2 θ z w) (g z w)) := struct.holds_iff.mpr ⟨fun h => struct.stable _ fun c => h fun h => c ((hθ z w).mpr h), fun h c => c ((hθ z w).mp h)⟩
  ⟨fun c p => c (struct.holds_ex.mpr fun k => k ⟨θ, struct.holds_and.mpr ⟨e, p⟩⟩), fun c h => struct.holds_ex.mp h fun ⟨χ, h⟩ =>
    have H (z w) := struct.holds_iff.mp ((struct.holds_and.mp h).1 z w)
    (hG χ fun z w => ⟨fun c p => c ((hθ z w).mp ((H z w).mp fun n => n p)), fun c p => (H z w).mpr ((hθ z w).mpr p) c⟩).mp c (struct.holds_and.mp h).2⟩
/-- There is a z for which φ(z, …). -/
theorem Good.ex {Γ : List Ty} {φ : Env den (.ind :: Γ) → Prop} (h : Good φ) : Good fun e : Env den Γ => ∃ z : I, φ (z, e) :=
  ⟨fun e e' k => Eqv.ex' fun z => h.1 (z, e) (z, e') (same1 k), fun e₀ => have ⟨_, hψ, e1⟩ := h.2 (dflt, e₀)
    ⟨_, .ex (hψ.map drop1), fun e he => Eqv.ex' fun z => (e1 (z, e) (fix1 he)).trans (hψ.ext (raw_drop1 z e))⟩⟩
theorem Good.all {Γ : List Ty} {φ : Env den (.ind :: Γ) → QF den} (h : Good fun e => holds (φ e)) : Good fun e : Env den Γ => holds (.all fun z : den .ind => φ (z, e)) :=
  h.neg.ex.neg.congr fun _ => .of ⟨fun k z => struct.stable _ fun c => k ⟨z, c⟩, fun k ⟨z, c⟩ => c (k z)⟩
/-- A matrix F{X}, as a function of what X depends on -/
theorem good_written {F : den a → QF den} (h : Written false F) : ∀ {Γ : List Ty} {X : Env den Γ → den a}, GoodX X → Good fun e => holds (F (X e)) := by
  induction h with
  | const p => intro _ _ _; exact .const _
  | atom _ _ => intro _ _ _; exact .const False
  | app1 f => intro _ _ hX; exact (Good.app1 (.spot (.const f)) hX (.inr rfl)).neg.neg
  | left f z => intro _ _ hX; exact (Good.app2 (.spot (.const f)) hX (.spot (.const z)) (.inr rfl)).neg.neg
  | right f z => intro _ _ hX; exact (Good.app2 (.spot (.const f)) (.spot (.const z)) hX (.inr rfl)).neg.neg
  | both f => intro _ _ hX; exact (Good.app2 (.spot (.const f)) hX hX (.inr rfl)).neg.neg
  | arg1 z => intro _ _ hX; exact (Good.app1 hX (.spot (.const z)) (.inl ⟨z, fun _ => rfl⟩)).neg.neg
  | arg2 z w => intro _ _ hX; exact (Good.app2 hX (.spot (.const z)) (.spot (.const w)) (.inl ⟨⟨z, fun _ => rfl⟩, ⟨w, fun _ => rfl⟩⟩)).neg.neg
  | neg _ ih => intro _ _ hX; exact (ih hX).neg
  | or _ _ ih1 ih2 => intro _ _ hX; exact ((ih1 hX).neg.and (ih2 hX).neg).neg
  | all hq => cases hq
theorem good_written2 {G : den a → den b → QF den} (h : Written2 false G) :
    ∀ {Γ : List Ty} {X : Env den Γ → den a} {Y : Env den Γ → den b}, GoodX X → GoodX Y → Good fun e => holds (G (X e) (Y e)) := by
  induction h with
  | fst h => intro _ _ _ hX _; exact good_written h hX
  | snd h => intro _ _ _ _ hY; exact good_written h hY
  | atom _ _ _ _ => intro _ _ _ _ _; exact .const False
  | app2 f => intro _ _ _ hX hY; exact (Good.app2 (.spot (.const f)) hX hY (.inr rfl)).neg.neg
  | swap f => intro _ _ _ hX hY; exact (Good.app2 (.spot (.const f)) hY hX (.inr rfl)).neg.neg
  | on1 => intro _ _ _ hX hY; exact (Good.app1 hX hY (.inr rfl)).neg.neg
  | on1' => intro _ _ _ hX hY; exact (Good.app1 hY hX (.inr rfl)).neg.neg
  | onL w => intro _ _ _ hX hY; exact (Good.app2 hX hY (.spot (.const w)) (.inr rfl)).neg.neg
  | onR w => intro _ _ _ hX hY; exact (Good.app2 hX (.spot (.const w)) hY (.inr rfl)).neg.neg
  | onB => intro _ _ _ hX hY; exact (Good.app2 hX hY hY (.inr rfl)).neg.neg
  | onL' w => intro _ _ _ hX hY; exact (Good.app2 hY hX (.spot (.const w)) (.inr rfl)).neg.neg
  | onR' w => intro _ _ _ hX hY; exact (Good.app2 hY (.spot (.const w)) hX (.inr rfl)).neg.neg
  | onB' => intro _ _ _ hX hY; exact (Good.app2 hY hX hX (.inr rfl)).neg.neg
  | neg _ ih => intro _ _ _ hX hY; exact (ih hX hY).neg
  | or _ _ ih1 ih2 => intro _ _ _ hX hY; exact ((ih1 hX hY).neg.and (ih2 hX hY).neg).neg
  | all hq => cases hq
/-- It does not tell apart things that are the same. -/
theorem written_same {F : den a → QF den} (h : Written false F) {x y : den a} (k : (side a).same x y) : Eqv (holds (F x)) (holds (F y)) :=
  (good_written h (Γ := [a]) (X := fun e => e.1) (.spot (.place .z))).1 (x, ()) (y, ()) fun | _, .z => k
theorem written2_same {G : den a → den b → QF den} (h : Written2 false G) {x x' : den a} {y y' : den b} (k : (side a).same x x') (l : (side b).same y y') :
    Eqv (holds (G x y)) (holds (G x' y')) :=
  (good_written2 h (Γ := [a, b]) (X := fun e => e.1) (Y := fun e => e.2.1) (.spot (.place .z)) (.spot (.place (.s .z)))).1 (x, y, ()) (x', y', ()) fun | _, .z => k | _, .s .z => l
theorem filler {Γ : List Ty} (A : Filler den Γ a) (h1 : ∀ φ, A.Cls φ → Good fun e => holds (φ e)) (h2 : ∀ φ, A.Rel φ → Good fun e => holds (φ e)) :
    ∃ X : Env den Γ → den a, GoodX X ∧ ∀ e (G : den a → QF den), (∀ y, (side a).same (X e) y → Eqv (holds (G (X e))) (holds (G y))) → Eqv (holds (A.put G e)) (holds (G (X e))) := by
  cases A with
  | spot X h => exact ⟨X, .spot h, fun _ _ _ => Eqv.refl _⟩
  | cls φ => exact ⟨clOf _ (h1 φ rfl), .cls _, fun e G hG => cls_iff _ G (clOf _ (h1 φ rfl) e) (fun _ => Iff.rfl) fun χ k => hG χ k⟩
  | rel φ => exact ⟨reOf _ (h2 φ rfl), .rel _, fun e G hG => rel_iff _ G (reOf _ (h2 φ rfl) e) (fun _ _ => Iff.rfl) fun χ k => hG χ k⟩
theorem good {Γ : List Ty} {φ : Env den Γ → QF den} (h : ClassForm true Γ φ) : Good fun e => holds (φ e) := by
  induction h with
  | const p _ => exact .const _
  | any _ _ _ => exact .const False
  | atom _ _ => exact .const False
  | app1 hf hx hk => exact (Good.app1 (.spot hf) (.spot hx) (hk.imp (fun ⟨c, h⟩ => ⟨c, fun e => congrFun h e⟩) id)).neg.neg
  | app2 hf hx hy hk => exact (Good.app2 (.spot hf) (.spot hx) (.spot hy) (hk.imp (fun ⟨⟨c, h⟩, ⟨d, h'⟩⟩ => ⟨⟨c, fun e => congrFun h e⟩, ⟨d, fun e => congrFun h' e⟩⟩) id)).neg.neg
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact (ih1.neg.and ih2.neg).neg
  | @one Γ a F A hF _ _ ih1 ih2 =>
    have ⟨X, hX, e⟩ := filler A ih1 ih2
    exact (Good.app1 (.spot hF) hX (.inr rfl)).neg.neg.congr fun x => (e x (fun y => .app1 (F x) y) fun y k => (ext1 (F x) k).neg.neg).symm
  | @two Γ a b F A B hF _ _ _ _ ih1 ih2 ih3 ih4 =>
    have ⟨X, hX, eA⟩ := filler A ih1 ih2
    have ⟨Y, hY, eB⟩ := filler B ih3 ih4
    have at_ (e) (x : den a) := eB e (fun y => .app2 (F e) x y) fun y k => (ext2 (F e) (same_refl _ x) k).neg.neg
    exact (Good.app2 (.spot hF) hX hY (.inr rfl)).neg.neg.congr fun e =>
      ((eA e (fun x => B.put (fun y => .app2 (F e) x y) e) fun x' k => (at_ e _).trans ((ext2 (F e) k (same_refl _ (Y e))).neg.neg.trans (at_ e x').symm)).trans (at_ e _)).symm
/-- What stands for the argument A of a formula with places for k individuals -/
theorem shape_good {k : Nat} (A : Shape den k a) {Γ : List Ty} {θ : Env den Γ → Vec den k} (hθ : ∀ i : Pos k, Spot den Γ .ind fun e => i.get (θ e))
    (h1 : ∀ φ, A.Cls φ → Good fun e : Env den (.ind :: Γ) => holds (φ (e.1, θ e.2))) (h2 : ∀ φ, A.Rel φ → Good fun e : Env den (.ind :: .ind :: Γ) => holds (φ (e.1, e.2.1, θ e.2.2))) :
    ∃ X : Env den Γ → den a, GoodX X ∧ ∀ e (G : den a → QF den), (∀ y, (side a).same (X e) y → Eqv (holds (G (X e))) (holds (G y))) → Eqv (holds (A.put G (θ e))) (holds (G (X e))) := by
  cases A with
  | term X h => exact ⟨fun e => X (θ e), .spot (match h with | .const c => .const c | .pos i => hθ i), fun _ _ _ => Eqv.refl _⟩
  | cls φ => exact ⟨clOf _ (h1 φ rfl), .cls _, fun e G hG => cls_iff _ G (clOf _ (h1 φ rfl) e) (fun _ => Iff.rfl) fun χ k => hG χ k⟩
  | rel φ => exact ⟨reOf _ (h2 φ rfl), .rel _, fun e G hG => rel_iff _ G (reOf _ (h2 φ rfl) e) (fun _ _ => Iff.rfl) fun χ k => hG χ k⟩
  | fixed c => exact ⟨fun _ => c, .spot (.const c), fun _ _ _ => Eqv.refl _⟩
/-- The formulas of `Mc true`, with quantifiers over individuals and statements about classes, are first-order functions of the individuals there. -/
theorem mc_good {q : Bool} {k : Nat} {φ : Vec den k → QF den} (h : Mc q k φ) :
    ∀ {Γ : List Ty} (θ : Env den Γ → Vec den k), (∀ i : Pos k, Spot den Γ .ind fun e => i.get (θ e)) → Good fun e => holds (φ (θ e)) := by
  have up {k : Nat} {Γ : List Ty} {θ : Env den Γ → Vec den k} (hθ : ∀ i : Pos k, Spot den Γ .ind fun e => i.get (θ e)) :
      ∀ i : Pos (k + 1), Spot den (.ind :: Γ) .ind fun e : Env den (.ind :: Γ) => i.get ((e.1, θ e.2) : Vec den (k + 1))
    | none => .place .z
    | some i => (hθ i).snd
  induction h with
  | const p => intro _ _ _; exact .const _
  | atom _ _ => intro _ _ _; exact .const False
  | app1 f i => intro _ _ hθ; exact (Good.app1 (.spot (.const f)) (.spot (hθ i)) (.inr rfl)).neg.neg
  | app2 f i j => intro _ _ hθ; exact (Good.app2 (.spot (.const f)) (.spot (hθ i)) (.spot (hθ j)) (.inr rfl)).neg.neg
  | left f i z => intro _ _ hθ; exact (Good.app2 (.spot (.const f)) (.spot (hθ i)) (.spot (.const z)) (.inr rfl)).neg.neg
  | right f z i => intro _ _ hθ; exact (Good.app2 (.spot (.const f)) (.spot (.const z)) (.spot (hθ i)) (.inr rfl)).neg.neg
  | neg _ ih => intro _ θ hθ; exact (ih θ hθ).neg
  | or _ _ ih1 ih2 => intro _ θ hθ; exact ((ih1 θ hθ).neg.and (ih2 θ hθ).neg).neg
  | all _ _ ih => intro Γ θ hθ; exact Good.all (ih (fun e : Env den (.ind :: Γ) => (e.1, θ e.2)) (up hθ))
  | @cls k φ F hF _ ih =>
    intro Γ θ hθ
    have g := ih (fun e : Env den (.ind :: Γ) => (e.1, θ e.2)) (up hθ)
    exact (good_written hF (.cls g)).congr fun e => (cls_iff _ F (clOf _ g e) (fun _ => Iff.rfl) fun χ k => written_same hF k).symm
  | @rel k φ F hF _ ih =>
    intro Γ θ hθ
    have g := ih (fun e : Env den (.ind :: .ind :: Γ) => (e.1, e.2.1, θ e.2.2)) (up (up hθ))
    exact (good_written hF (.rel g)).congr fun e => (rel_iff _ F (reOf _ g e) (fun _ _ => Iff.rfl) fun χ k => written_same hF k).symm
  | @two k a b G A B hG _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro Γ θ hθ
    have ⟨X, hX, eA⟩ := shape_good A hθ (fun φ h => ih1 φ h (fun e : Env den (.ind :: Γ) => (e.1, θ e.2)) (up hθ))
      fun φ h => ih2 φ h (fun e : Env den (.ind :: .ind :: Γ) => (e.1, e.2.1, θ e.2.2)) (up (up hθ))
    have ⟨Y, hY, eB⟩ := shape_good B hθ (fun φ h => ih3 φ h (fun e : Env den (.ind :: Γ) => (e.1, θ e.2)) (up hθ))
      fun φ h => ih4 φ h (fun e : Env den (.ind :: .ind :: Γ) => (e.1, e.2.1, θ e.2.2)) (up (up hθ))
    have at_ (e) (x : den a) := eB e (G x) fun y k => written2_same hG (same_refl _ x) k
    exact (good_written2 hG hX hY).congr fun e =>
      ((eA e (fun x => B.put (G x) (θ e)) fun x' k => (at_ e _).trans ((written2_same hG k (same_refl _ (Y e))).trans (at_ e x').symm)).trans (at_ e _)).symm
/-- What a system within the bound proves is true in the structure. -/
theorem sound {S : Sys den} (hS : IndividualClasses S) {p : QF den} (h : QThm S p) : holds p := by
  have nn (q : QF den) : holds q ↔ ¬¬ holds q := ⟨fun h k => k h, struct.stable q⟩
  have one_ {a : Ty} {φ : Env den [a] → QF den} (g : Good fun e => holds (φ e)) : ∃ f : den (Ty.pred1 a), ∀ x, holds (φ (x, ())) ↔ ¬¬ f.1 x :=
    ⟨⟨fun x => holds (φ (x, ())), fun _ => ⟨fun x x' h => g.1 (x, ()) (x', ()) fun | _, .z => h, fun x₀ => have ⟨_, hψ, e⟩ := g.2 (x₀, ())
      ⟨_, hψ.map fun _ => (), fun x hx => (e (x, ()) fun | _, .z => hx).trans (hψ.ext fun | ⟨.z⟩ => .refl _)⟩⟩⟩, fun _ => nn _⟩
  have two_ {a b : Ty} {φ : Env den [a, b] → QF den} (g : Good fun e => holds (φ e)) : ∃ f : den (Ty.pred2 a b), ∀ x y, holds (φ (x, y, ())) ↔ ¬¬ f.1 x y :=
    let i : Pl [a, b] → Bool := fun p => match p.i with | .z => true | .s _ => false
    ⟨⟨fun x y => holds (φ (x, y, ())), fun _ => ⟨fun x x' y y' h k => g.1 (x, y, ()) (x', y', ()) fun | _, .z => h | _, .s .z => k, fun x₀ y₀ => have ⟨_, hψ, e⟩ := g.2 (x₀, y₀, ())
      ⟨_, hψ.map i, fun x y hx hy => (e (x, y, ()) fun | _, .z => hx | _, .s .z => hy).trans (hψ.ext fun | ⟨.z⟩ => .refl _ | ⟨.s .z⟩ => .refl _)⟩⟩⟩, fun _ _ => nn _⟩
  refine struct.sound hS.fns.red (fun hc {a k} ψ hψ => ?_) (fun hc {a b k} ψ hψ => ?_) h
  · match k, hψ with
    | _ + 1, _ => exact ⟨⟨fun x => holds (ψ x), fun e => nomatch e⟩, fun _ => nn _⟩
    | 0, hψ =>
      have w (k : ∃ φ, ClassForm true [a] φ ∧ ψ = fun x => φ (x, ())) : ∃ f : den (Ty.pred1 a), ∀ x, holds (ψ x) ↔ ¬¬ f.1 x := by
        have ⟨φ, hφ, e⟩ := k
        subst e
        exact one_ (good hφ)
      exact (ind_or a).elim (fun e => by
        subst e
        exact (hS.one hc ψ hψ).elim (fun k => one_ (φ := fun e => ψ e.1) (mc_good k (fun e : Env den [.ind] => (e.1, ())) fun | none => .place .z)) w)
        fun ha => w (hS.fns.one hc ha ψ hψ)
  · match k, hψ with
    | _ + 1, _ => exact ⟨⟨fun x y => holds (ψ x y), fun e => nomatch e⟩, fun _ _ => nn _⟩
    | 0, hψ =>
      have w (k : ∃ φ, ClassForm true [a, b] φ ∧ ψ = fun x y => φ (x, y, ())) : ∃ f : den (Ty.pred2 a b), ∀ x y, holds (ψ x y) ↔ ¬¬ f.1 x y := by
        have ⟨φ, hφ, e⟩ := k
        subst e
        exact two_ (good hφ)
      exact (ind_or a).elim (fun e => (ind_or b).elim (fun e' => by
        subst e; subst e'
        exact (hS.two hc ψ hψ).elim (fun k => two_ (φ := fun e => ψ e.1 e.2.1) (mc_good k (fun e : Env den [.ind, .ind] => (e.1, e.2.1, ())) fun | none => .place .z | some none => .place (.s .z))) w)
        fun hb => w (hS.fns.two hc (fun _ => hb) ψ hψ)) fun ha => w (hS.fns.two hc (fun e => (ha e).elim) ψ hψ)
end FirstOrder
end WithoutRed
end PM

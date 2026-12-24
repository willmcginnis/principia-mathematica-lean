import PM.WithoutRed.Classes
import PM.WithoutRed.Closed
import PM.WithoutRed.LimitContexts
import PM.WithoutRed.NoProduct
/-!
  The first reading with classes and relations of individuals for arguments (docs/REDUCIBILITY_MAP_RELATIONS.md): what fails because functions of individuals have to be matrices too.

  The structures of PM/WithoutRed/Closed.lean (with m = true) serve there for `withContexts` and `withStatements`, and they serve here (`Closed.sound_classes`). In them a predicative
  function of a class α is built by ∼ and ∧ from propositions `x ∈ α` for given individuals x. If φ(z, α) is such a function of α for each z, and F! another, then F!{ẑφ(z, α)} is
  built from propositions φ(x, α), and so again from propositions `x ∈ α`. It is the same with relations, and with individuals beside them.

  `MatrixClasses S` says that S has neither ✱12·1 nor ✱12·11 and counts as predicative matrices and the formulas of `ClassForm` only. `firstFails% q` makes a proof that the
  proposition of q is no theorem of such a system from the one for `MatrixContexts`, which stands in the library (`not_X_contexts`) or is found by the map's program
  (scripts/reducibility_map/), with `Closed.sound_classes` in the place of `Closed.sound_contexts`.
-/
namespace PM
namespace WithoutRed
open QF
/-- S has neither ✱12·1 nor ✱12·11, and counts as predicative matrices, and formulas with classes and relations of individuals as arguments. -/
structure MatrixClasses {V : Ty → Type} (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ {a : Ty} (ψ : V a → QF V), S.style.adm1 0 ψ → ∃ φ, ClassForm true [a] φ ∧ ψ = fun x => φ (x, ())
  two : S.compr = true → ∀ {a b : Ty} (ψ : V a → V b → QF V), S.style.adm2 0 ψ → ∃ φ, ClassForm true [a, b] φ ∧ ψ = fun x y => φ (x, y, ())
/-- So it is with the system of the first reading and these formulas. -/
theorem matrixClasses_matrices {V : Ty → Type} : MatrixClasses (withClasses (sysMatrices (V := V))) :=
  ⟨rfl, fun _ _ _ h => h.elim (fun h => ⟨_, h.2.classForm (x := fun e : Env V [_] => e.1) (.place .z), rfl⟩) fun ⟨_, φ, k, e⟩ => ⟨φ, k.wide, e⟩,
    fun _ _ _ _ h => h.elim (fun h => ⟨_, h.2.classForm (x := fun e : Env V [_, _] => e.1) (y := fun e : Env V [_, _] => e.2.1) (.place .z) (.place (.s .z)), rfl⟩)
      fun ⟨_, φ, k, e⟩ => ⟨φ, k.wide, e⟩⟩
namespace Closed
open Far (Eqv)
variable {C : Choice}
-- No injectivity lemmas are generated: none is used, and Lean's would use an axiom.
set_option genInjectivity false in
/-- Values that depend on something of T: which functions of it are chosen, and which individuals depend on it in an allowed way. A chosen function of two such individuals is a chosen
    function of it. -/
structure Over (C : Choice) where
  T : Type
  K : (T → Prop) → Prop
  pts : (T → C.I) → Prop
  const : ∀ P : Prop, K fun _ => P
  congr : ∀ {g g' : T → Prop}, (∀ t, Eqv (g t) (g' t)) → K g → K g'
  neg : ∀ {g : T → Prop}, K g → K fun t => ¬ g t
  and : ∀ {g g' : T → Prop}, K g → K g' → K fun t => g t ∧ g' t
  fixed : ∀ {X : T → C.I} (z : C.I), (∀ t, X t = z) → pts X
  two : ∀ {ρ : C.I → C.I → Prop} {X Y : T → C.I}, C.two ρ → pts X → pts Y → K fun t => ρ (X t) (Y t)
/-- a value of the type a that depends on T in an allowed way -/
inductive Fam (W : Over C) : (a : Ty) → (W.T → den true C a) → Prop where
  | pt {X : W.T → den true C .ind} : W.pts (fun t => (X t).1) → Fam W .ind X
  | cls {X : W.T → den true C (Ty.pred1 .ind)} : (∀ Y, W.pts Y → W.K fun t => (X t).1 (Y t)) → Fam W (Ty.pred1 .ind) X
  | rel {X : W.T → den true C (Ty.pred2 .ind .ind)} : (∀ Y Z, W.pts Y → W.pts Z → W.K fun t => (X t).1 (Y t) (Z t)) → Fam W (Ty.pred2 .ind .ind) X
  | const {a : Ty} {X : W.T → den true C a} (c : den true C a) : (∀ t, X t = c) → Fam W a X
section
variable (hF : Fit C) {W : Over C} {a b : Ty}
/-- If all that settles g is chosen, so is g. -/
theorem Settled.over {T ι : Type} {val : ι → T → Prop} {g : T → Prop} (h : Settled val g) (θ : W.T → T) (p : ∀ i, W.K fun t => val i (θ t)) : W.K fun t => g (θ t) := by
  induction h with
  | const P => exact W.const P
  | val i => exact p i
  | neg _ ih => exact W.neg ih
  | and _ _ ih ih' => exact W.and ih ih'
  | congr e _ ih => exact W.congr (fun t => e (θ t)) ih
theorem eq_eqv {T : Type} {x y : T} (P : T → Prop) (e : x = y) : Eqv (P y) (P x) := e ▸ Eqv.refl _
include hF
theorem Over.one (W : Over C) {χ : C.I → Prop} {X : W.T → C.I} (h : C.one χ) (hX : W.pts X) : W.K fun t => χ (X t) := W.two (hF.fst h) hX hX
/-- a predicative function of such a value -/
theorem Fam.one {g : den true C a → Prop} (hg : One true C g) {X : W.T → den true C a} (hX : Fam W a X) : W.K fun t => g (X t) := by
  cases hX with
  | @pt X h => exact W.one hF (one_to hg) h
  | @cls X h => exact Settled.over (vals_cls _ hg) X fun z => h _ (W.fixed z fun _ => rfl)
  | @rel X h => exact Settled.over (vals_rel _ hg) X fun p => h _ _ (W.fixed p.1 fun _ => rfl) (W.fixed p.2 fun _ => rfl)
  | @const _ X c e => exact W.congr (fun t => eq_eqv g (e t)) (W.const (g c))
omit hF in
theorem pts_get {z : W.T → C.I} (h : W.pts z) : (i : Option C.I) → W.pts fun t => i.getD (z t)
  | none => h
  | some c => W.fixed c fun _ => rfl
/-- and of two -/
theorem Fam.two {g : den true C a → den true C b → Prop} (hg : Two true C g) (hl : ∀ y, One true C fun x => g x y) (hr : ∀ x, One true C (g x))
    {X : W.T → den true C a} {Y : W.T → den true C b} (hX : Fam W a X) (hY : Fam W b Y) : W.K fun t => g (X t) (Y t) := by
  cases hX with
  | @const _ X c e => exact W.congr (fun t => eq_eqv (fun x => g x (Y t)) (e t)) (hY.one hF (hr c))
  | @pt X h => cases hY with
    | @const _ Y c e => exact W.congr (fun t => eq_eqv (g (X t)) (e t)) (Fam.one hF (hl c) (.pt h))
    | @pt Y h' => exact W.two (two_to hg) h h'
    | @cls Y h' => exact Settled.over (hg.right rfl _ _ _ .mk .cls) (fun t => (X t, Y t)) fun
        | .inl i => h' _ (pts_get h i)
        | .inr χ => W.one hF χ.2 h
    | @rel Y h' => exact Settled.over (hg.right rfl _ _ _ .mk .rel) (fun t => (X t, Y t)) fun
        | .inl p => h' _ _ (pts_get h p.1) (pts_get h p.2)
        | .inr χ => W.one hF χ.2 h
  | @cls X h => cases hY with
    | @const _ Y c e => exact W.congr (fun t => eq_eqv (g (X t)) (e t)) (Fam.one hF (hl c) (.cls h))
    | @pt Y h' => exact Settled.over (hg.left rfl _ _ _ .cls .mk) (fun t => (X t, Y t)) fun
        | .inl i => h _ (pts_get h' i)
        | .inr χ => W.one hF χ.2 h'
    | @cls Y h' => exact Settled.over (hg.fns rfl _ _ _ _ .cls .cls) (fun t => (X t, Y t)) fun
        | .inl z => h _ (W.fixed z fun _ => rfl)
        | .inr z => h' _ (W.fixed z fun _ => rfl)
    | @rel Y h' => exact Settled.over (hg.fns rfl _ _ _ _ .cls .rel) (fun t => (X t, Y t)) fun
        | .inl z => h _ (W.fixed z fun _ => rfl)
        | .inr p => h' _ _ (W.fixed p.1 fun _ => rfl) (W.fixed p.2 fun _ => rfl)
  | @rel X h => cases hY with
    | @const _ Y c e => exact W.congr (fun t => eq_eqv (g (X t)) (e t)) (Fam.one hF (hl c) (.rel h))
    | @pt Y h' => exact Settled.over (hg.left rfl _ _ _ .rel .mk) (fun t => (X t, Y t)) fun
        | .inl p => h _ _ (pts_get h' p.1) (pts_get h' p.2)
        | .inr χ => W.one hF χ.2 h'
    | @cls Y h' => exact Settled.over (hg.fns rfl _ _ _ _ .rel .cls) (fun t => (X t, Y t)) fun
        | .inl p => h _ _ (W.fixed p.1 fun _ => rfl) (W.fixed p.2 fun _ => rfl)
        | .inr z => h' _ (W.fixed z fun _ => rfl)
    | @rel Y h' => exact Settled.over (hg.fns rfl _ _ _ _ .rel .rel) (fun t => (X t, Y t)) fun
        | .inl p => h _ _ (W.fixed p.1 fun _ => rfl) (W.fixed p.2 fun _ => rfl)
        | .inr p => h' _ _ (W.fixed p.1 fun _ => rfl) (W.fixed p.2 fun _ => rfl)
/-- f!x, where f too may depend on it; and f(x) for another f, if x does not -/
theorem Fam.app1 {k : Nat} {f : W.T → den true C (.fn1 a k)} {x : W.T → den true C a} (hf : Fam W (.fn1 a k) f) (hx : Fam W a x) (hk : (∃ c, ∀ t, x t = c) ∨ k = 0) :
    W.K fun t => (f t).1 (x t).1 := by
  cases hf with
  | @cls f h => cases hx with
    | @pt x h' => exact h _ h'
    | @const _ x c e => exact h (fun t => (x t).1) (W.fixed c.1 fun t => congrArg Subtype.val (e t))
  | @const _ f f₀ e => cases hk with
    | inl hk => exact have ⟨c, e'⟩ := hk; W.congr (fun t => by rw [e t, e' t]; exact Eqv.refl _) (W.const (f₀.1 c.1))
    | inr hk => subst hk; exact W.congr (fun t => by rw [e t]; exact Eqv.refl _) (hx.one hF (one_fn f₀))
theorem Fam.app2 {k : Nat} {f : W.T → den true C (.fn2 a b k)} {x : W.T → den true C a} {y : W.T → den true C b} (hf : Fam W (.fn2 a b k) f) (hx : Fam W a x) (hy : Fam W b y)
    (hk : ((∃ c, ∀ t, x t = c) ∧ ∃ c, ∀ t, y t = c) ∨ k = 0) : W.K fun t => (f t).1 (x t).1 (y t).1 := by
  cases hf with
  | @rel f h =>
    have p {z : W.T → den true C .ind} (hz : Fam W .ind z) : W.pts fun t => (z t).1 := by
      cases hz with
      | @pt z h => exact h
      | @const _ z c e => exact W.fixed c.1 fun t => congrArg Subtype.val (e t)
    exact h _ _ (p hx) (p hy)
  | @const _ f f₀ e => cases hk with
    | inl hk => exact have ⟨⟨c, e'⟩, ⟨d, e''⟩⟩ := hk; W.congr (fun t => by rw [e t, e' t, e'' t]; exact Eqv.refl _) (W.const (f₀.1 c.1 d.1))
    | inr hk => subst hk; exact W.congr (fun t => by rw [e t]; exact Eqv.refl _) (hx.two hF (two_fn f₀) (one_left f₀) (one_right f₀) hy)
end

/-! ## The formulas -/
section
variable {Γ : List Ty} {W : Over C}
def FamE (W : Over C) (e : W.T → Env (den true C) Γ) : Prop := ∀ (a : Ty) (i : Place Γ a), Fam W a fun t => i.get (e t)
theorem FamE.cons {a : Ty} {x : W.T → den true C a} {e : W.T → Env (den true C) Γ} (hx : Fam W a x) (he : FamE W e) : FamE (Γ := a :: Γ) W fun t => (x t, e t) := fun
  | _, .z => hx
  | _, .s i => he _ i
theorem famE_nil : FamE (Γ := []) W fun _ => () := fun _ i => nomatch i
theorem famE_const (e : Env (den true C) Γ) : FamE W fun _ => e := fun _ i => .const (i.get e) fun _ => rfl
theorem _root_.PM.WithoutRed.Spot.fam {a : Ty} {X : Env (den true C) Γ → den true C a} (h : Spot (den true C) Γ a X) {e : W.T → Env (den true C) Γ} (he : FamE W e) : Fam W a fun t => X (e t) := by
  cases h with
  | const c => exact .const c fun _ => rfl
  | place i => exact he _ i
/-- The formulas that define the class or the relation A give chosen functions. -/
abbrev Is1 {a : Ty} (A : Filler (den true C) Γ a) : Prop := ∀ φ, A.Cls φ → ∀ e, C.one fun z => holds (φ (pt z, e))
abbrev Is2 {a : Ty} (A : Filler (den true C) Γ a) : Prop := ∀ φ, A.Rel φ → ∀ e, C.two fun z w => holds (φ (pt z, pt w, e))
variable (hF : Fit C)
/-- what A is at these values for the places -/
def valOf : {a : Ty} → (A : Filler (den true C) Γ a) → Is1 A → Is2 A → Env (den true C) Γ → den true C a
  | _, .spot X _, _, _, e => X e
  | _, .cls φ, h, _, e => ⟨fun z : C.I => holds (φ (pt z, e)), fun _ => one_of (h φ rfl e)⟩
  | _, .rel φ, _, h, e => ⟨fun z w : C.I => holds (φ (pt z, pt w, e)), fun _ =>
      ⟨two_of (h φ rfl e), fun w => one_of (hF.left (h φ rfl e) w.1), fun z => one_of (hF.left (hF.swap (h φ rfl e)) z.1)⟩⟩
theorem put_valOf : {a : Ty} → (A : Filler (den true C) Γ a) → (a1 : Is1 A) → (a2 : Is2 A) → {g : den true C a → QF (den true C)} → One true C (fun x => holds (g x)) →
    (e : Env (den true C) Γ) → (holds (A.put g e) ↔ holds (g (valOf hF A a1 a2 e)))
  | _, .spot _ _, _, _, _, _, _ => Iff.rfl
  | _, .cls φ, a1, a2, _, h, e => holds_cls h (P := fun z => φ (z, e)) (valOf hF (.cls φ) a1 a2 e) fun _ => ⟨fun k c => c k, (struct true C).stable _⟩
  | _, .rel φ, a1, a2, _, h, e => holds_rel h (P := fun z w => φ (z, w, e)) (valOf hF (.rel φ) a1 a2 e) fun _ _ => ⟨fun k c => c k, (struct true C).stable _⟩
theorem valOf_fam {a : Ty} (A : Filler (den true C) Γ a) (a1 : Is1 A) (a2 : Is2 A) {e : W.T → Env (den true C) Γ} (he : FamE W e)
    (h1 : ∀ φ, A.Cls φ → ∀ e : W.T → Env (den true C) (.ind :: Γ), FamE W e → W.K fun t => holds (φ (e t)))
    (h2 : ∀ φ, A.Rel φ → ∀ e : W.T → Env (den true C) (.ind :: .ind :: Γ), FamE W e → W.K fun t => holds (φ (e t))) : Fam W a fun t => valOf hF A a1 a2 (e t) := by
  cases A with
  | spot X h => exact h.fam he
  | cls φ => exact .cls fun Y hY => h1 φ rfl (fun t => (pt (Y t), e t)) (he.cons (.pt hY))
  | rel φ => exact .rel fun Y Z hY hZ => h2 φ rfl (fun t => (pt (Y t), pt (Z t), e t)) ((he.cons (.pt hZ)).cons (.pt hY))
include hF
/-- one individual -/
abbrev over1 : Over C where
  T := C.I
  K := C.one
  pts X := (∀ x, X x = x) ∨ ∃ z, ∀ x, X x = z
  const := hF.const
  congr := hF.congr1
  neg := hF.neg1
  and := hF.and1
  fixed z h := .inr ⟨z, h⟩
  two {ρ _ _} h hX hY :=
    have to {x y x' y' : C.I} (e : x = x') (e' : y = y') : Eqv (ρ x' y') (ρ x y) := e ▸ e' ▸ Eqv.refl _
    match hX, hY with
    | .inl e, .inl e' => hF.congr1 (fun x => to (e x) (e' x)) (hF.both h)
    | .inl e, .inr ⟨z, e'⟩ => hF.congr1 (fun x => to (e x) (e' x)) (hF.left h z)
    | .inr ⟨z, e⟩, .inl e' => hF.congr1 (fun x => to (e x) (e' x)) (hF.left (hF.swap h) z)
    | .inr ⟨z, e⟩, .inr ⟨w, e'⟩ => hF.congr1 (fun x => to (e x) (e' x)) (hF.const (ρ z w))
/-- two individuals -/
abbrev over2 : Over C where
  T := C.I × C.I
  K g := C.two fun x y => g (x, y)
  pts X := (∀ x y, X (x, y) = x) ∨ (∀ x y, X (x, y) = y) ∨ ∃ z, ∀ x y, X (x, y) = z
  const P := hF.fst (hF.const P)
  congr e := hF.congr2 fun x y => e (x, y)
  neg := hF.neg2
  and := hF.and2
  fixed z h := .inr (.inr ⟨z, fun _ _ => h _⟩)
  two {ρ _ _} h hX hY :=
    have to {x y x' y' : C.I} (e : x = x') (e' : y = y') : Eqv (ρ x' y') (ρ x y) := e ▸ e' ▸ Eqv.refl _
    match hX, hY with
    | .inl e, .inl e' => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.fst (hF.both h))
    | .inl e, .inr (.inl e') => hF.congr2 (fun x y => to (e x y) (e' x y)) h
    | .inl e, .inr (.inr ⟨z, e'⟩) => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.fst (hF.left h z))
    | .inr (.inl e), .inl e' => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.swap h)
    | .inr (.inl e), .inr (.inl e') => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.swap (hF.fst (hF.both h)))
    | .inr (.inl e), .inr (.inr ⟨z, e'⟩) => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.swap (hF.fst (hF.left h z)))
    | .inr (.inr ⟨z, e⟩), .inl e' => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.fst (hF.left (hF.swap h) z))
    | .inr (.inr ⟨z, e⟩), .inr (.inl e') => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.swap (hF.fst (hF.left (hF.swap h) z)))
    | .inr (.inr ⟨z, e⟩), .inr (.inr ⟨w, e'⟩) => hF.congr2 (fun x y => to (e x y) (e' x y)) (hF.fst (hF.const (ρ z w)))
theorem fst_pt : Fam (over2 hF) .ind fun p : C.I × C.I => pt p.1 := .pt (.inl fun _ _ => rfl)
theorem snd_pt : Fam (over2 hF) .ind fun p : C.I × C.I => pt p.2 := .pt (.inr (.inl fun _ _ => rfl))
omit hF in
/-- classes or relations -/
abbrev overS {T ι : Type} (val : ι → T → Prop) : Over C where
  T := T
  K := Settled val
  pts X := ∃ z, ∀ t, X t = z
  const := .const
  congr := .congr
  neg := .neg
  and := .and
  fixed z h := ⟨z, h⟩
  two {ρ _ _} _ hX hY := have ⟨z, e⟩ := hX; have ⟨w, e'⟩ := hY
    .congr (fun t => by rw [e t, e' t]; exact Eqv.refl _) (.const (ρ z w))
/-- a class or a relation, and an individual -/
abbrev overM {T ι A : Type} (val : ι → C.I → A → Prop) (x : T → A) (z : T → C.I) : Over C where
  T := T
  K := Settled (valAt val x z)
  pts X := (∀ t, X t = z t) ∨ ∃ c, ∀ t, X t = c
  const := .const
  congr := .congr
  neg := .neg
  and := .and
  fixed c h := .inr ⟨c, h⟩
  two {ρ _ _} h hX hY :=
    have to {x y x' y' : C.I} (e : x = x') (e' : y = y') : Eqv (ρ x' y') (ρ x y) := e ▸ e' ▸ Eqv.refl _
    have at_ {χ : C.I → Prop} (hχ : C.one χ) : Settled (valAt val x z) fun t => χ (z t) := .val (Sum.inr (⟨χ, hχ⟩ : { χ // C.one χ }))
    match hX, hY with
    | .inl e, .inl e' => .congr (fun t => to (e t) (e' t)) (at_ (hF.both h))
    | .inl e, .inr ⟨c, e'⟩ => .congr (fun t => to (e t) (e' t)) (at_ (hF.left h c))
    | .inr ⟨c, e⟩, .inl e' => .congr (fun t => to (e t) (e' t)) (at_ (hF.left (hF.swap h) c))
    | .inr ⟨c, e⟩, .inr ⟨d, e'⟩ => .congr (fun t => to (e t) (e' t)) (.const (ρ c d))
/-- What a formula says of such values depends on T in an allowed way. -/
theorem form_over {Γ : List Ty} {φ : Env (den true C) Γ → QF (den true C)} (h : ClassForm true Γ φ) : ∀ (W : Over C) (e : W.T → Env (den true C) Γ), FamE W e →
    W.K fun t => holds (φ (e t)) := by
  -- the formulas that define a class or a relation give chosen functions
  have is1 {Γ : List Ty} {φ : Env (den true C) (.ind :: Γ) → QF (den true C)} (ih : ∀ (W : Over C) (e : W.T → Env (den true C) (.ind :: Γ)), FamE W e → W.K fun t => holds (φ (e t)))
      (e : Env (den true C) Γ) : C.one fun z => holds (φ (pt z, e)) := ih (over1 hF) (fun z => (pt z, e)) ((famE_const e).cons (.pt (.inl fun _ => rfl)))
  have is2 {Γ : List Ty} {φ : Env (den true C) (.ind :: .ind :: Γ) → QF (den true C)}
      (ih : ∀ (W : Over C) (e : W.T → Env (den true C) (.ind :: .ind :: Γ)), FamE W e → W.K fun t => holds (φ (e t))) (e : Env (den true C) Γ) :
      C.two fun z w => holds (φ (pt z, pt w, e)) :=
    ih (over2 hF) (fun p : C.I × C.I => (pt p.1, pt p.2, e)) (FamE.cons (fst_pt hF) (FamE.cons (snd_pt hF) (famE_const e)))
  have nn {W : Over C} {g : W.T → Prop} (h : W.K g) : W.K fun t => ¬¬ g t := W.neg (W.neg h)
  induction h with
  | const p _ => exact fun W _ _ => W.const _
  | any _ _ _ => exact fun W _ _ => W.const False
  | atom _ _ => exact fun W _ _ => W.const False
  | app1 hf hx hk => exact fun W e he => nn ((hf.fam he).app1 hF (hx.fam he) (hk.imp (fun ⟨c, h⟩ => ⟨c, fun t => by rw [h]⟩) id))
  | app2 hf hx hy hk => exact fun W e he => nn ((hf.fam he).app2 hF (hx.fam he) (hy.fam he)
      (hk.imp (fun ⟨⟨c, h⟩, ⟨d, h'⟩⟩ => ⟨⟨c, fun t => by rw [h]⟩, ⟨d, fun t => by rw [h']⟩⟩) id))
  | neg _ ih => exact fun W e he => W.neg (ih W e he)
  | or _ _ ih1 ih2 => exact fun W e he => W.neg (W.and (W.neg (ih1 W e he)) (W.neg (ih2 W e he)))
  | @one Γ a F A hf _ _ ih1 ih2 =>
    intro W e he
    have a1 : Is1 A := fun φ h => is1 (ih1 φ h)
    have a2 : Is2 A := fun φ h => is2 (ih2 φ h)
    have v := valOf_fam hF A a1 a2 he (fun φ h => ih1 φ h W) fun φ h => ih2 φ h W
    exact W.congr (fun t => (Eqv.of (put_valOf hF A a1 a2 (g := fun x => .app1 (F (e t)) x) (((one_fn (F (e t))).neg hF).neg hF) (e t))).symm) (nn ((hf.fam he).app1 hF v (.inr rfl)))
  | @two Γ a b F A B hf _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro W e he
    have a1 : Is1 A := fun φ h => is1 (ih1 φ h)
    have a2 : Is2 A := fun φ h => is2 (ih2 φ h)
    have b1 : Is1 B := fun φ h => is1 (ih3 φ h)
    have b2 : Is2 B := fun φ h => is2 (ih4 φ h)
    have v := valOf_fam hF A a1 a2 he (fun φ h => ih1 φ h W) fun φ h => ih2 φ h W
    have w := valOf_fam hF B b1 b2 he (fun φ h => ih3 φ h W) fun φ h => ih4 φ h W
    refine W.congr (fun t => (Eqv.of ?_).symm) (nn ((hf.fam he).app2 hF v w (.inr rfl)))
    have inner (x) := put_valOf hF B b1 b2 (g := fun y => .app2 (F (e t)) x y) (((one_right (F (e t)) x).neg hF).neg hF) (e t)
    exact (put_valOf hF A a1 a2 ((((one_left (F (e t)) (valOf hF B b1 b2 (e t))).neg hF).neg hF).congr hF fun x => (Eqv.of (inner x)).symm) (e t)).trans (inner _)

/-! ## The theorems are true there -/
omit hF in
/-- the class X t, at an individual that depends on t in an allowed way -/
theorem at_cls {T ι : Type} {val : ι → T → Prop} {z Y : T → C.I} (k : (∀ t, Y t = z t) ∨ ∃ c, ∀ t, Y t = c) (X : T → C.I → Prop)
    (h : ∀ i : Option C.I, Settled val fun t => X t (i.getD (z t))) : Settled val fun t => X t (Y t) :=
  k.elim (fun e => .congr (fun t => by rw [e t]; exact Eqv.refl _) (h none)) fun ⟨c, e⟩ => .congr (fun t => by rw [e t]; exact Eqv.refl _) (h (some c))
omit hF in
theorem at_rel {T ι : Type} {val : ι → T → Prop} {z Y Z : T → C.I} (k : (∀ t, Y t = z t) ∨ ∃ c, ∀ t, Y t = c) (l : (∀ t, Z t = z t) ∨ ∃ c, ∀ t, Z t = c)
    (X : T → C.I → C.I → Prop) (h : ∀ i : Option C.I × Option C.I, Settled val fun t => X t (i.1.getD (z t)) (i.2.getD (z t))) : Settled val fun t => X t (Y t) (Z t) :=
  k.elim (fun e => l.elim (fun e' => .congr (fun t => by rw [e t, e' t]; exact Eqv.refl _) (h (none, none))) fun ⟨d, e'⟩ => .congr (fun t => by rw [e t, e' t]; exact Eqv.refl _) (h (none, some d)))
    fun ⟨c, e⟩ => l.elim (fun e' => .congr (fun t => by rw [e t, e' t]; exact Eqv.refl _) (h (some c, none))) fun ⟨d, e'⟩ => .congr (fun t => by rw [e t, e' t]; exact Eqv.refl _) (h (some c, some d))
theorem form_one {a : Ty} {φ : Env (den true C) [a] → QF (den true C)} (h : ClassForm true [a] φ) : One true C fun x => holds (φ (x, ())) :=
  ⟨fun _ i _ => by cases i; exact form_over hF h (over1 hF) (fun x => (pt x, ())) (famE_nil.cons (.pt (.inl fun _ => rfl))), fun _ _ _ v => by
    cases v with
    | cls => exact form_over hF h (overS _) (fun x => (x, ())) (famE_nil.cons (.cls fun Y ⟨z, e⟩ => .congr (fun t => by rw [e t]; exact Eqv.refl _) (.val z)))
    | rel => exact form_over hF h (overS _) (fun x => (x, ())) (famE_nil.cons (.rel fun Y Z ⟨z, e⟩ ⟨w, e'⟩ => .congr (fun t => by rw [e t, e' t]; exact Eqv.refl _) (.val (z, w))))⟩
omit hF in
theorem famE_two {a b : Ty} {W : Over C} {x : W.T → den true C a} {y : W.T → den true C b} (hx : Fam W a x) (hy : Fam W b y) : FamE (Γ := [a, b]) W fun t => (x t, y t, ()) :=
  FamE.cons hx (FamE.cons hy famE_nil)
theorem form_two {a b : Ty} {φ : Env (den true C) [a, b] → QF (den true C)} (h : ClassForm true [a, b] φ) : Two true C (fun x y => holds (φ (x, y, ()))) ∧
    (∀ y, One true C fun x => holds (φ (x, y, ()))) ∧ ∀ x, One true C fun y => holds (φ (x, y, ())) := by
  refine ⟨⟨fun _ _ i i' _ _ => ?_, fun _ _ _ _ _ v v' => ?_, fun _ _ _ _ v e => ?_, fun _ _ _ _ e v => ?_⟩, fun y => ?_, fun x => ?_⟩
  · cases i; cases i'
    exact form_over hF h (over2 hF) (fun p : C.I × C.I => (pt p.1, pt p.2, ())) (famE_two (fst_pt hF) (snd_pt hF))
  · -- two functions of individuals
    have c {T ι : Type} {val : ι → T → Prop} {X : T → den true C (Ty.pred1 .ind)} (k : ∀ z, Settled val fun t => (X t).1 z) : Fam (overS (C := C) val) (Ty.pred1 .ind) X :=
      .cls fun Y ⟨z, e⟩ => .congr (fun t => by rw [e t]; exact Eqv.refl _) (k z)
    have r {T ι : Type} {val : ι → T → Prop} {X : T → den true C (Ty.pred2 .ind .ind)} (k : ∀ z w, Settled val fun t => (X t).1 z w) : Fam (overS (C := C) val) (Ty.pred2 .ind .ind) X :=
      .rel fun Y Z ⟨z, e⟩ ⟨w, e'⟩ => .congr (fun t => by rw [e t, e' t]; exact Eqv.refl _) (k z w)
    cases v with
    | cls => cases v' with
      | cls => exact form_over hF h (overS _) (fun p : den true C _ × den true C _ => (p.1, p.2, ())) (famE_two (c fun z => .val (Sum.inl z)) (c fun z => .val (Sum.inr z)))
      | rel => exact form_over hF h (overS _) (fun p : den true C _ × den true C _ => (p.1, p.2, ())) (famE_two (c fun z => .val (Sum.inl z)) (r fun z w => .val (Sum.inr (z, w))))
    | rel => cases v' with
      | cls => exact form_over hF h (overS _) (fun p : den true C _ × den true C _ => (p.1, p.2, ())) (famE_two (r fun z w => .val (Sum.inl (z, w))) (c fun z => .val (Sum.inr z)))
      | rel => exact form_over hF h (overS _) (fun p : den true C _ × den true C _ => (p.1, p.2, ())) (famE_two (r fun z w => .val (Sum.inl (z, w))) (r fun z w => .val (Sum.inr (z, w))))
  · -- a class or a relation, and an individual
    cases e
    cases v with
    | cls => exact form_over hF h (overM hF _ _ _) (fun p : den true C _ × den true C _ => (p.1, p.2, ())) (famE_two (.cls fun Y k => at_cls k (fun t : den true C _ × den true C _ => t.1.1) fun i => .val (Sum.inl i)) (.pt (.inl fun _ => rfl)))
    | rel => exact form_over hF h (overM hF _ _ _) (fun p : den true C _ × den true C _ => (p.1, p.2, ())) (famE_two (.rel fun Y Z k l => at_rel k l (fun t : den true C _ × den true C _ => t.1.1) fun i => .val (Sum.inl i)) (.pt (.inl fun _ => rfl)))
  · cases e
    cases v with
    | cls => exact form_over hF h (overM hF _ _ _) (fun p : den true C _ × den true C _ => (p.1, p.2, ())) (famE_two (.pt (.inl fun _ => rfl)) (.cls fun Y k => at_cls k (fun t : den true C _ × den true C _ => t.2.1) fun i => .val (Sum.inl i)))
    | rel => exact form_over hF h (overM hF _ _ _) (fun p : den true C _ × den true C _ => (p.1, p.2, ())) (famE_two (.pt (.inl fun _ => rfl)) (.rel fun Y Z k l => at_rel k l (fun t : den true C _ × den true C _ => t.2.1) fun i => .val (Sum.inl i)))
  · exact form_one hF (φ := fun e => φ (e.1, y, ())) (h.at' y)
  · exact form_one hF (φ := fun e => φ (x, e.1, ())) (h.comp (fun e : Env (den true C) [b] => (x, e.1, ())) fun
      | .z => .const x
      | .s .z => .place .z)
/-- Every theorem is true there of a system whose predicative functions are matrices, and formulas with classes and relations of individuals as arguments. -/
theorem sound_classes {S : Sys (den true C)} (hS : MatrixClasses S) {p : QF (den true C)} (h : QThm S p) : holds p :=
  sound_of hF hS.red (fun hc {a} ψ hψ => by obtain ⟨φ, k, e⟩ := hS.one hc ψ hψ; subst e; exact form_one hF k)
    (fun hc {a b} ψ hψ => by obtain ⟨φ, k, e⟩ := hS.two hc ψ hψ; subst e; exact form_two hF k) h
theorem refute_classes {S : Sys (den true C)} (hS : MatrixClasses S) {e p : QF (den true C)} (h : QThm (sysBuilt false) (imp e (.neg p))) (he : holds e)
    (hp : QThm S p) : False := absurd hF (sound_classes hF hS) h he hp
end
end Closed
end WithoutRed
end PM

namespace PM
namespace WithoutRed
open QF
namespace LimitContexts
theorem refute_classes {S : Sys den} (hS : MatrixClasses S) {e p : QF den} (he : holds e) (h : QThm (sysBuilt false) (imp e (.neg p))) (hp : QThm S p) : False :=
  Closed.refute_classes NoImage.fit hS h he hp
end LimitContexts
end WithoutRed
end PM
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
/-- the same proof, for the wider bound -/
def forClassesToo (e : Expr) : Expr := e.replace fun
  | .const n ls =>
    if n == ``MatrixContexts then some (.const ``MatrixClasses ls)
    else if n == ``Closed.refute_contexts then some (.const ``Closed.refute_classes ls)
    else if n == ``LimitContexts.refute then some (.const ``LimitContexts.refute_classes ls)
    else none
  | _ => none
/-- the proof that c is no theorem of a system whose predicative functions are matrices, and formulas with classes and relations of individuals as arguments -/
def firstFails (c : Name) : MetaM Expr := do
  let base := `PM.WithoutRed ++ .mkSimple s!"not_{c.getString!.drop 1}"
  let env ← getEnv
  let both := base.appendAfter "_either"
  let one := base.appendAfter "_contexts"
  if env.contains both then
    let some v := (← getConstInfo both).value? (allowOpaque := true) | throwError "no proof: {both}"
    unless v.isAppOfArity ``And.intro 4 do throwError "not a pair: {both}"
    return forClassesToo v.appArg!
  if env.contains one then
    let some v := (← getConstInfo one).value? (allowOpaque := true) | throwError "no proof: {one}"
    return forClassesToo v
  let (_, _, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| LimitR.fails c
  return forClassesToo (inContexts pf)
elab "firstFails% " c:ident : term => do firstFails (← realizeGlobalConstNoOverloadWithInfo c)
end SpareRed

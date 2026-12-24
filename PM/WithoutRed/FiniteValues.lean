import PM.WithoutRed.WithClasses
/-!
  A structure in which a predicative function of classes depends, near each argument, on finitely many values of it (docs/REDUCIBILITY_MAP_RELATIONS.md).

  The individuals are the natural numbers, and every class and every relation of them is there. Two classes are near each other to the degree n if the same numbers below n belong to
  both. A predicative function of a class has the same value for this class and for all that are near enough to it, so that it depends there on finitely many of its members; and so
  it is with predicative functions of relations and of two arguments. The formulas of `ClassForm` (PM/WithoutRed/Classes.lean) define such functions. So what a system within the
  bound `ClassesOnly` proves is true here (`FiniteValues.sound`). But whether a class is Λ depends on all numbers. So `α = Λ` is not given here, nor are D, ᗡ, C and F, nor R⃗, R⃖
  and R_∈ for any R; and propositions that need one of them are false.

  `falls% q [c₁, c₂, …] n` makes from this a proof that the proposition of q is no theorem of such a system. The numbers c₁, c₂, … give values to the letters of q for functions: 1
  what is true of everything, 0 what is true of nothing, 2 the relation of equals or the class with one member. It proves by the rules of logic that the proposition is false for
  these values, from facts that are true here; n says which facts it uses. The map's program (scripts/reducibility_map/) does so for every proposition concerned, with the values and
  the n that are listed there.
-/
namespace PM
namespace WithoutRed
open QF
/-! ## A structure in which a function of classes depends on finitely many values of its argument -/
namespace FiniteValues
open Far (Eqv Full)
set_option genInjectivity false in
/-- which values of a type are taken, and when two of them are near each other, to the degree n -/
structure Side (T : Type) where
  ok : T → Prop
  near : Nat → T → T → Prop
/-- an individual below n; and for other types any value -/
def small : (a : Ty) → Nat → Full a → Prop
  | .ind, n, x => Nat.lt x n
  | .fn1 _ _, _, _ => True
  | .fn2 _ _ _, _, _ => True
/-- Two functions are near each other if they have the same values for the individuals below n. A predicative function has the same value for all that is near enough to a given argument. -/
def side : (a : Ty) → Side (Full a)
  | .ind => ⟨fun _ => True, fun _ => Eq⟩
  | .fn1 a k => ⟨fun f => k = 0 → ∀ x₀ : { x // (side a).ok x }, ¬¬ ∃ n, ∀ x : { x // (side a).ok x }, (side a).near n x₀.1 x.1 → Eqv (f x₀.1) (f x.1),
      fun n f g => ∀ x : { x // (side a).ok x }, small a n x.1 → Eqv (f x.1) (g x.1)⟩
  | .fn2 a b k => ⟨fun f => k = 0 → ∀ (x₀ : { x // (side a).ok x }) (y₀ : { y // (side b).ok y }), ¬¬ ∃ n, ∀ (x : { x // (side a).ok x }) (y : { y // (side b).ok y }),
        (side a).near n x₀.1 x.1 → (side b).near n y₀.1 y.1 → Eqv (f x₀.1 y₀.1) (f x.1 y.1),
      fun n f g => ∀ (x : { x // (side a).ok x }) (y : { y // (side b).ok y }), small a n x.1 → small b n y.1 → Eqv (f x.1 y.1) (g x.1 y.1)⟩
def struct : PStruct := ⟨fun a => { x : Full a // (side a).ok x }, fun f x => f.1 x.1, fun f x y => f.1 x.1 y.1⟩
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
variable {a b : Ty}
def Near (n : Nat) (x y : den a) : Prop := (side a).near n x.1 y.1
def Small (n : Nat) (x : den a) : Prop := small a n x.1
theorem small_mono : {a : Ty} → {n m : Nat} → n ≤ m → {x : den a} → Small n x → Small m x
  | .ind, _, _, h, _, k => Nat.lt_of_lt_of_le k h
  | .fn1 _ _, _, _, _, _, _ => trivial
  | .fn2 _ _ _, _, _, _, _, _ => trivial
theorem near_refl : {a : Ty} → (n : Nat) → (x : den a) → Near n x x
  | .ind, _, _ => rfl
  | .fn1 _ _, _, _ => fun _ _ => Eqv.refl _
  | .fn2 _ _ _, _, _ => fun _ _ _ _ => Eqv.refl _
theorem near_mono : {a : Ty} → {n m : Nat} → n ≤ m → {x y : den a} → Near m x y → Near n x y
  | .ind, _, _, _, _, _, k => k
  | .fn1 _ _, _, _, h, _, _, k => fun x hx => k x (small_mono h (x := x) hx)
  | .fn2 _ _ _, _, _, h, _, _, k => fun x y hx hy => k x y (small_mono h (x := x) hx) (small_mono h (x := y) hy)
theorem small_some : {a : Ty} → (x : den a) → ∃ n, Small n x
  | .ind, x => ⟨Nat.succ x.1, Nat.lt_succ_self _⟩
  | .fn1 _ _, _ => ⟨0, trivial⟩
  | .fn2 _ _ _, _ => ⟨0, trivial⟩
theorem small_near : {a : Ty} → {n m : Nat} → {x y : den a} → Near n x y → Small m x → Small m y
  | .ind, _, m, x, y, h, k => (show Nat.lt y.1 m from (show x.1 = y.1 from h) ▸ (show Nat.lt x.1 m from k))
  | .fn1 _ _, _, _, _, _, _, _ => trivial
  | .fn2 _ _ _, _, _, _, _, _, _ => trivial
theorem ok1 (f : den (Ty.pred1 a)) (x₀ : den a) : ¬¬ ∃ n, ∀ x : den a, Near n x₀ x → Eqv (f.1 x₀.1) (f.1 x.1) := f.2 rfl x₀
theorem ok2 (f : den (Ty.pred2 a b)) (x₀ : den a) (y₀ : den b) : ¬¬ ∃ n, ∀ (x : den a) (y : den b), Near n x₀ x → Near n y₀ y → Eqv (f.1 x₀.1 y₀.1) (f.1 x.1 y.1) := f.2 rfl x₀ y₀
/-- the function of the structure with the values of g -/
theorem lam1 {k : Nat} (g : den a → Prop) (h : k = 0 → ∀ x₀ : den a, ¬¬ ∃ n, ∀ x : den a, Near n x₀ x → Eqv (g x₀) (g x)) : ∃ f : den (.fn1 a k), ∀ x, g x ↔ f.1 x.1 :=
  have e (x : den a) : g x ↔ ∃ h : (side a).ok x.1, g ⟨x.1, h⟩ := ⟨fun k => ⟨x.2, k⟩, fun ⟨_, k⟩ => k⟩
  ⟨⟨fun x => ∃ h : (side a).ok x, g ⟨x, h⟩, fun hk x₀ c => h hk x₀ fun ⟨n, h⟩ => c ⟨n, fun x hx => (Eqv.of (e x₀)).symm.trans ((h x hx).trans (Eqv.of (e x)))⟩⟩, e⟩
theorem lam2 {k : Nat} (g : den a → den b → Prop) (h : k = 0 → ∀ (x₀ : den a) (y₀ : den b), ¬¬ ∃ n, ∀ (x : den a) (y : den b), Near n x₀ x → Near n y₀ y → Eqv (g x₀ y₀) (g x y)) :
    ∃ f : den (.fn2 a b k), ∀ x y, g x y ↔ f.1 x.1 y.1 :=
  have e (x : den a) (y : den b) : g x y ↔ ∃ (h : (side a).ok x.1) (k : (side b).ok y.1), g ⟨x.1, h⟩ ⟨y.1, k⟩ := ⟨fun k => ⟨x.2, y.2, k⟩, fun ⟨_, _, k⟩ => k⟩
  ⟨⟨fun x y => ∃ (h : (side a).ok x) (k : (side b).ok y), g ⟨x, h⟩ ⟨y, k⟩,
    fun hk x₀ y₀ c => h hk x₀ y₀ fun ⟨n, h⟩ => c ⟨n, fun x y hx hy => (Eqv.of (e x₀ y₀)).symm.trans ((h x y hx hy).trans (Eqv.of (e x y)))⟩⟩, e⟩
theorem ind_eq {n : Nat} {x y : den .ind} (h : Near n x y) : x = y := Subtype.ext h
/-- Of individuals every function is there. -/
theorem lam_ind (g : den .ind → Prop) : ∃ f : den (Ty.pred1 .ind), ∀ x, g x ↔ f.1 x.1 := lam1 g fun _ _ c => c ⟨0, fun _ h => ind_eq h ▸ Eqv.refl _⟩
theorem lam_ind2 (g : den .ind → den .ind → Prop) : ∃ f : den (Ty.pred2 .ind .ind), ∀ x y, g x y ↔ f.1 x.1 y.1 :=
  lam2 g fun _ _ _ c => c ⟨0, fun _ _ h k => ind_eq h ▸ ind_eq k ▸ Eqv.refl _⟩
/-! What F!{ẑφz} comes to -/
theorem Eqv.stable {P Q : Prop} (h : ¬¬ Eqv P Q) : Eqv P Q := ⟨fun c q => h fun h => h.mp c q, fun c p => h fun h => h.mpr c p⟩
theorem ext1 (f : den (Ty.pred1 a)) {x y : den a} (h : ∀ n, Near n x y) : Eqv (f.1 x.1) (f.1 y.1) := Eqv.stable fun c => ok1 f x fun ⟨n, k⟩ => c (k y (h n))
theorem ext2 (f : den (Ty.pred2 a b)) {x x' : den a} {y y' : den b} (h : ∀ n, Near n x x') (h' : ∀ n, Near n y y') : Eqv (f.1 x.1 y.1) (f.1 x'.1 y'.1) :=
  Eqv.stable fun c => ok2 f x y fun ⟨n, k⟩ => c (k x' y' (h n) (h' n))
theorem cls_iff (g : den .ind → QF den) (G : den (Ty.pred1 .ind) → QF den) (θ : den (Ty.pred1 .ind)) (hθ : ∀ z, holds (g z) ↔ θ.1 z.1)
    (hG : ∀ χ, (∀ n, Near n θ χ) → Eqv (holds (G θ)) (holds (G χ))) : Eqv (holds (cls g G)) (holds (G θ)) :=
  have e (z) : holds (iff (.app1 θ z) (g z)) := struct.holds_iff.mpr ⟨fun h => struct.stable _ fun c => h fun h => c ((hθ z).mpr h), fun h c => c ((hθ z).mp h)⟩
  ⟨fun c p => c (struct.holds_ex.mpr fun k => k ⟨θ, struct.holds_and.mpr ⟨e, p⟩⟩), fun c h => struct.holds_ex.mp h fun ⟨χ, h⟩ =>
    have H (z) := struct.holds_iff.mp ((struct.holds_and.mp h).1 z)
    (hG χ fun _ z _ => ⟨fun c p => c ((hθ z).mp ((H z).mp fun n => n p)), fun c p => (H z).mpr ((hθ z).mpr p) c⟩).mp c (struct.holds_and.mp h).2⟩
theorem rel_iff (g : den .ind → den .ind → QF den) (G : den (Ty.pred2 .ind .ind) → QF den) (θ : den (Ty.pred2 .ind .ind)) (hθ : ∀ z w, holds (g z w) ↔ θ.1 z.1 w.1)
    (hG : ∀ χ, (∀ n, Near n θ χ) → Eqv (holds (G θ)) (holds (G χ))) : Eqv (holds (rel g G)) (holds (G θ)) :=
  have e (z w) : holds (iff (.app2 θ z w) (g z w)) := struct.holds_iff.mpr ⟨fun h => struct.stable _ fun c => h fun h => c ((hθ z w).mpr h), fun h c => c ((hθ z w).mp h)⟩
  ⟨fun c p => c (struct.holds_ex.mpr fun k => k ⟨θ, struct.holds_and.mpr ⟨e, p⟩⟩), fun c h => struct.holds_ex.mp h fun ⟨χ, h⟩ =>
    have H (z w) := struct.holds_iff.mp ((struct.holds_and.mp h).1 z w)
    (hG χ fun _ z w _ _ => ⟨fun c p => c ((hθ z w).mp ((H z w).mp fun n => n p)), fun c p => (H z w).mpr ((hθ z w).mpr p) c⟩).mp c (struct.holds_and.mp h).2⟩
/-- x is what A is at these values for the places. -/
def Val {Γ : List Ty} : {a : Ty} → Filler den Γ a → Env den Γ → den a → Prop
  | _, .spot X _, e, x => x = X e
  | _, .cls φ, e, x => ∀ z, holds (φ (z, e)) ↔ x.1 z.1
  | _, .rel φ, e, x => ∀ z w, holds (φ (z, w, e)) ↔ x.1 z.1 w.1
theorem val_some {Γ : List Ty} {a : Ty} (A : Filler den Γ a) (e : Env den Γ) : ∃ x, Val A e x := match A with
  | .spot X _ => ⟨X e, rfl⟩
  | .cls φ => lam_ind fun z => holds (φ (z, e))
  | .rel φ => lam_ind2 fun z w => holds (φ (z, w, e))
theorem put_iff {Γ : List Ty} {a : Ty} (A : Filler den Γ a) (e : Env den Γ) {x : den a} (h : Val A e x) (G : den a → QF den)
    (hG : ∀ y, (∀ n, Near n x y) → Eqv (holds (G x)) (holds (G y))) : Eqv (holds (A.put G e)) (holds (G x)) := match A, h, hG with
  | .spot _ _, h, _ => h ▸ Eqv.refl _
  | .cls _, h, hG => cls_iff _ G x h hG
  | .rel _, h, hG => rel_iff _ G x h hG
theorem one_iff {Γ : List Ty} {a : Ty} (A : Filler den Γ a) (e : Env den Γ) {x : den a} (h : Val A e x) (f : den (Ty.pred1 a)) : Eqv (holds (A.put (fun x => .app1 f x) e)) (f.1 x.1) :=
  (put_iff A e h (fun x => .app1 f x) fun _ k => (ext1 f k).neg.neg).trans ⟨fun c p => c fun n => n p, fun c n => n c⟩
theorem two_iff {Γ : List Ty} {a b : Ty} (A : Filler den Γ a) (B : Filler den Γ b) (e : Env den Γ) {x : den a} {y : den b} (h : Val A e x) (h' : Val B e y) (f : den (Ty.pred2 a b)) :
    Eqv (holds (A.put (fun x => B.put (fun y => .app2 f x y) e) e)) (f.1 x.1 y.1) :=
  have k (x : den a) : Eqv (holds (B.put (fun y => .app2 f x y) e)) (f.1 x.1 y.1) :=
    (put_iff B e h' (fun y => .app2 f x y) fun _ k => (ext2 f (fun n => near_refl n x) k).neg.neg).trans ⟨fun c p => c fun n => n p, fun c n => n c⟩
  (put_iff A e h (fun x => B.put (fun y => .app2 f x y) e) fun x' hx => (k x).trans ((ext2 f hx fun n => near_refl n y).trans (k x').symm)).trans (k x)

/-! ## The formulas do not tell apart what is near enough -/
def NearE {Γ : List Ty} (n : Nat) (e e' : Env den Γ) : Prop := ∀ {a : Ty} (i : Place Γ a), Near n (i.get e) (i.get e')
theorem spot_near {Γ : List Ty} {n : Nat} {e e' : Env den Γ} {X : Env den Γ → den a} (h : Spot den Γ a X) (k : NearE n e e') : Near n (X e) (X e') := by
  cases h with
  | const c => exact near_refl n c
  | place i => exact k i
theorem nearE_mono {Γ : List Ty} {n m : Nat} (h : n ≤ m) {e e' : Env den Γ} (k : NearE m e e') : NearE n e e' := fun i => near_mono h (k i)
theorem nearE_cons {Γ : List Ty} {n : Nat} {e e' : Env den Γ} (z : den a) (k : NearE n e e') : NearE (Γ := a :: Γ) n (z, e) (z, e') := fun
  | .z => near_refl n z
  | .s i => k i
/-- so many conditions are met together from some degree on -/
theorem below (P : Nat → Nat → Prop) (mono : ∀ {z n m}, n ≤ m → P z n → P z m) : (m : Nat) → (∀ z, z < m → ¬¬ ∃ n, P z n) → ¬¬ ∃ n, ∀ z, z < m → P z n
  | 0, _ => fun c => c ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | m + 1, h => fun c => below P mono m (fun z hz => h z (Nat.lt_succ_of_lt hz)) fun ⟨n, k⟩ => h m (Nat.lt_succ_self m) fun ⟨n', k'⟩ =>
      c ⟨n + n', fun z hz => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz)).elim (fun hz => mono (Nat.le_add_right n n') (k z hz)) fun e => e ▸ mono (Nat.le_add_left n' n) k'⟩
/-- the value of φ at e₀ is that at everything near enough -/
def Cont {Γ : List Ty} (φ : Env den Γ → Prop) : Prop := ∀ e₀, ¬¬ ∃ n, ∀ e, NearE n e₀ e → Eqv (φ e₀) (φ e)
theorem Cont.neg {Γ : List Ty} {φ : Env den Γ → Prop} (h : Cont φ) : Cont fun e => ¬ φ e := fun e₀ c => h e₀ fun ⟨n, k⟩ => c ⟨n, fun e he => (k e he).neg⟩
theorem Cont.and {Γ : List Ty} {φ χ : Env den Γ → Prop} (h : Cont φ) (k : Cont χ) : Cont fun e => φ e ∧ χ e := fun e₀ c => h e₀ fun ⟨n, h⟩ => k e₀ fun ⟨m, k⟩ =>
  c ⟨n + m, fun e he => (h e (nearE_mono (Nat.le_add_right n m) he)).and (k e (nearE_mono (Nat.le_add_left m n) he))⟩
/-- What A is at values near enough is near what it is at the given ones. -/
theorem val_near {Γ : List Ty} {a : Ty} (A : Filler den Γ a) (h1 : ∀ φ, A.Cls φ → Cont fun e => holds (φ e)) (h2 : ∀ φ, A.Rel φ → Cont fun e => holds (φ e)) (e₀ : Env den Γ)
    {x₀ : den a} (hx₀ : Val A e₀ x₀) (m : Nat) : ¬¬ ∃ n, ∀ e, NearE n e₀ e → ∀ x, Val A e x → Near m x₀ x := match A, h1, h2, hx₀ with
  | .spot _ h, _, _, hx₀ => fun c => c ⟨m, fun _ he _ hx => hx₀ ▸ hx ▸ spot_near h he⟩
  | .cls φ, h1, _, hx₀ => fun c => below (fun z n => ∀ e, NearE n e₀ e → Eqv (holds (φ (⟨z, trivial⟩, e₀))) (holds (φ (⟨z, trivial⟩, e))))
      (fun h k e he => k e (nearE_mono h he)) m (fun z _ c => h1 φ rfl (⟨z, trivial⟩, e₀) fun ⟨n, k⟩ => c ⟨n, fun _ he => k _ (nearE_cons _ he)⟩) fun ⟨n, l⟩ =>
        c ⟨n, fun e he _ hx z hz => (Eqv.of (hx₀ z)).symm.trans ((l z.1 hz e he).trans (Eqv.of (hx z)))⟩
  | .rel φ, _, h2, hx₀ => fun c => below (fun z n => ∀ w, w < m → ∀ e, NearE n e₀ e → Eqv (holds (φ (⟨z, trivial⟩, ⟨w, trivial⟩, e₀))) (holds (φ (⟨z, trivial⟩, ⟨w, trivial⟩, e))))
      (fun h k w hw e he => k w hw e (nearE_mono h he)) m (fun z _ => below (fun w n => ∀ e, NearE n e₀ e → Eqv (holds (φ (⟨z, trivial⟩, ⟨w, trivial⟩, e₀))) (holds (φ (⟨z, trivial⟩, ⟨w, trivial⟩, e))))
        (fun h k e he => k e (nearE_mono h he)) m fun w _ c => h2 φ rfl (⟨z, trivial⟩, ⟨w, trivial⟩, e₀) fun ⟨n, k⟩ => c ⟨n, fun _ he => k _ (nearE_cons _ (nearE_cons _ he))⟩) fun ⟨n, l⟩ =>
        c ⟨n, fun e he _ hx z w hz hw => (Eqv.of (hx₀ z w)).symm.trans ((l z.1 hz w.1 hw e he).trans (Eqv.of (hx z w)))⟩
theorem cont {Γ : List Ty} {φ : Env den Γ → QF den} (h : ClassForm true Γ φ) : Cont fun e => holds (φ e) := by
  induction h with
  | const p _ => exact fun _ c => c ⟨0, fun _ _ => Eqv.refl _⟩
  | any _ _ _ => exact fun _ c => c ⟨0, fun _ _ => Eqv.refl _⟩
  | atom _ _ => exact fun _ c => c ⟨0, fun _ _ => Eqv.refl _⟩
  | @app1 _ a k f x hf hx hk =>
    refine Cont.neg (Cont.neg fun e₀ c => ?_)
    have ⟨m, hm⟩ := small_some (x e₀)
    have s1 : ¬¬ ∃ n, ∀ e, NearE n e₀ e → Eqv ((f e₀).1 (x e₀).1) ((f e₀).1 (x e).1) := hk.elim
      (fun ⟨d, h⟩ c => c ⟨0, fun _ _ => by subst h; exact Eqv.refl _⟩)
      fun h c => by subst h; exact ok1 (f e₀) (x e₀) fun ⟨n, k⟩ => c ⟨n, fun e he => k (x e) (spot_near hx he)⟩
    exact s1 fun ⟨n, s1⟩ => c ⟨n + m, fun e he => (s1 e (nearE_mono (Nat.le_add_right n m) he)).trans (by
      have k := near_mono (Nat.le_add_left m n) (spot_near hf he)
      exact k (x e) (small_near (spot_near hx he) hm))⟩
  | @app2 _ a b k f x y hf hx hy hk =>
    refine Cont.neg (Cont.neg fun e₀ c => ?_)
    have ⟨m, hm⟩ := small_some (x e₀)
    have ⟨m', hm'⟩ := small_some (y e₀)
    have s1 : ¬¬ ∃ n, ∀ e, NearE n e₀ e → Eqv ((f e₀).1 (x e₀).1 (y e₀).1) ((f e₀).1 (x e).1 (y e).1) := hk.elim
      (fun ⟨⟨d, h⟩, ⟨d', h'⟩⟩ c => c ⟨0, fun _ _ => by subst h; subst h'; exact Eqv.refl _⟩)
      fun h c => by subst h; exact ok2 (f e₀) (x e₀) (y e₀) fun ⟨n, k⟩ => c ⟨n, fun e he => k (x e) (y e) (spot_near hx he) (spot_near hy he)⟩
    exact s1 fun ⟨n, s1⟩ => c ⟨n + (m + m'), fun e he => (s1 e (nearE_mono (Nat.le_add_right _ _) he)).trans (by
      have k := near_mono (Nat.le_add_left (m + m') n) (spot_near hf he)
      exact k (x e) (y e) (small_mono (Nat.le_add_right _ _) (small_near (spot_near hx he) hm)) (small_mono (Nat.le_add_left _ _) (small_near (spot_near hy he) hm')))⟩
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact (ih1.neg.and ih2.neg).neg
  | @one Γ a F A hF _ _ ih1 ih2 =>
    intro e₀ c
    have ⟨x₀, hx₀⟩ := val_some A e₀
    have ⟨s, hs⟩ := small_some x₀
    exact ok1 (F e₀) x₀ fun ⟨m, k⟩ => val_near A ih1 ih2 e₀ hx₀ m fun ⟨n, l⟩ => c ⟨n + s, fun e he => by
      have ⟨x, hx⟩ := val_some A e
      have hn := l e (nearE_mono (Nat.le_add_right n s) he) x hx
      exact (one_iff A e₀ hx₀ (F e₀)).trans ((k x hn).trans ((near_mono (Nat.le_add_left s n) (spot_near hF he) x (small_near hn hs)).trans (one_iff A e hx (F e)).symm))⟩
  | @two Γ a b F A B hF _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro e₀ c
    have ⟨x₀, hx₀⟩ := val_some A e₀
    have ⟨y₀, hy₀⟩ := val_some B e₀
    have ⟨s, hs⟩ := small_some x₀
    have ⟨s', hs'⟩ := small_some y₀
    exact ok2 (F e₀) x₀ y₀ fun ⟨m, k⟩ => val_near A ih1 ih2 e₀ hx₀ m fun ⟨n, l⟩ => val_near B ih3 ih4 e₀ hy₀ m fun ⟨n', l'⟩ => c ⟨n + n' + (s + s'), fun e he => by
      have ⟨x, hx⟩ := val_some A e
      have ⟨y, hy⟩ := val_some B e
      have hn := l e (nearE_mono (Nat.le_trans (Nat.le_add_right n n') (Nat.le_add_right _ _)) he) x hx
      have hn' := l' e (nearE_mono (Nat.le_trans (Nat.le_add_left n' n) (Nat.le_add_right _ _)) he) y hy
      exact (two_iff A B e₀ hx₀ hy₀ (F e₀)).trans ((k x y hn hn').trans ((near_mono (Nat.le_add_left (s + s') _) (spot_near hF he) x y
        (small_mono (Nat.le_add_right _ _) (small_near hn hs)) (small_mono (Nat.le_add_left _ _) (small_near hn' hs'))).trans (two_iff A B e hx hy (F e)).symm))⟩
/-! ## What is true there -/
/-- Every theorem of a system within the bound is true in the structure. -/
theorem sound {S : Sys den} (hS : ClassesOnly S) {p : QF den} (h : QThm S p) : holds p := by
  have st {p : QF den} {P : Prop} (h : holds p ↔ P) : holds p ↔ ¬¬ P := ⟨fun k c => c (h.mp k), fun k => struct.stable p fun c => k fun k => c (h.mpr k)⟩
  refine struct.sound hS.red (fun hc {a k} ψ hψ => ?_) (fun hc {a b k} ψ hψ => ?_) h
  · have ⟨f, h⟩ := lam1 (a := a) (k := k) (fun x => holds (ψ x)) (fun hk => by
      subst hk
      exact (ind_or a).elim (fun e => by subst e; exact fun _ c => c ⟨0, fun _ h => ind_eq h ▸ Eqv.refl _⟩) fun ha => by
        have ⟨φ, hφ, e⟩ := hS.one hc ha ψ hψ
        subst e
        exact fun x₀ c => cont hφ (x₀, ()) fun ⟨n, k⟩ => c ⟨n, fun x hx => k (x, ()) fun | .z => hx⟩)
    exact ⟨f, fun x => st (h x)⟩
  · have ⟨f, h⟩ := lam2 (a := a) (b := b) (k := k) (fun x y => holds (ψ x y)) (fun hk => by
      subst hk
      have w (hab : a = .ind → b = .ind → False) : ∀ (x₀ : den a) (y₀ : den b), ¬¬ ∃ n, ∀ (x : den a) (y : den b), Near n x₀ x → Near n y₀ y →
          Eqv (holds (ψ x₀ y₀)) (holds (ψ x y)) := by
        have ⟨φ, hφ, e⟩ := hS.two hc hab ψ hψ
        subst e
        exact fun x₀ y₀ c => cont hφ (x₀, y₀, ()) fun ⟨n, k⟩ => c ⟨n, fun x y hx hy => k (x, y, ()) fun | .z => hx | .s .z => hy⟩
      exact (ind_or a).elim (fun e => (ind_or b).elim (fun e' => by subst e; subst e'; exact fun _ _ c => c ⟨0, fun _ _ h k => ind_eq h ▸ ind_eq k ▸ Eqv.refl _⟩)
        fun hb => w fun _ => hb) fun ha => w fun e => (ha e).elim)
    exact ⟨f, fun x y => st (h x y)⟩
/-- `α = Λ` is not given as a function of α: it is true of Λ, and false of the class of n alone. -/
theorem not_empty : holds (.neg (EmptyGiven den)) := fun h => struct.holds_ex.mp h fun ⟨F, h⟩ => by
  have H (α : den (Ty.pred1 .ind)) := struct.holds_iff.mp (h α)
  have cls_F (α θ : den (Ty.pred1 .ind)) (hθ : ∀ z, holds (.app1 α z) ↔ θ.1 z.1) : Eqv (holds (cls (pf α) fun χ => .app1 F χ)) (F.1 θ.1) :=
    (cls_iff (pf α) (fun χ => .app1 F χ) θ hθ fun _ k => (ext1 F k).neg.neg).trans ⟨fun c p => c fun n => n p, fun c n => n c⟩
  have ⟨no, hno⟩ := lam_ind fun _ => False
  have ⟨no', hno'⟩ := lam_ind fun z => holds (.app1 no z)
  have at0 : ¬¬ F.1 no'.1 := fun c => (cls_F no no' hno').mpr c ((H no).mpr fun x h => h fun h => (hno x).mpr h)
  refine ok1 F no' fun ⟨n, k⟩ => ?_
  have ⟨one, h1⟩ := lam_ind fun z => z.1 = n
  have ⟨one', h1'⟩ := lam_ind fun z => holds (.app1 one z)
  have e : Eqv (F.1 no'.1) (F.1 one'.1) := k one' fun z hz =>
    ⟨fun _ p => (h1' z).mpr p fun p => Nat.lt_irrefl n (((h1 z).mpr p : z.1 = n) ▸ (hz : Nat.lt z.1 n)), fun _ p => (hno' z).mpr p fun p => (hno z).mpr p⟩
  have at1 : holds (cls (pf one) fun χ => .app1 F χ) := struct.stable _ fun c => at0 fun p => e.mpr ((cls_F one one' h1').mp c) p
  exact (H one).mp at1 ⟨n, trivial⟩ fun c => c ((h1 ⟨n, trivial⟩).mp rfl)
theorem base : ClassesOnly (withClasses (sysBuilt (V := den) false)) := classesOnly matricesOnly_built
theorem T_true : holds T := sound base T_thm
/-- values: 0, and the functions that are true of everything, or of nothing -/
def top : (τ : Ty) → den τ
  | .ind => ⟨(0 : Nat), trivial⟩
  | .fn1 _ _ => ⟨fun _ => True, fun _ _ c => c ⟨0, fun _ _ => Eqv.refl _⟩⟩
  | .fn2 _ _ _ => ⟨fun _ _ => True, fun _ _ _ c => c ⟨0, fun _ _ _ _ => Eqv.refl _⟩⟩
def bot : (τ : Ty) → den τ
  | .ind => ⟨(0 : Nat), trivial⟩
  | .fn1 _ _ => ⟨fun _ => False, fun _ _ c => c ⟨0, fun _ _ => Eqv.refl _⟩⟩
  | .fn2 _ _ _ => ⟨fun _ _ => False, fun _ _ _ c => c ⟨0, fun _ _ _ _ => Eqv.refl _⟩⟩
theorem top1 (a : Ty) (k : Nat) : holds (.all fun x => .app1 (top (.fn1 a k)) x) := fun _ n => n trivial
theorem bot1 (a : Ty) (k : Nat) : holds (.all fun x => .neg (.app1 (bot (.fn1 a k)) x)) := fun _ n => n id
theorem top2 (a b : Ty) (k : Nat) : holds (.all fun x => .all fun y => .app2 (top (.fn2 a b k)) x y) := fun _ _ n => n trivial
theorem bot2 (a b : Ty) (k : Nat) : holds (.all fun x => .all fun y => .neg (.app2 (bot (.fn2 a b k)) x y)) := fun _ _ n => n id
theorem one : holds (ex fun _ : den .ind => T) := struct.holds_ex.mpr fun c => c ⟨top .ind, T_true⟩
theorem has {τ : Ty} {φ : den τ → QF den} (d : den τ) (h : holds (φ d)) : holds (ex φ) := struct.holds_ex.mpr fun c => c ⟨d, h⟩
theorem has_top1 (a : Ty) (k : Nat) : holds (ex fun f : den (.fn1 a k) => .all fun x => .app1 f x) := has _ (top1 a k)
theorem has_bot1 (a : Ty) (k : Nat) : holds (ex fun f : den (.fn1 a k) => .all fun x => .neg (.app1 f x)) := has _ (bot1 a k)
theorem has_top2 (a b : Ty) (k : Nat) : holds (ex fun f : den (.fn2 a b k) => .all fun x => .all fun y => .app2 f x y) := has _ (top2 a b k)
theorem has_bot2 (a b : Ty) (k : Nat) : holds (ex fun f : den (.fn2 a b k) => .all fun x => .all fun y => .neg (.app2 f x y)) := has _ (bot2 a b k)
theorem hand {p q : QF den} (h : holds p) (k : holds q) : holds (QF.and p q) := struct.holds_and.mpr ⟨h, k⟩
/-- x = y is true there of x and x only. -/
theorem ident_iff (x y : den .ind) : holds (ident x y) ↔ x.1 = y.1 :=
  ⟨fun h => have ⟨f, hf⟩ := lam_ind fun z => z.1 = x.1
    have k := struct.holds_imp.mp (h f) (fun n => n ((hf x).mp rfl))
    @Decidable.of_not_not (x.1 = y.1) (Nat.decEq x.1 y.1) fun c => k fun k => c ((hf y).mpr k).symm,
   fun h _ => struct.holds_imp.mpr fun k => (Subtype.ext h : x = y) ▸ k⟩
/-- the relation of everything to itself alone -/
def same : den (Ty.pred2 .ind .ind) := ⟨fun x y => x = y, fun _ _ _ c => c ⟨0, fun _ _ h k => ind_eq h ▸ ind_eq k ▸ Eqv.refl _⟩⟩
theorem same_is : holds (.all fun x => .all fun y => iff (.app2 same x y) (ident x y)) := fun x y =>
  struct.holds_iff.mpr ⟨fun h => (ident_iff x y).mpr (@Decidable.of_not_not (x.1 = y.1) (Nat.decEq x.1 y.1) h), fun h n => n ((ident_iff x y).mp h)⟩
/-- the class whose only member is 0 -/
def single : den (Ty.pred1 .ind) := ⟨fun x => x = (top .ind).1, fun _ _ c => c ⟨0, fun _ h => ind_eq h ▸ Eqv.refl _⟩⟩
theorem single_is : holds (.all fun x => iff (.app1 single x) (ident x (top .ind))) := fun x =>
  struct.holds_iff.mpr ⟨fun h => (ident_iff x _).mpr (@Decidable.of_not_not (x.1 = (top .ind).1) (Nat.decEq x.1 (top .ind).1) h), fun h n => n ((ident_iff x _).mp h)⟩
theorem single_some : holds (ex fun z => .all fun x => iff (.app1 single x) (ident x z)) := has _ single_is
/-- xRy, for a letter R -/
theorem letter (R : den (Ty.pred2 .ind .ind)) (x y : den .ind) : holds (relHolds x (pf2 R) y) ↔ ¬¬ R.1 x.1 y.1 := struct.holds_iff.mp (sound base (holds_letter R x y))
/-- Cnv is not given: a relation near Λ̇ need not be the converse of Λ̇. -/
theorem no_Cnv : holds (.neg (relRel (Cnv : (den .ind → den .ind → QF den) → (den .ind → den .ind → QF den) → QF den) fun _ => T)) := fun h =>
  struct.holds_ex.mp h fun ⟨φ, h⟩ => by
    have H (Q P : den (Ty.pred2 .ind .ind)) : holds (Cnv (pf2 Q) (pf2 P)) ↔ holds (relRelApp φ (pf2 Q) (pf2 P)) := struct.holds_iff.mp ((struct.holds_and.mp h).1 Q P)
    let A (Q : den (Ty.pred2 .ind .ind)) : Filler den [] (Ty.pred2 .ind .ind) := .rel fun e => .app2 Q e.1 e.2.1
    have ⟨no, hno⟩ := lam_ind2 fun _ _ => False
    have ⟨no', hno'⟩ := val_some (A no) ()
    refine ok2 φ no' no' fun ⟨n, k⟩ => ?_
    have ⟨one, h1⟩ := lam_ind2 fun x y => x.1 = n ∧ y.1 = n
    have ⟨one', h1'⟩ := val_some (A one) ()
    have near : Near n no' one' := fun x y hx _ => ⟨fun _ p => (h1' x y).mpr p fun p => Nat.lt_irrefl n (((h1 x y).mpr p).1 ▸ (hx : Nat.lt x.1 n)),
      fun _ p => (hno' x y).mpr p fun p => (hno x y).mpr p⟩
    have at0 : holds (Cnv (pf2 no) (pf2 no)) := fun x y => struct.holds_iff.mpr ⟨fun p => ((letter no x y).mp p fun p => (hno x y).mpr p).elim,
      fun p => ((letter no y x).mp p fun p => (hno y x).mpr p).elim⟩
    have at1 : holds (Cnv (pf2 one) (pf2 no)) := (H one no).mpr (struct.stable _ fun c => (two_iff (A no) (A no) () hno' hno' φ).mpr
      (fun p => ((k one' no' near (near_refl n no')).mpr ((two_iff (A one) (A no) () h1' hno' φ).mp c)) p) ((H no no).mp at0))
    let m : den .ind := ⟨n, trivial⟩
    exact (letter no m m).mp ((struct.holds_iff.mp (at1 m m)).mp ((letter one m m).mpr fun c => c ((h1 m m).mp ⟨rfl, rfl⟩))) fun p => (hno m m).mpr p
/-- p is no theorem of S, if facts of the structure contradict it by the rules and with comprehension for matrices. -/
theorem refute (_ : Unit) {S : Sys den} (hS : ClassesOnly S) {e p : QF den} (h : QThm (sysBuilt false) (imp e (.neg p))) (he : holds e) (hp : QThm S p) : False :=
  struct.holds_imp.mp (sound base (withClasses_of h)) he (sound hS hp)
end FiniteValues
end WithoutRed
end PM
namespace PM
namespace WithoutRed
namespace FiniteValues
open QF
abbrev GivenCnv (V : Ty → Type) : QF V := relRel (Cnv : (V .ind → V .ind → QF V) → (V .ind → V .ind → QF V) → QF V) fun _ => T
theorem base' : ForClasses (withClasses (sysBuilt (V := den) false)) := forClasses (low_built false)
/-- What makes `α = Λ` given is not given there. -/
theorem not_given {g : QF den} (h : QThm (withClasses (sysBuilt (V := den) false)) (imp g (EmptyGiven den))) : holds (.neg g) :=
  fun k => not_empty (struct.holds_imp.mp (sound base h) k)
theorem no_D : holds (.neg (GivenD den .ind .ind)) := not_given (EmptyGiven.of_D base'.low)
theorem no_convD : holds (.neg (GivenConvD den .ind .ind)) := not_given (EmptyGiven.of_convD base'.low)
theorem no_C : holds (.neg (GivenC den .ind)) := not_given (EmptyGiven.of_C base'.low)
theorem no_F : holds (.neg (GivenF den .ind)) := not_given (EmptyGiven.of_F base')
theorem no_to (R : den (Ty.pred2 .ind .ind)) : holds (.neg (GivenTo (pf2 R))) := not_given (EmptyGiven.of_to base' R)
theorem no_from (R : den (Ty.pred2 .ind .ind)) : holds (.neg (GivenFrom (pf2 R))) := not_given (EmptyGiven.of_from base' R)
theorem no_eps (R : den (Ty.pred2 .ind .ind)) : holds (.neg (GivenEps (pf2 R))) := not_given (EmptyGiven.of_eps base'.low R)
theorem no_to_all : holds (.all fun R : den (Ty.pred2 .ind .ind) => .neg (GivenTo (pf2 R))) := fun R => no_to R
theorem no_from_all : holds (.all fun R : den (Ty.pred2 .ind .ind) => .neg (GivenFrom (pf2 R))) := fun R => no_from R
theorem no_eps_all : holds (.all fun R : den (Ty.pred2 .ind .ind) => .neg (GivenEps (pf2 R))) := fun R => no_eps R
end FiniteValues
end WithoutRed
end PM
namespace SpareRed
open Lean Meta Elab Term Command PM PM.WithoutRed
/-- the propositions GivenD and so on in p, that have no variables but these -/
def givensIn (p : Expr) (free : Array Expr) : MetaM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  discard <| Meta.transform p (pre := fun e => do
    if e.getAppFn.constName? matches some ``GivenD | some ``GivenConvD | some ``GivenC | some ``GivenF | some ``GivenTo | some ``GivenFrom | some ``GivenEps then
      let fs := (collectFVars {} e).fvarIds
      if !e.hasLooseBVars && fs.all (fun f => free.any fun x => x.fvarId! == f) && !(← r.get).contains e then r.modify (·.push e)
      return .done e
    return .continue)
  r.get
def conj : List Expr → MetaM Expr
  | [] => throwError "no facts"
  | [e] => return e
  | e :: es => do mkAppM ``QF.and #[e, ← conj es]
/-- the facts for a proposition: which of these relations are not given, that there is an individual, and that a letter for a function is true of everything, or of nothing;
    as a function of V and the letters -/
def factsFor (c : Name) (choice : List Nat) (level : Nat := 0) : MetaM Expr := do
  withLocalDecl `V .implicit famTy fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S =>
  withLocalDeclD `hS (condOf V S false (mkConst ``Bool.false) none) fun hS => do
    forallTelescope (← statement c .pred V S) fun ys st => do
      let zs ← ys.filterM fun y => return !(← isProof y)
      let ((q, _), _) ← ((norm st.appArg!).run { V := V, S := S, low := some hS, q := mkConst ``Bool.false, supplied := true }).run {}
      let mut fs := #[← mkAppOptM ``QF.ex #[V, mkConst ``Ty.ind, ← withLocalDeclD `x (mkApp V (mkConst ``Ty.ind)) fun x => do mkLambdaFVars #[x] (mkApp (mkConst ``T) V)]]
      for g in ← givensIn q (#[V, S] ++ ys) do fs := fs.push (← mkAppM ``QF.neg #[g])
      let mut left := choice
      let lit (b : Bool) (p : Expr) : MetaM Expr := if b then return p else mkAppM ``QF.neg #[p]
      let all (τ : Expr) (f : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `x (mkApp V τ) fun x => do
        mkAppOptM ``QF.all #[V, τ, ← mkLambdaFVars #[x] (← f x)]
      -- there is a function that is true of everything, and one that is true of nothing
      if level < 2 then for τ in ← functionTypes q do
        for b in [true, false] do
          let some_ (f : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `f (mkApp V τ) fun g => do mkAppOptM ``QF.ex #[V, τ, ← mkLambdaFVars #[g] (← f g)]
          match τ.getAppFnArgs with
          | (``Ty.fn1, #[a, _]) => fs := fs.push (← some_ fun g => all a fun x => do lit b (← mkAppM ``QF.app1 #[g, x]))
          | (``Ty.fn2, #[a, a', _]) => fs := fs.push (← some_ fun g => all a fun x => all a' fun y => do lit b (← mkAppM ``QF.app2 #[g, x, y]))
          | _ => pure ()
      -- none of the relations of these types is given, written out, and for every relation of individuals
      if level == 1 then
        let ind : Expr := Lean.mkConst ``Ty.ind
        let p1 ← mkAppM ``Ty.pred1 #[ind]
        let p2 ← mkAppM ``Ty.pred2 #[ind, ind]
        let out (g : Expr) : MetaM Expr := do mkAppM ``QF.neg #[((← delta? g).map (·.headBeta)).getD g]
        let forR (n : Name) : MetaM Expr := withLocalDeclD `R (mkApp V p2) fun R => do
          mkAppOptM ``QF.all #[V, p2, ← mkLambdaFVars #[R] (← out (← mkAppM n #[← mkAppM ``QF.pf2 #[R]]))]
        for τ in ← functionTypes q do
          let (``Ty.fn2, #[a, b, _]) := τ.getAppFnArgs | continue
          if ← pure (← isDefEq a p1) <&&> isDefEq b p2 then
            fs := fs.push (← out (← mkAppM ``GivenD #[V, ind, ind])) |>.push (← out (← mkAppM ``GivenConvD #[V, ind, ind])) |>.push (← out (← mkAppM ``GivenC #[V, ind]))
          if ← pure (← isDefEq a ind) <&&> isDefEq b p2 then fs := fs.push (← out (← mkAppM ``GivenF #[V, ind]))
          if ← pure (← isDefEq a p1) <&&> isDefEq b ind then fs := fs.push (← forR ``GivenTo) |>.push (← forR ``GivenFrom)
          if ← pure (← isDefEq a p1) <&&> isDefEq b p1 then fs := fs.push (← forR ``GivenEps)
          if ← pure (← isDefEq a p2) <&&> isDefEq b p2 then fs := fs.push (← mkAppM ``QF.neg #[mkApp (Lean.mkConst ``FiniteValues.GivenCnv) V])
      for z in zs do
        let τ ← whnfR (← inferType z).appArg!
        match τ.getAppFnArgs with
        | (``Ty.fn1, #[a, _]) =>
          let b :: rest := left | throwError "too few choices"
          left := rest
          if b < 2 then fs := fs.push (← all a fun x => do lit (b == 1) (← mkAppM ``QF.app1 #[z, x])) else
            unless a.isConstOf ``Ty.ind do throwError "no such value"
            fs := fs.push (← withLocalDeclD `z (mkApp V a) fun w => do
              mkAppOptM ``QF.ex #[V, a, ← mkLambdaFVars #[w] (← all a fun x => do mkAppM ``QF.iff #[← mkAppM ``QF.app1 #[z, x], ← mkAppM ``QF.ident #[x, w]])])
        | (``Ty.fn2, #[a, a', _]) =>
          let b :: rest := left | throwError "too few choices"
          left := rest
          if b < 2 then fs := fs.push (← all a fun x => all a' fun y => do lit (b == 1) (← mkAppM ``QF.app2 #[z, x, y])) else
            unless a.isConstOf ``Ty.ind && a'.isConstOf ``Ty.ind do throwError "no such value"
            fs := fs.push (← all a fun x => all a' fun y => do mkAppM ``QF.iff #[← mkAppM ``QF.app2 #[z, x, y], ← mkAppM ``QF.ident #[x, y]])
        | _ => pure ()
      mkLambdaFVars (#[V] ++ zs) (← conj fs.toList)
/-- how many letters for functions there are -/
def functionLetters (c : Name) : MetaM Nat := do
  forallTelescope (← lettersType c) fun xs _ => do
    let mut n := 0
    for x in xs[1:] do unless (← whnfR (← inferType x).appArg!).isConstOf ``Ty.ind do n := n + 1
    return n
/-- a proof that such a fact is true in the structure -/
partial def factTrue (e : Expr) : MetaM Expr := do
  if let some (l, r) ← andForm? e then return ← mkAppM ``FiniteValues.hand #[← factTrue l, ← factTrue r]
  let holds (n : Name) (args : Array Expr) : MetaM Expr := do mkExpectedTypeHint (← mkAppM n args) (← mkAppM ``FiniteValues.holds #[e])
  let letter (g : Expr) : MetaM Expr := do
    let .lam _ _ (.lam _ _ b _) _ := g.appArg! | throwError "no letter"
    return b.headBeta.getArg! 4
  let byForm (n : Name) : MetaM Expr := do
    let (xs, _, t) ← forallMetaTelescope (← inferType (mkConst n))
    unless ← isDefEq t (← mkAppM ``FiniteValues.holds #[e]) do throwError "no fact: {e}"
    return mkAppN (mkConst n) (← xs.mapM instantiateMVars)
  if e.isAppOf ``QF.ex then
    if let some h ← observing? (byForm ``FiniteValues.single_some) then return h
    if (e.getArg! 1).isConstOf ``Ty.ind then return ← holds ``FiniteValues.one #[]
    for n in [``FiniteValues.has_top1, ``FiniteValues.has_bot1, ``FiniteValues.has_top2, ``FiniteValues.has_bot2] do
      if let some h ← observing? (byForm n) then return h
    throwError "no fact: {e}"
  let ok (n : Name) : MetaM (Option Expr) := observing? do
    let h ← mkConstWithFreshMVarLevels n
    let ty ← inferType h
    let goal ← mkAppM ``FiniteValues.holds #[e]
    unless ← withTransparency .default (isDefEq ty goal) do throwError "no"
    mkExpectedTypeHint h goal
  if e.isAppOf ``QF.all && (e.getArg! 2).bindingBody!.isAppOf ``QF.neg && (← whnfR (e.getArg! 1)).isAppOf ``Ty.fn2 then
    for n in [``FiniteValues.no_to_all, ``FiniteValues.no_from_all, ``FiniteValues.no_eps_all] do
      if let some h ← ok n then return h
  if let (``QF.neg, #[_, g]) := e.getAppFnArgs then
    if g.isAppOf ``FiniteValues.GivenCnv then return ← holds ``FiniteValues.no_Cnv #[]
    if g.isAppOf ``QF.ex || g.isAppOf ``QF.relCR || g.isAppOf ``QF.relIR then
      for n in [``FiniteValues.no_D, ``FiniteValues.no_convD, ``FiniteValues.no_C, ``FiniteValues.no_F] do
        if let some h ← ok n then return h
    match g.getAppFn.constName? with
    | some ``GivenD => return ← holds ``FiniteValues.no_D #[]
    | some ``GivenConvD => return ← holds ``FiniteValues.no_convD #[]
    | some ``GivenC => return ← holds ``FiniteValues.no_C #[]
    | some ``GivenF => return ← holds ``FiniteValues.no_F #[]
    | some ``GivenTo => return ← holds ``FiniteValues.no_to #[← letter g]
    | some ``GivenFrom => return ← holds ``FiniteValues.no_from #[← letter g]
    | some ``GivenEps => return ← holds ``FiniteValues.no_eps #[← letter g]
    | _ => throwError "no fact: {e}"
  -- a letter: `top` or `bot`
  let (``QF.all, #[_, _, f]) := e.getAppFnArgs | throwError "no fact: {e}"
  if let some h ← observing? (byForm ``FiniteValues.same_is) then return h
  let b := f.bindingBody!
  let (two, neg) := if b.isAppOf ``QF.all then (true, (b.getArg! 2).bindingBody!.isAppOf ``QF.neg) else (false, b.isAppOf ``QF.neg)
  let n := match two, neg with | true, true => ``FiniteValues.bot2 | true, false => ``FiniteValues.top2 | false, true => ``FiniteValues.bot1 | false, false => ``FiniteValues.top1
  byForm n
/-- the proof that c is no theorem of a system within the bound, from these values of the letters -/
def fallsAt (c : Name) (choice : List Nat) (level : Nat := 0) : MetaM (Expr × Expr) := do
  let e ← factsFor c choice level
  let pf ← refutesAny c e
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp2 (mkConst ``ClassesOnly) V (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← statement c .pred V (mkApp Sf V))
      withLocalDeclD `h all fun h => do
        let den : Expr := Lean.mkConst ``FiniteValues.den
        let S0 := mkApp2 (mkConst ``sysBuilt) den (mkConst ``Bool.false)
        let mut t := all.bindingBody!.instantiate1 den
        let mut q := mkApp h den
        let mut k ← instantiateForall (← inferType pf) #[den, S0, mkApp2 (mkConst ``low_built) den (mkConst ``Bool.false)]
        let mut r := mkAppN pf #[den, S0, mkApp2 (mkConst ``low_built) den (mkConst ``Bool.false)]
        let mut es := #[]
        let mut left := choice
        while t.isForall do
          let (v, w) ← if ← isProp t.bindingDomain! then pure (← premiss t.bindingDomain!, ← premiss k.bindingDomain!) else do
            let τ ← whnfR t.bindingDomain!.appArg!
            let mut b := 1
            unless τ.isConstOf ``Ty.ind do
              let b' :: rest := left | throwError "too few choices"
              left := rest; b := b'
            let v := match b with
              | 0 => mkApp (mkConst ``FiniteValues.bot) t.bindingDomain!.appArg!
              | 1 => mkApp (mkConst ``FiniteValues.top) t.bindingDomain!.appArg!
              | _ => mkConst (if τ.isAppOf ``Ty.fn1 then ``FiniteValues.single else ``FiniteValues.same)
            es := es.push v
            pure (v, v)
          q := mkApp q v; t := t.bindingBody!.instantiate1 v
          r := mkApp r w; k := k.bindingBody!.instantiate1 w
        let eAt := (mkAppN e (#[den] ++ es)).headBeta
        let p := t.headBeta.appArg!
        let he ← factTrue eAt
        let no ← mkAppOptM ``FiniteValues.refute #[some (mkConst ``Unit.unit), some (mkApp Sf den), some (mkApp hS den), some eAt, some p, some r]
        let pf ← mkLambdaFVars #[Sf, hS, h] (mkApp2 no he q)
        return (← mkForallFVars #[Sf, hS] (mkApp (mkConst ``Not) all), pf)
/-- a proof that c is no theorem of a system within the bound: 1 for a letter that is true of everything, 0 for one that is true of nothing, 2 for the relation of
    everything to itself alone, or the class with one member. At level 0 the facts are these, what is not given, and that functions are there which are true of everything, or of
    nothing; at level 1 also what is not given, written out for every relation of individuals; and at level 2 the last are left out. -/
elab "falls% " c:ident "[" vs:num,* "]" level:num : term => do
  return (← withOptions (fun o => maxRecDepth.set o 100000) <| fallsAt (← realizeGlobalConstNoOverloadWithInfo c) (vs.getElems.toList.map (·.getNat)) level.getNat).2
end SpareRed

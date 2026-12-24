import PM.WithoutRed.Classes
import PM.WithoutRed.NotGivenBoth
import PM.WithoutRed.Closed
/-!
  A structure in which a predicative function of functions depends, near each argument, on countably many values of it (docs/REDUCIBILITY_MAP_RELATIONS.md).

  There are as many individuals as pairs of them (`Tr`). Every class and every relation of individuals is there, and every function of these that has the same value for those with the
  same members. A predicative function of such functions has the same value for a given one and for all that agree with it for certain classes and relations, of which there are as many
  as individuals. So `α = Λ` is given here, and D, ᗡ, C, R⃗, R⃖ and R_∈ are. But sg is not: whether A = R⃗ depends on the values of A for all classes, and these are more than the
  individuals. In the same way gs, D⃖, ᗡ⃖ and C⃖ are not given. So ✱32·2·201 and ✱33·6·61·62 are false here, while what a system within the bound `ClassesOnly` proves is true.

  A predicative function comes with a list of these classes and relations for each argument (`Fn1.M`, `Fn2.M`). So no axiom of choice is needed to put the lists for all individuals
  together.
-/
namespace PM
namespace WithoutRed
open QF
namespace CountableValues
open Far (Eqv)
set_option genInjectivity false in
/-- the individuals: there are as many as there are pairs of them -/
inductive Tr where
  | leaf : Tr
  | node : Tr → Tr → Tr
set_option genInjectivity false in
/-- the values of a type, the degrees of nearness, and when a value is near another to a degree; and that there are such -/
structure Side where
  T : Type
  D : Type
  near : D → T → T → Prop
  t₀ : T
  d₀ : D
  /-- one degree for each individual, put together -/
  big : (Tr → D) → D
def isInd : Ty → Bool
  | .ind => true
  | .fn1 _ _ => false
  | .fn2 _ _ _ => false
/-- the types of classes and of relations of individuals -/
def few : Ty → Bool
  | .ind => false
  | .fn1 a _ => isInd a
  | .fn2 a b _ => isInd a && isInd b
/-- x is among the values listed in d; this is asked for classes and relations of individuals only -/
def Small (A : Side) (s : Bool) (d : Tr → A.T) (x : A.T) : Prop := s = true → ∃ i, ∀ δ, A.near δ (d i) x
set_option genInjectivity false in
/-- a function of one argument, with the degree to which an argument must be near another for the same value, if the function is predicative -/
structure Fn1 (A : Side) (k : Nat) where
  f : A.T → Prop
  M : A.T → A.D
  ok : k = 0 → ∀ x₀ x, A.near (M x₀) x₀ x → Eqv (f x₀) (f x)
set_option genInjectivity false in
structure Fn2 (A B : Side) (k : Nat) where
  f : A.T → B.T → Prop
  M : A.T → B.T → A.D × B.D
  ok : k = 0 → ∀ x₀ y₀ x y, A.near (M x₀ y₀).1 x₀ x → B.near (M x₀ y₀).2 y₀ y → Eqv (f x₀ y₀) (f x y)
def bigL {T : Type} (t : T) (ds : Tr → Tr → T) : Tr → T
  | .leaf => t
  | .node z i => ds z i
/-- Two functions are near if they have the same values for the arguments listed, or for all where nothing is listed. -/
def side : Ty → Side
  | .ind => ⟨Tr, Unit, fun _ => Eq, .leaf, (), fun _ => ()⟩
  | .fn1 a k => ⟨Fn1 (side a) k, Tr → (side a).T, fun d f g => ∀ x, Small (side a) (few a) d x → Eqv (f.f x) (g.f x), ⟨fun _ => False, fun _ => (side a).d₀, fun _ _ _ _ => Eqv.refl _⟩,
      fun _ => (side a).t₀, bigL (side a).t₀⟩
  | .fn2 a b k => ⟨Fn2 (side a) (side b) k, (Tr → (side a).T) × (Tr → (side b).T), fun d f g => ∀ x y, Small (side a) (few a) d.1 x → Small (side b) (few b) d.2 y → Eqv (f.f x y) (g.f x y),
      ⟨fun _ _ => False, fun _ _ => ((side a).d₀, (side b).d₀), fun _ _ _ _ _ _ _ => Eqv.refl _⟩, (fun _ => (side a).t₀, fun _ => (side b).t₀),
      fun ds => (bigL (side a).t₀ fun z => (ds z).1, bigL (side b).t₀ fun z => (ds z).2)⟩
def struct : PStruct := ⟨fun a => (side a).T, fun f x => f.f x, fun f x y => f.f x y⟩
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
abbrev Dg (a : Ty) : Type := (side a).D
variable {a b : Ty}
def Near (δ : Dg a) (x y : den a) : Prop := (side a).near δ x y
theorem near_refl : {a : Ty} → (δ : Dg a) → (x : den a) → Near δ x x
  | .ind, _, _ => rfl
  | .fn1 _ _, _, _ => fun _ _ => Eqv.refl _
  | .fn2 _ _ _, _, _ => fun _ _ _ _ => Eqv.refl _
theorem small_big {A : Side} {n : Bool} {ds : Tr → Tr → A.T} {z : Tr} {x : A.T} (h : Small A n (ds z) x) : Small A n (bigL A.t₀ ds) x := fun e => have ⟨i, k⟩ := h e; ⟨.node z i, k⟩
/-- What is near to all the degrees together is near to each. -/
theorem near_big : {a : Ty} → (ds : Tr → Dg a) → {x y : den a} → Near ((side a).big ds) x y → (z : Tr) → Near (ds z) x y
  | .ind, _, _, _, h, _ => h
  | .fn1 _ _, _, _, _, h, _ => fun x hx => h x (small_big hx)
  | .fn2 _ _ _, _, _, _, h, _ => fun x y hx hy => h x y (small_big hx) (small_big hy)
def join (δ δ' : Dg a) : Dg a := (side a).big fun | .leaf => δ | .node _ _ => δ'
theorem near_join {δ δ' : Dg a} {x y : den a} (h : Near (join δ δ') x y) : Near δ x y ∧ Near δ' x y := ⟨near_big _ h .leaf, near_big _ h (.node .leaf .leaf)⟩
/-- For classes and relations of individuals the degree does not matter. -/
theorem near_any : {a : Ty} → few a = true → {δ δ' : Dg a} → {x y : den a} → Near δ x y → Near δ' x y
  | .ind, e => nomatch e
  | .fn1 a _, e => match a, e with
    | .ind, _ => fun h x _ => h x fun e => nomatch e
    | .fn1 _ _, e => nomatch e
    | .fn2 _ _ _, e => nomatch e
  | .fn2 a b _, e => match a, b, e with
    | .ind, .ind, _ => fun h x y _ _ => h x y (fun e => nomatch e) fun e => nomatch e
    | .ind, .fn1 _ _, e => nomatch e
    | .ind, .fn2 _ _ _, e => nomatch e
    | .fn1 _ _, _, e => nomatch e
    | .fn2 _ _ _, _, e => nomatch e
/-- the argument x₀ alone listed: what is near it is near one listed -/
theorem small_one {δ : Dg a} {x₀ x : den a} (h : Near δ x₀ x) : Small (side a) (few a) (fun _ => x₀) x := fun e => ⟨.leaf, fun _ => near_any e h⟩

/-! ## Degrees for the values of places -/
def DE (Γ : List Ty) : Type := ∀ a, Place Γ a → Dg a
def NearE {Γ : List Ty} (δ : DE Γ) (e e' : Env den Γ) : Prop := ∀ (a : Ty) (i : Place Γ a), Near (δ a i) (i.get e) (i.get e')
def noDE {Γ : List Ty} : DE Γ := fun a _ => (side a).d₀
def bigE {Γ : List Ty} (ds : Tr → DE Γ) : DE Γ := fun a i => (side a).big fun z => ds z a i
def joinE {Γ : List Ty} (δ δ' : DE Γ) : DE Γ := bigE fun | .leaf => δ | .node _ _ => δ'
theorem nearE_big {Γ : List Ty} {ds : Tr → DE Γ} {e e' : Env den Γ} (h : NearE (bigE ds) e e') (z : Tr) : NearE (ds z) e e' := fun a i => near_big _ (h a i) z
theorem nearE_join {Γ : List Ty} {δ δ' : DE Γ} {e e' : Env den Γ} (h : NearE (joinE δ δ') e e') : NearE δ e e' ∧ NearE δ' e e' := ⟨nearE_big h .leaf, nearE_big h (.node .leaf .leaf)⟩
def tailE {Γ : List Ty} {τ : Ty} (δ : DE (τ :: Γ)) : DE Γ := fun a i => δ a (.s i)
theorem nearE_cons {Γ : List Ty} {τ : Ty} {δ : DE (τ :: Γ)} {e e' : Env den Γ} (x : den τ) (h : NearE (tailE δ) e e') : NearE (Γ := τ :: Γ) δ (x, e) (x, e') := fun
  | _, .z => near_refl _ x
  | _, .s i => h _ i
/-- a degree at one place -/
def putD : {Γ : List Ty} → {a : Ty} → Place Γ a → Dg a → DE Γ
  | _, _, .z, δ => fun
    | _, .z => δ
    | _, .s _ => (side _).d₀
  | _, _, .s i, δ => fun
    | _, .z => (side _).d₀
    | _, .s j => putD i δ _ j
theorem near_putD : {Γ : List Ty} → {a : Ty} → (i : Place Γ a) → (δ : Dg a) → {e e' : Env den Γ} → NearE (putD i δ) e e' → Near δ (i.get e) (i.get e')
  | _, _, .z, _, _, _, h => h _ .z
  | _, _, .s i, δ, _, _, h => near_putD i δ fun a j => h a (.s j)
theorem spot_near {Γ : List Ty} {X : Env den Γ → den a} (h : Spot den Γ a X) : ∃ N : Dg a → DE Γ, ∀ δ e₀ e, NearE (N δ) e₀ e → Near δ (X e₀) (X e) := by
  cases h with
  | const c => exact ⟨fun _ => noDE, fun δ _ _ _ => near_refl δ c⟩
  | place i => exact ⟨putD i, fun δ _ _ h => near_putD i δ h⟩
/-- φ has the same value for what is near enough, with a choice of how near. -/
def Cont {Γ : List Ty} (φ : Env den Γ → Prop) : Prop := ∃ M : Env den Γ → DE Γ, ∀ e₀ e, NearE (M e₀) e₀ e → Eqv (φ e₀) (φ e)
theorem Cont.const {Γ : List Ty} (P : Prop) : Cont fun _ : Env den Γ => P := ⟨fun _ => noDE, fun _ _ _ => Eqv.refl P⟩
theorem Cont.neg {Γ : List Ty} {φ : Env den Γ → Prop} : Cont φ → Cont fun e => ¬ φ e
  | ⟨M, h⟩ => ⟨M, fun e₀ e k => (h e₀ e k).neg⟩
theorem Cont.and {Γ : List Ty} {φ χ : Env den Γ → Prop} : Cont φ → Cont χ → Cont fun e => φ e ∧ χ e
  | ⟨M, h⟩, ⟨N, k⟩ => ⟨fun e => joinE (M e) (N e), fun e₀ e l => (h e₀ e (nearE_join l).1).and (k e₀ e (nearE_join l).2)⟩
theorem Cont.congr {Γ : List Ty} {φ χ : Env den Γ → Prop} (e : ∀ x, Eqv (φ x) (χ x)) : Cont φ → Cont χ
  | ⟨M, h⟩ => ⟨M, fun e₀ e' k => (e e₀).symm.trans ((h e₀ e' k).trans (e e'))⟩
/-- a value that depends on the places, near which it is near -/
def Moves {Γ : List Ty} (X : Env den Γ → den a) : Prop := ∃ N : Env den Γ → Dg a → DE Γ, ∀ δ e₀ e, NearE (N e₀ δ) e₀ e → Near δ (X e₀) (X e)
theorem Moves.spot {Γ : List Ty} {X : Env den Γ → den a} (h : Spot den Γ a X) : Moves X := have ⟨N, k⟩ := spot_near h; ⟨fun _ => N, k⟩
theorem Cont.app1 {Γ : List Ty} {k : Nat} {f : Env den Γ → den (.fn1 a k)} {x : Env den Γ → den a} (hf : Moves f) (hx : Moves x) (hk : (∃ c, ∀ e, x e = c) ∨ k = 0) :
    Cont fun e => (f e).f (x e) := by
  have ⟨F, hF⟩ := hf
  have ⟨X, hX⟩ := hx
  refine ⟨fun e₀ => joinE (F e₀ fun _ => x e₀) (X e₀ ((f e₀).M (x e₀))), fun e₀ e h => ?_⟩
  have ⟨h1, h2⟩ := nearE_join h
  have nx := hX _ _ _ h2
  have s : Eqv ((f e₀).f (x e₀)) ((f e₀).f (x e)) := hk.elim (fun ⟨c, h⟩ => by rw [h e₀, h e]; exact Eqv.refl _) fun hk => (f e₀).ok hk _ _ nx
  exact s.trans (hF _ _ _ h1 (x e) (small_one nx))
theorem Cont.app2 {Γ : List Ty} {k : Nat} {f : Env den Γ → den (.fn2 a b k)} {x : Env den Γ → den a} {y : Env den Γ → den b} (hf : Moves f) (hx : Moves x) (hy : Moves y)
    (hk : ((∃ c, ∀ e, x e = c) ∧ ∃ c, ∀ e, y e = c) ∨ k = 0) : Cont fun e => (f e).f (x e) (y e) := by
  have ⟨F, hF⟩ := hf
  have ⟨X, hX⟩ := hx
  have ⟨Y, hY⟩ := hy
  refine ⟨fun e₀ => joinE (F e₀ (fun _ => x e₀, fun _ => y e₀)) (joinE (X e₀ ((f e₀).M (x e₀) (y e₀)).1) (Y e₀ ((f e₀).M (x e₀) (y e₀)).2)), fun e₀ e h => ?_⟩
  have ⟨h1, h2⟩ := nearE_join h
  have nx := hX _ _ _ (nearE_join h2).1
  have ny := hY _ _ _ (nearE_join h2).2
  have s : Eqv ((f e₀).f (x e₀) (y e₀)) ((f e₀).f (x e) (y e)) :=
    hk.elim (fun ⟨⟨c, h⟩, ⟨d, h'⟩⟩ => by rw [h e₀, h e, h' e₀, h' e]; exact Eqv.refl _) fun hk => (f e₀).ok hk _ _ _ _ nx ny
  exact s.trans (hF _ _ _ h1 (x e) (y e) (small_one nx) (small_one ny))

/-! ## The formulas -/
/-- ẑφz, and ẑŵφ(z, w) -/
def cl (φ : den .ind → Prop) : den (Ty.pred1 .ind) := ⟨φ, fun _ => (), fun _ _ _ h => h ▸ Eqv.refl _⟩
def re (φ : den .ind → den .ind → Prop) : den (Ty.pred2 .ind .ind) := ⟨φ, fun _ _ => ((), ()), fun _ _ _ _ _ h k => h ▸ k ▸ Eqv.refl _⟩
theorem ext1 (f : den (Ty.pred1 a)) {x y : den a} (h : ∀ δ, Near δ x y) : Eqv (f.f x) (f.f y) := f.ok rfl x y (h _)
theorem ext2 (f : den (Ty.pred2 a b)) {x x' : den a} {y y' : den b} (h : ∀ δ, Near δ x x') (h' : ∀ δ, Near δ y y') : Eqv (f.f x y) (f.f x' y') := f.ok rfl x y x' y' (h _) (h' _)
theorem cls_iff (g : den .ind → QF den) (G : den (Ty.pred1 .ind) → QF den) (hG : ∀ χ, (∀ δ, Near δ (cl fun z => holds (g z)) χ) → Eqv (holds (G (cl fun z => holds (g z)))) (holds (G χ))) :
    Eqv (holds (cls g G)) (holds (G (cl fun z => holds (g z)))) :=
  have e (z) : holds (iff (.app1 (cl fun z => holds (g z)) z) (g z)) := struct.holds_iff.mpr ⟨fun h => struct.stable _ h, fun h c => c h⟩
  ⟨fun c p => c (struct.holds_ex.mpr fun k => k ⟨_, struct.holds_and.mpr ⟨e, p⟩⟩), fun c h => struct.holds_ex.mp h fun ⟨χ, h⟩ =>
    have H (z) := struct.holds_iff.mp ((struct.holds_and.mp h).1 z)
    (hG χ fun _ z _ => ⟨fun c p => c ((H z).mp fun n => n p), fun c p => (H z).mpr p c⟩).mp c (struct.holds_and.mp h).2⟩
theorem rel_iff (g : den .ind → den .ind → QF den) (G : den (Ty.pred2 .ind .ind) → QF den)
    (hG : ∀ χ, (∀ δ, Near δ (re fun z w => holds (g z w)) χ) → Eqv (holds (G (re fun z w => holds (g z w)))) (holds (G χ))) :
    Eqv (holds (rel g G)) (holds (G (re fun z w => holds (g z w)))) :=
  have e (z w) : holds (iff (.app2 (re fun z w => holds (g z w)) z w) (g z w)) := struct.holds_iff.mpr ⟨fun h => struct.stable _ h, fun h c => c h⟩
  ⟨fun c p => c (struct.holds_ex.mpr fun k => k ⟨_, struct.holds_and.mpr ⟨e, p⟩⟩), fun c h => struct.holds_ex.mp h fun ⟨χ, h⟩ =>
    have H (z w) := struct.holds_iff.mp ((struct.holds_and.mp h).1 z w)
    (hG χ fun _ z w _ _ => ⟨fun c p => c ((H z w).mp fun n => n p), fun c p => (H z w).mpr p c⟩).mp c (struct.holds_and.mp h).2⟩
/-- what A is at these values for the places -/
def val {Γ : List Ty} : {a : Ty} → Filler den Γ a → Env den Γ → den a
  | _, .spot X _, e => X e
  | _, .cls φ, e => cl fun z => holds (φ (z, e))
  | _, .rel φ, e => re fun z w => holds (φ (z, w, e))
theorem put_iff {Γ : List Ty} {a : Ty} (A : Filler den Γ a) (e : Env den Γ) (G : den a → QF den) (hG : ∀ y, (∀ δ, Near δ (val A e) y) → Eqv (holds (G (val A e))) (holds (G y))) :
    Eqv (holds (A.put G e)) (holds (G (val A e))) := match A, hG with
  | .spot _ _, _ => Eqv.refl _
  | .cls _, hG => cls_iff _ G hG
  | .rel _, hG => rel_iff _ G hG
theorem nn (P : Prop) : Eqv (¬¬ P) P := ⟨fun c p => c fun n => n p, fun c n => n c⟩
theorem one_iff {Γ : List Ty} {a : Ty} (A : Filler den Γ a) (e : Env den Γ) (f : den (Ty.pred1 a)) : Eqv (holds (A.put (fun x => .app1 f x) e)) (f.f (val A e)) :=
  (put_iff A e (fun x => .app1 f x) fun _ k => (ext1 f k).neg.neg).trans (nn _)
theorem two_iff {Γ : List Ty} {a b : Ty} (A : Filler den Γ a) (B : Filler den Γ b) (e : Env den Γ) (f : den (Ty.pred2 a b)) :
    Eqv (holds (A.put (fun x => B.put (fun y => .app2 f x y) e) e)) (f.f (val A e) (val B e)) :=
  have k (x : den a) : Eqv (holds (B.put (fun y => .app2 f x y) e)) (f.f x (val B e)) :=
    (put_iff B e (fun y => .app2 f x y) fun _ k => (ext2 f (fun δ => near_refl δ x) k).neg.neg).trans (nn _)
  (put_iff A e (fun x => B.put (fun y => .app2 f x y) e) fun x' hx => (k _).trans ((ext2 f hx fun δ => near_refl δ _).trans (k x').symm)).trans (k _)
theorem Moves.val {Γ : List Ty} {a : Ty} (A : Filler den Γ a) (h1 : ∀ φ, A.Cls φ → Cont fun e => holds (φ e)) (h2 : ∀ φ, A.Rel φ → Cont fun e => holds (φ e)) : Moves (CountableValues.val A) := by
  cases A with
  | spot X h => exact .spot h
  | cls φ =>
    have ⟨M, h⟩ := h1 φ rfl
    exact ⟨fun e₀ _ => bigE fun z => tailE (M (z, e₀)), fun _ e₀ e k (z : den .ind) _ => h (z, e₀) (z, e) (nearE_cons z (nearE_big k z))⟩
  | rel φ =>
    have ⟨M, h⟩ := h2 φ rfl
    exact ⟨fun e₀ _ => bigE fun z => bigE fun w => tailE (tailE (M (z, w, e₀))), fun _ e₀ e k (z : den .ind) (w : den .ind) _ _ => h (z, w, e₀) (z, w, e) (nearE_cons z (nearE_cons w (nearE_big (nearE_big k z) w)))⟩
theorem cont {Γ : List Ty} {φ : Env den Γ → QF den} (h : ClassForm true Γ φ) : Cont fun e => holds (φ e) := by
  induction h with
  | const p _ => exact .const _
  | any _ _ _ => exact .const False
  | atom _ _ => exact .const False
  | app1 hf hx hk => exact (Cont.app1 (.spot hf) (.spot hx) (hk.imp (fun ⟨c, h⟩ => ⟨c, fun e => by rw [h]⟩) id)).neg.neg
  | app2 hf hx hy hk => exact (Cont.app2 (.spot hf) (.spot hx) (.spot hy) (hk.imp (fun ⟨⟨c, h⟩, ⟨d, h'⟩⟩ => ⟨⟨c, fun e => by rw [h]⟩, ⟨d, fun e => by rw [h']⟩⟩) id)).neg.neg
  | neg _ ih => exact ih.neg
  | or _ _ ih1 ih2 => exact (ih1.neg.and ih2.neg).neg
  | @one Γ a F A hF _ _ ih1 ih2 => exact (Cont.app1 (.spot hF) (.val A ih1 ih2) (.inr rfl)).congr fun e => (one_iff A e (F e)).symm
  | @two Γ a b F A B hF _ _ _ _ ih1 ih2 ih3 ih4 => exact (Cont.app2 (.spot hF) (.val A ih1 ih2) (.val B ih3 ih4) (.inr rfl)).congr fun e => (two_iff A B e (F e)).symm
/-- the predicative functions that a formula gives -/
theorem some1 {φ : Env den [a] → QF den} (h : ClassForm true [a] φ) : ∃ f : den (Ty.pred1 a), ∀ x, f.f x ↔ holds (φ (x, ())) :=
  have ⟨M, k⟩ := cont h
  ⟨⟨fun x => holds (φ (x, ())), fun x => M (x, ()) a .z, fun _ x₀ x h => k (x₀, ()) (x, ()) fun | _, .z => h⟩, fun _ => Iff.rfl⟩
theorem some2 {φ : Env den [a, b] → QF den} (h : ClassForm true [a, b] φ) : ∃ f : den (Ty.pred2 a b), ∀ x y, f.f x y ↔ holds (φ (x, y, ())) :=
  have ⟨M, k⟩ := cont h
  ⟨⟨fun x y => holds (φ (x, y, ())), fun x y => (M (x, y, ()) a .z, M (x, y, ()) b (.s .z)), fun _ x₀ y₀ x y h h' => k (x₀, y₀, ()) (x, y, ()) fun | _, .z => h | _, .s .z => h'⟩,
    fun _ _ => Iff.rfl⟩
end CountableValues
namespace CountableValues
open Far (Eqv)
/-- What a system within the bound proves is true in the structure. -/
theorem sound {S : Sys den} (hS : ClassesOnly S) {p : QF den} (h : QThm S p) : holds p := by
  have st {p : QF den} {P : Prop} (h : P ↔ holds p) : holds p ↔ ¬¬ P := ⟨fun k c => c (h.mpr k), fun k => struct.stable p fun c => k fun k => c (h.mp k)⟩
  refine struct.sound hS.red (fun hc {a k} ψ hψ => ?_) (fun hc {a b k} ψ hψ => ?_) h
  · match k, hψ with
    | _ + 1, _ => exact ⟨⟨fun x => holds (ψ x), fun _ => (side a).d₀, fun e => nomatch e⟩, fun x => st Iff.rfl⟩
    | 0, hψ =>
      have w (ha : a ≠ .ind) : ∃ f : den (Ty.pred1 a), ∀ x, holds (ψ x) ↔ ¬¬ f.f x := by
        have ⟨φ, hφ, e⟩ := hS.one hc ha ψ hψ
        subst e
        have ⟨f, h⟩ := some1 hφ
        exact ⟨f, fun x => st (h x)⟩
      exact (ind_or a).elim (fun e => by subst e; exact ⟨cl fun x => holds (ψ x), fun x => st Iff.rfl⟩) w
  · match k, hψ with
    | _ + 1, _ => exact ⟨⟨fun x y => holds (ψ x y), fun _ _ => ((side a).d₀, (side b).d₀), fun e => nomatch e⟩, fun x y => st Iff.rfl⟩
    | 0, hψ =>
      have w (hab : a = .ind → b = .ind → False) : ∃ f : den (Ty.pred2 a b), ∀ x y, holds (ψ x y) ↔ ¬¬ f.f x y := by
        have ⟨φ, hφ, e⟩ := hS.two hc hab ψ hψ
        subst e
        have ⟨f, h⟩ := some2 hφ
        exact ⟨f, fun x y => st (h x y)⟩
      exact (ind_or a).elim (fun e => (ind_or b).elim (fun e' => by subst e; subst e'; exact ⟨re fun x y => holds (ψ x y), fun x y => st Iff.rfl⟩) fun hb => w fun _ => hb)
        fun ha => w fun e => (ha e).elim
theorem base : ClassesOnly (withClasses (sysBuilt (V := den) false)) := classesOnly matricesOnly_built
theorem base' : ForClasses (withClasses (sysBuilt (V := den) false)) := forClasses (low_built false)
theorem T_true : holds T := sound base T_thm
theorem hand {p q : QF den} (h : holds p) (k : holds q) : holds (QF.and p q) := struct.holds_and.mpr ⟨h, k⟩
/-- p is no theorem of S, if facts of the structure contradict it by the rules and with comprehension for matrices. -/
theorem refute {u : Unit} (_ : u = ()) {S : Sys den} (hS : ClassesOnly S) {e p : QF den} (h : QThm (sysBuilt false) (imp e (.neg p))) (he : holds e) (hp : QThm S p) : False :=
  struct.holds_imp.mp (sound base (withClasses_of h)) he (sound hS hp)

/-! ## Values -/
abbrev C : Ty := Ty.pred1 .ind
abbrev L : Ty := Ty.pred2 .ind .ind
def Same1 (α β : den C) : Prop := ∀ x, Eqv (α.f x) (β.f x)
def Same2 (R Q : den L) : Prop := ∀ x y, Eqv (R.f x y) (Q.f x y)
theorem near1 {δ : Dg C} {α β : den C} (h : Same1 α β) : Near δ α β := fun x _ => h x
theorem near2 {δ : Dg L} {R Q : den L} (h : Same2 R Q) : Near δ R Q := fun x y _ _ => h x y
theorem same1 {δ : Dg C} {α β : den C} (h : Near δ α β) : Same1 α β := fun x => h x fun e => nomatch e
theorem same2 {δ : Dg L} {R Q : den L} (h : Near δ R Q) : Same2 R Q := fun x y => h x y (fun e => nomatch e) fun e => nomatch e
def no1 : den C := cl fun _ => False
def no2 : den L := re fun _ _ => False
theorem not_self {P : Prop} (h : Eqv P (¬ P)) : False := have n : ¬ P := fun p => h.mpr (fun n => n p) p; h.mp n n
/-- Whatever classes are listed, there is another, and not Λ. -/
theorem new1 (d : Tr → den C) : ∃ α : den C, ¬ Same1 no1 α ∧ ∀ i, ¬ Same1 (d i) α :=
  let d' : Tr → den C := fun | .leaf => no1 | .node _ i => d i
  have h (i : Tr) : ¬ Same1 (d' i) (cl fun x => ¬ (d' x).f x) := fun k => not_self (k i)
  ⟨_, h .leaf, fun i => h (.node .leaf i)⟩
theorem new2 (d : Tr → den L) : ∃ R : den L, ¬ Same2 no2 R ∧ ∀ i, ¬ Same2 (d i) R :=
  let d' : Tr → den L := fun | .leaf => no2 | .node _ i => d i
  have h (i : Tr) : ¬ Same2 (d' i) (re fun x y => ¬ (d' x).f x y) := fun k => not_self (k i Tr.leaf)
  ⟨_, h .leaf, fun i => h (.node .leaf i)⟩
theorem or_eqv {P Q P' Q' : Prop} (h : Eqv P P') (k : Eqv Q Q') : Eqv (P ∨ Q) (P' ∨ Q') :=
  ⟨fun c => fun | .inl p => h.mp (fun p => c (.inl p)) p | .inr q => k.mp (fun q => c (.inr q)) q, fun c => fun | .inl p => h.mpr (fun p => c (.inl p)) p | .inr q => k.mpr (fun q => c (.inr q)) q⟩
theorem same1_congr {α β β' : den C} (h : Same1 β β') : Eqv (Same1 α β) (Same1 α β') := .of ⟨fun k x => (k x).trans (h x), fun k x => (k x).trans (h x).symm⟩
theorem same2_congr {R Q Q' : den L} (h : Same2 Q Q') : Eqv (Same2 R Q) (Same2 R Q') := .of ⟨fun k x y => (k x y).trans (h x y), fun k x y => (k x y).trans (h x y).symm⟩
/-- the class of the relations of κ, and of Q besides -/
def also (κ : den (Ty.pred1 L)) (Q : den L) : den (Ty.pred1 L) := ⟨fun R => κ.f R ∨ Same2 Q R, fun _ => (side L).d₀, fun _ _ _ h => or_eqv (ext1 κ fun _ => near2 (same2 h)) (same2_congr (same2 h))⟩
/-- the relation A, and besides that of β to every y -/
def also2 (A : den (Ty.pred2 C .ind)) (β : den C) : den (Ty.pred2 C .ind) := ⟨fun α y => A.f α y ∨ Same1 β α, fun _ _ => ((side C).d₀, ()),
  fun _ _ _ _ _ h k => or_eqv (ext2 A (fun _ => near1 (same1 h)) fun _ => k) (same1_congr (same1 h))⟩
theorem iff_nn {p : QF den} {Q : Prop} (e : Eqv (holds p) Q) : holds p ↔ ¬¬ Q := ⟨fun h c => e.mpr c h, fun k => struct.stable p fun c => k (e.mp c)⟩
theorem eqv_nn {P Q : Prop} (h : ¬¬ P ↔ ¬¬ Q) : Eqv P Q := Eqv.of_nn h
/-! φ!R, φ!(κ, α), A!(α, y) and φ!(A, R) for letters -/
theorem clsApp2 (κ : den (Ty.pred1 L)) (R : den L) : holds (relClsApp κ (pf2 R)) ↔ ¬¬ κ.f R :=
  have e : Same2 (re fun z w => holds (.app2 R z w)) R := fun _ _ => nn _
  iff_nn ((rel_iff (pf2 R) (fun θ => .app1 κ θ) fun _ k => (ext1 κ k).neg.neg).trans ((nn _).trans (ext1 κ fun _ => near2 e)))
theorem ciApp (A : den (Ty.pred2 C .ind)) (α : den C) (y : den .ind) : holds (relCIApp A (pf α) y) ↔ ¬¬ A.f α y :=
  have e : Same1 (cl fun z => holds (.app1 α z)) α := fun _ => nn _
  iff_nn ((cls_iff (pf α) (fun θ => .app2 A θ y) fun _ k => (ext2 A k fun _ => near_refl _ y).neg.neg).trans ((nn _).trans (ext2 A (fun _ => near1 e) fun _ => near_refl _ y)))
/-- the values of φ at letters, where the letters are given by functions with the same values -/
theorem kcApp (φ : den (Ty.pred2 (Ty.pred1 L) C)) (κ : den (Ty.pred1 L)) (α : den C) : holds (relKCApp φ (relClsApp κ) (pf α)) ↔ ¬¬ φ.f κ α :=
  ⟨fun h c => struct.holds_ex.mp h fun ⟨κ', h⟩ => struct.holds_ex.mp (struct.holds_and.mp h).2 fun ⟨_, k⟩ =>
      have e1 (R) := struct.holds_iff.mp ((struct.holds_and.mp h).1 R)
      have e2 (x) := struct.holds_iff.mp ((struct.holds_and.mp k).1 x)
      (struct.holds_and.mp k).2 ((ext2 φ (fun _ R _ => eqv_nn ((clsApp2 κ R).symm.trans ((e1 R).trans (clsApp2 κ' R)))) fun _ => near1 fun x => eqv_nn (e2 x).symm).mp c),
   fun h => struct.holds_ex.mpr fun c => c ⟨κ, hand (fun _ => struct.holds_iff.mpr Iff.rfl) (struct.holds_ex.mpr fun c => c ⟨α, hand (fun _ => struct.holds_iff.mpr Iff.rfl) h⟩)⟩⟩
theorem arApp (φ : den (Ty.pred2 (Ty.pred2 C .ind) L)) (A : den (Ty.pred2 C .ind)) (R : den L) : holds (relARApp φ (relCIApp A) (pf2 R)) ↔ ¬¬ φ.f A R :=
  ⟨fun h c => struct.holds_ex.mp h fun ⟨A', h⟩ => struct.holds_ex.mp (struct.holds_and.mp h).2 fun ⟨_, k⟩ =>
      have e1 (α) (y) := struct.holds_iff.mp ((struct.holds_and.mp h).1 α y)
      have e2 (x) (y) := struct.holds_iff.mp ((struct.holds_and.mp k).1 x y)
      (struct.holds_and.mp k).2 ((ext2 φ (fun _ α y _ _ => eqv_nn ((ciApp A α y).symm.trans ((e1 α y).trans (ciApp A' α y)))) fun _ => near2 fun x y => eqv_nn (e2 x y).symm).mp c),
   fun h => struct.holds_ex.mpr fun c => c ⟨A, hand (fun _ _ => struct.holds_iff.mpr Iff.rfl) (struct.holds_ex.mpr fun c => c ⟨R, hand (fun _ _ => struct.holds_iff.mpr Iff.rfl) h⟩)⟩⟩
/-! Identical things have the same values. -/
theorem ident1 {κ κ' : den (Ty.pred1 L)} (h : holds (ident κ κ')) (R : den L) : ¬¬ κ.f R → ¬¬ κ'.f R :=
  struct.holds_imp.mp (h ⟨fun κ => κ.f R, fun _ _ => R, fun _ _ _ h => h R fun _ => ⟨.leaf, fun δ => near_refl δ R⟩⟩)
theorem ident2 {A A' : den (Ty.pred2 C .ind)} (h : holds (ident A A')) (α : den C) (y : den .ind) : ¬¬ A.f α y → ¬¬ A'.f α y :=
  struct.holds_imp.mp (h ⟨fun A => A.f α y, fun _ => (fun _ => α, fun _ => y), fun _ _ _ h => h α y (fun _ => ⟨.leaf, fun δ => near_refl δ α⟩) fun e => nomatch e⟩)
theorem ident_self {a : Ty} (x : den a) : holds (ident x x) := fun _ => struct.holds_imp.mpr id
/-- κ = R̂(GR), written out: then each relation of κ has G, and it is so if κ has just the relations that have G -/
theorem eqCls_to {κ : den (Ty.pred1 L)} {G : (den .ind → den .ind → QF den) → QF den} (h : holds (relClsEq (relClsApp κ) G)) (R : den L) (k : κ.f R) : holds (G (pf2 R)) :=
  struct.stable _ fun c => struct.holds_ex.mp h fun ⟨φ, h⟩ => struct.holds_ex.mp (struct.holds_and.mp h).2 fun ⟨θ, l⟩ =>
    c ((struct.holds_iff.mp ((struct.holds_and.mp l).1 R)).mpr ((clsApp2 θ R).mpr (ident1 (struct.holds_and.mp l).2 R
      ((clsApp2 φ R).mp ((struct.holds_iff.mp ((struct.holds_and.mp h).1 R)).mp ((clsApp2 κ R).mpr fun n => n k))))))
theorem eqCls_of {κ : den (Ty.pred1 L)} {G : (den .ind → den .ind → QF den) → QF den} (h : ∀ R, holds (G (pf2 R)) ↔ ¬¬ κ.f R) : holds (relClsEq (relClsApp κ) G) :=
  struct.holds_ex.mpr fun c => c ⟨κ, hand (fun _ => struct.holds_iff.mpr Iff.rfl) (struct.holds_ex.mpr fun c => c ⟨κ, hand (fun R => struct.holds_iff.mpr ((h R).trans (clsApp2 κ R).symm)) (ident_self κ)⟩)⟩
theorem eqCI_to {A : den (Ty.pred2 C .ind)} {G : (den .ind → QF den) → den .ind → QF den} (h : holds (relCIEq (relCIApp A) G)) (α : den C) (y : den .ind) (k : A.f α y) : holds (G (pf α) y) :=
  struct.stable _ fun c => struct.holds_ex.mp h fun ⟨φ, h⟩ => struct.holds_ex.mp (struct.holds_and.mp h).2 fun ⟨θ, l⟩ =>
    c ((struct.holds_iff.mp ((struct.holds_and.mp l).1 α y)).mpr ((ciApp θ α y).mpr (ident2 (struct.holds_and.mp l).2 α y
      ((ciApp φ α y).mp ((struct.holds_iff.mp ((struct.holds_and.mp h).1 α y)).mp ((ciApp A α y).mpr fun n => n k))))))
theorem eqCI_of {A : den (Ty.pred2 C .ind)} {G : (den .ind → QF den) → den .ind → QF den} (h : ∀ α y, holds (G (pf α) y) ↔ ¬¬ A.f α y) : holds (relCIEq (relCIApp A) G) :=
  struct.holds_ex.mpr fun c => c ⟨A, hand (fun _ _ => struct.holds_iff.mpr Iff.rfl) (struct.holds_ex.mpr fun c => c ⟨A, hand (fun α y => struct.holds_iff.mpr ((h α y).trans (ciApp A α y).symm)) (ident_self A)⟩)⟩
end CountableValues
section
variable {V : Ty → Type}
/-- D is given where functions are formulas with apparent variables for individuals; -/
theorem D_individuals : QThm (sysWithin (V := V) .individuals) (GivenD V .ind .ind) := with_T (given_of (presupposes_within .individuals).low domCls domOf
  (fun R x => q10_11_281 fun y => holds_letter R x y) (given% (presupposes_within (V := V) .individuals)) fun _ _ _ => byLogic% 100000)
/-- and ᗡ, -/
theorem convD_individuals : QThm (sysWithin (V := V) .individuals) (GivenConvD V .ind .ind) := with_T (given_of (presupposes_within .individuals).low cdomCls cdomOf
  (fun R y => q10_11_281 fun x => holds_letter R x y) (given% (presupposes_within (V := V) .individuals)) fun _ _ _ => byLogic% 100000)
/-- and C. -/
abbrev fldOf (R : V (Ty.pred2 .ind .ind)) (x : V .ind) : QF V := ex fun y => .or (.app2 R x y) (.app2 R y x)
theorem C_individuals : QThm (sysWithin (V := V) .individuals) (GivenC V .ind) := with_T (given_of (presupposes_within .individuals).low fldCls fldOf
  (fun R x => q10_11_281 fun y => iff_or' (holds_letter R x y) (holds_letter R y x)) (given% (presupposes_within (V := V) .individuals)) fun _ _ _ => byLogic% 100000)
end
namespace CountableValues
open Far (Eqv none1 none2 GivenSg GivenGs)
theorem eqv_stable {P Q : Prop} (h : ¬¬ Eqv P Q) : Eqv P Q := ⟨fun c q => h fun h => h.mp c q, fun c p => h fun h => h.mpr c p⟩
/-- `α = Λ` is given there as a function of α, and so D, ᗡ and C are. -/
def isEmpty : den (Ty.pred1 C) := ⟨fun α => Same1 no1 α, fun _ => (side C).d₀, fun _ _ _ h => same1_congr (same1 h)⟩
theorem empty : holds (EmptyGiven den) := struct.holds_ex.mpr fun c => c ⟨isEmpty, fun α => struct.holds_iff.mpr
  ((iff_nn ((cls_iff (pf α) (fun θ => .app1 isEmpty θ) fun _ k => (ext1 isEmpty k).neg.neg).trans ((nn _).trans (ext1 isEmpty fun _ => near1 (β := α) fun _ => nn _)))).trans
    ⟨fun c x n => n fun p => c fun s => (s x).mp id p, fun h c => c fun x => ⟨fun _ p => h x fun n => n p, fun _ => id⟩⟩)⟩
theorem of_empty {p : QF den} (h : QThm (sysWithin .individuals) p) : holds p := struct.holds_imp.mp (sound base (base'.under h)) empty
theorem D_true : holds (GivenD den .ind .ind) := of_empty D_individuals
theorem convD_true : holds (GivenConvD den .ind .ind) := of_empty convD_individuals
theorem C_true : holds (GivenC den .ind) := of_empty C_individuals
theorem letter (R : den L) (x y : den .ind) : holds (relHolds x (pf2 R) y) ↔ ¬¬ R.f x y := struct.holds_iff.mp (sound base (holds_letter R x y))
/-- α = x̂φx, for a letter α, says that they have the same members. -/
theorem eq_iff (α : den C) (φ : den .ind → QF den) {χ : den .ind → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ χ x) : holds (clsEq (pf α) φ) ↔ ∀ x, Eqv (α.f x) (χ x) :=
  (struct.holds_iff.mp (sound base (clsEq_rep base'.low (pf α) φ (rep1_var α)))).trans
    ⟨fun k x => eqv_nn ((struct.holds_iff.mp (k x)).trans (h x)), fun k x => struct.holds_iff.mpr ((k x).nn.trans (h x).symm)⟩
/-! ## What is not given there -/
theorem none_iff {χ : den .ind → Prop} : (∀ x, Eqv (no1.f x) (χ x)) ↔ ∀ x, ¬ χ x := forall_congr' fun _ => ⟨fun h => h.mp id, fun h => ⟨fun _ => h, fun _ => id⟩⟩
theorem nn_same2 {R : den L} : ¬¬ Same2 no2 R ↔ ∀ x y, ¬ R.f x y := ⟨fun c x y p => c fun s => (s x y).mp id p, fun h c => c fun x y => ⟨fun _ => h x y, fun _ => id⟩⟩
/-- Whether A = α̂ŷ(αGy) depends on the values of A for every α, where αGy is `α = Λ`. -/
theorem not_AR {Ψ : ((den .ind → QF den) → den .ind → QF den) → (den .ind → den .ind → QF den) → QF den} (G : (den .ind → QF den) → den .ind → QF den)
    (e : ∀ A, Ψ (relCIApp A) (pf2 no2) = relCIEq (relCIApp A) G) (n : ∀ α y, holds (G (pf α) y) ↔ ¬¬ Same1 no1 α) : holds (.neg (relAR Ψ fun _ => T)) := fun h =>
  struct.holds_ex.mp h fun ⟨φ, h⟩ =>
    have v (A : den (Ty.pred2 C .ind)) : holds (relCIEq (relCIApp A) G) ↔ ¬¬ φ.f A no2 := e A ▸ (struct.holds_iff.mp ((struct.holds_and.mp h).1 A no2)).trans (arApp φ A no2)
    let A₀ : den (Ty.pred2 C .ind) := ⟨fun α _ => Same1 no1 α, fun _ _ => ((side C).d₀, ()), fun _ _ _ _ _ h _ => same1_congr (same1 h)⟩
    have ⟨α, hα, new⟩ := new1 (φ.M A₀ no2).1.1
    have near : Near (φ.M A₀ no2).1 A₀ (also2 A₀ α) := fun _ _ hβ _ => have ⟨i, hi⟩ := hβ rfl
      ⟨fun c => fun | .inl p => c p | .inr q => new i fun x => (same1 (hi fun _ => Tr.leaf) x).trans (q x).symm, fun c p => c (.inl p)⟩
    have k := (v (also2 A₀ α)).mpr ((φ.ok rfl _ _ _ _ near (near_refl _ no2)).nn.mp ((v A₀).mp (eqCI_of n)))
    (n α Tr.leaf).mp (eqCI_to k α Tr.leaf (.inr fun _ => Eqv.refl _)) hα
theorem no_sg : holds (.neg (GivenSg den)) := not_AR (relReferents (pf2 no2)) (fun _ => rfl) fun α y =>
  (eq_iff α _ fun x => letter no2 x y).trans ⟨fun h c => c fun x => (h x).symm, fun h x => eqv_stable fun c => h fun k => c (k x).symm⟩
theorem no_gs : holds (.neg (GivenGs den)) := not_AR (relRelata (pf2 no2)) (fun _ => rfl) fun α x =>
  (eq_iff α _ fun y => letter no2 x y).trans ⟨fun h c => c fun x => (h x).symm, fun h x => eqv_stable fun c => h fun k => c (k x).symm⟩
/-- Whether κ = R̂(Λ = Φ‘R) depends on the values of κ for every R, where Λ = Φ‘R says that R is Λ̇. -/
theorem not_KC {Ψ : (den .ind → QF den) → (den .ind → den .ind → QF den) → QF den} (n : ∀ R : den L, holds (relCRHolds (pf no1) Ψ (pf2 R)) ↔ ¬¬ Same2 no2 R) :
    holds (.neg (relKC (relRelataCR Ψ) fun _ => T)) := fun h =>
  struct.holds_ex.mp h fun ⟨φ, h⟩ =>
    have v (κ : den (Ty.pred1 L)) : holds (relClsEq (relClsApp κ) fun R => relCRHolds (pf no1) Ψ R) ↔ ¬¬ φ.f κ no1 := (struct.holds_iff.mp ((struct.holds_and.mp h).1 κ no1)).trans (kcApp φ κ no1)
    let κ₀ : den (Ty.pred1 L) := ⟨fun R => Same2 no2 R, fun _ => (side L).d₀, fun _ _ _ h => same2_congr (same2 h)⟩
    have ⟨R, hR, new⟩ := new2 (φ.M κ₀ no1).1
    have near : Near (φ.M κ₀ no1).1 κ₀ (also κ₀ R) := fun _ hQ => have ⟨i, hi⟩ := hQ rfl
      ⟨fun c => fun | .inl p => c p | .inr q => new i fun x y => (same2 (hi (fun _ => Tr.leaf, fun _ => Tr.leaf)) x y).trans (q x y).symm, fun c p => c (.inl p)⟩
    have k := (v (also κ₀ R)).mpr ((φ.ok rfl _ _ _ _ near (near_refl _ no1)).nn.mp ((v κ₀).mp (eqCls_of n)))
    (n R).mp (eqCls_to k R (.inr fun _ _ => Eqv.refl _)) hR
/-- αΨR, written out for a relation Ψ that is given -/
theorem cr_iff {Ψ : (den .ind → QF den) → (den .ind → den .ind → QF den) → QF den} (g : holds (relCR Ψ fun _ => T)) (α : den C) (R : den L) :
    holds (relCRHolds (pf α) Ψ (pf2 R)) ↔ holds (Ψ (pf α) (pf2 R)) :=
  ⟨fun h => struct.stable _ fun c => struct.holds_ex.mp h fun ⟨_, h⟩ => c ((struct.holds_iff.mp ((struct.holds_and.mp h).1 α R)).mpr (struct.holds_and.mp h).2),
   fun k => struct.stable _ fun c => struct.holds_ex.mp g fun ⟨φ, h⟩ => c (struct.holds_ex.mpr fun c => c ⟨φ, hand (struct.holds_and.mp h).1 ((struct.holds_iff.mp ((struct.holds_and.mp h).1 α R)).mp k)⟩)⟩
theorem ex_none {φ : den .ind → QF den} {χ : den .ind → Prop} (h : ∀ x, holds (φ x) ↔ ¬¬ χ x) : holds (ex φ) ↔ ¬¬ ∃ x, χ x :=
  struct.holds_ex.trans ⟨fun k c => k fun ⟨x, k⟩ => (h x).mp k fun k => c ⟨x, k⟩, fun k c => k fun ⟨x, k⟩ => c ⟨x, (h x).mpr fun n => n k⟩⟩
theorem no_dm : holds (.neg (relKC (𝐃⃖ : ((den .ind → den .ind → QF den) → QF den) → (den .ind → QF den) → QF den) fun _ => T)) := not_KC (Ψ := 𝐃) fun R =>
  (cr_iff D_true no1 R).trans ((eq_iff no1 _ (χ := fun x => ∃ y, R.f x y) fun x => ex_none (letter R x)).trans
    (none_iff.trans ((forall_congr' fun _ => ⟨fun h y p => h ⟨y, p⟩, fun h ⟨y, p⟩ => h y p⟩).trans nn_same2.symm)))
theorem no_cd : holds (.neg (relKC (ᗡ⃖ : ((den .ind → den .ind → QF den) → QF den) → (den .ind → QF den) → QF den) fun _ => T)) := not_KC (Ψ := ᗡ) fun R =>
  (cr_iff convD_true no1 R).trans ((eq_iff no1 _ (χ := fun y => ∃ x, R.f x y) fun y => ex_none fun x => letter R x y).trans
    (none_iff.trans ((⟨fun h x y p => h y ⟨x, p⟩, fun h y ⟨x, p⟩ => h x y p⟩ : (∀ y, ¬ ∃ x, R.f x y) ↔ _).trans nn_same2.symm)))
theorem no_fd : holds (.neg (relKC (𝐂⃖ : ((den .ind → den .ind → QF den) → QF den) → (den .ind → QF den) → QF den) fun _ => T)) := not_KC (Ψ := 𝐂) fun R =>
  (cr_iff C_true no1 R).trans ((eq_iff no1 _ (χ := fun x => ∃ y, R.f x y ∨ R.f y x) fun x => ex_none fun y =>
      (⟨fun c n => c ⟨fun p => (letter R x y).mp p fun p => n (.inl p), fun p => (letter R y x).mp p fun p => n (.inr p)⟩,
        fun c n => c fun | .inl p => n.1 ((letter R x y).mpr fun n => n p) | .inr p => n.2 ((letter R y x).mpr fun n => n p)⟩ : holds (.or _ _) ↔ ¬¬ (R.f x y ∨ R.f y x))).trans
    (none_iff.trans ((⟨fun h x y p => h x ⟨y, .inl p⟩, fun h x ⟨y, p⟩ => p.elim (h x y) (h y x)⟩ : (∀ x, ¬ ∃ y, R.f x y ∨ R.f y x) ↔ _).trans nn_same2.symm)))
/-- The relation `α = Λ`, and Λ̇: A = R⃗ is true of these. -/
def toNone : den (Ty.pred2 C .ind) := ⟨fun α _ => Same1 no1 α, fun _ _ => ((side C).d₀, ()), fun _ _ _ _ _ h _ => same1_congr (same1 h)⟩
theorem no1_none : holds (none1 no1) := fun _ n => n id
theorem no2_none : holds (none2 no2) := fun _ _ n => n id
theorem toNone_val : holds (.all fun α : den C => .all fun y : den .ind => iff (.app2 toNone α y) (.all fun x => iff (.app1 α x) (.app2 no2 x y))) := fun _ _ =>
  struct.holds_iff.mpr ⟨fun h x => struct.holds_iff.mpr ⟨fun p => (h fun h => p fun p => (h x).mp id p).elim, fun p => (p id).elim⟩,
    fun h c => c fun x => ⟨fun _ p => (struct.holds_iff.mp (h x)).mp (fun n => n p) id, fun _ => id⟩⟩
theorem toNone_val' : holds (.all fun α : den C => .all fun y : den .ind => iff (.app2 toNone α y) (.all fun x => iff (.app1 α x) (.app2 no2 y x))) := fun _ _ =>
  struct.holds_iff.mpr ⟨fun h x => struct.holds_iff.mpr ⟨fun p => (h fun h => p fun p => (h x).mp id p).elim, fun p => (p id).elim⟩,
    fun h c => c fun x => ⟨fun _ p => (struct.holds_iff.mp (h x)).mp (fun n => n p) id, fun _ => id⟩⟩
end CountableValues
end WithoutRed
end PM
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
/-- the proof that a proposition fails in the structure: the values of the letters, the facts, and that they are true -/
elab "failsMany% " c:ident "[" vs:term,* "]" e:term:max he:term:max : term => do
  failsFrom (← realizeGlobalConstNoOverloadWithInfo c) ``ClassesOnly ``CountableValues.refute (Lean.mkConst ``CountableValues.den) (← mkEqRefl (Lean.mkConst ``Unit.unit)) vs.getElems e he
end SpareRed
namespace PM
namespace WithoutRed
open QF CountableValues
open Far (none1 none2 GivenSg GivenGs)
/-- ✱32·2 `A sg R . ≡ . A = R⃗` -/
theorem not_32_2_classes : notTheorem% q32_2 ClassesOnly := failsMany% q32_2 [toNone, no2]
  (fun V A R => QF.and (.neg (GivenSg V)) (.all fun α => .all fun y => iff (.app2 A α y) (.all fun x => iff (.app1 α x) (.app2 R x y)))) (hand no_sg toNone_val)
/-- ✱32·201 `A gs R . ≡ . A = R⃖` -/
theorem not_32_201_classes : notTheorem% q32_201 ClassesOnly := failsMany% q32_201 [toNone, no2]
  (fun V A R => QF.and (.neg (GivenGs V)) (.all fun α => .all fun y => iff (.app2 A α y) (.all fun x => iff (.app1 α x) (.app2 R y x)))) (hand no_gs toNone_val')
/-- ✱33·6 `R ∈ D⃖‘α . ≡ . α = D‘R` -/
theorem not_33_6_classes : notTheorem% q33_6 ClassesOnly := failsMany% q33_6 [no1, no2]
  (fun V α R => QF.and (QF.and (GivenD V .ind .ind) (.neg (relKC (𝐃⃖ : ((V .ind → V .ind → QF V) → QF V) → (V .ind → QF V) → QF V) fun _ => T))) (QF.and (none1 α) (none2 R)))
  (hand (hand D_true no_dm) (hand no1_none no2_none))
/-- ✱33·61 `R ∈ ᗡ⃖‘α . ≡ . α = ᗡ‘R` -/
theorem not_33_61_classes : notTheorem% q33_61 ClassesOnly := failsMany% q33_61 [no1, no2]
  (fun V α R => QF.and (QF.and (GivenConvD V .ind .ind) (.neg (relKC (ᗡ⃖ : ((V .ind → V .ind → QF V) → QF V) → (V .ind → QF V) → QF V) fun _ => T))) (QF.and (none1 α) (none2 R)))
  (hand (hand convD_true no_cd) (hand no1_none no2_none))
/-- ✱33·62 `R ∈ C⃖‘α . ≡ . α = C‘R` -/
theorem not_33_62_classes : notTheorem% q33_62 ClassesOnly := failsMany% q33_62 [no1, no2]
  (fun V α R => QF.and (QF.and (GivenC V .ind) (.neg (relKC (𝐂⃖ : ((V .ind → V .ind → QF V) → QF V) → (V .ind → QF V) → QF V) fun _ => T))) (QF.and (none1 α) (none2 R)))
  (hand (hand C_true no_fd) (hand no1_none no2_none))
end WithoutRed
end PM

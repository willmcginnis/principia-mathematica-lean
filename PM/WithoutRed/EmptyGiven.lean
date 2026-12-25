import PM.WithoutRed.Contexts
import PM.WithoutRed.Supplied
import PM.WithoutRed.ByHand
/-!
  What becomes a theorem if statements about classes are granted as functions of individuals (docs/REDUCIBILITY_MAP_RELATIONS.md).

  Suppose that `α = Λ` is given as a function of α: some predicative F! is true of the class Λ and of no other (`EmptyGiven`). Then F!{ŷ(xRy)} says `∼(∃y) . xRy`, and
  F!{ẑ∼φ(z, x)} says `(z) . φ(z, x)`. So in a system that meets `ForContexts` the classes x̂{(∃y) . xRy} and ŷ{(∃x) . xRy} are given for every predicative R, and in one that
  meets `ForStatements` everything of the kind `InIndividuals` and `InIndividuals2` is.

  Now D is defined by `α = x̂{(∃y) . xRy}` (✱33·01), and is given only if some predicative φ!(α, R) has the values of this identity (✱21·01). Put Λ̇ for R, and
  φ!(α, Λ̇) says of α that it is Λ. So a premiss with D‘R in it, which is false unless D is given, makes `α = Λ` given, and with it all of this. That
  is why some laws with D or ᗡ in a premiss need no axiom where such statements are granted (`EmptyGiven.of_D` and the like).

  `provable_under`: let S' have neither axiom of reducibility. If each case of its comprehension follows in S from a proposition H, then so does each of its theorems. So
  every theorem of `sysIndividuals` follows in S from the premiss that `α = Λ` is given, if S meets `ForStatements` (`ForStatements.under`), and every theorem of
  `sysDomains`, if S meets `ForContexts` (`ForContexts.under`).
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S S' : Sys V}

/-! ## A proposition from which comprehension follows -/
theorem weak (H : QF V) {p : QF V} (h : QThm S p) : QThm S (imp H p) := QThm.mp h (QL.t2_02 _ _)
/-- If S' has neither axiom of reducibility, and each case of its comprehension follows in S from H, then so does each of its theorems. -/
theorem provable_under {H : QF V} (hr : S'.red = false)
    (h1 : ∀ {a : Ty} {k : Nat} (ψ : V a → QF V), S'.style.adm1 k ψ → QThm S (imp H (ex (τ := .fn1 a k) fun f => fiff ψ fun x => .app1 f x)))
    (h2 : ∀ {a b : Ty} {k : Nat} (ψ : V a → V b → QF V), S'.style.adm2 k ψ →
      QThm S (imp H (ex (τ := .fn2 a b k) fun f => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y))))
    {p : QF V} (h : QThm S' p) : QThm S (imp H p) := by
  induction h with
  | mp _ _ ih1 ih2 => exact QThm.mp ih1 (QThm.mp ih2 (QL.t2_77 _ _ _))
  | taut p => exact weak H (.taut p)
  | add p q => exact weak H (.add p q)
  | perm p q => exact weak H (.perm p q)
  | assoc p q r => exact weak H (.assoc p q r)
  | sum p q r => exact weak H (.sum p q r)
  | inst φ y => exact weak H (.inst φ y)
  | gen _ ih => exact q10_11_21 ih
  | distrib p φ => exact weak H (.distrib p φ)
  | compr1 _ ψ h => exact h1 ψ h
  | compr2 _ ψ h => exact h2 ψ h
  | red1 h _ => exact Bool.noConfusion (hr.symm.trans h)
  | red2 h _ => exact Bool.noConfusion (hr.symm.trans h)

/-- F!α says of a class α that it has no members. -/
abbrev TestsEmpty (F : V (Ty.pred1 (Ty.pred1 .ind))) : QF V := .all fun α => iff (clsApp F (pf α)) (.all fun x => .neg (.app1 α x))
/-- `α = Λ` is given as a function of α. -/
def EmptyGiven (V : Ty → Type) : QF V := ex fun F : V (Ty.pred1 (Ty.pred1 .ind)) => TestsEmpty F
theorem EmptyGiven.elim {p : QF V} (h : ∀ F, QThm S (imp (TestsEmpty F) p)) : QThm S (imp (EmptyGiven V) p) := QThm.mp (q10_11 h) (qiffMp (q10_23 _ _))

/-! ## The domains -/
/-- S grants the restricted matrices (`Low false`), and F!{x̂(xRy)} and F!{ŷ(xRy)} are given in it as functions of an individual. -/
structure ForContexts (S : Sys V) : Prop where
  low : Low false S
  referents : ∀ (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred1 (Ty.pred1 .ind))), Rep1 S fun y => cls (fun x => .app2 R x y) fun θ => .app1 F θ
  relata : ∀ (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred1 (Ty.pred1 .ind))), Rep1 S fun x => cls (fun y => .app2 R x y) fun θ => .app1 F θ
theorem forContexts (h : Low false S) : ForContexts (withContexts S) := ⟨h.withContexts, given_referents h.compr, given_relata h.compr⟩
/-- `∼(∃y) . ρ(x, y)` is `F!{ŷρ(x, y)}`. -/
theorem none_given (ρ : V .ind → V .ind → QF V) (hr : ∀ x, Rep1 S (ρ x)) (F : V (Ty.pred1 (Ty.pred1 .ind)))
    (h : Rep1 S fun x => cls (ρ x) fun θ => .app1 F θ) : QThm S (imp (TestsEmpty F) (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .all fun y => .neg (ρ x y)) fun x => .app1 f x)) :=
  have k (x : V .ind) : QThm S (imp (ex fun θ : V (Ty.pred1 .ind) => fiff (ρ x) fun y => .app1 θ y)
      (imp (TestsEmpty F) (iff (cls (ρ x) fun θ => .app1 F θ) (.all fun y => .neg (ρ x y))))) := byLogic% 100000
  have l (C N : V .ind → QF V) : QThm S (imp (.all fun x => iff (C x) (N x)) (imp (ex (τ := Ty.pred1 .ind) fun f => fiff C fun x => .app1 f x)
      (ex (τ := Ty.pred1 .ind) fun f => fiff N fun x => .app1 f x))) := byLogic% 10000
  QThm.mp h (QThm.mp (qsyl (q10_11_21 fun x => QThm.mp (hr x) (k x)) (l _ _)) (QL.t2_04 _ _ _))
/-- S grants the restricted matrices, and the domain and the converse domain of every predicative relation of individuals are given in it. -/
structure ForDomains (S : Sys V) : Prop where
  low : Low false S
  dom : ∀ R : V (Ty.pred2 .ind .ind), Rep1 S (domOf R)
  cdom : ∀ R : V (Ty.pred2 .ind .ind), Rep1 S (cdomOf R)
/-- `(∃y) . xRy` and `(∃x) . xRy` -/
inductive IsDomain : {a : Ty} → (V a → QF V) → Prop where
  | dom (R : V (Ty.pred2 .ind .ind)) : IsDomain (domOf R)
  | cdom (R : V (Ty.pred2 .ind .ind)) : IsDomain (cdomOf R)
/-- The system that grants the restricted matrices and these. -/
abbrev sysDomains : Sys V := Sys.predicative ⟨fun k ψ => k = 0 ∧ (Built false ψ ∨ IsDomain ψ), fun k ψ => k = 0 ∧ Built2 false ψ⟩
theorem forDomains : ForDomains (sysDomains (V := V)) :=
  ⟨⟨rfl, fun _ h => ⟨rfl, .inl h⟩, fun _ h => ⟨rfl, h⟩⟩, fun R => .compr1 rfl _ ⟨rfl, .inr (.dom R)⟩, fun R => .compr1 rfl _ ⟨rfl, .inr (.cdom R)⟩⟩
theorem rep1_neg (hS : Low false S) {ψ : V .ind → QF V} (h : Rep1 S ψ) : Rep1 S fun x => .neg (ψ x) :=
  have l : QThm S (imp (.all fun f : V (Ty.pred1 .ind) => ex fun g : V (Ty.pred1 .ind) => fiff (fun x => .neg (.app1 f x)) fun x => .app1 g x)
      (imp (ex (τ := Ty.pred1 .ind) fun f => fiff ψ fun x => .app1 f x) (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .neg (ψ x)) fun x => .app1 f x))) := byLogic% 10000
  QThm.mp h (QThm.mp (q10_11 fun f => rep1_built hS _ (.neg (.app1 f))) l)
theorem rep1_or (hS : Low false S) {ψ χ : V .ind → QF V} (h : Rep1 S ψ) (k : Rep1 S χ) : Rep1 S fun x => .or (ψ x) (χ x) :=
  have l : QThm S (imp (.all fun f : V (Ty.pred1 .ind) => .all fun f' : V (Ty.pred1 .ind) => ex fun g : V (Ty.pred1 .ind) =>
        fiff (fun x => .or (.app1 f x) (.app1 f' x)) fun x => .app1 g x)
      (imp (ex (τ := Ty.pred1 .ind) fun f => fiff ψ fun x => .app1 f x) (imp (ex (τ := Ty.pred1 .ind) fun f => fiff χ fun x => .app1 f x)
        (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .or (ψ x) (χ x)) fun x => .app1 f x)))) := byLogic% 10000
  QThm.mp k (QThm.mp h (QThm.mp (q10_11 fun f => q10_11 fun f' => rep1_built hS _ (.or (.app1 f) (.app1 f'))) l))
/-- `(y) . φ(x, y)`, for a matrix φ -/
theorem rep1_all (hS : ForDomains S) {φ : V .ind → V .ind → QF V} (h : Built2 false φ) : Rep1 S fun x => .all fun y => φ x y :=
  have l : QThm S (imp (.all fun R : V (Ty.pred2 .ind .ind) => ex fun f : V (Ty.pred1 .ind) => fiff (domOf R) fun x => .app1 f x)
      (imp (.all fun f : V (Ty.pred1 .ind) => ex fun g : V (Ty.pred1 .ind) => fiff (fun x => .neg (.app1 f x)) fun x => .app1 g x)
      (imp (ex (τ := Ty.pred2 .ind .ind) fun R => fiff2 (fun x y => .neg (φ x y)) fun x y => .app2 R x y)
        (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .all fun y => φ x y) fun x => .app1 f x)))) := byLogic% 100000
  QThm.mp (rep2_built hS.low _ (.neg h)) (QThm.mp (q10_11 fun f => rep1_built hS.low _ (.neg (.app1 f))) (QThm.mp (q10_11 fun R => hS.dom R) l))
/-- Where the statements F!{ŷ(xRy)} are granted, what is proved with the domains given follows from `EmptyGiven`. -/
theorem ForContexts.under (hS : ForContexts S) {p : QF V} (h : QThm (sysDomains (V := V)) p) : QThm S (imp (EmptyGiven V) p) :=
  have neg_ (N C : V .ind → QF V) (h : ∀ x, QThm S (iff (C x) (.neg (N x)))) : QThm S (imp (ex (τ := Ty.pred1 .ind) fun f => fiff N fun x => .app1 f x)
      (ex (τ := Ty.pred1 .ind) fun f => fiff C fun x => .app1 f x)) :=
    have l : QThm S (imp (.all fun f : V (Ty.pred1 .ind) => ex fun g : V (Ty.pred1 .ind) => fiff (fun x => .neg (.app1 f x)) fun x => .app1 g x)
      (imp (.all fun x => iff (C x) (.neg (N x))) (imp (ex (τ := Ty.pred1 .ind) fun f => fiff N fun x => .app1 f x)
        (ex (τ := Ty.pred1 .ind) fun f => fiff C fun x => .app1 f x)))) := byLogic% 10000
    QThm.mp (q10_11 h) (QThm.mp (q10_11 fun f => rep1_built hS.low _ (.neg (.app1 f))) l)
  have ex_ (ρ : V .ind → V .ind → QF V) (x : V .ind) : QThm S (iff (ex fun y => ρ x y) (.neg (.all fun y => .neg (ρ x y)))) := byLogic% 1000
  have dom_ : ∀ {a : Ty} (ψ : V a → QF V), IsDomain ψ → QThm S (imp (EmptyGiven V) (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) := fun
    | _, .dom R => EmptyGiven.elim fun F => qsyl (none_given (fun x y => .app2 R x y) (fun x => rep1_built hS.low _ (.right R x (Nat.le_refl _))) F (hS.relata R F))
        (neg_ _ _ (ex_ fun x y => .app2 R x y))
    | _, .cdom R => EmptyGiven.elim fun F => qsyl (none_given (fun y x => .app2 R x y) (fun y => rep1_built hS.low _ (.left R y (Nat.le_refl _))) F (hS.referents R F))
        (neg_ _ _ (ex_ fun y x => .app2 R x y))
  provable_under (S' := sysDomains) rfl
    (fun ψ h => by obtain ⟨rfl, h⟩ := h; exact h.elim (fun h => weak _ (rep1_built hS.low ψ h)) (dom_ ψ))
    (fun ψ h => by obtain ⟨rfl, h⟩ := h; exact weak _ (rep2_built hS.low ψ h)) h

/-! ## Apparent variables for individuals -/
/-- S grants the restricted matrices, and the formulas of `St` are given in it as functions of one and of two individuals. -/
structure ForStatements (S : Sys V) : Prop where
  low : Low false S
  one : ∀ {φ : Vec V 1 → QF V}, St 1 φ → Rep1 S fun x => φ (x, ())
  two : ∀ {φ : Vec V 2 → QF V}, St 2 φ → Rep2 S fun x y => φ (x, y, ())
theorem forStatements (h : Low false S) : ForStatements (withStatements S) :=
  ⟨h.withStatements, fun k => .compr1 (S := withStatements S) h.compr _ (Or.inr ⟨rfl, .mk k⟩), fun k => .compr2 (S := withStatements S) h.compr _ (Or.inr ⟨rfl, .mk k⟩)⟩
theorem ForStatements.contexts (hS : ForStatements S) : ForContexts S := ⟨hS.low,
  fun R F => hS.one (φ := fun v => cls (fun x => .app2 R x v.1) fun θ => .app1 F θ) (.cls F (.app2 R (.pos .z) (.pos (.s .z)))),
  fun R F => hS.one (φ := fun v => cls (fun y => .app2 R v.1 y) fun θ => .app1 F θ) (.cls F (.app2 R (.pos (.s .z)) (.pos .z)))⟩
section
variable {j k : Nat} {θ : Vec V j → Vec V k} (hθ : ∀ i : Pos k, ViewV V j fun v => i.get (θ v))
include hθ
theorem view_comp {X : Vec V k → V .ind} (h : ViewV V k X) : ViewV V j fun v => X (θ v) := by
  cases h with
  | const c => exact .const c
  | pos i => exact hθ i
theorem terms_comp {xs : Vec V k → List (V .ind)} (h : Terms V k xs) : Terms V j fun v => xs (θ v) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (view_comp hθ h) ih
theorem view_lift : ∀ i : Pos (k + 1), ViewV V (j + 1) fun v : Vec V (j + 1) => i.get (V := V) (k := k + 1) (v.1, θ v.2)
  | none => .pos .z
  | some i => viewV_snd (hθ i)
end
/-- Fixed individuals may stand in some of the places. -/
theorem St.comp {k : Nat} {φ : Vec V k → QF V} (h : St k φ) : ∀ {j : Nat} (θ : Vec V j → Vec V k), (∀ i : Pos k, ViewV V j fun v => i.get (θ v)) → St j fun v => φ (θ v) := by
  induction h with
  | atom P h => intro _ _ hθ; exact .atom P (terms_comp hθ h)
  | app1 f h => intro _ _ hθ; exact .app1 f (view_comp hθ h)
  | app2 f h h' => intro _ _ hθ; exact .app2 f (view_comp hθ h) (view_comp hθ h')
  | neg _ ih => intro _ θ hθ; exact .neg (ih θ hθ)
  | or _ _ ih1 ih2 => intro _ θ hθ; exact .or (ih1 θ hθ) (ih2 θ hθ)
  | cls F _ ih => intro j θ hθ; exact .cls F (ih (fun v : Vec V (j + 1) => (v.1, θ v.2)) (view_lift hθ))
theorem St.at {k : Nat} {φ : Vec V (k + 1) → QF V} (h : St (k + 1) φ) (v : Vec V k) : St 1 fun u => φ (u.1, v) :=
  h.comp (fun u : Vec V 1 => (u.1, v)) fun
    | none => .pos .z
    | some i => .const (i.get v)
theorem terms_of {k : Nat} {Γ : List Ty} {e : Vec V k → Env V Γ} (he : ∀ {b : Ty} (i : Place Γ b), ViewV V k fun v => i.get (e v)) :
    (xs : List (Term V Γ .ind)) → Terms V k fun v => xs.map fun t => t.get (e v)
  | [] => .nil
  | x :: xs => .cons (viewV_term he x) (terms_of he xs)
theorem st_app1 {k : Nat} {b : Ty} {l : Nat} {F : Vec V k → V (.fn1 b l)} {X : Vec V k → V b} (hF : ViewV V k F) (hX : ViewV V k X)
    (h : (Ty.fn1 b l).ord ≤ 1) : St k fun v => .app1 (F v) (X v) := by
  have e := zero_of_ord h
  subst e
  have e := ind_of_ord (Nat.le_of_succ_le_succ h : b.ord ≤ 0)
  subst e
  cases hF with
  | const f => exact .app1 f hX
theorem st_app2 {k : Nat} {b c : Ty} {l : Nat} {F : Vec V k → V (.fn2 b c l)} {X : Vec V k → V b} {Y : Vec V k → V c} (hF : ViewV V k F)
    (hX : ViewV V k X) (hY : ViewV V k Y) (h : (Ty.fn2 b c l).ord ≤ 1) : St k fun v => .app2 (F v) (X v) (Y v) := by
  have e := zero_of_ord h
  subst e
  have h : max b.ord c.ord ≤ 0 := Nat.le_of_succ_le_succ h
  have e := ind_of_ord (Nat.le_trans (le_max_left' _ _) h)
  subst e
  have e := ind_of_ord (Nat.le_trans (le_max_right' _ _) h)
  subst e
  cases hF with
  | const f => exact .app2 f hX hY
/-- `(z) . a(z)` is `F!{ẑ∼b(z)}`, if a and b are equivalent. -/
theorem all_as_class (F : V (Ty.pred1 (Ty.pred1 .ind))) (a b : V .ind → QF V) (hr : Rep1 S fun z => .neg (b z)) (h : ∀ z, QThm S (imp (TestsEmpty F) (iff (a z) (b z)))) :
    QThm S (imp (TestsEmpty F) (iff (.all a) (cls (fun z => .neg (b z)) fun θ => .app1 F θ))) :=
  have l : QThm S (imp (ex (τ := Ty.pred1 .ind) fun f => fiff (fun z => .neg (b z)) fun z => .app1 f z) (imp (.all fun z => iff (a z) (b z)) (imp (TestsEmpty F)
      (iff (.all a) (cls (fun z => .neg (b z)) fun θ => .app1 F θ))))) := byLogic% 100000
  QThm.mp (qsyl (q10_11_21 h) (QThm.mp hr l)) (QL.t2_43 _ _)
/-- A formula with places for individuals, whose apparent variables are individuals, comes to one of `St`. -/
theorem Frm.st (hS : ForStatements S) {P : Ty → Bool} (hP : ∀ τ, P τ = true → τ.ord ≤ 0) (F : V (Ty.pred1 (Ty.pred1 .ind))) : {Γ : List Ty} → (A : Frm V Γ) →
    A.Ok P 0 → {k : Nat} → (e : Vec V k → Env V Γ) → (∀ {b : Ty} (i : Place Γ b), ViewV V k fun v => i.get (e v)) →
    ∃ φ : Vec V k → QF V, St k φ ∧ ∀ v, QThm S (imp (TestsEmpty F) (iff (A.den (e v)) (φ v)))
  | _, .atom P xs, _, _, _, he => ⟨_, .atom P (terms_of he xs), fun _ => imp_refl' _ _⟩
  | _, .app1 f x, h, _, _, he => ⟨_, st_app1 (viewV_term he f) (viewV_term he x) h.1, fun _ => imp_refl' _ _⟩
  | _, .app2 f x y, h, _, _, he => ⟨_, st_app2 (viewV_term he f) (viewV_term he x) (viewV_term he y) h.1, fun _ => imp_refl' _ _⟩
  | _, .neg A, h, _, e, he => have ⟨_, hφ, i⟩ := st hS hP F A h e he; ⟨_, .neg hφ, fun v => impIff_neg (i v)⟩
  | _, .or A B, h, _, e, he =>
    have ⟨_, hφ, i⟩ := st hS hP F A h.1 e he
    have ⟨_, hχ, j⟩ := st hS hP F B h.2 e he
    ⟨_, .or hφ hχ, fun v => impIff_or (i v) (j v)⟩
  | _, .all .ind A, h, k, e, he =>
    have ⟨φ, hφ, i⟩ := st hS hP F A h.2 (fun v : Vec V (k + 1) => (v.1, e v.2)) fun
      | .z => .pos .z
      | .s i => viewV_snd (he i)
    ⟨_, .cls F (.neg hφ), fun v => all_as_class F (fun z => A.den (z, e v)) (fun z => φ (z, v)) (hS.one (St.at (.neg hφ) v)) fun z => i (z, v)⟩
  | _, .all (.fn1 _ _) _, h, _, _, _ => nomatch ind_of_ord (hP _ h.1)
  | _, .all (.fn2 _ _ _) _, h, _, _, _ => nomatch ind_of_ord (hP _ h.1)
/-- a function of one individual, or of two, all of whose apparent variables are individuals -/
inductive InIndividuals : {a : Ty} → (V a → QF V) → Prop where
  | mk (A : Frm V [.ind]) : A.Ok (Apparent.individuals.at_ .ind) 0 → InIndividuals (a := .ind) fun x => A.den (x, ())
inductive InIndividuals2 : {a b : Ty} → (V a → V b → QF V) → Prop where
  | mk (A : Frm V [.ind, .ind]) : A.Ok (fun τ => Apparent.individuals.at_ .ind τ || Apparent.individuals.at_ .ind τ) 0 →
      InIndividuals2 (a := .ind) (b := .ind) fun x y => A.den (x, y, ())
/-- The system that grants the restricted matrices and these. -/
abbrev sysIndividuals : Sys V := Sys.predicative ⟨fun k ψ => k = 0 ∧ (Built false ψ ∨ InIndividuals ψ), fun k ψ => k = 0 ∧ (Built2 false ψ ∨ InIndividuals2 ψ)⟩
theorem forIndividuals : ForIndividuals (sysIndividuals (V := V)) :=
  ⟨⟨rfl, fun _ h => ⟨rfl, .inl h⟩, fun _ h => ⟨rfl, .inl h⟩⟩, fun _ ⟨A, h, e⟩ => ⟨rfl, .inr (e ▸ .mk A h)⟩, fun _ ⟨A, h, e⟩ => ⟨rfl, .inr (e ▸ .mk A h)⟩⟩
/-- Where the formulas of `St` are granted, what is proved with apparent variables for individuals follows from `EmptyGiven`. -/
theorem ForStatements.under (hS : ForStatements S) {p : QF V} (h : QThm (sysIndividuals (V := V)) p) : QThm S (imp (EmptyGiven V) p) :=
  have one_ : ∀ {a : Ty} (ψ : V a → QF V), InIndividuals ψ → QThm S (imp (EmptyGiven V) (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) := fun
    | _, .mk A h => EmptyGiven.elim fun F =>
      have ⟨φ, hφ, i⟩ := A.st hS (fun _ => Apparent.individuals.ord) F h (fun v : Vec V 1 => (v.1, ())) fun
        | .z => .pos .z
      have l (a b : V .ind → QF V) : QThm S (imp (ex (τ := Ty.pred1 .ind) fun f => fiff b fun x => .app1 f x) (imp (.all fun x => iff (a x) (b x))
          (ex (τ := Ty.pred1 .ind) fun f => fiff a fun x => .app1 f x))) := byLogic% 10000
      qsyl (q10_11_21 fun x => i (x, ())) (QThm.mp (hS.one hφ) (l _ _))
  have two_ : ∀ {a b : Ty} (ψ : V a → V b → QF V), InIndividuals2 ψ →
      QThm S (imp (EmptyGiven V) (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y))) := fun
    | _, .mk A h => EmptyGiven.elim fun F =>
      have ⟨φ, hφ, i⟩ := A.st hS (fun _ => Apparent.individuals.ord2) F h (fun v : Vec V 2 => (v.1, v.2.1, ())) fun
        | .z => .pos .z
        | .s .z => .pos (.s .z)
      have l (a b : V .ind → V .ind → QF V) : QThm S (imp (ex (τ := Ty.pred2 .ind .ind) fun f => fiff2 b fun x y => .app2 f x y) (imp (.all fun x => .all fun y => iff (a x y) (b x y))
          (ex (τ := Ty.pred2 .ind .ind) fun f => fiff2 a fun x y => .app2 f x y))) := byLogic% 10000
      qsyl (q10_11_21 fun x => q10_11_21 fun y => i (x, y, ())) (QThm.mp (hS.two hφ) (l _ _))
  provable_under (S' := sysIndividuals) rfl
    (fun ψ h => by obtain ⟨rfl, h⟩ := h; exact h.elim (fun h => weak _ (rep1_built hS.low ψ h)) (one_ ψ))
    (fun ψ h => by obtain ⟨rfl, h⟩ := h; exact h.elim (fun h => weak _ (rep2_built hS.low ψ h)) (two_ ψ)) h

/-! ## What makes `α = Λ` given -/
/-- α has no members. -/
abbrev Null1 (α : V (Ty.pred1 .ind)) : QF V := .all fun x => .neg (.app1 α x)
theorem null1_given (hS : Low false S) : QThm S (ex fun α : V (Ty.pred1 .ind) => Null1 α) :=
  have l (q : QF V) : QThm S (imp q (imp (ex (τ := Ty.pred1 .ind) fun f => fiff (fun _ => .neg q) fun x => .app1 f x) (ex fun α : V (Ty.pred1 .ind) => Null1 α))) := byLogic% 1000
  QThm.mp (rep1_built hS (fun _ => .neg T) (.const (.neg (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _))))) fun _ => .neg (.or .atom (.neg .atom))))
    (QThm.mp T_thm (l T))
/-- the same for a relation -/
abbrev Null2 (R : V (Ty.pred2 .ind .ind)) : QF V := .all fun x => .all fun y => .neg (.app2 R x y)
theorem null2_given (hS : Low false S) : QThm S (ex fun R : V (Ty.pred2 .ind .ind) => Null2 R) :=
  have l (q : QF V) : QThm S (imp q (imp (ex (τ := Ty.pred2 .ind .ind) fun f => fiff2 (fun _ _ => .neg q) fun x y => .app2 f x y) (ex fun R : V (Ty.pred2 .ind .ind) => Null2 R))) := byLogic% 1000
  QThm.mp (rep2_built hS (fun _ _ => .neg T) (.const (.neg (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _))))) fun _ => .neg (.or .atom (.neg .atom))))
    (QThm.mp T_thm (l T))
/-- If a relation of classes α to things R is given, and if for some R it holds of the class Λ alone, then `α = Λ` is given. The things are classes or relations, E
    says that two of them have the same extension, and N that one has none. -/
theorem EmptyGiven.of_given {σ : Ty} (hS : Low false S) (hσ : σ.ord ≤ 1) (E : V σ → V σ → QF V) (N : V σ → QF V) (Ψ : V (Ty.pred1 .ind) → V σ → QF V)
    (h1 : QThm S (ex N)) (h2 : ∀ θ R, QThm S (imp (E θ R) (imp (N R) (N θ)))) (h3 : ∀ α R, QThm S (imp (N R) (iff (Ψ α R) (Null1 α)))) (h4 : ∀ θ, QThm S (E θ θ)) :
    QThm S (imp (ex fun φ : V (Ty.pred2 (Ty.pred1 .ind) σ) => QF.and (.all fun α => .all fun R => iff (Ψ α R)
      (ex fun χ : V (Ty.pred1 .ind) => QF.and (fiff (fun x => .app1 χ x) fun x => .app1 α x) (ex fun θ => QF.and (E θ R) (.app2 φ χ θ)))) T) (EmptyGiven V)) :=
  let G (φ : V (Ty.pred2 (Ty.pred1 .ind) σ)) : QF V := .all fun α => .all fun R => iff (Ψ α R)
      (ex fun χ : V (Ty.pred1 .ind) => QF.and (fiff (fun x => .app1 χ x) fun x => .app1 α x) (ex fun θ => QF.and (E θ R) (.app2 φ χ θ)))
  have k1 (φ) : QThm S (imp (G φ) (ex fun θ => QF.and (N θ) (ex fun χ => QF.and (Null1 χ) (.app2 φ χ θ)))) :=
    have l : QThm S (imp (ex N) (imp (ex Null1) (imp (.all fun θ => .all fun R => imp (E θ R) (imp (N R) (N θ))) (imp (.all fun α => .all fun R => imp (N R) (iff (Ψ α R) (Null1 α)))
        (imp (G φ) (ex fun θ => QF.and (N θ) (ex fun χ => QF.and (Null1 χ) (.app2 φ χ θ)))))))) := byLogic% 100000
    QThm.mp (q10_11 fun α => q10_11 fun R => h3 α R) (QThm.mp (q10_11 fun θ => q10_11 fun R => h2 θ R)
      (QThm.mp (null1_given hS) (QThm.mp h1 l)))
  have k2 (φ θ) : QThm S (imp (G φ) (imp (QF.and (N θ) (ex fun χ => QF.and (Null1 χ) (.app2 φ χ θ))) (EmptyGiven V))) :=
    have l : QThm S (imp (E θ θ) (imp (.all fun α => imp (N θ) (iff (Ψ α θ) (Null1 α))) (imp (ex fun F : V (Ty.pred1 (Ty.pred1 .ind)) => fiff (fun α => .app2 φ α θ) fun α => .app1 F α)
        (imp (G φ) (imp (QF.and (N θ) (ex fun χ => QF.and (Null1 χ) (.app2 φ χ θ))) (ex fun F : V (Ty.pred1 (Ty.pred1 .ind)) => TestsEmpty F)))))) := byLogic% 1000000
    QThm.mp (rep1_built hS _ (.left φ θ hσ)) (QThm.mp (q10_11 fun α => h3 α θ) (QThm.mp (h4 θ) l))
  QThm.mp (q10_11 fun φ => qsyl (QL.t3_26 _ _) (qsyl (qcomp (k1 φ) (QL.t2_08 _)) (QThm.mp (qsyl (QThm.mp (q10_11 fun θ => QThm.mp (k2 φ θ) (QL.t2_04 _ _ _)) (qiffMp (q10_23 _ _))) (QL.t2_08 _)) (QL.t3_31 _ _ _))))
    (qiffMp (q10_23 _ _))
/-- If D is given, `α = Λ` is, since `αDΛ̇` comes to it; -/
theorem EmptyGiven.of_D (hS : Low false S) : QThm S (imp (GivenD V .ind .ind) (EmptyGiven V)) :=
  of_given hS (Nat.le_refl _) (fun θ R => fiff2 (fun x y => .app2 θ x y) fun x y => .app2 R x y) Null2 (fun α R => 𝐃 (pf α) (pf2 R)) (null2_given hS)
    (fun _ _ => byLogic% 10000)
    (fun α R => qimpIffTransL (qiffTrans (clsEq_rep hS (pf α) (domCls (pf2 R)) (rep1_var α)) (iff_all' _ _ fun x => iff_right_congr (q10_11_281 fun y => holds_letter R x y))) (byLogic% 10000))
    fun _ => byLogic% 1000
/-- so with ᗡ, -/
theorem EmptyGiven.of_convD (hS : Low false S) : QThm S (imp (GivenConvD V .ind .ind) (EmptyGiven V)) :=
  of_given hS (Nat.le_refl _) (fun θ R => fiff2 (fun x y => .app2 θ x y) fun x y => .app2 R x y) Null2 (fun α R => ᗡ (pf α) (pf2 R)) (null2_given hS)
    (fun _ _ => byLogic% 10000)
    (fun α R => qimpIffTransL (qiffTrans (clsEq_rep hS (pf α) (cdomCls (pf2 R)) (rep1_var α)) (iff_all' _ _ fun y => iff_right_congr (q10_11_281 fun x => holds_letter R x y))) (byLogic% 10000))
    fun _ => byLogic% 1000
/-- and with C. -/
theorem EmptyGiven.of_C (hS : Low false S) : QThm S (imp (GivenC V .ind) (EmptyGiven V)) :=
  of_given hS (Nat.le_refl _) (fun θ R => fiff2 (fun x y => .app2 θ x y) fun x y => .app2 R x y) Null2 (fun α R => 𝐂 (pf α) (pf2 R)) (null2_given hS)
    (fun _ _ => byLogic% 10000)
    (fun α R => qimpIffTransL (qiffTrans (clsEq_rep hS (pf α) (fldCls (pf2 R)) (rep1_var α)) (iff_all' _ _ fun x => iff_right_congr (q10_11_281 fun y => iff_or' (holds_letter R x y) (holds_letter R y x))))
      (byLogic% 10000))
    fun _ => byLogic% 1000
/-- If R_∈ is given, for some predicative R, `α = Λ` is, since it is `α = R‘‘Λ`. -/
theorem EmptyGiven.of_eps (hS : Low false S) (R : V (Ty.pred2 .ind .ind)) : QThm S (imp (GivenEps (pf2 R)) (EmptyGiven V)) :=
  of_given hS (Nat.le_refl _) (fun θ β => fiff (fun x => .app1 θ x) fun x => .app1 β x) Null1 (fun α β => (pf2 R)₍∈₎ (pf α) (pf β)) (null1_given hS)
    (fun _ _ => byLogic% 10000)
    (fun α β => qimpIffTransL (eps_iff (holds_letter R) hS α β) (byLogic% 10000))
    fun _ => byLogic% 1000

/-! ## Descriptions in premisses -/
/-- What Φα implies for every α, `[(ια)(Φα)] . f(ια)(Φα)` implies, since something is (ια)(Φα). -/
theorem of_desc (Φ G : (V .ind → QF V) → QF V) (g : QF V) (h : ∀ α : V (Ty.pred1 .ind), QThm S (imp (Φ (pf α)) g)) : QThm S (imp (descCls Φ G) g) :=
  have l (E : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) (Φ G : V (Ty.pred1 .ind) → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun α => imp (Φ α) g)
      (imp (ex fun θ => QF.and (.all fun α => iff (Φ α) (E α θ)) (G θ)) g))) := byLogic% 10000
  QThm.mp (q10_11 h) (QThm.mp (q10_11 fun θ => clsEq_refl θ) (l (fun α θ => clsEq (pf α) (pf θ)) (fun α => Φ (pf α)) fun α => G (pf α)))
where
  clsEq_refl (θ : V (Ty.pred1 .ind)) : QThm S (clsEq (pf θ) (pf θ)) :=
    have l (E : V (Ty.pred1 .ind) → V (Ty.pred1 .ind) → QF V) : QThm S (imp (E θ θ) (ex fun φ : V (Ty.pred1 .ind) => QF.and (fiff (fun x => .app1 φ x) (pf θ))
        (ex fun χ : V (Ty.pred1 .ind) => QF.and (fiff (fun x => .app1 χ x) (pf θ)) (E φ χ)))) := byLogic% 10000
    QThm.mp (q13_15 θ) (l fun φ χ => ident φ χ)
/-- D is given, if D‘R stands in a premiss with this scope; and so with ᗡ‘R and C‘R. -/
theorem desc_D (R : V (Ty.pred2 .ind .ind)) (G : (V .ind → QF V) → QF V) : QThm S (imp (descCls (𝐃 ʻ pf2 R) G) (GivenD V .ind .ind)) :=
  of_desc _ G _ fun α => qsyl (qiffMp (holds_D α (pf2 R))) (QL.t3_26 _ _)
theorem desc_convD (R : V (Ty.pred2 .ind .ind)) (G : (V .ind → QF V) → QF V) : QThm S (imp (descCls (ᗡ ʻ pf2 R) G) (GivenConvD V .ind .ind)) :=
  of_desc _ G _ fun α => qsyl (qiffMp (holds_convD α (pf2 R))) (QL.t3_26 _ _)
theorem desc_C (R : V (Ty.pred2 .ind .ind)) (G : (V .ind → QF V) → QF V) : QThm S (imp (descCls (𝐂 ʻ pf2 R) G) (GivenC V .ind)) :=
  of_desc _ G _ fun α => qsyl (qiffMp (holds_C α (pf2 R))) (QL.t3_26 _ _)
/-- So an implication holds if it holds where `α = Λ` is given, and its premiss makes that so. -/
theorem premiss {p q g : QF V} (h1 : QThm S (imp p g)) (h2 : QThm S (imp g (EmptyGiven V))) (h3 : QThm S (imp (EmptyGiven V) (imp p q))) : QThm S (imp p q) :=
  QThm.mp (qsyl (qsyl h1 h2) h3) (QL.t2_43 _ _)
end
end WithoutRed
end PM

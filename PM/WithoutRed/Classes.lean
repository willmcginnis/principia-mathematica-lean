import PM.WithoutRed.WithContexts
import PM.WithoutRed.Far
import PM.WithoutRed.NotGiven
/-!
  Classes and relations of individuals for the arguments of predicative functions (docs/REDUCIBILITY_MAP_RELATIONS.md): what is granted, and what follows from it.

  A matrix is a function without apparent variables (✱12, p. 169). For a given y, R!(x̂, y) is an elementary function of x; and F!(R!(x̂, y)), if F! is a matrix, has no apparent
  variable either and so is a matrix in y. In this library an argument is always a letter, so that F!(R!(x̂, y)) itself cannot be written. What can be written is F!{x̂(xRy)}: by
  ✱20·01 it says that F! is true of some predicative function with the values of R!(x̂, y). The two have the same value if F! has the same value for functions that are true of
  the same things. If not, F!{x̂(xRy)} can be true and F!(R!(x̂, y)) false (p. 78); what becomes of ✱37·712 and ✱37·713 if the second is granted and not the first is in
  PM/WithoutRed/Twofold.lean.

  `withClasses S` is the system that grants what S grants and, besides, such statements as predicative functions: as functions of one and of two arguments of any types, the formulas
  that ∼ and ∨ build from elementary propositions, φ!x, R!(x, y), F!A and F!(A, B), where each of A and B is an argument, something given, or the class or the relation of individuals
  that such a formula with further places for individuals defines (`ClassForm`). So F!{x̂(xRy)} is granted as a function of R and as one of F too, and not only as a function of y,
  as it is in `withContexts S` and `withStatements S` (PM/WithoutRed/Contexts.lean). What is proved in these is proved here (`withStatements_classes`). No quantifier is written in
  such a formula, though the sign for a class or a relation in it stands for an expression with an apparent function (✱20·01, ✱21·01).

  Since A may be given, F!(φ!ẑ, x) as a function of x, F and φ being assigned, is among the formulas. That is no statement about a class. The system of the first reading grants it
  without them, and that of the second does not (`not_assigned`, PM/WithoutRed/Assigned.lean).

  `ForClasses S` says that S grants matrices and these formulas. `ClassesOnly S` says that S has neither ✱12·1 nor ✱12·11 and that, where an argument is a function, it counts nothing
  else as predicative. `IndividualClasses S` says besides that S counts as predicative, where individuals are the arguments, nothing but such formulas and formulas with apparent
  variables for individuals. The systems of the first and of the second reading with these formulas meet all three. So what is proved from the first is a theorem in both, and what is
  refuted from the second or from the third is a theorem in neither.

  If `α = Λ` is given as a function of α (`EmptyGiven`), then what is proved with apparent variables for individuals is proved with these formulas too (`ForClasses.under`): for
  `(z) . φ(z, …)` says that ẑ∼φ(z, …) is Λ, and so does F!{ẑ∼φ(z, …)} for the F! that is true of Λ alone. And `α = Λ` is given as soon as D, ᗡ, C or F is given as a relation of
  classes to relations or to individuals, or R⃗, R⃖ or R_∈ for some R (`EmptyGiven.of_F` and the like).
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V} {free : Bool}

/-- a place or a fixed thing, as a function of the values for the places -/
inductive Spot (V : Ty → Type) (Γ : List Ty) (a : Ty) : (Env V Γ → V a) → Prop where
  | const (c : V a) : Spot V Γ a fun _ => c
  | place (i : Place Γ a) : Spot V Γ a fun e => i.get e
inductive Spots (V : Ty → Type) (Γ : List Ty) : (Env V Γ → List (V .ind)) → Prop where
  | nil : Spots V Γ fun _ => []
  | cons {X : Env V Γ → V .ind} {xs : Env V Γ → List (V .ind)} : Spot V Γ .ind X → Spots V Γ xs → Spots V Γ fun e => X e :: xs e
/-- it does not depend on the places -/
def Fixed {Γ : List Ty} {a : Ty} (x : Env V Γ → V a) : Prop := ∃ c, x = fun _ => c
-- No injectivity lemmas are generated: none is used.
set_option genInjectivity false in
/-- What may stand for an argument of a function in a formula with places: a place or a fixed thing, or the class or the relation of individuals that a formula with one or two
    further places defines -/
inductive Filler (V : Ty → Type) (Γ : List Ty) : Ty → Type where
  | spot {a : Ty} (X : Env V Γ → V a) : Spot V Γ a X → Filler V Γ a
  | cls (φ : Env V (.ind :: Γ) → QF V) : Filler V Γ (Ty.pred1 .ind)
  | rel (φ : Env V (.ind :: .ind :: Γ) → QF V) : Filler V Γ (Ty.pred2 .ind .ind)
/-- G{A}: for a class by ✱20·01, and for a relation by ✱21·01 -/
def Filler.put {Γ : List Ty} : {a : Ty} → Filler V Γ a → (V a → QF V) → Env V Γ → QF V
  | _, .spot X _, G => fun e => G (X e)
  | _, .cls φ, G => fun e => QF.cls (fun z : V .ind => φ (z, e)) G
  | _, .rel φ, G => fun e => QF.rel (fun z w : V .ind => φ (z, w, e)) G
/-- φ defines the class A. -/
def Filler.Cls {Γ : List Ty} : {a : Ty} → Filler V Γ a → (Env V (.ind :: Γ) → QF V) → Prop
  | _, .spot _ _, _ => False
  | _, .cls φ, χ => χ = φ
  | _, .rel _, _ => False
/-- φ defines the relation A. -/
def Filler.Rel {Γ : List Ty} : {a : Ty} → Filler V Γ a → (Env V (.ind :: .ind :: Γ) → QF V) → Prop
  | _, .spot _ _, _ => False
  | _, .cls _, _ => False
  | _, .rel φ, χ => χ = φ
/-- A formula with places for things of any types, built by ∼ and ∨ from elementary propositions, from f!x and f!(x, y), and from F!A and F!(A, B), where F is a place or
    given, and each of A and B is a place, a given thing, or a class or a relation of individuals that such a formula with further places defines. A function that is not
    predicative is applied to fixed arguments only. If free, a formula without places is any formula, and the individuals in an elementary proposition may depend on the places
    in any way: so matrices are among these (`Written.classForm`). -/
inductive ClassForm (free : Bool) : (Γ : List Ty) → (Env V Γ → QF V) → Prop where
  | const {Γ : List Ty} (p : QF V) : free = true → ClassForm free Γ fun _ => p
  | any {Γ : List Ty} (P : String) (xs : Env V Γ → List (V .ind)) : free = true → ClassForm free Γ fun e => .atom P (xs e)
  | atom {Γ : List Ty} (P : String) {xs : Env V Γ → List (V .ind)} : Spots V Γ xs → ClassForm free Γ fun e => .atom P (xs e)
  | app1 {Γ : List Ty} {a : Ty} {k : Nat} {f : Env V Γ → V (.fn1 a k)} {x : Env V Γ → V a} : Spot V Γ _ f → Spot V Γ a x → Fixed x ∨ k = 0 → ClassForm free Γ fun e => .app1 (f e) (x e)
  | app2 {Γ : List Ty} {a b : Ty} {k : Nat} {f : Env V Γ → V (.fn2 a b k)} {x : Env V Γ → V a} {y : Env V Γ → V b} : Spot V Γ _ f → Spot V Γ a x → Spot V Γ b y →
      (Fixed x ∧ Fixed y) ∨ k = 0 → ClassForm free Γ fun e => .app2 (f e) (x e) (y e)
  | neg {Γ : List Ty} {φ : Env V Γ → QF V} : ClassForm free Γ φ → ClassForm free Γ fun e => .neg (φ e)
  | or {Γ : List Ty} {φ χ : Env V Γ → QF V} : ClassForm free Γ φ → ClassForm free Γ χ → ClassForm free Γ fun e => .or (φ e) (χ e)
  | one {Γ : List Ty} {a : Ty} {F : Env V Γ → V (Ty.pred1 a)} (A : Filler V Γ a) : Spot V Γ _ F → (∀ φ, A.Cls φ → ClassForm free (.ind :: Γ) φ) →
      (∀ φ, A.Rel φ → ClassForm free (.ind :: .ind :: Γ) φ) → ClassForm free Γ fun e => A.put (fun x => .app1 (F e) x) e
  | two {Γ : List Ty} {a b : Ty} {F : Env V Γ → V (Ty.pred2 a b)} (A : Filler V Γ a) (B : Filler V Γ b) : Spot V Γ _ F → (∀ φ, A.Cls φ → ClassForm free (.ind :: Γ) φ) →
      (∀ φ, A.Rel φ → ClassForm free (.ind :: .ind :: Γ) φ) → (∀ φ, B.Cls φ → ClassForm free (.ind :: Γ) φ) → (∀ φ, B.Rel φ → ClassForm free (.ind :: .ind :: Γ) φ) →
      ClassForm free Γ fun e => A.put (fun x => B.put (fun y => .app2 (F e) x y) e) e
/-! F!{ẑφz}, F!{ẑŵφ(z, w)} and F!(x, ẑŵφ(z, w)) for a given F -/
theorem ClassForm.cls {Γ : List Ty} {φ : Env V (.ind :: Γ) → QF V} (F : V (Ty.pred1 (Ty.pred1 .ind))) (h : ClassForm free (.ind :: Γ) φ) :
    ClassForm free Γ fun e => QF.cls (fun z : V .ind => φ (z, e)) fun θ => .app1 F θ := .one (.cls φ) (.const F) (fun _ e => e ▸ h) fun _ => False.elim
theorem ClassForm.rel {Γ : List Ty} {φ : Env V (.ind :: .ind :: Γ) → QF V} (F : V (Ty.pred2 .ind (Ty.pred2 .ind .ind))) {x : Env V Γ → V .ind} (hx : Spot V Γ .ind x)
    (h : ClassForm free (.ind :: .ind :: Γ) φ) : ClassForm free Γ fun e => QF.rel (fun z w : V .ind => φ (z, w, e)) fun θ => .app2 F (x e) θ :=
  .two (.spot x hx) (.rel φ) (.const F) (fun _ => False.elim) (fun _ => False.elim) (fun _ => False.elim) fun _ e => e ▸ h
/-- what S grants, and these formulas besides, as functions of one and of two arguments -/
def withClasses (S : Sys V) : Sys V := ⟨S.compr, S.red, ⟨fun {a} k ψ => S.style.adm1 k ψ ∨ (k = 0 ∧ ∃ φ : Env V [a] → QF V, ClassForm false [a] φ ∧ ψ = fun x => φ (x, ())),
  fun {a b} k ψ => S.style.adm2 k ψ ∨ (k = 0 ∧ ∃ φ : Env V [a, b] → QF V, ClassForm false [a, b] φ ∧ ψ = fun x y => φ (x, y, ()))⟩⟩
/-- S grants matrices and these formulas. -/
structure ForClasses (S : Sys V) : Prop where
  low : Low false S
  one : ∀ {a : Ty} {φ : Env V [a] → QF V}, ClassForm false [a] φ → Rep1 S fun x => φ (x, ())
  two : ∀ {a b : Ty} {φ : Env V [a, b] → QF V}, ClassForm false [a, b] φ → Rep2 S fun x y => φ (x, y, ())
theorem Low.withClasses {q : Bool} (h : Low q S) : Low q (withClasses S) := ⟨h.compr, fun ψ k => .inl (h.b1 ψ k), fun ψ k => .inl (h.b2 ψ k)⟩
theorem ForIndividuals.withClasses (h : ForIndividuals S) : ForIndividuals (withClasses S) := ⟨h.low.withClasses, fun ψ k => .inl (h.b1 ψ k), fun ψ k => .inl (h.b2 ψ k)⟩
theorem forClasses (h : Low false S) : ForClasses (withClasses S) :=
  ⟨h.withClasses, fun k => .compr1 (S := withClasses S) h.compr _ (Or.inr ⟨rfl, _, k, rfl⟩),
    fun k => .compr2 (S := withClasses S) h.compr _ (Or.inr ⟨rfl, _, k, rfl⟩)⟩

/-! ## Fixed things may stand in some of the places -/
theorem Spot.snd {Γ : List Ty} {τ b : Ty} {X : Env V Γ → V b} (h : Spot V Γ b X) : Spot V (τ :: Γ) b fun e : Env V (τ :: Γ) => X e.2 := by
  cases h with
  | const c => exact .const c
  | place i => exact .place (.s i)
section
variable {Γ Δ : List Ty} {θ : Env V Δ → Env V Γ} (hθ : ∀ {b : Ty} (i : Place Γ b), Spot V Δ b fun e => i.get (θ e))
include hθ
theorem Spot.comp {a : Ty} {X : Env V Γ → V a} (h : Spot V Γ a X) : Spot V Δ a fun e => X (θ e) := by
  cases h with
  | const c => exact .const c
  | place i => exact hθ i
theorem Spots.comp {xs : Env V Γ → List (V .ind)} (h : Spots V Γ xs) : Spots V Δ fun e => xs (θ e) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.comp hθ) ih
theorem spot_lift {τ : Ty} : ∀ {b : Ty} (i : Place (τ :: Γ) b), Spot V (τ :: Δ) b fun e : Env V (τ :: Δ) => i.get (V := V) (Γ := τ :: Γ) (e.1, θ e.2)
  | _, .z => .place .z
  | _, .s i => (hθ i).snd
end
theorem Fixed.comp {Γ Δ : List Ty} {a : Ty} (θ : Env V Δ → Env V Γ) {x : Env V Γ → V a} : Fixed x → Fixed fun e => x (θ e)
  | ⟨c, h⟩ => ⟨c, by subst h; rfl⟩
/-- the same with other places -/
def Filler.move {Γ Δ : List Ty} (θ : Env V Δ → Env V Γ) (hθ : ∀ {b : Ty} (i : Place Γ b), Spot V Δ b fun e => i.get (θ e)) : {a : Ty} → Filler V Γ a → Filler V Δ a
  | _, .spot X h => .spot (fun e => X (θ e)) (h.comp hθ)
  | _, .cls φ => .cls fun e : Env V (.ind :: Δ) => φ (e.1, θ e.2)
  | _, .rel φ => .rel fun e : Env V (.ind :: .ind :: Δ) => φ (e.1, e.2.1, θ e.2.2)
section
variable {Γ Δ : List Ty} (θ : Env V Δ → Env V Γ) (hθ : ∀ {b : Ty} (i : Place Γ b), Spot V Δ b fun e => i.get (θ e))
theorem Filler.move_cls {a : Ty} (A : Filler V Γ a)
    (h : ∀ φ, A.Cls φ → ∀ {Δ' : List Ty} (θ : Env V Δ' → Env V (.ind :: Γ)), (∀ {b : Ty} (i : Place (.ind :: Γ) b), Spot V Δ' b fun e => i.get (θ e)) →
      ClassForm free Δ' fun e => φ (θ e)) : ∀ φ, (A.move θ hθ).Cls φ → ClassForm free (.ind :: Δ) φ := by
  cases A with
  | spot X _ => exact fun _ => False.elim
  | cls φ => intro χ e; subst e; exact h φ rfl (fun e : Env V (.ind :: Δ) => (e.1, θ e.2)) (spot_lift hθ)
  | rel φ => exact fun _ => False.elim
theorem Filler.move_rel {a : Ty} (A : Filler V Γ a)
    (h : ∀ φ, A.Rel φ → ∀ {Δ' : List Ty} (θ : Env V Δ' → Env V (.ind :: .ind :: Γ)), (∀ {b : Ty} (i : Place (.ind :: .ind :: Γ) b), Spot V Δ' b fun e => i.get (θ e)) →
      ClassForm free Δ' fun e => φ (θ e)) : ∀ φ, (A.move θ hθ).Rel φ → ClassForm free (.ind :: .ind :: Δ) φ := by
  cases A with
  | spot X _ => exact fun _ => False.elim
  | cls φ => exact fun _ => False.elim
  | rel φ =>
    intro χ e; subst e
    exact h φ rfl (fun e : Env V (.ind :: .ind :: Δ) => (e.1, e.2.1, θ e.2.2)) (spot_lift (Γ := .ind :: Γ) (Δ := .ind :: Δ) (θ := fun e => (e.1, θ e.2)) (spot_lift hθ))
end
theorem ClassForm.comp {Γ : List Ty} {φ : Env V Γ → QF V} (h : ClassForm free Γ φ) : ∀ {Δ : List Ty} (θ : Env V Δ → Env V Γ), (∀ {b : Ty} (i : Place Γ b), Spot V Δ b fun e => i.get (θ e)) →
    ClassForm free Δ fun e => φ (θ e) := by
  induction h with
  | const p h => intro _ _ _; exact .const p h
  | any P xs h => intro _ θ _; exact .any P (fun e => xs (θ e)) h
  | atom P h => intro _ _ hθ; exact .atom P (h.comp hθ)
  | app1 h h' k => intro _ θ hθ; exact .app1 (h.comp hθ) (h'.comp hθ) (k.imp (.comp θ) id)
  | app2 h h' h'' k => intro _ θ hθ; exact .app2 (h.comp hθ) (h'.comp hθ) (h''.comp hθ) (k.imp (fun k => ⟨k.1.comp θ, k.2.comp θ⟩) id)
  | neg _ ih => intro _ θ hθ; exact .neg (ih θ hθ)
  | or _ _ ih1 ih2 => intro _ θ hθ; exact .or (ih1 θ hθ) (ih2 θ hθ)
  | one A hF _ _ ih1 ih2 =>
    intro _ θ hθ
    have k := ClassForm.one (A.move θ hθ) (hF.comp hθ) (A.move_cls θ hθ ih1) (A.move_rel θ hθ ih2)
    cases A <;> exact k
  | two A B hF _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro _ θ hθ
    have k := ClassForm.two (A.move θ hθ) (B.move θ hθ) (hF.comp hθ) (A.move_cls θ hθ ih1) (A.move_rel θ hθ ih2) (B.move_cls θ hθ ih3) (B.move_rel θ hθ ih4)
    cases A <;> cases B <;> exact k
theorem ClassForm.at {Γ : List Ty} {a : Ty} {φ : Env V (a :: Γ) → QF V} (h : ClassForm free (a :: Γ) φ) (e : Env V Γ) : ClassForm free [a] fun u => φ (u.1, e) :=
  h.comp (fun u : Env V [a] => (u.1, e)) fun
    | .z => .place .z
    | .s i => .const (i.get e)

theorem ClassForm.at' {a b : Ty} {φ : Env V [a, b] → QF V} (h : ClassForm free [a, b] φ) (y : V b) : ClassForm free [a] fun u => φ (u.1, y, ()) := h.at (y, ())

/-! ## It grants what the extensions of PM/WithoutRed/Contexts.lean grant -/
theorem withClasses_of {p : QF V} (h : QThm S p) : QThm (withClasses S) p :=
  QThm.mono (S := S) (S' := withClasses S) id id (fun _ h => Or.inl h) (fun _ h => Or.inl h) h
theorem spots_of {Γ : List Ty} {k : Nat} {θ : Env V Γ → Vec V k} (hθ : ∀ i : Pos k, Spot V Γ .ind fun e => i.get (θ e)) {xs : Vec V k → List (V .ind)}
    (h : Terms V k xs) : Spots V Γ fun e => xs (θ e) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (match h with | .const c => .const c | .pos i => hθ i) ih
theorem St.classForm {k : Nat} {φ : Vec V k → QF V} (h : St k φ) : ∀ {Γ : List Ty} (θ : Env V Γ → Vec V k), (∀ i : Pos k, Spot V Γ .ind fun e => i.get (θ e)) →
    ClassForm false Γ fun e => φ (θ e) := by
  have s {k : Nat} {Γ : List Ty} {θ : Env V Γ → Vec V k} (hθ : ∀ i : Pos k, Spot V Γ .ind fun e => i.get (θ e)) {X : Vec V k → V .ind} :
      ViewV V k X → Spot V Γ .ind fun e => X (θ e)
    | .const c => .const c
    | .pos i => hθ i
  induction h with
  | atom P h => intro _ _ hθ; exact .atom P (spots_of hθ h)
  | app1 f h => intro _ _ hθ; exact .app1 (.const f) (s hθ h) (.inr rfl)
  | app2 f h h' => intro _ _ hθ; exact .app2 (.const f) (s hθ h) (s hθ h') (.inr rfl)
  | neg _ ih => intro _ θ hθ; exact .neg (ih θ hθ)
  | or _ _ ih1 ih2 => intro _ θ hθ; exact .or (ih1 θ hθ) (ih2 θ hθ)
  | @cls k _ F _ ih => intro Γ θ hθ; exact .cls F (ih (fun e : Env V (.ind :: Γ) => ((e.1, θ e.2) : Vec V (k + 1))) fun
    | none => .place .z
    | some i => (hθ i).snd)
/-- What is proved with the formulas of `St` is proved here. -/
theorem withStatements_classes {p : QF V} (h : QThm (withStatements S) p) : QThm (withClasses S) p :=
  QThm.mono (S := withStatements S) (S' := withClasses S) id id
    (fun _ h => h.imp id fun ⟨e, h⟩ => ⟨e, match h with
      | .mk k => ⟨_, k.classForm (fun e : Env V [.ind] => (e.1, ())) fun | none => .place .z, rfl⟩⟩)
    (fun _ h => h.imp id fun ⟨e, h⟩ => ⟨e, match h with
      | .mk k => ⟨_, k.classForm (fun e : Env V [.ind, .ind] => (e.1, e.2.1, ())) fun | none => .place .z | some none => .place (.s .z), rfl⟩⟩) h

theorem ForClasses.statements (hS : ForClasses S) : ForStatements S :=
  ⟨hS.low, fun h => hS.one (h.classForm (fun e : Env V [.ind] => (e.1, ())) fun | none => .place .z),
    fun h => hS.two (h.classForm (fun e : Env V [.ind, .ind] => (e.1, e.2.1, ())) fun | none => .place .z | some none => .place (.s .z))⟩

/-! ## Apparent variables for individuals -/
theorem spot_term {Γ : List Ty} {a : Ty} : (t : Term V Γ a) → Spot V Γ a fun e => t.get e
  | .place i => .place i
  | .var c => .const c
theorem spots_terms {Γ : List Ty} : (xs : List (Term V Γ .ind)) → Spots V Γ fun e => xs.map fun t => t.get e
  | [] => .nil
  | x :: xs => .cons (spot_term x) (spots_terms xs)
theorem fixed_term {Γ : List Ty} {a : Ty} : (t : Term V Γ a) → ¬ t.IsPlace → Fixed (V := V) fun e => t.get e
  | .place _, h => (h trivial).elim
  | .var c, _ => ⟨c, rfl⟩
theorem Frm.classForm (hS : ForClasses S) {P : Ty → Bool} {n : Nat} (hP : ∀ τ, P τ = true → τ = .ind) (F : V (Ty.pred1 (Ty.pred1 .ind))) : {Γ : List Ty} → (A : Frm V Γ) → A.Ok P n →
    ∃ φ : Env V Γ → QF V, ClassForm false Γ φ ∧ ∀ e, QThm S (imp (TestsEmpty F) (iff (A.den e) (φ e)))
  | _, .atom P xs, _ => ⟨_, .atom P (spots_terms xs), fun _ => imp_refl' _ _⟩
  | _, .app1 f x, h => ⟨_, .app1 (spot_term f) (spot_term x) (h.2.imp (fixed_term x) id), fun _ => imp_refl' _ _⟩
  | _, .app2 f x y, h => ⟨_, .app2 (spot_term f) (spot_term x) (spot_term y) (h.2.imp (fun h => ⟨fixed_term x h.1, fixed_term y h.2⟩) id), fun _ => imp_refl' _ _⟩
  | _, .neg A, h => have ⟨_, hφ, i⟩ := classForm hS hP F A h; ⟨_, .neg hφ, fun e => impIff_neg (i e)⟩
  | _, .or A B, h =>
    have ⟨_, hφ, i⟩ := classForm hS hP F A h.1
    have ⟨_, hχ, j⟩ := classForm hS hP F B h.2
    ⟨_, .or hφ hχ, fun e => impIff_or (i e) (j e)⟩
  | _, .all .ind A, h =>
    have ⟨φ, hφ, i⟩ := classForm hS hP F A h.2
    ⟨_, .cls F (.neg hφ), fun e => all_step F (fun z => A.den (z, e)) (fun z => φ (z, e)) (hS.one (ClassForm.at (.neg hφ) e)) fun z => i (z, e)⟩
  | _, .all (.fn1 _ _) _, h => nomatch hP _ h.1
  | _, .all (.fn2 _ _ _) _, h => nomatch hP _ h.1
theorem individuals_ind {a τ : Ty} (h : Apparent.individuals.at_ a τ = true) : τ = .ind := by
  cases τ with
  | ind => rfl
  | fn1 => cases h
  | fn2 => cases h
/-- Where these formulas are granted, what is proved with apparent variables for individuals, in functions of functions too, follows from `EmptyGiven`. -/
theorem ForClasses.under (hS : ForClasses S) {p : QF V} (h : QThm (sysWithin (V := V) .individuals) p) : QThm S (imp (EmptyGiven V) p) :=
  have one_ {a : Ty} (A : Frm V [a]) (h : A.Ok (Apparent.individuals.at_ a) a.ord) :
      QThm S (imp (EmptyGiven V) (ex (τ := Ty.pred1 a) fun f => fiff (fun x => A.den (x, ())) fun x => .app1 f x)) := EmptyGiven.elim fun F =>
    have ⟨φ, hφ, i⟩ := A.classForm hS (fun _ => individuals_ind) F h
    have l (f g : V a → QF V) : QThm S (imp (ex (τ := Ty.pred1 a) fun h => fiff g fun x => .app1 h x) (imp (.all fun x => iff (f x) (g x))
        (ex (τ := Ty.pred1 a) fun h => fiff f fun x => .app1 h x))) := byLogic% 10000
    qsyl (q10_11_21 fun x => i (x, ())) (QThm.mp (hS.one hφ) (l _ _))
  have two_ {a b : Ty} (A : Frm V [a, b]) (h : A.Ok (fun τ => Apparent.individuals.at_ a τ || Apparent.individuals.at_ b τ) (max a.ord b.ord)) :
      QThm S (imp (EmptyGiven V) (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (A.den (x, y, ())) (.app2 f x y))) := EmptyGiven.elim fun F =>
    have ⟨φ, hφ, i⟩ := A.classForm hS (fun τ h => by
      cases τ with
      | ind => rfl
      | fn1 => cases h
      | fn2 => cases h) F h
    have l (f g : V a → V b → QF V) : QThm S (imp (ex (τ := Ty.pred2 a b) fun h => fiff2 g fun x y => .app2 h x y) (imp (.all fun x => .all fun y => iff (f x y) (g x y))
        (ex (τ := Ty.pred2 a b) fun h => fiff2 f fun x y => .app2 h x y))) := byLogic% 10000
    qsyl (q10_11_21 fun x => q10_11_21 fun y => i (x, y, ())) (QThm.mp (hS.two hφ) (l _ _))
  provable_under (S' := sysWithin .individuals) rfl
    (fun ψ h => by obtain ⟨rfl, A, hA, rfl⟩ := h; exact one_ A hA)
    (fun ψ h => by obtain ⟨rfl, A, hA, rfl⟩ := h; exact two_ A hA) h

/-! ## Without a letter for an individual -/
/-- What makes `α = Λ` given if there is an individual y makes it given: without individuals every class is Λ. -/
theorem EmptyGiven.of_each (hS : ForClasses S) {g : QF V} (h : ∀ _ : V .ind, QThm S (imp g (EmptyGiven V))) : QThm S (imp g (EmptyGiven V)) :=
  have none_ : QThm S (imp (.neg (ex fun _ : V .ind => T)) (EmptyGiven V)) :=
    have l (q : QF V) : QThm S (imp q (imp (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun f => fiff (fun _ => .neg (.neg q)) fun x => .app1 f x)
        (imp (.neg (ex fun _ : V .ind => q)) (ex fun F : V (Ty.pred1 (Ty.pred1 .ind)) => TestsEmpty F)))) := byLogic% 100000
    QThm.mp (rep1_built hS.low (fun _ => .neg (.neg T)) (.const (.neg (.neg (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _)))))) fun _ => .neg (.neg (.or .atom (.neg .atom)))))
      (QThm.mp T_thm (l T))
  have l (e t : QF V) : QThm S (imp (.all fun _ : V .ind => imp g e) (imp (imp (.neg (ex fun _ : V .ind => t)) e) (imp g e))) := byLogic% 10000
  QThm.mp none_ (QThm.mp (q10_11 h) (l _ T))
/-! ## F -/
/-- If F is given, so is `α = Λ`: put ŷẑ(z ∈ α) for R in `(∃y) . xRy ∨ yRx`. -/
theorem EmptyGiven.of_F (hS : ForClasses S) : QThm S (imp (GivenF V .ind) (EmptyGiven V)) := of_each hS fun x =>
  let G (φ : V (Ty.pred2 .ind (Ty.pred2 .ind .ind))) : QF V := .all fun x => .all fun R : V (Ty.pred2 .ind .ind) => iff (ex fun y => .or (.app2 R x y) (.app2 R y x))
      (ex fun θ : V (Ty.pred2 .ind .ind) => QF.and (.all fun u => .all fun v => iff (.app2 θ u v) (.app2 R u v)) (.app2 φ x θ))
  let K (φ : V (Ty.pred2 .ind (Ty.pred2 .ind .ind))) (α : V (Ty.pred1 .ind)) : QF V := rel (fun _ z => .app1 α z) fun θ => .app2 φ x θ
  have k (φ : V (Ty.pred2 .ind (Ty.pred2 .ind .ind))) (α : V (Ty.pred1 .ind)) : QThm S (imp (G φ) (iff (.neg (K φ α)) (.all fun y => .neg (.app1 α y)))) :=
    have l : QThm S (imp (ex fun R : V (Ty.pred2 .ind .ind) => .all fun u => .all fun v => iff (.app1 α v) (.app2 R u v))
      (imp (G φ) (iff (.neg (K φ α)) (.all fun y => .neg (.app1 α y))))) := byLogic% 1000000
    QThm.mp (rep2_built hS.low (fun _ v => .app1 α v) (.snd α)) l
  have g (φ : V (Ty.pred2 .ind (Ty.pred2 .ind .ind))) : Rep1 S fun α : V (Ty.pred1 .ind) => .neg (K φ α) :=
    hS.one (φ := fun e : Env V [Ty.pred1 .ind] => .neg (K φ e.1)) (.neg (.rel φ (.const x) (.app1 (.place (.s (.s .z))) (.place (.s .z)) (.inr rfl))))
  have l (φ : V (Ty.pred2 .ind (Ty.pred2 .ind .ind))) : QThm S (imp (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun F => .all fun α => iff (.neg (K φ α)) (.app1 F α))
      (imp (.all fun α => iff (.neg (K φ α)) (.all fun y => .neg (.app1 α y))) (ex fun F : V (Ty.pred1 (Ty.pred1 .ind)) => TestsEmpty F))) :=
    have l (N : V (Ty.pred1 .ind) → QF V) : QThm S (imp (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun F => .all fun α => iff (N α) (.app1 F α))
      (imp (.all fun α => iff (N α) (.all fun y => .neg (.app1 α y))) (ex fun F : V (Ty.pred1 (Ty.pred1 .ind)) => TestsEmpty F))) := byLogic% 1000000
    l fun α => .neg (K φ α)
  have e : QThm S (imp (relIR (𝐅 : V .ind → (V .ind → V .ind → QF V) → QF V) fun _ => T) (ex G)) :=
    have l (H : V (Ty.pred2 .ind .ind) → V .ind → V .ind → QF V) : QThm S (imp (.all fun R => .all fun x => .all fun y => iff (H R x y) (.app2 R x y))
      (imp (ex (τ := Ty.pred2 .ind (Ty.pred2 .ind .ind)) fun φ => QF.and (.all fun x => .all fun R => iff (ex fun y => .or (H R x y) (H R y x)) (rel (pf2 R) fun θ => .app2 φ x θ)) T) (ex G))) := byLogic% 1000000
    QThm.mp (q10_11 fun R => q10_11 fun x => q10_11 fun y => holds_letter R x y) (l fun R x y => relHolds x (pf2 R) y)
  qsyl e (QThm.mp (q10_11 fun φ => qsyl (q10_11_21 fun α => k φ α) (QThm.mp (g φ) (l φ))) (qiffMp (q10_23 _ _)))
/-! ## R⃗ and R⃖ -/
/-- If a relation of classes α to individuals y is given, which is `α = x̂(xRy)`, then so is `α = Λ`: it is `x̂(xRy . ≡ . x ∼∈ α) = x̂(xRy)`. -/
theorem EmptyGiven.of_sections (hS : ForClasses S) (N : V .ind → V .ind → QF V) (hN : ∀ y, ClassForm false [.ind, Ty.pred1 .ind] fun e => .neg (.or (.neg (.or (.neg (N e.1 y)) (.neg (.app1 e.2.1 e.1)))) (.neg (.or (.neg (.neg (.app1 e.2.1 e.1))) (N e.1 y)))))
    (Ψ : (V .ind → QF V) → V .ind → QF V) (hΨ : ∀ α y, QThm S (iff (Ψ (pf α) y) (fiff (pf α) fun x => N x y))) : QThm S (imp (relCI Ψ fun _ => T) (EmptyGiven V)) :=
  let B (α : V (Ty.pred1 .ind)) (y x : V .ind) : QF V := .neg (.or (.neg (.or (.neg (N x y)) (.neg (.app1 α x)))) (.neg (.or (.neg (.neg (.app1 α x))) (N x y))))
  let K (F : V (Ty.pred1 (Ty.pred1 .ind))) (α : V (Ty.pred1 .ind)) (y : V .ind) : QF V := cls (B α y) fun θ => .app1 F θ
  have hB (α y) : Rep1 S (B α y) := hS.one ((hN y).at' α)
  have k (φ : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (y : V .ind) : QThm S (imp (clsAll fun α => .all fun y => iff (Ψ α y) (relCIApp φ α y)) (EmptyGiven V)) :=
    have m (F : V (Ty.pred1 (Ty.pred1 .ind))) (α : V (Ty.pred1 .ind)) : QThm S (imp (clsAll fun α => .all fun y => iff (Ψ α y) (relCIApp φ α y)) (imp (.all fun θ => iff (.app2 φ θ y) (.app1 F θ))
        (iff (K F α y) (.all fun x => .neg (.app1 α x))))) :=
      have l (P : V (Ty.pred1 .ind) → V .ind → QF V) (n : V .ind → QF V) : QThm S (imp (ex fun θ : V (Ty.pred1 .ind) => fiff (fun x => .neg (.or (.neg (.or (.neg (n x)) (.neg (.app1 α x)))) (.neg (.or (.neg (.neg (.app1 α x))) (n x))))) fun x => .app1 θ x)
          (imp (.all fun θ => iff (P θ y) (fiff (fun x => .app1 θ x) n)) (imp (.all fun θ => .all fun y => iff (P θ y) (relCIApp φ (pf θ) y)) (imp (.all fun θ => iff (.app2 φ θ y) (.app1 F θ))
            (iff (cls (fun x => .neg (.or (.neg (.or (.neg (n x)) (.neg (.app1 α x)))) (.neg (.or (.neg (.neg (.app1 α x))) (n x))))) fun θ => .app1 F θ) (.all fun x => .neg (.app1 α x))))))) := byLogic% 1000000
      QThm.mp (q10_11 fun θ => hΨ θ y) (QThm.mp (hB α y) (l (fun θ => Ψ (pf θ)) fun x => N x y))
    have g (F : V (Ty.pred1 (Ty.pred1 .ind))) : Rep1 S fun α : V (Ty.pred1 .ind) => K F α y := hS.one (φ := fun e : Env V [Ty.pred1 .ind] => K F e.1 y) (.cls F (hN y))
    have l (N : V (Ty.pred1 .ind) → QF V) : QThm S (imp (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun F => .all fun α => iff (N α) (.app1 F α))
        (imp (.all fun α => iff (N α) (.all fun y => .neg (.app1 α y))) (ex fun F : V (Ty.pred1 (Ty.pred1 .ind)) => TestsEmpty F))) := byLogic% 1000000
    have n (F : V (Ty.pred1 (Ty.pred1 .ind))) : QThm S (imp (.all fun θ => iff (.app2 φ θ y) (.app1 F θ)) (imp (clsAll fun α => .all fun y => iff (Ψ α y) (relCIApp φ α y)) (EmptyGiven V))) :=
      QThm.mp (qsyl (q10_11_21 fun α => QThm.mp (m F α) (QL.t3_31 _ _ _)) (QThm.mp (g F) (l _))) (qsyl (QL.t3_3 _ _ _) (QL.t2_04 _ _ _))
    QThm.mp (rep1_built hS.low _ (.left φ y (Nat.zero_le _))) (QThm.mp (q10_11 n) (qiffMp (q10_23 _ _)))
  of_each hS fun y => qsyl (q10_11_28 fun _ => QL.t3_26 _ _) (QThm.mp (q10_11 fun φ => k φ y) (qiffMp (q10_23 _ _)))
theorem EmptyGiven.of_to (hS : ForClasses S) (R : V (Ty.pred2 .ind .ind)) : QThm S (imp (GivenTo (pf2 R)) (EmptyGiven V)) :=
  of_sections hS (fun x y => .app2 R x y)
    (fun y => .neg (.or (.neg (.or (.neg (.app2 (.const R) (.place .z) (.const y) (.inr rfl))) (.neg (.app1 (.place (.s .z)) (.place .z) (.inr rfl)))))
      (.neg (.or (.neg (.neg (.app1 (.place (.s .z)) (.place .z) (.inr rfl)))) (.app2 (.const R) (.place .z) (.const y) (.inr rfl))))))
    (pf2 R)⃗ fun α y => qiffTrans (clsEq_rep hS.low (pf α) _ (rep1_var α)) (iff_all' _ _ fun x => iff_right_congr (holds_letter R x y))
theorem EmptyGiven.of_from (hS : ForClasses S) (R : V (Ty.pred2 .ind .ind)) : QThm S (imp (GivenFrom (pf2 R)) (EmptyGiven V)) :=
  of_sections hS (fun y x => .app2 R x y)
    (fun x => .neg (.or (.neg (.or (.neg (.app2 (.const R) (.const x) (.place .z) (.inr rfl))) (.neg (.app1 (.place (.s .z)) (.place .z) (.inr rfl)))))
      (.neg (.or (.neg (.neg (.app1 (.place (.s .z)) (.place .z) (.inr rfl)))) (.app2 (.const R) (.const x) (.place .z) (.inr rfl))))))
    (pf2 R)⃖ fun α x => qiffTrans (clsEq_rep hS.low (pf α) _ (rep1_var α)) (iff_all' _ _ fun y => iff_right_congr (holds_letter R x y))
/-! ## For the program of PM/WithoutRed/WithClasses.lean -/
/-- a function that is true of nothing -/
theorem nothing1 (hS : ForClasses S) (a : Ty) : QThm S (ex fun f : V (Ty.pred1 a) => .all fun x => .neg (.app1 f x)) :=
  have l (q : QF V) : QThm S (imp q (imp (ex (τ := Ty.pred1 a) fun f => fiff (fun _ => .neg q) fun x => .app1 f x) (ex fun f : V (Ty.pred1 a) => .all fun x => .neg (.app1 f x)))) := byLogic% 1000
  QThm.mp (rep1_built hS.low (fun _ => .neg T) (.const (.neg (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _))))) fun _ => .neg (.or .atom (.neg .atom)))) (QThm.mp T_thm (l T))
theorem nothing2 (hS : ForClasses S) (a b : Ty) : QThm S (ex fun f : V (Ty.pred2 a b) => .all fun x => .all fun y => .neg (.app2 f x y)) :=
  have l (q : QF V) : QThm S (imp q (imp (ex (τ := Ty.pred2 a b) fun f => fiff2 (fun _ _ => .neg q) fun x y => .app2 f x y) (ex fun f : V (Ty.pred2 a b) => .all fun x => .all fun y => .neg (.app2 f x y)))) := byLogic% 1000
  QThm.mp (rep2_built hS.low (fun _ _ => .neg T) (.const (.neg (.or (.atom (Nat.succ_pos _)) (.neg (.atom (Nat.succ_pos _))))) fun _ => .neg (.or .atom (.neg .atom)))) (QThm.mp T_thm (l T))
theorem by_cases {E p : QF V} (h1 : QThm S (imp E p)) (h2 : QThm S (imp (.neg E) p)) : QThm S p :=
  have l (E p : QF V) : QThm S (imp (imp E p) (imp (imp (.neg E) p) p)) := byLogic% 1000
  QThm.mp h2 (QThm.mp h1 (l E p))

/-! ## Matrices are among them -/
theorem Written.classForm {a : Ty} {ψ : V a → QF V} (h : Written false ψ) : ∀ {Γ : List Ty} {x : Env V Γ → V a}, Spot V Γ a x → ClassForm true Γ fun e => ψ (x e) := by
  induction h with
  | const p => intro _ _ _; exact .const _ rfl
  | atom P _ => intro _ _ _; exact .any P _ rfl
  | app1 f => intro _ _ hx; exact .app1 (.const f) hx (.inr rfl)
  | left f z => intro _ _ hx; exact .app2 (.const f) hx (.const z) (.inr rfl)
  | right f z => intro _ _ hx; exact .app2 (.const f) (.const z) hx (.inr rfl)
  | both f => intro _ _ hx; exact .app2 (.const f) hx hx (.inr rfl)
  | arg1 z => intro _ _ hx; exact .app1 hx (.const z) (.inl ⟨z, rfl⟩)
  | arg2 z w => intro _ _ hx; exact .app2 hx (.const z) (.const w) (.inl ⟨⟨z, rfl⟩, ⟨w, rfl⟩⟩)
  | neg _ ih => intro _ _ hx; exact .neg (ih hx)
  | or _ _ ih1 ih2 => intro _ _ hx; exact .or (ih1 hx) (ih2 hx)
  | all hq => cases hq
theorem Written2.classForm {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) : ∀ {Γ : List Ty} {x : Env V Γ → V a} {y : Env V Γ → V b}, Spot V Γ a x → Spot V Γ b y →
    ClassForm true Γ fun e => ψ (x e) (y e) := by
  induction h with
  | fst h => intro _ _ _ hx _; exact h.classForm hx
  | snd h => intro _ _ _ _ hy; exact h.classForm hy
  | atom P _ _ _ => intro _ _ _ _ _; exact .any P _ rfl
  | app2 f => intro _ _ _ hx hy; exact .app2 (.const f) hx hy (.inr rfl)
  | swap f => intro _ _ _ hx hy; exact .app2 (.const f) hy hx (.inr rfl)
  | on1 => intro _ _ _ hx hy; exact .app1 hx hy (.inr rfl)
  | on1' => intro _ _ _ hx hy; exact .app1 hy hx (.inr rfl)
  | onL w => intro _ _ _ hx hy; exact .app2 hx hy (.const w) (.inr rfl)
  | onR w => intro _ _ _ hx hy; exact .app2 hx (.const w) hy (.inr rfl)
  | onB => intro _ _ _ hx hy; exact .app2 hx hy hy (.inr rfl)
  | onL' w => intro _ _ _ hx hy; exact .app2 hy hx (.const w) (.inr rfl)
  | onR' w => intro _ _ _ hx hy; exact .app2 hy (.const w) hx (.inr rfl)
  | onB' => intro _ _ _ hx hy; exact .app2 hy hx hx (.inr rfl)
  | neg _ ih => intro _ _ _ hx hy; exact .neg (ih hx hy)
  | or _ _ ih1 ih2 => intro _ _ _ hx hy; exact .or (ih1 hx hy) (ih2 hx hy)
  | all hq => cases hq
/-- a formula without the freedom is one with it -/
theorem ClassForm.wide {Γ : List Ty} {φ : Env V Γ → QF V} (h : ClassForm false Γ φ) : ClassForm true Γ φ := by
  induction h with
  | const _ h => cases h
  | any _ _ h => cases h
  | atom P h => exact .atom P h
  | app1 h h' k => exact .app1 h h' k
  | app2 h h' h'' k => exact .app2 h h' h'' k
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | one A h _ _ ih1 ih2 => exact .one A h ih1 ih2
  | two A B h _ _ _ _ ih1 ih2 ih3 ih4 => exact .two A B h ih1 ih2 ih3 ih4
/-! ## The bounds -/
/-- S has neither ✱12·1 nor ✱12·11, and counts as predicative, where an argument is a function, these formulas only. Functions of individuals are not limited. -/
structure ClassesOnly (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ {a : Ty}, a ≠ .ind → ∀ ψ : V a → QF V, S.style.adm1 0 ψ → ∃ φ, ClassForm true [a] φ ∧ ψ = fun x => φ (x, ())
  two : S.compr = true → ∀ {a b : Ty}, (a = .ind → b = .ind → False) → ∀ ψ : V a → V b → QF V, S.style.adm2 0 ψ → ∃ φ, ClassForm true [a, b] φ ∧ ψ = fun x y => φ (x, y, ())
/-- So it is if S is a system whose functions of functions are matrices, and these formulas are granted besides. -/
theorem classesOnly (h : MatricesOnly S) : ClassesOnly (withClasses S) :=
  ⟨h.red, fun hc _ ha ψ k => k.elim (fun k => ⟨_, (h.one hc ha ψ k).classForm (x := fun e : Env V [_] => e.1) (.place .z), rfl⟩) fun ⟨_, φ, k, e⟩ => ⟨φ, k.wide, e⟩,
    fun hc _ _ hab ψ k => k.elim (fun k => ⟨_, (h.two hc hab ψ k).classForm (x := fun e : Env V [_, _] => e.1) (y := fun e : Env V [_, _] => e.2.1) (.place .z) (.place (.s .z)), rfl⟩)
      fun ⟨_, φ, k, e⟩ => ⟨φ, k.wide, e⟩⟩
/-- S has neither ✱12·1 nor ✱12·11, and counts as predicative, where an argument is a function, the formulas of `ClassForm` only, and where individuals are the arguments, those of
    `Mc true` besides: there apparent variables for individuals and statements about classes may stand in one formula. -/
structure IndividualClasses (S : Sys V) : Prop where
  fns : ClassesOnly S
  one : S.compr = true → ∀ ψ : V .ind → QF V, S.style.adm1 0 ψ → Mc true 1 (fun v => ψ v.1) ∨ ∃ φ, ClassForm true [.ind] φ ∧ ψ = fun x => φ (x, ())
  two : S.compr = true → ∀ ψ : V .ind → V .ind → QF V, S.style.adm2 0 ψ → Mc true 2 (fun v => ψ v.1 v.2.1) ∨ ∃ φ, ClassForm true [.ind, .ind] φ ∧ ψ = fun x y => φ (x, y, ())
theorem individualClasses (h : MatricesOnly S) (k : IndividualsOnly .first S) : IndividualClasses (withClasses S) :=
  ⟨classesOnly h, fun hc _ l => l.elim (fun l => .inl (k.one hc _ l).mc) fun ⟨_, φ, m, e⟩ => .inr ⟨φ, m.wide, e⟩,
    fun hc _ l => l.elim (fun l => .inl (k.two hc _ l).mc) fun ⟨_, φ, m, e⟩ => .inr ⟨φ, m.wide, e⟩⟩
/-! The systems of the first and of the second reading with these formulas grant what `ForClasses` asks for, and are within these bounds. -/
theorem forClasses_matrices : ForClasses (withClasses (sysMatrices (V := V))) := forClasses low_matrices
theorem forClasses_onIndividuals : ForClasses (withClasses (sysOnIndividuals (V := V))) := forClasses low_onIndividuals
theorem forStatements_matrixClasses : ForStatements (withClasses (sysMatrices (V := V))) := forClasses_matrices.statements
theorem forContexts_matrixClasses : ForContexts (withClasses (sysMatrices (V := V))) := forClasses_matrices.statements.contexts
theorem classesOnly_matrices : ClassesOnly (withClasses (sysMatrices (V := V))) := classesOnly matricesOnly_matrices
theorem classesOnly_onIndividuals : ClassesOnly (withClasses (sysOnIndividuals (V := V))) := classesOnly matricesOnly_onIndividuals
theorem individualClasses_matrices : IndividualClasses (withClasses (sysMatrices (V := V))) := individualClasses matricesOnly_matrices individualsOnly_matrices
theorem individualClasses_onIndividuals : IndividualClasses (withClasses (sysOnIndividuals (V := V))) := individualClasses matricesOnly_onIndividuals individualsOnly_onIndividuals
end
end WithoutRed
end PM

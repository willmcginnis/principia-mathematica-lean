import PM.Reducibility.Extension
import PM.WithoutRed.Uniform
/-!
  Functions as arguments of functions, and statements about classes (docs/REDUCIBILITY_MAP_RELATIONS.md).

  PM distinguishes the two. If F! is a function of functions φ!x̂, then R!(x̂, y) may be its argument, for a given y (p. 172); and F!(R!(x̂, y)), if F! has no apparent variable, has
  none, and is a matrix in y (p. 169). F!{x̂(xRy)}, the statement about the class of the x that have R to y, is by ✱20·01 "there is a predicative function which is formally equivalent
  to" R!(x̂, y) "and satisfies" F! (p. 78). It has the apparent function φ. If F! is extensional, that is, has the same value for functions that are true of the same things, the two are
  equivalent (`statement_iff_function`). If not, the statement about the class "may sometimes be true when the original function is false" (p. 78).

  PM/WithoutRed/Classes.lean grants the statements about classes. Here the functions are granted instead. An argument is a letter in this library. So letters are chosen that stand for
  functions of individuals: for each formula ψx one for the function ψx̂, and for each ψ(x, y) one for ψ(x̂, ŷ) (`Names`). As primitive propositions it is added, for certain ψ only, that
  these letters have the values of the functions, (ψx̂)!x . ≡ₓ . ψx, and that the letter for φ!x̂ is φ, and that for R!(x̂, ŷ) R (`Named`). `withFunctions N S` grants what S grants, and
  besides, as functions of one and of two arguments of any types, the formulas that ∼ and ∨ build from elementary propositions, φ!x, R!(x, y), F!A and F!(A, B), where each of A and B is
  an argument, something given, or the function of individuals that such a formula defines (`FunForm`). The ψ for which `Named` speaks of the letter are these formulas, and those in which
  quantifiers over individuals, and any formula without a place, stand besides. A function that is not predicative is applied to given things only.

  With this and no more, ✱37·712 and ✱37·713 are not theorems for individuals on the first two readings (`not_37_712_functions_only`, `not_37_713_functions_only`), while they are if the
  statements about classes are granted (`classes_37_712`, `classes_37_713`, PM/WithoutRed/WithClasses.lean). Of the other propositions that are theorems there it has not been asked whether
  the functions are enough.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type}

/-! ## What is granted -/
-- No injectivity lemmas are generated for the types here: none is used.
set_option genInjectivity false in
/-- letters for functions: for each formula ψx, x an individual, a letter for ψx̂, and for each ψ(x, y) one for ψ(x̂, ŷ) -/
structure Names (V : Ty → Type) where
  one : (V .ind → QF V) → V (Ty.pred1 .ind)
  two : (V .ind → V .ind → QF V) → V (Ty.pred2 .ind .ind)
/-- the letter for what stands for an argument -/
def Filler.letter (N : Names V) {Γ : List Ty} : {a : Ty} → Filler V Γ a → Env V Γ → V a
  | _, .spot X _, e => X e
  | _, .cls φ, e => N.one fun z => φ (z, e)
  | _, .rel φ, e => N.two fun z w => φ (z, w, e)
/-- A formula with places for things of any types, built by ∼ and ∨ from elementary propositions and from F!A and F!(A, B), where F is a place or given, and each of A and B is a place, a
    given thing, or the function that such a formula with further places for individuals defines. A function that is not predicative is applied to fixed arguments only. If wide, any
    formula without places is among them, and (x) . φx is with φx, if x is an individual. -/
inductive FunForm (N : Names V) (wide : Bool) : (Γ : List Ty) → (Env V Γ → QF V) → Prop where
  | const {Γ : List Ty} (p : QF V) : wide = true → FunForm N wide Γ fun _ => p
  | any {Γ : List Ty} (P : String) (xs : Env V Γ → List (V .ind)) : wide = true → FunForm N wide Γ fun e => .atom P (xs e)
  | atom {Γ : List Ty} (P : String) {xs : Env V Γ → List (V .ind)} : Spots V Γ xs → FunForm N wide Γ fun e => .atom P (xs e)
  | one {Γ : List Ty} {a : Ty} {k : Nat} {F : Env V Γ → V (.fn1 a k)} (A : Filler V Γ a) : Spot V Γ _ F → (∀ φ, A.Cls φ → FunForm N wide (.ind :: Γ) φ) →
      (∀ φ, A.Rel φ → FunForm N wide (.ind :: .ind :: Γ) φ) → Fixed (A.letter N) ∨ k = 0 → FunForm N wide Γ fun e => .app1 (F e) (A.letter N e)
  | two {Γ : List Ty} {a b : Ty} {k : Nat} {F : Env V Γ → V (.fn2 a b k)} (A : Filler V Γ a) (B : Filler V Γ b) : Spot V Γ _ F → (∀ φ, A.Cls φ → FunForm N wide (.ind :: Γ) φ) →
      (∀ φ, A.Rel φ → FunForm N wide (.ind :: .ind :: Γ) φ) → (∀ φ, B.Cls φ → FunForm N wide (.ind :: Γ) φ) → (∀ φ, B.Rel φ → FunForm N wide (.ind :: .ind :: Γ) φ) →
      (Fixed (A.letter N) ∧ Fixed (B.letter N)) ∨ k = 0 → FunForm N wide Γ fun e => .app2 (F e) (A.letter N e) (B.letter N e)
  | neg {Γ : List Ty} {φ : Env V Γ → QF V} : FunForm N wide Γ φ → FunForm N wide Γ fun e => .neg (φ e)
  | or {Γ : List Ty} {φ χ : Env V Γ → QF V} : FunForm N wide Γ φ → FunForm N wide Γ χ → FunForm N wide Γ fun e => .or (φ e) (χ e)
  | all {Γ : List Ty} {φ : Env V (.ind :: Γ) → QF V} : wide = true → FunForm N wide (.ind :: Γ) φ → FunForm N wide Γ fun e => .all fun z : V .ind => φ (z, e)
/-- what S grants, and these formulas besides, as functions of one and of two arguments -/
def withFunctions (N : Names V) (S : Sys V) : Sys V := ⟨S.compr, S.red,
  ⟨fun {a} k ψ => S.style.adm1 k ψ ∨ (k = 0 ∧ ∃ φ : Env V [a] → QF V, FunForm N false [a] φ ∧ ψ = fun x => φ (x, ())),
    fun {a b} k ψ => S.style.adm2 k ψ ∨ (k = 0 ∧ ∃ φ : Env V [a, b] → QF V, FunForm N false [a, b] φ ∧ ψ = fun x y => φ (x, y, ()))⟩⟩
/-- The letter for ψx̂ has the values of ψ, for each ψx of the wide kind: (ψx̂)!x . ≡ₓ . ψx. And so for ψ(x̂, ŷ). The letter for φ!x̂ is φ, and the letter for R!(x̂, ŷ) is R. -/
inductive Named (N : Names V) : QF V → Prop where
  | one {Γ : List Ty} {φ : Env V (.ind :: Γ) → QF V} (e : Env V Γ) : FunForm N true (.ind :: Γ) φ → Named N (.all fun x => iff (.app1 (N.one fun z => φ (z, e)) x) (φ (x, e)))
  | two {Γ : List Ty} {φ : Env V (.ind :: .ind :: Γ) → QF V} (e : Env V Γ) : FunForm N true (.ind :: .ind :: Γ) φ →
      Named N (.all fun x => .all fun y => iff (.app2 (N.two fun z w => φ (z, w, e)) x y) (φ (x, y, e)))
  | same1 (φ : V (Ty.pred1 .ind)) : Named N (ident (N.one fun x => .app1 φ x) φ)
  | same2 (R : V (Ty.pred2 .ind .ind)) : Named N (ident (N.two fun x y => .app2 R x y) R)
/-- F!(R!(x̂, y)) is given as a function of R and y. -/
theorem rep2_function (N : Names V) {S : Sys V} (hc : S.compr = true) (F : V (Ty.pred1 (Ty.pred1 .ind))) :
    Rep2 (withFunctions N S) fun (R : V (Ty.pred2 .ind .ind)) y => .app1 F (N.one fun x => .app2 R x y) :=
  .compr2 (S := withFunctions N S) hc _ (.inr ⟨rfl, _, .one (.cls fun e : Env V [_, _, _] => .app2 e.2.1 e.1 e.2.2.1) (.const F)
    (fun _ (h : _ = _) => h ▸ .two (.spot _ (.place .z)) (.spot _ (.place (.s (.s .z)))) (.place (.s .z))
      (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (.inr rfl)) (fun _ h => h.elim) (.inr rfl), rfl⟩)

/-! ## The bound -/
/-- S has neither ✱12·1 nor ✱12·11, and counts only formulas of this kind as predicative. -/
structure FunctionsOnly (N : Names V) (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ {a : Ty} (ψ : V a → QF V), S.style.adm1 0 ψ → ∃ φ, FunForm N true [a] φ ∧ ψ = fun x => φ (x, ())
  two : S.compr = true → ∀ {a b : Ty} (ψ : V a → V b → QF V), S.style.adm2 0 ψ → ∃ φ, FunForm N true [a, b] φ ∧ ψ = fun x y => φ (x, y, ())
section
variable {N : Names V} {Γ : List Ty}
theorem FunForm.wider {φ : Env V Γ → QF V} (h : FunForm N false Γ φ) : FunForm N true Γ φ := by
  induction h with
  | const _ h => cases h
  | any _ _ h => cases h
  | atom P h => exact .atom P h
  | one A h _ _ k ih1 ih2 => exact .one A h ih1 ih2 k
  | two A B h _ _ _ _ k ih1 ih2 ih3 ih4 => exact .two A B h ih1 ih2 ih3 ih4 k
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all h _ _ => cases h
/-- where the arguments are places or given things -/
theorem FunForm.app1 {a : Ty} {k : Nat} {F : Env V Γ → V (.fn1 a k)} {x : Env V Γ → V a} (hF : Spot V Γ _ F) (hx : Spot V Γ a x) (h : Fixed x ∨ k = 0) :
    FunForm N true Γ fun e => .app1 (F e) (x e) := .one (.spot x hx) hF (fun _ h => h.elim) (fun _ h => h.elim) h
theorem FunForm.app2 {a b : Ty} {k : Nat} {F : Env V Γ → V (.fn2 a b k)} {x : Env V Γ → V a} {y : Env V Γ → V b} (hF : Spot V Γ _ F) (hx : Spot V Γ a x) (hy : Spot V Γ b y)
    (h : (Fixed x ∧ Fixed y) ∨ k = 0) : FunForm N true Γ fun e => .app2 (F e) (x e) (y e) :=
  .two (.spot x hx) (.spot y hy) hF (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim) h
theorem Written.funForm {a : Ty} {ψ : V a → QF V} (h : Written false ψ) : ∀ {Γ : List Ty} {x : Env V Γ → V a}, Spot V Γ a x → FunForm N true Γ fun e => ψ (x e) := by
  induction h with
  | const _ => intro _ _ _; exact .const _ rfl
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
theorem Written2.funForm {a b : Ty} {ψ : V a → V b → QF V} (h : Written2 false ψ) : ∀ {Γ : List Ty} {x : Env V Γ → V a} {y : Env V Γ → V b}, Spot V Γ a x → Spot V Γ b y →
    FunForm N true Γ fun e => ψ (x e) (y e) := by
  induction h with
  | fst h => intro _ _ _ hx _; exact h.funForm hx
  | snd h => intro _ _ _ _ hy; exact h.funForm hy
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
/-- So are the formulas with apparent variables for individuals that the second reading grants as functions of individuals. -/
theorem Fi.funForm {r : Reading} {k : Nat} {φ : Vec V k → QF V} (h : Fi r k φ) : ∀ {Γ : List Ty} {X : Env V Γ → Vec V k}, (∀ i : Pos k, Spot V Γ .ind fun e => i.get (X e)) →
    FunForm N true Γ fun e => φ (X e) := by
  induction h with
  | const p => intro _ _ _; exact .const p rfl
  | atom P _ => intro _ _ _; exact .any P _ rfl
  | app1 f i => intro _ _ hX; exact .app1 (.const f) (hX i) (.inr rfl)
  | app2 f i j => intro _ _ hX; exact .app2 (.const f) (hX i) (hX j) (.inr rfl)
  | left f i z _ => intro _ _ hX; exact .app2 (.const f) (hX i) (.const z) (.inr rfl)
  | right f z i _ => intro _ _ hX; exact .app2 (.const f) (.const z) (hX i) (.inr rfl)
  | neg _ ih => intro _ _ hX; exact .neg (ih hX)
  | or _ _ ih1 ih2 => intro _ _ hX; exact .or (ih1 hX) (ih2 hX)
  | all _ ih => intro Γ X hX; exact .all rfl (ih (Γ := .ind :: Γ) (X := fun e => (e.1, X e.2)) fun | none => .place .z | some i => (hX i).snd)
end
theorem functionsOnly {S : Sys V} (h : MatricesOnly S) (k : IndividualsOnly .first S) (N : Names V) : FunctionsOnly N (withFunctions N S) :=
  ⟨h.red,
   fun hc a ψ l => l.elim (fun l => match a, ψ, l with
      | .ind, ψ, l => ⟨fun e => ψ e.1, (k.one hc ψ l).funForm (X := fun e : Env V [.ind] => (e.1, ())) fun | none => .place .z, rfl⟩
      | .fn1 b m, ψ, l => ⟨_, (h.one hc (a := .fn1 b m) nofun ψ l).funForm (x := fun e : Env V [_] => e.1) (.place .z), rfl⟩
      | .fn2 b c m, ψ, l => ⟨_, (h.one hc (a := .fn2 b c m) nofun ψ l).funForm (x := fun e : Env V [_] => e.1) (.place .z), rfl⟩) fun ⟨_, φ, m, e⟩ => ⟨φ, m.wider, e⟩,
   fun hc a b ψ l => l.elim (fun l => match ind_or a, ind_or b with
      | .inl ha, .inl hb => by
        subst ha; subst hb
        exact ⟨fun e => ψ e.1 e.2.1, (k.two hc ψ l).funForm (X := fun e : Env V [.ind, .ind] => (e.1, e.2.1, ())) fun | none => .place .z | some none => .place (.s .z), rfl⟩
      | .inr ha, _ => ⟨_, (h.two hc (fun e _ => ha e) ψ l).funForm (x := fun e : Env V [_, _] => e.1) (y := fun e : Env V [_, _] => e.2.1) (.place .z) (.place (.s .z)), rfl⟩
      | _, .inr hb => ⟨_, (h.two hc (fun _ e => hb e) ψ l).funForm (x := fun e : Env V [_, _] => e.1) (y := fun e : Env V [_, _] => e.2.1) (.place .z) (.place (.s .z)), rfl⟩)
      fun ⟨_, φ, m, e⟩ => ⟨φ, m.wider, e⟩⟩
/-! The systems of the first and of the second reading, with these functions as arguments, are within the bound. -/
theorem functionsOnly_matrices (N : Names V) : FunctionsOnly N (withFunctions N sysMatrices) := functionsOnly matricesOnly_matrices individualsOnly_matrices N
theorem functionsOnly_onIndividuals (N : Names V) : FunctionsOnly N (withFunctions N sysOnIndividuals) := functionsOnly matricesOnly_onIndividuals individualsOnly_onIndividuals N
end

namespace Twofold
open Exchange (Corr)
open Uniform (From)

/-! ## The structure -/
/-- a function of individuals, predicative, as against one of anything else -/
def ofInd : Ty → Nat → Bool
  | .ind, 0 => true
  | .ind, _ + 1 => false
  | .fn1 _ _, _ => false
  | .fn2 _ _ _, _ => false
set_option genInjectivity false in
/-- the values of a type, and which of them correspond by a permutation of the individuals -/
structure Dom where
  T : Type
  rel : Corr → T → T → Prop
/-- From some degree on f has the same value for what corresponds. -/
def Keeps (A : Dom) (f : A.T → Prop) : Prop := From fun e => ∀ x y, A.rel e x y → (¬¬ f x ↔ ¬¬ f y)
def Keeps2 (A B : Dom) (f : A.T → B.T → Prop) : Prop := From fun e => ∀ x x' y y', A.rel e x x' → B.rel e y y' → (¬¬ f x y ↔ ¬¬ f x' y')
/-- The individuals are the numbers, and correspond if the permutation takes one to the other. A function comes with a mark, `true` for the functions ψx̂ that formulas define, φ!x̂ aside. Two
    functions correspond if they have the same mark and the same value for what corresponds; and, unless they are functions of individuals with the mark `true`, only if they are the same. -/
def dom : Ty → Dom
  | .ind => ⟨Nat, fun e x y => e.to x = y⟩
  | .fn1 a k => ⟨{ f : (dom a).T → Prop // k = 0 → Keeps (dom a) f } × Bool, fun e f g =>
      f.2 = g.2 ∧ (k = 0 → ∀ x y, (dom a).rel e x y → (¬¬ f.1.1 x ↔ ¬¬ g.1.1 y)) ∧ ((f.2 && ofInd a k) = false → f.1 = g.1)⟩
  | .fn2 a b k => ⟨{ f : (dom a).T → (dom b).T → Prop // k = 0 → Keeps2 (dom a) (dom b) f } × Bool, fun e f g =>
      f.2 = g.2 ∧ (k = 0 → ∀ x x' y y', (dom a).rel e x x' → (dom b).rel e y y' → (¬¬ f.1.1 x y ↔ ¬¬ g.1.1 x' y')) ∧ ((f.2 && (ofInd a k && ofInd b k)) = false → f.1 = g.1)⟩
def struct : PStruct where
  den τ := (dom τ).T
  ap1 {a k} f x := Subtype.val (p := fun f : (dom a).T → Prop => k = 0 → Keeps (dom a) f) (Prod.fst f) x
  ap2 {a b k} f x y := Subtype.val (p := fun f : (dom a).T → (dom b).T → Prop => k = 0 → Keeps2 (dom a) (dom b) f) (Prod.fst f) x y
abbrev den : Ty → Type := struct.den
abbrev holds : QF den → Prop := struct.holds
/-- x corresponds to y. -/
abbrev Rel {τ : Ty} (e : Corr) (x y : den τ) : Prop := (dom τ).rel e x y
theorem prop1 {a : Ty} (f : den (Ty.pred1 a)) : From fun e => ∀ x y : den a, Rel e x y → (¬¬ struct.ap1 f x ↔ ¬¬ struct.ap1 f y) :=
  Subtype.property (p := fun f : (dom a).T → Prop => 0 = 0 → Keeps (dom a) f) (Prod.fst f) rfl
theorem prop2 {a b : Ty} (f : den (Ty.pred2 a b)) :
    From fun e => ∀ (x x' : den a) (y y' : den b), Rel e x x' → Rel e y y' → (¬¬ struct.ap2 f x y ↔ ¬¬ struct.ap2 f x' y') :=
  Subtype.property (p := fun f : (dom a).T → (dom b).T → Prop => 0 = 0 → Keeps2 (dom a) (dom b) f) (Prod.fst f) rfl
/-- Everything corresponds to itself from some degree on. -/
theorem self : (τ : Ty) → (x : den τ) → From fun e => Rel e x x
  | .ind, x => fun c => c ⟨Nat.succ (show Nat from x), fun e he => e.fixed x he⟩
  | .fn1 _ 0, f => (prop1 f).map fun _ h => ⟨rfl, fun _ => h, fun _ => rfl⟩
  | .fn1 _ (_ + 1), _ => .always fun _ => ⟨rfl, nofun, fun _ => rfl⟩
  | .fn2 _ _ 0, f => (prop2 f).map fun _ h => ⟨rfl, fun _ => h, fun _ => rfl⟩
  | .fn2 _ _ (_ + 1), _ => .always fun _ => ⟨rfl, nofun, fun _ => rfl⟩
/-- a function that has the same value for what corresponds, without the mark -/
def plain1 {a : Ty} (f : den a → Prop) (h : From fun e => ∀ x y : den a, Rel e x y → (¬¬ f x ↔ ¬¬ f y)) : den (Ty.pred1 a) := (⟨f, fun _ => h⟩, false)
def plain2 {a b : Ty} (f : den a → den b → Prop) (h : From fun e => ∀ (x x' : den a) (y y' : den b), Rel e x x' → Rel e y y' → (¬¬ f x y ↔ ¬¬ f x' y')) :
    den (Ty.pred2 a b) := (⟨f, fun _ => h⟩, false)

/-! ## The letters for functions -/
/-- f, with the condition that it has the same value for what corresponds: this has the same value for what corresponds, whatever f is. -/
theorem keeps_and {A : Dom} {f : A.T → Prop} : Keeps A fun x => f x ∧ From fun e => ∀ x y, A.rel e x y → (f x ↔ f y) := fun c =>
  have no : ¬ From fun e => ∀ x y, A.rel e x y → (f x ↔ f y) := fun h => h fun ⟨n, h⟩ => c ⟨n, fun e he x y r => not_congr (not_congr (and_congr (h e he x y r) Iff.rfl))⟩
  c ⟨0, fun _ _ _ _ _ => ⟨fun h => (h fun h => no h.2).elim, fun h => (h fun h => no h.2).elim⟩⟩
theorem keeps2_and {A B : Dom} {f : A.T → B.T → Prop} : Keeps2 A B fun x y => f x y ∧ From fun e => ∀ x x' y y', A.rel e x x' → B.rel e y y' → (f x y ↔ f x' y') := fun c =>
  have no : ¬ From fun e => ∀ x x' y y', A.rel e x x' → B.rel e y y' → (f x y ↔ f x' y') := fun h => h fun ⟨n, h⟩ =>
    c ⟨n, fun e he x x' y y' r r' => not_congr (not_congr (and_congr (h e he x x' y y' r r') Iff.rfl))⟩
  c ⟨0, fun _ _ _ _ _ _ _ _ => ⟨fun h => (h fun h => no h.2).elim, fun h => (h fun h => no h.2).elim⟩⟩
/-- the function ψx̂, with the mark `true`; and if ψ has not the same value for what corresponds, the null function, so that no case has to be decided -/
def mark1 (ψ : den .ind → QF den) : den (Ty.pred1 .ind) :=
  (⟨fun x => holds (ψ x) ∧ From fun e => ∀ x y : den .ind, Rel e x y → (holds (ψ x) ↔ holds (ψ y)), fun _ => keeps_and (A := dom .ind) (f := fun x => holds (ψ x))⟩, true)
def mark2 (ψ : den .ind → den .ind → QF den) : den (Ty.pred2 .ind .ind) :=
  (⟨fun x y => holds (ψ x y) ∧ From fun e => ∀ x x' y y' : den .ind, Rel e x x' → Rel e y y' → (holds (ψ x y) ↔ holds (ψ x' y')),
    fun _ => keeps2_and (A := dom .ind) (B := dom .ind) (f := fun x y => holds (ψ x y))⟩, true)
/-- φ, if it is a predicative function of individuals, x is 0 and y is 1; and otherwise d. (All cases are written out: Lean's own completion of them would use `propext`.) -/
def sel1 : (a : Ty) → (k : Nat) → den (.fn1 a k) → den a → (b : Ty) → (l : Nat) → den b → den (Ty.pred1 .ind) → den (Ty.pred1 .ind)
  | .ind, 0, φ, x, .ind, 0, y, d => cond (Nat.beq x 0 && Nat.beq y 1) φ d
  | .ind, 0, _, _, .ind, _ + 1, _, d => d
  | .ind, 0, _, _, .fn1 _ _, _, _, d => d
  | .ind, 0, _, _, .fn2 _ _ _, _, _, d => d
  | .ind, _ + 1, _, _, _, _, _, d => d
  | .fn1 _ _, _, _, _, _, _, _, d => d
  | .fn2 _ _ _, _, _, _, _, _, _, d => d
/-- φ, if p is φ!0 and q is φ!1; and otherwise d. By this it is seen whether ψx is φ!x for some φ, and then the function ψx̂ is φ. -/
def pick1 (p q : QF den) (d : den (Ty.pred1 .ind)) : den (Ty.pred1 .ind) := match p with
  | .app1 φ x => match q with
    | .app1 (a := b) (k := l) _ y => sel1 _ _ φ x b l y d
    | .atom _ _ => d
    | .app2 _ _ _ => d
    | .neg _ => d
    | .or _ _ => d
    | .all _ => d
  | .atom _ _ => d
  | .app2 _ _ _ => d
  | .neg _ => d
  | .or _ _ => d
  | .all _ => d
/-- R, if it is a predicative relation of individuals, x and y are 0 and 1, and x' and y' are 1 and 0; and otherwise d -/
def sel2 : (a b : Ty) → (k : Nat) → den (.fn2 a b k) → den a → den b → (a' b' : Ty) → (l : Nat) → den a' → den b' → den (Ty.pred2 .ind .ind) → den (Ty.pred2 .ind .ind)
  | .ind, .ind, 0, R, x, y, .ind, .ind, 0, x', y', d => cond ((Nat.beq x 0 && Nat.beq x' 1) && (Nat.beq y 1 && Nat.beq y' 0)) R d
  | .ind, .ind, 0, _, _, _, .ind, .ind, _ + 1, _, _, d => d
  | .ind, .ind, 0, _, _, _, .ind, .fn1 _ _, _, _, _, d => d
  | .ind, .ind, 0, _, _, _, .ind, .fn2 _ _ _, _, _, _, d => d
  | .ind, .ind, 0, _, _, _, .fn1 _ _, _, _, _, _, d => d
  | .ind, .ind, 0, _, _, _, .fn2 _ _ _, _, _, _, _, d => d
  | .ind, .ind, _ + 1, _, _, _, _, _, _, _, _, d => d
  | .ind, .fn1 _ _, _, _, _, _, _, _, _, _, _, d => d
  | .ind, .fn2 _ _ _, _, _, _, _, _, _, _, _, _, d => d
  | .fn1 _ _, _, _, _, _, _, _, _, _, _, _, d => d
  | .fn2 _ _ _, _, _, _, _, _, _, _, _, _, _, d => d
/-- R, if p is R!(0, 1) and q is R!(1, 0); and otherwise d -/
def pick2 (p q : QF den) (d : den (Ty.pred2 .ind .ind)) : den (Ty.pred2 .ind .ind) := match p with
  | .app2 R x y => match q with
    | .app2 (a := a') (b := b') (k := l) _ x' y' => sel2 _ _ _ R x y a' b' l x' y' d
    | .atom _ _ => d
    | .app1 _ _ => d
    | .neg _ => d
    | .or _ _ => d
    | .all _ => d
  | .atom _ _ => d
  | .app1 _ _ => d
  | .neg _ => d
  | .or _ _ => d
  | .all _ => d
/-- the letters: for φ!x̂ it is φ, and for R!(x̂, ŷ) it is R -/
def names : Names den where
  one ψ := pick1 (ψ (0 : Nat)) (ψ (1 : Nat)) (mark1 ψ)
  two ψ := pick2 (ψ (0 : Nat) (1 : Nat)) (ψ (1 : Nat) (0 : Nat)) (mark2 ψ)
theorem pick1_same (p : QF den) (d : den (Ty.pred1 .ind)) : pick1 p p d = d := match p with
  | .atom _ _ => rfl
  | @QF.app1 _ .ind 0 _ x => match (show Nat from x) with
    | 0 => rfl
    | _ + 1 => rfl
  | @QF.app1 _ .ind (_ + 1) _ _ => rfl
  | @QF.app1 _ (.fn1 _ _) _ _ _ => rfl
  | @QF.app1 _ (.fn2 _ _ _) _ _ _ => rfl
  | .app2 _ _ _ => rfl
  | .neg _ => rfl
  | .or _ _ => rfl
  | .all _ => rfl
theorem pick2_left (R R' : den (Ty.pred2 .ind .ind)) (x y y' : Nat) (d : den (Ty.pred2 .ind .ind)) :
    pick2 (.app2 (V := den) (a := .ind) (b := .ind) R x y) (.app2 (V := den) (a := .ind) (b := .ind) R' x y') d = d := match x with
  | 0 => rfl
  | _ + 1 => rfl
theorem pick2_right (R R' : den (Ty.pred2 .ind .ind)) (y : Nat) (d : den (Ty.pred2 .ind .ind)) :
    pick2 (.app2 (V := den) (a := .ind) (b := .ind) R (0 : Nat) y) (.app2 (V := den) (a := .ind) (b := .ind) R' (1 : Nat) y) d = d := match y with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl
theorem pick2_same (p : QF den) (d : den (Ty.pred2 .ind .ind)) : pick2 p p d = d := match p with
  | .atom _ _ => rfl
  | .app1 _ _ => rfl
  | @QF.app2 _ .ind .ind 0 R x y => pick2_left R R x y y d
  | @QF.app2 _ .ind .ind (_ + 1) _ _ _ => rfl
  | @QF.app2 _ .ind (.fn1 _ _) _ _ _ _ => rfl
  | @QF.app2 _ .ind (.fn2 _ _ _) _ _ _ _ => rfl
  | @QF.app2 _ (.fn1 _ _) _ _ _ _ _ => rfl
  | @QF.app2 _ (.fn2 _ _ _) _ _ _ _ _ => rfl
  | .neg _ => rfl
  | .or _ _ => rfl
  | .all _ => rfl

/-! ## A formula of the kind has the same value for what corresponds -/
section
variable {Γ : List Ty} {a b : Ty}
def RelE (e : Corr) (v w : Env den Γ) : Prop := ∀ {a : Ty} (i : Place Γ a), Rel e (i.get v) (i.get w)
theorem relE_nil {e : Corr} {v w : Env den []} : RelE e v w := fun i => nomatch i
theorem relE_cons {e : Corr} {v w : Env den Γ} {x y : den a} (h : Rel e x y) (k : RelE e v w) : RelE (Γ := a :: Γ) e (x, v) (y, w) := fun
  | .z => h
  | .s i => k i
theorem selfE : {Γ : List Ty} → (v : Env den Γ) → From fun e => RelE e v v
  | [], _ => .always fun _ => relE_nil
  | τ :: _, v => ((self τ v.1).and (selfE v.2)).map fun _ h => relE_cons (v := v.2) (w := v.2) h.1 h.2
def Firm (φ : Env den Γ → QF den) : Prop := From fun e => ∀ v w : Env den Γ, RelE e v w → (holds (φ v) ↔ holds (φ w))
theorem spot_rel {X : Env den Γ → den a} (h : Spot den Γ a X) : From fun e => ∀ v w : Env den Γ, RelE e v w → Rel e (X v) (X w) := by
  cases h with
  | const c => exact (self _ c).map fun _ h _ _ _ => h
  | place i => exact .always fun _ _ _ h => h i
/-- the condition in the letter for ψx̂, for a formula that has the same value for what corresponds, and given values for its other places -/
theorem Firm.at1 {φ : Env den (.ind :: Γ) → QF den} (h : Firm φ) (v : Env den Γ) : From fun e => ∀ x y : den .ind, Rel e x y → (holds (φ (x, v)) ↔ holds (φ (y, v))) :=
  (h.and (selfE v)).map fun _ h _ _ r => h.1 _ _ (relE_cons r h.2)
theorem Firm.at2 {φ : Env den (.ind :: .ind :: Γ) → QF den} (h : Firm φ) (v : Env den Γ) :
    From fun e => ∀ x x' y y' : den .ind, Rel e x x' → Rel e y y' → (holds (φ (x, y, v)) ↔ holds (φ (x', y', v))) :=
  (h.and (selfE v)).map fun _ h _ _ _ _ r r' => h.1 _ _ (relE_cons r (relE_cons r' h.2))
theorem one_fixed (φ : den (Ty.pred1 .ind)) (y : den .ind) : names.one (fun _ => .app1 φ y) = mark1 fun _ => .app1 φ y :=
  pick1_same (@QF.app1 den .ind 0 φ y) (mark1 fun _ => .app1 φ y)
/-- A formula φ(x, …) of the kind is F!x, F being a place or given, or the letter for its function has the mark. -/
theorem one_form {φ : Env den (.ind :: Γ) → QF den} (h : FunForm names true (.ind :: Γ) φ) :
    (∃ F : Env den Γ → den (Ty.pred1 .ind), Spot den Γ _ F ∧ φ = fun e => .app1 (F e.2) e.1) ∨ ∀ v, names.one (fun x => φ (x, v)) = mark1 fun x => φ (x, v) := by
  cases h with
  | const p _ => exact .inr fun _ => pick1_same p _
  | any _ _ _ => exact .inr fun _ => rfl
  | atom _ _ => exact .inr fun _ => rfl
  | @one _ a k F A hF _ _ _ => exact match a, k, F, A, hF with
    | .fn1 _ _, _, _, _, _ => .inr fun _ => rfl
    | .fn2 _ _ _, _, _, _, _ => .inr fun _ => rfl
    | .ind, _ + 1, _, _, _ => .inr fun _ => rfl
    | .ind, 0, _, .spot _ (.const _), .const _ => .inr fun _ => one_fixed _ _
    | .ind, 0, _, .spot _ (.const _), .place (.s _) => .inr fun _ => one_fixed _ _
    | .ind, 0, _, .spot _ (.place (.s _)), .const _ => .inr fun _ => one_fixed _ _
    | .ind, 0, _, .spot _ (.place (.s _)), .place (.s _) => .inr fun _ => one_fixed _ _
    | .ind, 0, _, .spot _ (.place .z), .const c => .inl ⟨_, .const c, rfl⟩
    | .ind, 0, _, .spot _ (.place .z), .place (.s i) => .inl ⟨_, .place i, rfl⟩
  | two _ _ _ _ _ _ _ _ => exact .inr fun _ => rfl
  | neg _ => exact .inr fun _ => rfl
  | or _ _ => exact .inr fun _ => rfl
  | all _ _ => exact .inr fun _ => rfl
theorem two_left (R : den (Ty.pred2 .ind .ind)) (x : den .ind) (y : den .ind → den .ind → den .ind) :
    names.two (fun z w => .app2 R x (y z w)) = mark2 fun z w => .app2 R x (y z w) := pick2_left R R x _ _ _
theorem two_right (R : den (Ty.pred2 .ind .ind)) (y : den .ind) : names.two (fun z _ => .app2 R z y) = mark2 fun z _ => .app2 R z y := pick2_right R R y _
/-- And φ(x, y, …) is R!(x, y), R being a place or given, or the letter has the mark. -/
theorem two_form {φ : Env den (.ind :: .ind :: Γ) → QF den} (h : FunForm names true (.ind :: .ind :: Γ) φ) :
    (∃ R : Env den Γ → den (Ty.pred2 .ind .ind), Spot den Γ _ R ∧ φ = fun e => .app2 (R e.2.2) e.1 e.2.1) ∨
      ∀ v, names.two (fun x y => φ (x, y, v)) = mark2 fun x y => φ (x, y, v) := by
  cases h with
  | const p _ => exact .inr fun _ => pick2_same p _
  | any _ _ _ => exact .inr fun _ => rfl
  | atom _ _ => exact .inr fun _ => rfl
  | one _ _ _ _ _ => exact .inr fun _ => rfl
  | @two _ a b k F A B hF _ _ _ _ _ => exact match a, b, k, F, A, B, hF with
    | .fn1 _ _, _, _, _, _, _, _ => .inr fun _ => rfl
    | .fn2 _ _ _, _, _, _, _, _, _ => .inr fun _ => rfl
    | .ind, .fn1 _ _, _, _, _, _, _ => .inr fun _ => rfl
    | .ind, .fn2 _ _ _, _, _, _, _, _ => .inr fun _ => rfl
    | .ind, .ind, _ + 1, _, _, _, _ => .inr fun _ => rfl
    | .ind, .ind, 0, _, .spot _ (.const c), .spot Y _, .const R => .inr fun v => two_left R c fun z w => Y (z, w, v)
    | .ind, .ind, 0, _, .spot _ (.const c), .spot Y _, .place (.s (.s j)) => .inr fun v => two_left (j.get v) c fun z w => Y (z, w, v)
    | .ind, .ind, 0, _, .spot _ (.place (.s (.s i))), .spot Y _, .const R => .inr fun v => two_left R (i.get v) fun z w => Y (z, w, v)
    | .ind, .ind, 0, _, .spot _ (.place (.s (.s i))), .spot Y _, .place (.s (.s j)) => .inr fun v => two_left (j.get v) (i.get v) fun z w => Y (z, w, v)
    | .ind, .ind, 0, _, .spot _ (.place (.s .z)), .spot _ _, .const _ => .inr fun _ => rfl
    | .ind, .ind, 0, _, .spot _ (.place (.s .z)), .spot _ _, .place (.s (.s _)) => .inr fun _ => rfl
    | .ind, .ind, 0, _, .spot _ (.place .z), .spot _ (.const _), .const _ => .inr fun _ => two_right _ _
    | .ind, .ind, 0, _, .spot _ (.place .z), .spot _ (.const _), .place (.s (.s _)) => .inr fun _ => two_right _ _
    | .ind, .ind, 0, _, .spot _ (.place .z), .spot _ (.place (.s (.s _))), .const _ => .inr fun _ => two_right _ _
    | .ind, .ind, 0, _, .spot _ (.place .z), .spot _ (.place (.s (.s _))), .place (.s (.s _)) => .inr fun _ => two_right _ _
    | .ind, .ind, 0, _, .spot _ (.place .z), .spot _ (.place .z), .const _ => .inr fun _ => rfl
    | .ind, .ind, 0, _, .spot _ (.place .z), .spot _ (.place .z), .place (.s (.s _)) => .inr fun _ => rfl
    | .ind, .ind, 0, _, .spot _ (.place .z), .spot _ (.place (.s .z)), .const c => .inl ⟨_, .const c, rfl⟩
    | .ind, .ind, 0, _, .spot _ (.place .z), .spot _ (.place (.s .z)), .place (.s (.s i)) => .inl ⟨_, .place i, rfl⟩
  | neg _ => exact .inr fun _ => rfl
  | or _ _ => exact .inr fun _ => rfl
  | all _ _ => exact .inr fun _ => rfl
/-- What an argument stands for corresponds to what it stands for with what corresponds in the places. -/
theorem letter_rel : {a : Ty} → (A : Filler den Γ a) → (∀ φ, A.Cls φ → FunForm names true (.ind :: Γ) φ ∧ Firm φ) → (∀ φ, A.Rel φ → FunForm names true (.ind :: .ind :: Γ) φ ∧ Firm φ) →
    From fun e => ∀ v w : Env den Γ, RelE e v w → Rel e (A.letter names v) (A.letter names w)
  | _, .spot _ h, _, _ => spot_rel h
  | _, .cls φ, h, _ => match one_form (h φ rfl).1 with
    | .inl ⟨_, hF, e⟩ => by subst e; exact spot_rel hF
    | .inr m => (h φ rfl).2.map fun e k v w r =>
      show Rel e (names.one fun z => φ (z, v)) (names.one fun z => φ (z, w)) from (m v).symm ▸ (m w).symm ▸ ⟨rfl, fun _ _ _ l =>
        not_congr (not_congr ⟨fun m => ⟨(k _ _ (relE_cons l r)).mp m.1, (h φ rfl).2.at1 w⟩, fun m => ⟨(k _ _ (relE_cons l r)).mpr m.1, (h φ rfl).2.at1 v⟩⟩), nofun⟩
  | _, .rel φ, _, h => match two_form (h φ rfl).1 with
    | .inl ⟨_, hF, e⟩ => by subst e; exact spot_rel hF
    | .inr m => (h φ rfl).2.map fun e k v w r =>
      show Rel e (names.two fun z z' => φ (z, z', v)) (names.two fun z z' => φ (z, z', w)) from (m v).symm ▸ (m w).symm ▸ ⟨rfl, fun _ _ _ _ _ l l' =>
        not_congr (not_congr ⟨fun m => ⟨(k _ _ (relE_cons l (relE_cons l' r))).mp m.1, (h φ rfl).2.at2 w⟩,
          fun m => ⟨(k _ _ (relE_cons l (relE_cons l' r))).mpr m.1, (h φ rfl).2.at2 v⟩⟩), nofun⟩
theorem or_iff {p p' q q' : QF den} (h : holds p ↔ holds p') (k : holds q ↔ holds q') : holds (.or p q) ↔ holds (.or p' q') := not_congr (and_congr (not_congr h) (not_congr k))
theorem ofInd_succ : (a : Ty) → (k : Nat) → ofInd a (k + 1) = false
  | .ind, _ => rfl
  | .fn1 _ _, _ => rfl
  | .fn2 _ _ _, _ => rfl
/-- Corresponding functions that are not predicative are the same. -/
theorem same1 {k : Nat} {e : Corr} {f g : den (.fn1 a (k + 1))} (h : Rel e f g) (x : den a) : struct.ap1 f x ↔ struct.ap1 g x :=
  have h' : f.1 = g.1 := h.2.2 (by rw [ofInd_succ, Bool.and_false])
  show f.1.1 x ↔ g.1.1 x from h' ▸ Iff.rfl
theorem same2 {k : Nat} {e : Corr} {f g : den (.fn2 a b (k + 1))} (h : Rel e f g) (x : den a) (y : den b) : struct.ap2 f x y ↔ struct.ap2 g x y :=
  have h' : f.1 = g.1 := h.2.2 (by rw [ofInd_succ, Bool.false_and, Bool.and_false])
  show f.1.1 x y ↔ g.1.1 x y from h' ▸ Iff.rfl
theorem funForm_firm {φ : Env den Γ → QF den} (h : FunForm names true Γ φ) : Firm φ := by
  induction h with
  | const _ _ => exact .always fun _ _ _ _ => Iff.rfl
  | any _ _ _ => exact .always fun _ _ _ _ => Iff.rfl
  | atom _ _ => exact .always fun _ _ _ _ => Iff.rfl
  | @one _ a k F A hF h1 h2 hk ih1 ih2 =>
    exact ((spot_rel hF).and (letter_rel A (fun φ m => ⟨h1 φ m, ih1 φ m⟩) fun φ m => ⟨h2 φ m, ih2 φ m⟩)).map fun _ ⟨h, h'⟩ v w r => match k, F, h v w r, hk with
      | 0, _, h, _ => h.2.1 rfl _ _ (h' v w r)
      | _ + 1, _, h, .inl ⟨c, hc⟩ => by
        show (¬¬ struct.ap1 _ (A.letter names v)) ↔ ¬¬ struct.ap1 _ (A.letter names w)
        rw [hc]
        exact not_congr (not_congr (same1 h c))
  | @two _ a b k F A B hF h1 h2 h3 h4 hk ih1 ih2 ih3 ih4 =>
    have hA := letter_rel A (fun φ m => ⟨h1 φ m, ih1 φ m⟩) fun φ m => ⟨h2 φ m, ih2 φ m⟩
    have hB := letter_rel B (fun φ m => ⟨h3 φ m, ih3 φ m⟩) fun φ m => ⟨h4 φ m, ih4 φ m⟩
    exact ((spot_rel hF).and (hA.and hB)).map fun _ ⟨h, h', h''⟩ v w r => match k, F, h v w r, hk with
      | 0, _, h, _ => h.2.1 rfl _ _ _ _ (h' v w r) (h'' v w r)
      | _ + 1, _, h, .inl ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ => by
        show (¬¬ struct.ap2 _ (A.letter names v) (B.letter names v)) ↔ ¬¬ struct.ap2 _ (A.letter names w) (B.letter names w)
        rw [hc, hd]
        exact not_congr (not_congr (same2 h c d))
  | neg _ ih => exact ih.map fun _ h v w r => not_congr (h v w r)
  | or _ _ ih1 ih2 => exact (ih1.and ih2).map fun _ h v w r => or_iff (h.1 v w r) (h.2 v w r)
  | all _ _ ih => exact ih.map fun e h v w r =>
      ⟨fun k (z : Nat) => (h ((e.of z : Nat), v) (z, w) (relE_cons (show Rel (τ := .ind) e (e.of z : Nat) z from e.to_of z) r)).mp (k (e.of z : Nat)),
       fun k (z : Nat) => (h (z, v) ((e.to z : Nat), w) (relE_cons (show Rel (τ := .ind) e z (e.to z : Nat) from rfl) r)).mpr (k (e.to z : Nat))⟩
end
/-- The letters have the values of the functions. -/
theorem named_true {p : QF den} (h : Named names p) : holds p := by
  cases h with
  | one v h => exact match one_form h with
    | .inl ⟨_, _, e⟩ => by subst e; exact fun _ => struct.holds_iff.mpr Iff.rfl
    | .inr m => fun x => struct.holds_iff.mpr (m v ▸ ⟨fun k => struct.stable _ fun c => k fun k => c k.1, fun k c => c ⟨k, (funForm_firm h).at1 v⟩⟩)
  | two v h => exact match two_form h with
    | .inl ⟨_, _, e⟩ => by subst e; exact fun _ _ => struct.holds_iff.mpr Iff.rfl
    | .inr m => fun x y => struct.holds_iff.mpr (m v ▸ ⟨fun k => struct.stable _ fun c => k fun k => c k.1, fun k c => c ⟨k, (funForm_firm h).at2 v⟩⟩)
  | same1 φ => exact fun _ => struct.holds_imp.mpr id
  | same2 R => exact fun _ => struct.holds_imp.mpr id
/-- What a system within the bound proves with them is true here. -/
theorem sound {S : Sys den} (hS : FunctionsOnly names S) {p : QF den} (h : QThmWith S (Named names) p) : holds p := by
  induction h with
  | base h =>
    exact struct.sound hS.red
      (fun hc => fun {a k} ψ hψ => ⟨(⟨fun x => holds (ψ x), fun hk => by
        subst hk
        have ⟨φ, h, e⟩ := hS.one hc ψ hψ
        subst e
        exact (funForm_firm h).map fun _ h x y r => not_congr (not_congr (h (x, ()) (y, ()) (relE_cons r relE_nil)))⟩, false), fun x => ⟨fun h k => k h, struct.stable _⟩⟩)
      (fun hc => fun {a b k} ψ hψ => ⟨(⟨fun x y => holds (ψ x y), fun hk => by
        subst hk
        have ⟨φ, h, e⟩ := hS.two hc ψ hψ
        subst e
        exact (funForm_firm h).map fun _ h x x' y y' r r' => not_congr (not_congr (h (x, y, ()) (x', y', ()) (relE_cons r (relE_cons r' relE_nil))))⟩, false),
          fun x y => ⟨fun h k => k h, struct.stable _⟩⟩) h
  | ax h => exact named_true h
  | mp _ _ ih1 ih2 => exact struct.holds_imp.mp ih2 ih1
  | gen _ ih => exact ih

/-! ## What identity and the symbols for classes come to -/
open Exchange (I K)
open PStruct (Given given_app holds_el given_cls given_rel mem_of_given rel_of_given holds_mem)
open Arg (Sym)
theorem nat_stable {x y : Nat} (h : ¬¬ x = y) : x = y := match Nat.decEq x y with
  | isTrue e => e
  | isFalse n => (h n).elim
theorem to_inj {e : Corr} {x y : Nat} (h : e.to x = e.to y) : x = y := (e.of_to x).symm.trans ((congrArg e.of h).trans (e.of_to y))
/-- Identical functions of individuals are true of the same individuals. They may differ in the mark, and then they are not identical. -/
theorem ident1 {φ χ : den (Ty.pred1 .ind)} (h : holds (ident φ χ)) (x : den .ind) : ¬¬ struct.ap1 φ x ↔ ¬¬ struct.ap1 χ x :=
  let F : den (Ty.pred1 (Ty.pred1 .ind)) := plain1 (fun θ => ∀ x : den .ind, ¬¬ struct.ap1 φ x ↔ ¬¬ struct.ap1 θ x) ((prop1 φ).map fun e h _ _ r => not_congr (not_congr
    ⟨fun k (y : Nat) => have hy : Rel (τ := .ind) e (e.of y : Nat) y := e.to_of y
        ((h _ _ hy).symm.trans (k (e.of y : Nat))).trans (r.2.1 rfl _ _ hy),
      fun k (x : Nat) => have hx : Rel (τ := .ind) e x (e.to x : Nat) := rfl
        ((h _ _ hx).trans (k (e.to x : Nat))).trans (r.2.1 rfl _ _ hx).symm⟩))
  have k : ¬¬ struct.ap1 F χ := struct.holds_imp.mp (h F) fun c => c fun _ => Iff.rfl
  ⟨fun a c => k fun k => (k x).mp a c, fun a c => k fun k => (k x).mpr a c⟩
theorem ident2 {φ χ : den (Ty.pred1 (Ty.pred1 .ind))} (h : holds (ident φ χ)) (θ : den (Ty.pred1 .ind)) : ¬¬ struct.ap1 φ θ ↔ ¬¬ struct.ap1 χ θ :=
  let F : den (Ty.pred1 (Ty.pred1 (Ty.pred1 .ind))) := plain1 (fun ζ => ∀ θ : den (Ty.pred1 .ind), ¬¬ struct.ap1 φ θ ↔ ¬¬ struct.ap1 ζ θ) (.always fun _ ζ ζ' r =>
    have e : ζ.1 = ζ'.1 := r.2.2 (Bool.and_false _)
    have s (θ : den (Ty.pred1 .ind)) : struct.ap1 ζ θ ↔ struct.ap1 ζ' θ := show ζ.1.1 θ ↔ ζ'.1.1 θ from e ▸ Iff.rfl
    not_congr (not_congr (forall_congr' fun θ => ⟨fun k => k.trans (not_congr (not_congr (s θ))), fun k => k.trans (not_congr (not_congr (s θ))).symm⟩)))
  have k : ¬¬ struct.ap1 F χ := struct.holds_imp.mp (h F) fun c => c fun _ => Iff.rfl
  ⟨fun a c => k fun k => (k θ).mp a c, fun a c => k fun k => (k θ).mpr a c⟩
/-- X = Y: one function gives both, if identical functions give the same. -/
theorem holds_eq {k : Arg} (hk : ∀ {φ χ : den k.ty}, holds (ident φ χ) → ∀ {Y : Sym den k}, Given k Y χ → Given k Y φ) {X Y : Sym den k} :
    holds (symEq X Y) ↔ ¬¬ ∃ φ, Given k X φ ∧ Given k Y φ :=
  (holds_el k X _).trans
    ⟨fun h c => h fun ⟨φ, hX, h⟩ => (holds_el k Y _).mp h fun ⟨_, hY, h⟩ => c ⟨φ, hX, hk h hY⟩,
     fun h c => h fun ⟨φ, hX, hY⟩ => c ⟨φ, hX, (holds_el k Y _).mpr fun c => c ⟨φ, hY, fun _ => struct.holds_imp.mpr id⟩⟩⟩
theorem eqK {X Y : Sym den K} : holds (symEq X Y) ↔ ¬¬ ∃ φ, Given K X φ ∧ Given K Y φ := holds_eq (k := K) fun h _ hY x => (hY x).trans (ident1 h x).symm
theorem eqKK {X Y : Sym den (.cls K)} : holds (symEq X Y) ↔ ¬¬ ∃ φ, Given (.cls K) X φ ∧ Given (.cls K) Y φ := holds_eq (k := .cls K) fun {φ χ} h _ hY θ =>
  (hY θ).trans ((holds_el K (Arg.app K θ) fun ζ => .app1 χ ζ).trans ((not_congr (not_congr (exists_congr fun ζ => and_congr Iff.rfl (ident2 h ζ).symm))).trans
    (holds_el K (Arg.app K θ) fun ζ => .app1 φ ζ).symm))

/-! ## The relation of equals, and the classes of one number -/
def J : den (Ty.pred2 .ind .ind) := plain2 (fun x y : Nat => x = y) (.always fun _ _ _ _ _ h k => not_congr (not_congr
  ⟨fun m => h.symm.trans ((congrArg _ m).trans k), fun m => to_inj (h.trans (m.trans k.symm))⟩))
theorem holds_J {x y : Nat} : holds (symHolds (V := den) (k := I) (l := I) x (pf2 J) y) ↔ x = y :=
  (rel_of_given (M := struct) (k := I) (l := I) (χ := x) (η := y) (given_app (.rel I I) J) rfl rfl).trans ⟨nat_stable, fun h c => c h⟩
/-- θ is true of y alone. -/
def IsAt (θ : den (Ty.pred1 .ind)) (y : Nat) : Prop := ∀ x : Nat, ¬¬ struct.ap1 θ x ↔ x = y
theorem isAt_stable {θ : den (Ty.pred1 .ind)} {y : Nat} (h : ¬¬ IsAt θ y) : IsAt θ y :=
  fun x => ⟨fun k => nat_stable fun c => h fun h => c ((h x).mp k), fun k c => h fun h => (h x).mpr k c⟩
theorem isAt_congr {θ χ : den (Ty.pred1 .ind)} (h : Given K (Arg.app K θ) χ) {y : Nat} : IsAt θ y ↔ IsAt χ y :=
  ⟨fun k x => (h x).symm.trans (k x), fun k x => (h x).trans (k x)⟩
theorem isAt_rel {e : Corr} {θ θ' : den (Ty.pred1 .ind)} (r : Rel e θ θ') {y : Nat} : IsAt θ y ↔ IsAt θ' (e.to y) :=
  ⟨fun h x => ((r.2.1 rfl (e.of x) x (e.to_of x)).symm.trans (h (e.of x))).trans ⟨fun k => (e.to_of x).symm.trans (congrArg _ k), fun k => (congrArg e.of k).trans (e.of_to y)⟩,
   fun h x => ((r.2.1 rfl x (e.to x) rfl).trans (h (e.to x))).trans ⟨to_inj, congrArg _⟩⟩
/-- the class of y alone, without the mark -/
def at_ (y : Nat) : den (Ty.pred1 .ind) := plain1 (fun x : Nat => x = y) fun c => c ⟨y + 1, fun e he _ _ h => not_congr (not_congr
  ⟨fun m => h.symm.trans ((congrArg _ m).trans (e.fixed y he)), fun m => to_inj (h.trans (m.trans (e.fixed y he).symm))⟩)⟩
theorem isAt_at (y : Nat) : IsAt (at_ y) y := fun _ => ⟨nat_stable, fun h c => c h⟩
def V1 : den (Ty.pred1 .ind) := plain1 (fun _ => True) (.always fun _ _ _ _ => Iff.rfl)
/-- κ: the functions without the mark that are true of one even number alone. No function ψx̂ is among them, unless ψx is φ!x. -/
def evens : den (Ty.pred1 (Ty.pred1 .ind)) := plain1 (fun θ => θ.2 = false ∧ ∃ n, IsAt θ (2 * n)) (.always fun _ θ θ' r =>
  have go {θ θ' : den (Ty.pred1 .ind)} (m : θ.2 = false) (e : θ.2 = θ'.2) (k : θ.1 = θ'.1) (h : ∃ n, IsAt θ (2 * n)) : θ'.2 = false ∧ ∃ n, IsAt θ' (2 * n) :=
    (Prod.ext k e : θ = θ') ▸ ⟨m, h⟩
  have eq (m : θ.2 = false) : θ.1 = θ'.1 := r.2.2 (congrArg (· && ofInd .ind 0) m)
  not_congr (not_congr ⟨fun h => go h.1 r.1 (eq h.1) h.2, fun h => go h.1 r.1.symm (eq (r.1.trans h.1)).symm h.2⟩))
theorem holds_evens {θ : den (Ty.pred1 .ind)} : holds (clsApp evens (Arg.app K θ)) ↔ ¬¬ ∃ n, IsAt θ (2 * n) :=
  (holds_el K (Arg.app K θ) _).trans ⟨fun h c => h fun ⟨χ, e, h⟩ => (show ¬¬ (χ.2 = false ∧ ∃ n, IsAt χ (2 * n)) from h) fun ⟨_, n, h⟩ => c ⟨n, (isAt_congr e).mpr h⟩,
    fun h c => h fun ⟨n, h⟩ => c ⟨(θ.1, false), fun _ => Iff.rfl, show ¬¬ (false = false ∧ ∃ n, IsAt (θ.1, false) (2 * n)) from fun c => c ⟨rfl, n, h⟩⟩⟩

/-! ## R⃗ and R⃖ for this relation R: αR⃗y if y alone is a member of α -/
def refJ : den (Ty.pred2 (Ty.pred1 .ind) .ind) := plain2 (fun θ (y : Nat) => IsAt θ y) (.always fun _ _ _ _ _ r h => not_congr (not_congr (h ▸ isAt_rel r)))
def AtRel (R : Sym den (.rel K I)) : Prop := ∀ (θ : den (Ty.pred1 .ind)) (y : Nat), holds (R (Arg.app K θ) y) ↔ IsAt θ y
theorem AtRel.given {R : Sym den (.rel K I)} (hR : AtRel R) : Given (.rel K I) R refJ :=
  given_rel fun θ _ y ζ h k => (hR θ y).trans ((isAt_congr h).trans ⟨fun h c => c ((show (y : Nat) = ζ from k) ▸ h), fun h => (show (y : Nat) = ζ from k) ▸ isAt_stable h⟩)
theorem AtRel.ref : AtRel (pf2 J)⃗ := fun θ _ => eqK.trans
  ⟨fun h x => ⟨fun k => nat_stable fun c => h fun ⟨_, h1, h2⟩ => c (holds_J.mp ((h2 x).mpr ((h1 x).mp k))), fun k c => h fun ⟨_, h1, h2⟩ => (h1 x).mpr ((h2 x).mp (holds_J.mpr k)) c⟩,
    fun h c => c ⟨θ, given_app K θ, fun x => holds_J.trans (h x).symm⟩⟩
theorem AtRel.rela : AtRel (pf2 J)⃖ := fun θ _ => eqK.trans
  ⟨fun h x => ⟨fun k => nat_stable fun c => h fun ⟨_, h1, h2⟩ => c (holds_J.mp ((h2 x).mpr ((h1 x).mp k))).symm, fun k c => h fun ⟨_, h1, h2⟩ => (h1 x).mpr ((h2 x).mp (holds_J.mpr k.symm)) c⟩,
    fun h c => c ⟨θ, given_app K θ, fun x => (holds_J.trans ⟨Eq.symm, Eq.symm⟩).trans (h x).symm⟩⟩
/-- R⃗‘‘V: the classes of one number -/
def ones : den (Ty.pred1 (Ty.pred1 .ind)) := plain1 (fun θ => ∃ y, IsAt θ y) (.always fun e _ _ r => not_congr (not_congr
  ⟨fun ⟨y, h⟩ => ⟨e.to y, (isAt_rel r).mp h⟩, fun ⟨y, h⟩ => ⟨e.of y, (isAt_rel r).mpr ((e.to_of y).symm ▸ h)⟩⟩))
theorem holds_img {R : Sym den (.rel K I)} (hR : AtRel R) (γ : Sym den K) (θ : den (Ty.pred1 .ind)) :
    holds (symImg R γ (Arg.app K θ)) ↔ ¬¬ ∃ y : Nat, holds (symMem (k := I) y γ) ∧ IsAt θ y :=
  struct.holds_ex.trans (not_congr (not_congr (exists_congr fun y => struct.holds_and.trans (and_congr Iff.rfl
    ((rel_of_given hR.given (given_app K _) (given_app I y)).trans (hR θ y))))))
theorem mem_V1 (y : Nat) : holds (symMem (k := I) (V := den) y (pf V1)) := (mem_of_given (k := I) (given_app K V1) (given_app I _)).mpr fun c => c trivial
theorem given_ones {R : Sym den (.rel K I)} (hR : AtRel R) : Given (.cls K) (symImg R (pf V1)) ones := given_cls fun θ _ h => (holds_img hR _ θ).trans
  (not_congr (not_congr (exists_congr fun y => ⟨fun k => (isAt_congr h).mp k.2, fun k => ⟨mem_V1 y, (isAt_congr h).mpr k⟩⟩)))
/-- Each member of κ is R⃗‘y for some y. -/
theorem evens_sub {R : Sym den (.rel K I)} (hR : AtRel R) : holds (clsApp evens ⊂ symImg R (pf V1)) := fun θ => struct.holds_imp.mpr fun h =>
  (mem_of_given (k := K) (given_ones hR) (given_app K θ)).mpr ((holds_img hR _ θ).mpr fun c =>
    holds_evens.mp ((mem_of_given (k := K) (given_app (.cls K) evens) (given_app K θ)).mp h) fun ⟨n, h⟩ => c ⟨2 * n, mem_V1 _, h⟩)
/-- A predicative function that is true of every even number is true of an odd one. -/
theorem odd_of_even (φ : den (Ty.pred1 .ind)) (h : ∀ n, ¬¬ struct.ap1 φ (2 * n : Nat)) : ¬¬ ∃ n, ¬¬ struct.ap1 φ (2 * n + 1 : Nat) := fun c => prop1 φ fun ⟨n, i⟩ =>
  have h1 : n ≤ 2 * n := Nat.le_trans (Nat.le_add_right n n) (Nat.le_of_eq (Nat.two_mul n).symm)
  c ⟨n, (i (.swap n (2 * n) (2 * n + 1) h1 (Nat.le_succ_of_le h1)) (Nat.le_refl n) (2 * n : Nat) (2 * n + 1 : Nat) (ite_eq_left (c := 2 * n = 2 * n) rfl)).mp (h n)⟩
/-- κ is not R⃗‘‘γ, for any class γ: the members of γ would be the even numbers. -/
theorem no_evens {R : Sym den (.rel K I)} (hR : AtRel R) (γ : Sym den K) : ¬ holds (symEq (k := .cls K) (fun α => clsApp evens α) (symImg R γ)) := fun h =>
  eqKK.mp h fun ⟨_, h1, h2⟩ =>
    have e (θ : den (Ty.pred1 .ind)) : holds (clsApp evens (Arg.app K θ)) ↔ holds (symImg R γ (Arg.app K θ)) := (h1 θ).trans (h2 θ).symm
    have m (n : Nat) : ¬¬ holds (symMem (k := I) (2 * n : Nat) γ) := fun c =>
      (holds_img hR γ _).mp ((e (at_ (2 * n))).mp (holds_evens.mpr fun c => c ⟨n, isAt_at _⟩)) fun ⟨y, h, k⟩ =>
        c ((show 2 * n = y from (k (2 * n)).mp ((isAt_at _ _).mpr rfl)) ▸ h)
    m 0 fun h0 => holds_mem.mp h0 fun ⟨φ, _, hγ, _, _⟩ =>
      odd_of_even φ (fun n c => m n fun h => (hγ (2 * n : Nat)).mp ((mem_of_given hγ (given_app I _)).mp h) c) fun ⟨n, h⟩ =>
        holds_evens.mp ((e (at_ (2 * n + 1))).mpr ((holds_img hR γ _).mpr fun c => c ⟨2 * n + 1, (mem_of_given hγ (given_app I _)).mpr ((hγ (2 * n + 1 : Nat)).mpr h), isAt_at _⟩))
          fun ⟨m, k⟩ => Exchange.even_ne_odd m n ((k (2 * n + 1)).mp ((isAt_at _ _).mpr rfl)).symm
end Twofold

/-! ## ✱37·712 and ✱37·713 with functions for arguments, and without statements about classes -/
section
variable (Sf : (V : Ty → Type) → Names V → Sys V) (hS : ∀ V N, FunctionsOnly N (Sf V N))
include hS
/-- ✱37·712 `κ ⊂ R⃗‘‘β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗‘‘γ` is not a theorem for individuals where functions of individuals may be the arguments of functions, and the statements about classes
    are not granted besides. In the structure R is the relation of equals, β is universal, and κ is true of functions without the mark only: for each even number of one that is true of it
    alone. So κ!(R!(x̂, y)) is false for every y, and κ!{x̂(xRy)} is true of the even numbers, and of these no predicative function is true alone. -/
theorem not_37_712_functions_only : ¬ ∀ (V : Ty → Type) (N : Names V) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))),
    QThmWith (Sf V N) (Named N) (iff (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ γ)))) := fun h =>
  Twofold.struct.holds_ex.mp ((Twofold.struct.holds_iff.mp (Twofold.sound (hS _ _) (h Twofold.den Twofold.names Twofold.J Twofold.V1 Twofold.evens))).mp
    (Twofold.evens_sub Twofold.AtRel.ref)) fun ⟨_, h⟩ => Twofold.no_evens Twofold.AtRel.ref _ (Twofold.struct.holds_and.mp h).2
/-- ✱37·713, the same for R⃖ -/
theorem not_37_713_functions_only : ¬ ∀ (V : Ty → Type) (N : Names V) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))),
    QThmWith (Sf V N) (Named N) (iff (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ γ)))) := fun h =>
  Twofold.struct.holds_ex.mp ((Twofold.struct.holds_iff.mp (Twofold.sound (hS _ _) (h Twofold.den Twofold.names Twofold.J Twofold.V1 Twofold.evens))).mp
    (Twofold.evens_sub Twofold.AtRel.rela)) fun ⟨_, h⟩ => Twofold.no_evens Twofold.AtRel.rela _ (Twofold.struct.holds_and.mp h).2
end

/-! ## How the two are related -/
section
variable {V : Ty → Type} {S : Sys V}
/-- F!{x̂(ψx)}, the statement about the class, follows from F!(f!x̂), if f! has the values of ψ: "our derived function will be true whenever f(φẑ) is true" (p. 78). -/
theorem statement_of_function (F : V (Ty.pred1 (Ty.pred1 .ind))) (f : V (Ty.pred1 .ind)) (ψ : V .ind → QF V) :
    QThm S (imp (.all fun x => iff (.app1 f x) (ψ x)) (imp (.app1 F f) (cls ψ fun θ => .app1 F θ))) := byLogic% 10000
/-- If F! is extensional, the two are equivalent (p. 78). -/
theorem statement_iff_function (F : V (Ty.pred1 (Ty.pred1 .ind))) (f : V (Ty.pred1 .ind)) (ψ : V .ind → QF V) :
    QThm S (imp (.all fun x => iff (.app1 f x) (ψ x)) (imp (.all fun θ => .all fun χ => imp (.all fun x => iff (.app1 θ x) (.app1 χ x)) (iff (.app1 F θ) (.app1 F χ)))
      (iff (cls ψ fun θ => .app1 F θ) (.app1 F f)))) := byLogic% 10000
end
end WithoutRed
end PM

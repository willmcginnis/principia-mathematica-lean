import PM.QuantLift
import PM.Systems
import PM.Models.Finite
/-!
  A proof system with further asserted formulas, for the forms of the axiom of reducibility that PM
  compares with ✱12·1 (Introduction pp. 60–62; claims B12, B13, B14 of docs/PM_CLAIMS.md).

  `QThmWith S Ax` has every theorem of the system S (PM/Quant.lean), every formula of `Ax` as a primitive
  proposition, and the two rules of ✱10's method, ✱1·1 and ✱10·11. So `QThmWith ⟨c, false, st⟩ Ax` is the
  system without ✱12·1, ✱12·11 in which the formulas of `Ax` take their place; nothing in PM/Quant.lean
  changes. With `Ax` the instances of ✱12·1 and ✱12·11 themselves it proves exactly what
  `QThm ⟨c, true, st⟩` proves (`qthmWith_red_iff`), and `Ax` may be read as a schema: it is a set of
  formulas over the same variables.

  `Der S Ax Γ p` is a theorem of that system in which p follows from the formulas of the list Γ, as an
  iterated implication. The lemmas under it are the usual rules of natural deduction; each is a short
  derivation from ✱1·1, ✱1·3, propositions of ✱2 and ✱3, ✱10·1, ✱10·11 and ✱10·12, and they are bookkeeping,
  not propositions of PM.

  `Arity` puts a function of one argument (`Arity.one`) and a function of two (`Arity.two`) under one
  interface, so that one derivation can serve for ✱12·1 and for ✱12·11.
-/
namespace PM
open QF

/-- Asserted propositions of the system S with every formula of `Ax` as a further primitive
    proposition. -/
inductive QThmWith {V : Ty → Type} (S : Sys V) (Ax : QF V → Prop) : QF V → Prop where
  | base {p : QF V} : QThm S p → QThmWith S Ax p
  | ax {p : QF V} : Ax p → QThmWith S Ax p
  | mp {p q : QF V} : QThmWith S Ax p → QThmWith S Ax (imp p q) → QThmWith S Ax q      -- ✱1·1
  | gen {τ : Ty} {φ : V τ → QF V} : (∀ y, QThmWith S Ax (φ y)) → QThmWith S Ax (.all φ)  -- ✱10·11

variable {V : Ty → Type} {S : Sys V} {Ax : QF V → Prop}

/-- If every theorem of S and every formula of `Ax` is a theorem of S' with `Ax'`, so is every theorem of
    S with `Ax`. -/
theorem QThmWith.trans {S' : Sys V} {Ax' : QF V → Prop} (hS : ∀ p, QThm S p → QThmWith S' Ax' p)
    (hA : ∀ p, Ax p → QThmWith S' Ax' p) {p : QF V} (h : QThmWith S Ax p) : QThmWith S' Ax' p := by
  induction h with
  | base h => exact hS _ h
  | ax h => exact hA _ h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ ih => exact .gen ih

/-- If every formula of `Ax` is a theorem of S, the further primitive propositions add nothing. -/
theorem QThmWith.toQThm (hA : ∀ p, Ax p → QThm S p) {p : QF V} (h : QThmWith S Ax p) : QThm S p := by
  induction h with
  | base h => exact h
  | ax h => exact hA _ h
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen _ ih => exact .gen ih

/-- The instances of ✱12·1 and ✱12·11 (p. 174), as a set of formulas. -/
inductive RedAx : QF V → Prop where
  | one {a : Ty} (φ : V a → QF V) :
      RedAx (ex (τ := Ty.pred1 a) fun f => fiff φ fun x => .app1 f x)                          -- ✱12·1
  | two {a b : Ty} (φ : V a → V b → QF V) :
      RedAx (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (φ x y) (.app2 f x y))  -- ✱12·11

/-- A theorem of a system is one of the same system with ✱12·1 and ✱12·11. -/
theorem QThm.addRed {c : Bool} {st : Style V} {p : QF V} (h : QThm ⟨c, false, st⟩ p) :
    QThm ⟨c, true, st⟩ p :=
  QThm.mono (S := ⟨c, false, st⟩) (S' := ⟨c, true, st⟩) id (fun _ => rfl) (fun _ h => h) (fun _ h => h) h

/-- Every theorem of a system with ✱12·1 and ✱12·11 is one of the same system without them in which their
    instances are the further primitive propositions, and conversely. -/
theorem qthmWith_red_iff (c : Bool) (st : Style V) (p : QF V) :
    QThmWith ⟨c, false, st⟩ RedAx p ↔ QThm ⟨c, true, st⟩ p := by
  constructor
  · intro h
    induction h with
    | base h => exact h.addRed
    | ax h => cases h with
      | one φ => exact .red1 rfl φ
      | two φ => exact .red2 rfl φ
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
    | gen _ ih => exact .gen ih
  · intro h
    induction h with
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
    | taut p => exact .base (.taut p)
    | add p q => exact .base (.add p q)
    | perm p q => exact .base (.perm p q)
    | assoc p q r => exact .base (.assoc p q r)
    | sum p q r => exact .base (.sum p q r)
    | inst φ y => exact .base (.inst φ y)
    | gen _ ih => exact .gen ih
    | distrib p φ => exact .base (.distrib p φ)
    | compr1 hS ψ hψ => exact .base (.compr1 (S := ⟨c, false, st⟩) hS ψ hψ)
    | compr2 hS ψ hψ => exact .base (.compr2 (S := ⟨c, false, st⟩) hS ψ hψ)
    | red1 _ φ => exact .ax (.one φ)
    | red2 _ φ => exact .ax (.two φ)

/-- Soundness in a `QStruct` at its own variables: if every theorem of S is true there and every formula
    of `Ax` is, so is every theorem of S with `Ax`. -/
theorem qthmWith_sound (M : QStruct) {S : Sys M.den} {Ax : QF M.den → Prop}
    (hS : ∀ p, QThm S p → p.evalS M = true) (hA : ∀ p, Ax p → p.evalS M = true)
    {p : QF M.den} (h : QThmWith S Ax p) : p.evalS M = true := by
  induction h with
  | base h => exact hS _ h
  | ax h => exact hA _ h
  | @mp p q _ _ ih1 ih2 =>
    have h2 : (!(p.evalS M) || q.evalS M) = true := ih2
    rw [ih1] at h2; exact h2
  | gen _ ih => exact (M.hA _ _).mpr ih

/-! ## Derivations from hypotheses -/

/-- `imps [q₁, …, qₙ] p` is qₙ ⊃ (… ⊃ (q₁ ⊃ p)): the head of the list is the last hypothesis taken. -/
def QF.imps : List (QF V) → QF V → QF V
  | [], p => p
  | q :: Γ, p => QF.imps Γ (imp q p)

/-- p follows from the formulas of Γ in the system S with `Ax`. `Der S Ax (q :: Γ) p` is
    `Der S Ax Γ (imp q p)` by definition, so taking a hypothesis needs no step. -/
def Der (S : Sys V) (Ax : QF V → Prop) (Γ : List (QF V)) (p : QF V) : Prop := QThmWith S Ax (QF.imps Γ p)

namespace Der

/-- A theorem follows from any hypotheses (✱2·02). -/
theorem lift : (Γ : List (QF V)) → {p : QF V} → QThmWith S Ax p → Der S Ax Γ p
  | [], _, h => h
  | q :: Γ, _, h => lift Γ (.mp h (.base (QL.t2_02 q _)))

/-- A theorem of S follows from any hypotheses. -/
theorem thm {Γ : List (QF V)} {p : QF V} (h : QThm S p) : Der S Ax Γ p := lift Γ (.base h)

/-- ✱1·1 under hypotheses (✱2·77). -/
theorem mp : {Γ : List (QF V)} → {p q : QF V} → Der S Ax Γ (imp p q) → Der S Ax Γ p → Der S Ax Γ q
  | [], _, _, h, hp => QThmWith.mp hp h
  | r :: Γ, _, _, h, hp => mp (Γ := Γ) (mp (Γ := Γ) (thm (QL.t2_77 r _ _)) h) hp

variable {Γ : List (QF V)} {p q r : QF V}

theorem hyp : Der S Ax (p :: Γ) p := thm (Γ := Γ) (QL.t2_08 p)
theorem weak (h : Der S Ax Γ p) : Der S Ax (q :: Γ) p := mp (Γ := Γ) (thm (QL.t2_02 q p)) h
/-- The second hypothesis. -/
theorem hyp1 : Der S Ax (q :: p :: Γ) p := weak hyp
/-- The third hypothesis. -/
theorem hyp2 : Der S Ax (r :: q :: p :: Γ) p := weak hyp1

/-- Reductio (✱2·18). -/
theorem byContra (h : Der S Ax (.neg p :: Γ) p) : Der S Ax Γ p := mp (thm (QL.t2_18 p)) h
/-- ✱2·01. -/
theorem negIntro (h : Der S Ax (p :: Γ) (.neg p)) : Der S Ax Γ (.neg p) := mp (thm (QL.t2_01 p)) h
/-- ✱2·21. -/
theorem absurd (h1 : Der S Ax Γ p) (h2 : Der S Ax Γ (.neg p)) : Der S Ax Γ q :=
  mp (mp (thm (QL.t2_21 p q)) h2) h1
/-- ✱2·61. -/
theorem byCases (h1 : Der S Ax (p :: Γ) q) (h2 : Der S Ax (.neg p :: Γ) q) : Der S Ax Γ q :=
  mp (mp (thm (QL.t2_61 p q)) h1) h2
/-- ✱3·2. -/
theorem andIntro (h1 : Der S Ax Γ p) (h2 : Der S Ax Γ q) : Der S Ax Γ (QF.and p q) :=
  mp (mp (thm (QL.t3_2 p q)) h1) h2
/-- ✱3·26. -/
theorem left (h : Der S Ax Γ (QF.and p q)) : Der S Ax Γ p := mp (thm (QL.t3_26 p q)) h
/-- ✱3·27. -/
theorem right (h : Der S Ax Γ (QF.and p q)) : Der S Ax Γ q := mp (thm (QL.t3_27 p q)) h
/-- ✱2·2. -/
theorem inl (h : Der S Ax Γ p) : Der S Ax Γ (.or p q) := mp (thm (QL.t2_2 p q)) h
/-- ✱1·3. -/
theorem inr (h : Der S Ax Γ q) : Der S Ax Γ (.or p q) := mp (thm (.add p q)) h
/-- ✱3·44. -/
theorem orElim (h : Der S Ax Γ (.or p q)) (h1 : Der S Ax (p :: Γ) r) (h2 : Der S Ax (q :: Γ) r) :
    Der S Ax Γ r :=
  mp (mp (thm (QL.t3_44 r p q)) (andIntro (Γ := Γ) h1 h2)) h
/-- ✱4·01. -/
theorem iffIntro (h1 : Der S Ax (p :: Γ) q) (h2 : Der S Ax (q :: Γ) p) : Der S Ax Γ (QF.iff p q) :=
  andIntro (Γ := Γ) h1 h2
theorem iffMp (h : Der S Ax Γ (QF.iff p q)) (hp : Der S Ax Γ p) : Der S Ax Γ q := mp (left h) hp
theorem iffMpr (h : Der S Ax Γ (QF.iff p q)) (hq : Der S Ax Γ q) : Der S Ax Γ p := mp (right h) hq

/-- ✱10·11 under hypotheses (✱10·12). -/
theorem allIntro {τ : Ty} : {Γ : List (QF V)} → {φ : V τ → QF V} → (∀ x, Der S Ax Γ (φ x)) →
    Der S Ax Γ (.all φ)
  | [], _, h => QThmWith.gen h
  | r :: Γ, φ, h =>
    mp (Γ := Γ) (thm (.distrib (.neg r) φ)) (allIntro (Γ := Γ) (φ := fun x => .or (.neg r) (φ x)) h)
/-- ✱10·1. -/
theorem allElim {τ : Ty} {φ : V τ → QF V} (h : Der S Ax Γ (.all φ)) (y : V τ) : Der S Ax Γ (φ y) :=
  mp (thm (.inst φ y)) h
/-- ✱10·24. -/
theorem exIntro {τ : Ty} {φ : V τ → QF V} (y : V τ) (h : Der S Ax Γ (φ y)) : Der S Ax Γ (ex φ) :=
  negIntro (absurd (weak h) (allElim (φ := fun x => .neg (φ x)) hyp y))
/-- ✱10·23: the hypothesis φy for a real variable y. -/
theorem exElim {τ : Ty} {φ : V τ → QF V} (h : Der S Ax Γ (ex φ)) (h' : ∀ y, Der S Ax (φ y :: Γ) q) :
    Der S Ax Γ q :=
  byContra (absurd (p := .all fun x => .neg (φ x))
    (allIntro fun y => negIntro (absurd (mp (weak (weak (h' y))) hyp) hyp1)) (weak h))

end Der

/-! ## Functions of one and of two arguments together -/

-- No injectivity lemmas are generated for `Arity`: none is used, and Lean's would use `propext`.
set_option genInjectivity false in
/-- What the proofs of PM/Reducibility/ use of the functions of type ρ with arguments ι: the formula
    `app f i` saying that f holds of the arguments i, and generality over the arguments. -/
structure Arity (V : Ty → Type) (ρ : Ty) (ι : Type) where
  all : (ι → QF V) → QF V
  app : V ρ → ι → QF V
  intro : ∀ {S : Sys V} {Ax : QF V → Prop} {Γ : List (QF V)} {F : ι → QF V},
    (∀ i, Der S Ax Γ (F i)) → Der S Ax Γ (all F)
  elim : ∀ {S : Sys V} {Ax : QF V → Prop} {Γ : List (QF V)} {F : ι → QF V},
    Der S Ax Γ (all F) → ∀ i, Der S Ax Γ (F i)

/-- Functions of one argument. -/
@[reducible] def Arity.one (a : Ty) (k : Nat) : Arity V (.fn1 a k) (V a) where
  all F := .all F
  app f x := .app1 f x
  intro h := .allIntro h
  elim h x := .allElim h x

/-- Functions of two arguments. -/
@[reducible] def Arity.two (a b : Ty) (k : Nat) : Arity V (.fn2 a b k) (V a × V b) where
  all F := .all fun x => .all fun y => F (x, y)
  app f i := .app2 f i.1 i.2
  intro h := .allIntro fun x => .allIntro fun y => h (x, y)
  elim h i := match i with | (x, y) => .allElim (.allElim h x) y  -- a match, for a checker without eta for pairs

/-- `(∃f) : χ(i) . ≡ᵢ . f(i)`: some function of type ρ is formally equivalent to χ. For ρ a predicative
    type it is ✱12·1 (✱12·11) at χ. -/
@[reducible] def Arity.rep {ρ : Ty} {ι : Type} (A : Arity V ρ ι) (χ : ι → QF V) : QF V :=
  ex fun f => A.all fun i => iff (χ i) (A.app f i)

/-- χ and χ' formally equivalent, and one of them formally equivalent to a function of type ρ: so is the
    other. -/
theorem Arity.rep_congr {ρ : Ty} {ι : Type} (A : Arity V ρ ι) {Γ : List (QF V)} {χ χ' : ι → QF V}
    (h : ∀ i, Der S Ax Γ (QF.iff (χ' i) (χ i))) (hr : Der S Ax Γ (A.rep χ)) : Der S Ax Γ (A.rep χ') :=
  .exElim hr fun f => .exIntro f <| A.intro fun i =>
    have e : Der S Ax _ _ := A.elim .hyp i
    .iffIntro (.iffMp (.weak e) (.iffMp (.weak (.weak (h i))) .hyp))
      (.iffMpr (.weak (.weak (h i))) (.iffMpr (.weak e) .hyp))

/-- Every function of type ρ that holds of the arguments i holds of the arguments j. For ρ = `pred1 a` it is
    x = y (✱13·01), by definition. -/
@[reducible] def Arity.agree {ρ : Ty} {ι : Type} (A : Arity V ρ ι) (i j : ι) : QF V :=
  .all fun φ => imp (A.app φ i) (A.app φ j)

namespace Arity
variable {ρ : Ty} {ι : Type} {A : Arity V ρ ι} {Γ : List (QF V)}

/-- ✱13·15 at any arity. -/
theorem agree_refl (i : ι) : Der S Ax Γ (A.agree i i) := .allIntro fun _ => .thm (QL.t2_08 _)

/-- ✱13·101's derivation (`ident_imp_of_rep`, PM/Exotic.lean) at any type of functions: if some function
    of type ρ is formally equivalent to χ, and every function of type ρ that holds of i holds of j, then χ
    holds of j if it holds of i. Uses no rule beyond ✱1–✱11. -/
theorem respects_of_rep {χ : ι → QF V} (h : Der S Ax Γ (A.rep χ)) (i j : ι) :
    Der S Ax Γ (imp (A.agree i j) (imp (χ i) (χ j))) :=
  .exElim h fun f =>
    have e : ∀ k, Der S Ax (χ i :: A.agree i j :: _ :: Γ) (QF.iff (χ k) (A.app f k)) :=
      A.elim (.weak (.weak .hyp))
    show Der S Ax (χ i :: A.agree i j :: _ :: Γ) (χ j) from
      .iffMpr (e j) (.mp (.allElim .hyp1 f) (.iffMp (e i) .hyp))

end Arity

end PM

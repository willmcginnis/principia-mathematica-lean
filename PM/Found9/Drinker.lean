import PM.Found9.Star9_31Printed
import PM.Found9.Exch
/-!
  The drinker, with any quantifiers between its two, under the definitions as printed (readings A and
  C): ⊢ (∃c) g (c′) . χc ⊃ χc′ for every elementary function χ and every list g of quantifiers that bind
  no variable of what follows (`drinker9_printed`), given a variable of every type. The proof uses
  ✱9·1, ✱9·12, ✱9·13, the definitions ✱9·01–✱9·08 as printed (computed, `PF.orPrinted`) and elementary
  tautologies (✱1, through `elift` and the completeness of ✱1, `complete`), and no rule of the
  reading: it holds in A, and in C without ✱8·13.

  - **The base case** (`drinker_base`): only existential quantifiers between the two. ✱9·1 for the
    function constant at P = (w) : (u₁) … (uₙ) . χw, at a variable of its type, asserts P ⊃ (∃t) . P,
    which the definitions as printed write (∃w) : (∃u₁) … (∃uₙ) : (∃t) : (w′) : (u′₁) … (u′ₙ) . ∼χw ∨ χw′.
    The implication from it to the drinker is a proposition whose quantifiers ✱9·13 and ✱9·1 take one by
    one: ✱9·07 puts the drinker's (∃c) after the (w) of the negated premiss, and each (∃uᵢ) after the
    premiss's (uᵢ), and ✱9·08 puts the premiss's (∃w′) after the drinker's (c′), so c takes the value of
    w and w′ that of c′. `drinker_printed` (PM/Found9/Completeness.lean) proves, under A, the case of
    no quantifier between, χ a predicate letter, from an individual alone; here a variable of every
    type is assumed.
  - **The step** (`drinker_step`): a universal quantifier (v) after the existential ones h. ✱9·12 with
    the drinker for h as the premiss; the definitions put the premiss's (∃w′) after (v), and what is left
    after it is the same form for the quantifiers after (v), with the elementary part
    ∼(χw ⊃ χw′) added: c takes the value of w, and the induction takes w′ as its c (`drinker_gen`).
  - The general form (`drinker_gen`): if ∼(χw ⊃ χy′) ∨ M(w, y′) is asserted for all w, y′, then so is
    (∃y) h g (y′) . M(y, y′); the drinker is the case M(y, y′) = χy ⊃ χy′.

  How the drinker is used (PM/Found9/SimulDrinker.lean): to prove a proposition with (∃y) before a later
  (y′) of the same type, ✱9·12 with the drinker for some χ, whose quantifiers between its two are as
  many as, and of the kinds of, those between (∃y) and (y′): the definitions as printed put the
  drinker's (c) before (∃y), each of its quantifiers between next to the one it is matched with, the
  universal one of the two first, and its (∃c′) after (y′). So y can take the value of c, c′ that of y′,
  and the matrix gains the disjunct ∼(χc ⊃ χy′).
-/
namespace PM.F9
open PF

variable {V : Ty → Type} {S : Sys V}

/-- Quantifiers that bind no variable of what follows: `(true, τ)` is (u), `(false, τ)` is (∃u), u of
    type τ. -/
def pad : List (Bool × Ty) → PF V → PF V
  | [], X => X
  | (true, τ) :: g, X => .all (τ := τ) fun _ => pad g X
  | (false, τ) :: g, X => .ex (τ := τ) fun _ => pad g X

/-- Universal quantifiers of the given types that bind no variable of what follows. -/
def padA : List Ty → PF V → PF V
  | [], X => X
  | τ :: h, X => .all (τ := τ) fun _ => padA h X

/-- Existential quantifiers of the given types that bind no variable of what follows. -/
def padE : List Ty → PF V → PF V
  | [], X => X
  | τ :: h, X => .ex (τ := τ) fun _ => padE h X

/-- The drinker with the quantifiers g between its two: (∃c) g (c′) . χc ⊃ χc′. -/
def drinker9 {τ : Ty} (χ : V τ → EF V) (g : List (Bool × Ty)) : PF V :=
  .ex fun c => pad g (.all fun c' => .el (EF.imp (χ c) (χ c')))

theorem padE_snoc (σ : Ty) (Y : PF V) : ∀ h : List Ty,
    padE (h ++ [σ]) Y = padE h (.ex (τ := σ) fun _ => Y)
  | [] => rfl
  | τ :: h => congrArg (fun Z => PF.ex (τ := τ) fun (_ : V τ) => Z) (padE_snoc σ Y h)

theorem orEl_pad (a : EF V) (X : PF V) : ∀ g : List (Bool × Ty),
    PF.orEl a (pad g X) = pad g (PF.orEl a X)
  | [] => rfl
  | (true, τ) :: g => congrArg (fun Z => PF.all (τ := τ) fun (_ : V τ) => Z) (orEl_pad a X g)
  | (false, τ) :: g => congrArg (fun Z => PF.ex (τ := τ) fun (_ : V τ) => Z) (orEl_pad a X g)

/-- Under the definitions as printed, ⊢ (∃x) . φx gives ⊢ (∃x) . ψx when φx and ψx are, for each x,
    the same proposition (✱9·22 as a rule, with Id). -/
theorem exCongr_printed {sw : Rule} {τ : Ty} {φ ψ : V τ → PF V} (e : ∀ x, φ x = ψ x)
    (h : Thm9 S ⟨.printed, sw⟩ (.ex φ)) : Thm9 S ⟨.printed, sw⟩ (.ex ψ) :=
  Thm9.mp h (exImp_printed fun x =>
    Eq.subst (motive := fun Z => Thm9 S ⟨.printed, sw⟩ (Reading.imp ⟨.printed, sw⟩ (φ x) Z)) (e x)
      (idt (φ x)))

namespace Drinker

/-- ∼p ∨ p. -/
def tEM : F := .or (.neg (.var "p")) (.var "p")

theorem tEM_thm : Thm tEM := complete _ (by decide)

/-- ∼(∼p ∨ r) ∨ s . ⊃ . ∼(∼q ∨ r) ∨ ∼(∼p ∨ q) ∨ s. -/
def tStep : F :=
  F.imp (.or (.neg (.or (.neg (.var "p")) (.var "r"))) (.var "s"))
    (.or (.neg (.or (.neg (.var "q")) (.var "r")))
      (.or (.neg (.or (.neg (.var "p")) (.var "q"))) (.var "s")))

theorem tStep_thm : Thm tStep := complete _ (by decide)

end Drinker

open Drinker Star9_31Printed

/-- The quantifiers of a premiss's universal part, negated and before an elementary disjunct: each is
    existential and takes any value. -/
theorem drinker_inner (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) (a b m : EF V)
    (hm : Thm9 S ⟨.printed, sw⟩ (.el (.or (.neg (.or a b)) m))) :
    ∀ h : List Ty, Thm9 S ⟨.printed, sw⟩
      (PF.orPrinted (PF.neg (PF.orEl a (padA h (.el b)))) (.el m))
  | [] => hm
  | σ :: h => (hV σ).elim fun z => exI z (drinker_inner sw hV a b m hm h)

/-- The implication of `drinker_base`, its quantifiers taken one by one. -/
theorem drinker_base_aux (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (χ : V τ → EF V)
    (M : V τ → V τ → EF V)
    (hM : ∀ w y', Thm9 S ⟨.printed, sw⟩ (.el (.or (.neg (EF.imp (χ w) (χ y'))) (M w y'))))
    (h : List Ty) (w : V τ) :
    ∀ h' : List Ty, Thm9 S ⟨.printed, sw⟩
      (PF.orPrinted (PF.neg (PF.orPrinted (PF.neg (padA h' (.el (χ w))))
          (.ex fun (_ : V τ) => PF.all fun w' => padA h (.el (χ w')))))
        (padE h' (.all fun y' => .el (M w y'))))
  | [] => Thm9.gen fun _ => Thm9.gen fun y' =>
      exI y' (drinker_inner sw hV (.neg (χ w)) (χ y') (M w y') (hM w y') h)
  | _ :: h' => Thm9.gen fun z => exI z (drinker_base_aux sw hV χ M hM h w h')

/-- **The base case**: existential quantifiers between the two. ✱9·1 for the function constant at
    (w) : (u₁) … (uₙ) . χw, with ✱9·12. -/
theorem drinker_base (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (χ : V τ → EF V)
    (M : V τ → V τ → EF V)
    (hM : ∀ w y', Thm9 S ⟨.printed, sw⟩ (.el (.or (.neg (EF.imp (χ w) (χ y'))) (M w y'))))
    (h : List Ty) :
    Thm9 S ⟨.printed, sw⟩ (.ex fun y => padE h (.all fun y' => .el (M y y'))) :=
  (hV τ).elim fun x₀ =>
    Thm9.mp (Thm9.ex1 (fun (_ : V τ) => PF.all fun w => padA h (.el (χ w))) x₀)
      (Thm9.gen fun w => exI w (drinker_base_aux sw hV χ M hM h w h))

/-- The drinker for χ with existential quantifiers between its two. -/
theorem drinker_padE (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (χ : V τ → EF V)
    (h : List Ty) :
    Thm9 S ⟨.printed, sw⟩ (.ex fun c => padE h (.all fun c' => .el (EF.imp (χ c) (χ c')))) :=
  drinker_base sw hV χ (fun c c' => EF.imp (χ c) (χ c'))
    (fun w y' => elift tEM_thm (esub4 (EF.imp (χ w) (χ y')) (χ w) (χ w) (χ w))) h

/-- The implication of `drinker_step`, its quantifiers taken one by one. -/
theorem drinker_step_aux (sw : Rule) {τ : Ty} (χ : V τ → EF V) (σ : Ty)
    (g : List (Bool × Ty)) (M : V τ → V τ → EF V) (w : V τ)
    (ih : Thm9 S ⟨.printed, sw⟩ (.ex fun c' => pad g (.all fun y' =>
      .el (.or (.neg (EF.imp (χ w) (χ c'))) (M w y'))))) :
    ∀ h : List Ty, Thm9 S ⟨.printed, sw⟩
      (PF.orPrinted (PF.neg (padE h (.all fun c' => .el (EF.imp (χ w) (χ c')))))
        (padE h (.all (τ := σ) fun _ => pad g (.all fun y' => .el (M w y')))))
  | [] => Thm9.gen fun _ =>
    exCongr_printed (fun c' => (orEl_pad (.neg (EF.imp (χ w) (χ c'))) _ g).symm) ih
  | _ :: h => Thm9.gen fun z => exI z (drinker_step_aux sw χ σ g M w ih h)

/-- **The step**: a universal quantifier after existential ones. ✱9·12 with `drinker_padE` as the
    premiss. The conclusion's leading existential takes `w` from the negated premiss. After the matched
    existential prefix, ✱9·13 introduces the new dummy universal of type `σ`, and the induction
    hypothesis supplies the remaining proposition. -/
theorem drinker_step (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (χ : V τ → EF V) (σ : Ty)
    (g : List (Bool × Ty))
    (ih : ∀ M' : V τ → V τ → EF V,
      (∀ w y', Thm9 S ⟨.printed, sw⟩ (.el (.or (.neg (EF.imp (χ w) (χ y'))) (M' w y')))) →
      Thm9 S ⟨.printed, sw⟩ (.ex fun y => pad g (.all fun y' => .el (M' y y'))))
    (M : V τ → V τ → EF V)
    (hM : ∀ w y', Thm9 S ⟨.printed, sw⟩ (.el (.or (.neg (EF.imp (χ w) (χ y'))) (M w y'))))
    (h : List Ty) :
    Thm9 S ⟨.printed, sw⟩
      (.ex fun y => padE h (.all (τ := σ) fun _ => pad g (.all fun y' => .el (M y y')))) :=
  Thm9.mp (drinker_padE sw hV χ h)
    (Thm9.gen fun w => exI w (drinker_step_aux sw χ σ g M w
      (ih (fun c' y' => .or (.neg (EF.imp (χ w) (χ c'))) (M w y'))
        (fun c' y' => emp (hM w y') (elift tStep_thm (esub4 (χ w) (χ c') (χ y') (M w y'))))) h))

/-- **The drinker rule, with quantifiers that bind no variable between.** For every list g of
    quantifiers and every list h of existential ones before them, under the definitions as printed with
    any rule, given a variable of every type: if ∼(χw ⊃ χy′) ∨ M(w, y′) is asserted for all w, y′, then
    so is (∃y) h g (y′) . M(y, y′). -/
theorem drinker_gen (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (χ : V τ → EF V) :
    ∀ (g : List (Bool × Ty)) (h : List Ty) (M : V τ → V τ → EF V),
    (∀ w y', Thm9 S ⟨.printed, sw⟩ (.el (.or (.neg (EF.imp (χ w) (χ y'))) (M w y')))) →
    Thm9 S ⟨.printed, sw⟩ (.ex fun y => padE h (pad g (.all fun y' => .el (M y y'))))
  | [], h, M, hM => drinker_base sw hV χ M hM h
  | (true, σ) :: g, h, M, hM =>
    drinker_step sw hV χ σ g (fun M' hM' => drinker_gen sw hV χ g [] M' hM') M hM h
  | (false, σ) :: g, h, M, hM =>
    exCongr_printed (fun _ => padE_snoc σ _ h) (drinker_gen sw hV χ g (h ++ [σ]) M hM)

/-- **The drinker, with any quantifiers between its two**, under the definitions as printed with any
    rule of the reading (A, and C without ✱8·13), in every system, given a variable of every type:
    ⊢ (∃c) g (c′) . χc ⊃ χc′, for every elementary function χ and every list g of quantifiers that
    bind no variable of what follows. -/
theorem drinker9_printed (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (χ : V τ → EF V)
    (g : List (Bool × Ty)) : Thm9 S ⟨.printed, sw⟩ (drinker9 χ g) :=
  drinker_gen sw hV χ g [] (fun c c' => EF.imp (χ c) (χ c'))
    (fun w y' => elift tEM_thm (esub4 (EF.imp (χ w) (χ y')) (χ w) (χ w) (χ w)))

/-! ## In L, our formalization of Landini's ✱9+, with Switch -/

theorem pad_append (X : PF V) : ∀ (l₁ l₂ : List (Bool × Ty)), pad (l₁ ++ l₂) X = pad l₁ (pad l₂ X)
  | [], _ => rfl
  | (true, τ) :: l₁, l₂ =>
    congrArg (fun Z => PF.all (τ := τ) fun (_ : V τ) => Z) (pad_append X l₁ l₂)
  | (false, τ) :: l₁, l₂ =>
    congrArg (fun Z => PF.ex (τ := τ) fun (_ : V τ) => Z) (pad_append X l₁ l₂)

/-- A step of ✱8·13 under quantifiers that bind no variable of it is a step of ✱8·13. -/
theorem exchStep_pad {k₁ k₂ : Bool} {X Y : PF V} (h : ExchStep k₁ k₂ X Y) :
    ∀ pre : List (Bool × Ty), ExchStep k₁ k₂ (pad pre X) (pad pre Y)
  | [] => h
  | (true, _) :: pre => .all fun _ => exchStep_pad h pre
  | (false, _) :: pre => .ex fun _ => exchStep_pad h pre

/-- An elementary a and (c′) . b c′ under quantifiers g that bind no variable: their disjunction with
    every quantifier from the right is a merge. -/
theorem merge_el_pad (a : EF V) {τ : Ty} (b : V τ → EF V) : ∀ g : List (Bool × Ty),
    Merge (.el a) (pad g (.all fun c' => .el (b c'))) (pad g (.all fun c' => .el (.or a (b c'))))
  | [] => .allR fun c' => .el a (b c')
  | (true, _) :: g => .allR fun _ => merge_el_pad a b g
  | (false, _) :: g => .exR fun _ => merge_el_pad a b g

/-- (c′) : (∃c) . χc ⊃ χc′ with the quantifiers g before it: ✱9·13, ✱9·1 (c the c′) and Id. -/
theorem drinker_plus_start (pr : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (χ : V τ → EF V) :
    ∀ g : List (Bool × Ty), Thm9 S ⟨.plus, pr⟩
      (pad g (.all fun c' => .ex fun c => .el (EF.imp (χ c) (χ c'))))
  | [] => Thm9.gen fun c' => exI c' (eId (χ c'))
  | (true, _) :: g => Thm9.gen fun _ => drinker_plus_start pr hV χ g
  | (false, σ) :: g => (hV σ).elim fun z => exI z (drinker_plus_start pr hV χ g)

/-- The quantifier (∃c) moved to the front, past (c′) and then past each quantifier of g, under the
    quantifiers `pre`, by steps of ✱8·13, each derivable in L (`exch_plus`: the step (x)(∃y) to
    (∃y)(x) is Switch). Each step's side condition holds: ∼χc is the part with c, and χc′ with the
    quantifiers between the part with the other variable. -/
theorem drinker_plus_aux (pr : Rule) {τ : Ty} (χ : V τ → EF V) :
    ∀ (g pre : List (Bool × Ty)),
      Thm9 S ⟨.plus, pr⟩ (pad pre (pad g (.all fun c' => .ex fun c => .el (EF.imp (χ c) (χ c'))))) →
      Thm9 S ⟨.plus, pr⟩ (pad pre (.ex fun c => pad g (.all fun c' => .el (EF.imp (χ c) (χ c')))))
  | [], pre, h => exch_plus pr (exchStep_pad (ExchStep.here (k₁ := true) (k₂ := false)
      (Sep.right (fun c' => .el (χ c')) (fun c => .el (.neg (χ c))) fun _ _ => Merge.el _ _)) pre) h
  | (k, σ) :: g, pre, h => by
    have h1 := drinker_plus_aux pr χ g (pre ++ [(k, σ)])
      (by rw [pad_append]; cases k <;> exact h)
    rw [pad_append] at h1
    cases k
    · exact exch_plus pr (exchStep_pad (ExchStep.here (k₁ := false) (k₂ := false)
        (Sep.right (fun _ => pad g (.all fun c' => .el (χ c'))) (fun c => .el (.neg (χ c)))
          fun _ y => merge_el_pad (.neg (χ y)) χ g)) pre) h1
    · exact exch_plus pr (exchStep_pad (ExchStep.here (k₁ := true) (k₂ := false)
        (Sep.right (fun _ => pad g (.all fun c' => .el (χ c'))) (fun c => .el (.neg (χ c)))
          fun _ y => merge_el_pad (.neg (χ y)) χ g)) pre) h1

/-- **The drinker, with any quantifiers between its two, in L** (with Switch), in every
    system, given a variable of every type: ⊢ (∃c) g (c′) . χc ⊃ χc′, for every elementary function χ
    and every list g of quantifiers that bind no variable of what follows. -/
theorem drinker9_plus (pr : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (χ : V τ → EF V)
    (g : List (Bool × Ty)) : Thm9 S ⟨.plus, pr⟩ (drinker9 χ g) :=
  drinker_plus_aux pr χ g [] (drinker_plus_start pr hV χ g)

end PM.F9

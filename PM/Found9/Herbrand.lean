import PM.Found9.Star9_31Printed
/-!
  Herbrand disjunctions in ✱9's method, under the definitions as printed (readings A and C).

  A proposition of ✱9 whose quantifiers are all existential, (∃x₁) … (∃xₖ) . M, has instances
  M(c₁, …, cₖ), one for each choice of values. This file shows that if an elementary disjunction of
  such instances is asserted, so is the proposition (`herbrand_printed_any`): ✱9's primitive
  propositions take the disjunction of instances back to the proposition. The proof uses ✱9·1,
  ✱9·11, ✱9·12, ✱9·13, the definitions ✱9·01–✱9·08 as printed (computed, `PF.orPrinted`) and
  elementary tautologies (✱1, through `elift` and the completeness of ✱1, `complete`), and no rule of
  the reading, so it holds for the definitions as printed with any rule: in A, and in C without
  ✱8·13.

  - `Witnessing P X`: a choice of values for the existential quantifiers of X, each made after the
    quantifiers before it, such that every elementary proposition reached (each value of the
    universal quantifiers taken) satisfies P. With P "is asserted", it asserts X (`Witnessing.thm`:
    ✱9·1 at each existential quantifier, ✱9·13 at each universal one). Two such choices, one for X
    and one for Y, give one for every way of taking the quantifiers of X ∨ Y to the front
    (`Merge.witnessing`).
  - `copy_witnessing`: in E . ∨ . a ⊃ E . ∨ . b (a, b elementary), the definitions as printed put each
    universal quantifier before the existential one it is matched with (✱9·07, ✱9·08), so each
    existential quantifier can take the value of its match.
  - `absorb_printed`: E with only existential quantifiers, c one of its instances, q elementary:
    from E . ∨ . c ∨ q infer E . ∨ . q. For elementary E this is an elementary tautology. When E
    begins with an existential quantifier, ✱9·11 supplies two values for the first existential
    quantifier of the implication: the antecedent's own value (the copy) and the value that leads to c
    (the target).
  - `herbrand_printed_any`: repeated, the instances are absorbed one by one; the last step removes the
    elementary contradiction ∼(p ∨ ∼p) with which the disjunction ends (`dropBot_printed`).
-/
namespace PM.F9
open PF

variable {V : Ty → Type} {S : Sys V}

/-! ## Elementary tautologies -/

/-- ∼(p ∨ ∼p), an elementary contradiction (p the propositional letter `p`). -/
def ebot : EF V := .neg (.or (.atom "p" []) (.neg (.atom "p" [])))

/-- The elementary disjunction of a list of elementary propositions, ending with `ebot`. -/
def orList : List (EF V) → EF V
  | [] => ebot
  | c :: cs => .or c (orList cs)

namespace Herbrand

/-- (∼(p ∨ q ∨ r) ∨ p ∨ r) ∨ ∼(s ∨ q ∨ r) ∨ q ∨ r. -/
def tAbsorb : F :=
  .or (.or (.neg (.or (.var "p") (.or (.var "q") (.var "r")))) (.or (.var "p") (.var "r")))
    (.or (.neg (.or (.var "s") (.or (.var "q") (.var "r")))) (.or (.var "q") (.var "r")))

theorem tAbsorb_thm : Thm tAbsorb := complete _ (by decide)

/-- p ∨ p ∨ r . ⊃ . p ∨ r. -/
def tAbsorbEl : F :=
  F.imp (.or (.var "p") (.or (.var "p") (.var "r"))) (.or (.var "p") (.var "r"))

theorem tAbsorbEl_thm : Thm tAbsorbEl := complete _ (by decide)

/-- ∼(p ∨ ∼(q ∨ ∼q)) ∨ p. -/
def tDrop : F :=
  .or (.neg (.or (.var "p") (.neg (.or (.var "q") (.neg (.var "q")))))) (.var "p")

theorem tDrop_thm : Thm tDrop := complete _ (by decide)

end Herbrand

open Herbrand Star9_31Printed

/-! ## Choices of witnesses

  The predicates below are defined by recursion on the proposition, not as inductive families indexed
  by it, so that no proof compares constructors of `PF` (docs/KERNEL_CENSUS.md, the universe levels of
  the closure of the derivation theorems). -/

/-- `Witnessing P X`: values for the existential quantifiers of X, each chosen after the quantifiers
    before it (and so depending on their values), such that P holds of every elementary proposition
    reached, for all values of the universal quantifiers. -/
def Witnessing (P : EF V → Prop) : PF V → Prop
  | .el a => P a
  | .all φ => ∀ y, Witnessing P (φ y)
  | .ex φ => ∃ y, Witnessing P (φ y)

theorem Witnessing.mono {P Q : EF V → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {X : PF V}, Witnessing P X → Witnessing Q X
  | .el _, h => hPQ _ h
  | .all φ, h => fun y => Witnessing.mono hPQ (X := φ y) (h y)
  | .ex φ, h => match h with
    | ⟨y, hy⟩ => Exists.intro y (Witnessing.mono hPQ (X := φ y) hy)

/-- If every elementary proposition reached is asserted, X is: ✱9·13 at each universal quantifier,
    ✱9·1 and ✱9·12 at each existential one. -/
theorem Witnessing.thm {R : Reading} :
    ∀ {X : PF V}, Witnessing (fun a => Thm9 S R (.el a)) X → Thm9 S R X
  | .el _, h => h
  | .all φ, h => Thm9.gen fun y => Witnessing.thm (X := φ y) (h y)
  | .ex φ, h => match h with
    | ⟨y, hy⟩ => exI y (Witnessing.thm (X := φ y) hy)

/-- Choices for X and for Y give one for every merge of X and Y (every order of taking their
    quantifiers to the front that keeps each side's own order): each quantifier keeps its side's
    choice. -/
theorem Merge.witnessing {X Y Z : PF V} (h : Merge X Y Z) {P Q : EF V → Prop}
    (hX : Witnessing P X) (hY : Witnessing Q Y) :
    Witnessing (fun c => ∃ a b, P a ∧ Q b ∧ c = .or a b) Z := by
  induction h with
  | el a b => exact ⟨a, b, hX, hY, rfl⟩
  | allL _ ih => exact fun x => ih x (hX x) hY
  | exL _ ih =>
    match hX with
    | ⟨y, hy⟩ => exact Exists.intro y (ih y hy hY)
  | allR _ ih => exact fun y => ih y hX (hY y)
  | exR _ ih =>
    match hY with
    | ⟨y, hy⟩ => exact Exists.intro y (ih y hX hy)

/-! ## Instances -/

/-- `MatrixOf E m`: m is the matrix of E at some values of its apparent variables. -/
def MatrixOf : PF V → EF V → Prop
  | .el a, m => a = m
  | .all φ, m => ∃ y, MatrixOf (φ y) m
  | .ex φ, m => ∃ y, MatrixOf (φ y) m

/-- `IsEx E`: every quantifier of E is existential. -/
def IsEx : PF V → Prop
  | .el _ => True
  | .all _ => False
  | .ex φ => ∀ x, IsEx (φ x)

/-- `ExPath E m` holds when a sequence of choices at existential quantifiers of E reaches `.el m`
    without passing a universal quantifier. -/
def ExPath : PF V → EF V → Prop
  | .el a, m => a = m
  | .all _, _ => False
  | .ex φ, m => ∃ y, ExPath (φ y) m

/-! ## Choices for the parts of an implication, under the definitions as printed -/

/-- E . ∨ . a ⊃ E . ∨ . b, for a and b elementary: each quantifier of E is matched with its dual in
    the antecedent (the negation of E . ∨ . a, ✱9·01, ✱9·02), and ✱9·07, ✱9·08 put the universal one
    of each pair first, so each existential quantifier can take the value of its match. Every
    elementary proposition reached is ∼(m ∨ a) ∨ m ∨ b for a matrix m of E. -/
theorem copy_witnessing (a b : EF V) : ∀ E : PF V,
    Witnessing (fun w => ∃ m, MatrixOf E m ∧ w = .or (.neg (.or m a)) (.or m b))
      (PF.orPrinted (PF.neg (PF.orPrinted E (.el a))) (PF.orPrinted E (.el b)))
  | .el e => Exists.intro e ⟨rfl, rfl⟩
  | .all φ => fun x => Exists.intro x ((copy_witnessing a b (φ x)).mono
      fun _ ⟨m, hm, hw⟩ => ⟨m, Exists.intro x hm, hw⟩)
  | .ex φ => fun x => Exists.intro x ((copy_witnessing a b (φ x)).mono
      fun _ ⟨m, hm, hw⟩ => ⟨m, Exists.intro x hm, hw⟩)

/-- E . ∨ . a ⊃ E, for a elementary: as `copy_witnessing`; every elementary proposition reached is
    ∼(m ∨ a) ∨ m. -/
theorem copy_witnessing' (a : EF V) : ∀ E : PF V,
    Witnessing (fun w => ∃ m, MatrixOf E m ∧ w = .or (.neg (.or m a)) m)
      (PF.orPrinted (PF.neg (PF.orPrinted E (.el a))) E)
  | .el e => Exists.intro e ⟨rfl, rfl⟩
  | .all φ => fun x => Exists.intro x ((copy_witnessing' a (φ x)).mono
      fun _ ⟨m, hm, hw⟩ => ⟨m, Exists.intro x hm, hw⟩)
  | .ex φ => fun x => Exists.intro x ((copy_witnessing' a (φ x)).mono
      fun _ ⟨m, hm, hw⟩ => ⟨m, Exists.intro x hm, hw⟩)

/-- The negation of F . ∨ . a, F with only existential quantifiers: all its quantifiers are universal
    (✱9·02), and every elementary proposition reached is ∼(m ∨ a) for a matrix m of F. -/
theorem neg_witnessing (a : EF V) : ∀ {F : PF V}, IsEx F →
    Witnessing (fun w => ∃ m, MatrixOf F m ∧ w = .neg (.or m a)) (PF.neg (PF.orPrinted F (.el a)))
  | .el e, _ => Exists.intro e ⟨rfl, rfl⟩
  | .all _, h => h.elim
  | .ex φ, h => fun x => (neg_witnessing a (F := φ x) (h x)).mono
      fun _ ⟨m, hm, hw⟩ => ⟨m, Exists.intro x hm, hw⟩

/-- G . ∨ . b along choices at existential quantifiers of G that reach c (`ExPath G c`): every
    elementary proposition reached is c ∨ b. -/
theorem ExPath.witnessing (b : EF V) : ∀ {G : PF V} {c : EF V}, ExPath G c →
    Witnessing (· = .or c b) (PF.orPrinted G (.el b))
  | .el _, _, h => by subst h; exact rfl
  | .all _, _, h => h.elim
  | .ex φ, _, h => match h with
    | ⟨y, hy⟩ => Exists.intro y (ExPath.witnessing b (G := φ y) hy)

/-- An instance gives the proposition: from ⊢ c ∨ q, c reached from E by choices at its existential
    quantifiers (`ExPath E c`), infer ⊢ E . ∨ . q (✱9·1 and ✱9·12 at each quantifier passed). -/
theorem ExPath.start {R : Reading} : ∀ {E : PF V} {c q : EF V}, ExPath E c →
    Thm9 S R (.el (.or c q)) → Thm9 S R (PF.orPrinted E (.el q))
  | .el _, _, _, hc, h => by subst hc; exact h
  | .all _, _, _, hc, _ => hc.elim
  | .ex φ, _, _, hc, h => match hc with
    | ⟨y, hy⟩ => exI y (ExPath.start (E := φ y) hy h)

/-! ## Absorbing an instance -/

/-- **One instance absorbed.** E with only existential quantifiers, c an instance of E, q elementary:
    from ⊢ E . ∨ . c ∨ q infer ⊢ E . ∨ . q, under the definitions as printed with any rule (the proof
    uses none). For E = (∃x) . φx the implication is, by ✱9·01, ✱9·02, ✱9·07, ✱9·05,
    (x) : (∃x′) . ψ(x, x′) with ψ(x, x′) = φx . ∨ . c ∨ q : ⊃ : φx′ . ∨ . q; ✱9·13 takes x, and ✱9·11
    with ✱9·12 takes x′ to be x or the value y₀ that leads to c, from ψ(x, x) ∨ ψ(x, y₀), whose
    quantifiers take values by `copy_witnessing` (the copy) and along the instance (the target):
    every elementary proposition reached is an instance of the tautology `tAbsorb`. -/
theorem absorb_printed (sw : Rule) : ∀ {E : PF V}, IsEx E → ∀ {c q : EF V}, ExPath E c →
    Thm9 S ⟨.printed, sw⟩ (PF.orPrinted E (.el (.or c q))) →
    Thm9 S ⟨.printed, sw⟩ (PF.orPrinted E (.el q))
  | .el e, _, c, q, hc, h => by
    subst hc
    exact emp (a := .or e (.or e q)) h (elift tAbsorbEl_thm (esub4 e e q e))
  | .all _, hE, _, _, _, _ => hE.elim
  | @PF.ex _ τ φ, hφ, c, q, hc, h => match hc with
    | ⟨y₀, hy₀⟩ =>
      let ψ : V τ → V τ → PF V := fun x x' =>
        PF.orPrinted (PF.neg (PF.orPrinted (φ x) (.el (.or c q)))) (PF.orPrinted (φ x') (.el q))
      have hx : ∀ x, Thm9 S ⟨.printed, sw⟩ (PF.orPrinted (ψ x x) (ψ x y₀)) := fun x =>
        Witnessing.thm (((merge_orPrinted (ψ x x) (ψ x y₀)).witnessing
          (copy_witnessing (.or c q) q (φ x))
          ((merge_orPrinted _ _).witnessing (neg_witnessing (.or c q) (hφ x))
            (hy₀.witnessing q))).mono
          fun w ⟨a, b, ⟨m, _, ha⟩, ⟨a', b', ⟨m', _, ha'⟩, hb', hb⟩, hw⟩ => by
            subst hw; subst ha; subst hb; subst ha'; subst hb'
            exact elift tAbsorb_thm (esub4 m c q m'))
      have himp : Thm9 S ⟨.printed, sw⟩ (Reading.imp ⟨.printed, sw⟩
          (PF.orPrinted (.ex φ) (.el (.or c q))) (PF.orPrinted (.ex φ) (.el q))) :=
        Thm9.gen fun x => Thm9.mp (hx x) (Thm9.ex2 (ψ x) x y₀)
      Thm9.mp h himp

/-- The contradiction at the end removed: from ⊢ E . ∨ . ∼(p ∨ ∼p) infer ⊢ E, for every E, under the
    definitions as printed with any rule: the implication's quantifiers take values by
    `copy_witnessing'`, and every elementary proposition reached is an instance of `tDrop`. -/
theorem dropBot_printed (sw : Rule) {E : PF V}
    (h : Thm9 S ⟨.printed, sw⟩ (PF.orPrinted E (.el ebot))) : Thm9 S ⟨.printed, sw⟩ E :=
  Thm9.mp h (Witnessing.thm ((copy_witnessing' ebot E).mono fun _ ⟨m, _, hw⟩ => by
    subst hw; exact elift tDrop_thm (esub4 m (.atom "p" []) m m)))

/-- The instances of a list absorbed one by one. -/
theorem absorbAll_printed (sw : Rule) {E : PF V} (hE : IsEx E) :
    ∀ cs : List (EF V), (∀ c, c ∈ cs → ExPath E c) →
      Thm9 S ⟨.printed, sw⟩ (PF.orPrinted E (.el (orList cs))) → Thm9 S ⟨.printed, sw⟩ E
  | [], _, h => dropBot_printed sw h
  | c :: cs, hcs, h => absorbAll_printed sw hE cs (fun c' hc' => hcs c' (.tail _ hc'))
      (absorb_printed sw hE (hcs c (.head _)) h)

/-- **Herbrand disjunctions in ✱9's method.** E a proposition whose quantifiers are all existential,
    c₁, …, cₙ instances of E (n ≥ 1): from ⊢ c₁ ∨ … ∨ cₙ ∨ ∼(p ∨ ∼p) infer ⊢ E, under the definitions as
    printed with any rule (A, and C without ✱8·13): from ✱9·1, ✱9·11, ✱9·12, ✱9·13 and elementary
    tautologies. -/
theorem herbrand_printed_any (sw : Rule) {E : PF V} (hE : IsEx E) (c : EF V) (cs : List (EF V))
    (hcs : ∀ c', c' ∈ c :: cs → ExPath E c') (h : Thm9 S ⟨.printed, sw⟩ (.el (orList (c :: cs)))) :
    Thm9 S ⟨.printed, sw⟩ E :=
  absorbAll_printed sw hE cs (fun c' hc' => hcs c' (.tail _ hc'))
    ((hcs c (.head _)).start h)

end PM.F9

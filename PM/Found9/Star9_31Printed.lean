import PM.Found9.Star9
import PM.Complete
/-!
  ✱9·31 under the definitions as printed (reading A), by a route other than PM's Dem.

  PM's proof of ✱9·31 (p. 140) passes from line (3), (x) : (y) : (∃z), to line (4), (x) : (∃z) : (y),
  "by definitions", and under the definitions as printed that step is not a definitional rewrite
  (`f9_31_step`, PM/Found9/Star9.lean). This file derives the proposition itself under A from ✱9's
  primitive propositions without that step and without any rule that changes the order of quantifiers:
  only ✱9·1, ✱9·11, ✱9·12, ✱9·13 and ✱1 for elementary propositions (an elementary tautology, by
  `elift` and the completeness of ✱1, `complete`). The route was proposed in a review as an informal
  derivation; the proof below follows it.

  Under A, ✱9·31 `(∃x) . φx . ∨ . (∃x) . φx : ⊃ . (∃x) . φx` is (x) : (∃w) : (y) . ∼(φx ∨ φy) ∨ φw:
  for each real x, Q_x = (∃v) : (y) . M(x, y, v), where M(x, y, v) = ∼(φx ∨ φy) ∨ φv. Put
  H(t, w) = (φt ∨ φw) ⊃ ∼φw and K(t) = (w) . H(t, w), a function with an apparent variable.
  - ✱9·1 for K (stated for every function, as in PM's ✱9·21, line (3); PM/Found9/System.lean) gives
    P = K(x) ⊃ (∃t) . K(t), which by ✱9·01, ✱9·05 (repeated, the left side's quantifier first),
    ✱9·06 and ✱9·04 is (∃z) : (∃t) : (w) . U(z, t, w), with U(z, t, w) = ∼H(x, z) ∨ H(t, w).
  - P ⊃ Q_x is, by ✱9·01, ✱9·02, ✱9·07, ✱9·03 (repeated) and ✱9·08,
    (z) : (∃v) : (t) : (y) : (∃w) . ∼U(z, t, w) ∨ M(x, y, v). Take v = z, and write D(w) for the
    matrix ∼U(z, t, w) ∨ M(x, y, z). D(x) ∨ D(y) is an elementary tautology: if M(x, y, z) is false,
    φz is false and one of φx, φy is true, and for that argument w, H(x, z) is true and H(t, w) false.
    So ✱9·11 for the function D, with ✱9·12, gives (∃w) . D(w); ✱9·13 for y and t, ✱9·1 with v = z
    and ✱9·13 for z give P ⊃ Q_x.
  - ✱9·12 gives Q_x, and ✱9·13 for x the proposition.
  Every step is a constructor of `Thm9` other than `exch`, `switch` and `prenexSwitch`, or a lemma
  proved from those (`exI`, `elift`); the definitional steps are checked by Lean as the same
  propositions, since ✱9·01–✱9·08 are computed (`PF.orPrinted`). The proof uses no rule of the reading,
  so it holds for the definitions as printed with any rule (`f9_31_printed_any`): in A (`f9_31_printed`), and
  in C without ✱8·13. The same sequence of inferences gives the same final proposition under the definitions
  of L, our formalization of Landini's ✱9+, without Switch (`f9_31_plus_any`).
-/
namespace PM.F9
open PF

variable {V : Ty → Type} {S : Sys V} {τ : Ty}

namespace Star9_31Printed

/-- H(t, w) = (φt ∨ φw) ⊃ ∼φw. -/
abbrev H (φ : V τ → EF V) (t w : V τ) : EF V := EF.imp (.or (φ t) (φ w)) (.neg (φ w))
/-- K(t) = (w) . H(t, w). -/
abbrev K (φ : V τ → EF V) (t : V τ) : PF V := .all fun w => .el (H φ t w)
/-- M(x, y, v) = ∼(φx ∨ φy) ∨ φv, the matrix of ✱9·31 under the definitions as printed. -/
abbrev M (φ : V τ → EF V) (x y v : V τ) : EF V := .or (.neg (.or (φ x) (φ y))) (φ v)
/-- U(z, t, w) = ∼H(x, z) ∨ H(t, w), the matrix of K(x) ⊃ (∃t) . K(t). -/
abbrev U (φ : V τ → EF V) (x z t w : V τ) : EF V := .or (.neg (H φ x z)) (H φ t w)
/-- D(w) = ∼U(z, t, w) ∨ M(x, y, z). -/
abbrev D (φ : V τ → EF V) (x y z t w : V τ) : EF V := .or (.neg (U φ x z t w)) (M φ x y z)

/-- The substitution p, q, r, s ↦ the given elementary propositions (other letters ↦ p). -/
def esub4 (a b c d : EF V) : String → EF V :=
  fun s => if s = "q" then b else if s = "r" then c else if s = "s" then d else a

/-- D(x) ∨ D(y) as a formula of ✱1–✱5, with p, q, r, s for φx, φy, φz, φt. -/
def tautF : F :=
  let hF (t w : F) : F := F.imp (.or t w) (.neg w)
  let mF : F := .or (.neg (.or (.var "p") (.var "q"))) (.var "r")
  let dF (w : F) : F := .or (.neg (.or (.neg (hF (.var "p") (.var "r"))) (hF (.var "s") w))) mF
  .or (dF (.var "p")) (dF (.var "q"))

/-- D(x) ∨ D(y) is a theorem of ✱1 (a tautology; `complete`). -/
theorem tautF_thm : Thm tautF := complete _ (by decide)

end Star9_31Printed

open Star9_31Printed in
/-- ✱9·31 `⊢ :. (∃x) . φx . ∨ . (∃x) . φx : ⊃ . (∃x) . φx` under the definitions as printed, with any
    rule of the reading, which the proof does not use: from ✱9·1 (for a function with an apparent
    variable), ✱9·11, ✱9·12, ✱9·13 and an elementary tautology. -/
theorem f9_31_printed_any (sw : Rule) (φ : V τ → EF V) :
    Thm9 S ⟨.printed, sw⟩
      (Reading.imp ⟨.printed, sw⟩ (Reading.or ⟨.printed, sw⟩ (Ex φ) (Ex φ)) (Ex φ)) :=
  -- D(x) ∨ D(y), an elementary tautology (✱1)
  have h1 : ∀ x y z t : V τ, Thm9 S ⟨.printed, sw⟩ (.el (.or (D φ x y z t x) (D φ x y z t y))) :=
    fun x y z t => elift tautF_thm (esub4 (φ x) (φ y) (φ z) (φ t))
  -- ✱9·11, ✱9·12: (∃w) . D(w)
  have h2 : ∀ x y z t : V τ, Thm9 S ⟨.printed, sw⟩ (.ex fun w => .el (D φ x y z t w)) :=
    fun x y z t => Thm9.mp (h1 x y z t) (Thm9.ex2 (fun w => .el (D φ x y z t w)) x y)
  -- ✱9·13 for y and t, ✱9·1 with v = z, ✱9·13 for z: P ⊃ Q_x, by ✱9·01·02·03·07·08
  have h3 : ∀ x : V τ, Thm9 S ⟨.printed, sw⟩ (.all fun z => .ex fun v => .all fun t => .all fun y =>
      .ex fun w => .el (.or (.neg (U φ x z t w)) (M φ x y v))) :=
    fun x => Thm9.gen fun z => exI z (Thm9.gen fun t => Thm9.gen fun y => h2 x y z t)
  -- ✱9·1 for K: P = K(x) ⊃ (∃t) . K(t), which is (∃z) : (∃t) : (w) . U(z, t, w) by ✱9·01·04·05·06
  have hP : ∀ x : V τ, Thm9 S ⟨.printed, sw⟩ (.ex fun z => .ex fun t => .all fun w => .el (U φ x z t w)) :=
    fun x => Thm9.ex1 (K φ) x
  -- ✱9·12: Q_x = (∃v) : (y) . M(x, y, v)
  have h4 : ∀ x : V τ, Thm9 S ⟨.printed, sw⟩ (.ex fun v => .all fun y => .el (M φ x y v)) :=
    fun x => Thm9.mp (q := .ex fun v => .all fun y => .el (M φ x y v)) (hP x) (h3 x)
  -- ✱9·13 for x: (x) : (∃w) : (y) . ∼(φx ∨ φy) ∨ φw, which is ✱9·31 by ✱9·02·03·05·06·07
  Thm9.gen h4

/-- ✱9·31 under the definitions as printed (reading A), stated as `f9_31_russell` states it for C:
    derived from ✱9's primitive propositions, without ✱8·13 or any other rule that changes the order
    of quantifiers. -/
theorem f9_31_printed (φ : V τ → EF V) :
    Thm9 S Reading.printed
      (Reading.printed.imp (Reading.printed.or (Ex φ) (Ex φ)) (Ex φ)) :=
  f9_31_printed_any .basic φ

open Star9_31Printed in
/-- ✱9·31 under L's definitions, for any `sw`, by the same sequence of inferences as under A. The
    proof uses no exchange rule. -/
theorem f9_31_plus_any (sw : Rule) (φ : V τ → EF V) :
    Thm9 S ⟨.plus, sw⟩
      (Reading.imp ⟨.plus, sw⟩ (Reading.or ⟨.plus, sw⟩ (Ex φ) (Ex φ)) (Ex φ)) :=
  have h1 : ∀ x y z t : V τ, Thm9 S ⟨.plus, sw⟩ (.el (.or (D φ x y z t x) (D φ x y z t y))) :=
    fun x y z t => elift tautF_thm (esub4 (φ x) (φ y) (φ z) (φ t))
  have h2 : ∀ x y z t : V τ, Thm9 S ⟨.plus, sw⟩ (.ex fun w => .el (D φ x y z t w)) :=
    fun x y z t => Thm9.mp (h1 x y z t) (Thm9.ex2 (fun w => .el (D φ x y z t w)) x y)
  have h3 : ∀ x : V τ, Thm9 S ⟨.plus, sw⟩ (.all fun z => .ex fun v => .all fun t => .all fun y =>
      .ex fun w => .el (.or (.neg (U φ x z t w)) (M φ x y v))) :=
    fun x => Thm9.gen fun z => exI z (Thm9.gen fun t => Thm9.gen fun y => h2 x y z t)
  have hP : ∀ x : V τ, Thm9 S ⟨.plus, sw⟩ (.ex fun z => .ex fun t => .all fun w => .el (U φ x z t w)) :=
    fun x => Thm9.ex1 (K φ) x
  have h4 : ∀ x : V τ, Thm9 S ⟨.plus, sw⟩ (.ex fun v => .all fun y => .el (M φ x y v)) :=
    fun x => Thm9.mp (q := .ex fun v => .all fun y => .el (M φ x y v)) (hP x) (h3 x)
  Thm9.gen h4

end PM.F9

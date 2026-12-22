import PM.Found9.Simul
import PM.Found9.DrinkerTactic
/-!
  PM's claim on p. 142, for one apparent variable in each letter: each of p, q, r in ✱1·2–✱1·6
  elementary, (x) . φx or (∃x) . φx with φ elementary (`OneVar`, PM/Found9/Simul.lean), 70
  combinations besides the five all-elementary ones. Here all 70 are proved, given a variable of every type:
  - under the definitions as printed with any rule of the reading (`PrintedDrinker.t1_2` …
    `PrintedDrinker.t1_6`): in A, including the 19 combinations that the search of Simul.lean
    (`search9`) leaves open there, and in C without ✱8·13, including the 5 that the search with ✱8·13
    (`search9r`) leaves open;
  - under the definitions of L, our formalization of Landini's ✱9+, with Switch (`WithSwitchDrinker.t1_2`
    … `WithSwitchDrinker.t1_6`), including the 7 that the search with Switch (`search9s`) leaves open
    (`WithSwitchDrinker.t1_5_axa`, `t1_6_aaa` …).
  Under B, the alternative convention, the 3 combinations left open in Simul.lean are proved as instances of
  `rep_all` (PM/Found9/RepAll.lean), given a variable of every type, and the method below is not used
  there: under B's convention the negated drinker's (∃c′) comes before the
  conclusion's first existential quantifier, and so before the later universal one whose variable the
  method gives c′ (PM/Found9/DrinkerTactic.lean handles the definitions as printed and L's only).
  As `Rep` restricted to such letters, the
  same results are `rep_oneVar_printed` and `rep_oneVar_plus` (PM/Found9/RepOneVar.lean).

  The proofs: the searches of Simul.lean where they succeed (`search9`; in L also `search9s`); ✱1·2
  `x`, which is ✱9·31, by its derivation without a rule that changes the order of quantifiers
  (`f9_31_printed_any`, `f9_31_plus_any`); otherwise `search9d` (PM/Found9/DrinkerTactic.lean), which
  adds ✱9·12 with a drinker (∃c) g (c′) . χc ⊃ χc′ as the premiss (`drinker9_printed`, `drinker9_plus`,
  PM/Found9/Drinker.lean), χ the function of one of the letters or its negation. In each combination
  left open, the definitions put an existential quantifier before a later universal one of the same
  type (Simul.lean); the drinker supplies a value for it, chosen before that universal quantifier, of
  which χ implies χ of the later variable. Checks/Star9Readings.lean measures, for each combination,
  how many drinkers its proof uses.

  Under the definitions as printed none of these proofs uses ✱8·13, Switch or the prenex Switch: the
  theorems are stated for any rule `sw`, so in C, where the search of Simul.lean takes 14 combinations
  with ✱8·13, they give all 70 without it. In L the drinker is proved with Switch (`drinker9_plus`).
-/
namespace PM.F9
open PF

variable {V : Ty → Type} {S : Sys V}

namespace PrintedDrinker

def open1_2 : List (List Char) := []
def open1_3 : List (List Char) := []
def open1_4 : List (List Char) := []
def open1_5 : List (List Char) := []
def open1_6 : List (List Char) := []

/-- ✱1·2 `⊢ : p ∨ p . ⊃ . p` for p elementary, (x) . φx or (∃x) . φx (the last is ✱9·31, by its
    derivation without a rule, `f9_31_printed_any`), under the definitions as printed with any rule. -/
theorem t1_2 (sw : Rule) (p : PF V) (hp : OneVar p) (_ : open1_2.contains [form p] = false) :
    Thm9 S ⟨.printed, sw⟩ ((e1_2 p).read .printed) := by
  cases hp with
  | el e => search9
  | all φ => search9
  | ex φ => exact f9_31_printed_any sw φ

/-- ✱1·3 `⊢ : q . ⊃ . p ∨ q`, under the definitions as printed with any rule, given a variable of
    every type. -/
theorem t1_3 (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) (p q : PF V) (hp : OneVar p) (hq : OneVar q)
    (_ : open1_3.contains [form p, form q] = false) :
    Thm9 S ⟨.printed, sw⟩ ((e1_3 p q).read .printed) := by
  cases hp <;> cases hq <;> first | (search9; done) | search9d hV

/-- ✱1·4 `⊢ : p ∨ q . ⊃ . q ∨ p`, under the definitions as printed with any rule, given a variable
    of every type. -/
theorem t1_4 (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) (p q : PF V) (hp : OneVar p) (hq : OneVar q)
    (_ : open1_4.contains [form p, form q] = false) :
    Thm9 S ⟨.printed, sw⟩ ((e1_4 p q).read .printed) := by
  cases hp <;> cases hq <;> first | (search9; done) | search9d hV

/-- ✱1·5 `⊢ : p ∨ (q ∨ r) . ⊃ . q ∨ (p ∨ r)`, under the definitions as printed with any rule, given a
    variable of every type. -/
theorem t1_5 (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) (p q r : PF V) (hp : OneVar p) (hq : OneVar q)
    (hr : OneVar r) (_ : open1_5.contains [form p, form q, form r] = false) :
    Thm9 S ⟨.printed, sw⟩ ((e1_5 p q r).read .printed) := by
  cases hp <;> cases hq <;> cases hr <;> first | (search9; done) | search9d hV

/-- ✱1·6 `⊢ : q ⊃ r . ⊃ : p ∨ q . ⊃ . p ∨ r`, under the definitions as printed with any rule, given a
    variable of every type. -/
theorem t1_6 (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) (p q r : PF V) (hp : OneVar p) (hq : OneVar q)
    (hr : OneVar r) (_ : open1_6.contains [form p, form q, form r] = false) :
    Thm9 S ⟨.printed, sw⟩ ((e1_6 p q r).read .printed) := by
  cases hp <;> cases hq <;> cases hr <;> first | (search9; done) | search9d hV

end PrintedDrinker

namespace WithSwitchDrinker

def open1_2 : List (List Char) := []
def open1_3 : List (List Char) := []
def open1_4 : List (List Char) := []
def open1_5 : List (List Char) := []
def open1_6 : List (List Char) := []

/-- ✱1·5 `axa` in L, which the search with Switch (`search9s`) leaves open
    (`WithSwitch.open1_5`): with drinkers (`drinker9_plus`). -/
theorem t1_5_axa (pr : Rule) (hV : ∀ τ, Nonempty (V τ))
    {τ₁ τ₂ τ₃ : Ty} (φ : V τ₁ → EF V) (ψ : V τ₂ → EF V) (χ : V τ₃ → EF V) :
    Thm9 S ⟨.plus, pr⟩ ((e1_5 (.all fun x => .el (φ x))
      (.ex fun x => .el (ψ x))
      (.all fun x => .el (χ x))).read .plus) := by
  search9d hV

/-- ✱1·6 `aaa` in L, which the search with Switch (`search9s`) leaves open
    (`WithSwitch.open1_6`): with drinkers (`drinker9_plus`). -/
theorem t1_6_aaa (pr : Rule) (hV : ∀ τ, Nonempty (V τ))
    {τ₁ τ₂ τ₃ : Ty} (φ : V τ₁ → EF V) (ψ : V τ₂ → EF V) (χ : V τ₃ → EF V) :
    Thm9 S ⟨.plus, pr⟩ ((e1_6 (.all fun x => .el (φ x))
      (.all fun x => .el (ψ x))
      (.all fun x => .el (χ x))).read .plus) := by
  search9d hV

/-- ✱1·6 `axa` in L, which the search with Switch (`search9s`) leaves open
    (`WithSwitch.open1_6`): with drinkers (`drinker9_plus`). -/
theorem t1_6_axa (pr : Rule) (hV : ∀ τ, Nonempty (V τ))
    {τ₁ τ₂ τ₃ : Ty} (φ : V τ₁ → EF V) (ψ : V τ₂ → EF V) (χ : V τ₃ → EF V) :
    Thm9 S ⟨.plus, pr⟩ ((e1_6 (.all fun x => .el (φ x))
      (.ex fun x => .el (ψ x))
      (.all fun x => .el (χ x))).read .plus) := by
  search9d hV

/-- ✱1·6 `axx` in L, which the search with Switch (`search9s`) leaves open
    (`WithSwitch.open1_6`): with drinkers (`drinker9_plus`). -/
theorem t1_6_axx (pr : Rule) (hV : ∀ τ, Nonempty (V τ))
    {τ₁ τ₂ τ₃ : Ty} (φ : V τ₁ → EF V) (ψ : V τ₂ → EF V) (χ : V τ₃ → EF V) :
    Thm9 S ⟨.plus, pr⟩ ((e1_6 (.all fun x => .el (φ x))
      (.ex fun x => .el (ψ x))
      (.ex fun x => .el (χ x))).read .plus) := by
  search9d hV

/-- ✱1·6 `xae` in L, which the search with Switch (`search9s`) leaves open
    (`WithSwitch.open1_6`): with drinkers (`drinker9_plus`). -/
theorem t1_6_xae (pr : Rule) (hV : ∀ τ, Nonempty (V τ))
    {τ₁ τ₂ : Ty} (φ : V τ₁ → EF V) (ψ : V τ₂ → EF V) (c : EF V) :
    Thm9 S ⟨.plus, pr⟩ ((e1_6 (.ex fun x => .el (φ x))
      (.all fun x => .el (ψ x))
      (.el c)).read .plus) := by
  search9d hV

/-- ✱1·6 `xax` in L, which the search with Switch (`search9s`) leaves open
    (`WithSwitch.open1_6`): with drinkers (`drinker9_plus`). -/
theorem t1_6_xax (pr : Rule) (hV : ∀ τ, Nonempty (V τ))
    {τ₁ τ₂ τ₃ : Ty} (φ : V τ₁ → EF V) (ψ : V τ₂ → EF V) (χ : V τ₃ → EF V) :
    Thm9 S ⟨.plus, pr⟩ ((e1_6 (.ex fun x => .el (φ x))
      (.all fun x => .el (ψ x))
      (.ex fun x => .el (χ x))).read .plus) := by
  search9d hV

/-- ✱1·6 `xxx` in L, which the search with Switch (`search9s`) leaves open
    (`WithSwitch.open1_6`): with drinkers (`drinker9_plus`). -/
theorem t1_6_xxx (pr : Rule) (hV : ∀ τ, Nonempty (V τ))
    {τ₁ τ₂ τ₃ : Ty} (φ : V τ₁ → EF V) (ψ : V τ₂ → EF V) (χ : V τ₃ → EF V) :
    Thm9 S ⟨.plus, pr⟩ ((e1_6 (.ex fun x => .el (φ x))
      (.ex fun x => .el (ψ x))
      (.ex fun x => .el (χ x))).read .plus) := by
  search9d hV

/-- ✱1·2 `⊢ : p ∨ p . ⊃ . p` for p elementary, (x) . φx or (∃x) . φx (the last is ✱9·31, by its
    derivation without Switch, `f9_31_plus_any`), under L's definitions with any rule. -/
theorem t1_2 (pr : Rule) (p : PF V) (hp : OneVar p) (_ : open1_2.contains [form p] = false) :
    Thm9 S ⟨.plus, pr⟩ ((e1_2 p).read .plus) := by
  cases hp with
  | el e => search9
  | all φ => search9
  | ex φ => exact f9_31_plus_any pr φ

/-- ✱1·3 `⊢ : q . ⊃ . p ∨ q`, under L's definitions with any rule (Switch is a rule of every
    reading with them), given a variable of every type. -/
theorem t1_3 (pr : Rule) (hV : ∀ τ, Nonempty (V τ)) (p q : PF V) (hp : OneVar p) (hq : OneVar q)
    (_ : open1_3.contains [form p, form q] = false) :
    Thm9 S ⟨.plus, pr⟩ ((e1_3 p q).read .plus) := by
  cases hp <;> cases hq <;> first | (search9; done) | (search9s; done) | search9d hV

/-- ✱1·4 `⊢ : p ∨ q . ⊃ . q ∨ p`, under L's definitions with any rule. -/
theorem t1_4 (pr : Rule) (p q : PF V) (hp : OneVar p) (hq : OneVar q)
    (_ : open1_4.contains [form p, form q] = false) :
    Thm9 S ⟨.plus, pr⟩ ((e1_4 p q).read .plus) := by
  cases hp <;> cases hq <;> first | (search9; done) | search9s

/-- ✱1·5 `⊢ : p ∨ (q ∨ r) . ⊃ . q ∨ (p ∨ r)`, under L's definitions with any rule, given a variable
    of every type. -/
theorem t1_5 (pr : Rule) (hV : ∀ τ, Nonempty (V τ)) (p q r : PF V) (hp : OneVar p) (hq : OneVar q)
    (hr : OneVar r) (_ : open1_5.contains [form p, form q, form r] = false) :
    Thm9 S ⟨.plus, pr⟩ ((e1_5 p q r).read .plus) := by
  cases hp <;> cases hq <;> cases hr <;> first
    | (search9; done)
    | (search9s; done)
    | exact t1_5_axa pr hV ..

/-- ✱1·6 `⊢ : q ⊃ r . ⊃ : p ∨ q . ⊃ . p ∨ r`, under L's definitions with any rule, given a variable
    of every type. -/
theorem t1_6 (pr : Rule) (hV : ∀ τ, Nonempty (V τ)) (p q r : PF V) (hp : OneVar p) (hq : OneVar q)
    (hr : OneVar r) (_ : open1_6.contains [form p, form q, form r] = false) :
    Thm9 S ⟨.plus, pr⟩ ((e1_6 p q r).read .plus) := by
  cases hp <;> cases hq <;> cases hr <;> first
    | (search9; done)
    | (search9s; done)
    | exact t1_6_aaa pr hV ..
    | exact t1_6_axa pr hV ..
    | exact t1_6_axx pr hV ..
    | exact t1_6_xae pr hV ..
    | exact t1_6_xax pr hV ..
    | exact t1_6_xxx pr hV ..

end WithSwitchDrinker

end PM.F9

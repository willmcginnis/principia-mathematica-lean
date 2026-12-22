import PM.Found9.Equiv
/-!
  `Rep` and the prenex Switch.

  `Rep S R` (PM/Found9/FromStar10.lean) is ✱1·2–✱1·6 for every ✱9 proposition under the reading R:
  the conclusion PM draws on p. 142 ("the propositions of ✱1—✱5 hold when p, q, r are replaced by
  propositions containing any number of apparent variables"). This file proves, for every system S and
  every reading R, given a variable of every type, that `Rep S R` holds exactly when the prenex Switch
  is admissible in R: whenever X and Y are two prenex forms of one expression (`Prenex`), ⊢ X gives
  ⊢ Y (`PrenexAdm`, `rep_iff_prenexAdm`).

  - **From the prenex Switch to `Rep`** (`rep_of_prenexAdm`). Here and below, "given the prenex
    Switch" means given that it is admissible in R (`hA : PrenexAdm S R`), whatever R's own rule. By
    induction on the propositions put for p, q and r, one letter after another. For elementary letters
    the instance is a primitive proposition of `Thm9`. For a letter (x) . φx or (∃x) . φx, each of its
    occurrences in the expression of ✱1·k (`rep1_2E` … `rep1_6E`) stands under ∼ and ∨ only, and its
    quantifier, taken to the front of the whole expression, gives a prenex form of the expression
    (`Pull`): of the same kind for an occurrence that is positive, of the other kind for one that is
    negative. In ✱1·3–✱1·6 each letter occurs once positively and once negatively, except p in ✱1·3,
    which occurs once, positively. Of the two quantifiers, the universal one is taken first, by ✱9·13;
    the existential one then takes its variable, by ✱9·1 and ✱9·12, and what is left is the same ✱1·k
    with φx in place of the letter, which the induction gives (`open_lin`). p in ✱1·3 is taken by
    ✱9·13, or, if its quantifier is existential, by ✱9·1 at a variable of its type: that is where this
    direction uses a variable of every type (`open_pos`). In ✱1·2, p ∨ p . ⊃ . p, p occurs twice
    negatively and once positively. For (x) . φx, ✱9·13 takes the consequent's (x), and the
    antecedent's two (∃x) take its variable. For (∃x) . φx no induction is needed: ✱9·11,
    φx ∨ φy . ⊃ . (∃z) . φz, the primitive proposition PM's proof of ✱9·31 starts from, with ✱9·13 for
    y and for x, gives a prenex form of the expression (`taut_step`). At each step the prenex Switch,
    admissible by assumption, takes the prenex form reached to the proposition the definitions make of
    the expression.
  - **From `Rep` to the prenex Switch** (`prenexAdm_of_rep`): a ✱9 theorem X is a ✱10 theorem
    (`thm9_toQ`); in ✱10 any two prenex forms of one expression are equivalent (`switch_q10`), so the
    other form Y is a ✱10 theorem; given `Rep`, the ✱9 proposition for which it stands is a ✱9 theorem
    (`qthm_toF9`), and it implies Y in ✱9 (`Rep.back`: it is Y with ∼∼ before what stands under each
    existential quantifier, which ✱2·14 and ✱9·22 as a rule remove).

  Consequences:
  - with the prenex Switch (R5 in docs/REPAIRS.md), under each choice of definitions for ∨, `Rep` holds given a
    variable of every type (`rep_prenex`), so the agreement of ✱9's method and ✱10's (p. 144) rests
    on that assumption alone (`star9_iff_star10_prenex`);
  - in C, given a variable of every type, `Rep` holds exactly when C proves every theorem of the
    definitions as printed with the prenex Switch (`rep_russell_iff`); in A, L and B, given that
    assumption, exactly when the reading proves every theorem of its definitions with the prenex Switch
    (`rep_iff_ofPrenex`). Every reading does, given that assumption (`rep_all`,
    PM/Found9/RepAll.lean).
-/
namespace PM.F9
open PF

variable {V : Ty → Type} {S : Sys V} {R : Reading}

/-- **The prenex Switch is admissible** in the reading R of the system S: if X and Y are two prenex
    forms of one expression, ⊢ X gives ⊢ Y. With the prenex Switch it is a primitive rule
    (`prenexAdm_prenex`). -/
def PrenexAdm (S : Sys V) (R : Reading) : Prop :=
  ∀ (t : PE V) (X Y : PF V), Prenex t X → Prenex t Y → Thm9 S R X → Thm9 S R Y

/-- With the prenex Switch (R5), under any definitions of ∨, it is admissible: it is a primitive rule. -/
theorem prenexAdm_prenex (d : Defs) : PrenexAdm S ⟨d, .prenex⟩ :=
  fun _ _ _ hX hY h => Thm9.prenexSwitch rfl hX hY h

/-! ## Taking the quantifier of one occurrence to the front -/

/-- The kind of an occurrence's quantifier once it is at the front: the same for an occurrence that is
    positive (b = true), the other for one that is negative. -/
def flipIf : Bool → Bool → Bool
  | true, k => k
  | false, k => !k

/-- For a context C with one occurrence of X, under ∼ and ∨ only, positive (b = true) or negative
    (b = false), `Pull d C b` states this property of quantifier movement: for (x) . φx or (∃x) . φx
    in X's place (`PF.qu k φ`), the quantifier taken to the front, of the same kind if b = true and of
    the other if b = false, over the proposition the definitions d make of C (φx), is a prenex form of
    the expression. The definition does not check the one occurrence; `Pull.hole`, `Pull.negT`,
    `Pull.negF`, `Pull.orL` and `Pull.orR` establish the property for such contexts. -/
def Pull (d : Defs) (C : PF V → PE V) (b : Bool) : Prop :=
  ∀ (k : Bool) {τ : Ty} (φ : V τ → PF V),
    Prenex (C (PF.qu k φ)) (PF.qu (flipIf b k) fun z => (C (φ z)).read d)

/-- The occurrence is the whole expression. -/
theorem Pull.hole (d : Defs) : Pull d (fun X : PF V => .pf X) true := fun k _ φ => by
  cases k
  · exact Prenex.pf (PF.ex φ)
  · exact Prenex.pf (PF.all φ)

/-- Under ∼, a positive occurrence becomes negative (✱9·01, ✱9·02). -/
theorem Pull.negT {d : Defs} {C : PF V → PE V} (h : Pull d C true) :
    Pull d (fun X => .neg (C X)) false := fun k _ φ => by
  have h1 := Prenex.neg (h k φ)
  cases k <;> exact h1

/-- Under ∼, a negative occurrence becomes positive. -/
theorem Pull.negF {d : Defs} {C : PF V → PE V} (h : Pull d C false) :
    Pull d (fun X => .neg (C X)) true := fun k _ φ => by
  have h1 := Prenex.neg (h k φ)
  cases k <;> exact h1

/-- In the left disjunct: its quantifier is taken out first. -/
theorem Pull.orL {d : Defs} {C : PF V → PE V} {b : Bool} (t : PE V) (h : Pull d C b) :
    Pull d (fun X => .or (C X) t) b := fun k _ φ =>
  .or (h k φ) (prenex_read d t) (Merge.quL (flipIf b k) fun _ => merge_disj d _ _)

/-- In the right disjunct. -/
theorem Pull.orR {d : Defs} {C : PF V → PE V} {b : Bool} (s : PE V) (h : Pull d C b) :
    Pull d (fun X => .or s (C X)) b := fun k _ φ =>
  .or (prenex_read d s) (h k φ) (Merge.quR (flipIf b k) fun _ => merge_disj d _ _)

/-! ## One letter opened -/

/-- A letter with one negative occurrence (the first argument of E) and one positive (the second),
    given the prenex Switch: if ✱1·k holds with φz in its place, for every z, it holds with
    (x) . φx or (∃x) . φx. The universal quantifier of the two occurrences is taken first (✱9·13); the
    existential one takes its variable (✱9·1, ✱9·12). -/
theorem open_lin (hA : PrenexAdm S R) {E : PF V → PF V → PE V}
    (hn : ∀ Y, Pull R.defs (fun X => E X Y) false) (hp : ∀ X, Pull R.defs (fun Y => E X Y) true)
    (k : Bool) {τ : Ty} (φ : V τ → PF V) (h : ∀ z, Thm9 S R ((E (φ z) (φ z)).read R.defs)) :
    Thm9 S R ((E (PF.qu k φ) (PF.qu k φ)).read R.defs) := by
  cases k
  · have h1 : ∀ x, Thm9 S R ((E (φ x) (PF.ex φ)).read R.defs) := fun x =>
      hA _ _ _ (hp (φ x) false φ) (prenex_read _ _)
        (exI (φ := fun z => (E (φ x) (φ z)).read R.defs) x (h x))
    exact hA _ _ _ (hn (PF.ex φ) false φ) (prenex_read _ _) (Thm9.gen h1)
  · have h1 : ∀ z, Thm9 S R ((E (PF.all φ) (φ z)).read R.defs) := fun z =>
      hA _ _ _ (hn (φ z) true φ) (prenex_read _ _)
        (exI (φ := fun x => (E (φ x) (φ z)).read R.defs) z (h z))
    exact hA _ _ _ (hp (PF.all φ) true φ) (prenex_read _ _) (Thm9.gen h1)

/-- A letter with one occurrence, positive (p in ✱1·3), given the prenex Switch and a variable of
    every type: a universal quantifier is taken by ✱9·13, an existential one by ✱9·1 at a variable of
    its type. -/
theorem open_pos (hA : PrenexAdm S R) (hV : ∀ τ, Nonempty (V τ)) {E : PF V → PE V}
    (hp : Pull R.defs E true) (k : Bool) {τ : Ty} (φ : V τ → PF V)
    (h : ∀ z, Thm9 S R ((E (φ z)).read R.defs)) : Thm9 S R ((E (PF.qu k φ)).read R.defs) := by
  cases k
  · exact (hV τ).elim fun z => hA _ _ _ (hp false φ) (prenex_read _ _)
      (exI (φ := fun z => (E (φ z)).read R.defs) z (h z))
  · exact hA _ _ _ (hp true φ) (prenex_read _ _) (Thm9.gen h)

/-! ## The expressions of ✱1·2–✱1·6, each occurrence of a letter apart

  Each is a function of the propositions in the places of the occurrences; `read` of it, with p, q, r
  in their places, is the proposition `Rep` states (by ✱1·01 and the reading's ∨). -/

/-- ✱1·2 `p ∨ p . ⊃ . p`: two negative occurrences of p, then a positive one. -/
abbrev rep1_2E (a₁ a₂ b : PF V) : PE V := PE.imp (.or (.pf a₁) (.pf a₂)) (.pf b)

/-- ✱1·3 `q . ⊃ . p ∨ q`: q negative, p positive, q positive. -/
abbrev rep1_3E (b₁ a b₂ : PF V) : PE V := PE.imp (.pf b₁) (.or (.pf a) (.pf b₂))

/-- ✱1·4 `p ∨ q . ⊃ . q ∨ p`: p, q negative; q, p positive. -/
abbrev rep1_4E (a₁ b₁ b₂ a₂ : PF V) : PE V := PE.imp (.or (.pf a₁) (.pf b₁)) (.or (.pf b₂) (.pf a₂))

/-- ✱1·5 `p ∨ (q ∨ r) . ⊃ . q ∨ (p ∨ r)`: p, q, r negative; q, p, r positive. -/
abbrev rep1_5E (a₁ b₁ c₁ b₂ a₂ c₂ : PF V) : PE V :=
  PE.imp (.or (.pf a₁) (.or (.pf b₁) (.pf c₁))) (.or (.pf b₂) (.or (.pf a₂) (.pf c₂)))

/-- ✱1·6 `q ⊃ r . ⊃ : p ∨ q . ⊃ . p ∨ r`: q positive, r negative (in the antecedent); p, q negative;
    p, r positive. -/
abbrev rep1_6E (b₁ c₁ a₁ b₂ a₂ c₂ : PF V) : PE V :=
  PE.imp (PE.imp (.pf b₁) (.pf c₁)) (PE.imp (.or (.pf a₁) (.pf b₂)) (.or (.pf a₂) (.pf c₂)))

/-! ## ✱1·2 -/

/-- ✱1·2 for (x) . φx from ✱1·2 for each φz, and for (∃x) . φx outright, given the prenex Switch.
    For (∃x) . φx, ✱9·11, `φx ∨ φy . ⊃ . (∃z) . φz`, with ✱9·13 for y and x, is a prenex form of the
    expression, as in PM's proof of ✱9·31. -/
theorem taut_step (hA : PrenexAdm S R) (k : Bool) {τ : Ty} (φ : V τ → PF V)
    (h : ∀ z, Thm9 S R ((rep1_2E (φ z) (φ z) (φ z)).read R.defs)) :
    Thm9 S R ((rep1_2E (PF.qu k φ) (PF.qu k φ) (PF.qu k φ)).read R.defs) := by
  have p₁ : ∀ Y Z : PF V, Pull R.defs (fun X => rep1_2E X Y Z) false := fun Y Z =>
    Pull.orL (.pf Z) (Pull.negT (Pull.orL (.pf Y) (Pull.hole _)))
  have p₂ : ∀ X Z : PF V, Pull R.defs (fun Y => rep1_2E X Y Z) false := fun X Z =>
    Pull.orL (.pf Z) (Pull.negT (Pull.orR (.pf X) (Pull.hole _)))
  have p₃ : ∀ X Y : PF V, Pull R.defs (fun Z => rep1_2E X Y Z) true := fun X Y =>
    Pull.orR (.neg (.or (.pf X) (.pf Y))) (Pull.hole _)
  cases k
  · have h1 : ∀ x, Thm9 S R ((rep1_2E (φ x) (PF.ex φ) (PF.ex φ)).read R.defs) := fun x =>
      hA _ _ _ (p₂ (φ x) (PF.ex φ) false φ) (prenex_read _ _)
        (Thm9.gen fun y => Thm9.ex2 φ x y)
    exact hA _ _ _ (p₁ (PF.ex φ) (PF.ex φ) false φ) (prenex_read _ _) (Thm9.gen h1)
  · have h1 : ∀ z, Thm9 S R ((rep1_2E (φ z) (PF.all φ) (φ z)).read R.defs) := fun z =>
      hA _ _ _ (p₂ (φ z) (φ z) true φ) (prenex_read _ _)
        (exI (φ := fun y => (rep1_2E (φ z) (φ y) (φ z)).read R.defs) z (h z))
    have h2 : ∀ z, Thm9 S R ((rep1_2E (PF.all φ) (PF.all φ) (φ z)).read R.defs) := fun z =>
      hA _ _ _ (p₁ (PF.all φ) (φ z) true φ) (prenex_read _ _)
        (exI (φ := fun x => (rep1_2E (φ x) (PF.all φ) (φ z)).read R.defs) z (h1 z))
    exact hA _ _ _ (p₃ (PF.all φ) (PF.all φ) true φ) (prenex_read _ _) (Thm9.gen h2)

/-- ✱1·2 for every proposition, given the prenex Switch. -/
theorem taut_of_adm (hA : PrenexAdm S R) : ∀ p : PF V, Thm9 S R ((rep1_2E p p p).read R.defs)
  | .el a => by rcases R with ⟨_ | _ | _, _⟩ <;> exact Thm9.taut a
  | .all φ => taut_step hA true φ fun z => taut_of_adm hA (φ z)
  | .ex φ => taut_step hA false φ fun z => taut_of_adm hA (φ z)

/-! ## ✱1·3 -/

/-- ✱1·3 for an elementary p and every q, given the prenex Switch. -/
theorem add_el (hA : PrenexAdm S R) (a : EF V) :
    ∀ q : PF V, Thm9 S R ((rep1_3E q (.el a) q).read R.defs)
  | .el b => by rcases R with ⟨_ | _ | _, _⟩ <;> exact Thm9.add a b
  | .all ψ => open_lin hA (E := fun X Y => rep1_3E X (.el a) Y)
      (fun _ => Pull.orL _ (Pull.negT (Pull.hole _)))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.hole _))) true ψ fun z => add_el hA a (ψ z)
  | .ex ψ => open_lin hA (E := fun X Y => rep1_3E X (.el a) Y)
      (fun _ => Pull.orL _ (Pull.negT (Pull.hole _)))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.hole _))) false ψ fun z => add_el hA a (ψ z)

/-- ✱1·3 for every proposition, given the prenex Switch and a variable of every type. -/
theorem add_of_adm (hA : PrenexAdm S R) (hV : ∀ τ, Nonempty (V τ)) :
    ∀ p q : PF V, Thm9 S R ((rep1_3E q p q).read R.defs)
  | .el a, q => add_el hA a q
  | .all φ, q => open_pos hA hV (E := fun Y => rep1_3E q Y q)
      (Pull.orR _ (Pull.orL _ (Pull.hole _))) true φ fun z => add_of_adm hA hV (φ z) q
  | .ex φ, q => open_pos hA hV (E := fun Y => rep1_3E q Y q)
      (Pull.orR _ (Pull.orL _ (Pull.hole _))) false φ fun z => add_of_adm hA hV (φ z) q

/-! ## ✱1·4 -/

/-- ✱1·4 for an elementary p and every q, given the prenex Switch. -/
theorem perm_el (hA : PrenexAdm S R) (a : EF V) :
    ∀ q : PF V, Thm9 S R ((rep1_4E (.el a) q q (.el a)).read R.defs)
  | .el b => by rcases R with ⟨_ | _ | _, _⟩ <;> exact Thm9.perm a b
  | .all ψ => open_lin hA (E := fun X Y => rep1_4E (.el a) X Y (.el a))
      (fun _ => Pull.orL _ (Pull.negT (Pull.orR _ (Pull.hole _))))
      (fun _ => Pull.orR _ (Pull.orL _ (Pull.hole _))) true ψ fun z => perm_el hA a (ψ z)
  | .ex ψ => open_lin hA (E := fun X Y => rep1_4E (.el a) X Y (.el a))
      (fun _ => Pull.orL _ (Pull.negT (Pull.orR _ (Pull.hole _))))
      (fun _ => Pull.orR _ (Pull.orL _ (Pull.hole _))) false ψ fun z => perm_el hA a (ψ z)

/-- ✱1·4 for every proposition, given the prenex Switch. -/
theorem perm_of_adm (hA : PrenexAdm S R) :
    ∀ p q : PF V, Thm9 S R ((rep1_4E p q q p).read R.defs)
  | .el a, q => perm_el hA a q
  | .all φ, q => open_lin hA (E := fun X Y => rep1_4E X q q Y)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orL _ (Pull.hole _))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.hole _))) true φ fun z => perm_of_adm hA (φ z) q
  | .ex φ, q => open_lin hA (E := fun X Y => rep1_4E X q q Y)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orL _ (Pull.hole _))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.hole _))) false φ fun z => perm_of_adm hA (φ z) q

/-! ## ✱1·5 -/

/-- ✱1·5 for elementary p, q and every r, given the prenex Switch. -/
theorem assoc_el_el (hA : PrenexAdm S R) (a b : EF V) :
    ∀ r : PF V, Thm9 S R ((rep1_5E (.el a) (.el b) r (.el b) (.el a) r).read R.defs)
  | .el c => by rcases R with ⟨_ | _ | _, _⟩ <;> exact Thm9.assoc a b c
  | .all χ => open_lin hA (E := fun X Y => rep1_5E (.el a) (.el b) X (.el b) (.el a) Y)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orR _ (Pull.orR _ (Pull.hole _)))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.orR _ (Pull.hole _)))) true χ
      fun z => assoc_el_el hA a b (χ z)
  | .ex χ => open_lin hA (E := fun X Y => rep1_5E (.el a) (.el b) X (.el b) (.el a) Y)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orR _ (Pull.orR _ (Pull.hole _)))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.orR _ (Pull.hole _)))) false χ
      fun z => assoc_el_el hA a b (χ z)

/-- ✱1·5 for an elementary p and every q, r, given the prenex Switch. -/
theorem assoc_el (hA : PrenexAdm S R) (a : EF V) :
    ∀ q r : PF V, Thm9 S R ((rep1_5E (.el a) q r q (.el a) r).read R.defs)
  | .el b, r => assoc_el_el hA a b r
  | .all ψ, r => open_lin hA (E := fun X Y => rep1_5E (.el a) X r Y (.el a) r)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orR _ (Pull.orL _ (Pull.hole _)))))
      (fun _ => Pull.orR _ (Pull.orL _ (Pull.hole _))) true ψ fun z => assoc_el hA a (ψ z) r
  | .ex ψ, r => open_lin hA (E := fun X Y => rep1_5E (.el a) X r Y (.el a) r)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orR _ (Pull.orL _ (Pull.hole _)))))
      (fun _ => Pull.orR _ (Pull.orL _ (Pull.hole _))) false ψ fun z => assoc_el hA a (ψ z) r

/-- ✱1·5 for every proposition, given the prenex Switch. -/
theorem assoc_of_adm (hA : PrenexAdm S R) :
    ∀ p q r : PF V, Thm9 S R ((rep1_5E p q r q p r).read R.defs)
  | .el a, q, r => assoc_el hA a q r
  | .all φ, q, r => open_lin hA (E := fun X Y => rep1_5E X q r q Y r)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orL _ (Pull.hole _))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.orL _ (Pull.hole _)))) true φ
      fun z => assoc_of_adm hA (φ z) q r
  | .ex φ, q, r => open_lin hA (E := fun X Y => rep1_5E X q r q Y r)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orL _ (Pull.hole _))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.orL _ (Pull.hole _)))) false φ
      fun z => assoc_of_adm hA (φ z) q r

/-! ## ✱1·6 -/

/-- ✱1·6 for elementary p, q and every r, given the prenex Switch. -/
theorem sum_el_el (hA : PrenexAdm S R) (a b : EF V) :
    ∀ r : PF V, Thm9 S R ((rep1_6E (.el b) r (.el a) (.el b) (.el a) r).read R.defs)
  | .el c => by rcases R with ⟨_ | _ | _, _⟩ <;> exact Thm9.sum a b c
  | .all χ => open_lin hA (E := fun X Y => rep1_6E (.el b) X (.el a) (.el b) (.el a) Y)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orR _ (Pull.hole _))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.orR _ (Pull.hole _)))) true χ
      fun z => sum_el_el hA a b (χ z)
  | .ex χ => open_lin hA (E := fun X Y => rep1_6E (.el b) X (.el a) (.el b) (.el a) Y)
      (fun _ => Pull.orL _ (Pull.negT (Pull.orR _ (Pull.hole _))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.orR _ (Pull.hole _)))) false χ
      fun z => sum_el_el hA a b (χ z)

/-- ✱1·6 for an elementary p and every q, r, given the prenex Switch. -/
theorem sum_el (hA : PrenexAdm S R) (a : EF V) :
    ∀ q r : PF V, Thm9 S R ((rep1_6E q r (.el a) q (.el a) r).read R.defs)
  | .el b, r => sum_el_el hA a b r
  | .all ψ, r => open_lin hA (E := fun X Y => rep1_6E Y r (.el a) X (.el a) r)
      (fun _ => Pull.orR _ (Pull.orL _ (Pull.negT (Pull.orR _ (Pull.hole _)))))
      (fun _ => Pull.orL _ (Pull.negF (Pull.orL _ (Pull.negT (Pull.hole _))))) true ψ
      fun z => sum_el hA a (ψ z) r
  | .ex ψ, r => open_lin hA (E := fun X Y => rep1_6E Y r (.el a) X (.el a) r)
      (fun _ => Pull.orR _ (Pull.orL _ (Pull.negT (Pull.orR _ (Pull.hole _)))))
      (fun _ => Pull.orL _ (Pull.negF (Pull.orL _ (Pull.negT (Pull.hole _))))) false ψ
      fun z => sum_el hA a (ψ z) r

/-- ✱1·6 for every proposition, given the prenex Switch. -/
theorem sum_of_adm (hA : PrenexAdm S R) :
    ∀ p q r : PF V, Thm9 S R ((rep1_6E q r p q p r).read R.defs)
  | .el a, q, r => sum_el hA a q r
  | .all φ, q, r => open_lin hA (E := fun X Y => rep1_6E q r X q Y r)
      (fun _ => Pull.orR _ (Pull.orL _ (Pull.negT (Pull.orL _ (Pull.hole _)))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.orL _ (Pull.hole _)))) true φ
      fun z => sum_of_adm hA (φ z) q r
  | .ex φ, q, r => open_lin hA (E := fun X Y => rep1_6E q r X q Y r)
      (fun _ => Pull.orR _ (Pull.orL _ (Pull.negT (Pull.orL _ (Pull.hole _)))))
      (fun _ => Pull.orR _ (Pull.orR _ (Pull.orL _ (Pull.hole _)))) false φ
      fun z => sum_of_adm hA (φ z) q r

/-! ## `Rep` from the prenex Switch, and conversely -/

/-- **`Rep` from the prenex Switch.** If the prenex Switch is admissible in the reading R, then,
    given a variable of every type, ✱1·2–✱1·6 hold under R for every ✱9 proposition. -/
theorem rep_of_prenexAdm (hV : ∀ τ, Nonempty (V τ)) (hA : PrenexAdm S R) : Rep S R where
  taut p := taut_of_adm hA p
  add p q := add_of_adm hA hV p q
  perm p q := perm_of_adm hA p q
  assoc p q r := assoc_of_adm hA p q r
  sum p q r := sum_of_adm hA p q r

/-- An elementary formula written with ✱10's primitive ideas stands, under any definitions, for
    itself. -/
theorem ef_toQ_toF9 (d : Defs) : ∀ e : EF V, (e.toQ).toF9 d = PF.el e
  | .atom _ _ => rfl
  | .app1 _ _ => rfl
  | .app2 _ _ _ => rfl
  | .neg e => by
    show PF.neg ((e.toQ).toF9 d) = PF.el (.neg e)
    rw [ef_toQ_toF9 d e]
    rfl
  | .or e₁ e₂ => by
    show PF.disj d ((e₁.toQ).toF9 d) ((e₂.toQ).toF9 d) = PF.el (.or e₁ e₂)
    rw [ef_toQ_toF9 d e₁, ef_toQ_toF9 d e₂]
    cases d <;> rfl

/-- Given `Rep`: the ✱9 proposition for which a ✱9 proposition Y, written with ✱10's primitive ideas,
    stands implies Y. It is Y with ∼∼ before the part under each existential quantifier ((∃x) . φx is
    ∼(x) . ∼φx, ✱10·01, read back by ✱9·01, ✱9·02): ✱2·14 and ✱9·22 as a rule (`Rep.exImp`) remove
    them, and ✱9·21 as a rule (`allImp`) passes the universal quantifiers. -/
theorem Rep.back (hR : Rep S R) : ∀ Y : PF V, Thm9 S R (R.imp ((Y.toQ).toF9 R.defs) Y)
  | .el e => by
    show Thm9 S R (R.imp ((e.toQ).toF9 R.defs) (.el e))
    rw [ef_toQ_toF9]
    exact idt _
  | .all φ => allImp fun x => hR.back (φ x)
  | .ex φ => hR.exImp fun x =>
      hR.syl (hR.lift (t2_14 (.var "p"))
        (psub (((φ x).toQ).toF9 R.defs) (((φ x).toQ).toF9 R.defs) (((φ x).toQ).toF9 R.defs)))
        (hR.back (φ x))

/-- **The prenex Switch from `Rep`.** Given `Rep` and a variable of every type, the prenex Switch is
    admissible in R: X is a ✱10 theorem (`thm9_toQ`), so is Y (`switch_q10`), and so the ✱9
    proposition for which Y stands is a ✱9 theorem (`qthm_toF9`), which implies Y (`Rep.back`). -/
theorem prenexAdm_of_rep (hV : ∀ τ, Nonempty (V τ)) (hR : Rep S R) : PrenexAdm S R :=
  fun _ _ Y hX hY h =>
    Thm9.mp (qthm_toF9 hV hR (qiffMpRule (switch_q10 hV hX hY) (thm9_toQ hV h))) (hR.back Y)

/-- **`Rep` holds exactly when the prenex Switch is admissible**, in every system S and under every
    reading R, given a variable of every type. -/
theorem rep_iff_prenexAdm (hV : ∀ τ, Nonempty (V τ)) : Rep S R ↔ PrenexAdm S R :=
  ⟨prenexAdm_of_rep hV, rep_of_prenexAdm hV⟩

/-- **`Rep` with the prenex Switch** (R5), under any definitions of ∨, in every system, given a
    variable of every type. -/
theorem rep_prenex (hV : ∀ τ, Nonempty (V τ)) (d : Defs) : Rep S ⟨d, .prenex⟩ :=
  rep_of_prenexAdm hV (prenexAdm_prenex d)

/-- **✱9's method and ✱10's agree with the prenex Switch**, given only a variable of every type: for
    every ✱10 formula q, under any definitions d of ∨ with the prenex Switch, in every system S,
    `QThm S q ↔ Thm9 S ⟨d, .prenex⟩ (q.toF9 d)` (`star9_iff_star10` with `rep_prenex`). -/
theorem star9_iff_star10_prenex (hV : ∀ τ, Nonempty (V τ)) (d : Defs) (q : QF V) :
    QThm S q ↔ Thm9 S ⟨d, .prenex⟩ (q.toF9 d) :=
  star9_iff_star10 hV (rep_prenex hV d) q

/-! ## Under A, C, L and B: the theorems with the prenex Switch -/

/-- If the prenex Switch is admissible in the reading ⟨d, sw⟩, every theorem of the same definitions
    with the prenex Switch is a theorem of ⟨d, sw⟩. -/
theorem Thm9.ofPrenex {d : Defs} {sw : Rule} (hA : PrenexAdm S ⟨d, sw⟩) {p : PF V}
    (h : Thm9 S ⟨d, .prenex⟩ p) : Thm9 S ⟨d, sw⟩ p := by
  induction h with
  | mp _ _ ih1 ih2 => exact Thm9.mp ih1 ih2
  | taut p => exact Thm9.taut p
  | add p q => exact Thm9.add p q
  | perm p q => exact Thm9.perm p q
  | assoc p q r => exact Thm9.assoc p q r
  | sum p q r => exact Thm9.sum p q r
  | ex1 φ x => exact Thm9.ex1 φ x
  | ex2 φ x y => exact Thm9.ex2 φ x y
  | gen _ ih => exact Thm9.gen ih
  | compr1 hS ψ hψ => exact Thm9.compr1 hS ψ hψ
  | compr2 hS ψ hψ => exact Thm9.compr2 hS ψ hψ
  | red1 hS φ => exact Thm9.red1 hS φ
  | red2 hS φ => exact Thm9.red2 hS φ
  | exch h => cases h
  | switch h hs _ ih => exact Thm9.switch (R := ⟨d, sw⟩) h hs ih
  | prenexSwitch _ hX hY _ ih => exact hA _ _ _ hX hY ih

/-- Under a reading without ✱8·13 (A, L, B), the prenex Switch is admissible exactly when the reading
    proves every theorem of its definitions with the prenex Switch (the converse holds,
    `Thm9.addSwitch`). -/
theorem prenexAdm_iff {d : Defs} {sw : Rule} (hE : sw ≠ .exch) : PrenexAdm S ⟨d, sw⟩ ↔
    ∀ p : PF V, Thm9 S ⟨d, .prenex⟩ p → Thm9 S ⟨d, sw⟩ p :=
  ⟨fun hA _ h => Thm9.ofPrenex hA h,
   fun h _ _ _ hX hY hx => h _ (Thm9.prenexSwitch rfl hX hY (Thm9.addSwitch hE hx))⟩

/-- In C, the prenex Switch is admissible exactly when C proves every theorem of the definitions as
    printed with the prenex Switch (the converse holds, `Thm9.russell_toPrenex`). -/
theorem prenexAdm_russell_iff : PrenexAdm S Reading.russell ↔
    ∀ p : PF V, Thm9 S Reading.prenexSwitch p → Thm9 S Reading.russell p :=
  ⟨fun hA _ h => Thm9.ofPrenex hA h,
   fun h _ _ _ hX hY hx => h _ (Thm9.prenexSwitch rfl hX hY hx.russell_toPrenex)⟩

/-- **`Rep` in C**, given a variable of every type, holds exactly when C proves every theorem of the
    definitions as printed with the prenex Switch. -/
theorem rep_russell_iff (hV : ∀ τ, Nonempty (V τ)) : Rep S Reading.russell ↔
    ∀ p : PF V, Thm9 S Reading.prenexSwitch p → Thm9 S Reading.russell p :=
  (rep_iff_prenexAdm hV).trans prenexAdm_russell_iff

/-- **`Rep` in A, L and B** (a reading without ✱8·13), given a variable of every type, holds exactly
    when the reading proves every theorem of its definitions with the prenex Switch. -/
theorem rep_iff_ofPrenex (hV : ∀ τ, Nonempty (V τ)) {d : Defs} {sw : Rule} (hE : sw ≠ .exch) :
    Rep S ⟨d, sw⟩ ↔ ∀ p : PF V, Thm9 S ⟨d, .prenex⟩ p → Thm9 S ⟨d, sw⟩ p :=
  (rep_iff_prenexAdm hV).trans (prenexAdm_iff hE)

end PM.F9

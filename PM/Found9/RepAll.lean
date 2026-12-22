import PM.Found9.Orders
/-!
  ✱1·2–✱1·6 for every proposition of ✱9 (`Rep`), under every reading.

  "It follows, by mere repetition of the proofs, that the propositions of ✱1—✱5 hold when p, q, r are
  replaced by propositions containing any number of apparent variables" (p. 142). `Rep S R`
  (PM/Found9/FromStar10.lean) states this for ✱1·2–✱1·6: for every `PF`, so any number of apparent variables
  of any types over any Lean function, not only a finite expression. **`rep_all`** proves it in every
  system and under every reading, given a variable of every type.

  PM/Found9/Orders.lean reduces `Rep` to two rules of the reading, for lists proved in every order:
  `UnivRule`, for a quantifier (x) that may come out after an existential one whose value depends on x, and
  `ContractRule`. This file proves the two for each set of definitions of ∨, given a variable of every type.
  The idea is the same in each. To prove W, prove a disjunction of two copies of it, with or without dummy
  quantifiers added. For `ContractRule` that disjunction is an order of the list in which the member stands
  twice, so it is asserted. For `UnivRule` its first copy is taken out ahead of its second: when (x) comes
  out in the first copy, the second still has its existential quantifiers to come, and they can take values
  that depend on x. ✱9·11 then gives one copy from two, and the dummies are removed. What differs is which
  dummies are added and, for `UnivRule`, how the definitions let the first copy go ahead:

  - **As printed** (A, and C without ✱8·13): ✱9·07·08 take out one quantifier of each side at a time, so a
    dummy (x) goes before each (∃y) of the first copy (`padEx`), and dummy existential quantifiers, whose
    values say which branch of the first is followed, hold back the second (`delay`); `run_printed`.
  - **B's convention**: when the second copy begins with a dummy (∃u), every quantifier of the first comes
    out before it; `run_convention`.
  - **✱9+** (L): the definitions keep the two copies level; each universal quantifier of the first is moved
    with Switch from the front to its place, past quantifiers of the second (`hoist_step`), and each
    existential one takes its value at the front, by ✱9·1 (`hoist_ex`); `run_plus`.

  **Dummy quantifiers.** The proofs use quantifiers that bind nothing, and ✱9·11 for a function that is
  constant in its argument: from ⊢ W ∨ W it gives ⊢ (∃u) . W, u not in W. In this formalization a function
  φ : V τ → PF V may be constant and a quantifier may bind nothing. PM/Found9/Drinker.lean already takes
  ✱9·1 for a constant function. PM/Found9/NoDummy.lean proves ✱1·2–✱1·6 and ✱1–✱5, without
  comprehension and given a function choosing a variable of every type, for letters that satisfy an
  occurrence test on values, with every line satisfying it. For it the two rules in ✱9+, and
  `run_convention`, are stated here for any notion D of being asserted that has the properties the proofs
  use.

  What `rep_all` gives, each given a variable of every type: the prenex Switch is admissible under every
  reading (`prenexAdm_all`), and holds there as an implication (`prenex_imp_all`); every theorem of ✱1–✱5
  holds for any propositions (`lift_all`), and ✱9·25 for every p (`distrib_all`); ✱9's method and ✱10's
  agree (`star9_iff_star10_all`); the readings assert the same propositions (`readings_agree`) and the same
  expressions, each in the order its definitions give (`readings_agree_read`).
-/
namespace PM.F9
open PF

variable {V : Ty → Type} {S : Sys V}

/-! ## A and C: the definitions as printed, with any rule -/

/-- W with a dummy (u) before each (∃y), of the type of y. -/
def padEx : PF V → PF V
  | .el e => .el e
  | .all φ => .all fun x => padEx (φ x)
  | .ex (τ := τ) φ => .all (τ := τ) fun _ => .ex fun y => padEx (φ y)

/-- T held back by W: a dummy existential quantifier for each quantifier of W, of its type, then T. The
    dummies' values say which of W's branches is followed. -/
def delay : PF V → PF V → PF V
  | .el _, T => T
  | .all φ, T => .ex fun d => delay (φ d) T
  | .ex φ, T => .ex fun d => delay (φ d) T

theorem OrderOf.padEx {R : Reading} : ∀ {W : PF V} {Δ : List (PF V)}, OrderOf (Thm9 S R) W Δ →
    OrderOf (Thm9 S R) (padEx W) Δ
  | .el _, _, h => h
  | .all _, _, .inl ⟨Δ', hk, h⟩ => .inl ⟨Δ', hk, fun x => (h x).padEx⟩
  | .all _, _, .inr h => .inr fun x => (h x).padEx
  | .ex _, _, .inl ⟨Δ', hk, h⟩ => .inr fun _ => .inl ⟨Δ', hk, fun x => (h x).padEx⟩
  | .ex _, _, .inr ⟨c, h⟩ => .inr fun _ => .inr ⟨c, h.padEx⟩

theorem OrderOf.delay {R : Reading} (hV : ∀ τ, Nonempty (V τ)) {T : PF V} {Δ : List (PF V)}
    (h : OrderOf (Thm9 S R) T Δ) : ∀ W : PF V, OrderOf (Thm9 S R) (delay W T) Δ
  | .el _ => h
  | .all φ => (hV _).elim fun d => .inr ⟨d, OrderOf.delay hV h (φ d)⟩
  | .ex φ => (hV _).elim fun d => .inr ⟨d, OrderOf.delay hV h (φ d)⟩

/-- As long as (x) is still to come out of W, W has a quantifier, so T held back by it begins with a dummy
    (∃d). -/
theorem delay_ex {R : Reading} (T : PF V) {τ : Ty} {φ : V τ → PF V} {Γ : List (PF V)} :
    ∀ {W : PF V}, OrderOf (Thm9 S R) W (.all φ :: Γ) → ∃ (σ : Ty) (χ : V σ → PF V), delay W T = .ex χ
  | .el _, h => h.1.elim
  | .all _, _ => ⟨_, _, rfl⟩
  | .ex _, _ => ⟨_, _, rfl⟩

/-- **The first copy goes ahead, as printed.** C is an order of a list with (x) . φx in it, T one of Γ, and
    φc with Γ is asserted in every order, for every c. Then ⊢ C ∨ T, C with its dummies and T held back by
    C. Each universal quantifier of the first copy comes out with a dummy (∃d) of the second, which takes
    its variable, so that the second is held back along the branch the first is on. When (x) comes out, what
    is left of the first copy is an order of φx (its other members left out), and T is an order of Γ: the
    two together are an order of φx and Γ. -/
theorem run_printed (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} {φ : V τ → PF V} {Γ : List (PF V)}
    (H : ∀ c, EveryOrder (Thm9 S ⟨.printed, sw⟩) (φ c :: Γ)) {T : PF V}
    (hT : OrderOf (Thm9 S ⟨.printed, sw⟩) T Γ) :
    ∀ {C : PF V} {Γ' : List (PF V)}, OrderOf (Thm9 S ⟨.printed, sw⟩) C (.all φ :: Γ') →
      Thm9 S ⟨.printed, sw⟩ (PF.orPrinted (padEx C) (delay C T))
  | .el _, _, h => h.1.elim
  | .all Z, Γ₁, .inl ⟨_, hk, h⟩ => by
    generalize hY : PF.all φ = Y at hk
    cases hk with
    | here ψ =>
      -- (x) itself
      refine qu_arg (fun _ σ ψ => ∀ Z : V σ → PF V,
          (∀ x, OrderOf (Thm9 S ⟨.printed, sw⟩) (Z x) (ψ x :: Γ₁)) →
          Thm9 S ⟨.printed, sw⟩ (PF.orPrinted (padEx (.all Z)) (delay (.all Z) T)))
        (k := true) (k' := true) hY (fun Z h => ?_) Z h
      exact Thm9.gen fun x => exI x (H x _
        (OrderOf.merge (merge_orPrinted _ _) ((h x).head hV).padEx (hT.delay hV _)))
    | there A hk => subst hY; exact Thm9.gen fun x => exI x (run_printed sw hV H hT (h x))
  | .all _, _, .inr h => Thm9.gen fun x => exI x (run_printed sw hV H hT (h x))
  | .ex Z, _, .inl ⟨_, hk, h⟩ => by
    generalize hY : PF.all φ = Y at hk
    cases hk with
    | here ψ => exact (all_ne_ex hY).elim
    | there A hk =>
      subst hY
      -- the dummy (x) of the first copy gives its (∃y), and the second copy's (∃d), the value
      refine Thm9.gen fun x => exI x ?_
      obtain ⟨σ, χ, e⟩ := delay_ex T (h x)
      have h2 := run_printed sw hV H hT (h x)
      dsimp only
      rw [e] at h2 ⊢
      exact exI x h2
  | .ex Z, _, .inr ⟨c, h⟩ => by
    refine Thm9.gen fun _ => exI c ?_
    obtain ⟨σ, χ, e⟩ := delay_ex T h
    have h2 := run_printed sw hV H hT h
    dsimp only
    rw [e] at h2 ⊢
    exact exI c h2

/-- The dummies that hold back T come out first on the left of a (∃y), and take any values. -/
theorem delay_left (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) {T : PF V} {σ : Ty} {χ : V σ → PF V}
    (h : Thm9 S ⟨.printed, sw⟩ (PF.orPrinted T (.ex χ))) :
    ∀ W : PF V, Thm9 S ⟨.printed, sw⟩ (PF.orPrinted (delay W T) (.ex χ))
  | .el _ => h
  | .all φ => (hV _).elim fun d => exI d (delay_left sw hV h (φ d))
  | .ex φ => (hV _).elim fun d => exI d (delay_left sw hV h (φ d))

/-- (u) . χu held back by W implies (u) . χu: the dummies go by ✱9·13, as the definitions put the
    antecedent's (d) before the consequent's (u). -/
theorem delay_drop (sw : Rule) {σ : Ty} (χ : V σ → PF V) :
    ∀ W : PF V, Thm9 S ⟨.printed, sw⟩ (Reading.imp ⟨.printed, sw⟩ (delay W (.all χ)) (.all χ))
  | .el _ => idt _
  | .all φ => Thm9.gen fun d => delay_drop sw χ (φ d)
  | .ex φ => Thm9.gen fun d => delay_drop sw χ (φ d)

/-- W with its dummies implies W. -/
theorem padEx_drop (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) :
    ∀ W : PF V, Thm9 S ⟨.printed, sw⟩ (Reading.imp ⟨.printed, sw⟩ (padEx W) W)
  | .el e => eId e
  | .all φ => Thm9.gen fun x => exI x (padEx_drop sw hV (φ x))
  | .ex φ => (hV _).elim fun d => exI d (Thm9.gen fun y => exI y (padEx_drop sw hV (φ y)))

/-- **The rule for (x) under the definitions as printed**, with any rule of the reading (none is used): W
    any order of (x) . φx and Γ. With T = (u) . W, W with its dummies and u a dummy, and W₁ = (∃u) . T held
    back by W: ⊢ T ∨ W₁ by `run_printed`, ⊢ W₁ ∨ W₁, ⊢ (∃v) . W₁ by ✱9·11 for the function constant at W₁,
    then the dummies are removed. -/
theorem univRule_printed (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) : UnivRule (Thm9 S ⟨.printed, sw⟩) := by
  intro τ φ Γ H W hW
  let T : PF V := .all (τ := τ) fun _ => padEx W
  let W₁ : PF V := .ex (τ := τ) fun _ => delay W T
  have hT : OrderOf (Thm9 S ⟨.printed, sw⟩) T Γ := .inr fun _ => hW.padEx.drop hV
  have h1 : Thm9 S ⟨.printed, sw⟩ (PF.orPrinted T W₁) :=
    Thm9.gen fun d => exI d (run_printed sw hV H hT hW)
  have h2 : Thm9 S ⟨.printed, sw⟩ (PF.orPrinted W₁ W₁) :=
    (hV τ).elim fun d => exI d (delay_left sw hV h1 W)
  have h3 : Thm9 S ⟨.printed, sw⟩ (.ex (τ := τ) fun _ => W₁) :=
    (hV τ).elim fun d => Thm9.mp h2 (Thm9.ex2 (fun _ => W₁) d d)
  have h4 : Thm9 S ⟨.printed, sw⟩ T :=
    Thm9.mp h3 (Thm9.gen fun _ => Thm9.gen fun _ => delay_drop sw _ W)
  exact (hV τ).elim fun d => Thm9.mp (allE h4 d) (padEx_drop sw hV W)

/-- **Contraction under the definitions as printed**: Z an order of p and Γ, T = (u) . Z with u a dummy;
    ⊢ T ∨ T, an order of p, p and Γ, and ✱9·11 for the function constant at T. -/
theorem contractRule_printed (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) :
    ContractRule (Thm9 S ⟨.printed, sw⟩) := by
  intro p Γ H Z hZ
  let T : PF V := .all (τ := .ind) fun _ => Z
  have hT : OrderOf (Thm9 S ⟨.printed, sw⟩) T (p :: Γ) := .inr fun _ => hZ
  have h2 : Thm9 S ⟨.printed, sw⟩ (PF.orPrinted T T) :=
    H _ (OrderOf.merge (merge_orPrinted _ _) (hT.head hV) hT)
  have h3 : Thm9 S ⟨.printed, sw⟩ (.ex (τ := .ind) fun _ => T) :=
    (hV .ind).elim fun d => Thm9.mp h2 (Thm9.ex2 (fun _ => T) d d)
  exact (hV .ind).elim fun d => allE (Thm9.mp h3 (Thm9.gen fun _ => idt T)) d

/-! ## B: the alternative convention -/

/-- **The first copy goes ahead, under B's convention.** C is an order of a list with (x) . φx in it, and
    (∃u) . Tu one of Γ, and φc with Γ is asserted in every order, for every c. Then ⊢ C ∨ (∃u) . Tu.

    The convention takes a universal quantifier before an existential one, and of two of the same kind the
    left one. The right side begins with (∃u), so each quantifier of C comes out before it, whatever its
    kind, and the right side stays as it is. By induction on C: a universal quantifier goes by ✱9·13; an
    existential one takes any value, or the one that is enough, and what is left of C still has (x) in it.
    When (x) comes out, what is left of C is an order of φx (its other members left out), (∃u) . Tu is one of
    Γ, and the two together are an order of φx and Γ. -/
theorem run_convention {D : PF V → Prop} [Asserted D] (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} {φ : V τ → PF V}
    {Γ : List (PF V)} (H : ∀ c, EveryOrder D (φ c :: Γ)) {σ : Ty} {T : V σ → PF V}
    (hT : OrderOf D (.ex T) Γ) :
    ∀ {C : PF V} {Γ' : List (PF V)}, OrderOf D C (.all φ :: Γ') →
      D (PF.or C (.ex T))
  | .el _, _, h => h.1.elim
  | .all Z, Γ₁, .inl ⟨_, hk, h⟩ => by
    generalize hY : PF.all φ = Y at hk
    cases hk with
    | here ψ =>
      -- (x) itself
      refine qu_arg (fun _ ρ ψ => ∀ Z : V ρ → PF V,
          (∀ x, OrderOf D (Z x) (ψ x :: Γ₁)) →
          D (PF.or (.all Z) (.ex T)))
        (k := true) (k' := true) hY (fun Z h => ?_) Z h
      exact Asserted.gen fun x => H x _ (OrderOf.merge (merge_or _ _) ((h x).head hV) hT)
    | there A hk => subst hY; exact Asserted.gen fun x => run_convention hV H hT (h x)
  | .all _, _, .inr h => Asserted.gen fun x => run_convention hV H hT (h x)
  | .ex Z, _, .inl ⟨_, hk, h⟩ => by
    generalize hY : PF.all φ = Y at hk
    cases hk with
    | here ψ => exact (all_ne_ex hY).elim
    | there A hk =>
      subst hY
      exact (hV _).elim fun y => Asserted.exI (φ := fun y => PF.or (Z y) (.ex T)) y
        (run_convention hV H hT (h y))
  | .ex Z, _, .inr ⟨c, h⟩ => Asserted.exI (φ := fun y => PF.or (Z y) (.ex T)) c (run_convention hV H hT h)

/-- **The rule for (x) under B's convention**: W any order of (x) . φx and Γ, T = (∃u) . W with u a dummy.
    T ∨ T is (∃u) . W ∨ T, and ⊢ W ∨ T by `run_convention`; ✱9·11 for the function constant at T gives
    ⊢ (∃v) . T. Under the convention (∃u) . Z . ⊃ . Z is (u) . Z ⊃ Z, which Id and ✱9·13 give, so the two
    dummies are removed by ✱9·12. -/
theorem univRule_convention (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) : UnivRule (Thm9 S ⟨.convention, sw⟩) := by
  intro τ φ Γ H W hW
  let T : PF V := .ex (τ := τ) fun _ => W
  exact (hV τ).elim fun d =>
    have h1 : Thm9 S ⟨.convention, sw⟩ (PF.or W T) := run_convention hV H (.inr ⟨d, hW.drop hV⟩) hW
    have h2 : Thm9 S ⟨.convention, sw⟩ (PF.or T T) := exI (φ := fun _ : V τ => PF.or W T) d h1
    have h3 : Thm9 S ⟨.convention, sw⟩ (.ex (τ := τ) fun _ => T) := Thm9.mp h2 (Thm9.ex2 (fun _ => T) d d)
    have h4 : Thm9 S ⟨.convention, sw⟩ T := exE_convention (K := fun _ : V τ => T) (fun _ => idt _) h3
    exE_convention (K := fun _ : V τ => W) (fun _ => idt _) h4

/-- **Contraction under B's convention**: Z an order of p and Γ; Z ∨ Z is one of p, p and Γ; then ✱9·11 for
    the function constant at Z, and the dummy removed as in `univRule_convention`. -/
theorem contractRule_convention (sw : Rule) (hV : ∀ τ, Nonempty (V τ)) :
    ContractRule (Thm9 S ⟨.convention, sw⟩) := by
  intro p Γ H Z hZ
  exact (hV .ind).elim fun d =>
    have h2 : Thm9 S ⟨.convention, sw⟩ (PF.or Z Z) :=
      H _ (OrderOf.merge (merge_or _ _) (hZ.head hV) hZ)
    exE_convention (K := fun _ : V .ind => Z) (fun _ => idt _) (Thm9.mp h2 (Thm9.ex2 (fun _ => Z) d d))

/-! ## L: ✱9+, with Switch

  Stated for any D that the primitive propositions of ✱9+ keep (`AssertedPlus`): `Thm9` under ✱9+'s
  definitions is one, and PM/Found9/NoDummy.lean has another. -/

/-- g applied to what is left of T under its first n quantifiers, or at its end if it has fewer. -/
def under : Nat → (PF V → PF V) → PF V → PF V
  | 0, g, T => g T
  | _ + 1, g, .el b => g (.el b)
  | n + 1, g, .all ψ => .all fun y => under n g (ψ y)
  | n + 1, g, .ex ψ => .ex fun y => under n g (ψ y)

/-- n quantifiers of T first, then C ∨ T as ✱9+ writes it: a merge of C and T. -/
theorem under_merge (C : PF V) : ∀ (n : Nat) (T : PF V), Merge C T (under n (PF.orPlus C) T)
  | 0, T => merge_orPlus C T
  | _ + 1, .el b => merge_orPlus C (.el b)
  | n + 1, .all ψ => .allR fun y => under_merge C n (ψ y)
  | n + 1, .ex ψ => .exR fun y => under_merge C n (ψ y)

/-- n quantifiers of C first, then C ∨ T: a merge of C and T. -/
theorem under_merge_left (T : PF V) : ∀ (n : Nat) (C : PF V),
    Merge C T (under n (fun C => PF.orPlus C T) C)
  | 0, C => merge_orPlus C T
  | _ + 1, .el b => merge_orPlus (.el b) T
  | n + 1, .all ψ => .allL fun y => under_merge_left T n (ψ y)
  | n + 1, .ex ψ => .exL fun y => under_merge_left T n (ψ y)

-- Lean's `injEq` lemmas would use propext; nothing here needs them.
set_option genInjectivity false in
/-- **A step of Switch as data**: what the two parts of A are, and in what order their quantifiers stand in
    A, is part of it. `right`: A is Lx ∨ Ry with n quantifiers of Ry first and the rest as ✱9+ writes it;
    `left`: A is Ry ∨ Lx with n quantifiers of Ry first; `all` and `ex`: a step on every branch, under a
    further quantifier. `SwitchStep` says only that such an order exists. -/
inductive SwitchData (V : Ty → Type) : Type where
  | right (n : Nat) {τ σ : Ty} (L : V τ → PF V) (R : V σ → PF V) : SwitchData V
  | left (n : Nat) {τ σ : Ty} (L : V τ → PF V) (R : V σ → PF V) : SwitchData V
  | all {τ : Ty} (s : V τ → SwitchData V) : SwitchData V
  | ex {τ : Ty} (s : V τ → SwitchData V) : SwitchData V

/-- The proposition before the step, with (x)(∃y); by the recursor, so that no declaration above `Type` is
    added to the kernel census (docs/KERNEL_CENSUS.md). -/
noncomputable def SwitchData.src (s : SwitchData V) : PF V :=
  SwitchData.rec (motive := fun _ => PF V)
    (fun n _ _ L R => .all fun x => .ex fun y => under n (PF.orPlus (L x)) (R y))
    (fun n _ _ L R => .all fun x => .ex fun y => under n (fun C => PF.orPlus C (L x)) (R y))
    (fun _ X => .all X) (fun _ X => .ex X) s

/-- The proposition after the step, with (∃y)(x). -/
noncomputable def SwitchData.tgt (s : SwitchData V) : PF V :=
  SwitchData.rec (motive := fun _ => PF V)
    (fun n _ _ L R => .ex fun y => .all fun x => under n (PF.orPlus (L x)) (R y))
    (fun n _ _ L R => .ex fun y => .all fun x => under n (fun C => PF.orPlus C (L x)) (R y))
    (fun _ X => .all X) (fun _ X => .ex X) s

/-- It is a step of Landini's rule. -/
theorem SwitchData.step (s : SwitchData V) : SwitchStep s.src s.tgt := by
  induction s with
  | right n L R => exact .here (.left L R fun x y => under_merge (L x) n (R y))
  | left n L R => exact .here (.right L R fun x y => under_merge_left (L x) n (R y))
  | all _ ih => exact .all ih
  | ex _ ih => exact .ex ih

/-- D is kept by the primitive propositions of ✱9+ and by the steps of Switch given as data. -/
class AssertedPlus (D : PF V → Prop) : Prop extends Asserted D where
  mp {p q : PF V} : D p → D (PF.orPlus (PF.neg p) q) → D q
  ex1 {τ : Ty} (φ : V τ → PF V) (x : V τ) : D (PF.orPlus (PF.neg (φ x)) (.ex φ))
  ex2 {τ : Ty} (φ : V τ → PF V) (x y : V τ) :
    D (PF.orPlus (PF.neg (PF.orPlus (φ x) (φ y))) (.ex φ))
  switchD (s : SwitchData V) : D s.src → D s.tgt

/-- The theorems of ✱9 under ✱9+'s definitions, in any system. -/
instance {pr : Rule} : AssertedPlus (Thm9 S ⟨.plus, pr⟩) where
  mp := Thm9.mp
  ex1 := Thm9.ex1
  ex2 := Thm9.ex2
  switchD s := Thm9.switch rfl s.step

section Plus
variable {D : PF V → Prop} [AssertedPlus D]
open Asserted (gen)

/-! ### Id, ✱9·2, ✱9·21 and ✱9·22 in ✱9+, for D

  The proofs of `idt_plus`, `allImp`, `exImp_plus`, `inst_plus` (PM/Found9/Base.lean) and
  `exch_imp_plus_aa` (PM/Found9/Exch.lean). -/

namespace AssertedPlus

theorem idt : ∀ X : PF V, D (PF.orPlus (PF.neg X) X)
  | .el e => Asserted.eId e
  | .all φ => gen fun x => Asserted.exI x (idt (φ x))
  | .ex φ => gen fun x => Asserted.exI x (idt (φ x))

theorem allImp {τ : Ty} {φ ψ : V τ → PF V} (h : ∀ x, D (PF.orPlus (PF.neg (φ x)) (ψ x))) :
    D (PF.orPlus (PF.neg (.all φ)) (.all ψ)) := gen fun x => Asserted.exI x (h x)

theorem exImp {τ : Ty} {φ ψ : V τ → PF V} (h : ∀ x, D (PF.orPlus (PF.neg (φ x)) (ψ x))) :
    D (PF.orPlus (PF.neg (.ex φ)) (.ex ψ)) := gen fun x => Asserted.exI x (h x)

/-- ⊢ (x) : (y) . A . ⊃ . (y) : (x) . A. -/
theorem all_all {τ σ : Ty} (Z : V τ → V σ → PF V) :
    D (PF.orPlus (PF.neg (.all fun x => .all fun y => Z x y)) (.all fun y => .all fun x => Z x y)) :=
  gen fun y' => switchD (.left 1 (fun x' => Z x' y') fun x => .ex fun y => PF.neg (Z x y))
    (gen fun x' => Asserted.exI x' (Asserted.exI y' (idt (Z x' y'))))

/-- The quantifier (d) of (d) . Nd first, then one of Y: what the definitions make of (d) . Nd . ∨ . Y. -/
theorem all_or {τ : Ty} (N : V τ → PF V) : ∀ Y : PF V,
    D (PF.orPlus (PF.neg (.all fun d => under 1 (PF.orPlus (N d)) Y)) (PF.orPlus (.all N) Y))
  | .el _ => idt _
  | .all _ => idt _
  | .ex _ => idt _

/-- ⊢ (∃c) : (∃d) . χd . ⊃ . χc, with Switch. -/
theorem drinker {τ : Ty} (χ : V τ → PF V) (h : ∀ d, D (under 1 (PF.orPlus (PF.neg (χ d))) (χ d))) :
    D (.ex fun c => PF.orPlus (.all fun d => PF.neg (χ d)) (χ c)) :=
  mp (switchD (.right 1 (fun d => PF.neg (χ d)) χ) (gen fun d => Asserted.exI d (h d)))
    (exImp fun c => all_or (fun d => PF.neg (χ d)) (χ c))

theorem inst_aux : ∀ Y : PF V, D (under 1 (PF.orPlus (PF.neg Y)) Y) ∧
    ∀ {τ : Ty} (ψ : V τ → PF V) (e : V τ), ψ e = Y → D (PF.orPlus (.ex fun f => PF.neg (ψ f)) Y)
  | .el b => ⟨Asserted.eId b, fun ψ e h => Asserted.exI e (by
      show D (PF.orPlus (PF.neg (ψ e)) (.el b)); rw [h]; exact Asserted.eId b)⟩
  | .all ρ => ⟨gen fun e => (inst_aux (ρ e)).2 ρ e rfl, fun ψ e h =>
      gen fun g => Asserted.exI e (by
        show D (PF.orPlus (PF.neg (ψ e)) (ρ g)); rw [h]
        exact (inst_aux (ρ g)).2 ρ g rfl)⟩
  | .ex ρ => ⟨drinker ρ fun d => (inst_aux (ρ d)).1, fun ψ e h =>
      Asserted.exI e (by
        show D (.ex fun g => PF.orPlus (PF.neg (ψ e)) (ρ g)); rw [h]
        exact drinker ρ fun d => (inst_aux (ρ d)).1)⟩

/-- ✱9·2. -/
theorem inst {τ : Ty} (φ : V τ → PF V) (y : V τ) : D (PF.orPlus (PF.neg (.all φ)) (φ y)) :=
  (inst_aux (φ y)).2 φ y rfl

theorem allE {τ : Ty} {φ : V τ → PF V} (h : D (.all φ)) (y : V τ) : D (φ y) := mp h (inst φ y)

end AssertedPlus
open AssertedPlus (mp ex1 ex2 switchD exImp)

/-! ### Moving a quantifier of the first copy to its place -/

theorem under_imp {g g' : PF V → PF V} (h : ∀ T, D (PF.orPlus (PF.neg (g T)) (g' T))) :
    ∀ (n : Nat) (T : PF V), D (PF.orPlus (PF.neg (under n g T)) (under n g' T))
  | 0, T => h T
  | _ + 1, .el b => h (.el b)
  | n + 1, .all ψ => AssertedPlus.allImp fun y => under_imp h n (ψ y)
  | n + 1, .ex ψ => exImp fun y => under_imp h n (ψ y)

theorem under_succ (g : PF V → PF V) : ∀ (n : Nat) (T : PF V),
    D (PF.orPlus (PF.neg (under n (under 1 g) T)) (under (n + 1) g T))
  | 0, _ => AssertedPlus.idt _
  | _ + 1, .el _ => AssertedPlus.idt _
  | n + 1, .all ψ => AssertedPlus.allImp fun y => under_succ g n (ψ y)
  | n + 1, .ex ψ => exImp fun y => under_succ g n (ψ y)

/-- A step of Switch, one for each T, under the first n quantifiers of T. -/
def underSwitch : Nat → (PF V → SwitchData V) → PF V → SwitchData V
  | 0, s, T => s T
  | _ + 1, s, .el b => s (.el b)
  | n + 1, s, .all ψ => .all fun y => underSwitch n s (ψ y)
  | n + 1, s, .ex ψ => .ex fun y => underSwitch n s (ψ y)

theorem under_to_src {g : PF V → PF V} {s : PF V → SwitchData V}
    (h : ∀ T, D (PF.orPlus (PF.neg (g T)) (s T).src)) : ∀ (n : Nat) (T : PF V),
    D (PF.orPlus (PF.neg (under n g T)) (underSwitch n s T).src)
  | 0, T => h T
  | _ + 1, .el b => h (.el b)
  | n + 1, .all ψ => AssertedPlus.allImp fun y => under_to_src h n (ψ y)
  | n + 1, .ex ψ => exImp fun y => under_to_src h n (ψ y)

theorem tgt_to_under {g : PF V → PF V} {s : PF V → SwitchData V}
    (h : ∀ T, D (PF.orPlus (PF.neg (s T).tgt) (g T))) : ∀ (n : Nat) (T : PF V),
    D (PF.orPlus (PF.neg (underSwitch n s T).tgt) (under n g T))
  | 0, T => h T
  | _ + 1, .el b => h (.el b)
  | n + 1, .all ψ => AssertedPlus.allImp fun y => tgt_to_under h n (ψ y)
  | n + 1, .ex ψ => exImp fun y => tgt_to_under h n (ψ y)

/-- A step of Switch that exchanges two dummies at the end of X, over its matrix z written z ∨ z: from
    (u)(∃v) to (∃v)(u). It is for the branches of a proposition on which there is nothing to exchange. -/
def idleSwitch : PF V → SwitchData V
  | .el z => .right 0 (fun _ : V .ind => .el z) (fun _ : V .ind => .el z)
  | .all φ => .all fun x => idleSwitch (φ x)
  | .ex φ => .ex fun x => idleSwitch (φ x)

theorem to_idle (hV : ∀ τ, Nonempty (V τ)) :
    ∀ X : PF V, D (PF.orPlus (PF.neg X) (idleSwitch X).src)
  | .el z => gen fun _ => (hV .ind).elim fun d => Asserted.exI d (imp_orL z (Asserted.eId z))
  | .all φ => AssertedPlus.allImp fun x => to_idle hV (φ x)
  | .ex φ => exImp fun x => to_idle hV (φ x)

theorem of_idle (hV : ∀ τ, Nonempty (V τ)) :
    ∀ X : PF V, D (PF.orPlus (PF.neg (idleSwitch X).tgt) X)
  | .el z => gen fun _ => (hV .ind).elim fun d =>
      Asserted.exI d (or_elim_el (Asserted.eId z) (Asserted.eId z))
  | .all φ => AssertedPlus.allImp fun x => of_idle hV (φ x)
  | .ex φ => exImp fun x => of_idle hV (φ x)

/-- **(f), of the first copy, moved past one quantifier of the second**, under n quantifiers of the second:
    where that is (∃y), by Switch; where it is (y), by an implication whose own proof takes a step of Switch
    (`AssertedPlus.all_all`); where the second copy has ended there is nothing to pass. One step of Switch
    acts on every branch at once, so on the branches of the last two kinds it is spent on two dummies. -/
theorem hoist_step (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (φ : V τ → PF V) (m n : Nat) (T : PF V)
    (h : D (under n (fun T => .all fun f => under (m + 1) (PF.orPlus (φ f)) T) T)) :
    D (under (n + 1) (fun T => .all fun f => under m (PF.orPlus (φ f)) T) T) := by
  let s : PF V → SwitchData V := fun
    | .el b => idleSwitch (.all fun f => PF.orPlus (φ f) (.el b))
    | .all ψ => idleSwitch (.all fun y => .all fun f => under m (PF.orPlus (φ f)) (ψ y))
    | .ex ψ => .right m φ ψ
  have h1 := mp h (under_imp
    (g' := fun
      | .el b => .all fun f => PF.orPlus (φ f) (.el b)
      | .all ψ => .all fun y => .all fun f => under m (PF.orPlus (φ f)) (ψ y)
      | .ex ψ => .all fun f => .ex fun y => under m (PF.orPlus (φ f)) (ψ y)) (fun
    | .el b => AssertedPlus.idt _
    | .all ψ => AssertedPlus.all_all fun f y => under m (PF.orPlus (φ f)) (ψ y)
    | .ex ψ => AssertedPlus.idt _) n T)
  have h2 := switchD _ (mp h1 (under_to_src (s := s) (fun
    | .el b => to_idle hV _
    | .all ψ => to_idle hV _
    | .ex ψ => AssertedPlus.idt _) n T))
  have h3 := mp h2 (tgt_to_under
    (g := under 1 (fun T => .all fun f => under m (PF.orPlus (φ f)) T)) (fun
    | .el b => by
      have e := of_idle (D := D) hV (.all fun f => PF.orPlus (φ f) (.el b))
      cases m <;> exact e
    | .all ψ => of_idle hV _
    | .ex ψ => AssertedPlus.idt _) n T)
  exact mp h3 (under_succ _ n T)

/-- (f), of the first copy, moved from the front to its place, past n quantifiers of the second. -/
theorem hoist_all (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} (φ : V τ → PF V) (T : PF V) (n : Nat)
    (h : ∀ f, D (under (n + 1) (PF.orPlus (φ f)) T)) : D (under n (PF.orPlus (.all φ)) T) := by
  have key : ∀ j m, j + m = n → D
      (under j (fun T => .all fun f => under (m + 1) (PF.orPlus (φ f)) T) T) := by
    intro j
    induction j with
    | zero =>
      intro m e
      have e : m = n := (Nat.zero_add m).symm.trans e
      subst e; exact gen h
    | succ j ih =>
      intro m e
      exact hoist_step hV φ (m + 1) j T (ih (m + 1) ((Nat.succ_add j m).symm.trans e))
  exact mp (key n 0 rfl) (under_imp (fun
    | .el b => AssertedPlus.idt _
    | .all ψ => AssertedPlus.idt _
    | .ex ψ => AssertedPlus.idt _) n T)

/-- (∃f) of the first copy, its value chosen at the front, put in its place after n quantifiers of the
    second: ✱9·1, without Switch. -/
theorem hoist_ex {τ : Ty} (φ : V τ → PF V) (c : V τ) : ∀ (n : Nat) (T : PF V),
    D (PF.orPlus (PF.neg (under (n + 1) (PF.orPlus (φ c)) T)) (under n (PF.orPlus (.ex φ)) T))
  | 0, .el b => ex1 (fun f => PF.orPlus (φ f) (.el b)) c
  | 0, .all ψ => gen fun x => Asserted.exI x (ex1 (fun f => PF.orPlus (φ f) (ψ x)) c)
  | 0, .ex ψ => gen fun z => Asserted.exI c (ex1 (fun z' => PF.orPlus (φ c) (ψ z')) z)
  | _ + 1, .el b => ex1 (fun f => PF.orPlus (φ f) (.el b)) c
  | n + 1, .all ψ => AssertedPlus.allImp fun y => hoist_ex φ c n (ψ y)
  | n + 1, .ex ψ => exImp fun y => hoist_ex φ c n (ψ y)

/-- **The first copy goes ahead, in ✱9+.** C is an order of a list with (x) . φx in it, T one of Γ, and φc
    with Γ is asserted in every order, for every c. Then ⊢ C ∨ T with n quantifiers of T in front (all of
    them, where T has fewer), for every n. By induction on C: the rest of C is asserted with n + 1 quantifiers
    of T in front, for every value of C's first quantifier if it is universal, for one value if it is
    existential; then that quantifier is put in its place after n of them (`hoist_all`, `hoist_ex`). When it
    is (x), what is left of C, its other members left out, and T together are an order of φx and Γ. -/
theorem run_plus (hV : ∀ τ, Nonempty (V τ)) {τ : Ty} {φ : V τ → PF V} {Γ : List (PF V)}
    (H : ∀ c, EveryOrder D (φ c :: Γ)) {T : PF V} (hT : OrderOf D T Γ) :
    ∀ {C : PF V} {Γ' : List (PF V)} (n : Nat), OrderOf D C (.all φ :: Γ') →
      D (under n (PF.orPlus C) T)
  | .el _, _, _, h => h.1.elim
  | .all Z, Γ₁, n, .inl ⟨_, hk, h⟩ => by
    generalize hY : PF.all φ = Y at hk
    cases hk with
    | here ψ =>
      -- (x) itself
      refine qu_arg (fun _ σ ψ => ∀ Z : V σ → PF V, (∀ x, OrderOf D (Z x) (ψ x :: Γ₁)) →
          D (under n (PF.orPlus (.all Z)) T))
        (k := true) (k' := true) hY (fun Z h => ?_) Z h
      exact hoist_all hV _ T n fun x =>
        H x _ (OrderOf.merge (under_merge _ _ _) ((h x).head hV) hT)
    | there A hk => subst hY; exact hoist_all hV _ T n fun x => run_plus hV H hT (n + 1) (h x)
  | .all _, _, n, .inr h => hoist_all hV _ T n fun x => run_plus hV H hT (n + 1) (h x)
  | .ex Z, _, n, .inl ⟨_, hk, h⟩ => by
    generalize hY : PF.all φ = Y at hk
    cases hk with
    | here ψ => exact (all_ne_ex hY).elim
    | there A hk =>
      subst hY
      exact (hV _).elim fun y => mp (run_plus hV H hT (n + 1) (h y)) (hoist_ex Z y n T)
  | .ex Z, _, n, .inr ⟨c, h⟩ => mp (run_plus hV H hT (n + 1) h) (hoist_ex Z c n T)

/-- From ⊢ W ∨ W infer ⊢ W in ✱9+: ✱9·11 for the function constant at (u) . W, u a dummy. -/
theorem contract_plus (hV : ∀ τ, Nonempty (V τ)) (W : PF V) (h : D (PF.orPlus W W)) : D W := by
  let T : PF V := .all (τ := .ind) fun _ => W
  have h1 : D (PF.orPlus T T) := gen fun _ => gen fun _ => h
  exact (hV .ind).elim fun d =>
    have h3 : D (.ex (τ := .ind) fun _ => T) := mp h1 (ex2 (fun _ => T) d d)
    AssertedPlus.allE
      (mp h3 (gen fun _ => gen fun _ => AssertedPlus.inst (fun _ : V .ind => W) d)) d

/-- The rule for (x), for D. -/
theorem AssertedPlus.univRule (hV : ∀ τ, Nonempty (V τ)) : UnivRule D :=
  fun _ _ H W hW => contract_plus hV W (run_plus hV H (hW.drop hV) 0 hW)

/-- Contraction, for D. -/
theorem AssertedPlus.contractRule (hV : ∀ τ, Nonempty (V τ)) : ContractRule D :=
  fun _ _ H Z hZ => contract_plus hV Z (H _ (OrderOf.merge (merge_orPlus _ _) (hZ.head hV) hZ))

end Plus

/-- **The rule for (x) in ✱9+**. -/
theorem univRule_plus (pr : Rule) (hV : ∀ τ, Nonempty (V τ)) : UnivRule (Thm9 S ⟨.plus, pr⟩) :=
  AssertedPlus.univRule hV

/-- **Contraction in ✱9+**. -/
theorem contractRule_plus (pr : Rule) (hV : ∀ τ, Nonempty (V τ)) : ContractRule (Thm9 S ⟨.plus, pr⟩) :=
  AssertedPlus.contractRule hV

/-! ## The results, for every reading -/

/-- **`Rep` under every reading**: ✱1·2–✱1·6 for every proposition of ✱9, in every system, given a variable
    of every type. As printed the proof uses no rule of the reading, so it holds in A, and in C without
    ✱8·13; in ✱9+ it uses Switch; under B's convention no rule. -/
theorem rep_all (R : Reading) (hV : ∀ τ, Nonempty (V τ)) : Rep S R := by
  rcases R with ⟨_ | _ | _, sw⟩
  · exact rep_of_rules hV (univRule_printed sw hV) (contractRule_printed sw hV)
  · exact rep_of_rules hV (univRule_convention sw hV) (contractRule_convention sw hV)
  · exact rep_of_rules hV (univRule_plus sw hV) (contractRule_plus sw hV)

/-- **The prenex Switch is admissible under every reading**, in every system, given a variable of every
    type: if X and Y are two prenex forms of one expression, ⊢ X gives ⊢ Y. -/
theorem prenexAdm_all (R : Reading) (hV : ∀ τ, Nonempty (V τ)) : PrenexAdm S R :=
  prenexAdm_of_rep hV (rep_all R hV)

/-- Two prenex forms of one expression imply each other: ⊢ X ⊃ Y, under every reading, given a variable of
    every type. -/
theorem prenex_imp_all (R : Reading) (hV : ∀ τ, Nonempty (V τ)) {t : PE V} {X Y : PF V}
    (hX : Prenex t X) (hY : Prenex t Y) : Thm9 S R (R.imp X Y) :=
  prenexAdm_all R hV (PE.imp t t) _ _ (Prenex.imp R hX hX) (Prenex.imp R hX hY) (idt X)

/-- **✱9's method and ✱10's alternative method agree under every reading** (PM p. 144), given a variable of
    every type: `star9_iff_star10` with `rep_all`. -/
theorem star9_iff_star10_all (R : Reading) (hV : ∀ τ, Nonempty (V τ)) (q : QF V) :
    QThm S q ↔ Thm9 S R (q.toF9 R.defs) :=
  star9_iff_star10 hV (rep_all R hV) q

/-- A ✱9 proposition is a theorem, under any reading, exactly when it is a ✱10 theorem, written with ✱10's
    primitive ideas; given a variable of every type. -/
theorem thm9_iff_star10 (R : Reading) (hV : ∀ τ, Nonempty (V τ)) (X : PF V) :
    Thm9 S R X ↔ QThm S X.toQ :=
  ⟨thm9_toQ hV, fun h => Thm9.mp (qthm_toF9 hV (rep_all R hV) h) ((rep_all R hV).back X)⟩

/-- **The readings assert the same propositions**, given a variable of every type. So ✱8·13 adds no theorem
    to the definitions as printed. -/
theorem readings_agree (R R' : Reading) (hV : ∀ τ, Nonempty (V τ)) (X : PF V) :
    Thm9 S R X ↔ Thm9 S R' X :=
  (thm9_iff_star10 R hV X).trans (thm9_iff_star10 R' hV X).symm

/-- **The readings assert the same expressions**, given a variable of every type: each the proposition that
    its own definitions make of the expression. -/
theorem readings_agree_read (R R' : Reading) (hV : ∀ τ, Nonempty (V τ)) (t : PE V) :
    Thm9 S R (t.read R.defs) ↔ Thm9 S R' (t.read R'.defs) :=
  (readings_agree R R' hV _).trans
    ⟨prenexAdm_all R' hV t _ _ (prenex_read _ t) (prenex_read _ t),
     prenexAdm_all R' hV t _ _ (prenex_read _ t) (prenex_read _ t)⟩

/-- The same for the ✱9 propositions for which a ✱10 formula stands. -/
theorem readings_agree_toF9 (R R' : Reading) (hV : ∀ τ, Nonempty (V τ)) (q : QF V) :
    Thm9 S R (q.toF9 R.defs) ↔ Thm9 S R' (q.toF9 R'.defs) :=
  (star9_iff_star10_all R hV q).symm.trans (star9_iff_star10_all R' hV q)

/-- **p. 142 for ✱1–✱5**: every theorem of ✱1–✱5 holds when its letters are replaced by any propositions of
    ✱9, under every reading, given a variable of every type (`Rep.lift`: its proof from ✱1·1–✱1·6, with
    those propositions in it). -/
theorem lift_all (R : Reading) (hV : ∀ τ, Nonempty (V τ)) {t : F} (h : Thm t) (σ : String → PF V) :
    Thm9 S R (t.toF9 R.defs σ) :=
  (rep_all R hV).lift h σ

/-- ✱9·25 (= ✱10·12) `⊢ :. (x) . p ∨ φx . ⊃ : p . ∨ . (x) . φx` for every p and every function φ, under every
    reading, given a variable of every type. -/
theorem distrib_all (R : Reading) (hV : ∀ τ, Nonempty (V τ)) (p : PF V) {τ : Ty} (φ : V τ → PF V) :
    Thm9 S R (R.imp (.all fun x => R.or p (φ x)) (R.or p (.all φ))) :=
  (rep_all R hV).distrib hV p φ

/-- Every step of ✱8·13 is an implication under every reading, given a variable of every type: ⊢ X ⊃ Y,
    whatever the kinds of the two quantifiers and those before them. -/
theorem exch_imp_all (R : Reading) (hV : ∀ τ, Nonempty (V τ)) {k₁ k₂ : Bool} {X Y : PF V}
    (h : ExchStep k₁ k₂ X Y) : Thm9 S R (R.imp X Y) :=
  prenexAdm_all R hV (PE.imp (.pf X) (.pf Y)) _ _ (Prenex.imp Reading.prenexSwitch (.pf X) (.pf Y))
    (Prenex.imp R (.pf X) (.pf Y)) ((readings_agree Reading.prenexSwitch R hV _).1 (exch_imp_prenex h))

end PM.F9

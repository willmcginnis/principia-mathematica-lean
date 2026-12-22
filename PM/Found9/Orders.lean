import PM.Found9.Drinker
import PM.Found9.RepPrenex
/-!
  Lists of propositions proved for every order of their quantifiers at once, and `Rep` from two rules.

  ✱9's definitions put the quantifiers of a compound proposition in front in one order for each reading.
  To prove ✱1·2–✱1·6 for every proposition, this file proves *lists* of propositions, read as disjunctions,
  for every order in which their quantifiers can be taken out.

  - `OrderOf D Z Δ`: Z is the disjunction of the list Δ with its quantifiers in front, further
    quantifiers and disjuncts allowed. At each step Z takes out the first quantifier of one member of Δ
    (`Opens`), or it has a further quantifier: a universal one, or an existential one for which one value is
    enough. At the end every member is elementary and implies Z's matrix. A further quantifier may be a
    dummy, which binds nothing.
  - `EveryOrder D Δ`: every such Z is asserted. D is what counts as asserted (`Asserted`): the theorems of ✱9
    under a reading, or, in PM/Found9/NoDummy.lean, those of a restricted system.
  - What holds under every reading, without a rule that changes the order of quantifiers:
    `EveryOrder.exI`, from φc to (∃x) . φx for a member of the list, wherever its quantifier comes out;
    a merge of an order of Δ₁ and one of Δ₂ is an order of the two lists together (`OrderOf.merge`), and
    so is what a reading's definitions make of their disjunction; and, given a variable of every type, a
    member may be left out, its quantifiers becoming further ones (`OrderOf.drop`). In an order of a list a
    member may be replaced by a list of which it is an order (`OrderOf.comp`).
  - Two rules to be proved for each reading; PM/Found9/RepAll.lean proves them for each of the three
    definitions of ∨, given a variable of every type: `UnivRule`, from φc for every c to (x) . φx for a
    member of the list, wherever (x) comes out, and `ContractRule`, from a member that stands twice to the
    member once.
  - From `UnivRule`: `ExactOrder.every`, ∼M with the members of which M is a merge, by taking the two
    quantifiers of each matched pair together; and `sum_every`, the same for the two antecedents of ✱1·6,
    whose common q is cut. From both rules and a variable of every type: **`rep_of_rules`**, `Rep` for the
    reading.

  `OrderOf` and `ExactOrder` are defined by recursion on the proposition, not as inductive families indexed
  by it, so that they add no declaration above `Type` to the kernel census (docs/KERNEL_CENSUS.md, the
  universe levels of the closure of the derivation theorems). Where two propositions have to be compared, it
  is done through functions of the proposition: `IsEl`, `QuArg` (by `qu_arg`), and in `sum_every` its
  recursor.
-/
namespace PM.F9
open PF

variable {V : Ty → Type}

/-! ## Assertion

  The lists below are used twice: for the theorems of ✱9 under a reading (`Thm9 S R`), and in
  PM/Found9/NoDummy.lean for those of a restricted system. So they are stated for any notion D of being
  asserted of which `Asserted` holds. -/

/-- D holds of every ✱1–✱5 theorem with elementary propositions for its letters, and is kept by ✱1·1 for
    elementary propositions, by ✱9·13, and by the step from φy to (∃x) . φx (✱9·1 with ✱9·12). -/
class Asserted (D : PF V → Prop) : Prop where
  elift {t : F} : Thm t → ∀ σ : String → EF V, D (.el (t.toE σ))
  emp {a b : EF V} : D (.el a) → D (.el (EF.imp a b)) → D (.el b)
  gen {τ : Ty} {φ : V τ → PF V} : (∀ y, D (φ y)) → D (.all φ)
  exI {τ : Ty} {φ : V τ → PF V} (y : V τ) : D (φ y) → D (.ex φ)

/-- The theorems of ✱9, in any system and under any reading. -/
instance {S : Sys V} {R : Reading} : Asserted (Thm9 S R) := ⟨elift, emp, Thm9.gen, exI⟩

variable {D : PF V → Prop}

/-- ✱2·08 (Id) for an elementary proposition. -/
theorem Asserted.eId [Asserted D] (a : EF V) : D (.el (EF.imp a a)) :=
  Asserted.elift (t2_08 (.var "p")) (esub a a a)

/-! ## A quantified proposition as data -/

/-- Whether a proposition is elementary. -/
def IsEl : PF V → Prop
  | .el _ => True
  | .all _ => False
  | .ex _ => False

/-- A quantified proposition is not elementary. -/
theorem qu_not_el {k : Bool} {τ : Ty} {φ : V τ → PF V} (h : IsEl (PF.qu k φ)) : False := by
  cases k <;> exact h

/-- P of the kind, the type and the function of a proposition's first quantifier. -/
def QuArg (P : Bool → ∀ τ : Ty, (V τ → PF V) → Prop) : PF V → Prop
  | .el _ => False
  | .all φ => P true _ φ
  | .ex φ => P false _ φ

/-- Two quantified propositions that are the same have the same kind, type and function. -/
theorem qu_arg (P : Bool → ∀ τ : Ty, (V τ → PF V) → Prop) {k k' : Bool} {τ σ : Ty} {φ : V τ → PF V}
    {ψ : V σ → PF V} (e : PF.qu k φ = PF.qu k' ψ) (h : P k τ φ) : P k' σ ψ := by
  have h1 : QuArg P (PF.qu k φ) := by cases k <;> exact h
  have h2 : QuArg P (PF.qu k' ψ) := e ▸ h1
  cases k' <;> exact h2

/-- (x) . φx is not (∃y) . ψy. -/
theorem all_ne_ex {τ σ : Ty} {φ : V τ → PF V} {ψ : V σ → PF V} (e : PF.all φ = PF.ex ψ) : False :=
  qu_arg (fun k _ _ => Bool.rec (motive := fun _ => Prop) False True k) (k := true) (k' := false) e trivial

/-! ## Lists of propositions -/

/-- `Opens k Δ Δ'`: one member of Δ begins with a quantifier of kind k (`true` for (x), `false` for
    (∃x)); Δ' x is Δ with that quantifier taken out, its variable x. -/
inductive Opens (k : Bool) {τ : Ty} : List (PF V) → (V τ → List (PF V)) → Prop where
  | here (φ : V τ → PF V) (Γ : List (PF V)) : Opens k (PF.qu k φ :: Γ) fun x => φ x :: Γ
  | there (A : PF V) {Γ : List (PF V)} {Γ' : V τ → List (PF V)} :
      Opens k Γ Γ' → Opens k (A :: Γ) fun x => A :: Γ' x

/-- An elementary proposition that implies z. -/
def ElImplies (D : PF V → Prop) (z : EF V) : PF V → Prop
  | .el a => D (.el (EF.imp a z))
  | .all _ => False
  | .ex _ => False

/-- Every member of the list is elementary and implies z. -/
def AllImply (D : PF V → Prop) (z : EF V) : List (PF V) → Prop
  | [] => True
  | A :: Δ => ElImplies D z A ∧ AllImply D z Δ

/-- Every member of the list is elementary. -/
def AllEl : List (PF V) → Prop
  | [] => True
  | A :: Δ => IsEl A ∧ AllEl Δ

/-- **Z is an order of the list Δ**: the disjunction of its members with their quantifiers in front, each
    member's in its own order, with further quantifiers and disjuncts allowed. -/
def OrderOf (D : PF V → Prop) : PF V → List (PF V) → Prop
  | .el z, Δ => AllImply D z Δ
  | .all (τ := τ) Z, Δ => (∃ Δ' : V τ → List (PF V), Opens true Δ Δ' ∧ ∀ x, OrderOf D (Z x) (Δ' x)) ∨
      ∀ x, OrderOf D (Z x) Δ
  | .ex (τ := τ) Z, Δ => (∃ Δ' : V τ → List (PF V), Opens false Δ Δ' ∧ ∀ x, OrderOf D (Z x) (Δ' x)) ∨
      ∃ c, OrderOf D (Z c) Δ

/-- **Every order of the list Δ is asserted.** -/
def EveryOrder (D : PF V → Prop) (Δ : List (PF V)) : Prop :=
  ∀ Z, OrderOf D Z Δ → D Z

/-! ### Elementary steps -/

private abbrev P : F := .var "p"
private abbrev Q : F := .var "q"
private abbrev R' : F := .var "r"
private abbrev S' : F := .var "s"

/-- From ⊢ a ⊃ c infer ⊢ a ⊃ c ∨ d. -/
theorem imp_orL [Asserted D] {a c : EF V} (d : EF V) (h : D (.el (EF.imp a c))) :
    D (.el (EF.imp a (.or c d))) :=
  Asserted.emp h (Asserted.elift (complete (F.imp (F.imp P Q) (F.imp P (.or Q R'))) (by decide)) (esub a c d))

/-- From ⊢ a ⊃ d infer ⊢ a ⊃ c ∨ d. -/
theorem imp_orR [Asserted D] {a d : EF V} (c : EF V) (h : D (.el (EF.imp a d))) :
    D (.el (EF.imp a (.or c d))) :=
  Asserted.emp h (Asserted.elift (complete (F.imp (F.imp P R') (F.imp P (.or Q R'))) (by decide)) (esub a c d))

/-- From ⊢ a ⊃ b and ⊢ b ⊃ c infer ⊢ a ⊃ c. -/
theorem imp_trans_el [Asserted D] {a b c : EF V} (h : D (.el (EF.imp a b))) (h' : D (.el (EF.imp b c))) :
    D (.el (EF.imp a c)) :=
  Asserted.emp h' (Asserted.emp h (Asserted.elift (complete (F.imp (F.imp P Q) (F.imp (F.imp Q R')
    (F.imp P R'))) (by decide)) (esub a b c)))

/-- From ⊢ a ⊃ c and ⊢ ∼a ⊃ c infer ⊢ c. -/
theorem by_cases_el [Asserted D] {a c : EF V} (h : D (.el (EF.imp a c)))
    (h' : D (.el (EF.imp (.neg a) c))) : D (.el c) :=
  Asserted.emp h' (Asserted.emp h
    (Asserted.elift (complete (F.imp (F.imp P Q) (F.imp (F.imp (.neg P) Q) Q)) (by decide))
    (esub a c c)))

/-- From ⊢ a ⊃ c and ⊢ b ⊃ c infer ⊢ a ∨ b . ⊃ . c. -/
theorem or_elim_el [Asserted D] {a b c : EF V} (h : D (.el (EF.imp a c))) (h' : D (.el (EF.imp b c))) :
    D (.el (EF.imp (.or a b) c)) :=
  Asserted.emp h' (Asserted.emp h
    (Asserted.elift (complete (F.imp (F.imp P R') (F.imp (F.imp Q R') (F.imp (.or P Q) R')))
    (by decide)) (esub a b c)))

/-- The elementary part of ✱1·6: if ∼(q ⊃ r), ∼(p ∨ q), p and r each imply s, then ⊢ s. -/
theorem sum_cut_el [Asserted D] {p q r s : EF V} (h1 : D (.el (EF.imp (.neg (.or (.neg q) r)) s)))
    (h2 : D (.el (EF.imp (.neg (.or p q)) s))) (h3 : D (.el (EF.imp p s)))
    (h4 : D (.el (EF.imp r s))) : D (.el s) :=
  Asserted.emp h4 (Asserted.emp h3 (Asserted.emp h2 (Asserted.emp h1
    (Asserted.elift (complete (F.imp (F.imp (.neg (.or (.neg Q) R')) S')
    (F.imp (F.imp (.neg (.or P Q)) S') (F.imp (F.imp P S') (F.imp (F.imp R' S') S')))) (by decide))
    (Star9_31Printed.esub4 p q r s)))))

/-! ### Lists: appending and permuting -/

theorem Opens.app_right {k : Bool} {τ : Ty} {Γ : List (PF V)} {Γ' : V τ → List (PF V)}
    (h : Opens k Γ Γ') (Δ : List (PF V)) : Opens k (Γ ++ Δ) fun x => Γ' x ++ Δ := by
  induction h with
  | here φ Γ => exact .here φ (Γ ++ Δ)
  | there A _ ih => exact .there A ih

theorem Opens.app_left {k : Bool} {τ : Ty} {Γ : List (PF V)} {Γ' : V τ → List (PF V)}
    (h : Opens k Γ Γ') : ∀ Δ : List (PF V), Opens k (Δ ++ Γ) fun x => Δ ++ Γ' x
  | [] => h
  | A :: Δ => .there A (h.app_left Δ)

/-- The members in another order: the same quantifier can be taken out. -/
theorem Opens.perm {k : Bool} {τ : Ty} {Γ Δ : List (PF V)} (hp : Γ.Perm Δ) :
    ∀ {Γ' : V τ → List (PF V)}, Opens k Γ Γ' →
      ∃ Δ' : V τ → List (PF V), Opens k Δ Δ' ∧ ∀ x, (Γ' x).Perm (Δ' x) := by
  induction hp with
  | nil => intro Γ' h; cases h
  | cons A hp ih =>
    intro Γ' h
    cases h with
    | here φ Γ => exact ⟨_, .here φ _, fun _ => .cons _ hp⟩
    | there A h =>
      obtain ⟨Δ', h1, h2⟩ := ih h
      exact ⟨_, .there A h1, fun x => .cons _ (h2 x)⟩
  | swap A B Γ =>
    intro Γ' h
    cases h with
    | here φ Γ => exact ⟨_, .there _ (.here φ _), fun _ => .swap _ _ _⟩
    | there _ h =>
      cases h with
      | here φ Γ => exact ⟨_, .here φ _, fun _ => .swap _ _ _⟩
      | there _ h => exact ⟨_, .there _ (.there _ h), fun _ => .swap _ _ _⟩
  | trans _ _ ih1 ih2 =>
    intro Γ' h
    obtain ⟨Δ', h1, h2⟩ := ih1 h
    obtain ⟨Θ', h3, h4⟩ := ih2 h1
    exact ⟨Θ', h3, fun x => (h2 x).trans (h4 x)⟩

/-- The member whose quantifier is taken out, put first. -/
theorem Opens.front {k : Bool} {τ : Ty} {Γ : List (PF V)} {Γ' : V τ → List (PF V)} (h : Opens k Γ Γ') :
    ∃ (φ : V τ → PF V) (Δ : List (PF V)), Γ.Perm (PF.qu k φ :: Δ) ∧ ∀ x, (φ x :: Δ).Perm (Γ' x) := by
  induction h with
  | here φ Γ => exact ⟨φ, Γ, .refl _, fun _ => .refl _⟩
  | there A _ ih =>
    obtain ⟨φ, Δ, h1, h2⟩ := ih
    exact ⟨φ, A :: Δ, (List.Perm.cons A h1).trans (.swap _ _ _),
      fun x => (List.Perm.swap _ _ _).trans (.cons A (h2 x))⟩

theorem AllImply.perm {z : EF V} {Γ Δ : List (PF V)} (hp : Γ.Perm Δ) :
    AllImply D z Γ → AllImply D z Δ := by
  induction hp with
  | nil => exact id
  | cons _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | swap _ _ _ => exact fun h => ⟨h.2.1, h.1, h.2.2⟩
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

theorem AllEl.perm {Γ Δ : List (PF V)} (hp : Γ.Perm Δ) : AllEl Γ → AllEl Δ := by
  induction hp with
  | nil => exact id
  | cons _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | swap _ _ _ => exact fun h => ⟨h.2.1, h.1, h.2.2⟩
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

theorem AllEl.append : ∀ {Γ Δ : List (PF V)}, AllEl Γ → AllEl Δ → AllEl (Γ ++ Δ)
  | [], _, _, h => h
  | _ :: _, _, h, h' => ⟨h.1, AllEl.append h.2 h'⟩

/-- If a list of elementary propositions has a quantifier to take out, anything follows. -/
theorem AllEl.no_opens {k : Bool} {τ : Ty} {Γ : List (PF V)} {Γ' : V τ → List (PF V)} (h : AllEl Γ)
    (hk : Opens k Γ Γ') : False := by
  obtain ⟨φ, Δ, h1, _⟩ := hk.front
  exact qu_not_el (h.perm h1).1

theorem AllImply.append {z w : EF V} (f : ∀ A : PF V, ElImplies D z A → ElImplies D w A) :
    ∀ {Γ Δ : List (PF V)}, AllImply D z Γ → AllImply D w Δ → AllImply D w (Γ ++ Δ)
  | [], _, _, h => h
  | A :: _, _, h, h' => ⟨f A h.1, AllImply.append f h.2 h'⟩

theorem AllImply.mono {z w : EF V} (f : ∀ A : PF V, ElImplies D z A → ElImplies D w A) :
    ∀ {Γ : List (PF V)}, AllImply D z Γ → AllImply D w Γ
  | [], h => h
  | A :: _, h => ⟨f A h.1, AllImply.mono f h.2⟩

theorem AllImply.left {z : EF V} : ∀ {Γ Δ : List (PF V)}, AllImply D z (Γ ++ Δ) → AllImply D z Γ
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, AllImply.left h.2⟩

theorem AllImply.right {z : EF V} : ∀ {Γ Δ : List (PF V)}, AllImply D z (Γ ++ Δ) → AllImply D z Δ
  | [], _, h => h
  | _ :: _, _, h => AllImply.right h.2

/-! ## Orders of a list -/

theorem OrderOf.perm : ∀ {Z : PF V} {Γ Δ : List (PF V)}, OrderOf D Z Γ → Γ.Perm Δ → OrderOf D Z Δ
  | .el _, _, _, h, hp => AllImply.perm hp h
  | .all _, _, _, .inl ⟨_, hk, h⟩, hp =>
    have ⟨Δ', h1, h2⟩ := hk.perm hp
    .inl ⟨Δ', h1, fun x => (h x).perm (h2 x)⟩
  | .all _, _, _, .inr h, hp => .inr fun x => (h x).perm hp
  | .ex _, _, _, .inl ⟨_, hk, h⟩, hp =>
    have ⟨Δ', h1, h2⟩ := hk.perm hp
    .inl ⟨Δ', h1, fun x => (h x).perm (h2 x)⟩
  | .ex _, _, _, .inr ⟨c, h⟩, hp => .inr ⟨c, h.perm hp⟩

theorem EveryOrder.perm {Γ Δ : List (PF V)} (h : EveryOrder D Γ) (hp : Δ.Perm Γ) : EveryOrder D Δ :=
  fun Z hZ => h Z (hZ.perm hp)

/-- **A merge of an order of Δ₁ and an order of Δ₂ is an order of the two lists together.** So is what the
    definitions of ∨ of any reading make of their disjunction (`merge_disj`). -/
theorem OrderOf.merge [Asserted D] {X Y Z : PF V} (h : Merge X Y Z) : ∀ {Δ₁ Δ₂ : List (PF V)},
    OrderOf D X Δ₁ → OrderOf D Y Δ₂ → OrderOf D Z (Δ₁ ++ Δ₂) := by
  induction h with
  | el a b =>
    intro Δ₁ Δ₂ h1 h2
    refine AllImply.append (z := a) (fun A h => ?_) h1 (AllImply.mono (z := b) (fun A h => ?_) h2)
    · cases A with
      | el c => exact imp_orL b h
      | all _ => exact h
      | ex _ => exact h
    · cases A with
      | el c => exact imp_orR a h
      | all _ => exact h
      | ex _ => exact h
  | allL _ ih =>
    intro Δ₁ Δ₂ h1 h2
    rcases h1 with ⟨Δ', hk, h1⟩ | h1
    · exact .inl ⟨_, hk.app_right Δ₂, fun x => ih x (h1 x) h2⟩
    · exact .inr fun x => ih x (h1 x) h2
  | exL _ ih =>
    intro Δ₁ Δ₂ h1 h2
    rcases h1 with ⟨Δ', hk, h1⟩ | ⟨c, h1⟩
    · exact .inl ⟨_, hk.app_right Δ₂, fun x => ih x (h1 x) h2⟩
    · exact .inr ⟨c, ih c h1 h2⟩
  | allR _ ih =>
    intro Δ₁ Δ₂ h1 h2
    rcases h2 with ⟨Δ', hk, h2⟩ | h2
    · exact .inl ⟨_, hk.app_left Δ₁, fun x => ih x h1 (h2 x)⟩
    · exact .inr fun x => ih x h1 (h2 x)
  | exR _ ih =>
    intro Δ₁ Δ₂ h1 h2
    rcases h2 with ⟨Δ', hk, h2⟩ | ⟨c, h2⟩
    · exact .inl ⟨_, hk.app_left Δ₁, fun x => ih x h1 (h2 x)⟩
    · exact .inr ⟨c, ih c h1 h2⟩

/-- An order of W and Γ, for W an order of Δ, is an order of Δ and Γ. -/
theorem OrderOf.comp [Asserted D] : ∀ {Z W : PF V} {Γ Δ : List (PF V)}, OrderOf D Z (W :: Γ) →
    OrderOf D W Δ → OrderOf D Z (Δ ++ Γ)
  | .el _, .el w, _, _, h, hw => by
    refine AllImply.append (z := w) (fun A hA => ?_) hw h.2
    cases A with
    | el a => exact imp_trans_el hA h.1
    | all _ => exact hA
    | ex _ => exact hA
  | .el _, .all _, _, _, h, _ => h.1.elim
  | .el _, .ex _, _, _, h, _ => h.1.elim
  | .all _, _, Γ, Δ, .inl ⟨_, hk, h⟩, hw => by
    cases hk with
    | here φ =>
      rcases hw with ⟨Δ', hk', hw⟩ | hw
      · exact .inl ⟨_, hk'.app_right Γ, fun x => (h x).comp (hw x)⟩
      · exact .inr fun x => (h x).comp (hw x)
    | there _ hk => exact .inl ⟨_, hk.app_left Δ, fun x => (h x).comp hw⟩
  | .all _, _, _, _, .inr h, hw => .inr fun x => (h x).comp hw
  | .ex _, _, Γ, Δ, .inl ⟨_, hk, h⟩, hw => by
    cases hk with
    | here φ =>
      rcases hw with ⟨Δ', hk', hw⟩ | ⟨c, hw⟩
      · exact .inl ⟨_, hk'.app_right Γ, fun x => (h x).comp (hw x)⟩
      · exact .inr ⟨c, (h c).comp hw⟩
    | there _ hk => exact .inl ⟨_, hk.app_left Δ, fun x => (h x).comp hw⟩
  | .ex _, _, _, _, .inr ⟨c, h⟩, hw => .inr ⟨c, h.comp hw⟩

/-- An order of a list, denied twice, is an order of it. -/
theorem OrderOf.neg_neg [Asserted D] : ∀ {W : PF V} {Δ : List (PF V)}, OrderOf D W Δ →
    OrderOf D (PF.neg (PF.neg W)) Δ
  | .el w, _, h => AllImply.mono (z := w) (fun A hA => by
      cases A with
      | el a => exact imp_trans_el hA (Asserted.elift (t2_12 P) (esub w w w))
      | all _ => exact hA
      | ex _ => exact hA) h
  | .all _, _, .inl ⟨Δ', hk, h⟩ => .inl ⟨Δ', hk, fun x => (h x).neg_neg⟩
  | .all _, _, .inr h => .inr fun x => (h x).neg_neg
  | .ex _, _, .inl ⟨Δ', hk, h⟩ => .inl ⟨Δ', hk, fun x => (h x).neg_neg⟩
  | .ex _, _, .inr ⟨c, h⟩ => .inr ⟨c, h.neg_neg⟩

/-- A proposition is an order of itself alone. -/
theorem OrderOf.self [Asserted D] : ∀ X : PF V, OrderOf D X [X]
  | .el a => ⟨Asserted.eId a, trivial⟩
  | .all φ => .inl ⟨_, .here (k := true) φ [], fun x => OrderOf.self (φ x)⟩
  | .ex φ => .inl ⟨_, .here (k := false) φ [], fun x => OrderOf.self (φ x)⟩

/-- **A member may be left out**: its quantifiers are then further ones, its disjunct a further disjunct.
    An existential quantifier of it takes any value: this uses a variable of every type. -/
theorem OrderOf.drop (hV : ∀ τ, Nonempty (V τ)) : ∀ {Z Y : PF V} {Γ : List (PF V)},
    OrderOf D Z (Y :: Γ) → OrderOf D Z Γ
  | .el _, _, _, h => h.2
  | .all _, _, _, .inl ⟨_, hk, h⟩ => by
    cases hk with
    | here φ Γ => exact .inr fun x => (h x).drop hV
    | there A hk => exact .inl ⟨_, hk, fun x => (h x).drop hV⟩
  | .all _, _, _, .inr h => .inr fun x => (h x).drop hV
  | .ex _, _, _, .inl ⟨_, hk, h⟩ => by
    cases hk with
    | here φ Γ => exact (hV _).elim fun c => .inr ⟨c, (h c).drop hV⟩
    | there A hk => exact .inl ⟨_, hk, fun x => (h x).drop hV⟩
  | .ex _, _, _, .inr ⟨c, h⟩ => .inr ⟨c, h.drop hV⟩

/-- Every member but the first left out. -/
theorem OrderOf.head (hV : ∀ τ, Nonempty (V τ)) {Y Z : PF V} : ∀ {Γ : List (PF V)},
    OrderOf D Z (Y :: Γ) → OrderOf D Z [Y]
  | [], h => h
  | _ :: _, h => OrderOf.head hV ((h.perm (.swap _ _ _)).drop hV)

/-- More members: a list every order of which is asserted stays so. -/
theorem EveryOrder.weaken (hV : ∀ τ, Nonempty (V τ)) {Y : PF V} {Γ : List (PF V)}
    (h : EveryOrder D Γ) : EveryOrder D (Y :: Γ) := fun Z hZ => h Z (hZ.drop hV)

/-- An order of (∃x) . φx and Γ is one of φc and Γ: where (∃x) is taken out, c is the value that is
    enough. -/
theorem OrderOf.inst {τ : Ty} {φ : V τ → PF V} (c : V τ) : ∀ {Z : PF V} {Γ : List (PF V)},
    OrderOf D Z (.ex φ :: Γ) → OrderOf D Z (φ c :: Γ)
  | .el _, _, h => h.1.elim
  | .all _, _, .inl ⟨_, hk, h⟩ => by
    generalize hY : PF.ex φ = Y at hk
    cases hk with
    | here ψ Γ => exact (all_ne_ex hY.symm).elim
    | there A hk => subst hY; exact .inl ⟨_, .there _ hk, fun x => (h x).inst c⟩
  | .all _, _, .inr h => .inr fun x => (h x).inst c
  | .ex Z, Γ, .inl ⟨_, hk, h⟩ => by
    generalize hY : PF.ex φ = Y at hk
    cases hk with
    | here ψ =>
      exact qu_arg (fun _ σ ψ => ∀ Z : V σ → PF V, (∀ x, OrderOf D (Z x) (ψ x :: Γ)) →
        OrderOf D (.ex Z) (φ c :: Γ)) (k := false) (k' := false) hY (fun Z h => .inr ⟨c, h c⟩) Z h
    | there A hk => subst hY; exact .inl ⟨_, .there _ hk, fun x => (h x).inst c⟩
  | .ex _, _, .inr ⟨d, h⟩ => .inr ⟨d, h.inst c⟩

/-- **From φc to (∃x) . φx for a member of the list**, wherever (∃x) comes out: an order of (∃x) . φx and Γ
    is already one of φc and Γ (`OrderOf.inst`). -/
theorem EveryOrder.exI {τ : Ty} {φ : V τ → PF V} {Γ : List (PF V)} (c : V τ)
    (h : EveryOrder D (φ c :: Γ)) : EveryOrder D (.ex φ :: Γ) := fun Z hZ => h Z (hZ.inst c)

/-! ## The two rules to be proved for each reading -/

/-- **The rule for (x)**: from φc for every c to (x) . φx for a member of the list, wherever (x) comes out.
    An existential quantifier of another member may come out before (x), though its value depends on x. -/
def UnivRule (D : PF V → Prop) : Prop :=
  ∀ {τ : Ty} (φ : V τ → PF V) (Γ : List (PF V)), (∀ c, EveryOrder D (φ c :: Γ)) →
    EveryOrder D (.all φ :: Γ)

/-- **Contraction**: a member that stands twice may stand once. -/
def ContractRule (D : PF V → Prop) : Prop :=
  ∀ (p : PF V) (Γ : List (PF V)), EveryOrder D (p :: p :: Γ) → EveryOrder D (p :: Γ)

/-- The rule for (x), the member anywhere in the list. -/
theorem UnivRule.opens (hU : UnivRule D) {τ : Ty} {Δ : List (PF V)} {Δ' : V τ → List (PF V)}
    (hk : Opens true Δ Δ') (h : ∀ c, EveryOrder D (Δ' c)) : EveryOrder D Δ :=
  match hk.front with
  | ⟨φ, _, h1, h2⟩ => (hU φ _ fun c => (h c).perm (h2 c)).perm h1

/-- From φc to (∃x) . φx, the member anywhere in the list. -/
theorem EveryOrder.opens {τ : Ty} {Δ : List (PF V)} {Δ' : V τ → List (PF V)} (hk : Opens false Δ Δ')
    (c : V τ) (h : EveryOrder D (Δ' c)) : EveryOrder D Δ :=
  match hk.front with
  | ⟨φ, _, h1, h2⟩ => (EveryOrder.exI (φ := φ) c (h.perm (h2 c))).perm h1

/-! ## ∼M with the members of M -/

/-- M is a merge of exactly the members of Δ: no further quantifier, and its matrix implies whatever each
    member implies. -/
def ExactOrder (D : PF V → Prop) : PF V → List (PF V) → Prop
  | .el m, Δ => AllEl Δ ∧ ∀ z, AllImply D z Δ → D (.el (EF.imp m z))
  | .all (τ := τ) Z, Δ => ∃ Δ' : V τ → List (PF V), Opens true Δ Δ' ∧ ∀ x, ExactOrder D (Z x) (Δ' x)
  | .ex (τ := τ) Z, Δ => ∃ Δ' : V τ → List (PF V), Opens false Δ Δ' ∧ ∀ x, ExactOrder D (Z x) (Δ' x)

theorem ExactOrder.merge [Asserted D] {X Y Z : PF V} (h : Merge X Y Z) : ∀ {Δ₁ Δ₂ : List (PF V)},
    ExactOrder D X Δ₁ → ExactOrder D Y Δ₂ → ExactOrder D Z (Δ₁ ++ Δ₂) := by
  induction h with
  | el a b =>
    exact fun h1 h2 => ⟨h1.1.append h2.1, fun z hz => or_elim_el (h1.2 z hz.left) (h2.2 z hz.right)⟩
  | allL _ ih => exact fun ⟨_, hk, h1⟩ h2 => ⟨_, hk.app_right _, fun x => ih x (h1 x) h2⟩
  | exL _ ih => exact fun ⟨_, hk, h1⟩ h2 => ⟨_, hk.app_right _, fun x => ih x (h1 x) h2⟩
  | allR _ ih => exact fun h1 ⟨_, hk, h2⟩ => ⟨_, hk.app_left _, fun x => ih x h1 (h2 x)⟩
  | exR _ ih => exact fun h1 ⟨_, hk, h2⟩ => ⟨_, hk.app_left _, fun x => ih x h1 (h2 x)⟩

theorem ExactOrder.self : ∀ X : PF V, ExactOrder D X [X]
  | .el _ => ⟨⟨trivial, trivial⟩, fun _ hz => hz.1⟩
  | .all φ => ⟨_, .here (k := true) φ [], fun x => ExactOrder.self (φ x)⟩
  | .ex φ => ⟨_, .here (k := false) φ [], fun x => ExactOrder.self (φ x)⟩

/-- A list of elementary propositions: every order of it has only further quantifiers. -/
theorem every_el [Asserted D] {Δ : List (PF V)} (h0 : AllEl Δ) (h : ∀ z, AllImply D z Δ → D (.el z)) :
    ∀ Z : PF V, OrderOf D Z Δ → D Z
  | .el z, hz => h z hz
  | .all _, .inl ⟨_, hk, _⟩ => (h0.no_opens hk).elim
  | .all Z, .inr hz => Asserted.gen fun x => every_el h0 h (Z x) (hz x)
  | .ex _, .inl ⟨_, hk, _⟩ => (h0.no_opens hk).elim
  | .ex Z, .inr ⟨c, hz⟩ => Asserted.exI c (every_el h0 h (Z c) hz)

/-- **∼M with the members of which M is a merge, in every order.** Each quantifier of M stands once in ∼M,
    as its dual, and once in a member: the universal one of the two goes by the rule for (x), and the
    existential one takes its variable. -/
theorem ExactOrder.every [Asserted D] (hU : UnivRule D) : ∀ {M : PF V} {Δ : List (PF V)}, ExactOrder D M Δ →
    EveryOrder D (PF.neg M :: Δ)
  | .el _, _, h => every_el ⟨trivial, h.1⟩ fun z hz => by_cases_el (h.2 z hz.2) hz.1
  | .all Z, _, ⟨_, hk, h⟩ => hU.opens (.there _ hk) fun c =>
      EveryOrder.exI (φ := fun x => PF.neg (Z x)) c (ExactOrder.every hU (h c))
  | .ex Z, _, ⟨_, hk, h⟩ => hU (fun x => PF.neg (Z x)) _ fun c =>
      EveryOrder.opens (.there _ hk) c (ExactOrder.every hU (h c))

/-! ## The two antecedents of ✱1·6 -/

/-- **✱1·6 with its q cut**: ∼M₁, ∼M₂, p, r in every order, M₁ a merge of ∼q and r, M₂ one of p and q. A
    quantifier of p or of r is matched with its dual in ∼M₂ or ∼M₁, one of q in ∼M₂ with its dual in ∼M₁.
    By induction on the first merge, then on the second. -/
theorem sum_every [Asserted D] (hU : UnivRule D) {N r M₁ : PF V} (h : Merge N r M₁) :
    ∀ {q p M₂ : PF V}, N = PF.neg q → Merge p q M₂ → EveryOrder D [PF.neg M₁, PF.neg M₂, p, r] := by
  induction h with
  | el a b =>
    intro q p M₂ e h2
    induction h2 with
    | el c d =>
      have e' : a = .neg d := congrArg (fun X : PF V => PF.rec (motive := fun _ => EF V)
        (fun a => a) (fun _ _ => a) (fun _ _ => a) X) e
      subst e'
      exact every_el ⟨trivial, trivial, trivial, trivial, trivial⟩ fun z hz =>
        sum_cut_el hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1
    | @allL τ φ Y Z _ ih =>
      exact hU.opens (.there _ (.there _ (.here (k := true) φ _))) fun c =>
        EveryOrder.opens (.there _ (.here (k := false) (fun x => (Z x).neg) _)) c (ih c e)
    | @exL τ φ Y Z _ ih =>
      exact hU.opens (.there _ (.here (k := true) (fun x => (Z x).neg) _)) fun c =>
        EveryOrder.opens (.there _ (.there _ (.here (k := false) φ _))) c (ih c e)
    | @allR τ X ψ Z _ _ =>
      exact (qu_not_el (k := false) (φ := fun x => (ψ x).neg) (Eq.mp (congrArg IsEl e) trivial)).elim
    | @exR τ X ψ Z _ _ =>
      exact (qu_not_el (k := true) (φ := fun x => (ψ x).neg) (Eq.mp (congrArg IsEl e) trivial)).elim
  | @allR τ X ψ Z _ ih =>
    intro q p M₂ e h2
    exact hU.opens (.there _ (.there _ (.there _ (.here (k := true) ψ _)))) fun c =>
      EveryOrder.opens (.here (k := false) (fun x => (Z x).neg) _) c (ih c e h2)
  | @exR τ X ψ Z _ ih =>
    intro q p M₂ e h2
    exact hU.opens (.here (k := true) (fun x => (Z x).neg) _) fun c =>
      EveryOrder.opens (.there _ (.there _ (.there _ (.here (k := false) ψ _)))) c (ih c e h2)
  | @allL τ φ r Z₁ h1 ih =>
    intro q p M₂ e h2
    induction h2 with
    | el c d => exact (qu_not_el (k := true) (φ := φ) (Eq.mp (congrArg IsEl e.symm) trivial)).elim
    | @allL σ χ Y Z _ ih2 =>
      exact hU.opens (.there _ (.there _ (.here (k := true) χ _))) fun c =>
        EveryOrder.opens (.there _ (.here (k := false) (fun x => (Z x).neg) _)) c (ih2 c e)
    | @exL σ χ Y Z _ ih2 =>
      exact hU.opens (.there _ (.here (k := true) (fun x => (Z x).neg) _)) fun c =>
        EveryOrder.opens (.there _ (.there _ (.here (k := false) χ _))) c (ih2 c e)
    | allR _ _ => exact (all_ne_ex e).elim
    | @exR σ X ψ Z h3 _ =>
      -- (∃y) of q in the second merge, (y) of ∼q in the first
      refine qu_arg (fun _ σ χ => ∀ ψ Z : V σ → PF V, χ = (fun y => (ψ y).neg) →
          (∀ y, Merge X (ψ y) (Z y)) → EveryOrder D [PF.neg (.all Z₁), PF.neg (.ex Z), X, r])
        (k := true) (k' := true) (ψ := fun y => (ψ y).neg) e (fun ψ Z e h3 => ?_) ψ Z rfl h3
      exact hU.opens (.there _ (.here (k := true) (fun x => (Z x).neg) _)) fun c =>
        EveryOrder.opens (.here (k := false) (fun x => (Z₁ x).neg) _) c (ih c (congrFun e c) (h3 c))
  | @exL τ φ r Z₁ h1 ih =>
    intro q p M₂ e h2
    induction h2 with
    | el c d => exact (qu_not_el (k := false) (φ := φ) (Eq.mp (congrArg IsEl e.symm) trivial)).elim
    | @allL σ χ Y Z _ ih2 =>
      exact hU.opens (.there _ (.there _ (.here (k := true) χ _))) fun c =>
        EveryOrder.opens (.there _ (.here (k := false) (fun x => (Z x).neg) _)) c (ih2 c e)
    | @exL σ χ Y Z _ ih2 =>
      exact hU.opens (.there _ (.here (k := true) (fun x => (Z x).neg) _)) fun c =>
        EveryOrder.opens (.there _ (.there _ (.here (k := false) χ _))) c (ih2 c e)
    | exR _ _ => exact (all_ne_ex e.symm).elim
    | @allR σ X ψ Z h3 _ =>
      -- (y) of q in the second merge, (∃y) of ∼q in the first
      refine qu_arg (fun _ σ χ => ∀ ψ Z : V σ → PF V, χ = (fun y => (ψ y).neg) →
          (∀ y, Merge X (ψ y) (Z y)) → EveryOrder D [PF.neg (.ex Z₁), PF.neg (.all Z), X, r])
        (k := false) (k' := false) (ψ := fun y => (ψ y).neg) e (fun ψ Z e h3 => ?_) ψ Z rfl h3
      exact hU.opens (.here (k := true) (fun x => (Z₁ x).neg) _) fun c =>
        EveryOrder.opens (.there _ (.here (k := false) (fun x => (Z x).neg) _)) c
          (ih c (congrFun e c) (h3 c))

/-! ## `Rep` -/

/-- **`Rep` from the two rules**, for any reading, given a variable of every type. ✱1·4 and ✱1·5 are
    `ExactOrder.every` for the antecedent, ✱1·3 is it with the member p added (`EveryOrder.weaken`, which
    uses a variable of every type), ✱1·2 is it with a contraction, ✱1·6 is `sum_every`: in each case the
    proposition the definitions make is one order of the list. -/
theorem rep_of_rules {S : Sys V} {R : Reading} (hV : ∀ τ, Nonempty (V τ))
    (hU : UnivRule (Thm9 S R)) (hC : ContractRule (Thm9 S R)) :
    Rep S R := by
  have o : ∀ {Δ₁ Δ₂ : List (PF V)} {X Y : PF V}, OrderOf (Thm9 S R) X Δ₁ → OrderOf (Thm9 S R) Y Δ₂ →
      OrderOf (Thm9 S R) (R.or X Y) (Δ₁ ++ Δ₂) := fun h1 h2 => .merge (merge_disj R.defs _ _) h1 h2
  have x : ∀ {Δ₁ Δ₂ : List (PF V)} {X Y : PF V}, ExactOrder (Thm9 S R) X Δ₁ → ExactOrder (Thm9 S R) Y Δ₂ →
      ExactOrder (Thm9 S R) (R.or X Y) (Δ₁ ++ Δ₂) := fun h1 h2 => .merge (merge_disj R.defs _ _) h1 h2
  have s : ∀ X : PF V, OrderOf (Thm9 S R) X [X] := OrderOf.self
  have e : ∀ X : PF V, ExactOrder (Thm9 S R) X [X] := ExactOrder.self
  refine ⟨fun p => ?_, fun p q => ?_, fun p q => ?_, fun p q r => ?_, fun p q r => ?_⟩
  · have h1 : EveryOrder (Thm9 S R) [PF.neg (R.or p p), p, p] := (x (e p) (e p)).every hU
    have h2 : EveryOrder (Thm9 S R) [p, PF.neg (R.or p p)] :=
      hC p _ (h1.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)))
    exact h2 _ ((o (s _) (s p)).perm (.swap _ _ _))
  · have h1 : EveryOrder (Thm9 S R) [p, PF.neg q, q] := ((e q).every hU).weaken hV
    exact h1 _ ((o (s _) (o (s p) (s q))).perm (.swap _ _ _))
  · have h1 : EveryOrder (Thm9 S R) [PF.neg (R.or p q), p, q] := (x (e p) (e q)).every hU
    exact h1 _ ((o (s _) (o (s q) (s p))).perm (.cons _ (.swap _ _ _)))
  · have h1 : EveryOrder (Thm9 S R) [PF.neg (R.or p (R.or q r)), p, q, r] := (x (e p) (x (e q) (e r))).every hU
    exact h1 _ ((o (s _) (o (s q) (o (s p) (s r)))).perm (.cons _ (.swap _ _ _)))
  · have h1 : EveryOrder (Thm9 S R) [PF.neg (R.or (PF.neg q) r), PF.neg (R.or p q), p, r] :=
      sum_every hU (merge_disj R.defs _ _) rfl (merge_disj R.defs _ _)
    exact h1 _ (o (s _) (o (s _) (o (s p) (s r))))

end PM.F9

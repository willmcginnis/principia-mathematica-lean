import PM.Types.SignificancePilot
/-!
  Finding the kinds at which a formula can be read (docs/SIGNIFICANCE.md; claim B17 of docs/PM_CLAIMS.md).

  PM leaves the types to be gathered from the signs: "the values which the variable may take are all those with which
  the function is significant" (p. 48). For the fragment of PM/Types/Significance.lean this file gathers them by a
  function. `find p` returns nothing, or for each letter and each number that V, Λ, 1, 2 and ι carry in p a pattern: an
  unknown kind, "class of", "relation of … to …".

  - `find_none`: if it returns nothing, p can be read under no assignment.
  - `find_some`: if it returns patterns, then the assignments under which p can be read are those, and only those, that
    are had from the patterns by putting kinds for the unknowns (as far as the letters and numbers go).
  - `significant_iff`, and the instance after it: so it is decidable whether there is an assignment at all.
  - `found_iff`: the same as `find_some`, said of the letters and numbers that occur in p. For a given p the patterns
    are then a matter of computation, which Lean's kernel carries out: `check_found_star63_5` and the check theorems
    after it, for the formulas of the pilot. The patterns found agree with the conditions proved one by one in
    PM/Types/SignificancePilot.lean (`check_compat_star63_5` says it for ✱63·5).

  The method is unification. Each operation says something of the kinds of its parts, which is an equation between
  patterns (`Sign.eqs`, `Form.eqs`; that the equations say neither more nor less than `Compat` is `compat_iff_solves`).
  The equations are solved by substitution (`solve`): an unknown is replaced by the pattern that it is equal to, unless
  it occurs inside that pattern, and then there is no solution. (For x ∈ x a kind would have to be the kind of classes
  of things of itself.) No sign of the fragment asks for individuals or for any other particular type, so no pattern
  names one.

  What is found is where a formula is significant. Whether it is then true is another question, and `find` does not
  answer it.

  Every declaration here uses no axiom.
-/
namespace PM
namespace Signif

/-! ## Patterns and equations -/

set_option genInjectivity false in
/-- A pattern of kinds, with unknowns named by U. -/
inductive Pat (U : Type) where
  /-- an unknown kind -/
  | unk (u : U)
  /-- the kind of classes of things of the kind p -/
  | cls (p : Pat U)
  /-- the kind of relations of things of the kind p to things of the kind q -/
  | rel (p q : Pat U)
deriving DecidableEq

variable {U : Type}
namespace Pat
/-- The kind that a pattern stands for, when σ says what the unknowns are. -/
def val (σ : U → Arg) : Pat U → Arg
  | .unk u => σ u
  | .cls p => .cls (p.val σ)
  | .rel p q => .rel (p.val σ) (q.val σ)
/-- The pattern with a pattern for each unknown. -/
def bind {W : Type} (g : U → Pat W) : Pat U → Pat W
  | .unk u => g u
  | .cls p => .cls (p.bind g)
  | .rel p q => .rel (p.bind g) (q.bind g)
/-- the number of signs in a pattern -/
def size : Pat U → Nat
  | .unk _ => 1
  | .cls p => p.size + 1
  | .rel p q => p.size + q.size + 1
/-- the unknowns of a pattern, put before the list L -/
def vars : Pat U → List U → List U
  | .unk u, L => u :: L
  | .cls p, L => p.vars L
  | .rel p q, L => p.vars (q.vars L)
/-- A pattern for each unknown, then kinds for the unknowns of these: the same as kinds for the first unknowns. -/
theorem val_bind {W : Type} (g : U → Pat W) (τ : W → Arg) : (p : Pat U) → (p.bind g).val τ = p.val fun u => (g u).val τ
  | .unk _ => rfl
  | .cls p => congrArg Arg.cls (val_bind g τ p)
  | .rel p q => by show Arg.rel _ _ = Arg.rel _ _; rw [val_bind g τ p, val_bind g τ q]
/-- What a pattern stands for depends on what the unknowns are, and on nothing else. -/
theorem val_congr {σ τ : U → Arg} (h : ∀ u, σ u = τ u) : (p : Pat U) → p.val σ = p.val τ
  | .unk u => h u
  | .cls p => congrArg Arg.cls (val_congr h p)
  | .rel p q => by show Arg.rel _ _ = Arg.rel _ _; rw [val_congr h p, val_congr h q]
end Pat

/-- equations between patterns -/
abbrev Eqs (U : Type) := List (Pat U × Pat U)
/-- σ solves the equations. -/
def Solves (σ : U → Arg) : Eqs U → Prop
  | [] => True
  | (p, q) :: E => p.val σ = q.val σ ∧ Solves σ E
/-- the number of signs in the equations -/
def eqsSize : Eqs U → Nat
  | [] => 0
  | (p, q) :: E => p.size + q.size + eqsSize E
/-- the unknowns in them -/
def eqsVars : Eqs U → List U
  | [] => []
  | (p, q) :: E => p.vars (q.vars (eqsVars E))
theorem solves_append {σ : U → Arg} : (E E' : Eqs U) → (Solves σ (E ++ E') ↔ Solves σ E ∧ Solves σ E')
  | [], _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | (_, _) :: E, E' => (and_congr Iff.rfl (solves_append E E')).trans and_assoc.symm
theorem mem_vars_of_mem {v : U} : (p : Pat U) → (L : List U) → v ∈ L → v ∈ p.vars L
  | .unk _, _, h => .tail _ h
  | .cls p, L, h => mem_vars_of_mem p L h
  | .rel p q, L, h => mem_vars_of_mem p _ (mem_vars_of_mem q L h)
theorem cls_iff {k l : Arg} : Arg.cls k = .cls l ↔ k = l := ⟨fun h => Arg.noConfusion h id, congrArg _⟩
theorem rel_iff {k l k' l' : Arg} : Arg.rel k l = .rel k' l' ↔ k = k' ∧ l = l' :=
  ⟨fun h => Arg.noConfusion h fun a b => ⟨a, b⟩, fun ⟨a, b⟩ => by rw [a, b]⟩

/-- A solution as it is found: a list of unknowns with their patterns, each from the unknowns that come later. -/
abbrev Sol (U : Type) := List (U × Pat U)
/-- σ is as the list says. -/
def Obeys (σ : U → Arg) : Sol U → Prop
  | [] => True
  | (u, p) :: s => σ u = p.val σ ∧ Obeys σ s
theorem obeys_congr {σ τ : U → Arg} (h : ∀ u, σ u = τ u) : (s : Sol U) → Obeys σ s → Obeys τ s
  | [], _ => trivial
  | (u, p) :: s, ⟨a, b⟩ => ⟨(h u).symm.trans (a.trans (Pat.val_congr h p)), obeys_congr h s b⟩

/-! ## Solving them -/
section Solve
variable [DecidableEq U]
namespace Pat
/-- the unknown u occurs in the pattern -/
def has (u : U) : Pat U → Bool
  | .unk v => decide (v = u)
  | .cls p => p.has u
  | .rel p q => p.has u || q.has u
/-- the pattern with s for the unknown u -/
def put (u : U) (s : Pat U) : Pat U → Pat U
  | .unk v => if v = u then s else .unk v
  | .cls p => .cls (put u s p)
  | .rel p q => .rel (put u s p) (put u s q)
end Pat
/-- the equations with s for the unknown u -/
def subs (u : U) (s : Pat U) : Eqs U → Eqs U
  | [] => []
  | (p, q) :: E => (Pat.put u s p, Pat.put u s q) :: subs u s E

/-- One round: take the equations apart until one says of an unknown what it is, and give that to `next`. The number
    bounds the steps of the round. -/
def step (next : U → Pat U → Eqs U → Option (Sol U)) : Nat → Eqs U → Option (Sol U)
  | 0, _ => none
  | _ + 1, [] => some []
  | n + 1, (.unk u, p) :: E => if p = .unk u then step next n E else if p.has u then none else next u p E
  | _ + 1, (.cls p, .unk u) :: E => if p.has u then none else next u (.cls p) E
  | _ + 1, (.rel p q, .unk u) :: E => if (Pat.rel p q).has u then none else next u (.rel p q) E
  | n + 1, (.cls p, .cls q) :: E => step next n ((p, q) :: E)
  | n + 1, (.rel p q, .rel p' q') :: E => step next n ((p, p') :: (q, q') :: E)
  | _ + 1, (.cls _, .rel _ _) :: _ => none
  | _ + 1, (.rel _ _, .cls _) :: _ => none
/-- The equations solved, with n rounds at most. After each round there is one unknown less. -/
def solve : Nat → Eqs U → Option (Sol U)
  | 0 => fun _ => none
  | n + 1 => fun E => step (fun u p E => (solve n (subs u p E)).map ((u, p) :: ·)) (eqsSize E + 1) E

/-! ### What is found is a solution -/

/-- The way from the equations to the list found. -/
inductive Steps : Eqs U → Sol U → Prop where
  | nil : Steps [] []
  | same {u : U} {E : Eqs U} {s : Sol U} : Steps E s → Steps ((.unk u, .unk u) :: E) s
  | left {u : U} {p : Pat U} {E : Eqs U} {s : Sol U} : p.has u = false → Steps (subs u p E) s →
      Steps ((.unk u, p) :: E) ((u, p) :: s)
  | right {u : U} {p : Pat U} {E : Eqs U} {s : Sol U} : p.has u = false → Steps (subs u p E) s →
      Steps ((p, .unk u) :: E) ((u, p) :: s)
  | cls {p q : Pat U} {E : Eqs U} {s : Sol U} : Steps ((p, q) :: E) s → Steps ((.cls p, .cls q) :: E) s
  | rel {p q p' q' : Pat U} {E : Eqs U} {s : Sol U} : Steps ((p, p') :: (q, q') :: E) s →
      Steps ((.rel p q, .rel p' q') :: E) s
theorem step_steps {next : U → Pat U → Eqs U → Option (Sol U)}
    (hn : ∀ u p E s, next u p E = some s → ∃ t, s = (u, p) :: t ∧ Steps (subs u p E) t) :
    (n : Nat) → (E : Eqs U) → {s : Sol U} → step next n E = some s → Steps E s
  | 0, _, _, h => nomatch h
  | _ + 1, [], _, h => by cases h; exact .nil
  | n + 1, (.unk u, p) :: E, s, h => by
    change (if p = .unk u then step next n E else if p.has u then none else next u p E) = some s at h
    by_cases e : p = .unk u
    · rw [ite_eq_left e] at h; subst e; exact .same (step_steps hn n E h)
    · rw [ite_eq_right e] at h
      by_cases o : p.has u = true
      · rw [ite_eq_left o] at h; cases h
      · rw [ite_eq_right o] at h
        have ⟨_, e, h'⟩ := hn _ _ _ _ h
        subst e; exact .left (Bool.eq_false_iff.2 o) h'
  | _ + 1, (.cls p, .unk u) :: E, s, h => by
    change (if p.has u then none else next u (.cls p) E) = some s at h
    by_cases o : p.has u = true
    · rw [ite_eq_left o] at h; cases h
    · rw [ite_eq_right o] at h
      have ⟨_, e, h'⟩ := hn _ _ _ _ h
      subst e; exact .right (p := .cls p) (Bool.eq_false_iff.2 o) h'
  | _ + 1, (.rel p q, .unk u) :: E, s, h => by
    change (if (Pat.rel p q).has u then none else next u (.rel p q) E) = some s at h
    by_cases o : (Pat.rel p q).has u = true
    · rw [ite_eq_left o] at h; cases h
    · rw [ite_eq_right o] at h
      have ⟨_, e, h'⟩ := hn _ _ _ _ h
      subst e; exact .right (Bool.eq_false_iff.2 o) h'
  | n + 1, (.cls p, .cls q) :: E, _, h => .cls (step_steps hn n ((p, q) :: E) h)
  | n + 1, (.rel p q, .rel p' q') :: E, _, h => .rel (step_steps hn n ((p, p') :: (q, q') :: E) h)
  | _ + 1, (.cls _, .rel _ _) :: _, _, h => nomatch h
  | _ + 1, (.rel _ _, .cls _) :: _, _, h => nomatch h
theorem solve_steps : (n : Nat) → (E : Eqs U) → {s : Sol U} → solve n E = some s → Steps E s
  | 0, _, _, h => nomatch h
  | n + 1, E, _, h => step_steps (fun u p E s h => by
      cases e : solve n (subs u p E) with
      | none => rw [e] at h; cases h
      | some t => rw [e] at h; cases h; exact ⟨t, rfl, solve_steps n _ e⟩) _ E h

theorem val_put {σ : U → Arg} {u : U} {s : Pat U} (h : σ u = s.val σ) : (p : Pat U) → (Pat.put u s p).val σ = p.val σ
  | .unk v => by
    show Pat.val σ (if v = u then s else .unk v) = σ v
    by_cases e : v = u
    · rw [ite_eq_left e, e]; exact h.symm
    · rw [ite_eq_right e]; rfl
  | .cls p => congrArg Arg.cls (val_put h p)
  | .rel p q => by show Arg.rel _ _ = Arg.rel _ _; rw [val_put h p, val_put h q]
theorem solves_subs {σ : U → Arg} {u : U} {s : Pat U} (h : σ u = s.val σ) :
    (E : Eqs U) → (Solves σ (subs u s E) ↔ Solves σ E)
  | [] => Iff.rfl
  | (p, q) :: E => by
    show (Pat.put u s p).val σ = (Pat.put u s q).val σ ∧ _ ↔ p.val σ = q.val σ ∧ _
    rw [val_put h p, val_put h q]; exact and_congr Iff.rfl (solves_subs h E)
/-- What solves the equations is as the list says, and the other way round. -/
theorem Steps.sound {E : Eqs U} {s : Sol U} (h : Steps E s) (σ : U → Arg) : Solves σ E ↔ Obeys σ s := by
  induction h with
  | nil => exact Iff.rfl
  | same _ ih => exact ⟨fun h => ih.1 h.2, fun h => ⟨rfl, ih.2 h⟩⟩
  | left _ _ ih => exact ⟨fun ⟨a, b⟩ => ⟨a, ih.1 ((solves_subs a _).2 b)⟩,
      fun ⟨a, b⟩ => ⟨a, (solves_subs a _).1 (ih.2 b)⟩⟩
  | right _ _ ih => exact ⟨fun ⟨a, b⟩ => ⟨a.symm, ih.1 ((solves_subs a.symm _).2 b)⟩,
      fun ⟨a, b⟩ => ⟨a.symm, (solves_subs a _).1 (ih.2 b)⟩⟩
  | cls _ ih => exact (and_congr cls_iff Iff.rfl).trans ih
  | rel _ ih => exact (and_congr rel_iff Iff.rfl).trans (and_assoc.trans ih)

/-! ### Each unknown is given once, from later ones -/
theorem or_true {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> decide
/-- v occurs in the equations. -/
def InEqs (v : U) : Eqs U → Prop
  | [] => False
  | (p, q) :: E => (p.has v = true ∨ q.has v = true) ∨ InEqs v E
/-- v occurs in the list. -/
def InSol (v : U) : Sol U → Prop
  | [] => False
  | (u, p) :: s => (u = v ∨ p.has v = true) ∨ InSol v s
theorem has_put {u v : U} {s : Pat U} : (p : Pat U) → (Pat.put u s p).has v = true →
    s.has v = true ∨ (p.has v = true ∧ v ≠ u)
  | .unk w, h => by
    change (if w = u then s else .unk w).has v = true at h
    by_cases e : w = u
    · rw [ite_eq_left e] at h; exact .inl h
    · rw [ite_eq_right e] at h; exact .inr ⟨h, fun e' => e ((of_decide_eq_true h).trans e')⟩
  | .cls p, h => has_put p h
  | .rel p q, h => (or_true.1 h).elim (fun h => (has_put p h).imp id fun h => ⟨or_true.2 (.inl h.1), h.2⟩)
      fun h => (has_put q h).imp id fun h => ⟨or_true.2 (.inr h.1), h.2⟩
theorem inEqs_subs {u v : U} {s : Pat U} : (E : Eqs U) → InEqs v (subs u s E) →
    s.has v = true ∨ (InEqs v E ∧ v ≠ u)
  | [], h => h.elim
  | (p, q) :: E, h => h.elim (fun h => h.elim
      (fun h => (has_put p h).imp id fun h => ⟨.inl (.inl h.1), h.2⟩)
      fun h => (has_put q h).imp id fun h => ⟨.inl (.inr h.1), h.2⟩)
      fun h => (inEqs_subs E h).imp id fun h => ⟨.inr h.1, h.2⟩
/-- Taking an equation between relations apart brings in no unknown. -/
theorem inEqs_rel {v : U} {p q p' q' : Pat U} {E : Eqs U} (h : InEqs v ((p, p') :: (q, q') :: E)) :
    InEqs v ((.rel p q, .rel p' q') :: E) :=
  h.elim (fun h => .inl (h.imp (fun h => or_true.2 (.inl h)) fun h => or_true.2 (.inl h)))
    fun h => h.elim (fun h => .inl (h.imp (fun h => or_true.2 (.inr h)) fun h => or_true.2 (.inr h))) .inr
/-- What occurs in the list occurs in the equations. -/
theorem Steps.occurs {E : Eqs U} {s : Sol U} (h : Steps E s) (v : U) : InSol v s → InEqs v E := by
  have self : ∀ {u : U}, u = v → (Pat.unk u).has v = true := fun e => decide_eq_true e
  induction h with
  | nil => exact id
  | same _ ih => exact fun h => .inr (ih h)
  | left _ _ ih => exact fun h => h.elim (fun h => .inl (h.imp self id)) fun h =>
      (inEqs_subs _ (ih h)).elim (fun h => .inl (.inr h)) fun h => .inr h.1
  | right _ _ ih => exact fun h => h.elim (fun h => .inl (h.symm.imp id self)) fun h =>
      (inEqs_subs _ (ih h)).elim (fun h => .inl (.inl h)) fun h => .inr h.1
  | cls _ ih => exact ih
  | rel _ ih => exact fun h => inEqs_rel (ih h)
/-- In a list that is found an unknown occurs neither in its own pattern nor later. -/
def Fresh : Sol U → Prop
  | [] => True
  | (u, p) :: s => p.has u = false ∧ ¬ InSol u s ∧ Fresh s
theorem Steps.fresh {E : Eqs U} {s : Sol U} (h : Steps E s) : Fresh s := by
  have once : ∀ {u : U} {p : Pat U} {E : Eqs U} {s : Sol U}, p.has u = false → Steps (subs u p E) s → ¬ InSol u s :=
    fun o h i => (inEqs_subs _ (h.occurs _ i)).elim (fun h => nomatch o.symm.trans h) fun h => h.2 rfl
  induction h with
  | nil => exact trivial
  | same _ ih => exact ih
  | left o h ih => exact ⟨o, once o h, ih⟩
  | right o h ih => exact ⟨o, once o h, ih⟩
  | cls _ ih => exact ih
  | rel _ ih => exact ih

/-! ### The list as a pattern for each unknown -/

/-- The pattern that the list gives to an unknown, in terms of the unknowns that remain. -/
def gen : Sol U → U → Pat U
  | [] => .unk
  | (u, p) :: s => fun v => if v = u then p.bind (gen s) else gen s v
/-- What is as the list says is had from the patterns, -/
theorem gen_self {σ : U → Arg} : (s : Sol U) → Obeys σ s → ∀ v, σ v = (gen s v).val σ
  | [], _, _ => rfl
  | (u, p) :: s, ⟨h, h'⟩, v => by
    show _ = Pat.val σ (if v = u then p.bind (gen s) else gen s v)
    by_cases e : v = u
    · rw [ite_eq_left e, Pat.val_bind, e, h]; exact Pat.val_congr (gen_self s h') p
    · rw [ite_eq_right e]; exact gen_self s h' v
theorem val_off {σ τ : U → Arg} {u : U} (h : ∀ v, v ≠ u → σ v = τ v) :
    (p : Pat U) → p.has u = false → p.val σ = p.val τ
  | .unk v, h' => h v (of_decide_eq_false h')
  | .cls p, h' => congrArg Arg.cls (val_off h p h')
  | .rel p q, h' => by
    have o : ∀ b, (p.has u = b ∨ q.has u = b) → b = false := fun b hb => by
      cases b with
      | false => rfl
      | true => exact nomatch h'.symm.trans (or_true.2 hb)
    show Arg.rel _ _ = Arg.rel _ _
    rw [val_off h p (o _ (.inl rfl)), val_off h q (o _ (.inr rfl))]
theorem obeys_off {σ τ : U → Arg} {u : U} (h : ∀ v, v ≠ u → σ v = τ v) :
    (s : Sol U) → ¬ InSol u s → Obeys σ s → Obeys τ s
  | [], _, _ => trivial
  | (v, p) :: s, h', ⟨a, b⟩ => ⟨(h v fun e => h' (.inl (.inl e))).symm.trans (a.trans (val_off h p
      (Bool.eq_false_iff.2 fun o => h' (.inl (.inr o))))), obeys_off h s (fun i => h' (.inr i)) b⟩
/-- and whatever is put for the unknowns that remain, what is had from the patterns is as the list says. -/
theorem gen_obeys (τ : U → Arg) : (s : Sol U) → Fresh s → Obeys (fun v => (gen s v).val τ) s
  | [], _ => trivial
  | (u, p) :: s, ⟨h1, h2, h3⟩ => by
    have off : ∀ v, v ≠ u → (gen s v).val τ = (gen ((u, p) :: s) v).val τ := fun v hv => by
      show _ = Pat.val τ (if v = u then p.bind (gen s) else gen s v); rw [ite_eq_right hv]
    refine ⟨?_, obeys_off off s h2 (gen_obeys τ s h3)⟩
    show Pat.val τ (if u = u then p.bind (gen s) else gen s u) = _
    rw [ite_eq_left rfl, Pat.val_bind]; exact val_off off p h1

/-! ### If nothing is found there is no solution -/

/-- the number of classes and relations in a kind -/
def argSize : Arg → Nat
  | .ind _ => 0
  | .cls k => argSize k + 1
  | .rel k l => argSize k + argSize l + 1
theorem size_of_has {σ : U → Arg} {u : U} : (p : Pat U) → p.has u = true → argSize (σ u) ≤ argSize (p.val σ)
  | .unk _, h => Nat.le_of_eq (congrArg (fun v => argSize (σ v)) (of_decide_eq_true h).symm)
  | .cls p, h => Nat.le_succ_of_le (size_of_has p h)
  | .rel p q, h => (or_true.1 h).elim
      (fun h => Nat.le_succ_of_le (Nat.le_trans (size_of_has p h) (Nat.le_add_right _ _)))
      fun h => Nat.le_succ_of_le (Nat.le_trans (size_of_has q h) (Nat.le_add_left _ _))
/-- An unknown is not equal to a larger pattern in which it occurs. -/
theorem no_loop {σ : U → Arg} {u : U} : (p : Pat U) → p.has u = true → p ≠ .unk u → σ u ≠ p.val σ
  | .unk _, h, h', _ => h' (congrArg Pat.unk (of_decide_eq_true h))
  | .cls p, h, _, e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (size_of_has (σ := σ) p h))
      (Nat.le_of_eq (congrArg argSize e).symm))
  | .rel p q, h, _, e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (show argSize (σ u) ≤ argSize (p.val σ) + argSize (q.val σ) from
        (or_true.1 h).elim (fun h => Nat.le_trans (size_of_has p h) (Nat.le_add_right _ _))
          fun h => Nat.le_trans (size_of_has q h) (Nat.le_add_left _ _))) (Nat.le_of_eq (congrArg argSize e).symm))
/-- the list L without u -/
def drop (u : U) : List U → List U
  | [] => []
  | v :: L => if v = u then drop u L else v :: drop u L
theorem mem_drop {u v : U} (hv : v ≠ u) : (L : List U) → v ∈ L → v ∈ drop u L
  | w :: L, h => by
    show v ∈ (if w = u then drop u L else w :: drop u L)
    by_cases e : w = u
    · rw [ite_eq_left e]
      cases h with
      | head => exact absurd e hv
      | tail _ h => exact mem_drop hv L h
    · rw [ite_eq_right e]
      cases h with
      | head => exact .head _
      | tail _ h => exact .tail _ (mem_drop hv L h)
theorem length_drop (u : U) : (L : List U) → (drop u L).length ≤ L.length
  | [] => Nat.le_refl _
  | w :: L => by
    show (if w = u then drop u L else w :: drop u L).length ≤ _
    by_cases e : w = u
    · rw [ite_eq_left e]; exact Nat.le_succ_of_le (length_drop u L)
    · rw [ite_eq_right e]; exact Nat.succ_le_succ (length_drop u L)
theorem length_drop_lt {u : U} : (L : List U) → u ∈ L → (drop u L).length < L.length
  | w :: L, h => by
    show (if w = u then drop u L else w :: drop u L).length < _
    by_cases e : w = u
    · rw [ite_eq_left e]; exact Nat.lt_succ_of_le (length_drop u L)
    · rw [ite_eq_right e]
      cases h with
      | head => exact absurd rfl e
      | tail _ h => exact Nat.succ_lt_succ (length_drop_lt L h)
theorem size_split1 (a b c : Nat) : a + b + c + 1 ≤ a + 1 + (b + 1) + c := by
  have : a + 1 + (b + 1) + c = a + b + c + 1 + 1 := by
    rw [Nat.add_right_comm a 1 (b + 1)]
    show a + b + 1 + 1 + c = _
    rw [Nat.add_right_comm (a + b + 1) 1 c, Nat.add_right_comm (a + b) 1 c]
  rw [this]; exact Nat.le_succ _
theorem size_split2 (a b c d e : Nat) : a + c + (b + d + e) + 1 ≤ a + b + 1 + (c + d + 1) + e := by
  have : a + c + (b + d + e) = a + b + (c + d) + e := by rw [← Nat.add_assoc (a + c), Nat.add_add_add_comm a c b d]
  rw [this]; exact size_split1 _ _ _
theorem step_fail {L : List U} {next : U → Pat U → Eqs U → Option (Sol U)}
    (hn : ∀ u p E, p.has u = false → u ∈ L → (∀ v, p.has v = true → v ∈ L) → (∀ v, InEqs v E → v ∈ L) →
      next u p E = none → ∀ σ : U → Arg, σ u = p.val σ → ¬ Solves σ E) :
    (n : Nat) → (E : Eqs U) → eqsSize E < n → (∀ v, InEqs v E → v ∈ L) → step next n E = none →
    ∀ σ : U → Arg, ¬ Solves σ E
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, [], _, _, h => nomatch h
  | n + 1, (.unk u, p) :: E, hs, hL, h => fun σ hσ => by
    change (if p = .unk u then step next n E else if p.has u then none else next u p E) = none at h
    have self : (Pat.unk u).has u = true := decide_eq_true rfl
    by_cases e : p = .unk u
    · rw [ite_eq_left e] at h; subst e
      exact step_fail hn n E (Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
        (Nat.lt_add_of_pos_left (Nat.succ_pos _))) hs)) (fun v h => hL v (.inr h)) h σ hσ.2
    · rw [ite_eq_right e] at h
      by_cases o : p.has u = true
      · exact no_loop p o e hσ.1
      · rw [ite_eq_right o] at h
        exact hn u p E (Bool.eq_false_iff.2 o) (hL u (.inl (.inl self))) (fun v h => hL v (.inl (.inr h)))
          (fun v h => hL v (.inr h)) h σ hσ.1 hσ.2
  | _ + 1, (.cls p, .unk u) :: E, _, hL, h => fun σ hσ => by
    change (if p.has u then none else next u (.cls p) E) = none at h
    by_cases o : p.has u = true
    · exact no_loop (.cls p) o (fun h => nomatch h) hσ.1.symm
    · rw [ite_eq_right o] at h
      exact hn u (.cls p) E (Bool.eq_false_iff.2 o) (hL u (.inl (.inr (decide_eq_true rfl))))
        (fun v h => hL v (.inl (.inl h))) (fun v h => hL v (.inr h)) h σ hσ.1.symm hσ.2
  | _ + 1, (.rel p q, .unk u) :: E, _, hL, h => fun σ hσ => by
    change (if (Pat.rel p q).has u then none else next u (.rel p q) E) = none at h
    by_cases o : (Pat.rel p q).has u = true
    · exact no_loop (.rel p q) o (fun h => nomatch h) hσ.1.symm
    · rw [ite_eq_right o] at h
      exact hn u (.rel p q) E (Bool.eq_false_iff.2 o) (hL u (.inl (.inr (decide_eq_true rfl))))
        (fun v h => hL v (.inl (.inl h))) (fun v h => hL v (.inr h)) h σ hσ.1.symm hσ.2
  | n + 1, (.cls p, .cls q) :: E, hs, hL, h => fun σ hσ =>
    step_fail hn n ((p, q) :: E) (Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (size_split1 _ _ _) hs)) hL h σ
      ⟨cls_iff.1 hσ.1, hσ.2⟩
  | n + 1, (.rel p q, .rel p' q') :: E, hs, hL, h => fun σ hσ =>
    step_fail hn n ((p, p') :: (q, q') :: E) (Nat.lt_of_succ_lt_succ (Nat.lt_of_le_of_lt (size_split2 _ _ _ _ _) hs))
      (fun v h => hL v (inEqs_rel h)) h σ ⟨(rel_iff.1 hσ.1).1, (rel_iff.1 hσ.1).2, hσ.2⟩
  | _ + 1, (.cls _, .rel _ _) :: _, _, _, _ => fun _ hσ => nomatch hσ.1
  | _ + 1, (.rel _ _, .cls _) :: _, _, _, _ => fun _ hσ => nomatch hσ.1
theorem solve_fail : (n : Nat) → (E : Eqs U) → (L : List U) → L.length < n → (∀ v, InEqs v E → v ∈ L) →
    solve n E = none → ∀ σ : U → Arg, ¬ Solves σ E
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, E, L, hl, hE, h => step_fail (L := L) (fun u p E hp hu hpL hEL h σ hσ hE' => by
      cases e : solve n (subs u p E) with
      | some t => rw [e] at h; cases h
      | none =>
        exact solve_fail n _ (drop u L) (Nat.lt_of_lt_of_le (length_drop_lt L hu) (Nat.le_of_lt_succ hl)) (fun v hv =>
          have hne : v ≠ u := fun e => by
            subst e
            exact (inEqs_subs E hv).elim (fun h => nomatch hp.symm.trans h) fun h => h.2 rfl
          mem_drop hne L ((inEqs_subs E hv).elim (hpL v) fun h => hEL v h.1)) e σ ((solves_subs hσ E).2 hE'))
      _ E (Nat.lt_succ_self _) hE h
theorem mem_vars_of_has {v : U} : (p : Pat U) → (L : List U) → p.has v = true → v ∈ p.vars L
  | .unk u, L, h => by have e : u = v := of_decide_eq_true h; subst e; exact .head _
  | .cls p, L, h => mem_vars_of_has p L h
  | .rel p q, L, h => (or_true.1 h).elim (mem_vars_of_has p _) fun h => mem_vars_of_mem p _ (mem_vars_of_has q L h)
theorem mem_eqsVars {v : U} : (E : Eqs U) → InEqs v E → v ∈ eqsVars E
  | [], h => h.elim
  | (p, q) :: E, h => h.elim
      (fun h => h.elim (mem_vars_of_has p _) fun h => mem_vars_of_mem p _ (mem_vars_of_has q _ h))
      fun h => mem_vars_of_mem p _ (mem_vars_of_mem q _ (mem_eqsVars E h))

/-- The equations solved: nothing, or a pattern for each unknown. -/
def solveAll (E : Eqs U) : Option (U → Pat U) := (solve ((eqsVars E).length + 1) E).map gen
/-- If nothing is found, there is no solution. -/
theorem solveAll_none {E : Eqs U} (h : solveAll E = none) (σ : U → Arg) : ¬ Solves σ E := by
  unfold solveAll at h
  cases e : solve ((eqsVars E).length + 1) E with
  | some s => rw [e] at h; cases h
  | none => exact solve_fail _ E (eqsVars E) (Nat.lt_succ_self _) (fun _ => mem_eqsVars E) e σ
/-- If patterns are found, the solutions are what is had from them by putting kinds for their unknowns. -/
theorem solveAll_some {E : Eqs U} {g : U → Pat U} (h : solveAll E = some g) (σ : U → Arg) :
    Solves σ E ↔ ∃ τ : U → Arg, ∀ u, σ u = (g u).val τ := by
  unfold solveAll at h
  cases e : solve ((eqsVars E).length + 1) E with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h; cases h
    have st := solve_steps _ E e
    exact ⟨fun h => ⟨σ, gen_self s ((st.sound σ).1 h)⟩, fun ⟨τ, h⟩ =>
      (st.sound σ).2 (obeys_congr (fun u => (h u).symm) s (gen_obeys τ s st.fresh))⟩
end Solve

/-! ## The equations of a formula -/

deriving instance DecidableEq for Sign

set_option genInjectivity false in
/-- The unknown kinds of a formula: those of the letters, those that belong to the numbers of V, Λ, 1, 2 and ι, and for
    each operation the kinds that it asks of its parts. These need not be seen in the sign: the kind of the relata of R
    is not seen in D'R. -/
inductive Unk where
  /-- the kind of the letter n -/
  | letter (n : Nat)
  /-- the kind belonging to the number i -/
  | sign (i : Nat)
  /-- for an operation on classes, the kind of their members; for one on relations, that of the referents -/
  | first (t : Sign)
  /-- for an operation on relations, the kind of the relata -/
  | second (t : Sign)
deriving DecidableEq

/-- The pattern of a sign: what its form says of its kind. -/
def Sign.pat : Sign → Pat Unk
  | .letter n => .unk (.letter n)
  | .univ i => .cls (.unk (.sign i))
  | .null i => .cls (.unk (.sign i))
  | .one i => .cls (.cls (.unk (.sign i)))
  | .two i => .cls (.cls (.unk (.sign i)))
  | .compl α => .cls (.unk (.first (.compl α)))
  | .union α β => .cls (.unk (.first (.union α β)))
  | .inter α β => .cls (.unk (.first (.inter α β)))
  | .unit x => .cls x.pat
  | .sum κ => .cls (.unk (.first (.sum κ)))
  | .dom R => .cls (.unk (.first (.dom R)))
  | .cdom R => .cls (.unk (.second (.cdom R)))
  | .fld R => .cls (.unk (.first (.fld R)))
  | .ref R => .rel (.cls (.unk (.first (.ref R)))) (.unk (.second (.ref R)))
  | .limDom α R => .rel (.unk (.first (.limDom α R))) (.unk (.second (.limDom α R)))
  | .limCdom R β => .rel (.unk (.first (.limCdom R β))) (.unk (.second (.limCdom R β)))
  | .limBoth α R β => .rel (.unk (.first (.limBoth α R β))) (.unk (.second (.limBoth α R β)))
  | .arrow α β => .rel (.unk (.first (.arrow α β))) (.unk (.second (.arrow α β)))
  | .pair x y => .rel x.pat y.pat
  | .img R β => .cls (.unk (.first (.img R β)))
  | .rinter R T => .rel (.unk (.first (.rinter R T))) (.unk (.second (.rinter R T)))
  | .rsum lam => .rel (.unk (.first (.rsum lam))) (.unk (.second (.rsum lam)))
  | .cl α => .cls (.cls (.unk (.first (.cl α))))
  | .rl P => .cls (.rel (.unk (.first (.rl P))) (.unk (.second (.rl P))))
  | .iota i => .rel (.cls (.unk (.sign i))) (.unk (.sign i))
/-- The equations of a sign: what each operation in it asks of its parts. -/
def Sign.eqs : Sign → Eqs Unk
  | .letter _ => []
  | .univ _ => []
  | .null _ => []
  | .one _ => []
  | .two _ => []
  | .compl α => (α.pat, .cls (.unk (.first (.compl α)))) :: α.eqs
  | .union α β => (α.pat, .cls (.unk (.first (.union α β)))) :: (β.pat, .cls (.unk (.first (.union α β)))) ::
      (α.eqs ++ β.eqs)
  | .inter α β => (α.pat, .cls (.unk (.first (.inter α β)))) :: (β.pat, .cls (.unk (.first (.inter α β)))) ::
      (α.eqs ++ β.eqs)
  | .unit x => x.eqs
  | .sum κ => (κ.pat, .cls (.cls (.unk (.first (.sum κ))))) :: κ.eqs
  | .dom R => (R.pat, .rel (.unk (.first (.dom R))) (.unk (.second (.dom R)))) :: R.eqs
  | .cdom R => (R.pat, .rel (.unk (.first (.cdom R))) (.unk (.second (.cdom R)))) :: R.eqs
  | .fld R => (R.pat, .rel (.unk (.first (.fld R))) (.unk (.first (.fld R)))) :: R.eqs
  | .ref R => (R.pat, .rel (.unk (.first (.ref R))) (.unk (.second (.ref R)))) :: R.eqs
  | .limDom α R => (α.pat, .cls (.unk (.first (.limDom α R)))) ::
      (R.pat, .rel (.unk (.first (.limDom α R))) (.unk (.second (.limDom α R)))) :: (α.eqs ++ R.eqs)
  | .limCdom R β => (R.pat, .rel (.unk (.first (.limCdom R β))) (.unk (.second (.limCdom R β)))) ::
      (β.pat, .cls (.unk (.second (.limCdom R β)))) :: (R.eqs ++ β.eqs)
  | .limBoth α R β => (α.pat, .cls (.unk (.first (.limBoth α R β)))) ::
      (R.pat, .rel (.unk (.first (.limBoth α R β))) (.unk (.second (.limBoth α R β)))) ::
      (β.pat, .cls (.unk (.second (.limBoth α R β)))) :: (α.eqs ++ (R.eqs ++ β.eqs))
  | .arrow α β => (α.pat, .cls (.unk (.first (.arrow α β)))) :: (β.pat, .cls (.unk (.second (.arrow α β)))) ::
      (α.eqs ++ β.eqs)
  | .pair x y => x.eqs ++ y.eqs
  | .img R β => (R.pat, .rel (.unk (.first (.img R β))) (.unk (.second (.img R β)))) ::
      (β.pat, .cls (.unk (.second (.img R β)))) :: (R.eqs ++ β.eqs)
  | .rinter R T => (R.pat, .rel (.unk (.first (.rinter R T))) (.unk (.second (.rinter R T)))) ::
      (T.pat, .rel (.unk (.first (.rinter R T))) (.unk (.second (.rinter R T)))) :: (R.eqs ++ T.eqs)
  | .rsum lam => (lam.pat, .cls (.rel (.unk (.first (.rsum lam))) (.unk (.second (.rsum lam))))) :: lam.eqs
  | .cl α => (α.pat, .cls (.unk (.first (.cl α)))) :: α.eqs
  | .rl P => (P.pat, .rel (.unk (.first (.rl P))) (.unk (.second (.rl P)))) :: P.eqs
  | .iota _ => []
/-- The equations of a formula. α ⊂ β asks of α and β what α ∪ β does, ∃!α what −α does, R ⪽ S what R ∩̇ S does, and
    ∃̇!R what Rl'R does. -/
def Form.eqs : Form → Eqs Unk
  | .mem x α => (α.pat, .cls x.pat) :: (x.eqs ++ α.eqs)
  | .eq x y => (x.pat, y.pat) :: (x.eqs ++ y.eqs)
  | .sub α β => (Sign.union α β).eqs
  | .ex α => (Sign.compl α).eqs
  | .holds x R y => (R.pat, .rel x.pat y.pat) :: (x.eqs ++ (R.eqs ++ y.eqs))
  | .rsub R T => (Sign.rinter R T).eqs
  | .rex R => (Sign.rl R).eqs
  | .neg p => p.eqs
  | .or p q => p.eqs ++ q.eqs
  | .all _ p => p.eqs

/-! ### The same equations, fewer times -/

/-- β is −α. -/
def isCompl (α : Sign) : Sign → Bool
  | .compl β => decide (α = β)
  | .letter _ => false
  | .univ _ => false
  | .null _ => false
  | .one _ => false
  | .two _ => false
  | .union _ _ => false
  | .inter _ _ => false
  | .unit _ => false
  | .sum _ => false
  | .dom _ => false
  | .cdom _ => false
  | .fld _ => false
  | .ref _ => false
  | .limDom _ _ => false
  | .limCdom _ _ => false
  | .limBoth _ _ _ => false
  | .arrow _ _ => false
  | .pair _ _ => false
  | .img _ _ => false
  | .rinter _ _ => false
  | .rsum _ => false
  | .cl _ => false
  | .rl _ => false
  | .iota _ => false
theorem isCompl_eq {α : Sign} : {β : Sign} → isCompl α β = true → β = .compl α
  | .compl _, h => congrArg Sign.compl (of_decide_eq_true h).symm
/-- α ∪ −α names α twice, and so its equations are listed twice in `Sign.eqs`: four times in t₀'t₀'α, and so on. Here
    they are listed once in α ∪ −α, and once in α ↑ α. `find` solves this list, which says the same (`solves_quick`). -/
def Sign.quick : Sign → Eqs Unk
  | .letter _ => []
  | .univ _ => []
  | .null _ => []
  | .one _ => []
  | .two _ => []
  | .compl α => (α.pat, .cls (.unk (.first (.compl α)))) :: α.quick
  | .union α β => (α.pat, .cls (.unk (.first (.union α β)))) :: (β.pat, .cls (.unk (.first (.union α β)))) ::
      (cond (isCompl α β) ((α.pat, .cls (.unk (.first β))) :: α.quick) (α.quick ++ β.quick))
  | .inter α β => (α.pat, .cls (.unk (.first (.inter α β)))) :: (β.pat, .cls (.unk (.first (.inter α β)))) ::
      (α.quick ++ β.quick)
  | .unit x => x.quick
  | .sum κ => (κ.pat, .cls (.cls (.unk (.first (.sum κ))))) :: κ.quick
  | .dom R => (R.pat, .rel (.unk (.first (.dom R))) (.unk (.second (.dom R)))) :: R.quick
  | .cdom R => (R.pat, .rel (.unk (.first (.cdom R))) (.unk (.second (.cdom R)))) :: R.quick
  | .fld R => (R.pat, .rel (.unk (.first (.fld R))) (.unk (.first (.fld R)))) :: R.quick
  | .ref R => (R.pat, .rel (.unk (.first (.ref R))) (.unk (.second (.ref R)))) :: R.quick
  | .limDom α R => (α.pat, .cls (.unk (.first (.limDom α R)))) ::
      (R.pat, .rel (.unk (.first (.limDom α R))) (.unk (.second (.limDom α R)))) :: (α.quick ++ R.quick)
  | .limCdom R β => (R.pat, .rel (.unk (.first (.limCdom R β))) (.unk (.second (.limCdom R β)))) ::
      (β.pat, .cls (.unk (.second (.limCdom R β)))) :: (R.quick ++ β.quick)
  | .limBoth α R β => (α.pat, .cls (.unk (.first (.limBoth α R β)))) ::
      (R.pat, .rel (.unk (.first (.limBoth α R β))) (.unk (.second (.limBoth α R β)))) ::
      (β.pat, .cls (.unk (.second (.limBoth α R β)))) :: (α.quick ++ (R.quick ++ β.quick))
  | .arrow α β => (α.pat, .cls (.unk (.first (.arrow α β)))) :: (β.pat, .cls (.unk (.second (.arrow α β)))) ::
      (cond (decide (α = β)) α.quick (α.quick ++ β.quick))
  | .pair x y => x.quick ++ y.quick
  | .img R β => (R.pat, .rel (.unk (.first (.img R β))) (.unk (.second (.img R β)))) ::
      (β.pat, .cls (.unk (.second (.img R β)))) :: (R.quick ++ β.quick)
  | .rinter R T => (R.pat, .rel (.unk (.first (.rinter R T))) (.unk (.second (.rinter R T)))) ::
      (T.pat, .rel (.unk (.first (.rinter R T))) (.unk (.second (.rinter R T)))) :: (R.quick ++ T.quick)
  | .rsum lam => (lam.pat, .cls (.rel (.unk (.first (.rsum lam))) (.unk (.second (.rsum lam))))) :: lam.quick
  | .cl α => (α.pat, .cls (.unk (.first (.cl α)))) :: α.quick
  | .rl P => (P.pat, .rel (.unk (.first (.rl P))) (.unk (.second (.rl P)))) :: P.quick
  | .iota _ => []
/-- The equations of a formula, in the same way. -/
def Form.quick : Form → Eqs Unk
  | .mem x α => (α.pat, .cls x.pat) :: (x.quick ++ α.quick)
  | .eq x y => (x.pat, y.pat) :: (x.quick ++ y.quick)
  | .sub α β => (Sign.union α β).quick
  | .ex α => (Sign.compl α).quick
  | .holds x R y => (R.pat, .rel x.pat y.pat) :: (x.quick ++ (R.quick ++ y.quick))
  | .rsub R T => (Sign.rinter R T).quick
  | .rex R => (Sign.rl R).quick
  | .neg p => p.quick
  | .or p q => p.quick ++ q.quick
  | .all _ p => p.quick
theorem solves_app {σ : Unk → Arg} {A A' B B' : Eqs Unk} (h : Solves σ A ↔ Solves σ A')
    (h' : Solves σ B ↔ Solves σ B') :
    Solves σ (A ++ B) ↔ Solves σ (A' ++ B') :=
  (solves_append A B).trans ((and_congr h h').trans (solves_append A' B').symm)
/-- The shorter list says the same: for a sign, -/
theorem Sign.solves_quick {σ : Unk → Arg} : (t : Sign) → (Solves σ t.quick ↔ Solves σ t.eqs)
  | .letter _ => Iff.rfl
  | .univ _ => Iff.rfl
  | .null _ => Iff.rfl
  | .one _ => Iff.rfl
  | .two _ => Iff.rfl
  | .compl a => and_congr Iff.rfl a.solves_quick
  | .union α β => and_congr Iff.rfl (and_congr Iff.rfl (by
      cases h : isCompl α β with
      | false => exact solves_app α.solves_quick β.solves_quick
      | true =>
        cases isCompl_eq h
        exact (and_congr Iff.rfl α.solves_quick).trans
          (Iff.trans ⟨fun h => ⟨h.2, h⟩, And.right⟩ (solves_append α.eqs (Sign.compl α).eqs).symm)))
  | .inter a b => and_congr Iff.rfl (and_congr Iff.rfl (solves_app a.solves_quick b.solves_quick))
  | .unit x => x.solves_quick
  | .sum a => and_congr Iff.rfl a.solves_quick
  | .dom a => and_congr Iff.rfl a.solves_quick
  | .cdom a => and_congr Iff.rfl a.solves_quick
  | .fld a => and_congr Iff.rfl a.solves_quick
  | .ref a => and_congr Iff.rfl a.solves_quick
  | .limDom a b => and_congr Iff.rfl (and_congr Iff.rfl (solves_app a.solves_quick b.solves_quick))
  | .limCdom a b => and_congr Iff.rfl (and_congr Iff.rfl (solves_app a.solves_quick b.solves_quick))
  | .limBoth α R β => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (solves_app α.solves_quick (solves_app R.solves_quick β.solves_quick))))
  | .arrow α β => and_congr Iff.rfl (and_congr Iff.rfl (by
      cases h : decide (α = β) with
      | false => exact solves_app α.solves_quick β.solves_quick
      | true =>
        cases of_decide_eq_true h
        exact α.solves_quick.trans (Iff.trans ⟨fun h => ⟨h, h⟩, And.right⟩ (solves_append α.eqs α.eqs).symm)))
  | .pair x y => solves_app x.solves_quick y.solves_quick
  | .img a b => and_congr Iff.rfl (and_congr Iff.rfl (solves_app a.solves_quick b.solves_quick))
  | .rinter a b => and_congr Iff.rfl (and_congr Iff.rfl (solves_app a.solves_quick b.solves_quick))
  | .rsum a => and_congr Iff.rfl a.solves_quick
  | .cl a => and_congr Iff.rfl a.solves_quick
  | .rl a => and_congr Iff.rfl a.solves_quick
  | .iota _ => Iff.rfl
/-- and for a formula. -/
theorem Form.solves_quick {σ : Unk → Arg} : (p : Form) → (Solves σ p.quick ↔ Solves σ p.eqs)
  | .mem x α => and_congr Iff.rfl (solves_app x.solves_quick α.solves_quick)
  | .eq x y => and_congr Iff.rfl (solves_app x.solves_quick y.solves_quick)
  | .sub α β => (Sign.union α β).solves_quick
  | .ex α => (Sign.compl α).solves_quick
  | .holds x R y => and_congr Iff.rfl (solves_app x.solves_quick (solves_app R.solves_quick y.solves_quick))
  | .rsub R T => (Sign.rinter R T).solves_quick
  | .rex R => (Sign.rl R).solves_quick
  | .neg p => p.solves_quick
  | .or p q => solves_app p.solves_quick q.solves_quick
  | .all _ p => p.solves_quick

/-! ### They say what `Compat` says -/
variable {Γ : Kinds}

/-- the kind named by `first t`, under Γ (for a sign without parts the value does not matter) -/
def firstKind (Γ : Kinds) : Sign → Arg
  | .letter _ => .ind .ind
  | .univ _ => .ind .ind
  | .null _ => .ind .ind
  | .one _ => .ind .ind
  | .two _ => .ind .ind
  | .unit _ => .ind .ind
  | .compl α => mem1 (kd Γ α)
  | .union α _ => mem1 (kd Γ α)
  | .inter α _ => mem1 (kd Γ α)
  | .sum κ => mem1 (mem1 (kd Γ κ))
  | .dom R => fst (kd Γ R)
  | .cdom R => fst (kd Γ R)
  | .fld R => fst (kd Γ R)
  | .ref R => fst (kd Γ R)
  | .limDom _ R => fst (kd Γ R)
  | .limCdom R _ => fst (kd Γ R)
  | .limBoth _ R _ => fst (kd Γ R)
  | .arrow α _ => mem1 (kd Γ α)
  | .pair _ _ => .ind .ind
  | .img R _ => fst (kd Γ R)
  | .rinter R _ => fst (kd Γ R)
  | .rsum lam => fst (mem1 (kd Γ lam))
  | .cl α => mem1 (kd Γ α)
  | .rl P => fst (kd Γ P)
  | .iota _ => .ind .ind
/-- the kind named by `second t` -/
def secondKind (Γ : Kinds) : Sign → Arg
  | .letter _ => .ind .ind
  | .univ _ => .ind .ind
  | .null _ => .ind .ind
  | .one _ => .ind .ind
  | .two _ => .ind .ind
  | .unit _ => .ind .ind
  | .compl _ => .ind .ind
  | .union _ _ => .ind .ind
  | .inter _ _ => .ind .ind
  | .sum _ => .ind .ind
  | .fld _ => .ind .ind
  | .dom R => snd (kd Γ R)
  | .cdom R => snd (kd Γ R)
  | .ref R => snd (kd Γ R)
  | .limDom _ R => snd (kd Γ R)
  | .limCdom R _ => snd (kd Γ R)
  | .limBoth _ R _ => snd (kd Γ R)
  | .arrow _ β => mem1 (kd Γ β)
  | .pair _ _ => .ind .ind
  | .img R _ => snd (kd Γ R)
  | .rinter R _ => snd (kd Γ R)
  | .rsum lam => snd (mem1 (kd Γ lam))
  | .cl _ => .ind .ind
  | .rl P => snd (kd Γ P)
  | .iota _ => .ind .ind
/-- The unknowns under an assignment. -/
def Kinds.unk (Γ : Kinds) : Unk → Arg
  | .letter n => Γ.letter n
  | .sign i => Γ.sign i
  | .first t => firstKind Γ t
  | .second t => secondKind Γ t
/-- A sign that can be read at a kind has a pattern that stands for that kind, -/
theorem Reads.pat_val : {t : Sign} → {k : Arg} → Reads Γ t k → t.pat.val Γ.unk = k
  | _, _, .letter _ h => h
  | _, _, .univ _ h => congrArg Arg.cls h
  | _, _, .null _ h => congrArg Arg.cls h
  | _, _, .one _ h => congrArg (fun k => Arg.cls (.cls k)) h
  | _, _, .two _ h => congrArg (fun k => Arg.cls (.cls k)) h
  | _, _, .compl a => congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq
  | _, _, .union a _ => congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq
  | _, _, .inter a _ => congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq
  | _, _, .unit a => congrArg Arg.cls a.pat_val
  | _, _, .sum a => congrArg (fun k => Arg.cls (mem1 (mem1 k))) a.kd_eq
  | _, _, .dom a => congrArg (fun k => Arg.cls (fst k)) a.kd_eq
  | _, _, .cdom a => congrArg (fun k => Arg.cls (snd k)) a.kd_eq
  | _, _, .fld a => congrArg (fun k => Arg.cls (fst k)) a.kd_eq
  | _, _, .ref a => congrArg (fun k => Arg.rel (.cls (fst k)) (snd k)) a.kd_eq
  | _, _, .limDom _ b => congrArg (fun k => Arg.rel (fst k) (snd k)) b.kd_eq
  | _, _, .limCdom a _ => congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq
  | _, _, .limBoth _ b _ => congrArg (fun k => Arg.rel (fst k) (snd k)) b.kd_eq
  | _, _, .arrow a b => rel_congr (congrArg mem1 a.kd_eq) (congrArg mem1 b.kd_eq)
  | _, _, .pair a b => rel_congr a.pat_val b.pat_val
  | _, _, .img a _ => congrArg (fun k => Arg.cls (fst k)) a.kd_eq
  | _, _, .rinter a _ => congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq
  | _, _, .rsum a => congrArg (fun k => Arg.rel (fst (mem1 k)) (snd (mem1 k))) a.kd_eq
  | _, _, .cl a => congrArg (fun k => Arg.cls (.cls (mem1 k))) a.kd_eq
  | _, _, .rl a => congrArg (fun k => Arg.cls (.rel (fst k) (snd k))) a.kd_eq
  | _, _, .iota _ h => congrArg (fun k => Arg.rel (.cls k) k) h
/-- and its equations are solved. -/
theorem Reads.solves : {t : Sign} → {k : Arg} → Reads Γ t k → Solves Γ.unk t.eqs
  | _, _, .letter _ _ => trivial
  | _, _, .univ _ _ => trivial
  | _, _, .null _ _ => trivial
  | _, _, .one _ _ => trivial
  | _, _, .two _ _ => trivial
  | _, _, .compl a => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq).symm, a.solves⟩
  | _, _, .union a b => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq).symm,
      b.pat_val.trans (congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq).symm, (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, _, .inter a b => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq).symm,
      b.pat_val.trans (congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq).symm, (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, _, .unit a => a.solves
  | _, _, .sum a => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (.cls (mem1 (mem1 k)))) a.kd_eq).symm, a.solves⟩
  | _, _, .dom a => ⟨a.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq).symm, a.solves⟩
  | _, _, .cdom a => ⟨a.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq).symm, a.solves⟩
  | _, _, .fld a => ⟨a.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (fst k)) a.kd_eq).symm, a.solves⟩
  | _, _, .ref a => ⟨a.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq).symm, a.solves⟩
  | _, _, .limDom a b => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (fst k)) b.kd_eq).symm,
      b.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) b.kd_eq).symm,
      (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, _, .limCdom a b => ⟨a.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq).symm,
      b.pat_val.trans (congrArg (fun k => Arg.cls (snd k)) a.kd_eq).symm, (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, _, .limBoth a b c => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (fst k)) b.kd_eq).symm,
      b.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) b.kd_eq).symm,
      c.pat_val.trans (congrArg (fun k => Arg.cls (snd k)) b.kd_eq).symm,
      (solves_append _ _).2 ⟨a.solves, (solves_append _ _).2 ⟨b.solves, c.solves⟩⟩⟩
  | _, _, .arrow a b => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq).symm,
      b.pat_val.trans (congrArg (fun k => Arg.cls (mem1 k)) b.kd_eq).symm, (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, _, .pair a b => (solves_append _ _).2 ⟨a.solves, b.solves⟩
  | _, _, .img a b => ⟨a.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq).symm,
      b.pat_val.trans (congrArg (fun k => Arg.cls (snd k)) a.kd_eq).symm, (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, _, .rinter a b => ⟨a.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq).symm,
      b.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq).symm,
      (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, _, .rsum a => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (.rel (fst (mem1 k)) (snd (mem1 k)))) a.kd_eq).symm,
      a.solves⟩
  | _, _, .cl a => ⟨a.pat_val.trans (congrArg (fun k => Arg.cls (mem1 k)) a.kd_eq).symm, a.solves⟩
  | _, _, .rl a => ⟨a.pat_val.trans (congrArg (fun k => Arg.rel (fst k) (snd k)) a.kd_eq).symm, a.solves⟩
  | _, _, .iota _ _ => trivial
/-- So for a formula. -/
theorem PReads.solves : {p : Form} → PReads Γ p → Solves Γ.unk p.eqs
  | _, .mem a b => ⟨b.pat_val.trans (congrArg Arg.cls a.pat_val).symm, (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, .eq a b => ⟨a.pat_val.trans b.pat_val.symm, (solves_append _ _).2 ⟨a.solves, b.solves⟩⟩
  | _, .sub a b => (Reads.union a b).solves
  | _, .ex a => (Reads.compl a).solves
  | _, .holds a r b => ⟨r.pat_val.trans (by rw [Pat.val, a.pat_val, b.pat_val]),
      (solves_append _ _).2 ⟨a.solves, (solves_append _ _).2 ⟨r.solves, b.solves⟩⟩⟩
  | _, .rsub a b => (Reads.rinter a b).solves
  | _, .rex a => (Reads.rl a).solves
  | _, .neg a => a.solves
  | _, .or a b => (solves_append _ _).2 ⟨a.solves, b.solves⟩
  | _, .all _ a => a.solves
/-- a reading at the kind k, k being l -/
def Reads.cast {t : Sign} {k l : Arg} (r : Reads Γ t k) (h : k = l) : Reads Γ t l := h ▸ r
section Back
variable {σ : Unk → Arg} (h1 : ∀ n, Γ.letter n = σ (.letter n)) (h2 : ∀ i, Γ.sign i = σ (.sign i))
include h1 h2
/-- And if the equations of a sign are solved, it can be read at the kind that its pattern stands for. -/
theorem Sign.reads_of : (t : Sign) → Solves σ t.eqs → Nonempty (Reads Γ t (t.pat.val σ))
  | .letter n, _ => ⟨.letter n (h1 n)⟩
  | .univ i, _ => ⟨.univ i (h2 i)⟩
  | .null i, _ => ⟨.null i (h2 i)⟩
  | .one i, _ => ⟨.one i (h2 i)⟩
  | .two i, _ => ⟨.two i (h2 i)⟩
  | .compl α, ⟨e, h⟩ => (Sign.reads_of α h).elim fun a => ⟨.compl (a.cast e)⟩
  | .union α β, ⟨e, e', h⟩ => (Sign.reads_of α ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of β ((solves_append _ _).1 h).2).elim fun b => ⟨.union (a.cast e) (b.cast e')⟩
  | .inter α β, ⟨e, e', h⟩ => (Sign.reads_of α ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of β ((solves_append _ _).1 h).2).elim fun b => ⟨.inter (a.cast e) (b.cast e')⟩
  | .unit x, h => (Sign.reads_of x h).elim fun a => ⟨.unit a⟩
  | .sum κ, ⟨e, h⟩ => (Sign.reads_of κ h).elim fun a => ⟨.sum (a.cast e)⟩
  | .dom R, ⟨e, h⟩ => (Sign.reads_of R h).elim fun a => ⟨.dom (a.cast e)⟩
  | .cdom R, ⟨e, h⟩ => (Sign.reads_of R h).elim fun a => ⟨.cdom (a.cast e)⟩
  | .fld R, ⟨e, h⟩ => (Sign.reads_of R h).elim fun a => ⟨.fld (a.cast e)⟩
  | .ref R, ⟨e, h⟩ => (Sign.reads_of R h).elim fun a => ⟨.ref (a.cast e)⟩
  | .limDom α R, ⟨e, e', h⟩ => (Sign.reads_of α ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of R ((solves_append _ _).1 h).2).elim fun b => ⟨.limDom (a.cast e) (b.cast e')⟩
  | .limCdom R β, ⟨e, e', h⟩ => (Sign.reads_of R ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of β ((solves_append _ _).1 h).2).elim fun b => ⟨.limCdom (a.cast e) (b.cast e')⟩
  | .limBoth α R β, ⟨e, e', e'', h⟩ =>
      have h' := (solves_append _ _).1 h; have h'' := (solves_append _ _).1 h'.2
      (Sign.reads_of α h'.1).elim fun a => (Sign.reads_of R h''.1).elim fun b =>
        (Sign.reads_of β h''.2).elim fun c => ⟨.limBoth (a.cast e) (b.cast e') (c.cast e'')⟩
  | .arrow α β, ⟨e, e', h⟩ => (Sign.reads_of α ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of β ((solves_append _ _).1 h).2).elim fun b => ⟨.arrow (a.cast e) (b.cast e')⟩
  | .pair x y, h => (Sign.reads_of x ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of y ((solves_append _ _).1 h).2).elim fun b => ⟨.pair a b⟩
  | .img R β, ⟨e, e', h⟩ => (Sign.reads_of R ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of β ((solves_append _ _).1 h).2).elim fun b => ⟨.img (a.cast e) (b.cast e')⟩
  | .rinter R T, ⟨e, e', h⟩ => (Sign.reads_of R ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of T ((solves_append _ _).1 h).2).elim fun b => ⟨.rinter (a.cast e) (b.cast e')⟩
  | .rsum lam, ⟨e, h⟩ => (Sign.reads_of lam h).elim fun a => ⟨.rsum (a.cast e)⟩
  | .cl α, ⟨e, h⟩ => (Sign.reads_of α h).elim fun a => ⟨.cl (a.cast e)⟩
  | .rl P, ⟨e, h⟩ => (Sign.reads_of P h).elim fun a => ⟨.rl (a.cast e)⟩
  | .iota i, _ => ⟨.iota i (h2 i)⟩
/-- So for a formula. -/
theorem Form.compat_of : (p : Form) → Solves σ p.eqs → Compat Γ p
  | .mem x α, ⟨e, h⟩ => (Sign.reads_of h1 h2 x ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of h1 h2 α ((solves_append _ _).1 h).2).elim fun b => ⟨.mem a (b.cast e)⟩
  | .eq x y, ⟨e, h⟩ => (Sign.reads_of h1 h2 x ((solves_append _ _).1 h).1).elim fun a =>
      (Sign.reads_of h1 h2 y ((solves_append _ _).1 h).2).elim fun b => ⟨.eq (a.cast e) b⟩
  | .sub α β, h => (Sign.reads_of h1 h2 (.union α β) h).elim fun r => match r with | .union a b => ⟨.sub a b⟩
  | .ex α, h => (Sign.reads_of h1 h2 (.compl α) h).elim fun r => match r with | .compl a => ⟨.ex a⟩
  | .holds x R y, ⟨e, h⟩ =>
      have h' := (solves_append _ _).1 h; have h'' := (solves_append _ _).1 h'.2
      (Sign.reads_of h1 h2 x h'.1).elim fun a => (Sign.reads_of h1 h2 R h''.1).elim fun b =>
        (Sign.reads_of h1 h2 y h''.2).elim fun c => ⟨.holds a (b.cast e) c⟩
  | .rsub R T, h => (Sign.reads_of h1 h2 (.rinter R T) h).elim fun r => match r with | .rinter a b => ⟨.rsub a b⟩
  | .rex R, h => (Sign.reads_of h1 h2 (.rl R) h).elim fun r => match r with | .rl a => ⟨.rex a⟩
  | .neg p, h => compat_neg.2 (Form.compat_of p h)
  | .or p q, h => compat_or.2
      ⟨Form.compat_of p ((solves_append _ _).1 h).1, Form.compat_of q ((solves_append _ _).1 h).2⟩
  | .all _ p, h => compat_all.2 (Form.compat_of p h)
end Back
/-- **The equations say neither more nor less than `Compat`**: p can be read under Γ if and only if its equations have a
    solution that gives the letters and the numbers the kinds that Γ gives them. -/
theorem compat_iff_solves {p : Form} : Compat Γ p ↔
    ∃ σ : Unk → Arg, (∀ n, Γ.letter n = σ (.letter n)) ∧ (∀ i, Γ.sign i = σ (.sign i)) ∧ Solves σ p.eqs :=
  ⟨fun ⟨r⟩ => ⟨Γ.unk, fun _ => rfl, fun _ => rfl, r.solves⟩, fun ⟨_, h1, h2, h⟩ => p.compat_of h1 h2 h⟩

/-! ## The function -/

/-- **The kinds at which p can be read**: nothing, or a pattern for each unknown. -/
def find (p : Form) : Option (Unk → Pat Unk) := solveAll p.quick
/-- **Complete.** If `find` returns nothing, p can be read under no assignment. -/
theorem find_none {p : Form} (h : find p = none) (Γ : Kinds) : ¬ Compat Γ p := fun c =>
  (compat_iff_solves.1 c).elim fun σ hσ => solveAll_none h σ (p.solves_quick.2 hσ.2.2)
/-- **Sound, and as general as can be.** If `find` returns patterns, then p can be read under Γ if and only if the kinds
    that Γ gives to the letters and the numbers are had from the patterns by putting kinds for the unknowns. -/
theorem find_some {p : Form} {g : Unk → Pat Unk} (h : find p = some g) (Γ : Kinds) : Compat Γ p ↔
    ∃ τ : Unk → Arg, (∀ n, Γ.letter n = (g (.letter n)).val τ) ∧ ∀ i, Γ.sign i = (g (.sign i)).val τ :=
  compat_iff_solves.trans
    ⟨fun ⟨σ, h1, h2, h3⟩ => ((solveAll_some h σ).1 (p.solves_quick.2 h3)).elim fun τ hτ =>
        ⟨τ, fun n => (h1 n).trans (hτ _), fun i => (h2 i).trans (hτ _)⟩,
      fun ⟨τ, h1, h2⟩ => ⟨fun u => (g u).val τ, h1, h2, p.solves_quick.1 ((solveAll_some h _).2 ⟨τ, fun _ => rfl⟩)⟩⟩
/-- There is an assignment under which p can be read if and only if `find` returns something, -/
theorem significant_iff (p : Form) : (∃ Γ, Compat Γ p) ↔ (find p).isSome = true := by
  cases h : find p with
  | none => exact ⟨fun ⟨Γ, c⟩ => (find_none h Γ c).elim, fun h => nomatch h⟩
  | some g => exact ⟨fun _ => rfl, fun _ => ⟨⟨fun n => (g (.letter n)).val fun _ => .ind .ind,
      fun i => (g (.sign i)).val fun _ => .ind .ind⟩, (find_some h _).2 ⟨_, fun _ => rfl, fun _ => rfl⟩⟩⟩
/-- so it is decidable. -/
instance (p : Form) : Decidable (∃ Γ, Compat Γ p) := decidable_of_iff _ (significant_iff p).symm

/-! ## The condition for a formula, in the letters and numbers that it has -/

/-- n is in the list. -/
def inList (n : Nat) : List Nat → Bool
  | [] => false
  | m :: L => decide (m = n) || inList n L
/-- The letters of the sign are in the list ls, and the numbers of its V, Λ, 1, 2 and ι in the list ss. -/
def Sign.within (ls ss : List Nat) : Sign → Bool
  | .letter n => inList n ls
  | .univ i => inList i ss
  | .null i => inList i ss
  | .one i => inList i ss
  | .two i => inList i ss
  | .compl α => α.within ls ss
  | .union α β => α.within ls ss && β.within ls ss
  | .inter α β => α.within ls ss && β.within ls ss
  | .unit x => x.within ls ss
  | .sum κ => κ.within ls ss
  | .dom R => R.within ls ss
  | .cdom R => R.within ls ss
  | .fld R => R.within ls ss
  | .ref R => R.within ls ss
  | .limDom α R => α.within ls ss && R.within ls ss
  | .limCdom R β => R.within ls ss && β.within ls ss
  | .limBoth α R β => α.within ls ss && (R.within ls ss && β.within ls ss)
  | .arrow α β => α.within ls ss && β.within ls ss
  | .pair x y => x.within ls ss && y.within ls ss
  | .img R β => R.within ls ss && β.within ls ss
  | .rinter R T => R.within ls ss && T.within ls ss
  | .rsum lam => lam.within ls ss
  | .cl α => α.within ls ss
  | .rl P => P.within ls ss
  | .iota i => inList i ss
/-- The same for a formula. -/
def Form.within (ls ss : List Nat) : Form → Bool
  | .mem x α => x.within ls ss && α.within ls ss
  | .eq x y => x.within ls ss && y.within ls ss
  | .sub α β => α.within ls ss && β.within ls ss
  | .ex α => α.within ls ss
  | .holds x R y => x.within ls ss && (R.within ls ss && y.within ls ss)
  | .rsub R T => R.within ls ss && T.within ls ss
  | .rex R => R.within ls ss
  | .neg p => p.within ls ss
  | .or p q => p.within ls ss && q.within ls ss
  | .all _ p => p.within ls ss
theorem and_true' {a b : Bool} : (a && b) = true → a = true ∧ b = true := by cases a <;> cases b <;> decide
section Move
variable {Γ' : Kinds} {ls ss : List Nat} (h1 : ∀ n, inList n ls = true → Γ.letter n = Γ'.letter n)
  (h2 : ∀ i, inList i ss = true → Γ.sign i = Γ'.sign i)
include h1 h2
/-- A reading depends on the kinds of the letters and numbers that occur, and on nothing else. -/
theorem Reads.move : {t : Sign} → {k : Arg} → Reads Γ t k → t.within ls ss = true → Nonempty (Reads Γ' t k)
  | _, _, .letter n h, w => ⟨.letter n ((h1 n w).symm.trans h)⟩
  | _, _, .univ i h, w => ⟨.univ i ((h2 i w).symm.trans h)⟩
  | _, _, .null i h, w => ⟨.null i ((h2 i w).symm.trans h)⟩
  | _, _, .one i h, w => ⟨.one i ((h2 i w).symm.trans h)⟩
  | _, _, .two i h, w => ⟨.two i ((h2 i w).symm.trans h)⟩
  | _, _, .compl a, w => (Reads.move a w).elim fun a => ⟨.compl a⟩
  | _, _, .union a b, w => (Reads.move a (and_true' w).1).elim fun a => (Reads.move b (and_true' w).2).elim fun b =>
      ⟨.union a b⟩
  | _, _, .inter a b, w => (Reads.move a (and_true' w).1).elim fun a => (Reads.move b (and_true' w).2).elim fun b =>
      ⟨.inter a b⟩
  | _, _, .unit a, w => (Reads.move a w).elim fun a => ⟨.unit a⟩
  | _, _, .sum a, w => (Reads.move a w).elim fun a => ⟨.sum a⟩
  | _, _, .dom a, w => (Reads.move a w).elim fun a => ⟨.dom a⟩
  | _, _, .cdom a, w => (Reads.move a w).elim fun a => ⟨.cdom a⟩
  | _, _, .fld a, w => (Reads.move a w).elim fun a => ⟨.fld a⟩
  | _, _, .ref a, w => (Reads.move a w).elim fun a => ⟨.ref a⟩
  | _, _, .limDom a b, w => (Reads.move a (and_true' w).1).elim fun a => (Reads.move b (and_true' w).2).elim fun b =>
      ⟨.limDom a b⟩
  | _, _, .limCdom a b, w => (Reads.move a (and_true' w).1).elim fun a => (Reads.move b (and_true' w).2).elim fun b =>
      ⟨.limCdom a b⟩
  | _, _, .limBoth a b c, w => (Reads.move a (and_true' w).1).elim fun a =>
      (Reads.move b (and_true' (and_true' w).2).1).elim fun b =>
        (Reads.move c (and_true' (and_true' w).2).2).elim fun c => ⟨.limBoth a b c⟩
  | _, _, .arrow a b, w => (Reads.move a (and_true' w).1).elim fun a => (Reads.move b (and_true' w).2).elim fun b =>
      ⟨.arrow a b⟩
  | _, _, .pair a b, w => (Reads.move a (and_true' w).1).elim fun a => (Reads.move b (and_true' w).2).elim fun b =>
      ⟨.pair a b⟩
  | _, _, .img a b, w => (Reads.move a (and_true' w).1).elim fun a => (Reads.move b (and_true' w).2).elim fun b =>
      ⟨.img a b⟩
  | _, _, .rinter a b, w => (Reads.move a (and_true' w).1).elim fun a => (Reads.move b (and_true' w).2).elim fun b =>
      ⟨.rinter a b⟩
  | _, _, .rsum a, w => (Reads.move a w).elim fun a => ⟨.rsum a⟩
  | _, _, .cl a, w => (Reads.move a w).elim fun a => ⟨.cl a⟩
  | _, _, .rl a, w => (Reads.move a w).elim fun a => ⟨.rl a⟩
  | _, _, .iota i h, w => ⟨.iota i ((h2 i w).symm.trans h)⟩
/-- So for a formula. -/
theorem PReads.move : {p : Form} → PReads Γ p → p.within ls ss = true → Compat Γ' p
  | _, .mem a b, w => (a.move h1 h2 (and_true' w).1).elim fun a =>
      (b.move h1 h2 (and_true' w).2).elim fun b => ⟨.mem a b⟩
  | _, .eq a b, w => (a.move h1 h2 (and_true' w).1).elim fun a =>
      (b.move h1 h2 (and_true' w).2).elim fun b => ⟨.eq a b⟩
  | _, .sub a b, w => (a.move h1 h2 (and_true' w).1).elim fun a =>
      (b.move h1 h2 (and_true' w).2).elim fun b => ⟨.sub a b⟩
  | _, .ex a, w => (a.move h1 h2 w).elim fun a => ⟨.ex a⟩
  | _, .holds a r b, w => (a.move h1 h2 (and_true' w).1).elim fun a =>
      (r.move h1 h2 (and_true' (and_true' w).2).1).elim fun r =>
        (b.move h1 h2 (and_true' (and_true' w).2).2).elim fun b => ⟨.holds a r b⟩
  | _, .rsub a b, w => (a.move h1 h2 (and_true' w).1).elim fun a =>
      (b.move h1 h2 (and_true' w).2).elim fun b => ⟨.rsub a b⟩
  | _, .rex a, w => (a.move h1 h2 w).elim fun a => ⟨.rex a⟩
  | _, .neg a, w => compat_neg.2 (PReads.move a w)
  | _, .or a b, w => compat_or.2 ⟨PReads.move a (and_true' w).1, PReads.move b (and_true' w).2⟩
  | _, .all _ a, w => compat_all.2 (PReads.move a w)
end Move

/-- What `find` gives for the letters in the list ls and the numbers in the list ss. -/
def found (p : Form) (ls ss : List Nat) : Option (List (Pat Unk) × List (Pat Unk)) :=
  (find p).map fun g => (ls.map fun n => g (.letter n), ss.map fun i => g (.sign i))
theorem map_eq_of {F : Nat → Arg} {G : Nat → Pat Unk} {τ : Unk → Arg} (h : ∀ n, F n = (G n).val τ) :
    (L : List Nat) → L.map F = (L.map G).map fun p => p.val τ
  | [] => rfl
  | n :: L => by show _ :: _ = _ :: _; rw [h n, map_eq_of h L]
theorem of_map_eq {F : Nat → Arg} {G : Nat → Pat Unk} {τ : Unk → Arg} : (L : List Nat) →
    (L.map F = (L.map G).map fun p => p.val τ) → ∀ n, inList n L = true → F n = (G n).val τ
  | [], _, _, h => nomatch h
  | m :: L, e, n, h => (or_true.1 h).elim
      (fun h => by have o : m = n := of_decide_eq_true h; subst o; exact (List.cons.inj e).1)
      (of_map_eq L (List.cons.inj e).2 n)
/-- **The condition for p.** If the letters and numbers of p are in the lists, and `found` gives patterns for these,
    then p can be read just when the kinds of the letters and numbers in the lists are had from the patterns. So for a
    given formula the condition is found by computation. -/
theorem found_iff {p : Form} {ls ss : List Nat} {ps qs : List (Pat Unk)} (w : p.within ls ss = true)
    (h : found p ls ss = some (ps, qs)) (Γ : Kinds) : Compat Γ p ↔ ∃ τ : Unk → Arg,
      ls.map Γ.letter = (ps.map fun p => p.val τ) ∧ ss.map Γ.sign = (qs.map fun p => p.val τ) := by
  unfold found at h
  cases e : find p with
  | none => rw [e] at h; cases h
  | some g =>
    rw [e] at h; cases h
    refine ⟨fun c => ((find_some e Γ).1 c).elim fun τ hτ => ⟨τ, map_eq_of hτ.1 ls, map_eq_of hτ.2 ss⟩,
      fun ⟨τ, a, b⟩ => ?_⟩
    have c : Compat ⟨fun n => (g (.letter n)).val τ, fun i => (g (.sign i)).val τ⟩ p :=
      (find_some e _).2 ⟨τ, fun _ => rfl, fun _ => rfl⟩
    exact c.elim fun r => r.move (fun n h => (of_map_eq ls a n h).symm) (fun i h => (of_map_eq ss b i h).symm) w

/-! ## Examples: what is found for the formulas of the pilot -/

/-- x ∈ x, V ∈ V with one determination, and t'α = t₀'α: nothing. -/
theorem check_found_none : find (.mem (.letter 0) (.letter 0)) = none ∧ find (.mem (.univ 0) (.univ 0)) = none ∧
    find (.eq (Sign.letter 0).t (Sign.letter 0).t0) = none := ⟨rfl, rfl, rfl⟩
/-- V ∈ V with two: the second is a class of things of the kind of the first. -/
theorem check_found_univ : found (.mem (.univ 0) (.univ 1)) [] [0, 1] =
    some ([], [.unk (.sign 0), .cls (.unk (.sign 0))]) := rfl
set_option maxRecDepth 2000 in
/-- ✱63·5, for x and α -/
theorem check_found_star63_5 : ∃ u, found (form63_5 (.letter 0) (.letter 1)) [0, 1] [] =
    some ([.unk u, .cls (.unk u)], []) := ⟨_, rfl⟩
set_option maxRecDepth 2000 in
/-- ✱63·16, for x and y -/
theorem check_found_star63_16 : ∃ u, found (form63_16 (.letter 0) (.letter 1)) [0, 1] [] =
    some ([.unk u, .unk u], []) := ⟨_, rfl⟩
/-- So the condition of ✱63·5 is had again (`compat63_5`), this time from what the function found. -/
theorem check_compat_star63_5 (Γ : Kinds) : Compat Γ (form63_5 (.letter 0) (.letter 1)) ↔
    ∃ k, Γ.letter 0 = k ∧ Γ.letter 1 = .cls k :=
  have ⟨u, h⟩ := check_found_star63_5
  (found_iff rfl h Γ).trans ⟨fun ⟨τ, a, _⟩ => ⟨τ u, (List.cons.inj a).1, (List.cons.inj (List.cons.inj a).2).1⟩,
    fun ⟨k, a, b⟩ => ⟨fun _ => k, by show [_, _] = [_, _]; rw [a, b]; rfl, rfl⟩⟩
/-- ✱65·2, for x, y and R -/
theorem check_found_star65_2 : ∃ u v, found (form65_2 (.letter 0) (.letter 1) (.letter 2)) [0, 1, 2] [] =
    some ([.unk u, .unk v, .rel (.unk u) (.unk v)], []) := ⟨_, _, rfl⟩
/-- ✱64·231, for R and Q: the part about domains, and the whole -/
theorem check_found_star64_231 : (∃ u v, found (form64_231_dom (.letter 0) (.letter 1)) [0, 1] [] =
      some ([.rel (.unk u) (.unk v), .rel (.unk u) (.unk v)], [])) ∧
    ∃ u, found (form64_231 (.letter 0) (.letter 1)) [0, 1] [] =
      some ([.rel (.unk u) (.unk u), .rel (.unk u) (.unk u)], []) := ⟨⟨_, _, rfl⟩, ⟨_, rfl⟩⟩
/-- ✱65·13 with 1, for x, α and the three 1's -/
theorem check_found_star65_13_one : ∃ u, found (form65_13_one (.letter 0) (.letter 1) 0 1 2) [0, 1] [0, 1, 2] =
    some ([.cls (.unk u), .cls (.cls (.unk u))], [.unk u, .unk u, .unk u]) := ⟨_, rfl⟩
/-- ✱10·14 as on p. 146, for α, β, y and the two apparent letters: the hypothesis, and the whole -/
theorem check_found_star10_14 : (∃ u v w, found form10_14_hyp [0, 1, 2, 3, 4] [] =
      some ([.cls (.unk u), .cls (.unk v), .unk w, .unk u, .unk v], [])) ∧
    ∃ u, found form10_14 [0, 1, 2, 3, 4] [] =
      some ([.cls (.unk u), .cls (.unk u), .unk u, .unk u, .unk u], []) := ⟨⟨_, _, _, rfl⟩, ⟨_, rfl⟩⟩
end Signif
end PM

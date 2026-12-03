import PM.Found9.Herbrand
/-!
  Finite expressions of ✱9, and the completeness of ✱1 for elementary expressions in ✱9's method.

  `PF V` (PM/Found9/Syntax.lean) writes a function φx̂ as a Lean function, which may be exotic
  (docs/SEMANTICS.md). To speak of an expression "true in every structure", an expression must be
  read in every structure, so this file writes ✱9's propositions out as finite data, with variables
  named by numbers:
  - `EExpr`: an elementary expression: a predicate letter applied to named individual variables, a
    named function variable applied to named arguments, ∼ and ∨; each use of a function variable
    carries its type and its arguments' types;
  - `PExpr`: an elementary expression with quantifiers in front, (x) or (∃x), each binding a named
    variable of a given type, as ✱9's definitions leave every proposition;
  - `Env V`: values of the named variables in a family `V`; `EExpr.den`, `PExpr.den`: the elementary
    proposition (`EF V`) and the ✱9 proposition (`PF V`) an expression stands for, at those values.

  The completeness of ✱1 for elementary expressions (`tauto_complete`): if every assignment of truth
  values to the elementary parts of a list of elementary expressions (predicate letters and function
  variables applied to arguments, compared as written) makes one of them true, their disjunction,
  closed by ∼(p ∨ ∼p), stands for a ✱9 theorem, under every reading and in every system, under every
  assignment to its variables. The proof follows Wang's method. It combines elementary modus ponens,
  addition and identity with fixed ✱1 tautologies proved by `complete` and lifted by `elift`. It
  compares predicate names by decidable string equality and works directly on `EExpr`, without
  translating expressions into ✱1's formulas.
-/
namespace PM.F9
open PF

set_option genInjectivity false in
/-- An elementary expression with named variables: `atom P xs` is the predicate letter P applied to
    the individual variables named xs; `app1 a k f x` is the variable named f, of type `fn1 a k`,
    applied to the variable named x, of type a; `app2` likewise for two arguments. -/
inductive EExpr where
  | atom : String → List Nat → EExpr
  | app1 : Ty → Nat → Nat → Nat → EExpr
  | app2 : Ty → Ty → Nat → Nat → Nat → Nat → EExpr
  | neg  : EExpr → EExpr
  | or   : EExpr → EExpr → EExpr

set_option genInjectivity false in
/-- A ✱9 proposition written out: an elementary expression with quantifiers in front; `all τ n p` is
    (x) . p and `ex τ n p` is (∃x) . p, x the variable of type τ named n. -/
inductive PExpr where
  | el  : EExpr → PExpr
  | all : Ty → Nat → PExpr → PExpr
  | ex  : Ty → Nat → PExpr → PExpr

/-- Values of the named variables: the variable of type τ named n has the value `ρ τ n`. -/
abbrev Env (V : Ty → Type) : Type := (τ : Ty) → Nat → V τ

variable {V : Ty → Type}

/-! ## Equality of types and of expressions, decided by hand

  Decided by recursion and checked by the lemmas below, not by Lean's derived `DecidableEq`, so that
  no proof compares constructors (docs/KERNEL_CENSUS.md, the universe levels of the closure of the
  derivation theorems). -/

/-- `false = true` gives anything (by a function into `Prop`, not by comparing constructors). -/
theorem bool_absurd {P : Prop} (h : false = true) : P :=
  (Eq.mp (congrArg (fun b : Bool => Bool.rec (motive := fun _ => Prop) True False b) h) trivial).elim

theorem band_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem band_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => bool_absurd h

/-- Whether two types are the same. -/
def tyBeq : Ty → Ty → Bool
  | .ind, .ind => true
  | .ind, .fn1 _ _ => false
  | .ind, .fn2 _ _ _ => false
  | .fn1 _ _, .ind => false
  | .fn1 a k, .fn1 b l => tyBeq a b && decide (k = l)
  | .fn1 _ _, .fn2 _ _ _ => false
  | .fn2 _ _ _, .ind => false
  | .fn2 _ _ _, .fn1 _ _ => false
  | .fn2 a b k, .fn2 c d l => tyBeq a c && (tyBeq b d && decide (k = l))

theorem tyBeq_self : ∀ a : Ty, tyBeq a a = true
  | .ind => rfl
  | .fn1 a k => by
    show (tyBeq a a && decide (k = k)) = true
    rw [tyBeq_self a, decide_eq_true rfl]; rfl
  | .fn2 a b k => by
    show (tyBeq a a && (tyBeq b b && decide (k = k))) = true
    rw [tyBeq_self a, tyBeq_self b, decide_eq_true rfl]; rfl

theorem eq_of_tyBeq : ∀ {a b : Ty}, tyBeq a b = true → a = b
  | .ind, .ind, _ => rfl
  | .ind, .fn1 _ _, h => bool_absurd h
  | .ind, .fn2 _ _ _, h => bool_absurd h
  | .fn1 _ _, .ind, h => bool_absurd h
  | .fn1 _ _, .fn1 _ _, h => by
    rw [eq_of_tyBeq (band_left h), of_decide_eq_true (band_right h)]
  | .fn1 _ _, .fn2 _ _ _, h => bool_absurd h
  | .fn2 _ _ _, .ind, h => bool_absurd h
  | .fn2 _ _ _, .fn1 _ _, h => bool_absurd h
  | .fn2 _ _ _, .fn2 _ _ _, h => by
    rw [eq_of_tyBeq (band_left h), eq_of_tyBeq (band_left (band_right h)),
      of_decide_eq_true (band_right (band_right h))]

/-- Either the variable is the one updated, or the update leaves it alone. -/
theorem upd_split (σ τ : Ty) (m n : Nat) : (σ = τ ∧ m = n) ∨ (σ = τ → m ≠ n) :=
  match hb : tyBeq σ τ, Nat.decEq m n with
  | true, isTrue hm => .inl ⟨eq_of_tyBeq hb, hm⟩
  | true, isFalse hm => .inr fun _ => hm
  | false, _ => .inr fun hσ => bool_absurd (by rw [hσ, tyBeq_self] at hb; exact hb.symm)

/-- The values with the variable of type τ named n given the value x. -/
def Env.upd (ρ : Env V) (τ : Ty) (n : Nat) (x : V τ) : Env V := fun σ m =>
  if h : tyBeq σ τ = true then (if m = n then (eq_of_tyBeq h) ▸ x else ρ σ m) else ρ σ m

theorem Env.upd_eq (ρ : Env V) (τ : Ty) (n : Nat) (x : V τ) : ρ.upd τ n x τ n = x := by
  unfold Env.upd
  split
  · split
    · rfl
    · next hm => exact absurd rfl hm
  · next h => exact absurd (tyBeq_self τ) h

theorem Env.upd_ne (ρ : Env V) {τ : Ty} {n : Nat} (x : V τ) {σ : Ty} {m : Nat}
    (h : σ = τ → m ≠ n) : ρ.upd τ n x σ m = ρ σ m := by
  unfold Env.upd
  split
  · next hσ =>
    split
    · next hm => exact absurd hm (h (eq_of_tyBeq hσ))
    · rfl
  · rfl

/-- Two assignments of values that agree at every variable. -/
def Env.Eqv (ρ ρ' : Env V) : Prop := ∀ τ k, ρ τ k = ρ' τ k

theorem Env.Eqv.upd {ρ ρ' : Env V} (h : Env.Eqv ρ ρ') (τ : Ty) (n : Nat) (x : V τ) :
    Env.Eqv (ρ.upd τ n x) (ρ'.upd τ n x) := fun σ m => by
  rcases upd_split σ τ m n with ⟨hσ, hm⟩ | hne
  · subst hσ; subst hm; rw [Env.upd_eq, Env.upd_eq]
  · rw [Env.upd_ne _ _ hne, Env.upd_ne _ _ hne]; exact h σ m

/-! ## Lists, proved by hand so that nothing beyond the kernel is needed -/

theorem map_congr_mem {α β : Type} {f g : α → β} : ∀ {l : List α}, (∀ a, a ∈ l → f a = g a) →
    l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    show f a :: l.map f = g a :: l.map g
    rw [h a (.head _), map_congr_mem (fun b hb => h b (.tail _ hb))]

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α,
    (l.map f).map g = l.map (fun a => g (f a))
  | [] => rfl
  | a :: l => by
    show g (f a) :: (l.map f).map g = g (f a) :: l.map (fun a => g (f a))
    rw [map_map' f g l]

theorem mem_map_inv {α β : Type} {f : α → β} {b : β} : ∀ {l : List α}, b ∈ l.map f →
    ∃ a, a ∈ l ∧ b = f a
  | a :: _, .head _ => ⟨a, .head _, rfl⟩
  | _ :: _, .tail _ h => match mem_map_inv h with
    | ⟨a, ha, e⟩ => ⟨a, .tail _ ha, e⟩

theorem mem_append_inv {α : Type} {a : α} : ∀ {l₁ l₂ : List α}, a ∈ l₁ ++ l₂ → a ∈ l₁ ∨ a ∈ l₂
  | [], _, h => .inr h
  | _ :: _, _, .head _ => .inl (.head _)
  | _ :: _, _, .tail _ h => match mem_append_inv h with
    | .inl h => .inl (.tail _ h)
    | .inr h => .inr h

theorem mem_flatMap_inv {α β : Type} {f : α → List β} {b : β} : ∀ {L : List α},
    b ∈ L.flatMap f → ∃ a, a ∈ L ∧ b ∈ f a
  | a :: L, h => match mem_append_inv (l₁ := f a) (l₂ := L.flatMap f) h with
    | .inl h => ⟨a, .head _, h⟩
    | .inr h => match mem_flatMap_inv h with
      | ⟨a', ha', hb⟩ => ⟨a', .tail _ ha', hb⟩

theorem mem_singleton_inv {α : Type} {a b : α} (h : a ∈ [b]) : a = b := by
  cases h with
  | head => rfl
  | tail _ h => cases h

/-- The sum of a list of numbers, an upper bound of each. -/
def listSum : List Nat → Nat
  | [] => 0
  | a :: l => a + listSum l

theorem le_listSum {k : Nat} : ∀ {l : List Nat}, k ∈ l → k ≤ listSum l
  | _ :: l, .head _ => Nat.le_add_right _ (listSum l)
  | a :: _, .tail _ h => Nat.le_trans (le_listSum h) (Nat.le_add_left _ a)

/-- Whether two elementary expressions are the same. -/
def EExpr.beq : EExpr → EExpr → Bool
  | .atom P xs, .atom Q ys => decide (P = Q) && decide (xs = ys)
  | .atom _ _, .app1 _ _ _ _ => false
  | .atom _ _, .app2 _ _ _ _ _ _ => false
  | .atom _ _, .neg _ => false
  | .atom _ _, .or _ _ => false
  | .app1 _ _ _ _, .atom _ _ => false
  | .app1 a k f x, .app1 b l g y => tyBeq a b && (decide (k = l) && (decide (f = g) && decide (x = y)))
  | .app1 _ _ _ _, .app2 _ _ _ _ _ _ => false
  | .app1 _ _ _ _, .neg _ => false
  | .app1 _ _ _ _, .or _ _ => false
  | .app2 _ _ _ _ _ _, .atom _ _ => false
  | .app2 _ _ _ _ _ _, .app1 _ _ _ _ => false
  | .app2 a b k f x y, .app2 c d l g z w => tyBeq a c && (tyBeq b d && (decide (k = l) && (decide (f = g) &&
      (decide (x = z) && decide (y = w)))))
  | .app2 _ _ _ _ _ _, .neg _ => false
  | .app2 _ _ _ _ _ _, .or _ _ => false
  | .neg _, .atom _ _ => false
  | .neg _, .app1 _ _ _ _ => false
  | .neg _, .app2 _ _ _ _ _ _ => false
  | .neg e, .neg e' => e.beq e'
  | .neg _, .or _ _ => false
  | .or _ _, .atom _ _ => false
  | .or _ _, .app1 _ _ _ _ => false
  | .or _ _, .app2 _ _ _ _ _ _ => false
  | .or _ _, .neg _ => false
  | .or e₁ e₂, .or e₃ e₄ => e₁.beq e₃ && e₂.beq e₄

theorem EExpr.beq_self : ∀ e : EExpr, e.beq e = true
  | .atom P xs => by
    show (decide (P = P) && decide (xs = xs)) = true
    rw [decide_eq_true rfl, decide_eq_true rfl]; rfl
  | .app1 a k f x => by
    show (tyBeq a a && (decide (k = k) && (decide (f = f) && decide (x = x)))) = true
    rw [tyBeq_self, decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl]; rfl
  | .app2 a b k f x y => by
    show (tyBeq a a && (tyBeq b b && (decide (k = k) && (decide (f = f) &&
      (decide (x = x) && decide (y = y)))))) = true
    rw [tyBeq_self, tyBeq_self, decide_eq_true rfl, decide_eq_true rfl, decide_eq_true rfl,
      decide_eq_true rfl]; rfl
  | .neg e => beq_self e
  | .or e₁ e₂ => by
    show (e₁.beq e₁ && e₂.beq e₂) = true
    rw [beq_self e₁, beq_self e₂]; rfl

theorem EExpr.eq_of_beq : ∀ {e e' : EExpr}, e.beq e' = true → e = e'
  | .atom _ _, .atom _ _, h => by
    rw [of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)]
  | .atom _ _, .app1 _ _ _ _, h => bool_absurd h
  | .atom _ _, .app2 _ _ _ _ _ _, h => bool_absurd h
  | .atom _ _, .neg _, h => bool_absurd h
  | .atom _ _, .or _ _, h => bool_absurd h
  | .app1 _ _ _ _, .atom _ _, h => bool_absurd h
  | .app1 _ _ _ _, .app1 _ _ _ _, h => by
    rw [eq_of_tyBeq (band_left h), of_decide_eq_true (band_left (band_right h)),
      of_decide_eq_true (band_left (band_right (band_right h))),
      of_decide_eq_true (band_right (band_right (band_right h)))]
  | .app1 _ _ _ _, .app2 _ _ _ _ _ _, h => bool_absurd h
  | .app1 _ _ _ _, .neg _, h => bool_absurd h
  | .app1 _ _ _ _, .or _ _, h => bool_absurd h
  | .app2 _ _ _ _ _ _, .atom _ _, h => bool_absurd h
  | .app2 _ _ _ _ _ _, .app1 _ _ _ _, h => bool_absurd h
  | .app2 _ _ _ _ _ _, .app2 _ _ _ _ _ _, h => by
    rw [eq_of_tyBeq (band_left h), eq_of_tyBeq (band_left (band_right h)),
      of_decide_eq_true (band_left (band_right (band_right h))),
      of_decide_eq_true (band_left (band_right (band_right (band_right h)))),
      of_decide_eq_true (band_left (band_right (band_right (band_right (band_right h))))),
      of_decide_eq_true (band_right (band_right (band_right (band_right (band_right h)))))]
  | .app2 _ _ _ _ _ _, .neg _, h => bool_absurd h
  | .app2 _ _ _ _ _ _, .or _ _, h => bool_absurd h
  | .neg _, .atom _ _, h => bool_absurd h
  | .neg _, .app1 _ _ _ _, h => bool_absurd h
  | .neg _, .app2 _ _ _ _ _ _, h => bool_absurd h
  | .neg a, .neg b, h => by rw [eq_of_beq (e := a) (e' := b) h]
  | .neg _, .or _ _, h => bool_absurd h
  | .or _ _, .atom _ _, h => bool_absurd h
  | .or _ _, .app1 _ _ _ _, h => bool_absurd h
  | .or _ _, .app2 _ _ _ _ _ _, h => bool_absurd h
  | .or _ _, .neg _, h => bool_absurd h
  | .or a b, .or c d, h => by
    rw [eq_of_beq (e := a) (e' := c) (band_left h), eq_of_beq (e := b) (e' := d) (band_right h)]

/-! ## What an expression stands for -/

/-- The elementary proposition an elementary expression stands for, at the values ρ. -/
def EExpr.den (ρ : Env V) : EExpr → EF V
  | .atom P xs => .atom P (xs.map (ρ .ind))
  | .app1 a k f x => .app1 (ρ (.fn1 a k) f) (ρ a x)
  | .app2 a b k f x y => .app2 (ρ (.fn2 a b k) f) (ρ a x) (ρ b y)
  | .neg e => .neg (e.den ρ)
  | .or e₁ e₂ => .or (e₁.den ρ) (e₂.den ρ)

/-- The ✱9 proposition an expression stands for, at the values ρ of its real variables. -/
def PExpr.den : PExpr → Env V → PF V
  | .el e, ρ => .el (e.den ρ)
  | .all τ n p, ρ => .all fun x : V τ => p.den (ρ.upd τ n x)
  | .ex τ n p, ρ => .ex fun x : V τ => p.den (ρ.upd τ n x)

theorem EExpr.den_congr {ρ ρ' : Env V} (h : Env.Eqv ρ ρ') : ∀ e : EExpr, e.den ρ = e.den ρ'
  | .atom P xs => by
    show EF.atom P (xs.map (ρ .ind)) = EF.atom P (xs.map (ρ' .ind))
    rw [map_congr_mem (fun k _ => h .ind k)]
  | .app1 a k f x => by
    show EF.app1 (ρ (.fn1 a k) f) (ρ a x) = EF.app1 (ρ' (.fn1 a k) f) (ρ' a x)
    rw [h (.fn1 a k) f, h a x]
  | .app2 a b k f x y => by
    show EF.app2 (ρ (.fn2 a b k) f) (ρ a x) (ρ b y) = EF.app2 (ρ' (.fn2 a b k) f) (ρ' a x) (ρ' b y)
    rw [h (.fn2 a b k) f, h a x, h b y]
  | .neg e => by
    show EF.neg (e.den ρ) = EF.neg (e.den ρ'); rw [den_congr h e]
  | .or e₁ e₂ => by
    show EF.or (e₁.den ρ) (e₂.den ρ) = EF.or (e₁.den ρ') (e₂.den ρ'); rw [den_congr h e₁, den_congr h e₂]

/-- Renaming the variables: the variable of type τ named k becomes the one named `s τ k`. -/
def EExpr.rename (s : Ty → Nat → Nat) : EExpr → EExpr
  | .atom P xs => .atom P (xs.map (s .ind))
  | .app1 a k f x => .app1 a k (s (.fn1 a k) f) (s a x)
  | .app2 a b k f x y => .app2 a b k (s (.fn2 a b k) f) (s a x) (s b y)
  | .neg e => .neg (e.rename s)
  | .or e₁ e₂ => .or (e₁.rename s) (e₂.rename s)

theorem EExpr.den_rename (ρ : Env V) (s : Ty → Nat → Nat) : ∀ e : EExpr,
    (e.rename s).den ρ = e.den (fun τ k => ρ τ (s τ k))
  | .atom P xs => by
    show EF.atom P ((xs.map (s .ind)).map (ρ .ind)) = EF.atom P (xs.map fun k => ρ .ind (s .ind k))
    rw [map_map']
  | .app1 .. => rfl
  | .app2 .. => rfl
  | .neg e => by
    show EF.neg ((e.rename s).den ρ) = EF.neg (e.den _); rw [den_rename ρ s e]
  | .or e₁ e₂ => by
    show EF.or ((e₁.rename s).den ρ) ((e₂.rename s).den ρ) = EF.or (e₁.den _) (e₂.den _)
    rw [den_rename ρ s e₁, den_rename ρ s e₂]

/-- A number at least as large as every variable name in the expression. -/
def EExpr.bound : EExpr → Nat
  | .atom _ xs => listSum xs
  | .app1 _ _ f x => f + x
  | .app2 _ _ _ f x y => f + x + y
  | .neg e => e.bound
  | .or e₁ e₂ => e₁.bound + e₂.bound

/-- A number at least as large as every variable name in the expression, bound or not. -/
def PExpr.bound : PExpr → Nat
  | .el e => e.bound
  | .all _ n p => n + p.bound
  | .ex _ n p => n + p.bound

/-- Renamings that agree on the names up to the bound rename alike. -/
theorem EExpr.rename_congr {s s' : Ty → Nat → Nat} : ∀ e : EExpr,
    (∀ τ k, k ≤ e.bound → s τ k = s' τ k) → e.rename s = e.rename s'
  | .atom P xs, h => by
    show EExpr.atom P (xs.map (s .ind)) = EExpr.atom P (xs.map (s' .ind))
    rw [map_congr_mem (fun k hk => h .ind k (le_listSum hk))]
  | .app1 a k f x, h => by
    show EExpr.app1 a k (s (.fn1 a k) f) (s a x) = EExpr.app1 a k (s' (.fn1 a k) f) (s' a x)
    rw [h (.fn1 a k) f (Nat.le_add_right f x), h a x (Nat.le_add_left x f)]
  | .app2 a b k f x y, h => by
    show EExpr.app2 a b k (s (.fn2 a b k) f) (s a x) (s b y) =
      EExpr.app2 a b k (s' (.fn2 a b k) f) (s' a x) (s' b y)
    rw [h (.fn2 a b k) f (Nat.le_trans (Nat.le_add_right f x) (Nat.le_add_right _ y)),
      h a x (Nat.le_trans (Nat.le_add_left x f) (Nat.le_add_right _ y)),
      h b y (Nat.le_add_left y _)]
  | .neg e, h => by
    show EExpr.neg (e.rename s) = EExpr.neg (e.rename s'); rw [rename_congr e h]
  | .or e₁ e₂, h => by
    show EExpr.or (e₁.rename s) (e₂.rename s) = EExpr.or (e₁.rename s') (e₂.rename s')
    rw [rename_congr e₁ fun τ k hk => h τ k (Nat.le_trans hk (Nat.le_add_right _ _)),
      rename_congr e₂ fun τ k hk => h τ k (Nat.le_trans hk (Nat.le_add_left _ _))]

/-- Truth value of an elementary expression under an assignment `v` of truth values to its
    elementary parts (atoms and applications, as written). -/
def EExpr.evalv (v : EExpr → Bool) : EExpr → Bool
  | .atom P xs => v (.atom P xs)
  | .app1 a k f x => v (.app1 a k f x)
  | .app2 a b k f x y => v (.app2 a b k f x y)
  | .neg e => !(e.evalv v)
  | .or e₁ e₂ => e₁.evalv v || e₂.evalv v

/-! ## The completeness of ✱1 for elementary expressions, in ✱9's method -/

namespace Tauto

/-- (p ∨ r) ⊃ (∼∼p ∨ r). -/
def tNN : F := F.imp (.or (.var "p") (.var "r")) (.or (.neg (.neg (.var "p"))) (.var "r"))
theorem tNN_thm : Thm tNN := complete _ (by decide)

/-- (p ∨ q ∨ r) ⊃ ((p ∨ q) ∨ r). -/
def tOr : F := F.imp (.or (.var "p") (.or (.var "q") (.var "r"))) (.or (.or (.var "p") (.var "q")) (.var "r"))
theorem tOr_thm : Thm tOr := complete _ (by decide)

/-- (∼p ∨ r) ⊃ ((∼q ∨ r) ⊃ (∼(p ∨ q) ∨ r)). -/
def tNegOr : F :=
  F.imp (.or (.neg (.var "p")) (.var "r"))
    (F.imp (.or (.neg (.var "q")) (.var "r")) (.or (.neg (.or (.var "p") (.var "q"))) (.var "r")))
theorem tNegOr_thm : Thm tNegOr := complete _ (by decide)

/-- (q ⊃ r ∨ s) ⊃ ((p ∨ q) ⊃ r ∨ p ∨ s). -/
def tMove : F :=
  F.imp (F.imp (.var "q") (.or (.var "r") (.var "s")))
    (F.imp (.or (.var "p") (.var "q")) (.or (.var "r") (.or (.var "p") (.var "s"))))
theorem tMove_thm : Thm tMove := complete _ (by decide)

/-- p ⊃ p ∨ q. -/
def tHead : F := F.imp (.var "p") (.or (.var "p") (.var "q"))
theorem tHead_thm : Thm tHead := complete _ (by decide)

/-- (p ⊃ q) ⊃ (p ⊃ r ∨ q). -/
def tTail : F := F.imp (F.imp (.var "p") (.var "q")) (F.imp (.var "p") (.or (.var "r") (.var "q")))
theorem tTail_thm : Thm tTail := complete _ (by decide)

/-- (∼∼p ∨ q) ⊃ (p ∨ q). -/
def tCompl : F := F.imp (.or (.neg (.neg (.var "p"))) (.var "q")) (.or (.var "p") (.var "q"))
theorem tCompl_thm : Thm tCompl := complete _ (by decide)

end Tauto

open Tauto Star9_31Printed

/-- An atom or an application. -/
def EExpr.isAtom : EExpr → Bool
  | .atom .. => true
  | .app1 .. => true
  | .app2 .. => true
  | .neg _ => false
  | .or _ _ => false

/-- An atom, an application, or the negation of one. -/
def EExpr.isLit : EExpr → Bool
  | .atom .. => true
  | .app1 .. => true
  | .app2 .. => true
  | .neg e => e.isAtom
  | .or _ _ => false

/-- The number of symbols, for the decreasing measure of the decision procedure. -/
def EExpr.size : EExpr → Nat
  | .atom .. => 1
  | .app1 .. => 1
  | .app2 .. => 1
  | .neg e => e.size + 1
  | .or e₁ e₂ => e₁.size + e₂.size + 1

def sizeL : List EExpr → Nat
  | [] => 0
  | e :: l => e.size + sizeL l

/-- Whether some expression of the list is true under v. -/
def anyv (v : EExpr → Bool) : List EExpr → Bool
  | [] => false
  | e :: l => e.evalv v || anyv v l

/-- The elementary disjunction of the expressions of a list (`orList`), at the values ρ. -/
def seqDen (ρ : Env V) (Γ : List EExpr) : EF V := orList (Γ.map (EExpr.den ρ))

/-- Membership, decided. -/
def memb (e : EExpr) : List EExpr → Bool
  | [] => false
  | x :: l => x.beq e || memb e l

theorem memb_true {e : EExpr} : ∀ {l : List EExpr}, memb e l = true → e ∈ l
  | x :: l, h => by
    cases hx : x.beq e with
    | true => rw [EExpr.eq_of_beq hx]; exact .head _
    | false =>
      have : memb e l = true := by
        have h' : (x.beq e || memb e l) = true := h
        rw [hx] at h'; exact h'
      exact .tail _ (memb_true this)

theorem memb_of_mem {e : EExpr} : ∀ {l : List EExpr}, e ∈ l → memb e l = true
  | _ :: _, .head _ => by
    show (e.beq e || _) = true; rw [EExpr.beq_self]; rfl
  | x :: _, .tail _ h => by
    show (x.beq e || _) = true; rw [memb_of_mem h]; cases x.beq e <;> rfl

/-- An atom of K whose negation is in L, if there is one. -/
def complIn (L : List EExpr) : List EExpr → Bool
  | [] => false
  | x :: K => (x.isAtom && memb (.neg x) L) || complIn L K

theorem complIn_true {L : List EExpr} : ∀ {K : List EExpr}, complIn L K = true →
    ∃ e, e ∈ K ∧ EExpr.neg e ∈ L
  | x :: K, h => by
    cases hx : (x.isAtom && memb (.neg x) L) with
    | true =>
      have hm : memb (.neg x) L = true := by
        cases ha : x.isAtom with
        | true => rw [ha] at hx; exact hx
        | false => rw [ha] at hx; cases hx
      exact ⟨x, .head _, memb_true hm⟩
    | false =>
      have h' : ((x.isAtom && memb (.neg x) L) || complIn L K) = true := h
      rw [hx] at h'
      match complIn_true h' with
      | ⟨e, he, hn⟩ => exact ⟨e, .tail _ he, hn⟩

theorem complIn_false {L : List EExpr} : ∀ {K : List EExpr}, complIn L K = false →
    ∀ e, e ∈ K → e.isAtom = true → memb (.neg e) L = false
  | x :: K, h, e, he, ha => by
    have h' : ((x.isAtom && memb (.neg x) L) || complIn L K) = false := h
    cases hx : (x.isAtom && memb (.neg x) L) with
    | true => rw [hx] at h'; cases h'
    | false =>
      rw [hx] at h'
      cases he with
      | head => rw [ha] at hx; exact hx
      | tail _ he => exact complIn_false h' e he ha

theorem EExpr.size_pos : ∀ e : EExpr, 1 ≤ e.size
  | .atom .. => Nat.le_refl 1
  | .app1 .. => Nat.le_refl 1
  | .app2 .. => Nat.le_refl 1
  | .neg _ => Nat.succ_le_succ (Nat.zero_le _)
  | .or _ _ => Nat.succ_le_succ (Nat.zero_le _)

theorem EExpr.neg_ne (e : EExpr) : EExpr.neg e ≠ e := fun h =>
  Nat.succ_ne_self e.size (congrArg EExpr.size h)

theorem mem_cons_ne {α : Type} {y x : α} {l : List α} (h : y ∈ x :: l) (hne : y ≠ x) : y ∈ l := by
  cases h with
  | head => exact absurd rfl hne
  | tail _ h => exact h

theorem le_of_add_le_succ {a b n : Nat} (h : a + b ≤ n + 1) (ha : 1 ≤ a) : b ≤ n := by
  have h1 : b + 1 ≤ a + b := by rw [Nat.add_comm b 1]; exact Nat.add_le_add_right ha b
  exact Nat.le_of_succ_le_succ (Nat.le_trans h1 h)

theorem le_of_add_succ_le_succ {a s n : Nat} (h : a + 1 + s ≤ n + 1) : a + s ≤ n := by
  rw [Nat.add_right_comm] at h; exact Nat.le_of_succ_le_succ h

section prover
variable {S : Sys V} {R : Reading} (ρ : Env V)

/-- y ∈ L: ⊢ y ⊃ (the disjunction of L). -/
theorem mem_imp (y : EExpr) : ∀ {L : List EExpr}, y ∈ L →
    Thm9 S R (.el (EF.imp (y.den ρ) (seqDen ρ L)))
  | _ :: L, .head _ => elift tHead_thm (esub4 (y.den ρ) (seqDen ρ L) (y.den ρ) (y.den ρ))
  | x :: _, .tail _ h => emp (mem_imp y h) (elift tTail_thm (esub4 (y.den ρ) _ (x.den ρ) (y.den ρ)))

/-- An atom and its negation in L: ⊢ (the disjunction of L). -/
theorem compl_thm (e : EExpr) : ∀ {L : List EExpr}, e ∈ L → EExpr.neg e ∈ L →
    Thm9 S R (.el (seqDen ρ L))
  | x :: L, h1, h2 => by
    cases hm1 : memb e L with
    | false =>
      -- e is x, and ∼e is in L
      have hex : e = x := by
        cases h1 with
        | head => rfl
        | tail _ h => rw [memb_of_mem h] at hm1; cases hm1
      subst hex
      have hn : EExpr.neg e ∈ L := mem_cons_ne h2 (EExpr.neg_ne e)
      exact emp (mem_imp ρ _ hn) (elift tCompl_thm (esub4 (e.den ρ) (seqDen ρ L) (e.den ρ) (e.den ρ)))
    | true =>
      cases hm2 : memb (.neg e) L with
      | true => exact emp (compl_thm e (memb_true hm1) (memb_true hm2)) (Thm9.add (x.den ρ) _)
      | false =>
        -- ∼e is x, and e is in L
        have hex : EExpr.neg e = x := by
          cases h2 with
          | head => rfl
          | tail _ h => rw [memb_of_mem h] at hm2; cases hm2
        subst hex
        exact mem_imp ρ e (memb_true hm1)

theorem EExpr.evalv_of_isAtom (v : EExpr → Bool) : ∀ {e : EExpr}, e.isAtom = true → e.evalv v = v e
  | .atom .., _ => rfl
  | .app1 .., _ => rfl
  | .app2 .., _ => rfl
  | .neg e, h => by
    have h0 : (EExpr.neg e).isAtom = false := rfl
    rw [h0] at h; cases h
  | .or a b, h => by
    have h0 : (EExpr.or a b).isAtom = false := rfl
    rw [h0] at h; cases h

/-- Under the assignment that makes an atom true exactly when its negation is in L, a literal of L is
    false, if no atom of L has its negation in L. -/
theorem lit_false {L : List EExpr} (hc : complIn L L = false) {l : EExpr} (hl : l ∈ L)
    (hlit : l.isLit = true) : l.evalv (fun x => memb (.neg x) L) = false := by
  cases l with
  | atom P xs => exact complIn_false hc _ hl rfl
  | app1 a k f x => exact complIn_false hc _ hl rfl
  | app2 a b k f x y => exact complIn_false hc _ hl rfl
  | neg a =>
    have ha : a.isAtom = true := hlit
    show (!(a.evalv _)) = false
    rw [EExpr.evalv_of_isAtom _ ha, memb_of_mem hl]; rfl
  | or a b =>
    have h0 : (EExpr.or a b).isLit = false := rfl
    rw [h0] at hlit; cases hlit

/-- Only literals, and every assignment makes one true: an atom and its negation are both there, so
    the disjunction is a theorem. -/
theorem lits_thm (L : List EExpr) (hL : ∀ l, l ∈ L → l.isLit = true)
    (hv : ∀ v, anyv v L = true) : Thm9 S R (.el (seqDen ρ L)) := by
  cases hc : complIn L L with
  | true =>
    match complIn_true hc with
    | ⟨e, he, hn⟩ => exact compl_thm ρ e he hn
  | false =>
    exfalso
    have hf : ∀ K : List EExpr, (∀ l, l ∈ K → l ∈ L) →
        anyv (fun x => memb (.neg x) L) K = false := by
      intro K
      induction K with
      | nil => intro _; rfl
      | cons l K ih =>
        intro hK
        show (l.evalv _ || anyv _ K) = false
        rw [lit_false hc (hK l (.head _)) (hL l (hK l (.head _))),
          ih fun l' hl' => hK l' (.tail _ hl')]
        rfl
    have h := hv (fun x => memb (.neg x) L)
    rw [hf L fun l hl => hl] at h
    cases h

/-- Moving a member to the front: ⊢ (P, e, L) ⊃ e ∨ (P, L), for the disjunctions of the lists. -/
theorem move_imp (e : EExpr) (L : List EExpr) : ∀ P : List EExpr,
    Thm9 S R (.el (EF.imp (seqDen ρ (P ++ e :: L)) (.or (e.den ρ) (seqDen ρ (P ++ L)))))
  | [] => eId _
  | h :: P => emp (move_imp e L P) (elift tMove_thm
      (esub4 (h.den ρ) (seqDen ρ (P ++ e :: L)) (e.den ρ) (seqDen ρ (P ++ L))))

theorem anyv_move (v : EExpr → Bool) (e : EExpr) (L : List EExpr) : ∀ P : List EExpr,
    anyv v (P ++ e :: L) = anyv v (e :: (P ++ L))
  | [] => rfl
  | h :: P => by
    show (h.evalv v || anyv v (P ++ e :: L)) = (e.evalv v || (h.evalv v || anyv v (P ++ L)))
    rw [anyv_move v e L P]
    show (h.evalv v || (e.evalv v || anyv v (P ++ L))) = (e.evalv v || (h.evalv v || anyv v (P ++ L)))
    cases h.evalv v <;> cases e.evalv v <;> rfl

theorem bool_or_assoc' (a b r : Bool) (h : ((a || b) || r) = true) : (a || (b || r)) = true := by
  revert h; cases a <;> cases b <;> cases r <;> decide

theorem bool_negor_left (a b r : Bool) (h : (!(a || b) || r) = true) : (!a || r) = true := by
  revert h; cases a <;> cases b <;> cases r <;> decide

theorem bool_negor_right (a b r : Bool) (h : (!(a || b) || r) = true) : (!b || r) = true := by
  revert h; cases a <;> cases b <;> cases r <;> decide

theorem bool_notnot (a r : Bool) (h : (!(!a) || r) = true) : (a || r) = true := by
  revert h; cases a <;> cases r <;> decide

/-- The decision procedure: P the expressions still to take apart, L the literals already set aside;
    if every assignment makes one of them true, their disjunction is a theorem. Each step takes the
    first expression of P apart (∼∼a, a ∨ b, ∼(a ∨ b)) or sets it aside (a literal), by a tautology of
    ✱1; the measure is the number of symbols in P. -/
theorem prove : ∀ (n : Nat) (P L : List EExpr), sizeL P ≤ n → (∀ l, l ∈ L → l.isLit = true) →
    (∀ v, anyv v (P ++ L) = true) → Thm9 S R (.el (seqDen ρ (P ++ L)))
  | _, [], L, _, hL, hv => lits_thm ρ L hL hv
  | 0, e :: P, _, hs, _, _ =>
    absurd (Nat.le_trans e.size_pos (Nat.le_trans (Nat.le_add_right e.size (sizeL P)) hs))
      (Nat.not_succ_le_zero 0)
  | n + 1, e :: P, L, hs, hL, hv => by
    have hs' : e.size + sizeL P ≤ n + 1 := hs
    have lit : e.isLit = true → Thm9 S R (.el (seqDen ρ ((e :: P) ++ L))) := fun he =>
      emp (prove n P (e :: L) (le_of_add_le_succ hs' e.size_pos)
        (fun l hl => by
          cases hl with
          | head => exact he
          | tail _ hl => exact hL l hl)
        (fun v => by rw [anyv_move]; exact hv v))
        (move_imp ρ e L P)
    cases e with
    | atom _ _ => exact lit rfl
    | app1 _ _ _ _ => exact lit rfl
    | app2 _ _ _ _ _ _ => exact lit rfl
    | or a b =>
      have hs2 : a.size + (b.size + sizeL P) ≤ n := by
        rw [← Nat.add_assoc]; exact le_of_add_succ_le_succ hs'
      have ih := prove n (a :: b :: P) L hs2 hL
        (fun v => bool_or_assoc' (a.evalv v) (b.evalv v) (anyv v (P ++ L)) (hv v))
      exact emp ih (elift tOr_thm (esub4 (a.den ρ) (b.den ρ) (seqDen ρ (P ++ L)) (a.den ρ)))
    | neg c =>
      cases c with
      | atom _ _ => exact lit rfl
      | app1 _ _ _ _ => exact lit rfl
      | app2 _ _ _ _ _ _ => exact lit rfl
      | neg a =>
        have h1 : a.size + 1 + sizeL P ≤ n := le_of_add_succ_le_succ hs'
        have hs2 : a.size + sizeL P ≤ n :=
          Nat.le_trans (Nat.add_le_add_right (Nat.le_succ a.size) _) h1
        have ih := prove n (a :: P) L hs2 hL
          (fun v => bool_notnot (a.evalv v) (anyv v (P ++ L)) (hv v))
        exact emp ih (elift tNN_thm (esub4 (a.den ρ) (a.den ρ) (seqDen ρ (P ++ L)) (a.den ρ)))
      | or a b =>
        have h1 : a.size + b.size + 1 + sizeL P ≤ n := le_of_add_succ_le_succ hs'
        have hsa : (a.size + 1) + sizeL P ≤ n := Nat.le_trans
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right a.size b.size) 1) _) h1
        have hsb : (b.size + 1) + sizeL P ≤ n := Nat.le_trans
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left b.size a.size) 1) _) h1
        have iha := prove n (.neg a :: P) L hsa hL
          (fun v => bool_negor_left (a.evalv v) (b.evalv v) (anyv v (P ++ L)) (hv v))
        have ihb := prove n (.neg b :: P) L hsb hL
          (fun v => bool_negor_right (a.evalv v) (b.evalv v) (anyv v (P ++ L)) (hv v))
        exact emp ihb (emp iha
          (elift tNegOr_thm (esub4 (a.den ρ) (b.den ρ) (seqDen ρ (P ++ L)) (a.den ρ))))

theorem append_nil' {α : Type} : ∀ l : List α, l ++ [] = l
  | [] => rfl
  | a :: l => by show a :: (l ++ []) = a :: l; rw [append_nil' l]

/-- **The completeness of ✱1 for elementary expressions, in ✱9's method.** If every assignment of
    truth values to atoms and applications (as written) makes one of the expressions of Γ true, the
    disjunction of Γ (ending with ∼(p ∨ ∼p), `orList`) stands for a ✱9 theorem under every assignment
    ρ, under every reading and in every system. -/
theorem tauto_complete (Γ : List EExpr) (h : ∀ v, anyv v Γ = true) :
    Thm9 S R (.el (seqDen ρ Γ)) := by
  have := prove (S := S) (R := R) ρ (sizeL Γ) Γ [] (Nat.le_refl _) (fun _ hl => nomatch hl)
    (fun v => by rw [append_nil']; exact h v)
  rw [append_nil'] at this
  exact this

end prover

end PM.F9

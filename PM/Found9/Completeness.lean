import PM.Found9.Expr
import PM.Found9.Equiv
/-!
  Completeness of ✱9's method for expressions whose universal quantifiers all come before their
  existential ones, under the definitions as printed: in the working reading C, and already in A.

  **Truth in every structure.** A structure here is one without abstraction, as a `QStruct` is
  (PM/Models/Finite.lean): at each type a set of values, with application and a quantifier. In the
  system without comprehension and without ✱12·1, ✱10's method is sound in every one (`qsound_base`),
  and ✱9's in every one every type of which has a value (`thm9_sound_struct`). An expression
  (`PExpr`, PM/Found9/Expr.lean) is *true in every structure* (`PExpr.Valid`) when it is true in every
  structure under every assignment to its real variables (`PExpr.evalIn`); that is, when the ✱9
  proposition it stands for, read through ✱10's primitive ideas as `thm9_sound` reads it, is true in
  every `QStruct` (`PExpr.valid_iff`). An assignment gives every variable of every type a value, so
  only structures in which every type has a value are concerned.

  **The class.** `PExpr.isAE`: the quantifiers in front are some universal ones, (y₁) … (yₘ), then
  some existential ones, (∃x₁) … (∃xₖ), over an elementary expression; m or k may be 0. The variables
  may be of any type: individuals or functions of any order.

  **The theorem** (`complete_AE_printed_any`, `complete_AE_russell`): such an expression true in
  every structure stands for a theorem of ✱9's method under the definitions as printed, with any rule
  of the reading (so in A, and in C without using ✱8·13), in every system, under every assignment to
  its real variables, in every family of variables (an assignment gives a value to every variable of
  every type, `Env V`: at a family with an empty type there is none, and the theorem says nothing).
  The proof:
  1. ✱9·13 takes the universal quantifiers, each variable a real one.
  2. For the existential part E = (∃x₁) … (∃xₖ) . M, take the names 0, …, N − 1, N two more than a
     bound of the names the expression uses (so every name it uses, and one more). The instances
     M(c₁, …, cₖ), each cᵢ the variable of xᵢ's type with one of these names, form a finite list
     (`PExpr.insts`). Every assignment of truth values to atoms and applications makes one of them
     true (`PExpr.anyv_insts`): otherwise the structure whose values at every type are the N names,
     and whose atoms and applications are true as the assignment says (`valR`, `valAp1`, `valAp2`,
     `valA`), would make E false. This is Herbrand's theorem for this class, where no function symbol
     is needed.
  3. So their disjunction, closed by ∼(p ∨ ∼p), is a ✱9 theorem (`tauto_complete`, the completeness
     of ✱1 for elementary expressions), and ✱9·1, ✱9·11, ✱9·12 and ✱9·13 take it back to E
     (`herbrand_printed_any`).

  **The converse** (`thm9_sound_struct`, `valid_iff_AE`): in the system without comprehension and
  without ✱12·1, a ✱9 theorem at the variables of a structure every type of which has a value is true
  there (`qsound_base` with `thm9_toQ`). So for this class, an expression is true in every structure
  exactly when it stands, at the variables of every structure, for a theorem of A and C (the
  definitions as printed, any rule) in every system without comprehension and without ✱12·1.

  **With one step of ✱8·13** (`drinker_russell`): C also proves some expressions with an existential
  quantifier before a universal one. (y) : (∃x) . ∼Px ∨ Py, P a predicate letter, x and y
  individuals, is in the class and true in every structure; one step of ✱8·13 exchanges its two
  quantifiers, which the ∨ separates, and gives the drinker, (∃x) : (y) . Px ⊃ Py, in every system,
  given a variable of every type.

  **The drinker in A** (`drinker_printed`): under the definitions as printed with no rule, the drinker
  is a theorem too, by another route, in every system, given an individual: ✱9·1 for the function
  constant at (w) . Pw; an implication that the definitions as printed put in a form ✱9·13, ✱9·1
  with ✱9·12, and ✱2·08 assert; and ✱9·12 to join them. For the expressions with an existential
  quantifier before a universal one, completeness of C is open in general.

  **Structures with abstraction are not enough** (`fnEx`): `thm9_sound` uses `QModel`, a structure
  that has, at every type of functions, a value for every Boolean function of the arguments. In every
  such structure (∃f) . f!x is true, f a predicative function of individuals; it is in the class,
  and it is not a theorem of the system without comprehension and without ✱12·1 at the variables of
  a structure without abstraction that falsifies it (`unitStruct`, `fnEx_models_not_thm9`). So
  completeness is stated for structures without abstraction.
-/
namespace PM.F9
open PF

variable {V : Ty → Type}

/-! ## Truth in every structure

  A structure is given by its parts, as a `QStruct` is (PM/Models/Finite.lean): the values `D` of
  each type, the truth of the letters `R`, application `ap1`, `ap2`, and a quantifier `A` with
  `A τ f = true` exactly when f is true of every value. The parts are taken one by one, not as a
  `QStruct`, so that the completeness theorems, which conclude `Thm9`, need no sort `Type 1`
  (docs/KERNEL_CENSUS.md); `PExpr.valid_iff` states the same truth with `QStruct`. -/

section semantics
variable {D : Ty → Type} (R : String → List (D .ind) → Bool)
  (ap1 : ∀ {a : Ty} {k : Nat}, D (.fn1 a k) → D a → Bool)
  (ap2 : ∀ {a b : Ty} {k : Nat}, D (.fn2 a b k) → D a → D b → Bool)
  (A : (τ : Ty) → (D τ → Bool) → Bool)

/-- The truth value of an elementary expression in the structure, at the values θ. -/
def EExpr.evalIn (θ : Env D) : EExpr → Bool
  | .atom P xs => R P (xs.map (θ .ind))
  | .app1 a k f x => ap1 (θ (.fn1 a k) f) (θ a x)
  | .app2 a b k f x y => ap2 (θ (.fn2 a b k) f) (θ a x) (θ b y)
  | .neg e => !(e.evalIn θ)
  | .or e₁ e₂ => e₁.evalIn θ || e₂.evalIn θ

/-- The truth value of an expression in the structure, at the values θ of its real variables: (x)
    by the quantifier, (∃x) as ∼(x) . ∼, as ✱10·01 reads it. -/
def PExpr.evalIn : PExpr → Env D → Bool
  | .el e, θ => e.evalIn R ap1 ap2 θ
  | .all τ n p, θ => A τ fun d => p.evalIn (θ.upd τ n d)
  | .ex τ n p, θ => !(A τ fun d => !(p.evalIn (θ.upd τ n d)))

end semantics

/-- The expression is true in every structure, under every assignment to its real variables. -/
def PExpr.Valid (p : PExpr) : Prop :=
  ∀ (D : Ty → Type) (R : String → List (D .ind) → Bool)
    (ap1 : ∀ {a : Ty} {k : Nat}, D (.fn1 a k) → D a → Bool)
    (ap2 : ∀ {a b : Ty} {k : Nat}, D (.fn2 a b k) → D a → D b → Bool)
    (A : (τ : Ty) → (D τ → Bool) → Bool), (∀ τ f, A τ f = true ↔ ∀ d, f d = true) →
    ∀ θ : Env D, p.evalIn R ap1 ap2 A θ = true

theorem A_congr {D : Ty → Type} {A : (τ : Ty) → (D τ → Bool) → Bool}
    (hA : ∀ τ f, A τ f = true ↔ ∀ d, f d = true) (τ : Ty) {f g : D τ → Bool}
    (h : ∀ d, f d = g d) : A τ f = A τ g := by
  cases hf : A τ f with
  | false =>
    cases hg : A τ g with
    | false => rfl
    | true =>
      have h1 : A τ f = true := (hA τ f).mpr fun d => (h d).trans ((hA τ g).mp hg d)
      rw [hf] at h1; exact bool_absurd h1
  | true =>
    cases hg : A τ g with
    | true => rfl
    | false =>
      have h1 : A τ g = true := (hA τ g).mpr fun d => (h d).symm.trans ((hA τ f).mp hf d)
      rw [hg] at h1; exact bool_absurd h1

theorem EExpr.evalIn_congr {D : Ty → Type} (R : String → List (D .ind) → Bool)
    (ap1 : ∀ {a : Ty} {k : Nat}, D (.fn1 a k) → D a → Bool)
    (ap2 : ∀ {a b : Ty} {k : Nat}, D (.fn2 a b k) → D a → D b → Bool)
    {θ θ' : Env D} (h : Env.Eqv θ θ') : ∀ e : EExpr, e.evalIn R ap1 ap2 θ = e.evalIn R ap1 ap2 θ'
  | .atom P xs => by
    show R P (xs.map (θ .ind)) = R P (xs.map (θ' .ind))
    rw [map_congr_mem (fun k _ => h .ind k)]
  | .app1 a k f x => by
    show ap1 (θ (.fn1 a k) f) (θ a x) = ap1 (θ' (.fn1 a k) f) (θ' a x)
    rw [h (.fn1 a k) f, h a x]
  | .app2 a b k f x y => by
    show ap2 (θ (.fn2 a b k) f) (θ a x) (θ b y) = ap2 (θ' (.fn2 a b k) f) (θ' a x) (θ' b y)
    rw [h (.fn2 a b k) f, h a x, h b y]
  | .neg e => by
    show (!(e.evalIn R ap1 ap2 θ)) = !(e.evalIn R ap1 ap2 θ'); rw [evalIn_congr R ap1 ap2 h e]
  | .or e₁ e₂ => by
    show (e₁.evalIn R ap1 ap2 θ || e₂.evalIn R ap1 ap2 θ) = (e₁.evalIn R ap1 ap2 θ' || e₂.evalIn R ap1 ap2 θ')
    rw [evalIn_congr R ap1 ap2 h e₁, evalIn_congr R ap1 ap2 h e₂]

/-- The truth of an expression depends only on the values of its variables. -/
theorem PExpr.evalIn_congr {D : Ty → Type} (R : String → List (D .ind) → Bool)
    (ap1 : ∀ {a : Ty} {k : Nat}, D (.fn1 a k) → D a → Bool)
    (ap2 : ∀ {a b : Ty} {k : Nat}, D (.fn2 a b k) → D a → D b → Bool)
    {A : (τ : Ty) → (D τ → Bool) → Bool} (hA : ∀ τ f, A τ f = true ↔ ∀ d, f d = true) :
    ∀ (p : PExpr) {θ θ' : Env D}, Env.Eqv θ θ' →
      p.evalIn R ap1 ap2 A θ = p.evalIn R ap1 ap2 A θ'
  | .el e, _, _, h => EExpr.evalIn_congr R ap1 ap2 h e
  | .all τ n p, θ, θ', h =>
    A_congr hA τ fun d => evalIn_congr R ap1 ap2 hA p (θ := θ.upd τ n d) (h.upd τ n d)
  | .ex τ n p, θ, θ', h => by
    show (!(A τ fun d => !(p.evalIn R ap1 ap2 A (θ.upd τ n d)))) =
      (!(A τ fun d => !(p.evalIn R ap1 ap2 A (θ'.upd τ n d))))
    rw [A_congr hA τ fun d => by rw [evalIn_congr R ap1 ap2 hA p (h.upd τ n d)]]

theorem Env.upd_self_eqv (θ : Env V) (τ : Ty) (n : Nat) : Env.Eqv (θ.upd τ n (θ τ n)) θ :=
  fun σ m => by
    rcases upd_split σ τ m n with ⟨hσ, hm⟩ | hne
    · subst hσ; subst hm; rw [Env.upd_eq]
    · exact Env.upd_ne _ _ hne

/-- Truth of (x) . p in every structure gives truth of p: take x's value to be the one it had. -/
theorem PExpr.Valid.of_all {τ : Ty} {n : Nat} {p : PExpr} (h : (PExpr.all τ n p).Valid) :
    p.Valid := fun D R ap1 ap2 A hA θ => by
  have h1 : A τ (fun d => p.evalIn R ap1 ap2 A (θ.upd τ n d)) = true := h D R ap1 ap2 A hA θ
  have h2 := (hA τ _).mp h1 (θ τ n)
  rw [p.evalIn_congr R ap1 ap2 hA (Env.upd_self_eqv θ τ n)] at h2
  exact h2

/-! ## The same truth, in a `QStruct` -/

theorem EExpr.evalS_eq (M : QStruct) (θ : Env M.den) : ∀ e : EExpr,
    (e.den θ).toQ.evalS M = e.evalIn M.R M.ap1 M.ap2 θ
  | .atom .. => rfl
  | .app1 .. => rfl
  | .app2 .. => rfl
  | .neg e => by
    show (!((e.den θ).toQ.evalS M)) = !(e.evalIn M.R M.ap1 M.ap2 θ); rw [evalS_eq M θ e]
  | .or e₁ e₂ => by
    show ((e₁.den θ).toQ.evalS M || (e₂.den θ).toQ.evalS M) =
      (e₁.evalIn M.R M.ap1 M.ap2 θ || e₂.evalIn M.R M.ap1 M.ap2 θ)
    rw [evalS_eq M θ e₁, evalS_eq M θ e₂]

/-- An expression's truth in a `QStruct`, read through ✱10's primitive ideas (`QF.evalS`, the truth of
    `qsound_base`), is its truth in the structure's parts. -/
theorem PExpr.evalS_eq (M : QStruct) : ∀ (p : PExpr) (θ : Env M.den),
    (p.den θ).toQ.evalS M = p.evalIn M.R M.ap1 M.ap2 M.A θ
  | .el e, θ => EExpr.evalS_eq M θ e
  | .all τ n p, θ => by
    show M.A τ (fun d => (p.den (θ.upd τ n d)).toQ.evalS M) =
      M.A τ (fun d => p.evalIn M.R M.ap1 M.ap2 M.A (θ.upd τ n d))
    exact A_congr M.hA τ fun d => evalS_eq M p (θ.upd τ n d)
  | .ex τ n p, θ => by
    show (!(M.A τ fun d => !((p.den (θ.upd τ n d)).toQ.evalS M))) =
      (!(M.A τ fun d => !(p.evalIn M.R M.ap1 M.ap2 M.A (θ.upd τ n d))))
    rw [A_congr M.hA τ fun d => by rw [evalS_eq M p (θ.upd τ n d)]]

/-- **True in every structure, with `QStruct`**: an expression is true in every structure exactly
    when the ✱9 proposition it stands for, read through ✱10's primitive ideas, is true in every
    `QStruct` under every assignment to its variables. -/
theorem PExpr.valid_iff (p : PExpr) :
    p.Valid ↔ ∀ (M : QStruct) (θ : Env M.den), (p.den θ).toQ.evalS M = true :=
  ⟨fun h M θ => (p.evalS_eq M θ).trans (h M.den M.R M.ap1 M.ap2 M.A M.hA θ),
   fun h D R ap1 ap2 A hA θ =>
     (p.evalS_eq ⟨D, R, ap1, ap2, A, hA⟩ θ).symm.trans (h ⟨D, R, ap1, ap2, A, hA⟩ θ)⟩

/-! ## The class -/

/-- Only existential quantifiers in front. -/
def PExpr.isEx : PExpr → Bool
  | .el _ => true
  | .ex _ _ p => p.isEx
  | .all _ _ _ => false

/-- Universal quantifiers in front, then only existential ones. -/
def PExpr.isAE : PExpr → Bool
  | .el _ => true
  | .ex _ _ p => p.isEx
  | .all _ _ p => p.isAE

theorem PExpr.isEx_den : ∀ (p : PExpr), p.isEx = true → ∀ θ : Env V, IsEx (p.den θ)
  | .el _, _, _ => trivial
  | .ex _ _ p, hp, _ => fun _ => isEx_den p hp _

/-! ## The structure of an assignment of truth values -/

/-- Whether f is true at every value of `Fin n`, by enumeration. -/
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ && allFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem allFin_true : ∀ (n : Nat) (f : Fin n → Bool), allFin n f = true → ∀ d, f d = true
  | 0, _, _, d => absurd d.isLt (Nat.not_lt_zero _)
  | n + 1, f, h, d => by
    have h' : (f ⟨0, Nat.zero_lt_succ n⟩ &&
        allFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = true := h
    match d with
    | ⟨0, _⟩ => exact band_left h'
    | ⟨i + 1, hi⟩ => exact allFin_true n _ (band_right h') ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem allFin_of : ∀ (n : Nat) (f : Fin n → Bool), (∀ d, f d = true) → allFin n f = true
  | 0, _, _ => rfl
  | n + 1, f, h => by
    show (f ⟨0, Nat.zero_lt_succ n⟩ &&
      allFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = true
    rw [h ⟨0, Nat.zero_lt_succ n⟩, allFin_of n _ fun i => h _]
    rfl

theorem allFin_false : ∀ (n : Nat) (f : Fin n → Bool), allFin n f = false → ∃ d, f d = false
  | 0, _, h => bool_absurd h.symm
  | n + 1, f, h => by
    have h' : (f ⟨0, Nat.zero_lt_succ n⟩ &&
        allFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = false := h
    cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ with
    | false => exact ⟨_, h0⟩
    | true =>
      rw [h0] at h'
      match allFin_false n _ h' with
      | ⟨i, hi⟩ => exact ⟨_, hi⟩

/-- The values of the structure of an assignment: the names 0, …, N − 1, at every type. -/
abbrev FinD (N : Nat) : Ty → Type := fun _ => Fin N

/-- The structure of an assignment v of truth values to elementary parts, without abstraction: an
    atom or an application of named values is true when v makes the expression that names them so. -/
def valR (N : Nat) (v : EExpr → Bool) : String → List (FinD N .ind) → Bool :=
  fun P xs => v (.atom P (xs.map Fin.val))

def valAp1 (N : Nat) (v : EExpr → Bool) {a : Ty} {k : Nat} (f : FinD N (.fn1 a k))
    (x : FinD N a) : Bool := v (.app1 a k f.val x.val)

def valAp2 (N : Nat) (v : EExpr → Bool) {a b : Ty} {k : Nat} (f : FinD N (.fn2 a b k))
    (x : FinD N a) (y : FinD N b) : Bool := v (.app2 a b k f.val x.val y.val)

def valA (N : Nat) : (τ : Ty) → (FinD N τ → Bool) → Bool := fun _ f => allFin N f

theorem valA_spec (N : Nat) (τ : Ty) (f : FinD N τ → Bool) : valA N τ f = true ↔ ∀ d, f d = true :=
  ⟨allFin_true N f, allFin_of N f⟩

theorem evalIn_val (N : Nat) (v : EExpr → Bool) (θ : Env (FinD N)) : ∀ e : EExpr,
    e.evalIn (valR N v) (valAp1 N v) (valAp2 N v) θ = (e.rename fun τ k => Fin.val (θ τ k)).evalv v
  | .atom P xs => by
    show v (.atom P ((xs.map (θ .ind)).map Fin.val)) = v (.atom P (xs.map fun k => Fin.val (θ .ind k)))
    exact congrArg (fun l => v (.atom P l)) (map_map' (θ .ind) Fin.val xs)
  | .app1 .. => rfl
  | .app2 .. => rfl
  | .neg e => by
    show (!(e.evalIn _ _ _ θ)) = !((e.rename _).evalv v)
    rw [evalIn_val N v θ e]
  | .or e₁ e₂ => by
    show (e₁.evalIn _ _ _ θ || e₂.evalIn _ _ _ θ) = ((e₁.rename _).evalv v || (e₂.rename _).evalv v)
    rw [evalIn_val N v θ e₁, evalIn_val N v θ e₂]

/-! ## Instances -/

/-- The renaming s with the name n at type τ sent to c. -/
def supd (s : Ty → Nat → Nat) (τ : Ty) (n c : Nat) : Ty → Nat → Nat := fun σ m =>
  if (tyBeq σ τ && decide (m = n)) = true then c else s σ m

theorem supd_eq (s : Ty → Nat → Nat) (τ : Ty) (n c : Nat) : supd s τ n c τ n = c := by
  unfold supd
  rw [tyBeq_self, decide_eq_true rfl]
  rfl

theorem supd_ne (s : Ty → Nat → Nat) {τ : Ty} {n : Nat} (c : Nat) {σ : Ty} {m : Nat}
    (h : σ = τ → m ≠ n) : supd s τ n c σ m = s σ m := by
  unfold supd
  cases hb : tyBeq σ τ with
  | false => rfl
  | true => rw [decide_eq_false (h (eq_of_tyBeq hb))]; rfl

/-- The names 0, …, n − 1. -/
def upto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upto n

theorem mem_upto : ∀ {n k : Nat}, k < n → k ∈ upto n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, h => match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | .inl e => e ▸ .head _
    | .inr h' => .tail _ (mem_upto h')

/-- The instances of the existential part: each existential variable renamed to a name of C, in
    every way, the free variables renamed by s. -/
def PExpr.insts (C : List Nat) : PExpr → (Ty → Nat → Nat) → List EExpr
  | .el e, s => [e.rename s]
  | .ex τ n p, s => C.flatMap fun c => p.insts C (supd s τ n c)
  | .all _ _ _, _ => []

theorem anyv_of_mem (v : EExpr → Bool) {c : EExpr} (hc : c.evalv v = true) :
    ∀ {Γ : List EExpr}, c ∈ Γ → anyv v Γ = true
  | _ :: _, .head _ => by show (c.evalv v || _) = true; rw [hc]; rfl
  | e :: _, .tail _ h => by show (e.evalv v || _) = true; rw [anyv_of_mem v hc h]; cases e.evalv v <;> rfl

/-- **Herbrand's theorem for the class, in the structure of an assignment.** If the existential
    part is true in the structure of v at values that agree with the renaming s on the names up to
    its bound, one of its instances is true under v. -/
theorem PExpr.insts_true (N : Nat) (v : EExpr → Bool) : ∀ (q : PExpr), q.isEx = true →
    ∀ (θ : Env (FinD N)) (s : Ty → Nat → Nat),
      (∀ τ k, k ≤ q.bound → Fin.val (θ τ k) = s τ k) →
      q.evalIn (valR N v) (valAp1 N v) (valAp2 N v) (valA N) θ = true →
      ∃ c, c ∈ q.insts (upto N) s ∧ c.evalv v = true
  | .el e, _, θ, s, hs, h => by
    have h1 : (e.rename fun τ k => Fin.val (θ τ k)).evalv v = true := by
      rw [← evalIn_val N v θ e]; exact h
    rw [e.rename_congr hs] at h1
    exact ⟨e.rename s, .head _, h1⟩
  | .ex τ n p, hp, θ, s, hs, h => by
    have h' : (!(allFin N fun d =>
        !(p.evalIn (valR N v) (valAp1 N v) (valAp2 N v) (valA N) (θ.upd τ n d)))) = true := h
    cases hA : allFin N (fun d =>
        !(p.evalIn (valR N v) (valAp1 N v) (valAp2 N v) (valA N) (θ.upd τ n d))) with
    | true => rw [hA] at h'; exact bool_absurd h'
    | false =>
      match allFin_false N _ hA with
      | ⟨d, hd⟩ =>
        have hd' : p.evalIn (valR N v) (valAp1 N v) (valAp2 N v) (valA N) (θ.upd τ n d) = true := by
          revert hd
          cases p.evalIn (valR N v) (valAp1 N v) (valAp2 N v) (valA N) (θ.upd τ n d) <;> intro hd
          · exact bool_absurd hd.symm
          · rfl
        have hs' : ∀ σ k, k ≤ p.bound → Fin.val (θ.upd τ n d σ k) = supd s τ n d.val σ k :=
          fun σ k hk => by
            rcases upd_split σ τ k n with ⟨hσ, hk'⟩ | hne
            · subst hσ; subst hk'
              exact (congrArg Fin.val (Env.upd_eq θ _ _ d)).trans (supd_eq s _ _ d.val).symm
            · exact (congrArg Fin.val (Env.upd_ne θ d hne)).trans
                ((hs σ k (Nat.le_trans hk (Nat.le_add_left _ n))).trans (supd_ne s d.val hne).symm)
        match insts_true N v p hp _ _ hs' hd' with
        | ⟨c, hc, hcv⟩ => exact ⟨c, mem_flatMap' (mem_upto d.isLt) hc, hcv⟩

/-- Every assignment of truth values makes one of the instances true, if the existential part is
    true in every structure. -/
theorem PExpr.anyv_insts (q : PExpr) (hq : q.isEx = true) (hv : q.Valid) (v : EExpr → Bool) :
    anyv v (q.insts (upto (q.bound + 2)) fun _ k => k) = true := by
  have hN : 0 < q.bound + 2 := Nat.zero_lt_succ _
  let θ : Env (FinD (q.bound + 2)) := fun _ k =>
    if h : k < q.bound + 2 then ⟨k, h⟩ else ⟨0, hN⟩
  have hθ : ∀ τ k, k ≤ q.bound → Fin.val (θ τ k) = k := fun τ k hk => by
    show Fin.val (if h : k < q.bound + 2 then ⟨k, h⟩ else ⟨0, hN⟩) = k
    split
    · rfl
    · next h => exact absurd (Nat.lt_of_le_of_lt hk (Nat.lt_succ_of_le (Nat.le_succ _))) h
  match PExpr.insts_true (q.bound + 2) v q hq θ (fun _ k => k) hθ
      (hv _ _ (valAp1 (q.bound + 2) v) (valAp2 (q.bound + 2) v) _ (valA_spec _) θ) with
  | ⟨_, hc, hcv⟩ => exact anyv_of_mem v hcv hc

/-- Each instance is an instance of the ✱9 proposition the existential part stands for. -/
theorem PExpr.insts_path (C : List Nat) (ρ : Env V) : ∀ (q : PExpr), q.isEx = true →
    ∀ (s : Ty → Nat → Nat) (θ : Env V), Env.Eqv θ (fun τ k => ρ τ (s τ k)) →
      ∀ c, c ∈ q.insts C s → ExPath (q.den θ) (c.den ρ)
  | .el e, _, s, θ, hθ, c, hc => by
    have hc' : c = e.rename s := mem_singleton_inv hc
    subst hc'
    show e.den θ = (e.rename s).den ρ
    rw [EExpr.den_rename, ← EExpr.den_congr hθ e]
  | .ex τ n p, hp, s, θ, hθ, c, hc =>
    match mem_flatMap_inv hc with
    | ⟨c₀, _, hc₀⟩ =>
      have hθ' : Env.Eqv (θ.upd τ n (ρ τ c₀)) (fun σ k => ρ σ (supd s τ n c₀ σ k)) := by
        intro σ k
        show θ.upd τ n (ρ τ c₀) σ k = ρ σ (supd s τ n c₀ σ k)
        rcases upd_split σ τ k n with ⟨hσ, hk⟩ | hne
        · subst hσ; subst hk; rw [Env.upd_eq, supd_eq]
        · rw [Env.upd_ne _ _ hne, supd_ne _ _ hne]; exact hθ σ k
      Exists.intro (ρ τ c₀) (insts_path C ρ p hp (supd s τ n c₀) _ hθ' c hc₀)

/-! ## Completeness -/

/-- From a list of instances that every assignment makes one of true, to the proposition. -/
theorem exEx_of_insts (sw : Rule) {S : Sys V} {E : PF V} (hE : IsEx E) (ρ : Env V)
    (Γ : List EExpr) (hΓ : ∀ v, anyv v Γ = true) (hpath : ∀ c, c ∈ Γ → ExPath E (c.den ρ)) :
    Thm9 S ⟨.printed, sw⟩ E := by
  have hT : Thm9 S ⟨.printed, sw⟩ (.el (seqDen ρ Γ)) := tauto_complete ρ Γ hΓ
  cases Γ with
  | nil => exact bool_absurd (hΓ fun _ => false)
  | cons c cs =>
    exact herbrand_printed_any sw hE (c.den ρ) (cs.map (EExpr.den ρ))
      (fun c' hc' => match mem_map_inv (l := c :: cs) hc' with
        | ⟨e, he, hce⟩ => hce ▸ hpath e he) hT

/-- The existential part: an expression with only existential quantifiers, true in every
    structure, stands for a ✱9 theorem (the definitions as printed, any rule). -/
theorem exEx_complete (sw : Rule) {S : Sys V} (q : PExpr) (hq : q.isEx = true) (hv : q.Valid)
    (ρ : Env V) : Thm9 S ⟨.printed, sw⟩ (q.den ρ) :=
  exEx_of_insts sw (q.isEx_den hq ρ) ρ _ (q.anyv_insts hq hv)
    (fun c hc => q.insts_path _ ρ hq _ ρ (fun _ _ => rfl) c hc)

/-- **Completeness of ✱9's method for the class, under the definitions as printed.** An expression
    whose universal quantifiers all come before its existential ones, true in every structure (under
    every assignment to its variables, of any types), stands for a theorem of ✱9's method under the
    definitions as printed with any rule of the reading, in every system and every family of
    variables, under every assignment to its real variables (a value for every variable of every
    type, `Env V`; at a family with an empty type there is none, and it says nothing). The proof uses
    ✱1·2–✱1·6 for elementary propositions, ✱9·1, ✱9·11, ✱9·12 and ✱9·13, and no rule of the
    reading. -/
theorem complete_AE_printed_any (sw : Rule) {S : Sys V} : ∀ (p : PExpr), p.isAE = true → p.Valid →
    ∀ ρ : Env V, Thm9 S ⟨.printed, sw⟩ (p.den ρ)
  | .el e, hp, hv, ρ => exEx_complete sw (.el e) hp hv ρ
  | .ex τ n p, hp, hv, ρ => exEx_complete sw (.ex τ n p) hp hv ρ
  | .all τ n p, hp, hv, ρ => Thm9.gen fun x => complete_AE_printed_any sw p hp hv.of_all (ρ.upd τ n x)

/-- **Completeness of ✱9's working reading C for the class**: every expression whose universal
    quantifiers all come before its existential ones, true in every structure, stands for a theorem
    of C (the definitions as printed with ✱8·13), in every system and every family of variables,
    under every assignment to its real variables (a value for every variable of every type, `Env V`;
    at a family with an empty type there is none, and it says nothing). ✱8·13 is not used. -/
theorem complete_AE_russell {S : Sys V} (p : PExpr) (hp : p.isAE = true) (hv : p.Valid)
    (ρ : Env V) : Thm9 S Reading.russell (p.den ρ) :=
  complete_AE_printed_any .exch p hp hv ρ

/-- The same in reading A, the definitions as printed with no rule. -/
theorem complete_AE_printed {S : Sys V} (p : PExpr) (hp : p.isAE = true) (hv : p.Valid)
    (ρ : Env V) : Thm9 S Reading.printed (p.den ρ) :=
  complete_AE_printed_any .basic p hp hv ρ

/-! ## With one step of ✱8·13: the drinker in C -/

/-- (y) : (∃x) . ∼Px ∨ Py: P a predicate letter, y (named 1) and x (named 0) individuals. -/
def drinkerAE (P : String) : PExpr :=
  .all .ind 1 (.ex .ind 0 (.el (.or (.neg (.atom P [0])) (.atom P [1]))))

theorem drinkerAE_isAE (P : String) : (drinkerAE P).isAE = true := rfl

/-- A quantifier of a structure is false at a function that is false at some value. -/
theorem A_false_of {D : Ty → Type} {A : (τ : Ty) → (D τ → Bool) → Bool}
    (hA : ∀ τ f, A τ f = true ↔ ∀ d, f d = true) {τ : Ty} {f : D τ → Bool} (d : D τ)
    (h : f d = false) : A τ f = false := by
  cases hf : A τ f with
  | false => rfl
  | true =>
    have h1 := (hA τ f).mp hf d
    rw [h] at h1; exact bool_absurd h1

/-- (y) : (∃x) . ∼Px ∨ Py is true in every structure: at each value of y, x takes the same value. -/
theorem drinkerAE_valid (P : String) : (drinkerAE P).Valid := by
  intro D R ap1 ap2 A hA θ
  refine (hA _ _).mpr fun d => ?_
  have hx : (θ.upd .ind 1 d).upd .ind 0 d .ind 0 = d := Env.upd_eq _ _ _ _
  have hy : (θ.upd .ind 1 d).upd .ind 0 d .ind 1 = d := by
    rw [Env.upd_ne _ _ (fun _ => by decide)]; exact Env.upd_eq _ _ _ _
  show (!(A .ind fun e => !(PExpr.evalIn R ap1 ap2 A
    (.el (.or (.neg (.atom P [0])) (.atom P [1]))) ((θ.upd .ind 1 d).upd .ind 0 e)))) = true
  rw [A_false_of hA d (by
    show (!((!(R P [(θ.upd .ind 1 d).upd .ind 0 d .ind 0])) ||
      R P [(θ.upd .ind 1 d).upd .ind 0 d .ind 1])) = false
    rw [hx, hy]; cases R P [d] <;> rfl)]
  rfl

/-- **The drinker, (∃x) : (y) . Px ⊃ Py, is a theorem of C** (`Reading.russell`), in every system `S`
    and every family of variables `V` given a variable of every type (`d`), with x and y individuals
    and P a predicate letter. `complete_AE_russell` gives (y) : (∃x) . ∼Px ∨ Py (`drinkerAE`), at the
    values `d` gives; that proposition has no real variable. One step of ✱8·13 then exchanges (y) and
    (∃x), which the ∨ separates (x occurs only in ∼Px, y only in Py). Under A, without ✱8·13, it is a
    theorem too, given an individual variable, by another route (`drinker_printed`). -/
theorem drinker_russell (S : Sys V) (d : ∀ τ, V τ) (P : String) :
    Thm9 S Reading.russell (PF.ex (τ := .ind) fun x => PF.all (τ := .ind) fun y =>
      PF.el (EF.imp (.atom P [x]) (.atom P [y]))) :=
  have h1 : Thm9 S Reading.russell (PF.all (τ := .ind) fun y => PF.ex (τ := .ind) fun x =>
      PF.el (.or (.neg (.atom P [x])) (.atom P [y]))) :=
    complete_AE_russell (drinkerAE P) (drinkerAE_isAE P) (drinkerAE_valid P) fun τ _ => d τ
  Thm9.exch rfl (ExchStep.here (k₁ := true) (k₂ := false)
    (Sep.right (fun y => PF.el (.atom P [y])) (fun x => PF.el (.neg (.atom P [x])))
      fun _ _ => Merge.el _ _)) h1

/-! ## The drinker in A, without ✱8·13 -/

/-- **The drinker, (∃x) : (y) . Px ⊃ Py, is a theorem of A** (`Reading.printed`, the definitions as
    printed with no rule), in every system `S` and every family of variables `V` given an individual
    (`c`), with x and y individuals and P a predicate letter. ✱9·1, at c, for the function of t
    constant at (w) . Pw asserts (∃z) . ∼Pz . ∨ . (∃t) : (w) . Pw, which ✱9·01, ✱9·05, ✱9·06 and
    ✱9·04 write (∃z) : (∃t) : (w) . ∼Pz ∨ Pw. The implication from it to the drinker is, by ✱9·01,
    ✱9·02, ✱9·07, ✱9·03 and ✱9·08, (z) : (∃x) : (t) : (y) : (∃w) . ∼Pz ∨ Pw . ⊃ . ∼Px ∨ Py:
    ✱9·13 takes z, t and y, and ✱9·1 with ✱9·12 takes x to be z and w to be y, which leaves an
    instance of ✱2·08 (`eId`). ✱9·12 then gives the drinker. No rule of the reading is used. -/
theorem drinker_printed (S : Sys V) (c : V .ind) (P : String) :
    Thm9 S Reading.printed (PF.ex (τ := .ind) fun x => PF.all (τ := .ind) fun y =>
      PF.el (EF.imp (.atom P [x]) (.atom P [y]))) :=
  Thm9.mp (Thm9.ex1 (fun (_ : V .ind) => PF.all (τ := .ind) fun w => PF.el (.atom P [w])) c)
    (Thm9.gen fun z => exI z (Thm9.gen fun _ => Thm9.gen fun y =>
      exI y (eId (EF.imp (.atom P [z]) (.atom P [y])))))

/-! ## The converse, and the class characterized -/

/-- **Soundness of ✱9's method in every structure without abstraction**, under every reading, for
    the system without comprehension and without ✱12·1, ✱12·11: a ✱9 theorem at the variables of a
    structure, every type of which has a value, is true there (`thm9_toQ`, `qsound_base`). -/
theorem thm9_sound_struct (M : QStruct) {S : Sys M.den} (hc : S.compr = false) (hr : S.red = false)
    (hM : ∀ τ, Nonempty (M.den τ)) {R : Reading} {p : PF M.den} (h : Thm9 S R p) :
    p.toQ.evalS M = true :=
  qsound_base M hc hr (thm9_toQ hM h)

/-- For an expression whose universal quantifiers all come before its existential ones: it is true
    in every structure exactly when it stands, under every assignment to its variables in every
    structure, for a theorem of ✱9's method under the definitions as printed (with any rule) in every
    system without comprehension and without ✱12·1. -/
theorem valid_iff_AE {p : PExpr} (hp : p.isAE = true) (sw : Rule) :
    p.Valid ↔ ∀ (M : QStruct) (θ : Env M.den) (S : Sys M.den), S.compr = false → S.red = false →
      Thm9 S ⟨.printed, sw⟩ (p.den θ) :=
  ⟨fun hv _ θ _ _ _ => complete_AE_printed_any sw p hp hv θ,
   fun h => (p.valid_iff).mpr fun M θ => thm9_sound_struct M rfl rfl (fun τ => ⟨θ τ 0⟩)
     (h M θ ⟨false, false, ⟨fun _ _ => False, fun _ _ => False⟩⟩ rfl rfl)⟩

/-! ## Structures with abstraction are not enough -/

/-- (∃f) . f!x: f, named 0, a predicative function of individuals; x, named 1, an individual. -/
def fnEx : PExpr := .ex (Ty.pred1 .ind) 0 (.el (.app1 .ind 0 0 1))

theorem fnEx_isAE : fnEx.isAE = true := rfl

/-- An existential is true in a `QModel` when it has a true instance. -/
theorem QModel.eval_ex_of' (M : QModel) {τ : Ty} {φ : M.den τ → QF M.den} (d : M.den τ)
    (h : (φ d).eval M = true) : (QF.ex φ).eval M = true := by
  show (!(M.A τ fun x => !((φ x).eval M))) = true
  cases hA : M.A τ (fun x => !((φ x).eval M)) with
  | false => rfl
  | true =>
    have h1 := (M.hA _ _).mp hA d
    rw [h] at h1; exact bool_absurd h1

/-- One value at every type, no atom or application true: a structure without abstraction. -/
def unitStruct : QStruct where
  den _ := Unit
  R _ _ := false
  ap1 _ _ := false
  ap2 _ _ _ := false
  A _ f := f ()
  hA _ _ := ⟨fun h d => match d with | () => h, fun h => h ()⟩

/-- **Truth in every structure with abstraction does not give a ✱9 theorem.** (∃f) . f!x is true in
    every `QModel` (the structures `thm9_sound` uses), under every assignment to its variables: f may
    be the value that applies as the constant true function (`lam1`). It is not a theorem of ✱9's
    method, under any reading, in a system without comprehension and without ✱12·1, at the variables
    of `unitStruct`, where it is false. It is in the class of `complete_AE_printed_any`. -/
theorem fnEx_models_not_thm9 :
    (∀ (M : QModel) (θ : Env M.den), (fnEx.den θ).toQ.eval M = true) ∧
    ∀ (S : Sys unitStruct.den), S.compr = false → S.red = false → ∀ R : Reading,
      ¬ Thm9 S R (fnEx.den fun _ _ => ()) :=
  ⟨fun M θ => QModel.eval_ex_of' M (M.lam1 fun _ => true) (by
      show M.ap1 ((θ.upd (Ty.pred1 .ind) 0 (M.lam1 fun _ => true)) (.fn1 .ind 0) 0)
        ((θ.upd (Ty.pred1 .ind) 0 (M.lam1 fun _ => true)) .ind 1) = true
      rw [Env.upd_eq, Env.upd_ne _ _ (fun h => Ty.noConfusion h), M.ap_lam1]),
   fun _ hc hr _ h => by
      have h1 := thm9_sound_struct unitStruct hc hr (fun _ => ⟨()⟩) h
      exact bool_absurd h1⟩

/-- So (∃f) . f!x is not true in every structure without abstraction. -/
theorem fnEx_not_valid : ¬ fnEx.Valid := fun h => by
  have h1 := (fnEx.valid_iff.mp h) unitStruct fun _ _ => ()
  exact bool_absurd h1

end PM.F9

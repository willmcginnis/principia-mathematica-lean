import PM.Models.OwnVariables
/-!
  Two-valued structures without abstraction (`QStruct`, PM/Models/Finite.lean) in which it is chosen, for
  each excess k, whether the functions of one argument (of two) of the types `fn1 a k` (`fn2 a b k`) are
  all truth tables or only the constants. `ordStruct` makes the choice "constants at k = 0, tables above"
  too, but with other letters: in it no letter is true, while here a letter is true of its first argument if
  that is `true`.
  They are models of the systems without comprehension and without ✱12·1, ✱12·11 (`qsound_base`), and of
  such a system with further primitive propositions that are true in them (`qthmWith_sound`); used in
  PM/Reducibility/ to show that one form of the axiom of reducibility does not give another.
  Every declaration here uses no axiom.
-/
namespace PM
open QF

/-! ## When some function represents a formula with a hole, in a `QStruct` -/

/-- An existential is true in a `QStruct` when it has a true instance. -/
theorem evalS_ex_of (M : QStruct) (τ : Ty) (g : M.den τ → Bool) (d : M.den τ) (h : g d = true) :
    (!(M.A τ fun x => !(g x))) = true := by
  cases hA : M.A τ (fun x => !(g x)) with
  | false => rfl
  | true => have := (M.hA _ _).mp hA d; rw [h] at this; cases this

/-- (∃f) : χx . ≡ₓ . f x, f of type `fn1 a k`, is true in M if some function of that type has the truth
    table of χ. -/
theorem evalS_rep1 (M : QStruct) {a : Ty} {k : Nat} (χ : M.den a → QF M.den) (f : M.den (.fn1 a k))
    (h : ∀ x, M.ap1 f x = (χ x).evalS M) :
    (ex (τ := .fn1 a k) fun f => fiff χ fun x => .app1 f x).evalS M = true :=
  evalS_ex_of M (.fn1 a k) _ f ((M.hA _ _).mpr fun x => iffB_of_eq (h x))

/-- The same for functions of two arguments. -/
theorem evalS_rep2 (M : QStruct) {a b : Ty} {k : Nat} (χ : M.den a → M.den b → QF M.den)
    (f : M.den (.fn2 a b k)) (h : ∀ x y, M.ap2 f x y = (χ x y).evalS M) :
    (ex (τ := .fn2 a b k) fun f => .all fun x => .all fun y => iff (χ x y) (.app2 f x y)).evalS M = true :=
  evalS_ex_of M (.fn2 a b k) _ f ((M.hA _ _).mpr fun x => (M.hA _ _).mpr fun y => iffB_of_eq (h x y))

/-! ## The structures -/

/-- Tables from A to R, or constant functions with values in R. -/
def Sh.tableOr (full : Bool) (A R : Sh) : Sh :=
  match full with
  | true => A.pow R
  | false => R

/-- Look up in a table, or the constant. -/
def Sh.apOr : (full : Bool) → (A R : Sh) → (Sh.tableOr full A R).T → A.T → R.T
  | true, A, R, f, x => Sh.ap A R f x
  | false, _, _, f, _ => f

/-- Tabulate, when all tables are there. -/
theorem Sh.apOr_lam {full : Bool} (hf : full = true) (A R : Sh) (g : A.T → R.T) :
    ∃ f : (Sh.tableOr full A R).T, ∀ x, Sh.apOr full A R f x = g x := by
  subst hf; exact ⟨Sh.lam A R g, Sh.ap_lam A R g⟩

/-- The values of a type: two individuals; `fn1 a k` all truth tables if `u₁ k`, else the constants;
    `fn2 a b k` all truth tables if `u₂ k`, else the constants. -/
def Ty.shTables (u₁ u₂ : Nat → Bool) : Ty → Sh
  | .ind => .bool
  | .fn1 a k => Sh.tableOr (u₁ k) (a.shTables u₁ u₂) .bool
  | .fn2 a b k => Sh.tableOr (u₂ k) (.prod (a.shTables u₁ u₂) (b.shTables u₁ u₂)) .bool

/-- The structure; a letter is true of its first argument if that is `true`. -/
def tableStruct (u₁ u₂ : Nat → Bool) : QStruct where
  den τ := (τ.shTables u₁ u₂).T
  R := fun _ xs => xs.headD false
  ap1 := fun {a k} f x => Sh.apOr (u₁ k) (a.shTables u₁ u₂) .bool f x
  ap2 := fun {a b k} f x y => Sh.apOr (u₂ k) (.prod (a.shTables u₁ u₂) (b.shTables u₁ u₂)) .bool f (x, y)
  A τ := Sh.all (τ.shTables u₁ u₂)
  hA τ := Sh.all_spec (τ.shTables u₁ u₂)

variable {u₁ u₂ : Nat → Bool}

/-- Where all truth tables are there, every formula with a hole has a representative of that type. -/
theorem tableStruct_rep1 {k : Nat} (h : u₁ k = true) {a : Ty}
    (χ : (tableStruct u₁ u₂).den a → QF (tableStruct u₁ u₂).den) :
    (ex (τ := .fn1 a k) fun f => fiff χ fun x => .app1 f x).evalS (tableStruct u₁ u₂) = true :=
  match Sh.apOr_lam h (a.shTables u₁ u₂) .bool fun x => (χ x).evalS (tableStruct u₁ u₂) with
  | ⟨f, hf⟩ => evalS_rep1 (tableStruct u₁ u₂) χ f hf

/-- The same for functions of two arguments. -/
theorem tableStruct_rep2 {k : Nat} (h : u₂ k = true) {a b : Ty}
    (χ : (tableStruct u₁ u₂).den a → (tableStruct u₁ u₂).den b → QF (tableStruct u₁ u₂).den) :
    (ex (τ := .fn2 a b k) fun f => .all fun x => .all fun y => iff (χ x y) (.app2 f x y)).evalS
      (tableStruct u₁ u₂) = true :=
  match Sh.apOr_lam h (.prod (a.shTables u₁ u₂) (b.shTables u₁ u₂)) .bool
      fun i => (χ i.1 i.2).evalS (tableStruct u₁ u₂) with
  | ⟨f, hf⟩ => evalS_rep2 (tableStruct u₁ u₂) χ f fun x y => hf (x, y)

/-- Where only the constants are there, no function of an individual of that type agrees with the letter
    φ, which is true of `true` and not of `false`. -/
theorem tableStruct_not_rep1 {k : Nat} (h : u₁ k = false) :
    (ex (τ := .fn1 .ind k) fun f => fiff (fun x => .atom "φ" [x]) fun x => .app1 f x).evalS
      (tableStruct u₁ u₂) = false := by
  show (!(Sh.all (Sh.tableOr (u₁ k) .bool .bool) fun f => !(Sh.all .bool fun x =>
    !(!(!x || Sh.apOr (u₁ k) .bool .bool f x) || !(!(Sh.apOr (u₁ k) .bool .bool f x) || x))))) = false
  rw [h]; rfl

/-- The same for functions of two individuals. -/
theorem tableStruct_not_rep2 {k : Nat} (h : u₂ k = false) :
    (ex (τ := .fn2 .ind .ind k) fun f => .all fun x => .all fun y =>
      iff (.atom "φ" [x]) (.app2 f x y)).evalS (tableStruct u₁ u₂) = false := by
  show (!(Sh.all (Sh.tableOr (u₂ k) (.prod .bool .bool) .bool) fun f =>
    !(Sh.all .bool fun x => Sh.all .bool fun y => !(!(!x || Sh.apOr (u₂ k) (.prod .bool .bool) .bool f (x, y)) ||
      !(!(Sh.apOr (u₂ k) (.prod .bool .bool) .bool f (x, y)) || x))))) = false
  rw [h]; rfl

end PM

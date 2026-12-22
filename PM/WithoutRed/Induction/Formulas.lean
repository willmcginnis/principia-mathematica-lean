import PM.WithoutRed.Written
/-!
  Formulas written out, with the orders of their variables: the comprehension of PM/WithoutRed/Induction/.

  `Wr N M φ` says by clauses that φ is a formula with places for finitely many variables, each of its type, in which every
  function variable that is applied, real or apparent, is of order N at most, and every apparent variable of order less than M.
  No clause compares variables, so a formula that does (PM/Exotic.lean) is not among them. Each argument is a place or a
  given variable; as an argument is of lower order than the function applied to it, all the variables of the formula are of
  order N at most (in an elementary proposition they are individuals). A formula in which a function of higher order stands,
  free or not, is not among them.

  Comprehension at a type of order N for the formulas of `Wr N N` is what the Introduction describes on pp. 53 to 56, a real
  function variable counting at its own order (p. 55): the function's order is above that of each of its apparent variables
  and not below that of any function in it (`Wr.lvl`: such a formula passes the library's order check). PM does not state
  comprehension; that it has it apart from the axiom of reducibility is a reading (Landini 1998, p. 267, holds that its
  comprehension principles are its reducibility schemata). `Wr N (N + 1)` is wider: the function may have apparent variables
  of its own order.

  Beside the other classes of formulas of PM/WithoutRed/: `Written` asks nothing of orders and is for predicative types only.
  It counts F!(φ!ẑ, x) as a predicative function of x (p. 55), F! standing for a matrix. `Wr` does not, since F! is there of the
  second order at least, and a predicative function of an individual of the first. `collapse` (PM/WithoutRed/Induction/Limits.lean)
  says what follows if both are granted. Neither kind of formula contains the other. The systems of `Matrices` grant
  F!(φ!ẑ, x) for F! of every order. They are not shown to be of the kind `Below N` for an N above 0, and
  PM/WithoutRed/Induction/Refuted.lean says nothing about them.
-/
namespace PM
namespace WithoutRed
open QF

/-- Values for a list of variables. -/
def Env (V : Ty → Type) : List Ty → Type
  | [] => Unit
  | τ :: Γ => V τ × Env V Γ
set_option genInjectivity false in
/-- A place for a variable of type τ in the list. -/
inductive Plc : List Ty → Ty → Type where
  | z {τ : Ty} {Γ : List Ty} : Plc (τ :: Γ) τ
  | s {τ σ : Ty} {Γ : List Ty} : Plc Γ τ → Plc (σ :: Γ) τ
def Plc.get {V : Ty → Type} : {Γ : List Ty} → {τ : Ty} → Plc Γ τ → Env V Γ → V τ
  | _, _, .z, v => v.1
  | _, _, .s i, v => Plc.get i v.2
set_option genInjectivity false in
/-- What may stand as an argument or be applied: a place, or a given variable. -/
inductive Arg (V : Ty → Type) (Γ : List Ty) (τ : Ty) : Type where
  | plc : Plc Γ τ → Arg V Γ τ
  | con : V τ → Arg V Γ τ
def Arg.get {V : Ty → Type} {Γ : List Ty} {τ : Ty} : Arg V Γ τ → Env V Γ → V τ
  | .plc i, v => i.get v
  | .con c, _ => c

section
variable {V : Ty → Type}
/-- φ is a formula with places Γ, each function variable applied in it being of order N at most and each apparent variable of
    order less than M. -/
inductive Wr (N M : Nat) : {Γ : List Ty} → (Env V Γ → QF V) → Prop where
  | atom {Γ : List Ty} (P : String) (xs : List (Arg V Γ .ind)) : Wr N M fun v => .atom P (xs.map fun x => x.get v)
  | app1 {Γ : List Ty} {a : Ty} {k : Nat} (f : Arg V Γ (.fn1 a k)) (x : Arg V Γ a) : (Ty.fn1 a k).ord ≤ N →
      Wr N M fun v => .app1 (f.get v) (x.get v)
  | app2 {Γ : List Ty} {a b : Ty} {k : Nat} (f : Arg V Γ (.fn2 a b k)) (x : Arg V Γ a) (y : Arg V Γ b) :
      (Ty.fn2 a b k).ord ≤ N → Wr N M fun v => .app2 (f.get v) (x.get v) (y.get v)
  | neg {Γ : List Ty} {φ : Env V Γ → QF V} : Wr N M φ → Wr N M fun v => .neg (φ v)
  | or {Γ : List Ty} {φ χ : Env V Γ → QF V} : Wr N M φ → Wr N M χ → Wr N M fun v => .or (φ v) (χ v)
  | all {Γ : List Ty} {τ : Ty} {φ : Env V (τ :: Γ) → QF V} : τ.ord < M → Wr N M φ → Wr N M fun v => .all fun z => φ (z, v)

theorem Wr.mono {N M N' M' : Nat} (hN : N ≤ N') (hM : M ≤ M') {Γ : List Ty} {φ : Env V Γ → QF V} (h : Wr N M φ) : Wr N' M' φ := by
  induction h with
  | atom P xs => exact .atom P xs
  | app1 f x h => exact .app1 f x (Nat.le_trans h hN)
  | app2 f x y h => exact .app2 f x y (Nat.le_trans h hN)
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | all h _ ih => exact .all (Nat.lt_of_lt_of_le h hM) ih
theorem Wr.imp {N M : Nat} {Γ : List Ty} {φ χ : Env V Γ → QF V} (h : Wr N M φ) (k : Wr N M χ) : Wr N M fun v => imp (φ v) (χ v) := h.neg.or k
theorem Wr.and {N M : Nat} {Γ : List Ty} {φ χ : Env V Γ → QF V} (h : Wr N M φ) (k : Wr N M χ) : Wr N M fun v => QF.and (φ v) (χ v) :=
  (h.neg.or k.neg).neg
theorem Wr.ex {N M : Nat} {Γ : List Ty} {τ : Ty} {φ : Env V (τ :: Γ) → QF V} (ht : τ.ord < M) (h : Wr N M φ) :
    Wr N M fun v => ex fun z => φ (z, v) := (Wr.all ht h.neg).neg
/-- A formula of `Wr N N` passes the library's order check at N, N > 0, with each real function variable at its own order. -/
theorem Wr.lvl {N : Nat} (hN : 0 < N) {Γ : List Ty} {φ : Env V Γ → QF V} (h : Wr N N φ) (v : Env V Γ) : Lvl (φ v) N := by
  induction h with
  | atom _ _ => exact .atom hN
  | app1 _ _ h => exact .app1 h
  | app2 _ _ _ h => exact .app2 h
  | neg _ ih => exact .neg (ih v)
  | or _ _ ih1 ih2 => exact .or (ih1 v) (ih2 v)
  | all h _ ih => exact .all h fun z => ih (z, v)

/-! ## Systems -/
/-- The system has comprehension at least for the formulas written out, at every type and order: a formula in which no function
    variable is of higher order than the type, and every apparent variable of lower. -/
structure Orders (S : Sys V) : Prop where
  compr : S.compr = true
  one : ∀ {a : Ty} {j : Nat} (ψ : V a → QF V), Wr (Ty.fn1 a j).ord (Ty.fn1 a j).ord (Γ := [a]) (fun v => ψ v.1) → S.style.adm1 j ψ
  two : ∀ {a b : Ty} {j : Nat} (ψ : V a → V b → QF V), Wr (Ty.fn2 a b j).ord (Ty.fn2 a b j).ord (Γ := [a, b]) (fun v => ψ v.1 v.2.1) →
    S.style.adm2 j ψ
/-- The system has neither ✱12·1 nor ✱12·11, and if it has comprehension, then at the types of order N at most it admits only
    formulas written out in variables of order N at most. Of the types of higher order nothing is asked: there every formula
    may be admitted. Nor is anything asked about the orders below N among themselves: a formula in variables of order N may be
    admitted at order 1, which is the axiom of reducibility for functions of order N at most. -/
structure Below (N : Nat) (S : Sys V) : Prop where
  red : S.red = false
  one : S.compr = true → ∀ {a : Ty} {j : Nat}, (Ty.fn1 a j).ord ≤ N → ∀ ψ : V a → QF V, S.style.adm1 j ψ →
    Wr N (N + 1) (Γ := [a]) fun v => ψ v.1
  two : S.compr = true → ∀ {a b : Ty} {j : Nat}, (Ty.fn2 a b j).ord ≤ N → ∀ ψ : V a → V b → QF V, S.style.adm2 j ψ →
    Wr N (N + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1

/-- Comprehension at every type for the formulas written out, with every apparent variable of lower order than the type, and no
    axiom of reducibility. -/
def styleOrders : Style V where
  adm1 {a} j ψ := Wr (Ty.fn1 a j).ord (Ty.fn1 a j).ord (Γ := [a]) fun v => ψ v.1
  adm2 {a b} j ψ := Wr (Ty.fn2 a b j).ord (Ty.fn2 a b j).ord (Γ := [a, b]) fun v => ψ v.1 v.2.1
abbrev sysOrders : Sys V := Sys.predicative styleOrders
theorem orders_sys : Orders (sysOrders (V := V)) := ⟨rfl, fun _ h => h, fun _ h => h⟩
/-- That one system is of the kind `Below N` for every N. -/
theorem below_sys (N : Nat) : Below N (sysOrders (V := V)) :=
  ⟨rfl, fun _ _ _ h _ k => k.mono h (Nat.le_succ_of_le h), fun _ _ _ _ h _ k => k.mono h (Nat.le_succ_of_le h)⟩
/-- The same with apparent variables of the type's own order admitted. -/
def styleOwn : Style V where
  adm1 {a} j ψ := Wr (Ty.fn1 a j).ord ((Ty.fn1 a j).ord + 1) (Γ := [a]) fun v => ψ v.1
  adm2 {a b} j ψ := Wr (Ty.fn2 a b j).ord ((Ty.fn2 a b j).ord + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1
abbrev sysOwn : Sys V := Sys.predicative styleOwn
theorem orders_own : Orders (sysOwn (V := V)) :=
  ⟨rfl, fun _ h => h.mono (Nat.le_refl _) (Nat.le_succ _), fun _ h => h.mono (Nat.le_refl _) (Nat.le_succ _)⟩
theorem below_own (N : Nat) : Below N (sysOwn (V := V)) :=
  ⟨rfl, fun _ _ _ h _ k => k.mono h (Nat.succ_le_succ h), fun _ _ _ _ h _ k => k.mono h (Nat.succ_le_succ h)⟩
/-- The widest style of the kind `Below N`: at a type of order N at most every formula written out in variables of order N at
    most, and at a type of higher order every formula. -/
def styleGap (N : Nat) : Style V where
  adm1 {a} j ψ := (Ty.fn1 a j).ord ≤ N → Wr N (N + 1) (Γ := [a]) fun v => ψ v.1
  adm2 {a b} j ψ := (Ty.fn2 a b j).ord ≤ N → Wr N (N + 1) (Γ := [a, b]) fun v => ψ v.1 v.2.1
abbrev sysGap (N : Nat) : Sys V := Sys.predicative (styleGap N)
theorem orders_gap (N : Nat) : Orders (sysGap (V := V) N) :=
  ⟨rfl, fun _ h k => h.mono k (Nat.le_succ_of_le k), fun _ h k => h.mono k (Nat.le_succ_of_le k)⟩
theorem below_gap (N : Nat) : Below N (sysGap (V := V) N) := ⟨rfl, fun _ _ _ h _ k => k h, fun _ _ _ _ h _ k => k h⟩
/-- A system with no comprehension and without ✱12·1, ✱12·11 is of the kind `Below N`. -/
theorem below_base (st : Style V) (N : Nat) : Below N (Sys.base st) := ⟨rfl, nofun, nofun⟩
end
end WithoutRed
end PM

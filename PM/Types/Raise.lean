import PM.StylesEquiv
import PM.StylesDiffer
/-!
  Typical ambiguity as a theorem about derivations (Vol. I, pp. 68 and 172; Vol. II, p. xii; claim B16 of
  docs/PM_CLAIMS.md; the page is docs/TYPICAL_AMBIGUITY.md).

  p. 68: "we may replace the type of individuals by any other type, provided we make a corresponding change in all the
  other types occurring in the same context." p. 172: "if we prove any proposition on the assumption that one of our
  variables is an individual, and another is a function of order n, the proof will still hold if, in place of an
  individual, we take a function of order m, and in place of our function of order n we take a function of order n + m,
  with corresponding changes for any other variables that may be involved. This results from the assumption that our
  primitive propositions are to apply to variables of any order."

  Elsewhere in the library this is met by stating each theorem for arbitrary types, which are Lean parameters (claim
  B2). Here it is a theorem about derivations. Take a type a. `Ty.raise a` puts a for the type of individuals in every
  type: ι becomes a, the type of functions of individuals becomes that of functions of things of type a, and so on.
  `QF.raise a A` does the same to a formula: each apparent variable of type τ becomes one of type `a.raise τ`, and
  nothing else changes, except that a predicate letter with its arguments is given the formula that `A` says, since
  predicate letters take individuals only (`QF.atom`). The theorems say: if the formula is a theorem of a system S'
  whose variables are those of S with the new types read as the old (`Raised V a`), the raised formula is a theorem of
  S. The reason is PM's: each rule of `QThm` is stated for every type, so a raised step is a step by the same rule, if S
  has it. Comprehension has a condition, since what it admits depends on orders.

  When it holds.
  - `QThm.raise_iff`: raising carries the theorems of S' to theorems of S if and only if S has as theorems the raised
    forms of the instances of comprehension, ✱12·1 and ✱12·11 that S' has as primitive propositions (`RaisedRules`).
    The rules of ✱1 and ✱10 need no condition.
  - `QThm.raise`: for S' without comprehension, whatever A is, if S has ✱12·1 and ✱12·11 when S' has them. PM states no
    axiom of comprehension.
  - `QThm.raise_full`: for S' with or without comprehension, whatever A is, if S has ✱12·1 and ✱12·11, has comprehension
    when S' does, and is in one of the four styles (`Style.of`; or any style with `Style.AdmitsPredApp`).
  - `QThm.raise_styles`: from a system in one of the four styles to the same system at the raised types, with or without
    ✱12·1 and ✱12·11, if the formulas put for the letters are of order at most m + 1, m the order of a, in the count of
    the style, and are matrices where the style asks for matrices (`LettersFit`).
  - `RaisedLetters.fit`: for predicative function variables put for the letters, that condition holds in the two styles
    that count a real variable at its own order (p. 55).
  - `not_raise_lowestOrder_asArgument`: in the lowest-order style that counts a real variable as an argument (p. 54),
    with comprehension and without ✱12·1 and ✱12·11, putting function variables for the letters does not always give a
    theorem, even with the types left as they are. For the matrix style with that count the question is not examined
    here.

  Every declaration here uses no axiom. docs/TYPICAL_AMBIGUITY.md says what this does and does not show about PM.
-/
namespace PM
open QF

/-! ## Types -/

/-- The type τ with the type a in the place of individuals. The order that a function has above its arguments is
    kept (k). -/
def Ty.raise (a : Ty) : Ty → Ty
  | .ind => a
  | .fn1 b k => .fn1 (Ty.raise a b) k
  | .fn2 b c k => .fn2 (Ty.raise a b) (Ty.raise a c) k

/-- max (m + k) (n + k) = max m n + k. (Init's lemma uses propext, so this proof does not use it.) -/
theorem max_add_right' (m n k : Nat) : max (m + k) (n + k) = max m n + k :=
  Nat.le_antisymm
    (max_le' (Nat.add_le_add_right (le_max_left' m n) k) (Nat.add_le_add_right (le_max_right' m n) k))
    (by show (if m ≤ n then n else m) + k ≤ _
        split
        · exact le_max_right' _ _
        · exact le_max_left' _ _)

/-- p. 172's n + m: a type of order n goes to one of order n + m, m the order of a. -/
theorem Ty.ord_raise (a : Ty) : ∀ τ : Ty, (a.raise τ).ord = τ.ord + a.ord
  | .ind => (Nat.zero_add _).symm
  | .fn1 b k => by
      show (a.raise b).ord + 1 + k = b.ord + 1 + k + a.ord
      rw [Ty.ord_raise a b, Nat.add_right_comm b.ord, Nat.add_right_comm (b.ord + 1)]
  | .fn2 b c k => by
      show max (a.raise b).ord (a.raise c).ord + 1 + k = max b.ord c.ord + 1 + k + a.ord
      rw [Ty.ord_raise a b, Ty.ord_raise a c, max_add_right', Nat.add_right_comm (max b.ord c.ord),
        Nat.add_right_comm (max b.ord c.ord + 1)]

/-- Individuals put for individuals change nothing. -/
theorem Ty.raise_ind : ∀ τ : Ty, Ty.ind.raise τ = τ
  | .ind => rfl
  | .fn1 b k => congrArg (Ty.fn1 · k) (Ty.raise_ind b)
  | .fn2 b c k => by show Ty.fn2 _ _ k = _; rw [Ty.raise_ind b, Ty.raise_ind c]

/-- Raising twice is raising once. -/
theorem Ty.raise_raise (a b : Ty) : ∀ τ : Ty, a.raise (b.raise τ) = (a.raise b).raise τ
  | .ind => rfl
  | .fn1 c k => congrArg (Ty.fn1 · k) (Ty.raise_raise a b c)
  | .fn2 c d k => by show Ty.fn2 _ _ k = Ty.fn2 _ _ k; rw [Ty.raise_raise a b c, Ty.raise_raise a b d]

/-- A type of functions goes to a type of order above that of a, so not to a. -/
theorem Ty.raise_ne_self (a : Ty) {τ : Ty} (h : 0 < τ.ord) : a.raise τ ≠ a := fun e =>
  Nat.ne_of_gt (Nat.lt_add_of_pos_left h) ((Ty.ord_raise a τ).symm.trans (congrArg Ty.ord e))

/-- Two types that are raised to the same type are the same. So raising keeps what is the same and what is different
    among the types of the variables: "only the relative types of variables are relevant" (p. 169). -/
theorem Ty.raise_inj (a : Ty) : ∀ {τ σ : Ty}, a.raise τ = a.raise σ → τ = σ
  | .ind, .ind, _ => rfl
  | .ind, .fn1 b k, e => absurd e.symm (Ty.raise_ne_self a (τ := .fn1 b k) (Nat.lt_of_lt_of_le (Nat.succ_pos _)
      (Nat.le_add_right _ _)))
  | .ind, .fn2 b c k, e => absurd e.symm (Ty.raise_ne_self a (τ := .fn2 b c k) (Nat.lt_of_lt_of_le (Nat.succ_pos _)
      (Nat.le_add_right _ _)))
  | .fn1 b k, .ind, e => absurd e (Ty.raise_ne_self a (τ := .fn1 b k) (Nat.lt_of_lt_of_le (Nat.succ_pos _)
      (Nat.le_add_right _ _)))
  | .fn2 b c k, .ind, e => absurd e (Ty.raise_ne_self a (τ := .fn2 b c k) (Nat.lt_of_lt_of_le (Nat.succ_pos _)
      (Nat.le_add_right _ _)))
  | .fn1 b k, .fn1 b' k', e => by
      have h := Ty.fn1.inj e
      rw [Ty.raise_inj a h.1, h.2]
  | .fn2 b c k, .fn2 b' c' k', e => by
      have h := Ty.fn2.inj e
      rw [Ty.raise_inj a h.1, Ty.raise_inj a h.2.1, h.2.2]
  | .fn1 _ _, .fn2 _ _ _, e => nomatch e
  | .fn2 _ _ _, .fn1 _ _, e => nomatch e

/-- The variables of V with the types read as raised: what stands for an individual is a variable of type a. -/
abbrev Raised (V : Ty → Type) (a : Ty) : Ty → Type := fun τ => V (a.raise τ)

/-! ## Formulas -/
variable {V : Ty → Type}

/-- The raised formula: the type a in the place of individuals throughout, and the formula `A P xs` in the place of the
    predicate letter P at the arguments xs. -/
def QF.raise (a : Ty) (A : String → List (V a) → QF V) : QF (Raised V a) → QF V
  | .atom P xs => A P xs
  | .app1 f x => .app1 f x
  | .app2 f x y => .app2 f x y
  | .neg p => .neg (QF.raise a A p)
  | .or p q => .or (QF.raise a A p) (QF.raise a A q)
  | .all φ => .all fun x => QF.raise a A (φ x)

/-! ## Derivations -/
variable {a : Ty} {A : String → List (V a) → QF V} {S' : Sys (Raised V a)} {S : Sys V}

/-- The raised forms of the instances of comprehension, ✱12·1 and ✱12·11 that S' has as primitive propositions are
    theorems of S. -/
structure RaisedRules (a : Ty) (A : String → List (V a) → QF V) (S' : Sys (Raised V a)) (S : Sys V) : Prop where
  /-- comprehension for functions of one argument -/
  compr1 : ∀ {b : Ty} {k : Nat} (ψ : Raised V a b → QF (Raised V a)), S'.compr = true → S'.style.adm1 k ψ →
    QThm S (ex (τ := .fn1 (a.raise b) k) fun f => fiff (fun x => (ψ x).raise a A) fun x => .app1 f x)
  /-- comprehension for functions of two arguments -/
  compr2 : ∀ {b c : Ty} {k : Nat} (ψ : Raised V a b → Raised V a c → QF (Raised V a)), S'.compr = true →
    S'.style.adm2 k ψ → QThm S (ex (τ := .fn2 (a.raise b) (a.raise c) k) fun f =>
      .all fun x => .all fun y => iff ((ψ x y).raise a A) (.app2 f x y))
  /-- ✱12·1 -/
  red1 : ∀ {b : Ty} (φ : Raised V a b → QF (Raised V a)), S'.red = true →
    QThm S (ex (τ := .pred1 (a.raise b)) fun f => fiff (fun x => (φ x).raise a A) fun x => .app1 f x)
  /-- ✱12·11 -/
  red2 : ∀ {b c : Ty} (φ : Raised V a b → Raised V a c → QF (Raised V a)), S'.red = true →
    QThm S (ex (τ := .pred2 (a.raise b) (a.raise c)) fun f =>
      .all fun x => .all fun y => iff ((φ x y).raise a A) (.app2 f x y))

/-- The raising of a derivation, line by line: each use of a rule of ✱1 or ✱10 becomes a use of the same rule. -/
theorem QThm.raise_of (hR : RaisedRules a A S' S) {p : QF (Raised V a)} (h : QThm S' p) : QThm S (p.raise a A) := by
  induction h with
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | taut p => exact .taut _
  | add p q => exact .add _ _
  | perm p q => exact .perm _ _
  | assoc p q r => exact .assoc _ _ _
  | sum p q r => exact .sum _ _ _
  | inst φ y => exact .inst (fun x => QF.raise a A (φ x)) y
  | gen _ ih => exact .gen ih
  | distrib p φ => exact .distrib _ fun x => QF.raise a A (φ x)
  | compr1 hc ψ h => exact hR.compr1 ψ hc h
  | compr2 hc ψ h => exact hR.compr2 ψ hc h
  | red1 hr φ => exact hR.red1 φ hr
  | red2 hr φ => exact hR.red2 φ hr

/-- Raising carries every theorem of S' to a theorem of S exactly when S proves the raised forms of the instances of
    comprehension, ✱12·1 and ✱12·11 that S' has. -/
theorem QThm.raise_iff : (∀ p, QThm S' p → QThm S (p.raise a A)) ↔ RaisedRules a A S' S :=
  ⟨fun h => ⟨fun ψ hc hψ => h _ (.compr1 hc ψ hψ), fun ψ hc hψ => h _ (.compr2 hc ψ hψ),
    fun φ hr => h _ (.red1 hr φ), fun φ hr => h _ (.red2 hr φ)⟩, fun h _ hp => hp.raise_of h⟩

/-- **p. 172, without comprehension.** A theorem of ✱1 and ✱10, or of ✱1, ✱10, ✱12·1 and ✱12·11, is a theorem of the
    same system, or of one with more rules, when the type a is put for individuals throughout, whatever formulas are put
    for the predicate letters. -/
theorem QThm.raise (hc : S'.compr = false) (hr : S'.red = true → S.red = true) {p : QF (Raised V a)}
    (h : QThm S' p) : QThm S (p.raise a A) :=
  h.raise_of ⟨fun _ h => (Bool.noConfusion (hc.symm.trans h)), fun _ h => (Bool.noConfusion (hc.symm.trans h)),
    fun φ h => .red1 (hr h) fun x => (φ x).raise a A, fun φ h => .red2 (hr h) fun x y => (φ x y).raise a A⟩

/-! ## Comprehension, with ✱12·1 and ✱12·11 -/

/-- With ✱12·1, ✱12·11 and comprehension in one of the four styles, comprehension holds for every formula at every type
    of functions of one argument (`restyle`, from a style that admits everything). -/
theorem comprAny1 [Reducibility S] (hc : S.compr = true) (hst : S.style.AdmitsPredApp) {b : Ty} (k : Nat)
    (ψ : V b → QF V) : QThm S (ex (τ := .fn1 b k) fun f => fiff ψ fun x => .app1 f x) :=
  restyle (S := ⟨true, true, ⟨fun _ _ => True, fun _ _ => True⟩⟩) (fun _ => hc) hst (.compr1 rfl ψ trivial)
/-- The same for two arguments. -/
theorem comprAny2 [Reducibility S] (hc : S.compr = true) (hst : S.style.AdmitsPredApp) {b c : Ty} (k : Nat)
    (ψ : V b → V c → QF V) :
    QThm S (ex (τ := .fn2 b c k) fun f => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y)) :=
  restyle (S := ⟨true, true, ⟨fun _ _ => True, fun _ _ => True⟩⟩) (fun _ => hc) hst (.compr2 rfl ψ trivial)

/-- **p. 172, for the full system.** With ✱12·1 and ✱12·11 in S, and comprehension in S if S' has it, in any of the four
    styles, every theorem of S' goes to a theorem of S, whatever formulas are put for the predicate letters. -/
theorem QThm.raise_full [Reducibility S] (hc : S'.compr = true → S.compr = true) (hst : S.style.AdmitsPredApp)
    {p : QF (Raised V a)} (h : QThm S' p) : QThm S (p.raise a A) :=
  h.raise_of ⟨fun _ h _ => comprAny1 (hc h) hst _ _,
    fun _ h _ => comprAny2 (hc h) hst _ _,
    fun _ _ => .red1 (V := V) Reducibility.red _, fun _ _ => .red2 (V := V) Reducibility.red _⟩

/-! ## Comprehension without ✱12·1 and ✱12·11: the orders -/

/-- An order bound may be weakened, a real variable being counted at its own order. -/
theorem Lvl.mono {p : QF V} {m n : Nat} (hmn : m ≤ n) (h : Lvl p m) : Lvl p n := by
  induction h with
  | atom h => exact .atom (Nat.lt_of_lt_of_le h hmn)
  | app1 h => exact .app1 (Nat.le_trans h hmn)
  | app2 h => exact .app2 (Nat.le_trans h hmn)
  | neg _ ih => exact .neg (ih hmn)
  | or _ _ ih1 ih2 => exact .or (ih1 hmn) (ih2 hmn)
  | all h _ ih => exact .all (Nat.lt_of_lt_of_le h hmn) fun y => ih y hmn
/-- The same, a real variable being counted as an argument. -/
theorem LvlArg.mono {p : QF V} {m n : Nat} (hmn : m ≤ n) (h : LvlArg p m) : LvlArg p n := by
  induction h with
  | atom h => exact .atom (Nat.lt_of_lt_of_le h hmn)
  | app1 h => exact .app1 (Nat.lt_of_lt_of_le h hmn)
  | app2 h => exact .app2 (Nat.lt_of_lt_of_le h hmn)
  | neg _ ih => exact .neg (ih hmn)
  | or _ _ ih1 ih2 => exact .or (ih1 hmn) (ih2 hmn)
  | all h _ ih => exact .all (Nat.lt_of_lt_of_le h hmn) fun y => ih y hmn

/-- A formula of order at most n goes to one of order at most n + m, m the order of a, if the formulas put for the
    letters are of order at most m + 1; a real variable being counted at its own order. -/
theorem Lvl.raise (hA : ∀ P xs, Lvl (A P xs) (a.ord + 1)) {p : QF (Raised V a)} {n : Nat} (h : Lvl p n) :
    Lvl (p.raise a A) (n + a.ord) := by
  induction h with
  | atom h => exact (hA _ _).mono (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add_right h _))
  | app1 h => exact .app1 (Nat.le_trans (Nat.le_of_eq (Ty.ord_raise a (.fn1 _ _))) (Nat.add_le_add_right h _))
  | app2 h => exact .app2 (Nat.le_trans (Nat.le_of_eq (Ty.ord_raise a (.fn2 _ _ _))) (Nat.add_le_add_right h _))
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | @all τ n φ h _ ih => exact .all (Nat.lt_of_le_of_lt (Nat.le_of_eq (Ty.ord_raise a τ)) (Nat.add_lt_add_right h _)) ih
/-- The same, a real variable being counted as an argument. -/
theorem LvlArg.raise (hA : ∀ P xs, LvlArg (A P xs) (a.ord + 1)) {p : QF (Raised V a)} {n : Nat} (h : LvlArg p n) :
    LvlArg (p.raise a A) (n + a.ord) := by
  induction h with
  | atom h => exact (hA _ _).mono (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add_right h _))
  | app1 h => exact .app1 (Nat.lt_of_le_of_lt (Nat.le_of_eq (Ty.ord_raise a (.fn1 _ _))) (Nat.add_lt_add_right h _))
  | app2 h => exact .app2 (Nat.lt_of_le_of_lt (Nat.le_of_eq (Ty.ord_raise a (.fn2 _ _ _))) (Nat.add_lt_add_right h _))
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | @all τ n φ h _ ih => exact .all (Nat.lt_of_le_of_lt (Nat.le_of_eq (Ty.ord_raise a τ)) (Nat.add_lt_add_right h _)) ih
/-- A matrix goes to a matrix, if the formulas put for the letters are matrices. -/
theorem IsMatrix.raise (hA : ∀ P xs, IsMatrix (A P xs)) {p : QF (Raised V a)} (h : IsMatrix p) :
    IsMatrix (p.raise a A) := by
  induction h with
  | atom => exact hA _ _
  | app1 => exact .app1
  | app2 => exact .app2
  | neg _ ih => exact .neg ih
  | or _ _ ih1 ih2 => exact .or ih1 ih2

/-- The condition on the formulas put for the letters, in the style (P, R): order at most m + 1 in the count R, m the
    order of a (a letter with individuals as arguments counts as of order 1), and matrices if P reads "predicative" as
    p. 172 does. -/
structure LettersFit (P : PredReading) (R : RealReading) (a : Ty) (A : String → List (V a) → QF V) : Prop where
  /-- the order -/
  order : ∀ Q xs, R.check (A Q xs) (a.ord + 1)
  /-- the form -/
  matrix : P = .matrix → ∀ Q xs, IsMatrix (A Q xs)

/-- `Lvl.raise` and `LvlArg.raise` together. -/
theorem RealReading.raise (R : RealReading) (hA : ∀ Q xs, R.check (A Q xs) (a.ord + 1)) {p : QF (Raised V a)}
    {n : Nat} (h : R.check p n) : R.check (p.raise a A) (n + a.ord) := by
  cases R
  · exact Lvl.raise hA h
  · exact LvlArg.raise hA h

/-- What a style admits to comprehension it still admits when raised, in one variable -/
theorem adm1_raise {P : PredReading} {R : RealReading} (hA : LettersFit P R a A) {b : Ty} {k : Nat}
    {ψ : Raised V a b → QF (Raised V a)} (h : (Style.of P R).adm1 k ψ) :
    (Style.of P R).adm1 (a := a.raise b) k fun x => (ψ x).raise a A := by
  have o : (Ty.fn1 (a.raise b) k).ord = (Ty.fn1 b k).ord + a.ord := Ty.ord_raise a (.fn1 b k)
  cases P
  · exact fun x => ⟨o ▸ R.raise hA.order (h x).1, fun e => ((h x).2 e).raise (hA.matrix rfl)⟩
  · exact fun x => o ▸ R.raise hA.order (h x)
/-- and in two. -/
theorem adm2_raise {P : PredReading} {R : RealReading} (hA : LettersFit P R a A) {b c : Ty} {k : Nat}
    {ψ : Raised V a b → Raised V a c → QF (Raised V a)} (h : (Style.of P R).adm2 k ψ) :
    (Style.of P R).adm2 (a := a.raise b) (b := a.raise c) k fun x y => (ψ x y).raise a A := by
  have o : (Ty.fn2 (a.raise b) (a.raise c) k).ord = (Ty.fn2 b c k).ord + a.ord := Ty.ord_raise a (.fn2 b c k)
  cases P
  · exact fun x y => ⟨o ▸ R.raise hA.order (h x y).1, fun e => ((h x y).2 e).raise (hA.matrix rfl)⟩
  · exact fun x y => o ▸ R.raise hA.order (h x y)

/-- **p. 172, in each style.** From a system in the style (P, R) to the same system at the raised types, with or without
    comprehension and with or without ✱12·1 and ✱12·11, if the formulas put for the letters satisfy `LettersFit`. -/
theorem QThm.raise_styles {c r : Bool} {P : PredReading} {R : RealReading} (hA : LettersFit P R a A)
    {p : QF (Raised V a)} (h : QThm ⟨c, r, Style.of P R⟩ p) : QThm ⟨c, r, Style.of P R⟩ (p.raise a A) :=
  h.raise_of ⟨fun _ hc h => .compr1 (V := V) (S := ⟨c, r, Style.of P R⟩) hc _ (adm1_raise hA h),
    fun _ hc h => .compr2 (V := V) (S := ⟨c, r, Style.of P R⟩) hc _ (adm2_raise hA h),
    fun _ hr => .red1 (V := V) (S := ⟨c, r, Style.of P R⟩) hr _,
    fun _ hr => .red2 (V := V) (S := ⟨c, r, Style.of P R⟩) hr _⟩

/-! ## The letters as PM describes them -/

-- without the injectivity lemma of the constructor, which Lean would prove by propext and which nothing here uses
set_option genInjectivity false in
/-- For each predicate letter a predicative function of one thing of type a and one of two. -/
structure RaisedLetters (V : Ty → Type) (a : Ty) where
  /-- for a letter with one argument -/
  one : String → V (.pred1 a)
  /-- for a letter with two arguments -/
  two : String → V (.pred2 a a)
/-- PM's case: "in place of our function of order n we take a function of order n + m". A letter with one or two
    individuals as arguments, a first-order function, becomes a function of the order m + 1 of as many things of type
    a. A letter without arguments, a proposition, stays. A letter with three or more arguments has no function type here
    to go to (`Ty` has functions of one and of two arguments), and its arguments are dropped. -/
def RaisedLetters.put (L : RaisedLetters V a) : String → List (V a) → QF V
  | P, [] => .atom P []
  | P, [x] => .app1 (L.one P) x
  | P, [x, y] => .app2 (L.two P) x y
  | P, _ :: _ :: _ :: _ => .atom P []
/-- In the two styles that count a real variable at its own order (p. 55), PM's case meets the condition of
    `QThm.raise_styles`. -/
theorem RaisedLetters.fit (L : RaisedLetters V a) (P : PredReading) : LettersFit P .ownOrder a L.put :=
  ⟨fun _ xs => match xs with
    | [] => .atom (Nat.succ_pos _)
    | [_] => .app1 (Nat.le_refl _)
    | [_, _] => .app2 (Nat.add_le_add_right (max_le' (Nat.le_refl _) (Nat.le_refl _)) 1)
    | _ :: _ :: _ :: _ => .atom (Nat.succ_pos _),
   fun _ _ xs => match xs with
    | [] => .atom | [_] => .app1 | [_, _] => .app2 | _ :: _ :: _ :: _ => .atom⟩

/-- The function variable ψ in the place of each letter with two arguments; other letters stay, without their
    arguments. -/
def letterTwo (ψ : V (.pred2 a a)) : String → List (V a) → QF V
  | P, [] => .atom P []
  | P, [_] => .atom P []
  | _, [x, y] => .app2 ψ x y
  | P, _ :: _ :: _ :: _ => .atom P []
/-- In the lowest-order style that counts a real variable as an argument (p. 54), with comprehension and without ✱12·1
    and ✱12·11, putting a function variable for a letter does not always lead from a theorem to a theorem. The failure
    is in the letters and not in the types: here individuals stay individuals. (∃f) : (y) . ψ(x, y) . ≡ₓ . f!x, with ψ
    a letter, is a theorem by comprehension at every family of variables; with ψ a function variable it is not one at
    every family (`not_qthm_p54_lowestOrder_asArgument`). There ψ!(x, y) counts as of the second order. -/
theorem not_raise_lowestOrder_asArgument :
    ¬ ∀ (V : Ty → Type) (ψ : V (.pred2 .ind .ind)) (p : QF (Raised V .ind)),
      QThm ⟨true, false, Style.of .lowestOrder .asArgument⟩ p →
      QThm ⟨true, false, Style.of .lowestOrder .asArgument⟩ (p.raise .ind (letterTwo ψ)) := fun h =>
  not_qthm_p54_lowestOrder_asArgument true fun V ψ => h V ψ
    (ex (τ := .pred1 .ind) fun f => fiff (fun x => .all (τ := .ind) fun y => .atom "ψ" [x, y]) fun x => .app1 f x)
    (.compr1 (k := 0) rfl (fun x => .all (τ := .ind) fun y => .atom "ψ" [x, y]) fun _ =>
      .all (by decide) fun _ => .atom (by decide))

end PM

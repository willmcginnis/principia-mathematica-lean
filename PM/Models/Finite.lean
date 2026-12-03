import PM.Quant
/-!
  The finite coded model (docs/TYPES_DESIGN.md, decision 11; the maintainer's decision on Q5, 2026-10-11): a
  structure in which every type has finitely many values, function values are truth tables, and every
  quantifier is computed by enumeration. So `consistent` and the counter-models use no axioms, for
  every system `S` (every combination of rules and every style), since `qsound` holds for all of them.

  Values are coded by shapes `Sh`: the empty type, the unit type, the Booleans, and pairs. A truth
  table of a function from a shape `A` to a shape `R` is again a shape, `A.pow R` (a pair for a
  Boolean argument, nested tables for a pair of arguments), with `ap` (look up) and `lam` (tabulate)
  and `ap (lam g) x = g x`. The values of `fn1 a k` are the tables of functions from the values of `a`
  to the Booleans, for every k: like the collapse model, this model forgets orders. The last section
  builds a structure without abstraction that sees orders (`ordStruct`), a model of the systems without
  comprehension and ✱12·1.

  The general model, for any domain, is the classical collapse model (PM/Models/Collapse.lean).
-/
namespace PM

/-- Shapes of finite sets of values. -/
inductive Sh where
  | empty | unit | bool
  | prod : Sh → Sh → Sh

/-- The values of a shape. -/
def Sh.T : Sh → Type
  | .empty => Empty
  | .unit => Unit
  | .bool => Bool
  | .prod A B => A.T × B.T

/-- `A.pow R`: the shape of the truth tables of functions from `A` to `R`. -/
def Sh.pow : Sh → Sh → Sh
  | .empty, _ => .unit
  | .unit, R => R
  | .bool, R => .prod R R
  | .prod A B, R => Sh.pow A (Sh.pow B R)

/-- Look up the value of a table at an argument. -/
def Sh.ap : (A R : Sh) → (A.pow R).T → A.T → R.T
  | .empty, _, _, x => nomatch x
  | .unit, _, f, _ => f
  | .bool, _, f, b => Bool.casesOn (motive := fun _ => _) b f.1 f.2
  | .prod A B, R, f, x => Sh.ap B R (Sh.ap A (B.pow R) f x.1) x.2

/-- Tabulate a function. -/
def Sh.lam : (A R : Sh) → (A.T → R.T) → (A.pow R).T
  | .empty, _, _ => ()
  | .unit, _, g => g ()
  | .bool, _, g => (g false, g true)
  | .prod A B, R, g => Sh.lam A (B.pow R) fun a => Sh.lam B R fun b => g (a, b)

theorem Sh.ap_lam : (A R : Sh) → (g : A.T → R.T) → (x : A.T) → Sh.ap A R (Sh.lam A R g) x = g x
  | .empty, _, _, x => nomatch x
  | .unit, _, _, () => rfl
  | .bool, _, _, false => rfl
  | .bool, _, _, true => rfl
  | .prod A B, R, g, (a, b) => by
    show Sh.ap B R (Sh.ap A (B.pow R) (Sh.lam A (B.pow R) fun a => Sh.lam B R fun b => g (a, b)) a) b = g (a, b)
    rw [Sh.ap_lam A (B.pow R)]
    exact Sh.ap_lam B R _ b

/-- The universal quantifier over a shape, by enumeration. -/
def Sh.all : (A : Sh) → (A.T → Bool) → Bool
  | .empty, _ => true
  | .unit, g => g ()
  | .bool, g => g false && g true
  | .prod A B, g => Sh.all A fun a => Sh.all B fun b => g (a, b)

private theorem and_true_iff' : {a b : Bool} → ((a && b) = true ↔ a = true ∧ b = true)
  | true, true => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | true, false => ⟨fun h => (nomatch h), fun h => (nomatch h.2)⟩
  | false, _ => ⟨fun h => (nomatch h), fun h => (nomatch h.1)⟩

theorem Sh.all_spec : (A : Sh) → (g : A.T → Bool) → (Sh.all A g = true ↔ ∀ x, g x = true)
  | .empty, _ => ⟨fun _ x => (nomatch x), fun _ => rfl⟩
  | .unit, _ => ⟨fun h x => (match x with | () => h), fun h => h ()⟩
  | .bool, _ => ⟨fun h x => match x, and_true_iff'.mp h with
                  | false, ⟨h0, _⟩ => h0
                  | true, ⟨_, h1⟩ => h1,
                 fun h => and_true_iff'.mpr ⟨h false, h true⟩⟩
  | .prod A B, _ =>
    ⟨fun h x => match x with
      | (a, b) => (Sh.all_spec B _).mp ((Sh.all_spec A _).mp h a) b,
     fun h => (Sh.all_spec A _).mpr fun a => (Sh.all_spec B _).mpr fun b => h (a, b)⟩

/-- The shape of the values of a type, given the shape `D` of the individuals. -/
def Ty.sh (D : Sh) : Ty → Sh
  | .ind => D
  | .fn1 a _ => (a.sh D).pow .bool
  | .fn2 a b _ => (a.sh D).pow ((b.sh D).pow .bool)

/-- The finite coded structure with individuals of shape `D`. -/
def finModel (D : Sh) (R : String → List D.T → Bool) : QModel where
  den τ := (τ.sh D).T
  R := R
  ap1 := fun {a _} f x => Sh.ap (a.sh D) .bool f x
  ap2 := fun {a b _} f x y => Sh.ap (b.sh D) .bool (Sh.ap (a.sh D) ((b.sh D).pow .bool) f x) y
  lam1 := fun {a _} g => Sh.lam (a.sh D) .bool g
  lam2 := fun {a b _} g => Sh.lam (a.sh D) ((b.sh D).pow .bool) fun x => Sh.lam (b.sh D) .bool (g x)
  ap_lam1 := fun {a _} g x => Sh.ap_lam (a.sh D) .bool g x
  ap_lam2 := fun {a b _} g x y => by
    show Sh.ap (b.sh D) .bool (Sh.ap (a.sh D) ((b.sh D).pow .bool)
      (Sh.lam (a.sh D) ((b.sh D).pow .bool) fun x => Sh.lam (b.sh D) .bool (g x)) x) y = g x y
    rw [Sh.ap_lam (a.sh D)]
    exact Sh.ap_lam (b.sh D) .bool (g x) y
  A τ := Sh.all (τ.sh D)
  hA τ := Sh.all_spec (τ.sh D)

/-- Two individuals, `false` and `true`; every letter is true of its first argument, so "φ" holds of
    `true` only. -/
def twoModel : QModel := finModel .bool fun _ xs => xs.headD false

/-- The structure with no individuals (functions of individuals still exist: the empty table). -/
def emptyModel : QModel := finModel .empty fun _ _ => false

/-- Consistency: the letter `p` is not a theorem, in any system `S` (every combination of the rules
    and every style). It is stated at the variables of a structure (`twoModel.den`), not at an arbitrary
    family `V`: `QThm` at an arbitrary `V` can be degenerate (an empty or one-element type of functions
    makes ✱10·11 too strong, and ✱12·1 or comprehension then contradicts it; PM/Trap.lean), so a
    consistency claim must name a structure's own variables. Uses no axioms. -/
theorem consistent (S : Sys twoModel.den) : ¬ QThm S (.atom "p" []) :=
  not_qthm_of_countermodel twoModel rfl

/-- Consistency of the theorems that hold for every family of variables (which is how every PM
    theorem in this project is stated): `p` is not one of them, for a system given at every family. -/
theorem consistent_all (S : (V : Ty → Type) → Sys V) : ¬ ∀ V : Ty → Type, QThm (S V) (.atom "p" []) :=
  fun h => consistent (S _) (h _)

/-- PM p. 137: "⊢ : φy . ⊃ . (x) . φx … means 'However y may be chosen, φy implies (x).φx,' which is in
    general false." It is not a theorem: `twoModel` falsifies it. This is why ✱9·13 / ✱10·11 is a rule
    of inference and not an implication. -/
theorem not_qthm_phiy_imp_all {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (φ : V .ind → QF V) (y : V .ind), QThm (S V) (QF.imp (φ y) (.all φ)) :=
  fun h => not_qthm_of_countermodel twoModel
    (p := QF.imp (.atom "φ" [true]) (.all fun x => .atom "φ" [x])) rfl
    (h twoModel.den (fun x => .atom "φ" [x]) true)

/-- ✱10·25 cannot be reversed: `(∃x).φx ⊃ (x).φx` is not a theorem. -/
theorem not_qthm_ex_imp_all {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (φ : V .ind → QF V), QThm (S V) (QF.imp (QF.ex φ) (.all φ)) :=
  fun h => not_qthm_of_countermodel twoModel
    (p := QF.imp (QF.ex fun x => .atom "φ" [x]) (.all fun x => .atom "φ" [x])) rfl
    (h twoModel.den (fun x => .atom "φ" [x]))

/-- ✱10·25 `(x) . φx . ⊃ . (∃x) . φx` needs an individual: it is false in `emptyModel`. So the Lean
    statement of ✱10·25 (PM/Star10.lean) takes the real variable y that PM's proof uses. -/
theorem not_qthm_all_imp_ex_empty {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (φ : V .ind → QF V), QThm (S V) (QF.imp (.all φ) (QF.ex φ)) :=
  fun h => not_qthm_of_countermodel emptyModel
    (p := QF.imp (.all fun x => .atom "φ" [x]) (QF.ex fun x => .atom "φ" [x])) rfl
    (h emptyModel.den (fun x => .atom "φ" [x]))

/-! ## A structure in which formally equivalent functions can differ

  In `finModel` a function value is its truth table, so formally equivalent functions are the same value
  and identical by ✱13·01. PM does not assume this: "two functions may well be formally equivalent
  without being identical" (Introduction, Chapter III, p. 87). In `tagFinModel` a value of a function
  type is a truth table with a tag (a Boolean) beside it. Application reads the table only, and
  abstraction (`lam1`, `lam2`) gives the tag `false`. Two values with the same table and different tags
  are formally equivalent, and a predicative function of functions can tell them apart, so they are not
  identical. Like `finModel`, it forgets orders. As a `QModel`, it validates every system at its own
  variables (`qsound`). -/

/-- The shape of the values of a type in `tagFinModel`: as `Ty.sh`, with a tag beside each table. -/
def Ty.shTag (D : Sh) : Ty → Sh
  | .ind => D
  | .fn1 a _ => .prod ((a.shTag D).pow .bool) .bool
  | .fn2 a b _ => .prod ((a.shTag D).pow ((b.shTag D).pow .bool)) .bool

/-- The finite structure with individuals of shape `D` in which each function value carries a tag. -/
def tagFinModel (D : Sh) (R : String → List D.T → Bool) : QModel where
  den τ := (τ.shTag D).T
  R := R
  ap1 := fun {a _} f x => Sh.ap (a.shTag D) .bool f.1 x
  ap2 := fun {a b _} f x y => Sh.ap (b.shTag D) .bool (Sh.ap (a.shTag D) ((b.shTag D).pow .bool) f.1 x) y
  lam1 := fun {a _} g => (Sh.lam (a.shTag D) .bool g, false)
  lam2 := fun {a b _} g =>
    (Sh.lam (a.shTag D) ((b.shTag D).pow .bool) fun x => Sh.lam (b.shTag D) .bool (g x), false)
  ap_lam1 := fun {a _} g x => Sh.ap_lam (a.shTag D) .bool g x
  ap_lam2 := fun {a b _} g x y => by
    show Sh.ap (b.shTag D) .bool (Sh.ap (a.shTag D) ((b.shTag D).pow .bool)
      (Sh.lam (a.shTag D) ((b.shTag D).pow .bool) fun x => Sh.lam (b.shTag D) .bool (g x)) x) y = g x y
    rw [Sh.ap_lam (a.shTag D)]
    exact Sh.ap_lam (b.shTag D) .bool (g x) y
  A τ := Sh.all (τ.shTag D)
  hA τ := Sh.all_spec (τ.shTag D)

/-- One individual, of which every letter is true; each function value has a tag. -/
def tagModel : QModel := tagFinModel .unit fun _ _ => true

/-- PM Vol. I, p. 155, after ✱10·5 `⊢ :. (∃x) . φx . ψx . ⊃ : (∃x) . φx : (∃x) . ψx`: "The converse of
    the above proposition is false." The converse, `(∃x) . φx : (∃x) . ψx : ⊃ . (∃x) . φx . ψx`, is not
    a theorem of ✱10's method, in any system `S` (with or without ✱12·1, ✱12·11 and comprehension, in
    every style): in `twoModel`, with φx the letter φ (true of `true` only) and ψx its negation, φ holds
    of `true` and ψ of `false`, but no individual satisfies both. -/
theorem not_qthm_converse_10_5 {S : (V : Ty → Type) → Sys V} :
    ¬ ∀ (V : Ty → Type) (φ ψ : V .ind → QF V),
      QThm (S V) (QF.imp (QF.and (QF.ex φ) (QF.ex ψ)) (QF.ex fun x => QF.and (φ x) (ψ x))) :=
  fun h => not_qthm_of_countermodel twoModel
    (p := QF.imp (QF.and (QF.ex fun x => .atom "φ" [x]) (QF.ex fun x => .neg (.atom "φ" [x])))
      (QF.ex fun x => QF.and (.atom "φ" [x]) (.neg (.atom "φ" [x])))) rfl
    (h twoModel.den (fun x => .atom "φ" [x]) fun x => .neg (.atom "φ" [x]))

/-- PM Vol. I, Introduction, Chapter I, p. 10: "Again "p ⊃ q . ⊃ . q ⊃ r : ⊃ . p ⊃ r" will mean "if 'p
    implies q' implies 'q implies r,' then p implies r." This is in general untrue." The formula has the
    letters and signs of ✱2·06 (Syll, p. 104), which PM asserts on the same page, with the dots placed
    otherwise. It is not a theorem of ✱1–✱5 (`Thm`: ✱1·1–✱1·6), read in the two-valued interpretation
    of p. 120: p true, q false, r false make it false. The valuation is evaluated in `twoModel`
    through `liftThm` (p an elementary proposition true there, q and r one false there), so the proof
    uses no axiom. -/
theorem not_thm_syll_regrouped :
    ¬ Thm (F.imp (F.imp (F.imp (.var "p") (.var "q")) (F.imp (.var "q") (.var "r")))
      (F.imp (.var "p") (.var "r"))) :=
  fun h => not_qthm_of_countermodel twoModel (S := ⟨false, false, ⟨fun _ _ => False, fun _ _ => False⟩⟩)
    rfl (liftThm h fun s => .atom "φ" [s == "p"])

/-! ## A structure that sees orders, for the systems without comprehension or ✱12·1

  A `QModel` has, at every type of functions and whatever its order, a value for every Boolean function
  of the arguments (`lam1`, `lam2`), so comprehension and ✱12·1 hold in it, and it cannot show what they
  add. A `QStruct` has no abstraction: each type has a set of values, with application and a quantifier.
  The rules of ✱1–✱11 hold in every one (`qsound_base`), so it is a model of every system without
  comprehension and without ✱12·1 (`Sys.base`, in every style). In `ordStruct` the predicative functions
  of individuals are the two constant functions, and its second-order functions of individuals are all
  four Boolean functions: it sees orders.

  For each of the four project styles, a `QStruct` in which no predicative function of individuals has the
  truth table of some Boolean function of individuals is not a model of the system with comprehension and
  without ✱12·1 at its own variables (`not_predicativeSound_of_omits`, PM/Models/OwnVariables.lean, which
  also shows that `ordStruct` is one such structure): a formula with a hole may be a Lean function that
  tells individuals apart, each of whose values is p ∨ ∼p or its negation (docs/SEMANTICS.md, exotic
  terms), and each of the four styles admits it at a predicative type. -/

-- No injectivity lemmas are generated for `QStruct`: none is used, and Lean's would use `propext`.
set_option genInjectivity false in
/-- A structure without abstraction: values, application and a quantifier at each type, as in
    `QModel` but with no `lam1`, `lam2`. -/
structure QStruct where
  den  : Ty → Type
  R    : String → List (den .ind) → Bool
  ap1  : {a : Ty} → {k : Nat} → den (.fn1 a k) → den a → Bool
  ap2  : {a b : Ty} → {k : Nat} → den (.fn2 a b k) → den a → den b → Bool
  A    : (τ : Ty) → (den τ → Bool) → Bool
  hA   : ∀ τ f, A τ f = true ↔ ∀ d, f d = true

/-- Truth value of a formula in a `QStruct`, as `QF.eval` in a `QModel`. -/
def QF.evalS (M : QStruct) : QF M.den → Bool
  | .atom P xs    => M.R P xs
  | .app1 f x     => M.ap1 f x
  | .app2 f x y   => M.ap2 f x y
  | .neg p        => !(QF.evalS M p)
  | .or p q       => QF.evalS M p || QF.evalS M q
  | @QF.all _ τ φ => M.A τ (fun d => QF.evalS M (φ d))

/-- Soundness of ✱1–✱11 in every `QStruct`, at its own variables, for every system without
    comprehension and without ✱12·1, ✱12·11 (the cases of `qsound` that need no abstraction). -/
theorem qsound_base (M : QStruct) {S : Sys M.den} (hc : S.compr = false) (hr : S.red = false)
    {p : QF M.den} (h : QThm S p) : p.evalS M = true := by
  induction h with
  | @mp p q _ _ ih1 ih2 =>
    have h2 : (!(p.evalS M) || q.evalS M) = true := ih2
    rw [ih1] at h2; exact h2
  | taut p =>
    show (!(p.evalS M || p.evalS M) || p.evalS M) = true
    cases p.evalS M <;> rfl
  | add p q =>
    show (!(q.evalS M) || (p.evalS M || q.evalS M)) = true
    cases p.evalS M <;> cases q.evalS M <;> rfl
  | perm p q =>
    show (!(p.evalS M || q.evalS M) || (q.evalS M || p.evalS M)) = true
    cases p.evalS M <;> cases q.evalS M <;> rfl
  | assoc p q r =>
    show (!(p.evalS M || (q.evalS M || r.evalS M)) || (q.evalS M || (p.evalS M || r.evalS M))) = true
    cases p.evalS M <;> cases q.evalS M <;> cases r.evalS M <;> rfl
  | sum p q r =>
    show (!(!(q.evalS M) || r.evalS M) || (!(p.evalS M || q.evalS M) || (p.evalS M || r.evalS M))) = true
    cases p.evalS M <;> cases q.evalS M <;> cases r.evalS M <;> rfl
  | @inst τ φ y =>
    show (!(M.A τ fun d => (φ d).evalS M) || (φ y).evalS M) = true
    cases hA : M.A τ (fun d => (φ d).evalS M) with
    | false => rfl
    | true => rw [(M.hA _ _).mp hA y]; rfl
  | gen _ ih => exact (M.hA _ _).mpr ih
  | @distrib τ p φ =>
    show (!(M.A τ fun d => p.evalS M || (φ d).evalS M) || (p.evalS M || M.A τ fun d => (φ d).evalS M)) = true
    cases p.evalS M with
    | true =>
      show (!(M.A τ fun d => true || (φ d).evalS M) || true) = true
      cases M.A τ (fun d => true || (φ d).evalS M) <;> rfl
    | false =>
      show (!(M.A τ fun d => (φ d).evalS M) || M.A τ fun d => (φ d).evalS M) = true
      cases M.A τ (fun d => (φ d).evalS M) <;> rfl
  | compr1 hS => rw [hc] at hS; cases hS
  | compr2 hS => rw [hc] at hS; cases hS
  | red1 hS => rw [hr] at hS; cases hS
  | red2 hS => rw [hr] at hS; cases hS

/-- A formula false in some `QStruct` is not a theorem (at its variables) of a system without
    comprehension and without ✱12·1, ✱12·11. -/
theorem not_qthm_of_struct (M : QStruct) {S : Sys M.den} (hc : S.compr = false) (hr : S.red = false)
    {p : QF M.den} (hv : p.evalS M = false) : ¬ QThm S p :=
  fun h => by have := qsound_base M hc hr h; rw [hv] at this; cases this

/-- The shape of the values of a type in `ordStruct`: two individuals; a predicative function (k = 0)
    is a constant, coded by its value; a function of a higher order is a truth table, as in `Ty.sh`. -/
def Ty.shOrd : Ty → Sh
  | .ind => .bool
  | .fn1 _ 0 => .bool
  | .fn1 a (_ + 1) => a.shOrd.pow .bool
  | .fn2 _ _ 0 => .bool
  | .fn2 a b (_ + 1) => a.shOrd.pow (b.shOrd.pow .bool)

/-- Application in `ordStruct`, one argument. -/
def ordAp1 : {a : Ty} → {k : Nat} → (Ty.fn1 a k).shOrd.T → a.shOrd.T → Bool
  | _, 0, f, _ => f
  | a, _ + 1, f, x => Sh.ap a.shOrd .bool f x

/-- Application in `ordStruct`, two arguments. -/
def ordAp2 : {a b : Ty} → {k : Nat} → (Ty.fn2 a b k).shOrd.T → a.shOrd.T → b.shOrd.T → Bool
  | _, _, 0, f, _, _ => f
  | a, b, _ + 1, f, x, y => Sh.ap b.shOrd .bool (Sh.ap a.shOrd (b.shOrd.pow .bool) f x) y

/-- Two individuals, no true letter; the predicative functions are the constants, the functions of a
    higher order every truth table. -/
def ordStruct : QStruct where
  den τ := τ.shOrd.T
  R := fun _ _ => false
  ap1 := ordAp1
  ap2 := ordAp2
  A τ := Sh.all τ.shOrd
  hA τ := Sh.all_spec τ.shOrd

end PM

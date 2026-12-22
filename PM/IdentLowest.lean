import PM.Exotic
/-!
  Identity with comprehension and without ✱12·1 (claim B11 of docs/PM_CLAIMS.md): ✱13·101 and ✱13·12 for every
  function of an individual in `OfPred`: predicative functions are applied to individuals only, and the quantifiers
  may be over variables of any type.

  p. 177: "But for this axiom, two terms x and y might agree in respect of all predicative functions, but not
  in respect of all non-predicative functions." `OfPred ψ` says that ψ is built from elementary propositions
  and the propositions f!x, f!(x, z), f!(z, x), f!(x, x), f a variable for a predicative function of one or of
  two individuals, and from formulas in which x does not occur, by ∼, ∨ and quantifiers over variables of any
  type. Such a ψ may be of any order: x = z (✱13·01), as a function of x, is of order 2. In a system with
  comprehension, with or without ✱12·1, if x = y then ψx ≡ ψy (`ident_iff_ofPred`), at every variable family.
  Comprehension is used at the forms just named and their negations only; ∼, ∨ and the quantifiers are ✱4·11,
  ✱4·39 and ✱10·271.

  This extends Russell's argument for one quantifier over first-order functions: Introduction to the second
  edition (1925), Vol. I, pp. xxxvii–xxxviii. He takes the f of f!(φ!ẑ, x) to be a truth-function of values of φ, so
  that "As soon as φ is assigned, this is of the form ψ!x", and concludes "(φ) . φ!a ⊃ φ!x . ⊃ . (φ₂) . φ₂a ⊃ φ₂x
  without the need of any axiom of reducibility". The induction on `OfPred`, whose quantifiers may be nested and
  range over variables of any type, is this file's.

  `OfPred` is a predicate on functions of Lean and not a grammar of PM's formulas. It has no clause for x as an
  argument of a variable of another function type: not predicative, or taking a function besides x. For the first
  of these see `not_qthm_ident_nonpred_without_red` (PM/Star13.lean), without comprehension. Its clause `const`
  takes any function of Lean that is constant, however its value is written.

  The reading of orders is that of p. 55, "if f!(φ!ẑ, x) is φ!x, the assignment of a value to φ gives us a
  predicative function of x": a real function variable counts at its own order (PM/Pred/RealOwnOrder.lean), with
  either reading of "predicative". The other reading (p. 54, PM/Pred/RealAsArgument.lean), where there is an
  individual, refuses f!x and f!(x, z) at a predicative type, f real; nothing here is about it.

  - `ident_symm_compr`: x = y . ⊃ . y = x, half of ✱13·16, in such a system. PM's proof uses ✱13·101.
  - `rep_imp_of_rep2`: ⊢ : (∃f) : ψx . ≡ₓ,ᵧ . f!(x, y) : ⊃ : (∃g) : ψx . ≡ₓ . g!x, in any system in which, for
    a given individual z, it is a theorem for every f that f!(x, z) is equivalent to a predicative function of x.
    From it, `rep_of_rep2`, with the same hypothesis, for an instance of ✱12·11 that is a theorem, and
    `red1_of_red2_compr`: in either of the p. 55 systems with comprehension, given an individual, if every
    instance of ✱12·11 for functions of individuals is a theorem, so is every instance of ✱12·1 for them. The
    proof uses ✱10·11 and ✱10·23 at predicative functions of two individuals, which every `Sys` has.
    metamath/pm-ramified-compr.mm has not: with ✱12·11 added to it, ✱12·1 has no proof (docs/PM_RAMIFIED.md).

  Under PM's alternative axiom, "any combination or disjunction of predicates is equivalent to a single predicate"
  (p. 61), ✱12·1 for ψ is equivalent to the closure of ✱13·101 for ψ (`comb_red1_iff_ident`,
  PM/Reducibility/Combination.lean). So if the alternative is added to a system of `ident_iff_ofPred`, ✱12·1 holds
  for the functions of that theorem; `red1_of_generated`, in the same file, gives this directly.

  The statements with a hypothesis in place of comprehension (`ident_iff_of_reps`, `impIff_neg`, `impIff_or`,
  `impIff_all`, `ident_left_congr`, `rep_imp_of_rep2`, `rep_of_rep2`) use no rule beyond ✱1–✱11.
  scripts/pm_mm/ramified_compr.py writes four of them (`impIff_…` and `ident_left_congr`) in Metamath, where
  comprehension is stated for a finite syntax (docs/PM_RAMIFIED.md). Unlike `ident_imp_predicative_dec`
  (PM/Exotic.lean), nothing here compares variables, and no variable family is assumed to have decidable equality.
-/
namespace PM
open QF

variable {V : Ty → Type} {S : Sys V} {a : Ty}

/-- `⊢ : x = y . ⊃ . ψx ≡ ψy` (✱13·12) when ψ and ∼ψ are each equivalent to a predicative function: ✱13·101's
    steps at both (`ident_imp_of_rep`), joined by Comp, the second transposed (✱2·17), as in PM's proof of
    ✱13·12 (p. 178). -/
theorem ident_iff_of_reps (ψ : V a → QF V)
    (h1 : QThm S (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x))
    (h2 : QThm S (ex (τ := Ty.pred1 a) fun f => fiff (fun x => .neg (ψ x)) fun x => .app1 f x)) (x y : V a) :
    QThm S (imp (ident x y) (iff (ψ x) (ψ y))) :=
  qcomp (ident_imp_of_rep ψ h1 x y)
    (qsyl (ident_imp_of_rep (fun x => .neg (ψ x)) h2 x y) (QL.t2_17 (ψ y) (ψ x)))

/-- An equivalence under a hypothesis, carried through ∼ (✱4·11). -/
theorem impIff_neg {e p q : QF V} (h : QThm S (imp e (iff p q))) : QThm S (imp e (iff (.neg p) (.neg q))) :=
  qsyl h (qiffMp (QL.t4_11 p q))

/-- Two equivalences under a hypothesis, joined by ∨ (✱4·39). -/
theorem impIff_or {e p q r s : QF V} (h1 : QThm S (imp e (iff p q))) (h2 : QThm S (imp e (iff r s))) :
    QThm S (imp e (iff (.or p r) (.or q s))) :=
  qsyl (qcomp h1 h2) (QL.t4_39 p r q s)

/-- An equivalence under a hypothesis, for every value of a variable of any type, carried through its
    quantifier (✱10·11·21, ✱10·271). -/
theorem impIff_all {τ : Ty} {e : QF V} {φ ψ : V τ → QF V} (h : ∀ z, QThm S (imp e (iff (φ z) (ψ z)))) :
    QThm S (imp e (iff (.all φ) (.all ψ))) :=
  qsyl (q10_11_21 h) (q10_271 φ ψ)

/-- `x = y . ⊃ : x = z . ≡ . y = z`, ✱13·12 at a function of order 2 (for x an individual), when it holds at
    every predicative function. -/
theorem ident_left_congr {x y : V a}
    (h : ∀ φ : V (Ty.pred1 a), QThm S (imp (ident x y) (iff (.app1 φ x) (.app1 φ y)))) (z : V a) :
    QThm S (imp (ident x y) (iff (ident x z) (ident y z))) :=
  impIff_all fun φ => impIff_or (impIff_neg (h φ)) (qsyl (h φ) (QThm.mp (QL.t4_2 (.app1 φ z)) (QL.t2_02 _ _)))

/-- ψ is a function of an individual built from variables for predicative functions of individuals: from
    elementary propositions with x at some of their places (`none`), f!x, f!(x, z), f!(z, x), f!(x, x) and
    formulas without x, by ∼, ∨ and quantifiers over variables of any type. In the last clause each value of the
    bound variable gives a function that is so built. It is a predicate on functions of Lean: `const` takes
    every constant one, also one whose value contains variables of other types. -/
inductive OfPred : (V .ind → QF V) → Prop where
  | const (p : QF V) : OfPred fun _ => p
  | atom (P : String) (xs : List (Option (V .ind))) : OfPred fun x => .atom P (xs.map fun o => o.getD x)
  | app1 (f : V (Ty.pred1 .ind)) : OfPred fun x => .app1 f x
  | left (f : V (Ty.pred2 .ind .ind)) (z : V .ind) : OfPred fun x => .app2 f x z
  | right (f : V (Ty.pred2 .ind .ind)) (z : V .ind) : OfPred fun x => .app2 f z x
  | both (f : V (Ty.pred2 .ind .ind)) : OfPred fun x => .app2 f x x
  | neg {ψ : V .ind → QF V} : OfPred ψ → OfPred fun x => .neg (ψ x)
  | or {ψ χ : V .ind → QF V} : OfPred ψ → OfPred χ → OfPred fun x => .or (ψ x) (χ x)
  | all {τ : Ty} {φ : V .ind → V τ → QF V} : (∀ z, OfPred fun x => φ x z) → OfPred fun x => .all (φ x)

/-- A formula with a hole whose values are each a matrix of order 1 is admitted at `pred1 ind`, in each of the
    two styles in which a real function variable counts at its own order. -/
theorem adm1_of_matrix (P : PredReading) {ψ : V .ind → QF V} (h : ∀ x, Lvl (ψ x) 1 ∧ IsMatrix (ψ x)) :
    (Style.of P .ownOrder).adm1 0 ψ :=
  match P with
  | .matrix => fun x => ⟨(h x).1, fun _ => (h x).2⟩
  | .lowestOrder => fun x => (h x).1

/-- ✱13·12 for a matrix of order 1, by comprehension at it and at its negation. -/
theorem ident_iff_of_matrix (P : PredReading) (r : Bool) {ψ : V .ind → QF V}
    (h : ∀ x, Lvl (ψ x) 1 ∧ IsMatrix (ψ x)) (x y : V .ind) :
    QThm (V := V) ⟨true, r, Style.of P .ownOrder⟩ (imp (ident x y) (iff (ψ x) (ψ y))) :=
  ident_iff_of_reps ψ (.compr1 rfl ψ (adm1_of_matrix P h))
    (.compr1 rfl _ (adm1_of_matrix P fun x => ⟨.neg (h x).1, .neg (h x).2⟩)) x y

/-- `⊢ : x = y . ⊃ . ψx ≡ ψy` for every ψ in `OfPred`, whose predicative functions are applied to individuals
    only and whose quantifiers may be over variables of any type, in a system with comprehension, with or without
    ✱12·1, in the matrix style and in the lowest-order style with real function variables at their own order
    (p. 55), at every variable family. -/
theorem ident_iff_ofPred (P : PredReading) (r : Bool) {ψ : V .ind → QF V} (h : OfPred ψ) (x y : V .ind) :
    QThm (V := V) ⟨true, r, Style.of P .ownOrder⟩ (imp (ident x y) (iff (ψ x) (ψ y))) := by
  induction h with
  | const p => exact QThm.mp (QL.t4_2 p) (QL.t2_02 _ _)
  | atom t xs =>
    exact ident_iff_of_matrix P r (ψ := fun x => .atom t (xs.map fun o => o.getD x))
      (fun _ => ⟨.atom (by decide), .atom⟩) x y
  | app1 f =>
    exact ident_iff_of_matrix P r (ψ := fun x => .app1 f x)
      (fun _ => ⟨.app1 (by decide), .app1⟩) x y
  | left f z =>
    exact ident_iff_of_matrix P r (ψ := fun x => .app2 f x z)
      (fun _ => ⟨.app2 (by decide), .app2⟩) x y
  | right f z =>
    exact ident_iff_of_matrix P r (ψ := fun x => .app2 f z x)
      (fun _ => ⟨.app2 (by decide), .app2⟩) x y
  | both f =>
    exact ident_iff_of_matrix P r (ψ := fun x => .app2 f x x)
      (fun _ => ⟨.app2 (by decide), .app2⟩) x y
  | neg _ ih => exact impIff_neg ih
  | or _ _ ih1 ih2 => exact impIff_or ih1 ih2
  | all _ ih => exact impIff_all ih

/-- `⊢ : x = y . ⊃ . y = x` for individuals, half of ✱13·16, in the systems of `ident_iff_ofPred`: x = z, as a
    function of x, is built from variables for predicative functions of individuals. -/
theorem ident_symm_compr (P : PredReading) (r : Bool) (x y : V .ind) :
    QThm (V := V) ⟨true, r, Style.of P .ownOrder⟩ (imp (ident x y) (ident y x)) :=
  have h := ident_left_congr (fun φ => ident_iff_ofPred P r (.app1 φ) x y) x
  QThm.mp (q13_15 x) (QThm.mp (qsyl h (QL.t3_26 _ _)) (QL.t2_04 _ _ _))

/-- `⊢ : (∃f) : ψx . ≡ₓ,ᵧ . f!(x, y) : ⊃ : (∃g) : ψx . ≡ₓ . g!x`, given an individual z such that, for every f,
    it is a theorem that f!(x, z) is equivalent to a predicative function of x: ✱12·11 at the function ψx of x and
    y implies ✱12·1 at ψ. ✱10·11 and ✱10·23 are used at predicative functions of two individuals. -/
theorem rep_imp_of_rep2 (ψ : V .ind → QF V) (z : V .ind)
    (hc : ∀ f : V (Ty.pred2 .ind .ind),
      QThm S (ex (τ := Ty.pred1 .ind) fun g => fiff (fun x => .app2 f x z) fun x => .app1 g x)) :
    QThm S (imp (ex (τ := Ty.pred2 .ind .ind) fun f => .all fun x => .all fun y => iff (ψ x) (.app2 f x y))
      (ex (τ := Ty.pred1 .ind) fun g => fiff ψ fun x => .app1 g x)) :=
  let A : V (Ty.pred2 .ind .ind) → QF V := fun f => .all fun x => .all fun y => iff (ψ x) (.app2 f x y)
  let D : V (Ty.pred2 .ind .ind) → V (Ty.pred1 .ind) → QF V := fun f g =>
    fiff (fun x => .app2 f x z) fun x => .app1 g x
  let B : V (Ty.pred1 .ind) → QF V := fun g => fiff ψ fun x => .app1 g x
  have e : ∀ f g, QThm S (imp (A f) (imp (D f g) (B g))) := fun f g =>
    QThm.mp (q10_11_21 fun x =>
      have h1 : QThm S (imp (A f) (iff (ψ x) (.app2 f x z))) :=
        qsyl (q10_1 (fun x => .all fun y => iff (ψ x) (.app2 f x y)) x)
          (q10_1 (fun y => iff (ψ x) (.app2 f x y)) z)                          -- ✱10·1 twice
      have h2 : QThm S (imp (D f g) (iff (.app2 f x z) (.app1 g x))) :=
        q10_1 (fun x => iff (.app2 f x z) (.app1 g x)) x
      qsyl (QThm.mp (qandI h1 h2) (QL.t3_47 _ _ _ _))
        (QL.t4_22 (ψ x) (.app2 f x z) (.app1 g x))) (QL.t3_3 _ _ _)            -- ✱4·22, Exp
  have k : ∀ f, QThm S (imp (A f) (ex B)) := fun f =>
    QThm.mp (hc f) (QThm.mp (qsyl (q10_11_21 (e f)) (q10_28 (D f) B)) (QL.t2_04 _ _ _))  -- ✱10·28, Comm
  QThm.mp (q10_11 k) (qiffMp (q10_23 A (ex B)))                                 -- ✱10·23

/-- `rep_imp_of_rep2`, detached, under the same hypothesis on f!(x, z) and with z given: if some predicative
    function of two individuals has the values ψx at (x, y) for every y, some predicative function of x has the
    values ψx. -/
theorem rep_of_rep2 (ψ : V .ind → QF V) (z : V .ind)
    (h : QThm S (ex (τ := Ty.pred2 .ind .ind) fun f => .all fun x => .all fun y => iff (ψ x) (.app2 f x y)))
    (hc : ∀ f : V (Ty.pred2 .ind .ind),
      QThm S (ex (τ := Ty.pred1 .ind) fun g => fiff (fun x => .app2 f x z) fun x => .app1 g x)) :
    QThm S (ex (τ := Ty.pred1 .ind) fun g => fiff ψ fun x => .app1 g x) :=
  QThm.mp h (rep_imp_of_rep2 ψ z hc)

/-- In the systems of `ident_iff_ofPred`, with an individual z: if every instance of ✱12·11 for functions of
    individuals is a theorem, so is every instance of ✱12·1 for them, `rep_imp_of_rep2` with its hypothesis by
    comprehension at f!(x, z). That the instances of ✱12·11 are theorems is a hypothesis, because no `Sys` has
    ✱12·11 as a rule without ✱12·1; r = false is the case of interest. -/
theorem red1_of_red2_compr (P : PredReading) (r : Bool) (z : V .ind)
    (h : ∀ φ : V .ind → V .ind → QF V, QThm (V := V) ⟨true, r, Style.of P .ownOrder⟩
      (ex (τ := Ty.pred2 .ind .ind) fun f => .all fun x => .all fun y => iff (φ x y) (.app2 f x y)))
    (ψ : V .ind → QF V) :
    QThm (V := V) ⟨true, r, Style.of P .ownOrder⟩ (ex (τ := Ty.pred1 .ind) fun g => fiff ψ fun x => .app1 g x) :=
  rep_of_rep2 ψ z (h fun x _ => ψ x) fun f =>
    .compr1 rfl (fun x => .app2 f x z) (adm1_of_matrix P fun _ => ⟨.app2 (by decide), .app2⟩)

end PM

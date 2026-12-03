import PM.Models.Graded
/-!
  In the system with comprehension and without ✱12·1 and ✱12·11, the four styles of predicativity do
  not prove the same formulas at every variable family (test S2 of docs/TYPES_DESIGN.md). With ✱12·1
  they do (`styles_equiv`, PM/StylesEquiv.lean). Without comprehension the style is never consulted
  (`QThm.compr1`, `QThm.compr2` are its only uses).

  Three schemas tell them apart, each uniform in the variable family and, where it has one, in its
  function variable:
  - `p54 ψ`, ✱12·1 for (y) . ψ!(x, y), with ψ a real variable for a predicative relation of individuals
    (p. 54's first-order function (y) . ψ(x, y), with a variable for its matrix):
    (∃f) : (y) . ψ!(x, y) . ≡ₓ . f!x. It is a theorem of the system with comprehension of the
    lowest-order style with the p. 55 reading, by comprehension at (y) . ψ!(x, y) (`p54_lowestOrder_compr`).
    When `V .ind` is inhabited, the other three styles refuse that body at `pred1 ind` (the lowest-order
    style with the p. 54 reading because it counts ψ as an argument, so that the body is of order 2
    there). The schema `p54 ψ` is not a theorem of their systems without ✱12·1, ✱12·11
    (`not_qthm_p54_matrix`, `not_qthm_p54_lowestOrder_asArgument`; the structure of
    PM/Models/Graded.lean whose functions of order 1 take clopen values). This is about the variable form
    only; about p. 54's example with an atomic matrix, as the golden tests of PM/Orders.lean and
    PM/Pred/Styles.lean write it, this file proves nothing.
  - p. 171 (1)'s existential, `p171`: (∃f) : (x) . φ!x . ≡_φ . f!(φ!ẑ), with f predicative. It is a
    theorem of the system with comprehension of each lowest-order style, by comprehension at (x) . φ!x
    (`p171_lowestOrder_compr`). It is not a theorem of the systems without ✱12·1, ✱12·11 of the matrix
    style with the p. 54 reading (`not_qthm_p171_matrix_asArgument`; the structure whose predicative
    types of order at most 2 take clopen values).
  - `red2Idle g`, ✱12·11 for the relation (x, φ) ↦ g x of an individual and a first-order function, with
    g a second-order function variable of individuals: (∃F) : g x . ≡_{x, φ} . F!(x, φ!ẑ), with F
    predicative. It is a theorem of the system with comprehension of each p. 55 style, by comprehension at
    g x, which those styles admit at the predicative type `pred2 ind (pred1 ind)`: that type has order 2,
    and g, of order 2, counts at its own order (`red2Idle_ownOrder`). It is not a theorem of the systems
    without ✱12·1, ✱12·11 of the two p. 54 styles (`not_qthm_red2Idle_asArgument`; the structure whose
    predicative types of order at most 2 take crisp values).
  So no two of the four styles prove the same formulas at every variable family (`styles_not_equiv`):
  for any two, it is not the case that they prove the same formulas at every family. That is not a claim
  about each family: at the one-element family `U` every formula is a theorem of each
  (`trap_unit_compr_of`, PM/Trap.lean). With the inclusions `QThm.matrix_to_lowestOrder` and
  `QThm.asArgument_to_ownOrder`, over all variable families (at each family the weaker style proves no
  more than the stronger, and not the same formulas at every family): the lowest-order style with the
  p. 55 reading proves more than each of the other three, the matrix style with the p. 54 reading less
  than each of the other three, and the matrix style with the p. 55 reading proves `red2Idle g`, which
  the lowest-order style with the p. 54 reading does not. Open: whether every theorem
  of the lowest-order style with the p. 54 reading is one of the matrix style with the p. 55 reading;
  `p171` is the candidate against it, and whether the matrix style with the p. 55 reading proves it is
  not proved either way.

  Exotic terms. The structures are evaluated at their own variables, where a formula with a hole may be
  any Lean function, so the negative results cover every exotic term: in each structure, every formula
  that the style admits at a restricted type has values in the restricted class, exotic or not, whereas
  the instance of the displayed body used in the countermodel has a value outside that class. At the
  instance used in each countermodel, no admitted body, including an exotic one, represents the
  displayed body. These are facts about the systems as encoded here (`QThm` with the styles of
  PM/Pred/), as schemas uniform in the variable family; they are not facts about PM's own system.
-/
namespace PM
open QF

/-! ## The p. 54 reading admits no more than the p. 55 reading -/

/-- The p. 54 order check implies the p. 55 one (`LvlArg.toLvl`), so each p. 54 style admits no more
    than the p. 55 style with the same reading of "predicative". -/
theorem asArgument_adm1_le {V : Ty → Type} (P : PredReading) {a : Ty} {k : Nat} (ψ : V a → QF V)
    (h : (Style.of P .asArgument).adm1 k ψ) : (Style.of P .ownOrder).adm1 k ψ := by
  cases P
  · exact fun x => ⟨(h x).1.toLvl, (h x).2⟩
  · exact fun x => (h x).toLvl

theorem asArgument_adm2_le {V : Ty → Type} (P : PredReading) {a b : Ty} {k : Nat}
    (ψ : V a → V b → QF V) (h : (Style.of P .asArgument).adm2 k ψ) : (Style.of P .ownOrder).adm2 k ψ := by
  cases P
  · exact fun x y => ⟨(h x y).1.toLvl, (h x y).2⟩
  · exact fun x y => (h x y).toLvl

/-- So every theorem of a system in a p. 54 style is a theorem of the same system in the p. 55 style with
    the same reading of "predicative". -/
theorem QThm.asArgument_to_ownOrder {V : Ty → Type} {c r : Bool} (P : PredReading) {p : QF V}
    (h : QThm ⟨c, r, Style.of P .asArgument⟩ p) : QThm ⟨c, r, Style.of P .ownOrder⟩ p :=
  QThm.mono (S := ⟨c, r, Style.of P .asArgument⟩) (S' := ⟨c, r, Style.of P .ownOrder⟩) id id
    (asArgument_adm1_le P) (asArgument_adm2_le P) h

/-! ## In `Sys.predicative`, only the lowest-order p. 55 style proves the uniform `p54` schema -/

/-- ✱12·1 for (y) . ψ!(x, y), with ψ a real variable for a predicative relation of individuals (p. 54's
    first-order function, with a variable for its matrix; of order 2 in the p. 54 reading when `V .ind`
    is inhabited): (∃f) : (y) . ψ!(x, y) . ≡ₓ . f!x, with f predicative. -/
abbrev p54 {V : Ty → Type} (ψ : V (Ty.pred2 .ind .ind)) : QF V :=
  ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .all fun y => .app2 ψ x y) fun x => .app1 f x

/-- The lowest-order style with the p. 55 reading admits (y) . ψ!(x, y) at `pred1 ind`: order 1, ψ of
    order 1 counted at its own order. -/
theorem p54_compr_lowestOrder_ownOrder {V : Ty → Type} (ψ : V (Ty.pred2 .ind .ind)) :
    (Style.of .lowestOrder .ownOrder).adm1 (V := V) (a := .ind) 0 (fun x => .all fun y => .app2 ψ x y) :=
  fun _ => .all (by decide) fun _ => .app2 (by decide)

/-- Given an individual variable, the matrix styles refuse it: it has an apparent variable. -/
theorem p54_compr_matrix {V : Ty → Type} (R : RealReading) (ψ : V (Ty.pred2 .ind .ind)) (x : V .ind) :
    ¬ (Style.of .matrix R).adm1 (V := V) (a := .ind) 0 (fun x => .all fun y => .app2 ψ x y) :=
  fun h => nomatch (h x).2 rfl

/-- Given an individual variable, the lowest-order style with the p. 54 reading refuses it: ψ counts as
    an argument, so ψ!(x, y) is of order 2. -/
theorem p54_compr_lowestOrder_asArgument {V : Ty → Type} (ψ : V (Ty.pred2 .ind .ind)) (x y : V .ind) :
    ¬ (Style.of .lowestOrder .asArgument).adm1 (V := V) (a := .ind) 0
      (fun x => .all fun y => .app2 ψ x y) := by
  intro h
  cases h x with
  | all _ hb => cases hb y with | app2 h => exact absurd h (by decide)

/-- `p54 ψ` is a theorem of the system with comprehension of the lowest-order style with the p. 55
    reading, with or without ✱12·1, for every ψ (`p54_compr_lowestOrder_ownOrder`). -/
theorem p54_lowestOrder_compr (r : Bool) {V : Ty → Type} (ψ : V (Ty.pred2 .ind .ind)) :
    QThm (V := V) ⟨true, r, Style.of .lowestOrder .ownOrder⟩ (p54 ψ) :=
  have : Comprehension (V := V) ⟨true, r, Style.of .lowestOrder .ownOrder⟩ := ⟨rfl⟩
  comprehension1 _ (p54_compr_lowestOrder_ownOrder ψ)

/-- With ✱12·1, `p54 ψ` is a theorem of every system (✱12·1 itself), in every style. -/
theorem p54_reducibility {V : Ty → Type} {S : Sys V} [Reducibility S] (ψ : V (Ty.pred2 .ind .ind)) :
    QThm S (p54 ψ) :=
  q12_1 _

/-- `p54 ψ` is not a theorem of the system without ✱12·1, ✱12·11 of either matrix style, with
    comprehension (`c = true`) or without it, as a schema uniform in the variable family and ψ. Shown in
    the structure of PM/Models/Graded.lean whose functions of order 1 take clopen values, which is sound
    for these systems (`Graded.sound_order1_matrix`) and in which the instance at `Graded.relBad` is not
    valid (`Graded.not_valid_p54`). -/
theorem not_qthm_p54_matrix (R : RealReading) (c : Bool) :
    ¬ ∀ (V : Ty → Type) (ψ : V (Ty.pred2 .ind .ind)),
      QThm (V := V) ⟨c, false, Style.of .matrix R⟩ (p54 ψ) :=
  fun h => Graded.not_valid_p54 (Graded.sound_order1_matrix R c (h _ Graded.relBad))

/-- The same for the lowest-order style with the p. 54 reading
    (`Graded.sound_order1_lowestOrder_asArgument`). -/
theorem not_qthm_p54_lowestOrder_asArgument (c : Bool) :
    ¬ ∀ (V : Ty → Type) (ψ : V (Ty.pred2 .ind .ind)),
      QThm (V := V) ⟨c, false, Style.of .lowestOrder .asArgument⟩ (p54 ψ) :=
  fun h => Graded.not_valid_p54 (Graded.sound_order1_lowestOrder_asArgument c (h _ Graded.relBad))

/-! ## In `Sys.predicative`, both lowest-order styles prove the uniform `p171` schema and the p. 54 matrix style does not -/

/-- p. 171 (1)'s existential is a theorem of the system with comprehension of each lowest-order style,
    with or without ✱12·1: comprehension at (x) . φ!x, which they admit (`p171_compr_lowestOrder`). -/
theorem p171_lowestOrder_compr (R : RealReading) (r : Bool) {V : Ty → Type} :
    QThm (V := V) ⟨true, r, Style.of .lowestOrder R⟩ p171 :=
  have : Comprehension (V := V) ⟨true, r, Style.of .lowestOrder R⟩ := ⟨rfl⟩
  comprehension1 _ (p171_compr_lowestOrder R)

/-- p. 171 (1)'s existential is not a theorem of the system without ✱12·1, ✱12·11 of the matrix style
    with the p. 54 reading, with comprehension (`c = true`) or without it, as a schema uniform in the
    variable family. Shown in the structure of PM/Models/Graded.lean whose predicative types of order at
    most 2 take clopen values, which is sound for these systems (`Graded.sound_clopen`) and in which the
    existential is not valid (`Graded.not_valid_p171`). -/
theorem not_qthm_p171_matrix_asArgument (c : Bool) :
    ¬ ∀ V : Ty → Type, QThm (V := V) ⟨c, false, Style.of .matrix .asArgument⟩ p171 :=
  fun h => Graded.not_valid_p171 (Graded.sound_clopen c (h _))

/-! ## In `Sys.predicative`, both p. 55 styles prove the uniform `red2Idle` schema and both p. 54 styles do not -/

/-- ✱12·11 for the relation (x, φ) ↦ g x: (∃F) : g x . ≡_{x, φ} . F!(x, φ!ẑ), with F predicative, g a
    second-order function of individuals (type `fn1 ind 1`) and φ an idle argument, a first-order
    function of individuals. -/
abbrev red2Idle {V : Ty → Type} (g : V (.fn1 .ind 1)) : QF V :=
  ex (τ := Ty.pred2 .ind (Ty.pred1 .ind)) fun F =>
    .all fun x => .all fun φ => iff (.app1 g x) (.app2 F x φ)

/-- The p. 55 styles admit g x at `pred2 ind (pred1 ind)`, a predicative type of order 2: g, of order 2,
    counts at its own order, and g x is a matrix. -/
theorem red2Idle_compr_ownOrder {V : Ty → Type} (P : PredReading) (g : V (.fn1 .ind 1)) :
    (Style.of P .ownOrder).adm2 (V := V) (a := .ind) (b := Ty.pred1 .ind) 0 (fun x _ => .app1 g x) := by
  cases P
  · exact fun _ _ => ⟨.app1 (by decide), fun _ => .app1⟩
  · exact fun _ _ => .app1 (by decide)

/-- Given an individual variable and a first-order function variable, the p. 54 styles refuse it there:
    g counts as an argument, so g x is of order 3. -/
theorem red2Idle_compr_asArgument {V : Ty → Type} (P : PredReading) (g : V (.fn1 .ind 1)) (x : V .ind)
    (φ : V (Ty.pred1 .ind)) :
    ¬ (Style.of P .asArgument).adm2 (V := V) (a := .ind) (b := Ty.pred1 .ind) 0 (fun x _ => .app1 g x) := by
  cases P
  · intro h; cases (h x φ).1 with | app1 h => exact absurd h (by decide)
  · intro h; cases h x φ with | app1 h => exact absurd h (by decide)

/-- `red2Idle g` is a theorem of the system with comprehension of each p. 55 style, with or without
    ✱12·1, for every g: comprehension at g x (`red2Idle_compr_ownOrder`). -/
theorem red2Idle_ownOrder (P : PredReading) (r : Bool) {V : Ty → Type} (g : V (.fn1 .ind 1)) :
    QThm (V := V) ⟨true, r, Style.of P .ownOrder⟩ (red2Idle g) :=
  have : Comprehension (V := V) ⟨true, r, Style.of P .ownOrder⟩ := ⟨rfl⟩
  comprehension2 _ (red2Idle_compr_ownOrder P g)

/-- With ✱12·11, `red2Idle g` is a theorem of every system (✱12·11 itself), in every style. -/
theorem red2Idle_reducibility {V : Ty → Type} {S : Sys V} [Reducibility S] (g : V (.fn1 .ind 1)) :
    QThm S (red2Idle g) :=
  q12_11 _

/-- `red2Idle g` is not a theorem of the systems without ✱12·1, ✱12·11 of the two p. 54 styles, with
    comprehension (`c = true`) or without it, as a schema uniform in the variable family and g. Shown in
    the structure of PM/Models/Graded.lean whose predicative types of order at most 2 take crisp values,
    which is sound for these systems (`Graded.sound_crisp`) and in which the instance at the generic
    second-order function of individuals is not valid (`Graded.not_valid_red2Idle_generic`). -/
theorem not_qthm_red2Idle_asArgument (P : PredReading) (c : Bool) :
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)),
      QThm (V := V) ⟨c, false, Style.of P .asArgument⟩ (red2Idle g) :=
  fun h => Graded.not_valid_red2Idle_generic (Graded.sound_crisp P c (h _ Graded.genericC))

/-! ## No two distinct styles of `Sys.predicative` prove the same formulas at every variable family -/

/-- A schema that one system proves at every family and another does not shows that they do not prove
    the same formulas at every family. -/
theorem not_same_of_schema {S S' : (V : Ty → Type) → Sys V} {A : (Ty → Type) → Type}
    (F : (V : Ty → Type) → A V → QF V) (h : ∀ V a, QThm (S V) (F V a))
    (h' : ¬ ∀ V a, QThm (S' V) (F V a)) :
    ¬ ∀ (V : Ty → Type) (p : QF V), QThm (S V) p ↔ QThm (S' V) p :=
  fun he => h' fun V a => (he V (F V a)).mp (h V a)

/-- The same with the two systems in the other order. -/
theorem not_same_of_schema' {S S' : (V : Ty → Type) → Sys V} {A : (Ty → Type) → Type}
    (F : (V : Ty → Type) → A V → QF V) (h : ¬ ∀ V a, QThm (S V) (F V a))
    (h' : ∀ V a, QThm (S' V) (F V a)) :
    ¬ ∀ (V : Ty → Type) (p : QF V), QThm (S V) p ↔ QThm (S' V) p :=
  fun he => h fun V a => (he V (F V a)).mpr (h' V a)

/-- **styles_not_equiv.** No two of the four styles prove the same formulas in the system with
    comprehension and without ✱12·1, ✱12·11 (`Sys.predicative`) at every variable family. For each pair
    one of `p54 ψ`, `p171`, `red2Idle g` is a theorem of one and, as a schema uniform in the variable
    family and, where present, in its function variable, not of the other. At a single family two styles
    may prove the same formulas: at `U` every formula is a theorem of each (`trap_unit_compr_of`). -/
theorem styles_not_equiv :
    (P : PredReading) → (R : RealReading) → (P' : PredReading) → (R' : RealReading) →
    (P ≠ P' ∨ R ≠ R') →
    ¬ ∀ (V : Ty → Type) (p : QF V),
      QThm (Sys.predicative (Style.of P R)) p ↔ QThm (Sys.predicative (Style.of P' R')) p
  | .matrix, .ownOrder, .matrix, .ownOrder, h => (h.elim (· rfl) (· rfl)).elim
  | .matrix, .asArgument, .matrix, .asArgument, h => (h.elim (· rfl) (· rfl)).elim
  | .lowestOrder, .ownOrder, .lowestOrder, .ownOrder, h => (h.elim (· rfl) (· rfl)).elim
  | .lowestOrder, .asArgument, .lowestOrder, .asArgument, h => (h.elim (· rfl) (· rfl)).elim
  | .matrix, .ownOrder, .matrix, .asArgument, _ =>
    not_same_of_schema (A := fun V => V (.fn1 .ind 1)) (fun _ g => red2Idle g)
      (fun _ => red2Idle_ownOrder .matrix false)
      (not_qthm_red2Idle_asArgument .matrix true)
  | .matrix, .asArgument, .matrix, .ownOrder, _ =>
    not_same_of_schema' (A := fun V => V (.fn1 .ind 1)) (fun _ g => red2Idle g)
      (not_qthm_red2Idle_asArgument .matrix true)
      (fun _ => red2Idle_ownOrder .matrix false)
  | .matrix, .ownOrder, .lowestOrder, .ownOrder, _ =>
    not_same_of_schema' (A := fun V => V (Ty.pred2 .ind .ind)) (fun _ ψ => p54 ψ)
      (not_qthm_p54_matrix .ownOrder true)
      (fun _ => p54_lowestOrder_compr false)
  | .lowestOrder, .ownOrder, .matrix, .ownOrder, _ =>
    not_same_of_schema (A := fun V => V (Ty.pred2 .ind .ind)) (fun _ ψ => p54 ψ)
      (fun _ => p54_lowestOrder_compr false)
      (not_qthm_p54_matrix .ownOrder true)
  | .matrix, .ownOrder, .lowestOrder, .asArgument, _ =>
    not_same_of_schema (A := fun V => V (.fn1 .ind 1)) (fun _ g => red2Idle g)
      (fun _ => red2Idle_ownOrder .matrix false)
      (not_qthm_red2Idle_asArgument .lowestOrder true)
  | .lowestOrder, .asArgument, .matrix, .ownOrder, _ =>
    not_same_of_schema' (A := fun V => V (.fn1 .ind 1)) (fun _ g => red2Idle g)
      (not_qthm_red2Idle_asArgument .lowestOrder true)
      (fun _ => red2Idle_ownOrder .matrix false)
  | .matrix, .asArgument, .lowestOrder, .ownOrder, _ =>
    not_same_of_schema' (A := fun _ => Unit) (fun _ _ => p171)
      (fun h => not_qthm_p171_matrix_asArgument true fun V => h V ())
      (fun _ _ => p171_lowestOrder_compr .ownOrder false)
  | .lowestOrder, .ownOrder, .matrix, .asArgument, _ =>
    not_same_of_schema (A := fun _ => Unit) (fun _ _ => p171)
      (fun _ _ => p171_lowestOrder_compr .ownOrder false)
      (fun h => not_qthm_p171_matrix_asArgument true fun V => h V ())
  | .matrix, .asArgument, .lowestOrder, .asArgument, _ =>
    not_same_of_schema' (A := fun _ => Unit) (fun _ _ => p171)
      (fun h => not_qthm_p171_matrix_asArgument true fun V => h V ())
      (fun _ _ => p171_lowestOrder_compr .asArgument false)
  | .lowestOrder, .asArgument, .matrix, .asArgument, _ =>
    not_same_of_schema (A := fun _ => Unit) (fun _ _ => p171)
      (fun _ _ => p171_lowestOrder_compr .asArgument false)
      (fun h => not_qthm_p171_matrix_asArgument true fun V => h V ())
  | .lowestOrder, .ownOrder, .lowestOrder, .asArgument, _ =>
    not_same_of_schema (A := fun V => V (.fn1 .ind 1)) (fun _ g => red2Idle g)
      (fun _ => red2Idle_ownOrder .lowestOrder false)
      (not_qthm_red2Idle_asArgument .lowestOrder true)
  | .lowestOrder, .asArgument, .lowestOrder, .ownOrder, _ =>
    not_same_of_schema' (A := fun V => V (.fn1 .ind 1)) (fun _ g => red2Idle g)
      (not_qthm_red2Idle_asArgument .lowestOrder true)
      (fun _ => red2Idle_ownOrder .lowestOrder false)

end PM

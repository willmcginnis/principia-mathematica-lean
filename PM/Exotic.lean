import PM.Star13
import PM.Complete
import PM.Models.OwnVariables
/-!
  Exotic terms in the system with comprehension and without ✱12·1, in each of the four styles: ✱13·101 is
  a theorem there for every function, at every variable family whose variables of x's type have decidable
  equality, by an exotic term that matches no finite formula of PM (claims B9 and B11 of
  docs/PM_CLAIMS.md; docs/SEMANTICS.md, exotic terms).

  PM's proof of ✱13·101 (`q13_101`, p. 177) uses ✱12·1 only in its line (1), to get a predicative f
  formally equivalent to ψ. `ident_imp_of_rep` is the same derivation with line (1) taken as a hypothesis.

  Without ✱12·1, comprehension supplies line (1) for a formula with a hole that the style admits at the
  predicative type. A formula with a hole is a Lean function, and when the variables of the argument's
  type have decidable equality it may compare its argument with x: `boolFormula` of z ↦ (z = x) is
  p ∨ ∼p at x and its negation at every other variable. Each of its values is a matrix of order 1, so
  each of the four styles admits it at `pred1 a` (`adm1_boolFormula`). Line (1) at it, with ✱13·101's
  steps, gives `x ≠ y` (✱13·02) for every two variables that are different Lean values
  (`nident_of_ne_compr`), and from that, ✱13·101 for every ψ, of any order
  (`ident_imp_predicative_dec`). Both statements assume decidable equality on `V a`. The construction
  uses it to test z = x, and `ident_imp_predicative_dec` also uses it to split on x = y. The individuals
  of `twoModel`, `ordStruct` and the Cohen model (PM/Models/Cohen.lean) have decidable equality.

  So in this formulation, once comprehension is enabled, in each of the four styles, ✱13·101 does not need
  ✱12·1 at such a family: a family at which it fails cannot have decidable equality at x's type. The
  derivation rests on a formula that compares variables, which corresponds to no finite formula of PM: it
  is a fact about this encoding, not about PM's system, and it does not answer p. 177's remark about PM.
  Without ✱12·1, ✱12·11 and comprehension, ✱13·101 for a second-order function variable of individuals is
  not a theorem in any style, as a schema uniform in the variable family and the displayed arguments
  (`not_qthm_ident_nonpred_without_red`). Without ✱12·1, ✱12·11, with or without comprehension, ✱12·1
  for such a function variable is not a theorem in any of the four styles, as a schema uniform in the
  variable family and the function (`not_qthm_12_1_nonpred_without_red`). In each of the four styles, no
  `QStruct` in which the system with comprehension and without ✱12·1 is sound at its own variables
  refutes ✱13·101 there either, whatever their equality: ✱13·101 is a theorem with ✱12·1 (`q13_101`), and
  `qsound_of_predicativeSound` carries the full system's theorems to every such structure.
-/
namespace PM
open QF

variable {V : Ty → Type} {a : Ty}

/-- ✱13·101's derivation (`q13_101`, p. 177) with its line (1) taken as a hypothesis: if
    `(∃f) : ψx . ≡ₓ . f!x` is a theorem of a system, so is `x = y . ⊃ . ψx ⊃ ψy`. The steps after line
    (1) are those of `q13_101`. Uses no rule beyond ✱1–✱11. -/
theorem ident_imp_of_rep {S : Sys V} (ψ : V a → QF V)
    (h0 : QThm S (ex (τ := Ty.pred1 a) fun f => fiff ψ fun x => .app1 f x)) (x y : V a) :
    QThm S (imp (ident x y) (imp (ψ x) (ψ y))) :=
  let C : V (Ty.pred1 a) → QF V := fun φ => QF.and (iff (ψ x) (.app1 φ x)) (iff (ψ y) (.app1 φ y))
  let A : QF V := imp (ψ x) (ψ y)
  have h1 : QThm S (ex C) :=
    QThm.mp h0 (q10_11_28 fun φ =>
      qcomp (q10_1 (fun z => iff (ψ z) (.app1 φ z)) x) (q10_1 (fun z => iff (ψ z) (.app1 φ z)) y))  -- (1)
  have e : ∀ φ, QThm S (imp (C φ) (imp (imp (.app1 φ x) (.app1 φ y)) A)) := fun φ =>
    have h := QThm.mp (qandI (QL.t4_84 (ψ x) (.app1 φ x) (ψ y)) (QL.t4_85 (ψ y) (.app1 φ y) (.app1 φ x)))
      (QL.t3_47 _ _ _ _)                                                        -- ✱4·84·85
    qsyl (qsyl h (QL.t4_22 _ _ _)) (QL.t3_27 _ _)
  have h3 : QThm S (imp (ident x y) (imp (ex C) A)) :=
    calc ident x y
        ⊃ .all (fun φ => imp (C φ) A) :=
          QThm.mp (q10_11 fun φ => QThm.mp (e φ) (QL.t2_04 _ _ _)) (q10_27 _ _)  -- ✱13·1 . [✱4·84·85 . ✱10·27]
      _ ⊃ imp (ex C) A := qiffMp (q10_23 C A)                                   -- [✱10·23] (2)
  QThm.mp h1 (QThm.mp h3 (QL.t2_04 _ _ _))                                      -- (1).(2)

/-- `i . ⊃ . (p ∨ ∼p) ⊃ ∼(p ∨ ∼p) : ⊃ . ∼i`, a tautology (by the completeness theorem). -/
private def nidentTaut : F :=
  F.imp (F.imp (.var "i") (F.imp (F.or (.var "p") (F.neg (.var "p")))
    (F.neg (F.or (.var "p") (F.neg (.var "p")))))) (F.neg (.var "i"))

private theorem nidentTaut_thm : Thm nidentTaut := complete _ (by decide)

/-- In a system with comprehension (with or without ✱12·1) in each of the four styles, two variables of a
    type whose variables have decidable equality are provably not identical, `x ≠ y` (✱13·02), when they
    are different Lean values: comprehension at `boolFormula` of z ↦ (z = x), an exotic term, and
    ✱13·101's steps (`ident_imp_of_rep`). -/
theorem nident_of_ne_compr (P : PredReading) (R : RealReading) (r : Bool) [DecidableEq (V a)]
    {x y : V a} (hxy : x ≠ y) : QThm (V := V) ⟨true, r, Style.of P R⟩ (nident x y) := by
  have : Comprehension (V := V) ⟨true, r, Style.of P R⟩ := ⟨rfl⟩
  let g : V a → Bool := fun z => decide (z = x)
  have h := ident_imp_of_rep (boolFormula g)
    (comprehension1 (S := ⟨true, r, Style.of P R⟩) (k := 0) (boolFormula g) (adm1_boolFormula P R 0 g)) x y
  have ex : boolFormula g x = QF.verum := by
    show cond (decide (x = x)) QF.verum (.neg QF.verum) = QF.verum
    rw [decide_eq_true rfl]; rfl
  have ey : boolFormula g y = .neg QF.verum := by
    show cond (decide (y = x)) QF.verum (.neg QF.verum) = .neg QF.verum
    rw [decide_eq_false fun h => hxy h.symm]; rfl
  rw [ex, ey] at h
  exact QThm.mp h (liftThm nidentTaut_thm fun s => if s = "i" then ident x y else .atom "p" [])

/-- ✱13·101 `⊢ : x = y . ⊃ . ψx ⊃ ψy` for every ψ, of any order, in a system with comprehension (with or
    without ✱12·1) in each of the four styles, at a variable family whose variables of x's type have
    decidable equality. In particular, with g a second-order function of individuals,
    x = y . ⊃ . gx ⊃ gy, the schema that `not_qthm_ident_nonpred_without_red` refutes for the systems
    with both comprehension and reducibility disabled, is a theorem of the system with comprehension and
    without ✱12·1 (`Sys.predicative`) of each of the four styles at every family whose individuals have
    decidable equality. If x and y are the same Lean value it is a tautology (✱2·02, ✱2·08); if not,
    x = y is refuted (`nident_of_ne_compr`) and ✱2·21 gives the rest. A fact about the encoding, not about
    PM: see the module docstring. -/
theorem ident_imp_predicative_dec (P : PredReading) (R : RealReading) (r : Bool) [DecidableEq (V a)]
    (ψ : V a → QF V) (x y : V a) :
    QThm (V := V) ⟨true, r, Style.of P R⟩ (imp (ident x y) (imp (ψ x) (ψ y))) :=
  if hxy : x = y then by
    subst hxy
    exact QThm.mp (QL.t2_08 (ψ x)) (QL.t2_02 (ident x x) _)
  else QThm.mp (nident_of_ne_compr P R r hxy) (QL.t2_21 _ _)

end PM

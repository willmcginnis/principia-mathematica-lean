import PM.Reducibility.Extension
import PM.Models.Tables
import PM.Models.Cohen
import PM.Star12
import PM.Star13
/-!
  PM's alternative axiom of reducibility, "any combination or disjunction of predicates is equivalent to a
  single predicate" (Introduction pp. 61–62; claim B13 of docs/PM_CLAIMS.md).

  p. 61: "The axiom of reducibility is equivalent to the assumption that "any combination or disjunction of
  predicates is equivalent to a single predicate," i.e. to the assumption that, if we assert that x has all
  the predicates that satisfy a function f(φ!ẑ) there is some one predicate which x will have whenever our
  assertion is true, and will not have whenever it is false, and similarly if we assert that x has some one
  of the predicates that satisfy a function f(φ!ẑ)."

  The statement, and the choices made in it:
  - a predicate is a predicative function, a variable of type `pred1 a`, and an x of type `a` has it when it
    is true of x (p. 59: "a predicative function which is true of that object");
  - "x has all the predicates that satisfy a function f(φ!ẑ)" is (φ) . f(φ!ẑ) ⊃ φ!x (`allPreds`), and "x has
    some one of the predicates that satisfy a function f(φ!ẑ)" is (∃φ) . f(φ!ẑ) . φ!x (`somePred`). The
    selected predicates may be finitely or infinitely many; they are given by the function f,
    "intensionally" (p. 61, note 22), and the combination is the quantified formula. No infinite conjunction
    or disjunction occurs, and no enumeration of predicates;
  - f is any Lean function from a variable for a predicate to a formula, as φx is in ✱12·1, with no check of
    its order or that it is a finite expression of PM. PM writes f(φ!ẑ) and not f!(φ!ẑ), so the order of f
    is not given (p. 173); that f need have no finite order at all is not PM's ("every function must be of a
    finite order", p. 56). Restricting f to finite ramified formulas, or to predicative functions of
    predicates, would give other readings. With f restricted there are fewer instances, so `not_comb_12_1`
    and `not_comb1_12_11` hold then too; the proofs of the positive results take for f formulas that contain
    the function to be represented, so they would have to be checked again;
  - each half is a schema in f and in the type of x (`CombAx1`). PM states it for one variable. `CombAx2` is
    the analogue for predicative functions of two variables, for comparison with ✱12·11; `CombAx` is both.
  The system with the alternative in place of ✱12·1 and ✱12·11 is `QThmWith S CombAx`, S a system without
  them (PM/Reducibility/Extension.lean).

  Results. "The converse, which … is of course evident" (p. 62): each instance is one of ✱12·1 (✱12·11)
  (`combAx_of_red`), so the alternative proves nothing that ✱12·1 and ✱12·11 do not (`qthm_of_comb`). The
  other direction depends on what else the system has:
  - *Without comprehension it fails.* ✱12·1 for a second-order function variable of individuals is not a
    theorem, as a schema uniform in the variable family and the function (`not_comb_12_1`): in `ordStruct`
    the predicates are the constants, and a combination or disjunction of constants is one.
  - *An equivalent of ✱12·1.* With the alternative, and whatever else the system has, ✱12·1 for χ is provably
    equivalent to the universal closure of ✱13·101 for χ, (x)(y) : x = y . ⊃ . χx ⊃ χy, with x = y as in ✱13·01
    (`comb_red1_iff_ident`). For the alternative gives, at f(φ!ẑ) = φ!x, a predicate formally equivalent to x =
    ẑ; if χ respects identity, χ is the disjunction of the predicates that imply it. Neither Metamath file of
    docs/PM_RAMIFIED.md assumes the alternative: replacing ✱12·1 by ✱13·101 in the first does not recover ✱12·1,
    and adding ✱13·101 to the second does not give ✱12·1. For functions built from variables for predicative
    functions of individuals ✱13·101 holds by comprehension in the p. 55 styles (`ident_iff_ofPred`,
    PM/IdentLowest.lean).
  - *Functions generated from admitted ones.* PM argues: "For by means of this assumption, the order of a
    non-predicative function can be lowered by one; hence, after some finite number of steps, we shall be
    able to get from any non-predicative function to a formally equivalent predicative function" (p. 61). We
    prove a related assertion. If for every t some predicate is formally equivalent to G(t, x̂), then some
    predicate is to (t) . G(t, x̂) (`comb_lower_all`; `comb_lower_ex` for (∃t)). This needs no comprehension,
    and t may be of any type; orders are not mentioned in it. `Generated L χ` says that χ is obtained from
    functions of the class L, and formulas not containing the argument, by ∼, ∨ and (t). With comprehension,
    for the functions its style admits as predicative, ✱12·1 follows from the alternative for every χ so
    generated, by induction on `Generated`, in each of the four styles (`red1_of_generated`). The functions
    admitted differ from style to style, so the class of χ need not be the same in two styles.
    `Generated` is a hypothesis on χ. It allows a different construction at each value of t, with no common
    finite bound, and the theorem does not establish PM's descent by one order. Nor is it shown that PM's
    general form (φ) . F!(φ!ẑ, x) (p. 56) is generated. PM says that the use of the alternative in symbolic
    deductions would require "the further assumption that by a finite number of downward steps we can pass
    from any function to a predicative function" (p. 62; compare claim B3); that assumption is not
    formalized. Given an individual variable, the class L for this theorem does not have g x̂, g a
    second-order function variable of individuals (`check_leaf_refused`).
  - *With comprehension, in this encoding, it holds for every function* of an argument whose type has decidable
    equality at the variable family, in each of the four styles (`red1_of_comb_dec`); with decidable equality at
    every type, `CombAx` and the two usual axioms give the same theorems (`comb_iff_red_dec`). The proof uses an
    exotic term, a formula with a hole that compares variables and matches no finite formula of PM
    (docs/SEMANTICS.md), as ✱13·101 without ✱12·1 does (PM/Exotic.lean). So this is a fact about the encoding,
    not about PM. Whether a derivation without such a term gives ✱12·1 for g x̂ is not addressed: `QThm` does
    not tell such derivations apart.
  - The alternative is not idle. In each of the four styles, with or without comprehension, the system without
    ✱12·1 and ✱12·11 does not prove every instance of `CombAx1` at every variable family
    (`not_qthm_comb1_without_red`).
  - Without comprehension, whatever the style, PM's alternative, stated for one variable, does not give ✱12·11
    for a function φ of two individuals, as a schema uniform in the variable family and φ (`not_comb1_12_11`).
  Every declaration here uses no axiom.
-/
namespace PM
open QF

variable {V : Ty → Type} {S : Sys V} {Ax : QF V → Prop}

/-! ## The alternative axiom -/

/-- "x has all the predicates that satisfy a function f(φ!ẑ)" (p. 61): (φ) . f(φ!ẑ) ⊃ φ!x. -/
@[reducible] def allPreds {a : Ty} (f : V (Ty.pred1 a) → QF V) (x : V a) : QF V :=
  .all fun φ => imp (f φ) (.app1 φ x)
/-- "x has some one of the predicates that satisfy a function f(φ!ẑ)" (p. 61): (∃φ) . f(φ!ẑ) . φ!x. -/
@[reducible] def somePred {a : Ty} (f : V (Ty.pred1 a) → QF V) (x : V a) : QF V :=
  ex fun φ => QF.and (f φ) (.app1 φ x)
/-- (φ) . f(φ!(x̂, ŷ)) ⊃ φ!(x, y): the analogue for two variables. -/
@[reducible] def allPreds2 {a b : Ty} (f : V (Ty.pred2 a b) → QF V) (x : V a) (y : V b) : QF V :=
  .all fun φ => imp (f φ) (.app2 φ x y)
/-- (∃φ) . f(φ!(x̂, ŷ)) . φ!(x, y): the analogue for two variables. -/
@[reducible] def somePred2 {a b : Ty} (f : V (Ty.pred2 a b) → QF V) (x : V a) (y : V b) : QF V :=
  ex fun φ => QF.and (f φ) (.app2 φ x y)

/-- PM's alternative axiom (p. 61), as a set of formulas: "there is some one predicate" formally equivalent
    to the combination, and one to the disjunction, of the predicates that satisfy f. -/
inductive CombAx1 : QF V → Prop where
  | all {a : Ty} (f : V (Ty.pred1 a) → QF V) :
      CombAx1 (ex (τ := Ty.pred1 a) fun ψ => fiff (allPreds f) fun x => .app1 ψ x)
  | some {a : Ty} (f : V (Ty.pred1 a) → QF V) :
      CombAx1 (ex (τ := Ty.pred1 a) fun ψ => fiff (somePred f) fun x => .app1 ψ x)

/-- Its analogue for predicative functions of two variables, which PM does not state. -/
inductive CombAx2 : QF V → Prop where
  | all {a b : Ty} (f : V (Ty.pred2 a b) → QF V) :
      CombAx2 (ex (τ := Ty.pred2 a b) fun ψ => .all fun x => .all fun y =>
        iff (allPreds2 f x y) (.app2 ψ x y))
  | some {a b : Ty} (f : V (Ty.pred2 a b) → QF V) :
      CombAx2 (ex (τ := Ty.pred2 a b) fun ψ => .all fun x => .all fun y =>
        iff (somePred2 f x y) (.app2 ψ x y))

/-- Both. -/
def CombAx (p : QF V) : Prop := CombAx1 p ∨ CombAx2 p

/-- "The converse, which completes the proof of equivalence, is of course evident" (p. 62): each instance of
    the alternative is an instance of ✱12·1 or ✱12·11. -/
theorem combAx_of_red [Reducibility S] {p : QF V} (h : CombAx p) : QThm S p :=
  match h with
  | .inl (.all f) => q12_1 (allPreds f)
  | .inl (.some f) => q12_1 (somePred f)
  | .inr (.all f) => q12_11 (allPreds2 f)
  | .inr (.some f) => q12_11 (somePred2 f)

/-- So the system with the alternative in place of ✱12·1, ✱12·11 proves nothing that the system with them
    does not. -/
theorem qthm_of_comb (c : Bool) (st : Style V) {p : QF V} (h : QThmWith ⟨c, false, st⟩ CombAx p) :
    QThm ⟨c, true, st⟩ p :=
  QThmWith.toQThm (S := ⟨c, true, st⟩) (Ax := CombAx) (fun _ h => combAx_of_red h)
    (h.trans (fun _ h => .base h.addRed) fun _ h => .ax h)

/-! ## What the alternative gives, at any arity -/

namespace Arity
variable {ρ : Ty} {ι : Type} (A : Arity V ρ ι)


/-- The system has the alternative axiom for functions of type ρ. -/
structure Combines (S : Sys V) (Ax : QF V → Prop) : Prop where
  all : ∀ f : V ρ → QF V, QThmWith S Ax (A.rep fun i => .all fun φ => imp (f φ) (A.app φ i))
  some : ∀ f : V ρ → QF V, QThmWith S Ax (A.rep fun i => ex fun φ => QF.and (f φ) (A.app φ i))

variable {A} {Γ : List (QF V)}

/-- Some function of type ρ is formally equivalent to "every function of type ρ that holds of i holds of
    ĵ": the combination of the functions φ with φ(i). -/
theorem rep_agree (hc : A.Combines S Ax) (i : ι) : Der S Ax Γ (A.rep fun j => A.agree i j) :=
  .lift Γ (hc.all fun φ => A.app φ i)

/-- If χ respects agreement in all functions of type ρ, some function of type ρ is formally equivalent to
    χ: the disjunction of the functions of type ρ that imply χ. Where χ holds of i, `rep_agree` gives one of
    them that holds of i. -/
theorem rep_of_respects (hc : A.Combines S Ax) {χ : ι → QF V}
    (h : ∀ i j, Der S Ax Γ (imp (A.agree i j) (imp (χ i) (χ j)))) : Der S Ax Γ (A.rep χ) :=
  A.rep_congr (χ := fun i => ex fun φ => QF.and (A.all fun j => imp (A.app φ j) (χ j)) (A.app φ i))
    (fun i => .iffIntro
      (.exElim (rep_agree hc i) fun ψ =>
        have e : ∀ {Δ : List (QF V)}, Der S Ax ((A.all fun j => QF.iff (A.agree i j) (A.app ψ j)) :: Δ) _ :=
          .hyp
        .exIntro ψ <| .andIntro
          (A.intro fun j => show Der S Ax (A.app ψ j :: _ :: χ i :: Γ) (χ j) from
            .mp (.mp (.weak (.weak (.weak (h i j)))) (.iffMpr (A.elim (.weak e) j) .hyp)) .hyp2)
          (.iffMp (A.elim e i) (agree_refl i)))
      (.exElim .hyp fun _ => .mp (A.elim (.left .hyp) i) (.right .hyp)))
    (.lift Γ (hc.some _))

/-- The step for (t): the combination of the functions of type ρ formally equivalent to some G(t, x̂). -/
theorem rep_all (hc : A.Combines S Ax) {τ : Ty} {G : V τ → ι → QF V}
    (h : ∀ t, Der S Ax Γ (A.rep (G t))) : Der S Ax Γ (A.rep fun i => .all fun t => G t i) :=
  A.rep_congr
    (χ := fun i => .all fun φ => imp (ex fun t => A.all fun j => QF.iff (G t j) (A.app φ j)) (A.app φ i))
    (fun i => .iffIntro
      (.allIntro fun φ => show Der S Ax (ex _ :: .all _ :: Γ) (A.app φ i) from
        .exElim .hyp fun t => .iffMp (A.elim .hyp i) (.allElim .hyp2 t))
      (.allIntro fun t => .exElim (.weak (h t)) fun φ =>
        .iffMpr (A.elim .hyp i) (.mp (.allElim .hyp1 φ) (.exIntro t .hyp))))
    (.lift Γ (hc.all _))

/-- The step for (∃t): the disjunction of the same functions. -/
theorem rep_ex (hc : A.Combines S Ax) {τ : Ty} {G : V τ → ι → QF V}
    (h : ∀ t, Der S Ax Γ (A.rep (G t))) : Der S Ax Γ (A.rep fun i => ex fun t => G t i) :=
  A.rep_congr
    (χ := fun i => ex fun φ => QF.and (ex fun t => A.all fun j => QF.iff (G t j) (A.app φ j)) (A.app φ i))
    (fun i => .iffIntro
      (.exElim .hyp fun t => .exElim (.weak (.weak (h t))) fun φ =>
        .exIntro φ (.andIntro (.exIntro t .hyp) (.iffMp (A.elim .hyp i) .hyp1)))
      (.exElim .hyp fun _ => .exElim (.left .hyp) fun t =>
        .exIntro t (.iffMpr (A.elim .hyp i) (.right .hyp1))))
    (.lift Γ (hc.some _))

/-- The disjunction of two represented functions. -/
theorem rep_or (hc : A.Combines S Ax) {χ χ' : ι → QF V}
    (h : Der S Ax Γ (A.rep χ)) (h' : Der S Ax Γ (A.rep χ')) :
    Der S Ax Γ (A.rep fun i => .or (χ i) (χ' i)) :=
  A.rep_congr
    (χ := fun i => ex fun φ => QF.and (.or (A.all fun j => QF.iff (χ j) (A.app φ j))
      (A.all fun j => QF.iff (χ' j) (A.app φ j))) (A.app φ i))
    (fun i => .iffIntro
      (.orElim .hyp
        (.exElim (.weak (.weak h)) fun φ =>
          .exIntro φ (.andIntro (.inl .hyp) (.iffMp (A.elim .hyp i) .hyp1)))
        (.exElim (.weak (.weak h')) fun φ =>
          .exIntro φ (.andIntro (.inr .hyp) (.iffMp (A.elim .hyp i) .hyp1))))
      (.exElim .hyp fun _ => .orElim (.left .hyp)
        (.inl (.iffMpr (A.elim .hyp i) (.right .hyp1)))
        (.inr (.iffMpr (A.elim .hyp i) (.right .hyp1)))))
    (.lift Γ (hc.some _))

/-- The combination of two represented functions. -/
theorem rep_and (hc : A.Combines S Ax) {χ χ' : ι → QF V}
    (h : Der S Ax Γ (A.rep χ)) (h' : Der S Ax Γ (A.rep χ')) :
    Der S Ax Γ (A.rep fun i => QF.and (χ i) (χ' i)) :=
  A.rep_congr
    (χ := fun i => .all fun φ => imp (.or (A.all fun j => QF.iff (χ j) (A.app φ j))
      (A.all fun j => QF.iff (χ' j) (A.app φ j))) (A.app φ i))
    (fun i => .iffIntro
      (.allIntro fun φ => show Der S Ax (.or _ _ :: QF.and _ _ :: Γ) (A.app φ i) from
        .orElim .hyp (.iffMp (A.elim .hyp i) (.left .hyp2)) (.iffMp (A.elim .hyp i) (.right .hyp2)))
      (.andIntro
        (.exElim (.weak h) fun φ => .iffMpr (A.elim .hyp i) (.mp (.allElim .hyp1 φ) (.inl .hyp)))
        (.exElim (.weak h') fun φ => .iffMpr (A.elim .hyp i) (.mp (.allElim .hyp1 φ) (.inr .hyp)))))
    (.lift Γ (hc.all _))


/-- A formula that does not contain the argument, given a function of type ρ that always holds and one that
    never does. -/
theorem rep_const (htop : QThmWith S Ax (A.rep fun _ => QF.verum))
    (hbot : QThmWith S Ax (A.rep fun _ => .neg QF.verum)) (p : QF V) :
    Der S Ax Γ (A.rep fun _ => p) :=
  .byCases
    (A.rep_congr (χ := fun _ => QF.verum)
      (fun _ => .iffIntro (.thm (QL.t2_11 _)) .hyp1) (.lift _ htop))
    (A.rep_congr (χ := fun _ => .neg QF.verum)
      (fun _ => .iffIntro (.absurd .hyp .hyp1) (.absurd (.thm (QL.t2_11 _)) .hyp)) (.lift _ hbot))
end Arity

/-! ## Functions generated from a class of functions -/

/-- χ is obtained from functions of the class L, and formulas not containing the argument, by ∼, ∨ and
    (t), t of any type. In the case of (t) the constructions for different t may differ, and no common
    finite bound on them is required. -/
inductive Generated {ι : Type} (L : (ι → QF V) → Prop) : (ι → QF V) → Prop where
  | leaf {χ : ι → QF V} : L χ → Generated L χ
  | const (p : QF V) : Generated L fun _ => p
  | neg {χ : ι → QF V} : Generated L χ → Generated L fun i => .neg (χ i)
  | or {χ χ' : ι → QF V} : Generated L χ → Generated L χ' → Generated L fun i => .or (χ i) (χ' i)
  | all {τ : Ty} {G : V τ → ι → QF V} : (∀ t, Generated L (G t)) → Generated L fun i => .all fun t => G t i

/-- An induction on `Generated`. Assume the alternative axiom for type ρ; for each member of L, a function of
    type ρ formally equivalent to it and one formally equivalent to its negation; and the same for p ∨ ∼p. Then
    for each χ generated from L there is a function of type ρ formally equivalent to χ, and one formally
    equivalent to ∼χ. -/
theorem Arity.rep_generated {ρ : Ty} {ι : Type} {A : Arity V ρ ι} (hc : A.Combines S Ax) {L : (ι → QF V) → Prop}
    (hL : ∀ χ, L χ → QThmWith S Ax (A.rep χ) ∧ QThmWith S Ax (A.rep fun i => .neg (χ i)))
    (htop : QThmWith S Ax (A.rep fun _ => QF.verum))
    (hbot : QThmWith S Ax (A.rep fun _ => .neg QF.verum)) {χ : ι → QF V} (h : Generated L χ) :
    QThmWith S Ax (A.rep χ) ∧ QThmWith S Ax (A.rep fun i => .neg (χ i)) := by
  induction h with
  | leaf h => exact hL _ h
  | const p => exact ⟨rep_const (Γ := []) htop hbot p, rep_const (Γ := []) htop hbot (.neg p)⟩
  | neg _ ih =>
    exact ⟨ih.2, A.rep_congr (Γ := []) (fun _ => .iffIntro (.mp (.thm (QL.t2_14 _)) .hyp)
      (.mp (.thm (QL.t2_12 _)) .hyp)) ih.1⟩
  | or _ _ ih1 ih2 =>
    exact ⟨rep_or (Γ := []) hc ih1.1 ih2.1, A.rep_congr (Γ := []) (fun _ => .iffIntro
      (.andIntro (.negIntro (.absurd (.inl .hyp) .hyp1)) (.negIntro (.absurd (.inr .hyp) .hyp1)))
      (.negIntro (.orElim .hyp (.absurd .hyp (.left .hyp2)) (.absurd .hyp (.right .hyp2)))))
      (rep_and (Γ := []) hc ih1.2 ih2.2)⟩
  | all _ ih =>
    exact ⟨rep_all (Γ := []) hc fun t => (ih t).1, A.rep_congr (Γ := []) (fun _ => .iffIntro
      (.byContra (.absurd (.allIntro fun t => .byContra (.absurd (.exIntro t .hyp) .hyp1)) .hyp1))
      (.exElim .hyp fun t => .negIntro (.absurd (.allElim .hyp t) .hyp1)))
      (rep_ex (Γ := []) hc fun t => (ih t).2)⟩

/-- Given the alternative axiom, arguments with decidable equality, and a function of type ρ with the truth
    table of every Boolean function of them (for comprehension: an exotic term, `boolFormula`), every χ has
    a formally equivalent function of type ρ: arguments that are different Lean values are then told apart by
    some function of type ρ, so every χ respects agreement. -/
theorem Arity.rep_of_bool {ρ : Ty} {ι : Type} {A : Arity V ρ ι} (hc : A.Combines S Ax) [DecidableEq ι]
    (hb : ∀ g : ι → Bool, QThmWith S Ax (A.rep fun i => cond (g i) QF.verum (.neg QF.verum)))
    (χ : ι → QF V) : QThmWith S Ax (A.rep χ) :=
  rep_of_respects (Γ := []) hc fun i j =>
    if hij : i = j then by
      subst hij; exact .thm (.mp (QL.t2_08 (χ i)) (QL.t2_02 _ _))
    else by
      have h := respects_of_rep (Γ := []) (hb fun k => decide (k = i)) i j
      have ei : decide (i = i) = true := decide_eq_true rfl
      have ej : decide (j = i) = false := decide_eq_false fun e => hij e.symm
      rw [ei, ej] at h
      exact show Der S Ax [χ i, A.agree i j] (χ j) from
        .absurd (.thm (QL.t2_11 _)) (.mp (.mp (.weak (.weak h)) .hyp1) (.thm (QL.t2_11 _)))

/-! ## Functions of one variable, and of two -/

/-- `CombAx1` is the alternative axiom for the predicative functions of an `a`. -/
theorem combines_one (h : ∀ p, CombAx1 p → Ax p) (a : Ty) : (Arity.one a 0 : Arity V _ _).Combines S Ax :=
  ⟨fun f => .ax (h _ (.all f)), fun f => .ax (h _ (.some f))⟩
/-- `CombAx2` is that for the predicative functions of an `a` and a `b`. -/
theorem combines_two (h : ∀ p, CombAx2 p → Ax p) (a b : Ty) :
    (Arity.two a b 0 : Arity V _ _).Combines S Ax :=
  ⟨fun f => .ax (h _ (.all f)), fun f => .ax (h _ (.some f))⟩

/-- **✱12·1 under the alternative axiom.** In every system that has it, ✱12·1 for χ and `(x)(y) : x = y . ⊃ . χx
    ⊃ χy` (the universal closure of ✱13·101 for χ, with ✱13·01's identity) are provably equivalent. No
    comprehension is used. -/
theorem comb_red1_iff_ident (h : ∀ p, CombAx1 p → Ax p) {a : Ty} (χ : V a → QF V) :
    QThmWith S Ax (iff (ex (τ := Ty.pred1 a) fun f => fiff χ fun x => .app1 f x)
      (.all fun x => .all fun y => imp (ident x y) (imp (χ x) (χ y)))) :=
  show Der S Ax [] _ from .iffIntro
    (.allIntro fun x => .allIntro fun y => Arity.respects_of_rep (A := Arity.one a 0) .hyp x y)
    (Arity.rep_of_respects (combines_one h a) fun x y =>
      ((Der.hyp (p := .all fun x => .all fun y => imp (ident x y) (imp (χ x) (χ y)))).allElim x).allElim y)

/-- Every predicative function of two variables that holds of x, y holds of z, w. -/
@[reducible] def agree2 {a b : Ty} (x : V a) (y : V b) (z : V a) (w : V b) : QF V :=
  .all (τ := Ty.pred2 a b) fun φ => imp (.app2 φ x y) (.app2 φ z w)

/-- The same for two variables: with `CombAx2`, ✱12·11 for χ is provably equivalent to χ respecting
    agreement in all predicative functions of two variables. -/
theorem comb_red2_iff_agree2 (h : ∀ p, CombAx2 p → Ax p) {a b : Ty} (χ : V a → V b → QF V) :
    QThmWith S Ax (iff
      (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (χ x y) (.app2 f x y))
      (.all fun x => .all fun y => .all fun z => .all fun w =>
        imp (agree2 x y z w) (imp (χ x y) (χ z w)))) :=
  show Der S Ax [] _ from .iffIntro
    (.allIntro fun x => .allIntro fun y => .allIntro fun z => .allIntro fun w =>
      Arity.respects_of_rep (A := Arity.two a b 0) (χ := fun i => χ i.1 i.2) .hyp (x, y) (z, w))
    (Arity.rep_of_respects (combines_two h a b) (χ := fun i => χ i.1 i.2) fun i j =>
      ((((Der.hyp (p := .all fun x => .all fun y => .all fun z => .all fun w =>
        imp (agree2 x y z w) (imp (χ x y) (χ z w)))).allElim i.1).allElim i.2).allElim j.1).allElim j.2)

/-- **Closure under universal quantification of functions already represented section by section.** In every
    system with the alternative axiom: if for every t some predicate is formally equivalent to G(t, x̂), then
    some predicate is formally equivalent to (t) . G(t, x̂). The type of t is arbitrary, and no comprehension
    is used. (Compare p. 61, "the order of a non-predicative function can be lowered by one"; no orders are
    compared here.) -/
theorem comb_lower_all (h : ∀ p, CombAx1 p → Ax p) {a τ : Ty} {G : V τ → V a → QF V}
    (hG : ∀ t, QThmWith S Ax (ex (τ := Ty.pred1 a) fun f => fiff (G t) fun x => .app1 f x)) :
    QThmWith S Ax (ex (τ := Ty.pred1 a) fun f => fiff (fun x => .all fun t => G t x) fun x => .app1 f x) :=
  Arity.rep_all (Γ := []) (combines_one h a) hG

/-- The same for (∃t) . G(t, x̂). -/
theorem comb_lower_ex (h : ∀ p, CombAx1 p → Ax p) {a τ : Ty} {G : V τ → V a → QF V}
    (hG : ∀ t, QThmWith S Ax (ex (τ := Ty.pred1 a) fun f => fiff (G t) fun x => .app1 f x)) :
    QThmWith S Ax (ex (τ := Ty.pred1 a) fun f => fiff (fun x => ex fun t => G t x) fun x => .app1 f x) :=
  Arity.rep_ex (Γ := []) (combines_one h a) hG

/-! ## With comprehension -/

/-- Each of the four styles admits the negation of what it admits. -/
theorem adm1_neg (P : PredReading) (R : RealReading) {a : Ty} {k : Nat} {ψ : V a → QF V}
    (h : (Style.of P R).adm1 k ψ) : (Style.of P R).adm1 k fun x => .neg (ψ x) := by
  cases P <;> cases R
  · exact fun x => ⟨.neg (h x).1, fun hk => .neg ((h x).2 hk)⟩
  · exact fun x => ⟨.neg (h x).1, fun hk => .neg ((h x).2 hk)⟩
  · exact fun x => .neg (h x)
  · exact fun x => .neg (h x)

/-- The same for two arguments. -/
theorem adm2_neg (P : PredReading) (R : RealReading) {a b : Ty} {k : Nat} {ψ : V a → V b → QF V}
    (h : (Style.of P R).adm2 k ψ) : (Style.of P R).adm2 k fun x y => .neg (ψ x y) := by
  cases P <;> cases R
  · exact fun x y => ⟨.neg (h x y).1, fun hk => .neg ((h x y).2 hk)⟩
  · exact fun x y => ⟨.neg (h x y).1, fun hk => .neg ((h x y).2 hk)⟩
  · exact fun x y => .neg (h x y)
  · exact fun x y => .neg (h x y)

/-- **✱12·1 for generated functions**, in the system with comprehension and without ✱12·1, ✱12·11 of each of the
    four styles: with the alternative axiom, ✱12·1 is a theorem for every χ obtained by ∼, ∨ and (t) from
    functions that the style admits as predicative and formulas not containing the argument. The four statements
    start from what each style admits, so the class of χ need not be the same in two of them. Comprehension is
    used at those functions, their negations, and p ∨ ∼p and its negation. In the matrix styles the functions
    admitted are matrices ("A function is said to be predicative when it is a matrix", p. 172) that pass the
    order check. -/
theorem red1_of_generated (P : PredReading) (R : RealReading) (h : ∀ p, CombAx1 p → Ax p) {a : Ty}
    {χ : V a → QF V} (hχ : Generated ((Style.of P R).adm1 0) χ) :
    QThmWith (Sys.predicative (Style.of P R)) Ax
      (ex (τ := Ty.pred1 a) fun f => fiff χ fun x => .app1 f x) :=
  (Arity.rep_generated (combines_one h a) (L := (Style.of P R).adm1 0)
    (fun ψ hψ => ⟨.base (comprehension1 ψ hψ), .base (comprehension1 _ (adm1_neg P R hψ))⟩)
    (.base (comprehension1 _ (adm1_boolFormula P R 0 fun _ => true)))
    (.base (comprehension1 _ (adm1_boolFormula P R 0 fun _ => false))) hχ).1

/-- The same for two variables: with `CombAx2`, ✱12·11. -/
theorem red2_of_generated (P : PredReading) (R : RealReading) (h : ∀ p, CombAx2 p → Ax p) {a b : Ty}
    {χ : V a → V b → QF V}
    (hχ : Generated (fun ψ : V a × V b → QF V => (Style.of P R).adm2 0 fun x y => ψ (x, y))
      fun i => χ i.1 i.2) :
    QThmWith (Sys.predicative (Style.of P R)) Ax
      (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (χ x y) (.app2 f x y)) :=
  (Arity.rep_generated (combines_two h a b)
    (L := fun ψ : V a × V b → QF V => (Style.of P R).adm2 0 fun x y => ψ (x, y))
    (fun ψ hψ => ⟨.base (comprehension2 (fun x y => ψ (x, y)) hψ),
      .base (comprehension2 _ (adm2_neg P R hψ))⟩)
    (.base (comprehension2 _ (adm2_boolFormula P R 0 fun _ _ => true)))
    (.base (comprehension2 _ (adm2_boolFormula P R 0 fun _ _ => false))) hχ).1

/-- An example of p. 54: "φ!x implies φ!a with all possible values of φ" is generated, in the two styles of
    the p. 55 reading of real variables, which admit φ!x̂ as predicative for each φ. It is of order one above
    the lowest, and it is x = a by ✱13·01. -/
theorem check_generated_identity_p54 (P : PredReading) {a : Ty} (y : V a) :
    Generated ((Style.of P .ownOrder).adm1 0) fun x => .all (τ := Ty.pred1 a) fun φ =>
      imp (.app1 φ x) (.app1 φ y) :=
  .all fun φ => .or (.neg (.leaf (by
    cases P
    · exact fun _ => ⟨.app1 (Nat.le_refl _), fun _ => .app1⟩
    · exact fun _ => .app1 (Nat.le_refl _)))) (.const _)

/-- Not among the functions the styles admit as predicative: g x̂, for g a second-order function variable of
    individuals, given an individual variable. -/
theorem check_leaf_refused (P : PredReading) (R : RealReading) (g : V (.fn1 .ind 1)) (x : V .ind) :
    ¬ (Style.of P R).adm1 (V := V) (a := .ind) 0 fun x => .app1 g x := fun h => by
  cases adm1_lvl P R _ h x with
  | app1 h => exact absurd h (by decide)

/-- With comprehension and the alternative axiom, in each of the four styles, ✱12·1 is a theorem for every χ
    at a variable family whose variables of x's type have decidable equality. By an exotic term, so a fact
    about the encoding and not about PM: see the module docstring. -/
theorem red1_of_comb_dec (P : PredReading) (R : RealReading) (h : ∀ p, CombAx1 p → Ax p) {a : Ty}
    [DecidableEq (V a)] (χ : V a → QF V) :
    QThmWith (Sys.predicative (Style.of P R)) Ax
      (ex (τ := Ty.pred1 a) fun f => fiff χ fun x => .app1 f x) :=
  Arity.rep_of_bool (A := Arity.one a 0) (combines_one h a)
    (fun g => .base (comprehension1 _ (adm1_boolFormula P R 0 g))) χ

/-- The same for ✱12·11, with `CombAx2`. -/
theorem red2_of_comb_dec (P : PredReading) (R : RealReading) (h : ∀ p, CombAx2 p → Ax p) {a b : Ty}
    [DecidableEq (V a)] [DecidableEq (V b)] (χ : V a → V b → QF V) :
    QThmWith (Sys.predicative (Style.of P R)) Ax
      (ex (τ := Ty.pred2 a b) fun f => .all fun x => .all fun y => iff (χ x y) (.app2 f x y)) :=
  Arity.rep_of_bool (A := Arity.two a b 0) (combines_two h a b)
    (fun g => .base (comprehension2 _ (adm2_boolFormula P R 0 fun x y => g (x, y)))) fun i => χ i.1 i.2

/-- At a variable family whose variables of every type have decidable equality, in each of the four styles,
    the system with comprehension and the alternative axiom, for one variable and for two (`CombAx`), proves
    exactly what the full system proves. -/
theorem comb_iff_red_dec (P : PredReading) (R : RealReading) [∀ τ, DecidableEq (V τ)] (p : QF V) :
    QThmWith (Sys.predicative (Style.of P R)) CombAx p ↔ QThm (Sys.full (Style.of P R)) p :=
  ⟨qthm_of_comb true _, fun h => ((qthmWith_red_iff true (Style.of P R) p).mpr h).trans
    (fun _ h => .base h) fun _ h => match h with
      | .one φ => red1_of_comb_dec P R (fun _ h => .inl h) φ
      | .two φ => red2_of_comb_dec P R (fun _ h => .inr h) φ⟩

/-! ## Without comprehension -/

/-- The alternative axiom is true in `ordStruct` (PM/Models/Finite.lean): its predicative functions are the
    constants, and a combination or disjunction of constants is a constant. -/
theorem combAx_ordStruct {p : QF ordStruct.den} (h : CombAx p) : p.evalS ordStruct = true :=
  match h with
  | .inl (.all f) => evalS_rep1 ordStruct (allPreds f)
      (Sh.all .bool fun c => !((f c).evalS ordStruct) || c) fun _ => rfl
  | .inl (.some f) => evalS_rep1 ordStruct (somePred f)
      (!(Sh.all .bool fun c => !(!(!((f c).evalS ordStruct) || !c)))) fun _ => rfl
  | .inr (.all f) => evalS_rep2 ordStruct (allPreds2 f)
      (Sh.all .bool fun c => !((f c).evalS ordStruct) || c) fun _ _ => rfl
  | .inr (.some f) => evalS_rep2 ordStruct (somePred2 f)
      (!(Sh.all .bool fun c => !(!(!((f c).evalS ordStruct) || !c)))) fun _ _ => rfl

/-- **Without comprehension the alternative axiom does not give ✱12·1**, whatever the style: ✱12·1 for a
    second-order function variable g of individuals is not a theorem of ✱1–✱11 with the alternative axiom
    (for one variable and for two), as a schema uniform in the variable family and g. In `ordStruct` every
    truth table is a second-order function. -/
theorem not_comb_12_1 (st : (V : Ty → Type) → Style V) :
    ¬ ∀ (V : Ty → Type) (g : V (.fn1 .ind 1)), QThmWith (Sys.base (st V)) CombAx
      (ex (τ := Ty.pred1 .ind) fun f => fiff (fun x => .app1 g x) fun x => .app1 f x) :=
  fun h => Bool.noConfusion <| Eq.trans (b := QF.evalS ordStruct _) rfl <|
    qthmWith_sound ordStruct (fun _ h => qsound_base ordStruct rfl rfl h) (fun _ h => combAx_ordStruct h)
      (h ordStruct.den ((false, true) : Bool × Bool))

/-- PM's alternative axiom, stated for one variable, does not give ✱12·11 without comprehension, as a schema
    uniform in the variable family and φ: in the structure whose functions of one argument are all truth
    tables and whose functions of two are the constants. -/
theorem not_comb1_12_11 (st : (V : Ty → Type) → Style V) :
    ¬ ∀ (V : Ty → Type) (φ : V .ind → V .ind → QF V), QThmWith (Sys.base (st V)) CombAx1
      (ex (τ := Ty.pred2 .ind .ind) fun f => .all fun x => .all fun y => iff (φ x y) (.app2 f x y)) :=
  fun h => Bool.noConfusion <|
    (tableStruct_not_rep2 (u₁ := fun _ => true) (u₂ := fun _ => false) (k := 0) rfl).symm.trans <|
    qthmWith_sound (tableStruct (fun _ => true) fun _ => false) (fun _ h => qsound_base _ rfl rfl h)
      (fun _ h => match h with
        | .all f => tableStruct_rep1 (u₁ := fun _ => true) (k := 0) rfl (allPreds f)
        | .some f => tableStruct_rep1 (u₁ := fun _ => true) (k := 0) rfl (somePred f))
      (h _ fun x _ => .atom "φ" [x])

/-- The alternative axiom is not a theorem of the systems without ✱12·1, ✱12·11, with comprehension
    (`c = true`) or without it, in each of the four styles, as a schema uniform in the variable family: in
    the Cohen model (PM/Models/Cohen.lean), whose individuals have decidable equality, it would give ✱12·1
    for the generic function. -/
theorem not_qthm_comb1_without_red (P : PredReading) (R : RealReading) (c : Bool) :
    ¬ ∀ (V : Ty → Type) (p : QF V), CombAx1 p → QThm (V := V) ⟨c, false, Style.of P R⟩ p :=
  fun h =>
    have : DecidableEq (Cohen.den .ind) := inferInstanceAs (DecidableEq Nat)
    Cohen.not_valid_red1_generic <| Cohen.sound (S := Sys.predicative (Style.of P R)) rfl (adm1_lvl P R)
      (adm2_lvl P R) <| QThmWith.toQThm (Ax := CombAx1)
        (fun p hp => QThm.mono (S := ⟨c, false, Style.of P R⟩) (S' := ⟨true, false, Style.of P R⟩)
          (fun _ => rfl) id (fun _ h => h) (fun _ h => h) (h Cohen.den p hp))
        (red1_of_comb_dec P R (fun _ h => h) _)

end PM

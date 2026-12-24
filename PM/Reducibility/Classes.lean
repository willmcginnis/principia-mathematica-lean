import PM.Reducibility.Extension
import PM.Models.Cohen
import PM.Models.OwnVariables
/-!
  Classes as objects, and the axiom of reducibility (Introduction pp. 60–61, ✱12 p. 173; claim B12 of
  docs/PM_CLAIMS.md).

  p. 60: "if we assume the existence of classes, the axiom of reducibility can be proved. For in that case,
  given any function φẑ of whatever order, there is a class α consisting of just those objects which satisfy
  φẑ. Hence "φx̂" is equivalent to "x belongs to α." But "x belongs to α" is a statement containing no apparent
  variable, and is therefore a predicative function of x."

  This claim is proved in PM/Reducibility/ClassTypes.lean, over types that include types of classes. It is not
  stated here, because we found no faithful statement of its assumption over the types of
  PM/Quant.lean. The assumption is that, "given any function φẑ of whatever order, there is a class α
  consisting of just those objects which satisfy φẑ" (p. 60). PM adds that, "assuming that there is such an
  entity as the class α", the statement that x belongs to it "is of the first order, since it involves no
  allusion to a variable function", and that, "if there are classes, they must be something radically
  different from individuals" (p. 173). That classes are not functions either is our reading.
  `Ty` has individuals and functions and no other type, and PM's own classes (✱20) are incomplete symbols.
  Two stand-ins over these types were tried:
  - a predicative function α!x̂ of the x's, with "x belongs to α" for α!x: the assumption is then ✱12·1 itself,
    letter for letter, and there is nothing to prove;
  - an object of some type c, with "x belongs to α" for a formula ε(x, α). `ClassAx ε` states that for every
    function there is an object with the required members. It leaves open whether, for each such object, "x
    belongs to α" is formally equivalent to a predicative function of x, the further step of PM's argument.
    Given both as hypotheses, ✱12·1 follows (`red1_of_classAx`): this is the part of the argument that can be
    checked over the present types, and it does not show that the two hypotheses can hold together.
  About the second stand-in two things are proved. Suppose x is an individual, α has type c and ε is a real
  variable for a relation. If, given an individual variable, one of the four styles admits ε(x̂, α) as a
  predicative function of x, then c is the type of individuals (`class_type_eq_ind`); this is a necessary
  condition. And if c is the type of the members, whatever formula ε is, `ClassAx ε` proves every formula, by
  the function ∼ε(x̂, x̂) (`classAx_inconsistent`; Russell's contradiction); it then gives ✱12·1 only
  because it gives everything. For x a function of type a, the types c other than a are not examined.
  PM/Reducibility/ClassTypes.lean adds types of classes to those of `Ty` and "belongs to" to the formulas of
  `QF`. Page 61 mentions "the contradictions, which
  require a more complicated treatment if classes are assumed". Every declaration here uses no axiom.
-/
namespace PM
open QF

variable {V : Ty → Type}

/-- "Given any function φẑ of whatever order, there is a class α consisting of just those objects which
    satisfy φẑ" (p. 60), with objects of type c for classes and the formula ε(x, α) for "x belongs to α":
    (∃α) : φx . ≡ₓ . ε(x, α). -/
inductive ClassAx {a c : Ty} (ε : V a → V c → QF V) : QF V → Prop where
  | intro (φ : V a → QF V) : ClassAx ε (ex (τ := c) fun α => fiff φ fun x => ε x α)

/-- **The conditional part of the argument of p. 60**, for one variable. Suppose that for every function φẑ
    there is an α with φx . ≡ₓ . ε(x, α) (`ClassAx ε`, among the primitive propositions), and that for each α
    some predicative function is formally equivalent to "x̂ belongs to α", that is to ε(x̂, α). Then ✱12·1 is a
    theorem for every φ. Both suppositions are hypotheses here. PM infers the second from the absence of
    an apparent variable in "x belongs to α". The theorem does not show that the two can hold together in a
    consistent system; where c = a, the first alone proves every formula (`classAx_inconsistent`). -/
theorem red1_of_classAx {S : Sys V} {Ax : QF V → Prop} {a c : Ty} (ε : V a → V c → QF V)
    (hcls : ∀ p, ClassAx ε p → Ax p)
    (hpred : ∀ α, QThmWith S Ax (ex (τ := Ty.pred1 a) fun f => fiff (fun x => ε x α) fun x => .app1 f x))
    (φ : V a → QF V) : QThmWith S Ax (ex (τ := Ty.pred1 a) fun f => fiff φ fun x => .app1 f x) :=
  show Der S Ax [] _ from .exElim (.ax (hcls _ (.intro φ))) fun α =>
    (Arity.one a 0).rep_congr (fun x => .allElim .hyp x) (.lift _ (hpred α))

/-- If classes of objects of type `a` are themselves objects of type `a`, whatever the type and the formula
    ε, the assumption proves every formula: take ∼ε(x, x) for φx. -/
theorem classAx_inconsistent {S : Sys V} {a : Ty} (ε : V a → V a → QF V) (p : QF V) :
    QThmWith S (ClassAx ε) p :=
  Der.exElim (Γ := []) (.ax (.intro fun x => .neg (ε x x))) fun α =>
    have e : Der S (ClassAx ε) [_] (iff (.neg (ε α α)) (ε α α)) :=
      .allElim (φ := fun x => iff (.neg (ε x x)) (ε x α)) .hyp α
    have hn : Der S (ClassAx ε) [_] (.neg (ε α α)) :=
      .negIntro (.iffMpr (.weak e) .hyp)
    .absurd (.iffMp e hn) hn

/-- Let ε be a real variable for a relation of an individual and an object of type c. If one of the four
    styles admits ε(x̂, α), "x belongs to α", as a predicative function of x (given an individual variable),
    then c is the type of individuals. -/
theorem class_type_eq_ind (P : PredReading) (R : RealReading) {c : Ty} {k : Nat} (ε : V (.fn2 .ind c k))
    (α : V c) (x : V .ind) (h : (Style.of P R).adm1 (V := V) (a := .ind) 0 fun x => .app2 ε x α) :
    c = .ind := by
  cases adm1_lvl P R _ h x with
  | app2 h =>
    have h0 : c.ord ≤ 0 := Nat.le_trans (le_max_right' 0 c.ord)
      (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ k) h))
    cases c with
    | ind => rfl
    | fn1 a j => exact absurd (Nat.lt_of_lt_of_le (Ty.ord_fn1_pos a j) h0) (Nat.lt_irrefl 0)
    | fn2 a b j => exact absurd (Nat.lt_of_lt_of_le (Ty.ord_fn2_pos a b j) h0) (Nat.lt_irrefl 0)

end PM

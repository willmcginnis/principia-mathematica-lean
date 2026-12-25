import PM.WithoutRed.TwoSteps.Command
import PM.Star43
/-!
  The signs R∗, Pot‘R, Potid‘R, R_po and R_ts, relations and classes being applied as ✱20·01 and ✱21·01 say.

  In PM/WithoutRed/OneStep/Powers.lean the functions that define these signs are formed with raw letters. Here they are formed with PM's signs: membership,
  "R holds between x and y" and "T is S | R" are of what a function gives, not of the function. Each is given, for every R, if the sums of classes of relations
  between individuals and of relations between such relations are (`HU`, `HB`).
-/
namespace PM
namespace WithoutRed
open QF
open PM.Arg (Sym)
abbrev kInd : PM.Arg := .ind .ind
abbrev kRel : PM.Arg := .rel kInd kInd
section
variable {V : Ty → Type}
/-- μ is hereditary with respect to the relation N -/
@[reducible] def Hered {k : PM.Arg} (N : Sym V k → Sym V k → QF V) (μ : Sym V (.cls k)) : QF V :=
  symAll fun z : Sym V k => symAll fun w : Sym V k => imp (QF.and (symMem z μ) (N z w)) (symMem w μ)
/-- u is in the field of R -/
@[reducible] def InField (R : Sym V kRel) (u : Sym V kInd) : QF V := symEx fun v : Sym V kInd => .or (symHolds u R v) (symHolds v R u)
/-- P ∈ Pot‘R, with E = R (✱91·13); P ∈ Potid‘R, with E = I↾C‘R -/
@[reducible] def Powers (R E P : Sym V kRel) : QF V :=
  symAll fun μ : Sym V (.cls kRel) => imp (QF.and (Hered (fun S T => T =ₖ S ❘ₖ R) μ) (symMem E μ)) (symMem P μ)
/-- I↾C‘R -/
@[reducible] def IdField (R : Sym V kRel) : Sym V kRel := fun x y => QF.and (x =ₖ y) (InField R y)
end
/-- R∗ (✱90·01) is given. -/
@[reducible] def AncestralGiven (V : Ty → Type) (R : V kRel.ty) : QF V := symGiven (k := kRel) fun x y => QF.and (InField (PM.Arg.app kRel R) x)
  (symAll fun μ : Sym V (.cls kInd) => imp (QF.and (Hered (fun z w => symHolds z (PM.Arg.app kRel R) w) μ) (symMem x μ)) (symMem y μ))
/-- Pot‘R is given, -/
@[reducible] def PotGiven (V : Ty → Type) (R : V kRel.ty) : QF V := symGiven (k := .cls kRel) fun P => Powers (PM.Arg.app kRel R) (PM.Arg.app kRel R) P
/-- and Potid‘R, -/
@[reducible] def PotidGiven (V : Ty → Type) (R : V kRel.ty) : QF V := symGiven (k := .cls kRel) fun P => Powers (PM.Arg.app kRel R) (IdField (PM.Arg.app kRel R)) P
/-- and R_po, `(∃S) . S ∈ Pot‘R . xSy` (✱91·05), -/
@[reducible] def PoGiven (V : Ty → Type) (R : V kRel.ty) : QF V := symGiven (k := kRel) fun x y =>
  symEx fun S : Sym V kRel => QF.and (Powers (PM.Arg.app kRel R) (PM.Arg.app kRel R) S) (symHolds x S y)
/-- and R_ts, that is `(|R)∗` (✱91·02). -/
@[reducible] def TsGiven (V : Ty → Type) (R : V kRel.ty) : QF V := symGiven (k := .rel kRel kRel) fun P Q =>
  QF.and (symEx fun U : Sym V kRel => .or (P =ₖ U ❘ₖ PM.Arg.app kRel R) (U =ₖ P ❘ₖ PM.Arg.app kRel R))
    (symAll fun μ : Sym V (.cls kRel) => imp (QF.and (Hered (fun S T => T =ₖ S ❘ₖ PM.Arg.app kRel R) μ) (symMem P μ)) (symMem Q μ))
end WithoutRed
end PM
open PM PM.WithoutRed PM.WithoutRed.Sem
given_by_sums AncestralGiven
given_by_sums PotGiven
given_by_sums PotidGiven
given_by_sums PoGiven
given_by_sums TsGiven

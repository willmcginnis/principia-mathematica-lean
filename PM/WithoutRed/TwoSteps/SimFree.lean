import PM.WithoutRed.TwoSteps.SimForms
import PM.WithoutRed.GivesSimilar
/-!
  Each of the 28 propositions of ✱73 that turn on "sm" gives the printed sign, with no premiss (PM/WithoutRed/GivesSimilar.lean has it for ✱73·26, ✱73·27 and ✱73·44 with one). For where identity between individuals is not
  given, the printed sign is given of itself (`OrSm_free`); and so it is where there is no individual (`OrUnit_free`).

  From the printed sign, identity being given, "sm" written out is given (`simF_of_printed_identity`).
-/
namespace PM.WithoutRed
open QF
@[reducible] def Free (V : Ty → Type) : QF V := T
theorem Sem.free_iff {M : PStruct} : M.holds (Free M.den) ↔ True := ⟨fun _ => trivial, fun _ h => h.2 h.1⟩
@[reducible] def OrSm (V : Ty → Type) : QF V := .or (IdentGiven V) (Printed V)
/-- there is an individual b, and the class of what is identical with b is given -/
@[reducible] def UnitGiven (V : Ty → Type) : QF V := QF.ex fun b : V .ind => QF.ex fun a : V (Ty.pred1 .ind) => .all fun x => iff (AnyKind.EqI x b) (.app1 a x)
@[reducible] def OrUnit (V : Ty → Type) : QF V := .or (UnitGiven V) (Printed V)
end PM.WithoutRed
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed PM.WithoutRed.Sem SymbolReader
elab "rawClass% " t:term : term => rawTerm kC t
/-- `given_free c by t by t'`: the formula c in every system with the grants of page 57; t where identity is given, t' where it is not; name `c_free` -/
elab "given_free " c:ident " by " t:tacticSeq " by " t':tacticSeq : command => do
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  big do record (k.appendAfter "_free") (← withProofG ``PM.WithoutRed.Free ``PM.WithoutRed.Sem.free_iff k t t' 5) "It holds in every system with the grants of page 57."
end FoSearch
open PM PM.WithoutRed PM.WithoutRed.Sem
given_free OrSm by (exact Or.inl ⟨i, fun x y => (forall_congr' fun _ => (Read.imp.trans (imp_congr Read.app1 Read.app1)).symm).trans (hi x y).symm⟩) by (exact Or.inr (bares_given ‹Good _›))
given_free OrUnit by (
  by_cases e : ∃ _ : (ofLetters V ap1 ap2).den Ty.ind, True
  · obtain ⟨b, _⟩ := e
    have id (x y : (ofLetters V ap1 ap2).den Ty.ind) := (forall_congr' fun _ => (Read.imp.trans (imp_congr Read.app1 Read.app1)).symm).trans (hi x y).symm
    obtain ⟨a, ha⟩ := rawClass% fun u => (ofLetters V ap1 ap2).ap2 i u b
    exact Or.inl ⟨b, a, fun x => ⟨fun h => (ha x).mpr ((id x b).mp h.2), fun h => ⟨⟨i, id⟩, (id x b).mpr ((ha x).mp h)⟩⟩⟩
  · obtain ⟨z, hz⟩ : ∃ z : (ofLetters V ap1 ap2).den (Ty.pred2 (Ty.pred1 .ind) (Ty.pred1 .ind)), ∀ α β, (ofLetters V ap1 ap2).ap2 z α β ↔ True := rawRelC% fun _ _ => True
    obtain ⟨r, _⟩ := rel% fun _ _ => False
    exact Or.inr (simG_of ‹Good _› ⟨z, fun α β => ⟨fun _ => (hz α β).mpr trivial, fun _ => ⟨r, ⟨⟨fun w => (e ⟨w, trivial⟩).elim, fun w => (e ⟨w, trivial⟩).elim⟩, fun u => (e ⟨u, trivial⟩).elim⟩, fun u => (e ⟨u, trivial⟩).elim⟩⟩⟩)) by (exact Or.inr (bares_given ‹Good _›))
given_by_identity BackSimF by (exact fun h => simR_of ‹Good _› h) by (exact absurd s ‹_›)

namespace PM.WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}
/-- either identity between individuals is given, or the printed sign is -/
theorem identity_or_printed (hS : Presupposes .presupposed S) : QThm S (.or (IdentGiven V) (SimGiven V)) := QThm.mp T_thm (OrSm_free hS)
theorem eqI_of_ident {e : QF V} {R : V (Ty.pred2 .ind .ind)} (i : FollowsFrom S e (IdentGiven V)) (r : FollowsFrom S e (.all fun x => .all fun y => iff (AnyKind.Idn x y) (.app2 R x y))) :
    FollowsFrom S e (.all fun x => .all fun y => iff (AnyKind.EqI x y) (.app2 R x y)) :=
  .all_i fun x => .all_i fun y => .iff_i (.imp_i fun _ l q => .to (((r.mono' l).at_ x).at_ y) q.r) (.imp_i fun _ l q => .and_i (i.mono' l) (.back (((r.mono' l).at_ x).at_ y) q))
/-- ✱73·26 for all its letters gives the printed sign, -/
theorem printed_of_73_26 (hS : Presupposes .presupposed S) (h : ∀ (R : V (PM.Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (PM.Arg.cls (.ind .ind)).ty), QThm S (pmForm% q73_26 S R β)) : QThm S (SimGiven V) :=
  have n : QThm S (ex fun β : V (Ty.pred1 .ind) => Nowhere1 β) := given% hS (.cls (.ind .ind)) fun _ => .neg T
  FollowsFrom.done (.or_e (.of (identity_or_printed hS)) (fun _ _ i => .ex_e i fun _ R l r => .ex_e (.of n) fun _ β l' b =>
    .mp (.mp (.mp (.mp (.of (gives_73_26 hS R β)) (.of (h R β))) ((i.mono' l).mono' l')) (eqI_of_ident ((i.mono' l).mono' l') (r.mono' l'))) b) fun _ _ p => p)
/-- so does ✱73·27, -/
theorem printed_of_73_27 (hS : Presupposes .presupposed S) (h : ∀ (R : V (PM.Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (PM.Arg.cls (.ind .ind)).ty), QThm S (pmForm% q73_27 S R β)) : QThm S (SimGiven V) :=
  have n : QThm S (ex fun β : V (Ty.pred1 .ind) => Nowhere1 β) := given% hS (.cls (.ind .ind)) fun _ => .neg T
  FollowsFrom.done (.or_e (.of (identity_or_printed hS)) (fun _ _ i => .ex_e i fun _ R l r => .ex_e (.of n) fun _ β l' b =>
    .mp (.mp (.mp (.mp (.of (gives_73_27 hS R β)) (.of (h R β))) ((i.mono' l).mono' l')) (eqI_of_ident ((i.mono' l).mono' l') (r.mono' l'))) b) fun _ _ p => p)
/-- and ✱73·44. -/
theorem printed_of_73_44 (hS : Presupposes .presupposed S) (h : ∀ α β : V (PM.Arg.cls (.ind .ind)).ty, QThm S (pmForm% q73_44 S α β)) : QThm S (SimGiven V) :=
  FollowsFrom.done (.or_e (.of (QThm.mp T_thm (OrUnit_free hS))) (fun _ _ u => .ex_e u fun _ b _ r => .ex_e r fun _ a _ k =>
    .mp (.mp (.mp (.of (gives_73_44 hS a a b)) (.of (h a a))) k) k) fun _ _ p => p)
/-- Identity being given, the printed sign gives "sm" written out. -/
theorem simF_of_printed_identity (hS : Presupposes .presupposed S) : QThm S (imp (IdentGiven V) (imp (SimGiven V) (SimF V))) := qsyl identity_of_identGiven (BackSimF_of_identity hS)
end PM.WithoutRed

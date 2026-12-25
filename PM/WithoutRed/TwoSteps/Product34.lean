import PM.WithoutRed.TwoSteps.ToStar81
/-!
  The first product in PM's signs, P | Q by ✱34·01, its middle term applied by ✱21·01 (`LUh`), is given if and only if it is given for functions applied to one and the same function (`LU`), on either page (`luh_iff`).
  One type up this is not so: `LBh` is less than `LB` (Tags.lean).
-/
namespace FoSearch
open Lean
elab "indRelH% " t:term : term => tableTerm (mkApp2 (mkConst ``PM.Arg.rel) ind0 kL) t
elab "relIndH% " t:term : term => tableTerm (mkApp2 (mkConst ``PM.Arg.rel) kL ind0) t
end FoSearch
namespace PM.WithoutRed
open QF
/-- P | Q is given, for P from individuals to relations between individuals, and Q back -/
@[reducible] def LUh (V : Ty → Type) : QF V :=
  .all fun P : V (Ty.pred2 .ind (Rl .ind)) => .all fun Q : V (Ty.pred2 (Rl .ind) .ind) =>
    QF.symGiven (k := .rel (.ind .ind) (.ind .ind)) (QF.symRProd (l := .rel (.ind .ind) (.ind .ind)) (Arg.app (.rel (.ind .ind) (.rel (.ind .ind) (.ind .ind))) P) (Arg.app (.rel (.rel (.ind .ind) (.ind .ind)) (.ind .ind)) Q))
namespace Sem
@[reducible] def prodA (M : PStruct) : Prop := ∀ (P : M.den (Ty.pred2 .ind (Rl .ind))) (Q : M.den (Ty.pred2 (Rl .ind) .ind)),
  ∃ z : M.den (Rl .ind), ∀ u v : M.den .ind, Ho kI kI z u v ↔ ∃ N : M.den (Rl .ind), Ho kI kL P u N ∧ Ho kL kI Q N v
end Sem
end PM.WithoutRed
open PM PM.WithoutRed PM.WithoutRed.Sem
yields luh_of_lu : | LUr ⊢ LUh at prodA by (
  intro P Q
  obtain ⟨P', hP⟩ := rawIndRel% fun x N => Sem.Ho Sem.kI Sem.kL P x N
  obtain ⟨Q', hQ⟩ := rawRelInd% fun N x => Sem.Ho Sem.kL Sem.kI Q N x
  obtain ⟨z, hz⟩ := h1 P' Q'
  exact ⟨z, fun u v => (hz u v).symm.trans (exists_congr fun N => and_congr (hP u N) (hQ N v))⟩)
yields hu_of_luh : | LUh ⊢ HU at sumU by (
  intro lam
  obtain ⟨P, hP⟩ := indRelH% fun x N => ∃ R : Relᵢ, Sem.In kL lam R ∧ ∀ u v, N⟪u, v⟫ᵢ ↔ R⟪x, v⟫ᵢ
  obtain ⟨Q, hQ⟩ := relIndH% fun N y => N⟪y, y⟫ᵢ
  obtain ⟨z, hz⟩ := h1 P Q
  refine ⟨z, fun u v => (hz u v).trans ⟨fun ⟨N, a, b⟩ => ?_, fun ⟨R, a, b⟩ => ?_⟩⟩
  · obtain ⟨R, r, h⟩ := (hP u N).1 a
    exact ⟨R, r, (h v v).1 ((hQ N v).1 b)⟩
  · obtain ⟨N, hN⟩ := rel% fun _ w => R⟪u, w⟫ᵢ
    exact ⟨N, (hP u N).2 ⟨R, a, hN⟩, (hQ N v).2 ((hN v v).2 b)⟩)
yields cols_of_luh : | LUh ⊢ ColsF at cols by (
  intro R α
  obtain ⟨F, hF⟩ := rawIndCls% fun x β => ∃ χ : (PM.WithoutRed.ofLetters V ap1 ap2).den (Ty.pred1 .ind), (∀ t, (PM.WithoutRed.ofLetters V ap1 ap2).ap1 χ t ↔ (PM.WithoutRed.ofLetters V ap1 ap2).ap1 β t) ∧ (PM.WithoutRed.ofLetters V ap1 ap2).ap2 R x χ
  obtain ⟨P, hP⟩ := indRelH% fun x _ => (PM.WithoutRed.ofLetters V ap1 ap2).ap2 F x α
  obtain ⟨Q, hQ⟩ := relIndH% fun _ _ => ¬ False
  obtain ⟨T, _⟩ := rel% fun _ _ => False
  obtain ⟨r, hr⟩ := h1 P Q
  obtain ⟨z, hz⟩ := class% fun u => r⟪u, u⟫
  exact ⟨z, fun u => (hz u).trans ((hr u u).trans ⟨fun ⟨S, a, _⟩ => (hF u α).1 ((hP u S).1 a), fun h => ⟨T, (hP u T).2 ((hF u α).2 h), (hQ T u).2 id⟩⟩)⟩)
namespace PM.WithoutRed
theorem luh_iff {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) : QThm S (LUh V) ↔ QThm S LU :=
  ⟨fun h => (lu_iff hS).mpr ⟨QThm.mp h (hu_of_luh hS), QThm.mp h (cols_of_luh hS)⟩, fun h => QThm.mp h (luh_of_lu hS)⟩
end PM.WithoutRed

import PM.WithoutRed.TwoSteps.Command
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}
/-- κ!{x̂(xRy)} as a function of y, and κ!{ŷ(xRy)} as one of x: with ✱12·1 each is given. -/
theorem qcol [Reducibility S] (R : V (Ty.pred2 .ind .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (ex fun f : V (Ty.pred1 .ind) => .all fun y => iff (cls (fun x => .app2 R x y) fun θ => .app1 κ θ) (.app1 f y)) := q12_1 _
theorem qrow [Reducibility S] (R : V (Ty.pred2 .ind .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (ex fun f : V (Ty.pred1 .ind) => .all fun y => iff (cls (fun x => .app2 R y x) fun θ => .app1 κ θ) (.app1 f y)) := q12_1 _
end WithoutRed
end PM
open PM PM.WithoutRed PM.WithoutRed.Sem
namespace PM.WithoutRed.Sem
variable {M : PStruct} (g : Good M)
include g
theorem col_sums (h : sumU M) (R : M.den (Ty.pred2 .ind .ind)) (κ : M.den (Ty.pred1 (Ty.pred1 .ind))) :
    ∃ f : M.den (Ty.pred1 .ind), ∀ y : M.den .ind, (∃ θ : M.den (Ty.pred1 .ind), (∀ x : M.den .ind, M.ap1 θ x ↔ M.ap2 R x y) ∧ M.ap1 κ θ) ↔ M.ap1 f y := by
  obtain ⟨f, hf⟩ := big1 g h (P := fun y => ∃ θ : M.den (Ty.pred1 .ind), (∀ x : M.den .ind, M.ap1 θ x ↔ M.ap2 R x y) ∧ M.ap1 κ θ)
    (fun y y' e => exists_congr fun θ => and_congr (forall_congr' fun x => iff_congr Iff.rfl (ho_id g R (id_refl x) e)) Iff.rfl)
    (rawRelCls% fun T w => ∃ y : M.den .ind, (∃ θ : M.den (Ty.pred1 .ind), (∀ x : M.den .ind, M.ap1 θ x ↔ M.ap2 R x y) ∧ M.ap1 κ θ) ∧
      ∀ u v : M.den .ind, T⟪u, v⟫ ↔ ((u ≈ y ∨ u ε w) ∧ (v ≈ y ∨ v ε w)))
  exact ⟨f, fun y => (hf y).symm⟩
end PM.WithoutRed.Sem
by_sums qcol by (exact col_sums ‹Good _› hU R κ)
by_sums qrow by (exact have ⟨T, hT⟩ := rel% fun x y => R⟪y, x⟫; have ⟨f, hf⟩ := col_sums ‹Good _› hU T κ; ⟨f, fun y => (exists_congr fun θ => and_congr (forall_congr' fun x => iff_congr Iff.rfl (hT x y).symm) Iff.rfl).trans (hf y)⟩)

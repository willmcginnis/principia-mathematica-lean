import PM.WithoutRed.SchroederBernsteinAssigned
import PM.WithoutRed.AllTypes
/-!
  The rule on assigned functions, and ✱12·1 (docs/SCHROEDER_BERNSTEIN.md).

  The rule of PM/WithoutRed/SchroederBernsteinAssigned.lean: for every predicative F, and every c, some predicative function of x agrees
  with F!(c, x). Added to the system of the third reading (`sysWithinAssigned`) it gives the domain of every predicative relation, whatever
  the types of its terms (`assigned_domains`): (∃y) . H!(x, y) is a predicative function of H and x, since H presupposes the values of y, and
  then R is assigned for H. By PM/WithoutRed/AllTypes.lean domains are enough for ✱12·1 at every function of one argument that is written out
  with predicative letters, of whatever order (`assigned_12_1`). Whether ✱12·11 follows, or ✱12·1 for a letter for a second-order function, is
  not asked here.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {a c : Ty}
/-- If A(H, x) is granted as a function of H and x, whatever their types, then with F for H it agrees with a predicative function of x. -/
theorem assigned_form_any {A : V c → V a → QF V} (g : Rep2 (sysWithinAssigned (V := V)) A) (F : V c) : Rep1 (sysWithinAssigned (V := V)) (A F) := from_ex g fun G =>
  have sec : Rep1 (sysWithinAssigned (V := V)) fun x => .app2 G F x := .compr1 rfl _ ⟨rfl, .inr ⟨_, G, F, rfl⟩⟩
  from_ex_imp sec fun f =>
    have each : QThm (sysWithinAssigned (V := V)) (imp (QF.and (fiff2 A fun H x => .app2 G H x) (fiff (fun x => .app2 G F x) fun x => .app1 f x)) (fiff (A F) fun x => .app1 f x)) :=
      q10_11_21 fun x => of_both (qsyl (QL.t3_26 _ _) (q11_1 _ F x)) (qsyl (QL.t3_27 _ _) (q10_1 _ x)) (assigned_step _ _ _)
    QThm.mp (qsyl each (q10_24 (fun f : V (Ty.pred1 a) => fiff (A F) fun x => .app1 f x) f)) (QL.t3_3 _ _ _)
/-- The rule gives the domain of every predicative relation, whatever the types of its terms: (∃y) . H!(x, y) is granted as a function of H and x, and then R is assigned for H. -/
theorem assigned_domains : Domains (sysWithinAssigned (V := V)) := fun a b R =>
  have at_ : Apparent.presupposed.at_ (Ty.pred2 a b) b = true := show (isInd b || brings (Ty.pred2 a b) b) = true by rw [brings_right (brings_self b)]; exact Bool.or_true _
  have ok : (Apparent.presupposed.at_ (Ty.pred2 a b) b || Apparent.presupposed.at_ a b) = true := by rw [at_]; exact Bool.true_or _
  assigned_form_any (A := fun (H : V (Ty.pred2 a b)) (x : V a) => ex fun y => .app2 H x y) (rep2_within presupposes_withinAssigned _
    ⟨.neg (.all b (.neg (.app2 (.place (.s .z)) (.place (.s (.s .z))) (.place .z)))), ⟨ok, Nat.le_succ_of_le (le_max_left' _ _), .inr rfl⟩, rfl⟩) R
/-- So ✱12·1 holds in the system for every function of one argument that is written out with predicative letters (PM/WithoutRed/AllTypes.lean), whatever its order. -/
theorem assigned_12_1 (A : Frm V [a]) (hA : A.PredLetters) : Rep1 (sysWithinAssigned (V := V)) fun x => A.den (x, ()) :=
  rep1_of_domains presupposes_withinAssigned assigned_domains A hA
end
end WithoutRed
end PM

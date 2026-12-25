import PM.WithoutRed.ByForms
/-!
  What the third reading of "predicative" gives of classes and relations of individuals, as facts for the program of PM/WithoutRed/ByForms.lean
  (docs/REDUCIBILITY_MAP_RELATIONS.md): the classes and relations below are given, whatever the letters.
-/
namespace PM.WithoutRed.Given
open QF
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
include hS
abbrev C : Ty := Ty.pred1 .ind
abbrev B : Ty := Ty.pred2 .ind .ind
abbrev kC : Arg := .cls (.ind .ind)
abbrev kB : Arg := .rel (.ind .ind) (.ind .ind)
/-- the converse of R, and R | T -/
theorem converse : QThm S (.all fun R : V B => ex fun T : V B => .all fun x => .all fun y => iff (.app2 R y x) (.app2 T x y)) := q10_11 fun R => given% hS kB (fun x y => .app2 R y x)
theorem product : QThm S (.all fun R : V B => .all fun T : V B => ex fun U : V B => .all fun x => .all fun z => iff (ex fun y => QF.and (.app2 R x y) (.app2 T y z)) (.app2 U x z)) :=
  q11_11 fun R T => given% hS kB (fun x z => ex fun y => QF.and (.app2 R x y) (.app2 T y z))
/-- R ⊍ T, R ∸ T, and R with its converse domain limited to α, its domain limited to α, or both -/
theorem sum2 : QThm S (.all fun R : V B => .all fun T : V B => ex fun U : V B => .all fun x => .all fun y => iff (.or (.app2 R x y) (.app2 T x y)) (.app2 U x y)) :=
  q11_11 fun R T => given% hS kB (fun x y => .or (.app2 R x y) (.app2 T x y))
theorem less2 : QThm S (.all fun R : V B => .all fun T : V B => ex fun U : V B => .all fun x => .all fun y => iff (QF.and (.app2 R x y) (.neg (.app2 T x y))) (.app2 U x y)) :=
  q11_11 fun R T => given% hS kB (fun x y => QF.and (.app2 R x y) (.neg (.app2 T x y)))
theorem limit : QThm S (.all fun R : V B => .all fun α : V C => ex fun U : V B => .all fun x => .all fun y => iff (QF.and (.app2 R x y) (.app1 α y)) (.app2 U x y)) :=
  q11_11 fun R α => given% hS kB (fun x y => QF.and (.app2 R x y) (.app1 α y))
theorem limitL : QThm S (.all fun R : V B => .all fun α : V C => ex fun U : V B => .all fun x => .all fun y => iff (QF.and (.app1 α x) (.app2 R x y)) (.app2 U x y)) :=
  q11_11 fun R α => given% hS kB (fun x y => QF.and (.app1 α x) (.app2 R x y))
/-- α × β, D‘R, ᗡ‘R, R“α, R̆“α -/
theorem box : QThm S (.all fun α : V C => .all fun β : V C => ex fun U : V B => .all fun x => .all fun y => iff (QF.and (.app1 α x) (.app1 β y)) (.app2 U x y)) :=
  q11_11 fun α β => given% hS kB (fun x y => QF.and (.app1 α x) (.app1 β y))
theorem dom : QThm S (.all fun R : V B => ex fun α : V C => .all fun x => iff (ex fun y => .app2 R x y) (.app1 α x)) := q10_11 fun R => given% hS kC (fun x => ex fun y => .app2 R x y)
theorem cdom : QThm S (.all fun R : V B => ex fun α : V C => .all fun y => iff (ex fun x => .app2 R x y) (.app1 α y)) := q10_11 fun R => given% hS kC (fun y => ex fun x => .app2 R x y)
theorem img : QThm S (.all fun R : V B => .all fun α : V C => ex fun β : V C => .all fun x => iff (ex fun y => QF.and (.app1 α y) (.app2 R x y)) (.app1 β x)) :=
  q11_11 fun R α => given% hS kC (fun x => ex fun y => QF.and (.app1 α y) (.app2 R x y))
theorem cimg : QThm S (.all fun R : V B => .all fun α : V C => ex fun β : V C => .all fun y => iff (ex fun x => QF.and (.app1 α x) (.app2 R x y)) (.app1 β y)) :=
  q11_11 fun R α => given% hS kC (fun y => ex fun x => QF.and (.app1 α x) (.app2 R x y))
/-- xRŷ and x̂Ry -/
theorem row : QThm S (.all fun R : V B => .all fun x => ex fun α : V C => .all fun y => iff (.app2 R x y) (.app1 α y)) := q11_11 fun R x => given% hS kC (fun y => .app2 R x y)
theorem col : QThm S (.all fun R : V B => .all fun y => ex fun α : V C => .all fun x => iff (.app2 R x y) (.app1 α x)) := q11_11 fun R y => given% hS kC (fun x => .app2 R x y)
/-- α ∩ β, α ∪ β, −α, α − β -/
theorem inter : QThm S (.all fun α : V C => .all fun β : V C => ex fun γ : V C => .all fun x => iff (QF.and (.app1 α x) (.app1 β x)) (.app1 γ x)) := q11_11 fun α β => given% hS kC (fun x => QF.and (.app1 α x) (.app1 β x))
theorem union : QThm S (.all fun α : V C => .all fun β : V C => ex fun γ : V C => .all fun x => iff (.or (.app1 α x) (.app1 β x)) (.app1 γ x)) := q11_11 fun α β => given% hS kC (fun x => .or (.app1 α x) (.app1 β x))
theorem compl : QThm S (.all fun α : V C => ex fun γ : V C => .all fun x => iff (.neg (.app1 α x)) (.app1 γ x)) := q10_11 fun α => given% hS kC (fun x => .neg (.app1 α x))
theorem less : QThm S (.all fun α : V C => .all fun β : V C => ex fun γ : V C => .all fun x => iff (QF.and (.app1 α x) (.neg (.app1 β x))) (.app1 γ x)) := q11_11 fun α β => given% hS kC (fun x => QF.and (.app1 α x) (.neg (.app1 β x)))
omit hS in
/-- identity of individuals is given, if some relation holds of identical things only and of all such -/
theorem identity : QThm S (.all fun I : V B => imp (.all fun x => .all fun y => iff (AnyKind.Idn x y) (.app2 I x y)) (AnyKind.IdG V)) := q10_11 fun I => q10_24 (fun i : V B => .all fun x => .all fun y => iff (AnyKind.Idn x y) (.app2 i x y)) I
/-- if identity is not given, there are two things that are not identical, for else the universal relation would be identity -/
theorem two : QThm S (imp (.neg (AnyKind.IdG V)) (ex fun x => ex fun y => .neg (AnyKind.Idn x y))) :=
  QThm.mp (AnyKind.has_univ2 hS.low) (QThm.mp identity (byLogic% 2000 : QThm S (imp (.all fun I : V B => imp (.all fun x => .all fun y => iff (AnyKind.Idn x y) (.app2 I x y)) (AnyKind.IdG V))
    (imp (ex fun ρ : V B => .all fun x => .all fun y => .app2 ρ x y) (imp (.neg (AnyKind.IdG V)) (ex fun x => ex fun y => .neg (AnyKind.Idn x y)))))))
omit hS in
/-- things that are not identical are told apart by some class -/
theorem apart : QThm S (.all fun x => .all fun y => iff (AnyKind.Idn x y) (.all fun α : V C => imp (.app1 α x) (.app1 α y))) := q11_11 fun x y => iff_refl' _
/-- R has all the couples of things identical with x and y, or none -/
theorem couple : QThm S (.all fun x => .all fun y => .all fun R : V B => .all fun u => .all fun v => .all fun u' => .all fun v' =>
    imp (QF.and (AnyKind.Idn u x) (AnyKind.Idn v y)) (imp (QF.and (AnyKind.Idn u' x) (AnyKind.Idn v' y)) (imp (.app2 R u v) (.app2 R u' v')))) :=
  q11_11 fun x y => q10_11 fun R => q11_11 fun u v => q11_11 fun u' v' =>
    QThm.mp (AnyKind.idn_cong2 hS.low R) (QThm.mp (AnyKind.idn_cong2' hS.low R) (QThm.mp (AnyKind.idn_symm_all hS.low) (byGuided% 1500)))
end PM.WithoutRed.Given

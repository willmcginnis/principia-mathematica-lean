import PM.WithoutRed.IfItHeld
import PM.WithoutRed.Closure
import PM.Star73
/-!
  ✱73·7, for predicative letters and individuals: it fails in each of the systems for the second and the third reading of "predicative" (`FirstOrderOnly .second`), by the structure of PM/WithoutRed/Exchange.lean (docs/REDUCIBILITY_MAP_RELATIONS.md). If it held, identity of individuals would be given.
-/
namespace PM.WithoutRed
open QF
set_option maxHeartbeats 0
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
include hS
/-- z correlates θ and η where identity is not given: then the unit classes are null, and so z, θ and η -/
abbrev PairsF (z : V (Ty.pred2 .ind .ind)) (θ η : V (Ty.pred1 .ind)) : QF V :=
  QF.and (QF.and (QF.and (.all fun y => imp (ex fun x => .app2 z x y) (.all fun x => .all fun x' => imp (.app2 z x y) (.neg (.app2 z x' y)))) (.all fun x => imp (ex fun y => .app2 z x y) (.all fun y => .all fun y' => imp (.app2 z x y) (.neg (.app2 z x y')))))
    (.all fun x => iff (.app1 θ x) (ex fun y => .app2 z x y))) (.all fun y => iff (.app1 η y) (ex fun x => .app2 z x y))
theorem sim_null : QThm S (ex fun g : V (Arg.rel (.cls (.ind .ind)) (.cls (.ind .ind))).ty => .all fun θ : V (Ty.pred1 .ind) => .all fun η : V (Ty.pred1 .ind) =>
    iff (ex fun z => PairsF z θ η) (Arg.app (.rel (.cls (.ind .ind)) (.cls (.ind .ind))) g (Arg.app (.cls (.ind .ind)) θ) (Arg.app (.cls (.ind .ind)) η))) :=
  have h1 (z : V (Ty.pred2 .ind .ind)) (θ η : V (Ty.pred1 .ind)) : QThm S (imp (PairsF z θ η) (QF.and (.all fun x => .neg (.app1 θ x)) (.all fun x => .neg (.app1 η x)))) := byForms% hS 9 [] 500
  have h2 (z : V (Ty.pred2 .ind .ind)) (θ η : V (Ty.pred1 .ind)) : QThm S (imp (.all fun x => .all fun y => .neg (.app2 z x y)) (imp (QF.and (.all fun x => .neg (.app1 θ x)) (.all fun x => .neg (.app1 η x))) (PairsF z θ η))) := byForms% hS 9 [] 500
  have l (N P : V (Ty.pred2 .ind .ind) → QF V) (q : QF V) : QThm S (imp (.all fun z => imp (P z) q) (imp (.all fun z => imp (N z) (imp q (P z))) (imp (ex N) (iff (ex P) q)))) := byGuided% 500
  have k (θ η : V (Ty.pred1 .ind)) : QThm S (iff (ex fun z => PairsF z θ η) (QF.and (.all fun x => .neg (.app1 θ x)) (.all fun x => .neg (.app1 η x)))) := QThm.mp (AnyKind.has_null2 hS.low) (QThm.mp (q10_11 fun z => h2 z θ η) (QThm.mp (q10_11 fun z => h1 z θ η) (l _ _ _)))
  have g := given% hS (.rel (.cls (.ind .ind)) (.cls (.ind .ind))) fun θ η => QF.and (.all fun x => .neg (.app1 θ x)) (.all fun x => .neg (.app1 η x))
  have m {τ σ υ : Ty} (A B : V σ → V υ → QF V) (a : V τ → V σ → V υ → QF V) : QThm S (imp (.all fun θ => .all fun η => iff (A θ η) (B θ η)) (imp (ex fun g => .all fun θ => .all fun η => iff (B θ η) (a g θ η)) (ex fun g => .all fun θ => .all fun η => iff (A θ η) (a g θ η)))) := byGuided% 500
  QThm.mp g (QThm.mp (q11_11 k) (m _ _ _))
theorem hyp_73_7 (α β γ : V (Ty.pred1 .ind)) : QThm S (imp (.neg (IdentGiven V)) (imp (Nowhere1 α) (imp (Nowhere1 β) (ifPart% (pmForm% q73_7 S α β γ))))) := byForms% hS 9 [sim_null hS, AnyKind.has_null2 hS.low] 800
omit hS in
theorem correlated_none0 (p q : V .ind → QF V) : QThm S (imp (ex fun z : V (Ty.pred2 .ind .ind) => QF.and (QF.and (QF.and (.all fun y => imp (ex fun x => .app2 z x y) (.all fun x => .all fun x' => imp (.app2 z x y) (.neg (.app2 z x' y))))
    (.all fun x => imp (ex fun y => .app2 z x y) (.all fun y => .all fun y' => imp (.app2 z x y) (.neg (.app2 z x y'))))) (.all fun x => iff (p x) (ex fun y => .app2 z x y))) (.all fun y => iff (q y) (ex fun x => .app2 z x y))) (.all fun x => .neg (p x))) := byGuided% 500
omit hS in
theorem correlated_none (α β γ : V (Ty.pred1 .ind)) : QThm S (imp (ex fun z : V (Ty.pred2 .ind .ind) => QF.and (QF.and (QF.and (.all fun y => imp (ex fun x => .app2 z x y) (.all fun x => .all fun x' => imp (.app2 z x y) (.neg (.app2 z x' y))))
    (.all fun x => imp (ex fun y => .app2 z x y) (.all fun y => .all fun y' => imp (.app2 z x y) (.neg (.app2 z x y'))))) (.all fun x => iff (.or (.app1 α x) (.app1 γ x)) (ex fun y => .app2 z x y))) (.all fun y => iff (.or (.app1 β y) (.app1 γ y)) (ex fun x => .app2 z x y)))
    (QF.and (.all fun x => .neg (.app1 α x)) (.all fun x => .neg (.app1 γ x)))) :=
  QThm.mp (correlated_none0 (S := S) (fun x => .or (.app1 α x) (.app1 γ x)) (fun x => .or (.app1 β x) (.app1 γ x))) (byGuided% 300)
theorem con_73_7 (α β γ : V (Ty.pred1 .ind)) (b : V .ind) : QThm S (imp (thenPart% (pmForm% q73_7 S α β γ)) (imp (Wholly γ) (IdGiven b))) :=
  byForms% hS 9 [correlated_none (S := S) α β γ] 500
theorem gives_73_7 (α β γ : V (Ty.pred1 .ind)) (b : V .ind) : QThm S (imp (pmForm% q73_7 S α β γ) (imp (Nowhere1 α) (imp (Nowhere1 β) (imp (Wholly γ) (IdGiven b))))) :=
  have i : QThm S (iff (IdGiven b) (IdentGiven V)) := QThm.mp (AnyKind.idn_refl b) (byLogic% 1000 : QThm S (imp (AnyKind.Idn b b) (iff (QF.and (AnyKind.IdG V) (AnyKind.Idn b b)) (AnyKind.IdG V))))
  QThm.mp i (QThm.mp (hyp_73_7 hS α β γ) (QThm.mp (con_73_7 hS α β γ b) (byLogic% 3000)))
end
open Exchange in
/-- ✱73·7: α and β are null, and γ is universal. -/
theorem fails_73_7 : pmFails% q73_7 := fun _ hS h => id_not_given _ (holds_imp.mp (holds_imp.mp (refute (hS _) (letters% h W23 no1B no1B allB) (gives_73_7 S23.is no1B no1B allB b0) is_no1B) is_no1B) is_allB)
end PM.WithoutRed

import PM.WithoutRed.RowMissing
import PM.WithoutRed.Closure
import PM.Star73
/-!
  Each of ✱73·801·81·82·83·84, for predicative letters and individuals, if granted, gives that p‘κ is given (`gives_73_81`) under the following further conditions: κ is the class of ✱73·8, every individual has R to something, ᗡ‘R ⊂ β, and there is an a in β − ᗡ‘R
  (for ✱73·82, x is not in β). That these five are not theorems is in
  PM/WithoutRed/SchroederBernsteinSteps.lean (`fails_73_81`; docs/SCHROEDER_BERNSTEIN.md).
-/
namespace PM.WithoutRed
open QF Rows
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem hyp_73_81 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) : QThm S (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (ifPart% (pmForm% q73_81 S R β κ))))) := byForms% hS 9 [] 1500
/-- ✱73·81 `⊢ : Hp ✱73·8 . ⊃ . p'κ ∈ κ`: where κ is the class of ✱73·8, R is total, ᗡ‘R ⊂ β and a ∈ β − ᗡ‘R, the product of κ is given -/
theorem gives_73_81 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (a : V .ind) :
    QThm S (imp (pmForm% q73_81 S R β κ) (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (imp (QF.and (.app1 β a) (.neg (ex fun z => .app2 R z a))) (ProductGiven κ)))))) :=
  have con : QThm S (imp (thenPart% (pmForm% q73_81 S R β κ)) (imp (QF.and (.app1 β a) (.neg (ex fun z => .app2 R z a))) (ProductGiven κ))) := byForms% hS 9 [] 800
  QThm.mp (hyp_73_81 hS R β κ) (QThm.mp con (byLogic% 1500))
theorem hyp_73_801 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) : QThm S (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (ifPart% (pmForm% q73_801 S R β κ))))) := byForms% hS 9 [] 1500
theorem con_73_801 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (a : V .ind) : QThm S (imp (thenPart% (pmForm% q73_801 S R β κ)) (imp (QF.and (.app1 β a) (.neg (ex fun z => .app2 R z a))) (ProductGiven κ))) := byForms% hS 9 [] 800
/-- ✱73·801 `⊢ : Hp ✱73·8 . ⊃ . β − ᗡ'R ⊂ p'κ`: where κ is the class of ✱73·8, R is total, ᗡ‘R ⊂ β and a ∈ β − ᗡ‘R, the product of κ is given -/
theorem gives_73_801 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (a : V .ind) :
    QThm S (imp (pmForm% q73_801 S R β κ) (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (imp (QF.and (.app1 β a) (.neg (ex fun z => .app2 R z a))) (ProductGiven κ)))))) := QThm.mp (hyp_73_801 hS R β κ) (QThm.mp (con_73_801 hS R β κ a) (byLogic% 1500))
theorem hyp_73_82 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (x : V .ind) : QThm S (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (imp (.neg (.app1 β x)) (ifPart% (pmForm% q73_82 S R β κ x)))))) := byForms% hS 9 [] 1500
/-- ✱73·82 `⊢ : Hp ✱73·812 . ⊃ . p'κ − ι'x = p'κ . x ∼∈ p'κ`: where κ is the class of ✱73·8, R is total, ᗡ‘R ⊂ β and x ∼∈ β, the product of κ is given -/
theorem gives_73_82 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (x : V .ind) :
    QThm S (imp (pmForm% q73_82 S R β κ x) (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (imp (.neg (.app1 β x)) (ProductGiven κ)))))) :=
  have con : QThm S (imp (thenPart% (pmForm% q73_82 S R β κ x)) (ProductGiven κ)) := byForms% hS 9 [] 800
  QThm.mp (hyp_73_82 hS R β κ x) (QThm.mp con (byLogic% 1500))
theorem hyp_73_83 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) : QThm S (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (ifPart% (pmForm% q73_83 S R β κ))))) := byForms% hS 9 [] 1500
theorem con_73_83 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (a : V .ind) : QThm S (imp (thenPart% (pmForm% q73_83 S R β κ)) (imp (QF.and (.app1 β a) (.neg (ex fun z => .app2 R z a))) (ProductGiven κ))) := byForms% hS 9 [] 800
/-- ✱73·83 `⊢ : Hp ✱73·8 . ⊃ . p'κ − (β − ᗡ'R) = R̆''p'κ . p'κ = (β − ᗡ'R) ∪ R̆''p'κ`: where κ is the class of ✱73·8, R is total, ᗡ‘R ⊂ β and a ∈ β − ᗡ‘R, the product of κ is given -/
theorem gives_73_83 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (a : V .ind) :
    QThm S (imp (pmForm% q73_83 S R β κ) (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (imp (QF.and (.app1 β a) (.neg (ex fun z => .app2 R z a))) (ProductGiven κ)))))) := QThm.mp (hyp_73_83 hS R β κ) (QThm.mp (con_73_83 hS R β κ a) (byLogic% 1500))
theorem hyp_73_84 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) : QThm S (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (ifPart% (pmForm% q73_84 S R β κ))))) := byForms% hS 9 [] 1500
theorem con_73_84 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (a : V .ind) : QThm S (imp (thenPart% (pmForm% q73_84 S R β κ)) (imp (QF.and (.app1 β a) (.neg (ex fun z => .app2 R z a))) (ProductGiven κ))) := byForms% hS 9 [] 800
/-- ✱73·84 `⊢ : Hp ✱73·8 . ⊃ . β = p'κ ∪ (ᗡ'R − R̆''p'κ)`: where κ is the class of ✱73·8, R is total, ᗡ‘R ⊂ β and a ∈ β − ᗡ‘R, the product of κ is given -/
theorem gives_73_84 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel (.ind .ind) (.ind .ind)).ty) (β : V (Arg.cls (.ind .ind)).ty) (κ : V (Arg.cls (.cls (.ind .ind))).ty) (a : V .ind) :
    QThm S (imp (pmForm% q73_84 S R β κ) (imp (Chains R β κ) (imp (.all fun x => .all fun y => imp (.app2 R x y) (.app1 β y)) (imp (.all fun x => ex fun y => .app2 R x y) (imp (QF.and (.app1 β a) (.neg (ex fun z => .app2 R z a))) (ProductGiven κ)))))) := QThm.mp (hyp_73_84 hS R β κ) (QThm.mp (con_73_84 hS R β κ a) (byLogic% 1500))
end PM.WithoutRed

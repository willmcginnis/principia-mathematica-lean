import PM.WithoutRed.IfItHeld
import PM.WithoutRed.Correlators
import PM.Star73
/-!
  Propositions of ✱73 that assert, for certain letters, that "sm" is given: each is taken at letters for which it gives, in every system that is as the third reading asks, a predicative relation that agrees with "sm" for classes of individuals (docs/REDUCIBILITY_MAP_RELATIONS.md).
-/
namespace PM.WithoutRed
open QF Exchange Arg
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- ✱73·04 -/
theorem gives_73_04 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_04 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·1 -/
theorem gives_73_1 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_1 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·11 -/
theorem gives_73_11 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_11 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·12 -/
theorem gives_73_12 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_12 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·13 -/
theorem gives_73_13 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_13 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·131 -/
theorem gives_73_131 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_131 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·14 -/
theorem gives_73_14 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_14 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·141 -/
theorem gives_73_141 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_141 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·15 -/
theorem gives_73_15 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_15 S α β) (imp (Nowhere1 α) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·2 -/
theorem gives_73_2 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) :
    QThm S (imp (pmForm% q73_2 S R) (imp (Nowhere2 R) (SimGiven V))) := held% hS 9 [] 800
/-- ✱73·21 -/
theorem gives_73_21 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) (α : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_21 S R α) (imp (Nowhere2 R) (imp (Nowhere1 α) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·22 -/
theorem gives_73_22 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_22 S R β) (imp (Nowhere2 R) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·23 -/
theorem gives_73_23 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_23 S R β) (imp (Nowhere2 R) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·231 -/
theorem gives_73_231 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) (α : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_231 S R α) (imp (Nowhere2 R) (imp (Nowhere1 α) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·24 -/
theorem gives_73_24 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_24 S R β) (imp (Nowhere2 R) (imp (Nowhere1 β) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·241 -/
theorem gives_73_241 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) (α : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_241 S R α) (imp (Nowhere2 R) (imp (Nowhere1 α) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·33 -/
theorem gives_73_33 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  :
    QThm S (imp (pmForm% q73_33 S)  (SimGiven V)) := held% hS 9 [] 800
/-- ✱73·34 -/
theorem gives_73_34 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  :
    QThm S (imp (pmForm% q73_34 S)  (SimGiven V)) := held% hS 9 [] 800
/-- ✱73·44 -/
theorem gives_73_44 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (α : V (Arg.cls I).ty) (β : V (Arg.cls I).ty) (b : V .ind) :
    QThm S (imp (pmForm% q73_44 S α β) (imp (.all fun x => iff (AnyKind.EqI x b) (.app1 α x)) (imp (.all fun x => iff (AnyKind.EqI x b) (.app1 β x)) (SimGiven V)))) := held% hS 9 [] 800
/-- ✱73·45 -/
theorem gives_73_45 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) :
    QThm S (imp (pmForm% q73_45 S x)  (SimGiven V)) := held% hS 9 [] 800
/-- ✱73·46 -/
theorem gives_73_46 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  :
    QThm S (imp (pmForm% q73_46 S)  (SimGiven V)) := held% hS 9 [] 800
/-- ✱73·47 -/
theorem gives_73_47 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_47 S β) (imp (Nowhere1 β) (SimGiven V))) := held% hS 9 [] 800
/-- ✱73·48 -/
theorem gives_73_48 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)  :
    QThm S (imp (pmForm% q73_48 S)  (SimGiven V)) := held% hS 9 [] 800
/-- ✱73·43 -/
theorem gives_73_43 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (x : V .ind) (y : V .ind) :
    QThm S (imp (pmForm% q73_43 S x y)  (SimGiven V)) := held% hS 9 [] 800
/-- ✱73·5 -/
theorem gives_73_5 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) :
    QThm S (imp (pmForm% q73_5 S R) (imp (Nowhere2 R) (SimGiven V))) := held% hS 9 [] 800
/-- ✱73·501 -/
theorem gives_73_501 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) :
    QThm S (imp (pmForm% q73_501 S R) (imp (Nowhere2 R) (SimGiven V))) := held% hS 9 [] 800
/-- ✱73·26. Its hypothesis cannot hold where identity of individuals is not given; so that is granted here -/
theorem gives_73_26 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_26 S R β) (imp (IdentGiven V) (imp (.all fun x => .all fun y => iff (AnyKind.EqI x y) (.app2 R x y)) (imp (Nowhere1 β) (SimGiven V))))) := held% hS 9 [] 800
/-- ✱73·27, for which the same holds -/
theorem gives_73_27 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (R : V (Arg.rel I I).ty) (β : V (Arg.cls I).ty) :
    QThm S (imp (pmForm% q73_27 S R β) (imp (IdentGiven V) (imp (.all fun x => .all fun y => iff (AnyKind.EqI x y) (.app2 R x y)) (imp (Nowhere1 β) (SimGiven V))))) := held% hS 9 [] 800
end PM.WithoutRed

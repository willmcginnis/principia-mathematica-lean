import PM.WithoutRed.HoldsHandB
import PM.WithoutRed.HoldsHandE
/-!
  ✱72·64, in the same way.
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (T' : V B) (ρ : V (Arg.rel (.ind .ind) (.cls (.ind .ind))).ty)
/-- the hypothesis of ✱72·64: T is symmetrical and transitive, and ρ is the converse of T⃖ limited to D‘T -/
abbrev HpRow {V : Ty → Type} (T' : V B) (ρ : V (Arg.rel (.ind .ind) (.cls (.ind .ind))).ty) : QF V := QF.and (QF.and (Idem (.app2 T')) (Symmetric (.app2 T'))) (.all fun t => .all fun γ : V C => iff (toC ρ t γ) (QF.and (.all fun u => iff (.app1 γ u) (.app2 T' t u)) (ex fun u => .app2 T' t u)))
theorem row_of : QThm S (imp (HpRow T' ρ) (Row (.app2 T') (toC ρ))) :=
  have f (A B : V .ind → V C → QF V) : QThm S (imp (.all fun t => .all fun γ => iff (A t γ) (B t γ)) (.all fun t => .all fun γ => iff (B t γ) (A t γ))) := byGuided% 500
  QThm.mp (f (toC ρ) fun t γ => QF.and (.all fun u => iff (.app1 γ u) (.app2 T' t u)) (ex fun u => .app2 T' t u)) (byLogic% 1500)
include hS
theorem rows_given : QThm S (.all fun t => ex fun γ : V C => .all fun u => iff (.app2 T' t u) (.app1 γ u)) := q10_11 fun t => given% hS kC fun u => .app2 T' t u
theorem row_many_one : QThm S (imp (HpRow T' ρ) (ManyOneC (toC ρ))) :=
  QThm.mp (given% hS kC fun t => ex fun u => .app2 T' t u) (QThm.mp (rows_given hS T') (QThm.mp (row_domain (S := S) (.app2 T') (toC ρ)) (QThm.mp (q10_11_21 fun t => row_one (S := S) (.app2 T') (toC ρ) t) (QThm.mp (row_of (S := S) T' ρ) (byLogic% 5000)))))
theorem row_shares : QThm S (imp (HpRow T' ρ) (Shared (.app2 T') (toC ρ))) := q10_11_21 fun x => q10_11_21 fun y =>
  QThm.mp (idem_trans (S := S) (.app2 T')) (QThm.mp (rows_given hS T') (QThm.mp (row_shared (S := S) (.app2 T') (toC ρ) x y) (QThm.mp (row_of (S := S) T' ρ) (byLogic% 5000))))
end
/-- ✱72·64 -/
theorem pred_72_64 : pmHolds% q72_64 := fun {V S} hS T' R => both_of (reads% hS (row_many_one hS T' R)) (reads% hS (row_shares hS T' R))
end PM.WithoutRed

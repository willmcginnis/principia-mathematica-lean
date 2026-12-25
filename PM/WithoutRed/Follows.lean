import PM.WithoutRed.Reads
/-!
  Derivations by hand under a hypothesis (docs/REDUCIBILITY_MAP_RELATIONS.md).

  `FollowsFrom S e p` says that `e ⊃ p` is a theorem of the system S. Nothing here is an axiom or a rule besides those of ✱1 to ✱11. The tactics that use these lemmas are in PM/WithoutRed/Deduce.lean.
-/
namespace PM.WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V}
/-- `e ⊃ p` is a theorem of S. -/
def FollowsFrom (S : Sys V) (e p : QF V) : Prop := QThm S (imp e p)
namespace FollowsFrom
variable {e e' p q c : QF V}
theorem of (h : QThm S p) : FollowsFrom S e p := QThm.mp h (QL.t2_02 _ _)
theorem done (h : FollowsFrom S T p) : QThm S p := QThm.mp T_thm h
theorem start (h : FollowsFrom S e p) : QThm S (imp e p) := h
theorem self : FollowsFrom S e e := QL.t2_08 e
theorem self' : FollowsFrom S e (imp p p) := of (QL.t2_08 p)
theorem self'' : FollowsFrom S e (iff p p) := of (QL.t4_2 p)
theorem mono (l : FollowsFrom S e' e) (h : FollowsFrom S e p) : FollowsFrom S e' p := qsyl l h
theorem mono' (h : FollowsFrom S e p) (l : FollowsFrom S e' e) : FollowsFrom S e' p := qsyl l h
theorem mp (h : FollowsFrom S e (imp p q)) (k : FollowsFrom S e p) : FollowsFrom S e q :=
  have l (e p q : QF V) : QThm S (imp (imp e (imp p q)) (imp (imp e p) (imp e q))) := byLogic% 500
  QThm.mp k (QThm.mp h (l e p q))
theorem use (h : QThm S (imp p q)) (k : FollowsFrom S e p) : FollowsFrom S e q := qsyl k h
theorem imp_i (h : ∀ e', FollowsFrom S e' e → FollowsFrom S e' p → FollowsFrom S e' q) : FollowsFrom S e (imp p q) := QThm.mp (h (QF.and e p) (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_3 _ _ _)
theorem all_i {τ : Ty} {φ : V τ → QF V} (h : ∀ z, FollowsFrom S e (φ z)) : FollowsFrom S e (.all φ) := q10_11_21 h
theorem at_ {τ : Ty} {φ : V τ → QF V} (h : FollowsFrom S e (.all φ)) (z : V τ) : FollowsFrom S e (φ z) := qsyl h (q10_1 φ z)
theorem ex_i {τ : Ty} {φ : V τ → QF V} (z : V τ) (h : FollowsFrom S e (φ z)) : FollowsFrom S e (ex φ) := qsyl h (q10_24 φ z)
theorem ex_e {τ : Ty} {φ : V τ → QF V} (h : FollowsFrom S e (ex φ)) (k : ∀ e' z, FollowsFrom S e' e → FollowsFrom S e' (φ z) → FollowsFrom S e' c) : FollowsFrom S e c :=
  have l (e a : QF V) : QThm S (imp (imp (QF.and e a) c) (imp a (imp e c))) := byLogic% 500
  have m (e a : QF V) : QThm S (imp (imp a (imp e c)) (imp (imp e a) (imp e c))) := byLogic% 500
  QThm.mp h (QThm.mp (QThm.mp (q10_11 fun z => QThm.mp (k (QF.and e (φ z)) z (QL.t3_26 _ _) (QL.t3_27 _ _)) (l e (φ z))) (qiffMp (q10_23 φ (imp e c)))) (m e (ex φ)))
theorem and_i (h : FollowsFrom S e p) (k : FollowsFrom S e q) : FollowsFrom S e (QF.and p q) := qcomp h k
theorem l (h : FollowsFrom S e (QF.and p q)) : FollowsFrom S e p := qsyl h (QL.t3_26 _ _)
theorem r (h : FollowsFrom S e (QF.and p q)) : FollowsFrom S e q := qsyl h (QL.t3_27 _ _)
theorem iff_i (h : FollowsFrom S e (imp p q)) (k : FollowsFrom S e (imp q p)) : FollowsFrom S e (iff p q) := qcomp h k
theorem to (h : FollowsFrom S e (iff p q)) (k : FollowsFrom S e p) : FollowsFrom S e q := mp h.l k
theorem back (h : FollowsFrom S e (iff p q)) (k : FollowsFrom S e q) : FollowsFrom S e p := mp h.r k
theorem inl (h : FollowsFrom S e p) : FollowsFrom S e (.or p q) := qsyl h (QL.t2_2 _ _)
theorem inr (h : FollowsFrom S e q) : FollowsFrom S e (.or p q) := qsyl h (QThm.add _ _)
theorem or_e (h : FollowsFrom S e (.or p q)) (k : ∀ e', FollowsFrom S e' e → FollowsFrom S e' p → FollowsFrom S e' c) (k' : ∀ e', FollowsFrom S e' e → FollowsFrom S e' q → FollowsFrom S e' c) : FollowsFrom S e c :=
  have l (e p q c : QF V) : QThm S (imp (imp e (.or p q)) (imp (imp (QF.and e p) c) (imp (imp (QF.and e q) c) (imp e c)))) := byLogic% 800
  QThm.mp (k' (QF.and e q) (QL.t3_26 _ _) (QL.t3_27 _ _)) (QThm.mp (k (QF.and e p) (QL.t3_26 _ _) (QL.t3_27 _ _)) (QThm.mp h (l e p q c)))
theorem neg_i (h : ∀ e', FollowsFrom S e' e → FollowsFrom S e' p → FollowsFrom S e' (Fm (V := V))) : FollowsFrom S e (.neg p) :=
  have l (e p : QF V) : QThm S (imp (imp (QF.and e p) Fm) (imp e (.neg p))) := byLogic% 500
  QThm.mp (h (QF.and e p) (QL.t3_26 _ _) (QL.t3_27 _ _)) (l e p)
theorem no (h : FollowsFrom S e (.neg p)) (k : FollowsFrom S e p) : FollowsFrom S e q :=
  have l (e p q : QF V) : QThm S (imp (imp e (.neg p)) (imp (imp e p) (imp e q))) := byLogic% 500
  QThm.mp k (QThm.mp h (l e p q))
theorem em (p : QF V) : FollowsFrom S e (.or p (.neg p)) := of (lem_right p)
end FollowsFrom
end

end PM.WithoutRed

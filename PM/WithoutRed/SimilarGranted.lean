import PM.WithoutRed.HoldsHandF
import PM.WithoutRed.IfItHeld
/-!
  ✱73·13·14·15·24·26·27·43 follow, in every system that is as the third reading of "predicative" asks, where "sm" is given for classes of individuals (docs/REDUCIBILITY_MAP_RELATIONS.md).
-/
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
open AnyKind (Idn EqI IdG)
abbrev Lim (z : V .ind → V .ind → QF V) (β : V .ind → QF V) (a b : V .ind) : QF V := QF.and (z a b) (β b)
/-- the part of the conditions of ✱73·13·14·15 that all of them give -/
abbrev Cut (z : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QF V := QF.and (QF.and (QF.and (OneManyE (Lim z β) EqI) (OneManyE (fun b a => Lim z β a b) EqI)) (.all fun b => imp (β b) (ex fun a => z a b))) (.all fun a => iff (α a) (ex fun b => QF.and (β b) (z a b)))
theorem cut_corr (z : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QThm S (iff (Cut z α β) (Corr (Lim z β) α β)) :=
  have a (α β : V .ind → QF V) : QThm S (iff (.all fun a => iff (α a) (ex fun b => QF.and (β b) (z a b))) (.all fun a => iff (α a) (ex fun b => QF.and (z a b) (β b)))) := byGuided% 1500
  have b (β : V .ind → QF V) : QThm S (iff (.all fun b => imp (β b) (ex fun a => z a b)) (.all fun b => iff (β b) (ex fun a => QF.and (z a b) (β b)))) := byGuided% 1500
  QThm.mp (a α β) (QThm.mp (b β) (open% byLogic% 6000))
/-- a correlator satisfies them -/
theorem corr_cut (z : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QThm S (imp (Corr z α β) (QF.and (QF.and (OneManyE z EqI) (OneManyE (fun b a => z a b) EqI)) (Cut z α β))) :=
  have l (E z m : V .ind → V .ind → QF V) : QThm S (imp (OneManyE z E) (imp (.all fun a => .all fun b => imp (m a b) (z a b)) (OneManyE m E))) := open% byGuided% 1500
  have p : QThm S (.all fun a => .all fun b => imp (Lim z β a b) (z a b)) := q11_11 fun a b => QL.t3_26 _ _
  have p' : QThm S (.all fun b => .all fun a => imp (Lim z β a b) (z a b)) := q11_11 fun a b => QL.t3_26 _ _
  have d : QThm S (imp (.all fun b => iff (β b) (ex fun a => z a b)) (imp (.all fun a => iff (α a) (ex fun b => z a b)) (.all fun a => iff (α a) (ex fun b => QF.and (β b) (z a b))))) := byGuided% 2500
  have e : QThm S (imp (.all fun b => iff (β b) (ex fun a => z a b)) (.all fun b => imp (β b) (ex fun a => z a b))) := byGuided% 500
  QThm.mp d (QThm.mp e (QThm.mp (QThm.mp p (QThm.mp (l EqI z (Lim z β)) (QL.t2_04 _ _ _))) (QThm.mp (QThm.mp p' (QThm.mp (l EqI (fun b a => z a b) (fun b a => Lim z β a b)) (QL.t2_04 _ _ _))) (open% byLogic% 9000))))
include hS
/-- α sm β, "sm" being given, for conditions Q on z that give those, and that every correlator satisfies -/
theorem similar_if (α β : V .ind → QF V) (Q : V B → QF V) (β' : V C) (h : β = .app1 β') (h1 : ∀ z, QThm S (imp (Q z) (Cut (.app2 z) α β))) (h2 : ∀ z, QThm S (imp (Corr (.app2 z) α β) (Q z))) : QThm S (iff (ex fun z : V B => Corr (.app2 z) α β) (ex Q)) := by
  subst h
  have a (z : V B) : QThm S (imp (Q z) (ex fun z : V B => Corr (.app2 z) α (.app1 β'))) :=
    QThm.mp (given% hS kB fun a b => QF.and (.app2 z a b) (.app1 β' b)) (ex_then fun w => QThm.mp (q10_24 (fun z : V B => Corr (.app2 z) α (.app1 β')) w) (QThm.mp (corr_same (S := S) (Lim (.app2 z) (.app1 β')) (.app2 w) α (.app1 β')) (QThm.mp (cut_corr (S := S) (.app2 z) α (.app1 β')) (QThm.mp (h1 z) (byLogic% 3000)))))
  have b (z : V B) : QThm S (imp (Corr (.app2 z) α (.app1 β')) (ex Q)) := chain2 (h2 z) (q10_24 Q z)
  exact QThm.mp (ex_then a) (QThm.mp (ex_then b) (byLogic% 1000))
/-- where R is one-many, and different members of β have different referents, the part of R with its converse domain limited to β is many-one -/
theorem inj_rows (R : V B) (β : V .ind → QF V) : QThm S (imp (OneMany (.app2 R)) (imp (.all fun y => .all fun z => imp (QF.and (QF.and (β y) (β z)) (SameValue R y z)) (Idn y z)) (OneManyE (fun b a => Lim (.app2 R) β a b) EqI))) :=
  have ie (u x y : V .ind) : QThm S (imp (EqI u u) (imp (Idn x y) (EqI x y))) := QThm.mp (QThm.mp AnyKind.idn_eqI (q10_1 (fun u => .all fun x => .all fun y => imp (EqI u u) (imp (Idn x y) (EqI x y))) u)) (q11_1 (fun x y => imp (EqI u u) (imp (Idn x y) (EqI x y))) x y)
  have p (a y z : V .ind) : QThm S (imp (QF.and (OneMany (.app2 R)) (.all fun y => .all fun z => imp (QF.and (QF.and (β y) (β z)) (SameValue R y z)) (Idn y z))) (imp (Lim (.app2 R) β a y) (imp (Lim (.app2 R) β a z) (EqI y z)))) :=
    QThm.mp (the_only hS R a y) (QThm.mp (the_only hS R a z) (QThm.mp (q10_24 (fun c => QF.and (.all fun u => iff (.app2 R u y) (Idn u c)) (.all fun u => iff (.app2 R u z) (Idn u c))) a) (QThm.mp (of_one_many (S := S) (.app2 R) EqI y a a) (QThm.mp (ie a y z) (QThm.mp (q11_1 (fun y z => imp (QF.and (QF.and (β y) (β z)) (SameValue R y z)) (Idn y z)) y z) (open% byLogic% 9000))))))
  QThm.mp (one_many_of (w := fun b a => Lim (.app2 R) β a b) p) (byLogic% 1000)
omit hS in
/-- and a many-one relation has different referents for different arguments -/
theorem rows_inj (R : V B) (β : V .ind → QF V) : QThm S (imp (OneManyE (fun b a => .app2 R a b) EqI) (.all fun y => .all fun z => imp (QF.and (QF.and (β y) (β z)) (SameValue R y z)) (Idn y z))) :=
  have p (y z c : V .ind) : QThm S (imp (QF.and (.all fun u => iff (.app2 R u y) (Idn u c)) (.all fun u => iff (.app2 R u z) (Idn u c))) (imp (OneManyE (fun b a => .app2 R a b) EqI) (Idn y z))) :=
    have i2 (x y : V .ind) : QThm S (imp (EqI x y) (Idn x y)) := QL.t3_27 _ _
    QThm.mp (AnyKind.idn_refl c) (QThm.mp (i2 y z) (QThm.mp (of_one_many (S := S) (fun b a => .app2 R a b) EqI c y z) (QThm.mp (q10_1 (fun u => iff (.app2 R u y) (Idn u c)) c) (QThm.mp (q10_1 (fun u => iff (.app2 R u z) (Idn u c)) c) (open% byLogic% 9000)))))
  q10_11_21 fun y => q10_11_21 fun z => QThm.mp (ex_then (p y z)) (open% byLogic% 1500)
/-- the conclusion of ✱73·24·26·27, "sm" being given -/
theorem limited_similar (R : V B) (β : V C) : QThm S (imp (QF.and (QF.and (OneManyE (Lim (.app2 R) (.app1 β)) EqI) (OneManyE (fun b a => Lim (.app2 R) (.app1 β) a b) EqI)) (.all fun b => imp (.app1 β b) (ex fun a => .app2 R a b)))
    (QF.and (ex fun z : V B => Corr (.app2 z) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (Corr (Lim (.app2 R) (.app1 β)) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)))) :=
  have r : QThm S (.all fun a => iff (ex fun b => QF.and (.app1 β b) (.app2 R a b)) (ex fun b => QF.and (.app1 β b) (.app2 R a b))) := q10_11 fun a => iff_refl' _
  have g := QThm.mp (given% hS kB fun a b => QF.and (.app2 R a b) (.app1 β b)) (ex_then fun w => QThm.mp (q10_24 (fun z : V B => Corr (.app2 z) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) w) (QThm.mp (corr_same (S := S) (Lim (.app2 R) (.app1 β)) (.app2 w) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (byLogic% 3000 : QThm S (imp (imp (.all fun a => .all fun b => iff (Lim (.app2 R) (.app1 β) a b) (.app2 w a b)) (imp (Corr (Lim (.app2 R) (.app1 β)) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (Corr (.app2 w) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β))))
    (imp (imp (Corr (.app2 w) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (ex fun z : V B => Corr (.app2 z) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β))) (imp (.all fun a => .all fun b => iff (Lim (.app2 R) (.app1 β) a b) (.app2 w a b)) (imp (Corr (Lim (.app2 R) (.app1 β)) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (ex fun z : V B => Corr (.app2 z) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)))))))))
  QThm.mp r (QThm.mp (cut_corr (S := S) (.app2 R) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (QThm.mp g (open% byLogic% 9000)))
omit hS in
theorem limits (R : V B) (β : V .ind → QF V) : QThm S (imp (QF.and (OneManyE (.app2 R) EqI) (OneManyE (fun b a => .app2 R a b) EqI)) (QF.and (OneManyE (Lim (.app2 R) β) EqI) (OneManyE (fun b a => Lim (.app2 R) β a b) EqI))) :=
  have l (E z m : V .ind → V .ind → QF V) : QThm S (imp (OneManyE z E) (imp (.all fun a => .all fun b => imp (m a b) (z a b)) (OneManyE m E))) := open% byGuided% 1500
  have p : QThm S (.all fun a => .all fun b => imp (Lim (.app2 R) β a b) (.app2 R a b)) := q11_11 fun a b => QL.t3_26 _ _
  have p' : QThm S (.all fun b => .all fun a => imp (Lim (.app2 R) β a b) (.app2 R a b)) := q11_11 fun a b => QL.t3_26 _ _
  QThm.mp (QThm.mp p (QThm.mp (l EqI (.app2 R) (Lim (.app2 R) β)) (QL.t2_04 _ _ _))) (QThm.mp (QThm.mp p' (QThm.mp (l EqI (fun b a => .app2 R a b) (fun b a => Lim (.app2 R) β a b)) (QL.t2_04 _ _ _))) (open% byLogic% 3000))
omit hS in
theorem left_limit (R : V B) (β : V .ind → QF V) : QThm S (imp (OneManyE (.app2 R) EqI) (OneManyE (Lim (.app2 R) β) EqI)) :=
  have l (E z m : V .ind → V .ind → QF V) : QThm S (imp (OneManyE z E) (imp (.all fun a => .all fun b => imp (m a b) (z a b)) (OneManyE m E))) := open% byGuided% 1500
  have p : QThm S (.all fun a => .all fun b => imp (Lim (.app2 R) β a b) (.app2 R a b)) := q11_11 fun a b => QL.t3_26 _ _
  QThm.mp p (QThm.mp (l EqI (.app2 R) (Lim (.app2 R) β)) (QL.t2_04 _ _ _))
omit hS in
theorem with_sm {P C D : QF V} (h : QThm S (imp P (QF.and C D))) : QThm S (imp SmGiven (imp P (QF.and (QF.and SmGiven C) D))) := QThm.mp h (byLogic% 1500)
/-- a couple correlates the unit classes of its terms -/
theorem couple_corr (x y : V .ind) : QThm S (ex fun z : V B => Corr (.app2 z) (fun a => EqI a x) (fun b => EqI b y)) :=
  have rf (b y x : V .ind) : QThm S (imp (EqI b y) (EqI x x)) := QThm.mp (QThm.mp (QThm.mp AnyKind.eqI_refl (q10_1 (fun x => .all fun y => .all fun z => imp (EqI x y) (EqI z z)) b)) (q10_1 (fun y => .all fun z => imp (EqI b y) (EqI z z)) y)) (q10_1 (fun z => imp (EqI b y) (EqI z z)) x)
  have tr (x y z : V .ind) : QThm S (imp (EqI x y) (imp (EqI y z) (EqI x z))) := QThm.mp (QThm.mp AnyKind.eqI_trans (q10_1 (fun x => .all fun y => .all fun z => imp (EqI x y) (imp (EqI y z) (EqI x z))) x)) (q11_1 (fun y z => imp (EqI x y) (imp (EqI y z) (EqI x z))) y z)
  have sy (x y : V .ind) : QThm S (imp (EqI x y) (EqI y x)) := QThm.mp (AnyKind.eqI_symm hS.low) (q11_1 (fun x y => imp (EqI x y) (EqI y x)) x y)
  have o1 (b a a' : V .ind) : QThm S (imp T (imp (QF.and (EqI a x) (EqI b y)) (imp (QF.and (EqI a' x) (EqI b y)) (EqI a a')))) := QThm.mp (sy a' x) (QThm.mp (tr a x a') (byLogic% 3000))
  have o2 (a b b' : V .ind) : QThm S (imp T (imp (QF.and (EqI a x) (EqI b y)) (imp (QF.and (EqI a x) (EqI b' y)) (EqI b b')))) := QThm.mp (sy b' y) (QThm.mp (tr b y b') (byLogic% 3000))
  have d1 (a : V .ind) : QThm S (iff (EqI a x) (ex fun b => QF.and (EqI a x) (EqI b y))) := QThm.mp (rf a x y) (QThm.mp (q10_24 (fun b => QF.and (EqI a x) (EqI b y)) y) (QThm.mp (ex_then fun b => QL.t3_26 (EqI a x) (EqI b y)) (byLogic% 3000)))
  have d2 (b : V .ind) : QThm S (iff (EqI b y) (ex fun a => QF.and (EqI a x) (EqI b y))) := QThm.mp (rf b y x) (QThm.mp (q10_24 (fun a => QF.and (EqI a x) (EqI b y)) x) (QThm.mp (ex_then fun a => QL.t3_27 (EqI a x) (EqI b y)) (byLogic% 3000)))
  have c : QThm S (Corr (fun a b => QF.and (EqI a x) (EqI b y)) (fun a => EqI a x) (fun b => EqI b y)) := qandI (qandI (qandI (QThm.mp T_thm (one_many_of (w := fun a b => QF.and (EqI a x) (EqI b y)) o1)) (QThm.mp T_thm (one_many_of (w := fun b a => QF.and (EqI a x) (EqI b y)) o2))) (q10_11 d1)) (q10_11 d2)
  QThm.mp (given% hS kB fun a b => QF.and (EqI a x) (EqI b y)) (ex_then fun w => QThm.mp (q10_24 (fun z : V B => Corr (.app2 z) (fun a => EqI a x) (fun b => EqI b y)) w) (QThm.mp (QThm.mp c (QThm.mp (corr_same (S := S) (fun a b => QF.and (EqI a x) (EqI b y)) (.app2 w) (fun a => EqI a x) (fun b => EqI b y)) (QL.t2_04 _ _ _))) (byLogic% 1500)))
end
open AnyKind (EqI)
/-- ✱73·13 -/
theorem granted_73_13 : pmGranted% q73_13 SimGiven := fun {V S} hS β α =>
  let Q : V B → QF V := fun z => QF.and (QF.and (QF.and (OneManyE (.app2 z) EqI) (OneManyE (fun b a => Lim (.app2 z) (.app1 β) a b) EqI)) (.all fun b => imp (.app1 β b) (ex fun a => .app2 z a b))) (.all fun a => iff (.app1 α a) (ex fun b => QF.and (.app1 β b) (.app2 z a b)))
  have h := similar_if hS (.app1 α) (.app1 β) Q β rfl (fun z => QThm.mp (left_limit (S := S) z (.app1 β)) (open% byLogic% 5000)) (fun z => QThm.mp (corr_cut (S := S) (.app2 z) (.app1 α) (.app1 β)) (open% byLogic% 6000))
  have k : QThm S (imp SmGiven (iff (QF.and SmGiven (ex fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β))) (ex Q))) := QThm.mp h (byLogic% 2000)
  reads% hS k
/-- ✱73·15 -/
theorem granted_73_15 : pmGranted% q73_15 SimGiven := fun {V S} hS β α =>
  have h := similar_if hS (.app1 α) (.app1 β) (fun z => Cut (.app2 z) (.app1 α) (.app1 β)) β rfl (fun z => byLogic% 500) (fun z => QThm.mp (corr_cut (S := S) (.app2 z) (.app1 α) (.app1 β)) (byLogic% 1000))
  have k : QThm S (imp SmGiven (iff (QF.and SmGiven (ex fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β))) (ex fun z : V B => Cut (.app2 z) (.app1 α) (.app1 β)))) := QThm.mp h (byLogic% 2000)
  reads% hS k
/-- ✱73·14 -/
theorem granted_73_14 : pmGranted% q73_14 SimGiven := fun {V S} hS β α =>
  let Q : V B → QF V := fun z => QF.and (QF.and (QF.and (OneManyE (.app2 z) EqI) (.all fun b => imp (.app1 β b) (ex fun a => .app2 z a b))) (.all fun a => iff (.app1 α a) (ex fun b => QF.and (.app1 β b) (.app2 z a b)))) (.all fun u => .all fun v => imp (QF.and (QF.and (.app1 β u) (.app1 β v)) (SameValue z u v)) (AnyKind.Idn u v))
  have h := similar_if hS (.app1 α) (.app1 β) Q β rfl (fun z => QThm.mp (left_limit (S := S) z (.app1 β)) (QThm.mp (inj_rows hS z (.app1 β)) (open% byLogic% 6000))) (fun z => QThm.mp (rows_inj (S := S) z (.app1 β)) (QThm.mp (corr_cut (S := S) (.app2 z) (.app1 α) (.app1 β)) (open% byLogic% 9000)))
  have k : QThm S (imp SmGiven (iff (QF.and SmGiven (ex fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β))) (ex Q))) := QThm.mp h (byLogic% 2000)
  reads% hS k
/-- ✱73·24 -/
theorem granted_73_24 : pmGranted% q73_24 SimGiven := fun {V S} hS R β =>
  have h : QThm S (imp (QF.and (QF.and (OneManyE (.app2 R) EqI) (.all fun b => imp (.app1 β b) (ex fun a => .app2 R a b))) (.all fun u => .all fun v => imp (QF.and (QF.and (.app1 β u) (.app1 β v)) (SameValue R u v)) (AnyKind.Idn u v)))
      (QF.and (ex fun z : V B => Corr (.app2 z) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (Corr (Lim (.app2 R) (.app1 β)) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)))) :=
    QThm.mp (left_limit (S := S) R (.app1 β)) (QThm.mp (inj_rows hS R (.app1 β)) (QThm.mp (limited_similar hS R β) (open% byLogic% 9000)))
  reads% hS (with_sm h)
/-- ✱73·26 -/
theorem granted_73_26 : pmGranted% q73_26 SimGiven := fun {V S} hS R β =>
  have e : QThm S (imp (Tot (.app2 R)) (.all fun b => imp (.app1 β b) (ex fun a => .app2 R a b))) := open% byGuided% 900
  have h : QThm S (imp (QF.and (Tot (.app2 R)) (QF.and (OneManyE (.app2 R) EqI) (OneManyE (fun b a => .app2 R a b) EqI)))
      (QF.and (ex fun z : V B => Corr (.app2 z) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (Corr (Lim (.app2 R) (.app1 β)) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)))) :=
    QThm.mp e (QThm.mp (limits (S := S) R (.app1 β)) (QThm.mp (limited_similar hS R β) (byLogic% 5000)))
  reads% hS (with_sm h)
/-- ✱73·27 -/
theorem granted_73_27 : pmGranted% q73_27 SimGiven := fun {V S} hS R β =>
  have a (J : QF V) (I r : V .ind → V .ind → QF V) : QThm S (imp (AllOne J I r) (QF.and (QF.and (OneManyE r fun x y => QF.and J (I x y)) (OneManyE (fun b a => r a b) fun x y => QF.and J (I x y))) (.all fun b => imp (.app1 β b) (ex fun a => r a b)))) := open% byGuided% 2500
  have a' : QThm S (imp (AllOne (AnyKind.IdG V) AnyKind.Idn (.app2 R)) (QF.and (QF.and (OneManyE (.app2 R) EqI) (OneManyE (fun b a => .app2 R a b) EqI)) (.all fun b => imp (.app1 β b) (ex fun a => .app2 R a b)))) := a (AnyKind.IdG V) AnyKind.Idn (.app2 R)
  have h : QThm S (imp (.all fun x => .all fun y => iff (SameValue R x y) (AnyKind.Idn x y))
      (QF.and (ex fun z : V B => Corr (.app2 z) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)) (Corr (Lim (.app2 R) (.app1 β)) (fun a => ex fun b => QF.and (.app1 β b) (.app2 R a b)) (.app1 β)))) :=
    QThm.mp (chain2 (values_all_one hS R) a') (QThm.mp (limits (S := S) R (.app1 β)) (QThm.mp (limited_similar hS R β) (byLogic% 5000)))
  reads% hS (with_sm h)
/-- ✱73·43 -/
theorem granted_73_43 : pmGranted% q73_43 SimGiven := fun {V S} hS x y =>
  have b (X Y : QF V) : QThm S (QF.and (imp X (imp Y (imp X (imp (QF.and (QF.and Y Y) X) X)))) (imp X (imp Y (imp Y (imp (QF.and (QF.and X X) Y) Y))))) := byLogic% 2000
  have rf (b y x : V .ind) : QThm S (imp (EqI b y) (EqI x x)) := QThm.mp (QThm.mp (QThm.mp AnyKind.eqI_refl (q10_1 (fun x => .all fun y => .all fun z => imp (EqI x y) (EqI z z)) b)) (q10_1 (fun y => .all fun z => imp (EqI b y) (EqI z z)) y)) (q10_1 (fun z => imp (EqI b y) (EqI z z)) x)
  have d (x y z : V .ind) : QThm S (iff (EqI z x) (QF.and (EqI y y) (EqI z x))) := QThm.mp (rf z x y) (byLogic% 1000)
  have h := qandI (qandI (b (EqI x x) (EqI y y)) (q10_11 (d x y))) (q10_11 (d y x))
  have k : QThm S (imp SmGiven (QF.and (QF.and SmGiven (ex fun z : V B => Corr (.app2 z) (fun a => EqI a x) (fun b => EqI b y))) (QF.and (QF.and (QF.and (imp (EqI x x) (imp (EqI y y) (imp (EqI x x) (imp (QF.and (QF.and (EqI y y) (EqI y y)) (EqI x x)) (EqI x x))))) (imp (EqI x x) (imp (EqI y y) (imp (EqI y y) (imp (QF.and (QF.and (EqI x x) (EqI x x)) (EqI y y)) (EqI y y))))))
    (.all fun z => iff (EqI z x) (QF.and (EqI y y) (EqI z x)))) (.all fun z => iff (EqI z y) (QF.and (EqI x x) (EqI z y)))))) := QThm.mp h (QThm.mp (couple_corr hS x y) (byLogic% 4000))
  reads% hS k
end PM.WithoutRed

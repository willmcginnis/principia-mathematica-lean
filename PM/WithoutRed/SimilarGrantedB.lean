import PM.WithoutRed.SimilarGranted
namespace PM.WithoutRed
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-!
  ✱73·141·241·45, "sm" being given: the same for the converse, and the unit classes.
-/
section
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
open AnyKind (Idn EqI IdG)
abbrev LimL (z : V .ind → V .ind → QF V) (α : V .ind → QF V) (a b : V .ind) : QF V := QF.and (z a b) (α a)
abbrev SameArgument (R : V B) (x y : V .ind) : QF V := ex fun z => QF.and (.all fun u => iff (.app2 R x u) (Idn u z)) (.all fun u => iff (.app2 R y u) (Idn u z))
abbrev CutL (z : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QF V := QF.and (QF.and (QF.and (OneManyE (LimL z α) EqI) (OneManyE (fun b a => LimL z α a b) EqI)) (.all fun a => imp (α a) (ex fun b => z a b))) (.all fun b => iff (β b) (ex fun a => QF.and (α a) (z a b)))
theorem cut_corrL (z : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QThm S (iff (CutL z α β) (Corr (LimL z α) α β)) :=
  QThm.mp (cut_corr (S := S) (fun b a => z a b) β α) (open% byLogic% 9000)
theorem corr_cutL (z : V .ind → V .ind → QF V) (α β : V .ind → QF V) : QThm S (imp (Corr z α β) (CutL z α β)) := QThm.mp (corr_cut (S := S) (fun b a => z a b) β α) (open% byLogic% 9000)
include hS
theorem similar_ifL (α : V C) (β : V .ind → QF V) (Q : V B → QF V) (h1 : ∀ z, QThm S (imp (Q z) (CutL (.app2 z) (.app1 α) β))) (h2 : ∀ z, QThm S (imp (Corr (.app2 z) (.app1 α) β) (Q z))) : QThm S (iff (ex fun z : V B => Corr (.app2 z) (.app1 α) β) (ex Q)) :=
  have a (z : V B) : QThm S (imp (Q z) (ex fun z : V B => Corr (.app2 z) (.app1 α) β)) :=
    QThm.mp (given% hS kB fun a b => QF.and (.app2 z a b) (.app1 α a)) (ex_then fun w => QThm.mp (q10_24 (fun z : V B => Corr (.app2 z) (.app1 α) β) w) (QThm.mp (corr_same (S := S) (LimL (.app2 z) (.app1 α)) (.app2 w) (.app1 α) β) (QThm.mp (cut_corrL (S := S) (.app2 z) (.app1 α) β) (QThm.mp (h1 z) (byLogic% 3000)))))
  have b (z : V B) : QThm S (imp (Corr (.app2 z) (.app1 α) β) (ex Q)) := chain2 (h2 z) (q10_24 Q z)
  QThm.mp (ex_then a) (QThm.mp (ex_then b) (byLogic% 1000))
theorem inj_cols (R : V B) (α : V .ind → QF V) : QThm S (imp (OneMany fun y x => .app2 R x y) (imp (.all fun y => .all fun z => imp (QF.and (QF.and (α y) (α z)) (SameArgument R y z)) (Idn y z)) (OneManyE (LimL (.app2 R) α) EqI))) :=
  have ie (u x y : V .ind) : QThm S (imp (EqI u u) (imp (Idn x y) (EqI x y))) := QThm.mp (QThm.mp AnyKind.idn_eqI (q10_1 (fun u => .all fun x => .all fun y => imp (EqI u u) (imp (Idn x y) (EqI x y))) u)) (q11_1 (fun x y => imp (EqI u u) (imp (Idn x y) (EqI x y))) x y)
  have p (a y z : V .ind) : QThm S (imp (QF.and (OneMany fun y x => .app2 R x y) (.all fun y => .all fun z => imp (QF.and (QF.and (α y) (α z)) (SameArgument R y z)) (Idn y z))) (imp (LimL (.app2 R) α y a) (imp (LimL (.app2 R) α z a) (EqI y z)))) :=
    QThm.mp (the_only' hS R y a) (QThm.mp (the_only' hS R z a) (QThm.mp (q10_24 (fun c => QF.and (.all fun u => iff (.app2 R y u) (Idn u c)) (.all fun u => iff (.app2 R z u) (Idn u c))) a) (QThm.mp (of_one_many (S := S) (fun y x => .app2 R x y) EqI y a a) (QThm.mp (ie a y z) (QThm.mp (q11_1 (fun y z => imp (QF.and (QF.and (α y) (α z)) (SameArgument R y z)) (Idn y z)) y z) (open% byLogic% 9000))))))
  QThm.mp (one_many_of (w := LimL (.app2 R) α) p) (byLogic% 1000)
omit hS in
theorem cols_inj (R : V B) (α : V .ind → QF V) : QThm S (imp (OneManyE (.app2 R) EqI) (.all fun y => .all fun z => imp (QF.and (QF.and (α y) (α z)) (SameArgument R y z)) (Idn y z))) :=
  have p (y z c : V .ind) : QThm S (imp (QF.and (.all fun u => iff (.app2 R y u) (Idn u c)) (.all fun u => iff (.app2 R z u) (Idn u c))) (imp (OneManyE (.app2 R) EqI) (Idn y z))) :=
    have i2 (x y : V .ind) : QThm S (imp (EqI x y) (Idn x y)) := QL.t3_27 _ _
    QThm.mp (AnyKind.idn_refl c) (QThm.mp (i2 y z) (QThm.mp (of_one_many (S := S) (.app2 R) EqI c y z) (QThm.mp (q10_1 (fun u => iff (.app2 R y u) (Idn u c)) c) (QThm.mp (q10_1 (fun u => iff (.app2 R z u) (Idn u c)) c) (open% byLogic% 9000)))))
  q10_11_21 fun y => q10_11_21 fun z => QThm.mp (ex_then (p y z)) (open% byLogic% 1500)
omit hS in
theorem right_limit (R : V B) (α : V .ind → QF V) : QThm S (imp (OneManyE (fun b a => .app2 R a b) EqI) (OneManyE (fun b a => LimL (.app2 R) α a b) EqI)) :=
  have l (E z m : V .ind → V .ind → QF V) : QThm S (imp (OneManyE z E) (imp (.all fun a => .all fun b => imp (m a b) (z a b)) (OneManyE m E))) := open% byGuided% 1500
  have p : QThm S (.all fun b => .all fun a => imp (LimL (.app2 R) α a b) (.app2 R a b)) := q11_11 fun a b => QL.t3_26 _ _
  QThm.mp p (QThm.mp (l EqI (fun b a => .app2 R a b) (fun b a => LimL (.app2 R) α a b)) (QL.t2_04 _ _ _))
/-- z is a unit class, or null where identity is not given -/
theorem unit_form (z : V C) : QThm S (imp (.or (QF.and (ex fun u => .app1 z u) (.all fun x => .all fun y => imp (.app1 z x) (imp (.app1 z y) (EqI x y)))) (QF.and (.neg (ex fun u => .app1 z u)) (ex fun u => .neg (EqI u u)))) (ex fun c => .all fun a => iff (.app1 z a) (EqI a c))) :=
  have rf (b y x : V .ind) : QThm S (imp (EqI b y) (EqI x x)) := QThm.mp (QThm.mp (QThm.mp AnyKind.eqI_refl (q10_1 (fun x => .all fun y => .all fun z => imp (EqI x y) (EqI z z)) b)) (q10_1 (fun y => .all fun z => imp (EqI b y) (EqI z z)) y)) (q10_1 (fun z => imp (EqI b y) (EqI z z)) x)
  have sy (x y : V .ind) : QThm S (imp (EqI x y) (EqI y x)) := QThm.mp (AnyKind.eqI_symm hS.low) (q11_1 (fun x y => imp (EqI x y) (EqI y x)) x y)
  have sm (u v : V .ind) : QThm S (imp (EqI u v) (imp (.app1 z u) (.app1 z v))) := QThm.mp (same_member hS z) (q11_1 (fun u v => imp (EqI u v) (imp (.app1 z u) (.app1 z v))) u v)
  have p1 (c a : V .ind) : QThm S (imp (QF.and (.app1 z c) (.all fun x => .all fun y => imp (.app1 z x) (imp (.app1 z y) (EqI x y)))) (iff (.app1 z a) (EqI a c))) :=
    QThm.mp (sy a c) (QThm.mp (sm c a) (QThm.mp (q11_1 (fun x y => imp (.app1 z x) (imp (.app1 z y) (EqI x y))) a c) (byLogic% 3000)))
  have p2 (c a : V .ind) : QThm S (imp (QF.and (.neg (EqI c c)) (.neg (ex fun u => .app1 z u))) (iff (.app1 z a) (EqI a c))) := QThm.mp (rf a c c) (QThm.mp (q10_24 (fun u => .app1 z u) a) (byLogic% 3000))
  have q1 (c : V .ind) := chain2 (q10_11_21 (p1 c)) (q10_24 (fun c => .all fun a => iff (.app1 z a) (EqI a c)) c)
  have q2 (c : V .ind) := chain2 (q10_11_21 (p2 c)) (q10_24 (fun c => .all fun a => iff (.app1 z a) (EqI a c)) c)
  have t1 : QThm S (imp (ex fun u => .app1 z u) (imp (.all fun x => .all fun y => imp (.app1 z x) (imp (.app1 z y) (EqI x y))) (ex fun c => .all fun a => iff (.app1 z a) (EqI a c)))) := ex_then fun c => QThm.mp (q1 c) (byLogic% 1500)
  have t2 : QThm S (imp (ex fun u => .neg (EqI u u)) (imp (.neg (ex fun u => .app1 z u)) (ex fun c => .all fun a => iff (.app1 z a) (EqI a c)))) := ex_then fun c => QThm.mp (q2 c) (byLogic% 1500)
  QThm.mp t1 (QThm.mp t2 (byLogic% 3000))
omit hS in
theorem corr_domain (w : V .ind → V .ind → QF V) (α α' β : V .ind → QF V) : QThm S (imp (.all fun a => iff (α a) (α' a)) (imp (Corr w α' β) (Corr w α β))) :=
  have d : QThm S (imp (.all fun a => iff (α a) (α' a)) (imp (.all fun a => iff (α' a) (ex fun b => w a b)) (.all fun a => iff (α a) (ex fun b => w a b)))) := byGuided% 900
  QThm.mp d (open% byLogic% 6000)
theorem corr_unit (w : V B) (z : V C) (x : V .ind) : QThm S (imp (Corr (.app2 w) (.app1 z) (fun b => EqI b x)) (.or (QF.and (ex fun u => .app1 z u) (.all fun x => .all fun y => imp (.app1 z x) (imp (.app1 z y) (EqI x y)))) (QF.and (.neg (ex fun u => .app1 z u)) (ex fun u => .neg (EqI u u))))) :=
  let H : QF V := Corr (.app2 w) (.app1 z) (fun b => EqI b x)
  have i2 (x y : V .ind) : QThm S (imp (EqI x y) (Idn x y)) := QL.t3_27 _ _
  have cr (u c y : V .ind) : QThm S (imp (EqI c y) (iff (.app2 w u c) (.app2 w u y))) := chain2 (i2 c y) (QThm.mp (same_at_right hS w y) (q11_1 (fun u c => imp (Idn c y) (iff (.app2 w u c) (.app2 w u y))) u c))
  have to (a b : V .ind) : QThm S (imp (.app2 w a b) (imp H (.app2 w a x))) := QThm.mp (cr a b x) (QThm.mp (q10_24 (fun a => .app2 w a b) a) (QThm.mp (q10_1 (fun b => iff (EqI b x) (ex fun a => .app2 w a b)) b) (open% byLogic% 5000)))
  have at_ (a : V .ind) : QThm S (imp H (imp (.app1 z a) (.app2 w a x))) := QThm.mp (ex_then (to a)) (QThm.mp (q10_1 (fun a => iff (.app1 z a) (ex fun b => .app2 w a b)) a) (open% byLogic% 5000))
  have one (a b : V .ind) : QThm S (imp H (imp (.app1 z a) (imp (.app1 z b) (EqI a b)))) := QThm.mp (at_ a) (QThm.mp (at_ b) (QThm.mp (of_one_many (S := S) (.app2 w) EqI x a b) (open% byLogic% 5000)))
  have in_ (a : V .ind) : QThm S (imp (.app2 w a x) (imp H (ex fun u => .app1 z u))) := QThm.mp (q10_24 (fun b => .app2 w a b) x) (QThm.mp (q10_24 (fun u => .app1 z u) a) (QThm.mp (q10_1 (fun a => iff (.app1 z a) (ex fun b => .app2 w a b)) a) (open% byLogic% 5000)))
  have no : QThm S (imp H (imp (.neg (ex fun u => .app1 z u)) (ex fun u => .neg (EqI u u)))) := QThm.mp (ex_then in_) (QThm.mp (q10_24 (fun u => .neg (EqI u u)) x) (QThm.mp (q10_1 (fun b => iff (EqI b x) (ex fun a => .app2 w a b)) x) (open% byLogic% 5000)))
  QThm.mp no (QThm.mp (q10_11_21 fun a => q10_11_21 fun b => one a b) (byLogic% 3000))
end
open AnyKind (EqI)
/-- ✱73·45 -/
theorem granted_73_45 : pmGranted% q73_45 SimGiven := fun {V S} hS x =>
  have a (z : V C) (c : V .ind) : QThm S (imp (.all fun a => iff (.app1 z a) (EqI a c)) (ex fun w : V B => Corr (.app2 w) (.app1 z) (fun b => EqI b x))) :=
    QThm.mp (couple_corr hS c x) (ex_then fun w => QThm.mp (q10_24 (fun w : V B => Corr (.app2 w) (.app1 z) (fun b => EqI b x)) w) (QThm.mp (corr_domain (S := S) (.app2 w) (.app1 z) (fun a => EqI a c) (fun b => EqI b x)) (byLogic% 2000)))
  have h (z : V C) := QThm.mp (chain2 (unit_form hS z) (ex_then (a z))) (QThm.mp (ex_then fun w => corr_unit hS w z x) (byLogic% 3000 : QThm S (imp (imp (ex fun w : V B => Corr (.app2 w) (.app1 z) (fun b => EqI b x)) (.or (QF.and (ex fun u => .app1 z u) (.all fun x => .all fun y => imp (.app1 z x) (imp (.app1 z y) (EqI x y)))) (QF.and (.neg (ex fun u => .app1 z u)) (ex fun u => .neg (EqI u u)))))
    (imp (imp (.or (QF.and (ex fun u => .app1 z u) (.all fun x => .all fun y => imp (.app1 z x) (imp (.app1 z y) (EqI x y)))) (QF.and (.neg (ex fun u => .app1 z u)) (ex fun u => .neg (EqI u u)))) (ex fun w : V B => Corr (.app2 w) (.app1 z) (fun b => EqI b x)))
      (imp SmGiven (iff (.or (QF.and (ex fun u => .app1 z u) (.all fun x => .all fun y => imp (.app1 z x) (imp (.app1 z y) (EqI x y)))) (QF.and (.neg (ex fun u => .app1 z u)) (ex fun u => .neg (EqI u u)))) (QF.and SmGiven (ex fun w : V B => Corr (.app2 w) (.app1 z) (fun b => EqI b x)))))))))
  have k : QThm S (imp SmGiven (.all fun z : V C => iff (.or (QF.and (ex fun u => .app1 z u) (.all fun x => .all fun y => imp (.app1 z x) (imp (.app1 z y) (EqI x y)))) (QF.and (.neg (ex fun u => .app1 z u)) (ex fun u => .neg (EqI u u)))) (QF.and SmGiven (ex fun w : V B => Corr (.app2 w) (.app1 z) (fun b => EqI b x))))) := q10_11_21 h
  reads% hS k
/-- ✱73·141 -/
theorem granted_73_141 : pmGranted% q73_141 SimGiven := fun {V S} hS α β =>
  let Q : V B → QF V := fun z => QF.and (QF.and (QF.and (OneManyE (fun b a => .app2 z a b) EqI) (.all fun a => imp (.app1 α a) (ex fun b => .app2 z a b))) (.all fun b => iff (.app1 β b) (ex fun a => QF.and (.app1 α a) (.app2 z a b)))) (.all fun u => .all fun v => imp (QF.and (QF.and (.app1 α u) (.app1 α v)) (SameArgument z u v)) (AnyKind.Idn u v))
  have h := similar_ifL hS α (.app1 β) Q (fun z => QThm.mp (right_limit (S := S) z (.app1 α)) (QThm.mp (inj_cols hS z (.app1 α)) (open% byLogic% 6000))) (fun z => QThm.mp (cols_inj (S := S) z (.app1 α)) (QThm.mp (corr_cutL (S := S) (.app2 z) (.app1 α) (.app1 β)) (open% byLogic% 9000)))
  have k : QThm S (imp SmGiven (iff (QF.and SmGiven (ex fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β))) (ex Q))) := QThm.mp h (byLogic% 2000)
  reads% hS k
/-- α↿R -/
abbrev LimF {V : Ty → Type} (z : V .ind → V .ind → QF V) (α : V .ind → QF V) (a b : V .ind) : QF V := QF.and (α a) (z a b)
/-- ✱73·241 -/
theorem granted_73_241 : pmGranted% q73_241 SimGiven := fun {V S} hS R α =>
  have g : QThm S (imp (Corr (LimF (.app2 R) (.app1 α)) (.app1 α) (fun b => ex fun a => QF.and (.app1 α a) (.app2 R a b))) (ex fun z : V B => Corr (.app2 z) (.app1 α) (fun b => ex fun a => QF.and (.app1 α a) (.app2 R a b)))) :=
    QThm.mp (given% hS kB fun a b => QF.and (.app1 α a) (.app2 R a b)) (ex_then fun w => QThm.mp (q10_24 (fun z : V B => Corr (.app2 z) (.app1 α) (fun b => ex fun a => QF.and (.app1 α a) (.app2 R a b))) w) (QThm.mp (corr_same (S := S) (LimF (.app2 R) (.app1 α)) (.app2 w) (.app1 α) (fun b => ex fun a => QF.and (.app1 α a) (.app2 R a b))) (byLogic% 3000)))
  have s : QThm S (iff (OneManyE (LimL (.app2 R) (.app1 α)) EqI) (OneManyE (LimF (.app2 R) (.app1 α)) EqI)) := open% byGuided% 3000
  have s' : QThm S (iff (OneManyE (fun b a => LimL (.app2 R) (.app1 α) a b) EqI) (OneManyE (fun b a => LimF (.app2 R) (.app1 α) a b) EqI)) := open% byGuided% 3000
  have d : QThm S (iff (.all fun a => imp (.app1 α a) (ex fun b => .app2 R a b)) (.all fun a => iff (.app1 α a) (ex fun b => QF.and (.app1 α a) (.app2 R a b)))) := byGuided% 1500
  have r : QThm S (.all fun b => iff (ex fun a => QF.and (.app1 α a) (.app2 R a b)) (ex fun a => QF.and (.app1 α a) (.app2 R a b))) := q10_11 fun b => iff_refl' _
  have h : QThm S (imp (QF.and (QF.and (OneManyE (fun b a => .app2 R a b) EqI) (.all fun a => imp (.app1 α a) (ex fun b => .app2 R a b))) (.all fun u => .all fun v => imp (QF.and (QF.and (.app1 α u) (.app1 α v)) (SameArgument R u v)) (AnyKind.Idn u v)))
      (QF.and (ex fun z : V B => Corr (.app2 z) (.app1 α) (fun b => ex fun a => QF.and (.app1 α a) (.app2 R a b))) (QF.and (QF.and (OneManyE (LimF (.app2 R) (.app1 α)) EqI) (OneManyE (fun b a => LimF (.app2 R) (.app1 α) a b) EqI)) (.all fun a => iff (.app1 α a) (ex fun b => QF.and (.app1 α a) (.app2 R a b)))))) :=
    QThm.mp (right_limit (S := S) R (.app1 α)) (QThm.mp (inj_cols hS R (.app1 α)) (QThm.mp s (QThm.mp s' (QThm.mp d (QThm.mp r (QThm.mp g (byLogic% 9000)))))))
  reads% hS (with_sm h)
/-- ✱73·33 -/
theorem granted_73_33 : pmGranted% q73_33 SimGiven := fun {V S} hS =>
  let S1 : V C → V C → QF V := fun α β => ex fun z : V B => Corr (.app2 z) (.app1 α) (.app1 β)
  have t (α β : V C) : QThm S (imp (S1 α β) (S1 β α)) := ex_then fun z => QThm.mp (given% hS kB fun a b => .app2 z b a) (ex_then fun w => QThm.mp (q10_24 (fun z : V B => Corr (.app2 z) (.app1 β) (.app1 α)) w) (QThm.mp (corr_same (S := S) (fun a b => .app2 z b a) (.app2 w) (.app1 β) (.app1 α)) (open% byLogic% 9000)))
  have u (α β : V C) : QThm S (iff (S1 α β) (S1 β α)) := QThm.mp (t α β) (QThm.mp (t β α) (byLogic% 500))
  have a (H : QF V) (s g : V C → V C → QF V) : QThm S (imp (.all fun y => .all fun z => iff (s y z) (s z y)) (imp H (iff (QF.and H (.all fun y => .all fun z => iff (g y z) (s z y))) (.all fun y => .all fun z => iff (g y z) (s y z))))) := byGuided% 2500
  let app : V (Arg.rel (.cls (.ind .ind)) (.cls (.ind .ind))).ty → V C → V C → QF V := fun g y z => Arg.app (.rel (.cls (.ind .ind)) (.cls (.ind .ind))) g (Arg.app (.cls (.ind .ind)) y) (Arg.app (.cls (.ind .ind)) z)
  have k : QThm S (imp SmGiven (QF.and SmGiven (.all fun g => iff (QF.and SmGiven (.all fun y => .all fun z => iff (app g y z) (S1 z y))) (.all fun y => .all fun z => iff (app g y z) (S1 y z))))) :=
    QThm.mp (q10_11_21 fun g => QThm.mp (q11_11 u) (a SmGiven S1 (app g))) (byLogic% 1000)
  reads% hS k
end PM.WithoutRed

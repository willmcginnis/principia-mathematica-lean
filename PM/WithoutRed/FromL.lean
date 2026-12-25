import PM.WithoutRed.Correlators
import PM.WithoutRed.RowMissing
import PM.WithoutRed.OneStep.Statement
/-!
  What one relative product gives (docs/REDUCIBILITY_MAP_RELATIONS.md). For predicative P from individuals to relations of individuals, and Q back, let some predicative relation agree
  with P | Q (✱34·01): `LU` (PM/WithoutRed/OneStep/Statement.lean). This is ✱12·11 at one function, `(∃R) . xPR . RQy`, of the next order; it is not a principle other than reducibility. It gives identity of individuals, the
  sum and the product of every class of classes of individuals, and those of every class of relations between individuals.
-/
namespace PM.WithoutRed.FromL
open QF Given
set_option Elab.async false
set_option maxHeartbeats 0
open Lean Meta Elab Term SpareRed in
/-- `rep2% hS (fun x y => φ)` is the proof that φ is granted as a function of x and y by the third reading -/
elab "rep2% " hS:term:max ψ:term : term <= ty => do
  let hS ← elabTerm hS none
  let c ← formsCtx hS
  let ty ← instantiateMVars ty
  let (``Rep2, #[_, a, b, _, _]) := ty.getAppFnArgs | throwError "no Rep2: {ty}"
  let t ← mkArrow (mkApp c.V a) (← mkArrow (mkApp c.V b) (mkApp (mkConst ``QF) c.V))
  let ψ ← elabTermEnsuringType ψ t
  synthesizeSyntheticMVarsNoPostponing
  ByForms.repFrm c (← instantiateMVars ψ) true (← Tableau.tyForm a) (← Tableau.tyForm b)
section
variable (V : Ty → Type)
/-- Every class of classes of individuals has a sum, and a product; and every class of relations between individuals. -/
abbrev ClassSums : QF V := .all fun κ : V (Arg.cls (.cls (.ind .ind))).ty => ex fun φ : V C => .all fun x => iff (ex fun γ : V C => QF.and (InC κ γ) (.app1 γ x)) (.app1 φ x)
abbrev ClassProducts : QF V := .all fun κ : V (Arg.cls (.cls (.ind .ind))).ty => ProductGiven κ
abbrev RelationSums : QF V := .all fun lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty => SumGiven2 lam
abbrev RelationProducts : QF V := .all fun lam : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty => ProductGiven2 lam
end
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S)
/-- The principle at P and Q with the values p and q. -/
theorem at_ {p : V .ind → V B → QF V} {q : V B → V .ind → QF V} (hp : Rep2 S p) (hq : Rep2 S q) : QThm S (imp LU (ex fun f : V B => .all fun x => .all fun y => iff (ex fun R => QF.and (p x R) (q R y)) (.app2 f x y))) :=
  have s (P : V (Ty.pred2 .ind B)) (Q : V (Ty.pred2 B .ind)) (f : V B) : QThm S (imp (.all fun x => .all fun R => iff (p x R) (.app2 P x R)) (imp (.all fun R => .all fun y => iff (q R y) (.app2 Q R y))
      (imp (.all fun x => .all fun y => iff (ex fun R => QF.and (.app2 P x R) (.app2 Q R y)) (.app2 f x y)) (.all fun x => .all fun y => iff (ex fun R => QF.and (p x R) (q R y)) (.app2 f x y))))) := byGuided% 600
  have l {α β γ : Ty} (A : V α → QF V) (A' : V β → QF V) (K : V α → V β → V γ → QF V) (G : V γ → QF V) (h : ∀ P Q f, QThm S (imp (A P) (imp (A' Q) (imp (K P Q f) (G f))))) : QThm S (imp (ex A) (imp (ex A') (imp (.all fun P => .all fun Q => ex fun f => K P Q f) (ex G)))) :=
    have o (P : V α) (Q : V β) : QThm S (imp (A P) (imp (A' Q) (imp (.all fun P => .all fun Q => ex fun f => K P Q f) (ex G)))) :=
      QThm.mp (q11_1 (fun P Q => ex fun f => K P Q f) P Q) (QThm.mp (ex_then fun f => QThm.mp (q10_24 G f) (QThm.mp (h P Q f) (byLogic% 1500 : QThm S (imp (imp (A P) (imp (A' Q) (imp (K P Q f) (G f)))) (imp (imp (G f) (ex G)) (imp (K P Q f) (imp (A P) (imp (A' Q) (ex G))))))))) (byLogic% 1500))
    have i (P : V α) : QThm S (imp (ex A') (imp (A P) (imp (.all fun P => .all fun Q => ex fun f => K P Q f) (ex G)))) := ex_then fun Q => QThm.mp (o P Q) (byLogic% 500)
    ex_then fun P => QThm.mp (i P) (byLogic% 500)
  QThm.mp hq (QThm.mp hp (l _ _ _ _ s))
/-- and a function with the same values -/
theorem at_iff {p : V .ind → V B → QF V} {q : V B → V .ind → QF V} {ψ : V .ind → V .ind → QF V} (hp : Rep2 S p) (hq : Rep2 S q) (h : ∀ x y, QThm S (iff (ψ x y) (ex fun R => QF.and (p x R) (q R y)))) :
    QThm S (imp LU (ex fun f : V B => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y))) :=
  have l (A A' : V .ind → V .ind → QF V) : QThm S (imp (.all fun x => .all fun y => iff (A x y) (A' x y)) (imp (ex fun f : V B => .all fun x => .all fun y => iff (A' x y) (.app2 f x y)) (ex fun f : V B => .all fun x => .all fun y => iff (A x y) (.app2 f x y)))) := byGuided% 600
  qsyl (at_ hp hq) (QThm.mp (q11_11 h) (l _ _))
include hS
/-- x differs from y just when some relation holds of x and x and not of y and y. -/
theorem identity : QThm S (imp LU (IdentGiven V)) :=
  have h (x y : V .ind) : QThm S (iff (.neg (AnyKind.Idn x y)) (ex fun R : V B => QF.and (.app2 R x x) (.neg (.app2 R y y)))) := byForms% hS 9 [Given.apart (S := S), box hS, AnyKind.has_univ hS.low] 900
  have k (f : V B) : QThm S (imp (.all fun x => .all fun y => iff (.neg (AnyKind.Idn x y)) (.app2 f x y)) (IdentGiven V)) := byForms% hS 9 [Given.identity (S := S), given% hS kB fun x y => .neg (.app2 f x y)] 900
  qsyl (at_iff (rep2% hS fun x R => .app2 R x x) (rep2% hS fun R y => .neg (.app2 R y y)) h) (ex_then k)
omit hS in
theorem combine {τ : Ty} (H M G : QF V) (F : V τ → QF V) (f : QThm S (imp M (ex F))) (j : ∀ z, QThm S (imp H (imp (F z) G))) : QThm S (imp H (imp M G)) :=
  QThm.mp (q10_11 j) (QThm.mp f (byLogic% 2000 : QThm S (imp (imp M (ex F)) (imp (.all fun z => imp H (imp (F z) G)) (imp H (imp M G))))))
/-- a class of classes κ, said of the relations: K!R says that a class of the t with tRt is in κ -/
abbrev Said (κ : V (Arg.cls (.cls (.ind .ind))).ty) (K : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) : QF V := .all fun R => iff (ex fun γ : V C => QF.and (.all fun t => iff (.app2 R t t) (.app1 γ t)) (InC κ γ)) (InR K R)
/-- a class ψ is given, if ψx says that some relation has p with x and is in K -/
theorem class_from (κ : V (Arg.cls (.cls (.ind .ind))).ty) (p : V .ind → V B → QF V) (hp : Rep2 S p) (ψ : V .ind → QF V)
    (h : ∀ (K : V (Arg.cls (.rel (.ind .ind) (.ind .ind))).ty) (x : V .ind), QThm S (imp (Said κ K) (iff (ψ x) (ex fun R : V B => QF.and (p x R) (InR K R))))) :
    QThm S (imp LU (ex fun φ : V C => .all fun x => iff (ψ x) (.app1 φ x))) :=
  have g := given% hS (.cls (.rel (.ind .ind) (.ind .ind))) fun R => ex fun γ : V C => QF.and (.all fun t => iff (.app2 R t t) (.app1 γ t)) (InC κ γ)
  have k (f : V B) (ψ χ : V .ind → QF V) : QThm S (imp (.all fun x => iff (ψ x) (χ x)) (imp (.all fun x => .all fun y : V .ind => iff (χ x) (.app2 f x y)) (ex fun φ : V C => .all fun x => iff (ψ x) (.app1 φ x)))) :=
    QThm.mp (given% hS kC fun x => .app2 f x x) (byGuided% 600)
  QThm.mp g (ex_then fun K => combine (S := S) _ _ _ _ (at_ (S := S) hp (rep2% hS fun R (_ : V .ind) => InR K R)) fun f => qsyl (AnyKind.split_all (h K)) (k f ψ fun x => ex fun R : V B => QF.and (p x R) (InR K R)))
/-- The sum of κ. x is in it just when some relation holds of x and x, and the class of the t with tRt is a member of κ. -/
theorem class_sums : QThm S (imp LU (ClassSums V)) := AnyKind.split_all fun κ => class_from hS κ (fun x R => .app2 R x x) (rep2% hS fun x R => .app2 R x x) _ fun K x => byForms% hS 9 [box hS] 900
/-- The product of κ, by what is not in it -/
theorem class_products : QThm S (imp LU (ClassProducts V)) := AnyKind.split_all fun κ =>
  have p (κ' : V C → QF V) (K' : V B → QF V) (x : V .ind) (γ : V C) (R : V B) : QThm S (imp (.all fun t => .all fun u => iff (QF.and (.app1 γ t) (.app1 γ u)) (.app2 R t u)) (imp (.all fun R => iff (ex fun γ : V C => QF.and (.all fun t => iff (.app2 R t t) (.app1 γ t)) (κ' γ)) (K' R)) (imp (QF.and (κ' γ) (.neg (.app1 γ x))) (QF.and (.neg (.app2 R x x)) (K' R))))) := byGuided% 2500
  have c (κ' : V C → QF V) (K' : V B → QF V) (x : V .ind) (R : V B) : QThm S (imp (QF.and (.neg (.app2 R x x)) (K' R)) (imp (.all fun R => iff (ex fun γ : V C => QF.and (.all fun t => iff (.app2 R t t) (.app1 γ t)) (κ' γ)) (K' R)) (ex fun γ : V C => QF.and (κ' γ) (.neg (.app1 γ x))))) := byGuided% 2500
  have d (κ' : V C → QF V) (K' : V B → QF V) (x : V .ind) (γ : V C) : QThm S (imp (QF.and (κ' γ) (.neg (.app1 γ x))) (imp (.all fun R => iff (ex fun γ : V C => QF.and (.all fun t => iff (.app2 R t t) (.app1 γ t)) (κ' γ)) (K' R)) (ex fun R : V B => QF.and (.neg (.app2 R x x)) (K' R)))) :=
    QThm.mp (given% hS kB fun t u => QF.and (.app1 γ t) (.app1 γ u)) (ex_then fun R => QThm.mp (q10_24 (fun R : V B => QF.and (.neg (.app2 R x x)) (K' R)) R) (QThm.mp (p κ' K' x γ R) (byLogic% 2500)))
  have e (κ' : V C → QF V) (K' : V B → QF V) (x : V .ind) : QThm S (imp (.all fun R => iff (ex fun γ : V C => QF.and (.all fun t => iff (.app2 R t t) (.app1 γ t)) (κ' γ)) (K' R)) (iff (ex fun γ : V C => QF.and (κ' γ) (.neg (.app1 γ x))) (ex fun R : V B => QF.and (.neg (.app2 R x x)) (K' R)))) :=
    QThm.mp (ex_then (d κ' K' x)) (QThm.mp (ex_then (c κ' K' x)) (byLogic% 1500))
  have n := class_from hS κ (fun x R => .neg (.app2 R x x)) (rep2% hS fun x R => .neg (.app2 R x x)) (fun x => ex fun γ : V C => QF.and (InC κ γ) (.neg (.app1 γ x))) fun K x => e (InC κ) (InR K) x
  qsyl n (ex_then fun φ => byForms% hS 9 [given% hS kC fun x => .neg (.app1 φ x)] 700)
omit hS in
/-- for a function ψ that says the same of identical things in its second place: y belongs to some class of things t with ψ(x, t) -/
theorem by_class (ψ : V .ind → V .ind → QF V) (hψ : ∀ x y z, QThm S (imp (AnyKind.Idn y z) (imp (ψ x y) (ψ x z)))) (hS : Presupposes .presupposed S) (x y : V .ind) :
    QThm S (imp (IdentGiven V) (iff (ψ x y) (ex fun R : V B => QF.and (.all fun t => imp (.app2 R t t) (ψ x t)) (.app2 R y y)))) :=
  have g : QThm S (imp (IdentGiven V) (ex fun R : V B => .all fun t => .all fun u => iff (QF.and (AnyKind.EqI t y) (AnyKind.EqI u y)) (.app2 R t u))) := QThm.mp (given% hS kB fun t u => QF.and (AnyKind.EqI t y) (AnyKind.EqI u y)) (QL.t2_02 _ _)
  have a (q : V .ind → QF V) (R : V B) : QThm S (imp (.all fun t => .all fun u => iff (QF.and (AnyKind.EqI t y) (AnyKind.EqI u y)) (.app2 R t u)) (imp (IdentGiven V) (imp (.all fun z => imp (AnyKind.Idn y z) (imp (q y) (q z))) (imp (q y) (QF.and (.all fun t => imp (.app2 R t t) (q t)) (.app2 R y y)))))) := byForms% hS 9 [] 700
  have l (A G : V B → QF V) (J q p : QF V) : QThm S (imp (imp J (ex A)) (imp (.all fun R => imp (A R) (imp J (imp q (imp p (G R))))) (imp q (imp (imp (ex G) p) (imp J (iff p (ex G))))))) := byGuided% 700
  have b (q : V .ind → QF V) : QThm S (imp (ex fun R : V B => QF.and (.all fun t => imp (.app2 R t t) (q t)) (.app2 R y y)) (q y)) := byGuided% 300
  QThm.mp (b (ψ x)) (QThm.mp (q10_11 fun z => hψ x y z) (QThm.mp (q10_11 (a (ψ x))) (QThm.mp g (l _ _ _ _ _))))
/-- a relation ψ is given, if the function that all members t of a class have ψ(x, t) is granted -/
theorem relation_from (ψ : V .ind → V .ind → QF V) (hψ : ∀ x y z, QThm S (imp (AnyKind.Idn y z) (imp (ψ x y) (ψ x z)))) (hr : Rep2 S fun x (R : V B) => .all fun t => imp (.app2 R t t) (ψ x t)) :
    QThm S (imp LU (ex fun f : V B => .all fun x => .all fun y => iff (ψ x y) (.app2 f x y))) :=
  have l (A A' : V .ind → V .ind → QF V) (J M : QF V) : QThm S (imp (imp M J) (imp (imp J (.all fun x => .all fun y => iff (A x y) (A' x y))) (imp (imp M (ex fun f : V B => .all fun x => .all fun y => iff (A' x y) (.app2 f x y))) (imp M (ex fun f : V B => .all fun x => .all fun y => iff (A x y) (.app2 f x y)))))) := byGuided% 900
  QThm.mp (at_ hr (rep2% hS fun R y => .app2 R y y)) (QThm.mp (AnyKind.split_all fun x => AnyKind.split_all fun y => by_class ψ hψ hS x y) (QThm.mp (identity hS) (l _ _ _ _)))
theorem relation_sums : QThm S (imp LU (RelationSums V)) := AnyKind.split_all fun lam => relation_from hS (fun x y => ex fun R => QF.and (InR lam R) (.app2 R x y)) (fun x y z => byForms% hS 9 [] 700) (rep2% hS fun x R => .all fun t => imp (.app2 R t t) (ex fun T : V B => QF.and (InR lam T) (.app2 T x t)))
theorem relation_products : QThm S (imp LU (RelationProducts V)) := AnyKind.split_all fun lam => relation_from hS (fun x y => .all fun R => imp (InR lam R) (.app2 R x y)) (fun x y z => byForms% hS 9 [] 700) (rep2% hS fun x R => .all fun t => imp (.app2 R t t) (.all fun T : V B => imp (InR lam T) (.app2 T x t)))
end PM.WithoutRed.FromL

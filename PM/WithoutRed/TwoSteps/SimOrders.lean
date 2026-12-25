import PM.WithoutRed.TwoSteps.Match
import PM.WithoutRed.FromL
/-!
  On the reading of p. 56 "sm" is given, at the three types of Match.lean.
-/
open PM PM.WithoutRed PM.WithoutRed.Sem QF
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed ByForms in
/-- the proof that φ is granted as a function of α and β by the reading of p. 56 -/
elab "orders2% " hS:term:max ψ:term : term <= ty => do
  let hS ← elabTerm hS none
  let c ← formsCtx hS
  let ty ← instantiateMVars ty
  let (``Rep2, #[_, a, b, _, _]) := ty.getAppFnArgs | throwError "no Rep2: {ty}"
  let t ← mkArrow (mkApp c.V a) (← mkArrow (mkApp c.V b) (mkApp (mkConst ``QF) c.V))
  let ψ ← elabTermEnsuringType ψ t
  synthesizeSyntheticMVarsNoPostponing
  let ψ ← instantiateMVars ψ
  let a ← Tableau.tyForm a; let b ← Tableau.tyForm b
  let A ← withLocalDeclD `x (mkApp c.V a) fun x => withLocalDeclD `y (mkApp c.V b) fun y => do ByForms.reify c.V [(x, a), (y, b)] (mkAppN ψ #[x, y]).headBeta
  let pf := mkAppN (mkConst ``rep2_frm) #[c.V, c.S, a, b, mkConst ``Apparent.orders, c.hS, A]
  let .forallE _ d _ _ ← whnfR (← inferType pf) | throwError "rep2_frm"
  unless (← withDefault (whnf d.appFn!.appArg!)).isConstOf ``Bool.true do throwError "not granted"
  return mkApp pf (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))
end SpareRed
namespace PM.WithoutRed
variable {V : Ty → Type} {S : Sys V}
/-- On the reading of p. 56 "sm" is given, at the three types: no variable in its definition is of higher order than α. -/
theorem simF_orders (hS : Presupposes .orders S) : QThm S (SimF V) := (orders2% hS fun α β => SimT V α β : Rep2 S (a := Ty.pred1 .ind) (b := Ty.pred1 .ind) _)
theorem simCF_orders (hS : Presupposes .orders S) : QThm S (SimCF V) := (orders2% hS fun α β => SimAtT (Ty.pred1 .ind) (fun c d => .all fun t => iff (.app1 c t) (.app1 d t)) α β : Rep2 S (a := Ty.pred1 (Ty.pred1 .ind)) (b := Ty.pred1 .ind) _)
theorem simLF_orders (hS : Presupposes .orders S) : QThm S (SimLF V) := (orders2% hS fun α β => SimAtT (Rl .ind) (fun c d => .all fun s => .all fun t => iff (.app2 c s t) (.app2 d s t)) α β : Rep2 S (a := Ty.pred1 (Rl .ind)) (b := Ty.pred1 .ind) _)
end PM.WithoutRed

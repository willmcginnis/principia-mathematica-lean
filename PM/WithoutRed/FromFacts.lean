import PM.WithoutRed.Tableau
import PM.WithoutRed.Refute
import PM.WithoutRed.Supplied
/-!
  Meta code: a refutation from facts (docs/REDUCIBILITY_MAP_RELATIONS.md). It is not part of any argument: it builds a proof term, and Lean's
  kernel checks the term.

  A structure is known by facts that are true in it: that D is not given and F is, that R is the universal relation, that a certain class of classes is given
  by no predicative function. `refutes% c e` derives e ⊃ ∼p for the proposition p of the name c, its letters being predicative and for individuals, and a
  formula e in these letters: p and e are simplified by `norm` (PM/WithoutRed/Spare.lean), with what a description by D, C, R⃗ or R_∈ makes given
  (PM/WithoutRed/Supplied.lean), and the rest is proved by ✱1 to ✱11 (PM/WithoutRed/Tableau.lean). So the derivation holds in every system that meets
  `Low false`, and the facts alone are about the structure.

  `byFacts%` proves in the same way a formula that is written out.
-/
namespace PM
namespace WithoutRed
open QF
section
variable {V : Ty → Type} {S : Sys V}
theorem refute_from {e e' p p' : QF V} (h1 : QThm S (iff p p')) (h2 : QThm S (iff e e')) (k : QThm S (imp e' (.neg p'))) : QThm S (imp e (.neg p)) :=
  qsyl (qiffMp h2) (qsyl k (qiffMpr (qiffNeg h1)))
theorem no_left {e p q : QF V} (h : QThm S (imp e (.neg p))) : QThm S (imp e (.neg (QF.and p q))) := qsyl h (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
/-- If e contradicts q, then p and e contradict p ⊃ q. -/
theorem no_imp {e p q : QF V} (h : QThm S (imp e (.neg q))) : QThm S (imp (QF.and p e) (.neg (imp p q))) := QThm.mp h (byLogic% 1000)
theorem no_right {e p q : QF V} (h : QThm S (imp e (.neg q))) : QThm S (imp e (.neg (QF.and p q))) := qsyl h (QThm.mp (QL.t3_27 _ _) (QL.t2_16 _ _))
end
end WithoutRed
end PM
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
def famTy : Expr := mkForall `x .default (mkConst ``Ty) (mkSort 1)
/-- φ!ẑ and φ!(x̂, ŷ) written out, also inside what is not taken apart -/
def written (p : Expr) : MetaM Expr := do
  Core.betaReduce (← Meta.transform p (post := fun x => do
    if x.isConstOf ``QF.pf || x.isConstOf ``QF.pf2 then return .done ((← unfoldDefinition? x).getD x) else return .done x))
/-- `∀ V, letters → QF V` for the letters of a proposition -/
def lettersType (c : Name) : MetaM Expr :=
  withLocalDecl `V .default famTy fun V => withLocalDecl `S .default (mkApp (mkConst ``Sys) V) fun S => do
    forallTelescope (← statement c .pred V S) fun ys _ => do
      mkForallFVars (#[V] ++ (← ys.filterM fun y => return !(← isProof y))) (mkApp (mkConst ``QF) V)
/-- e ⊃ ∼p: a conjunct of p is refuted, if one can be with few steps, or else p; and if p is q ⊃ r and the first of the facts is q, r is refuted from
    the others -/
partial def refuteAny (V S e p : Expr) (fuel million : Nat) (depth : Nat := 2) : MetaM Expr := do
  if depth > 0 then
    if let some (l, r) ← andForm? p then
      if let some h ← part l then return ← mkAppOptM ``no_left #[V, S, e, l, r, h]
      if let some h ← part r then return ← mkAppOptM ``no_right #[V, S, e, l, r, h]
  if let (``QF.or, #[_, n, r]) := p.getAppFnArgs then if let some (q, e') ← andForm? e then if n.isAppOf ``QF.neg && n.appArg! == q then
    return ← mkAppOptM ``no_imp #[V, S, e', q, r, ← refuteAny V S e' r fuel million 0]
  tableau V S (← mkAppM ``QF.imp #[e, ← mkAppM ``QF.neg #[p]]) fuel million
where part (q : Expr) : MetaM (Option Expr) := tryCatchRuntimeEx (some <$> refuteAny V S e q 1500 8 (depth - 1)) fun _ => return none
/-- a proof of `∀ {V S}, Low false S → ∀ letters, QThm S (e ⊃ ∼p)` -/
def refutes (c : Name) (e : Expr) (supplied : Bool) : MetaM Expr :=
  withLocalDecl `V .implicit famTy fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S =>
  withLocalDeclD `hS (condOf V S false (mkConst ``Bool.false) none) fun hS => do
    forallTelescope (← statement c .pred V S) fun ys st => do
      let zs ← ys.filterM fun y => return !(← isProof y)
      let p := st.appArg!
      let e0 := (mkAppN e (#[V] ++ zs)).headBeta
      -- facts that are given by a name are written out
      let named := !(`PM.QF).isPrefixOf (e0.getAppFn.constName?.getD `PM.QF)
      let e1 ← if named then pure (((← delta? e0).map (·.headBeta)).getD e0) else pure e0
      let e ← written e1
      let ctx : Ctx := { V := V, S := S, low := some hS, q := mkConst ``Bool.false, supplied := supplied }
      let ((p', h1), _) ← ((norm p).run ctx).run {}
      let ((e', h2), _) ← ((norm e).run ctx).run {}
      let refl (q : Expr) (h : Option Expr) : MetaM Expr := match h with | some h => pure h | none => mkAppOptM ``iff_refl' #[V, S, q]
      let pf ← mkAppM ``refute_from #[← refl p h1, ← refl e h2, ← refuteAny V S e' p' 8000 40]
      mkLambdaFVars (#[V, S, hS] ++ ys) (← mkExpectedTypeHint pf (mkApp3 (mkConst ``QThm) V S (← mkAppM ``QF.imp #[e0, ← mkAppM ``QF.neg #[p]])))
def refutesAny (c : Name) (e : Expr) : MetaM Expr := withOptions (fun o => maxRecDepth.set o 100000) do
  match ← tryCatchRuntimeEx (withCurrHeartbeats (some <$> refutes c e true)) fun _ => return none with
  | some pf => return pf
  | none => refutes c e false
/-- the derivation of e ⊃ ∼p, e being given as `fun V letters => e` -/
elab "refutes% " c:ident e:term:max : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  let e ← elabTermEnsuringType e (← lettersType c)
  synthesizeSyntheticMVarsNoPostponing
  refutesAny c (← instantiateMVars e)
/-- a theorem of a system that grants matrices: it is simplified by `norm`, and what is left proved by ✱1 to ✱11 -/
elab "byFacts% " hS:term:max : term <= ty => do
  let ty ← instantiateMVars ty
  let (``QThm, #[V, S, p]) := (← whnfR ty).getAppFnArgs | throwError "no theorem of a system: {ty}"
  let hS ← elabTerm hS none
  withOptions (fun o => maxRecDepth.set o 100000) do
    let ((q, h), _) ← ((norm (← written p)).run { V := V, S := S, low := some hS, q := mkConst ``Bool.false, supplied := true }).run {}
    let pf ← if isT q then mkAppOptM ``T_thm #[V, S] else tableau V S q 8000 40
    match h with | some h => mkAppM ``QThm.mp #[pf, ← mkAppM ``qiffMpr #[h]] | none => return pf
/-- the statement of the library's proposition c for the letter V and the system S, for individuals and predicative letters: that it is no theorem in
    every family of systems that meets the condition -/
elab "notTheorem% " c:ident cond:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  let cond ← realizeGlobalConstNoOverloadWithInfo cond
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp2 (mkConst cond) V (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← statement c .pred V (mkApp Sf V))
      mkForallFVars #[Sf, hS] (mkApp (mkConst ``Not) all)
/-- the proof of such a statement: `refute`, whose arguments before the system are `first`, says that facts of the structure with the values `den` that contradict p refute it; vals
    are the values of the letters, e the facts, and he a proof that they are true -/
def failsFrom (c cond refute : Name) (den : Expr) (first : Array (Option Expr)) (vals : Array Syntax) (e he : Syntax) : TermElabM Expr := do
  let e ← elabTermEnsuringType e (← lettersType c)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let pf ← refutesAny c e
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp2 (mkConst cond) V (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← statement c .pred V (mkApp Sf V))
      withLocalDeclD `h all fun h => do
        let S0 := mkApp2 (mkConst ``sysBuilt) den (mkConst ``Bool.false)
        let mut t := all.bindingBody!.instantiate1 den
        let mut q := mkApp h den
        let mut k ← instantiateForall (← inferType pf) #[den, S0, mkApp2 (mkConst ``low_built) den (mkConst ``Bool.false)]
        let mut r := mkAppN pf #[den, S0, mkApp2 (mkConst ``low_built) den (mkConst ``Bool.false)]
        let mut es := #[]
        let mut left := vals.toList
        while t.isForall do
          let (v, w) ← if ← isProp t.bindingDomain! then pure (← premiss t.bindingDomain!, ← premiss k.bindingDomain!) else do
            let v :: rest := left | throwError "too few values"
            left := rest
            let v ← instantiateMVars (← elabTermEnsuringType v t.bindingDomain!)
            es := es.push v
            pure (v, v)
          q := mkApp q v; t := t.bindingBody!.instantiate1 v
          r := mkApp r w; k := k.bindingBody!.instantiate1 w
        unless left.isEmpty do throwError "too many values"
        let eAt := (mkAppN e (#[den] ++ es)).headBeta
        let p := t.headBeta.appArg!
        let no ← mkAppOptM refute (first ++ #[some (mkApp Sf den), some (mkApp hS den), some eAt, some p, some r])
        let .forallE _ d _ _ ← whnf (← inferType no) | throwError "not as expected: {refute}"
        let he ← elabTermEnsuringType he d
        synthesizeSyntheticMVarsNoPostponing
        mkLambdaFVars #[Sf, hS, h] (mkApp2 no (← instantiateMVars he) q)
end SpareRed

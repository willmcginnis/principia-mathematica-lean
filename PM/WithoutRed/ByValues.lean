import PM.WithoutRed.Valued
/-!
  Meta code: `byValues% [h₁, h₂, …] [f₁, f₂, …] n` proves a theorem of a system S (docs/REDUCIBILITY_MAP_RELATIONS.md). Each h is a proof that two formulas are
  equivalent for all values of its variables; where the left one occurs in the proposition, the right one is put for it. PM's defined signs are
  unfolded one at a time, and the h's are tried before each step, so that they may be about the signs. What is left has to follow from the theorems f by
  ✱1 to ✱11 (`tableau`, PM/WithoutRed/Tableau.lean, with at most n steps). It is not part of any argument: it builds a proof term, and Lean's kernel checks it.
-/
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed
namespace ByValues
/-- the letter of an individual is the individual: `Arg.app (.ind a) x` is x -/
def plain (p : Expr) : MetaM Expr := do
  let p ← deltaExpand (← instantiateMVars p) [``PM.WithoutRed.kI, ``PM.WithoutRed.kK, ``PM.WithoutRed.kJ, ``PM.WithoutRed.lK, ``PM.WithoutRed.lJ, ``PM.WithoutRed.lKK, ``PM.WithoutRed.lJJ].contains
  let p ← Core.betaReduce p
  Meta.transform p (post := fun e => do
    if e.isAppOfArity ``Arg.app 3 then if (← whnfR (e.getArg! 1)).isAppOf ``Arg.ind then return .done e.appArg!
    return .done e)
/-- p is l with values for its variables, sign by sign: nothing is unfolded, except in a type or a kind -/
partial def fits (l p : Expr) : MetaM Bool := do
  let l ← instantiateMVars l
  if l.getAppFn.isMVar || l.isFVar then return ← isDefEq l p
  if l.isLambda then
    let (.lam n d b _, .lam _ _ b' _) := (l, p.eta) | return false
    return ← withLocalDeclD n d fun x => fits (b.instantiate1 x).headBeta (b'.instantiate1 x).headBeta
  let t ← whnfR (← inferType l)
  if t.isConstOf ``PM.Arg || t.isConstOf ``Ty || t.isSort then return ← isDefEq l p
  let some c := l.getAppFn.constName? | return ← withReducible (isDefEq l p)
  unless p.isAppOf c && p.getAppNumArgs == l.getAppNumArgs do return false
  for (a, b) in l.getAppArgs.zip p.getAppArgs do unless ← fits a b do return false
  return true
/-- p′ and a proof of p ≡ p′, if one of the rules is for p -/
def apply (rules : Array Expr) (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let some c := p.getAppFn.constName? | return none
  for h in rules do
    let r ← withNewMCtxDepth do
      let (xs, _, t) ← forallMetaTelescope (← inferType h)
      let (``QThm, #[_, _, e]) := t.getAppFnArgs | throwError "no theorem of a system: {t}"
      let (``QF.iff, #[_, l, r]) := e.headBeta.getAppFnArgs | throwError "no equivalence: {e}"
      let l ← plain l
      unless l.getAppFn.isConstOf c do return none
      unless ← fits l p do return none
      let r ← instantiateMVars r
      if r.hasExprMVar then return none
      return some (r, ← instantiateMVars (mkAppN h xs))
    if r.isSome then return r
  return none
partial def rewrite (V S : Expr) (rules : Array Expr) (p : Expr) : MetaM (Expr × Expr) := do
  let p ← plain p
  let refl (p : Expr) : MetaM (Expr × Expr) := return (p, ← mkAppOptM ``iff_refl' #[V, S, p])
  if let some (q, h) ← apply rules p then
    let (q', h') ← rewrite V S rules q
    return (q', mkAppN (mkConst ``qiffTrans) #[V, S, p, q, q', h, h'])
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) =>
    let (q', h) ← rewrite V S rules q
    return (mkApp2 (mkConst ``QF.neg) V q', ← mkAppOptM ``iff_neg' #[V, S, q, q', h])
  | (``QF.or, #[_, q, r]) =>
    let (q', h) ← rewrite V S rules q
    let (r', k) ← rewrite V S rules r
    return (mkApp3 (mkConst ``QF.or) V q' r', ← mkAppOptM ``iff_or' #[V, S, q, q', r, r', h, k])
  | (``QF.all, #[_, τ, f]) =>
    withLocalDeclD `z (mkApp V τ) fun z => do
      let b := beta1 f z
      let (b', h) ← rewrite V S rules b
      let f' ← mkLambdaFVars #[z] b'
      return (mkApp3 (mkConst ``QF.all) V τ f', ← mkAppOptM ``iff_all' #[V, S, τ, f, f', ← mkLambdaFVars #[z] h])
  | (``QF.app1, _) => refl p
  | (``QF.app2, _) => refl p
  | (``QF.atom, _) => refl p
  | _ =>
    if let some q ← unfoldDefinition? p then return ← rewrite V S rules q.headBeta
    refl p
end ByValues
open ByValues in
elab "byValues% " "[" hs:term,* "]" "[" fs:term,* "]" n:num : term <= ty => do
  let ty ← instantiateMVars ty
  let (``QThm, #[V, S, p]) := (← whnfR ty).getAppFnArgs | throwError "no theorem of a system: {ty}"
  let terms (l : Array Syntax) : TermElabM (Array Expr) := l.mapM fun h => do
    let h ← elabTerm h none
    synthesizeSyntheticMVarsNoPostponing
    -- V and S, where h leaves them open
    let (_, _, t) ← forallMetaTelescope (← inferType h)
    if let (``QThm, #[V', S', _]) := (← whnfR t).getAppFnArgs then discard <| isDefEq V' V; discard <| isDefEq S' S
    instantiateMVars h
  let rules ← terms hs.getElems
  let facts ← terms fs.getElems
  withOptions (fun o => maxRecDepth.set o 100000) do
    let (q, h) ← rewrite V S rules p
    let mut fs' := #[]
    for f in facts do
      let (``QThm, #[_, _, e]) := (← whnfR (← instantiateMVars (← inferType f))).getAppFnArgs | throwError "no theorem of a system: {f}"
      let (e', k) ← rewrite V S rules e
      fs' := fs'.push (e', ← mkAppM ``QThm.mp #[f, ← mkAppM ``qiffMp #[k]])
    let goal := fs'.foldr (fun (e, _) g => mkApp3 (mkConst ``QF.imp) V e g) q
    let mut pf ← try tableau V S goal n.getNat 100 catch e => throwError "{e.toMessageData}\nleft: {goal}"
    for (_, f) in fs' do pf ← mkAppM ``QThm.mp #[f, pf]
    mkAppM ``QThm.mp #[pf, ← mkAppM ``qiffMpr #[h]]
/-- `byNorm% hS`, for a proof hS of `Presupposes w S`, w being `.individuals` or `.presupposed`, of `ForIndividuals S`, or `byNorm%`: a theorem of S that `norm` (PM/WithoutRed/Spare.lean) brings to a formula that follows by ✱1 to ✱11 -/
elab "byNorm% " hS:(term:max)? : term <= ty => do
  let ty ← instantiateMVars ty
  let (``QThm, #[V, S, p]) := (← whnfR ty).getAppFnArgs | throwError "no theorem of a system: {ty}"
  let h ← hS.mapM fun h => do let h ← elabTerm h none; synthesizeSyntheticMVarsNoPostponing; instantiateMVars h
  let c ← h.mapM fun h => return (← whnfR (← inferType h)).getAppFnArgs
  let ind := c.any (·.1 == ``ForIndividuals)
  let low ← h.mapM fun h => mkAppM (if ind then ``ForIndividuals.low else ``Presupposes.low) #[h]
  let more ← if ind then pure none else h.mapM fun h => do
    let some (``Presupposes, #[_, w, _]) := c | throwError "not a proof of Presupposes or ForIndividuals: {h}"
    return ((← whnfR w).isConstOf ``Apparent.presupposed, h)
  withOptions (fun o => maxRecDepth.set o 100000) do
    let ((q, k), _) ← ((norm (← ByValues.plain p)).run { V, S, q := mkConst ``Bool.false, low, more, ind := if ind then h else none, tidy := true }).run {}
    let pf ← if isT q then mkAppOptM ``T_thm #[V, S] else tableau V S q 8000 100
    match k with | some k => mkAppM ``QThm.mp #[pf, ← mkAppM ``qiffMpr #[k]] | none => return pf
end SpareRed

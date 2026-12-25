import PM.WithoutRed.Follows
/-!
  Tactics for derivations by hand under a hypothesis (docs/REDUCIBILITY_MAP_RELATIONS.md).

  `FollowsFrom S e p` says that `e ⊃ p` is a theorem of the system S (PM/WithoutRed/Follows.lean). A proof is written as one writes it on paper: an apparent variable is taken arbitrarily (✱10·11·21), a
  hypothesis is added to e (✱3·3), and what is asserted to exist is named (✱10·23). The tactics `take`, `name`, `either` and `claim` do this, and carry over what was known under e to the stronger
  hypothesis. They build a proof term, and Lean's kernel checks it. This file has only these programs, and no lemma: Lean's own library, which they use, uses its axioms (tests/structure_files.txt).
-/
namespace PM.WithoutRed
open QF
open Lean Meta Elab Tactic
/-- what is known under e holds under e' ⊃ e, by l -/
def carry (l : FVarId) : TacticM Unit := withMainContext do
  let (``FollowsFrom, #[_, _, _, e]) := (← instantiateMVars (← l.getType)).getAppFnArgs | throwError "carry"
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.fvarId == l then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let (``FollowsFrom, #[_, _, e1, _]) := ty.getAppFnArgs | continue
    unless e1 == e do continue
    if (← (← getMainGoal).withContext do return ((← getLCtx).find? d.fvarId).isNone) then continue
    let g ← getMainGoal
    let g ← g.withContext do
      let v ← mkAppM ``FollowsFrom.mono #[.fvar l, .fvar d.fvarId]
      let t := (← instantiateMVars (← inferType v)).headBeta
      let (_, g) ← (← g.assert d.userName t v).intro1P
      g.clear d.fvarId
    replaceMainGoal [g]
  let g ← getMainGoal
  replaceMainGoal [← g.tryClear l]
/-- the hypothesis h put last, and written plainly -/
def last (h : FVarId) : TacticM Unit := do
  let g ← getMainGoal
  let g ← g.withContext do
    let d ← h.getDecl
    let (_, g) ← (← g.assert d.userName (← Core.betaReduce (← instantiateMVars d.type)) (.fvar h)).intro1P
    g.clear h
  replaceMainGoal [g]
def goalForm : TacticM Expr := withMainContext do
  let t ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let (``FollowsFrom, #[_, _, _, p]) := t.getAppFnArgs | throwError "the goal is not of the form FollowsFrom"
  let p := p.headBeta
  if [``QF.imp, ``QF.iff, ``QF.and, ``QF.ex, ``QF.all, ``QF.neg, ``QF.or].any (p.isAppOf ·) then return p
  whnfR p
/-- the goal with a hypothesis taken up, and carried -/
def newStep (h : Name) : TacticM Unit := do
  let (_, g) ← (← getMainGoal).intro `e
  let (l, g) ← g.intro `l
  let (h, g) ← g.intro h
  replaceMainGoal [g]
  carry l
  last h
/-- `take x h …`: for each name, an apparent variable of the goal is taken arbitrarily, or a hypothesis is taken up -/
elab "take " xs:(ppSpace colGt ident)* : tactic => do
  for x in xs do
    let p ← goalForm
    if p.isAppOf ``QF.all then
      evalTactic (← `(tactic| refine FollowsFrom.all_i ?_))
      let (_, g) ← (← getMainGoal).intro x.getId
      replaceMainGoal [g]
    else if p.isAppOf ``QF.imp then
      evalTactic (← `(tactic| refine FollowsFrom.imp_i ?_)); newStep x.getId
    else if p.isAppOf ``QF.neg then
      evalTactic (← `(tactic| refine FollowsFrom.neg_i ?_)); newStep x.getId
    else throwError "take: {p}"
/-- `name x h := t`, where t is a proof that something has a property: x is such a thing, and h says so -/
elab "name " x:ident h:ident " := " t:term : tactic => do
  evalTactic (← `(tactic| refine FollowsFrom.ex_e $t ?_))
  let (_, g) ← (← getMainGoal).intro `e
  let (_, g) ← g.intro x.getId
  let (l, g) ← g.intro `l
  let (h, g) ← g.intro h.getId
  replaceMainGoal [g]
  carry l
  last h
/-- `either h := t`, where t is a proof of p ∨ q: two goals, with h a proof of p in the one and of q in the other -/
elab "either " h:ident " := " t:term : tactic => do
  evalTactic (← `(tactic| refine FollowsFrom.or_e $t ?_ ?_))
  let gs ← getGoals
  match gs with
  | g1 :: g2 :: rest =>
    setGoals [g1]; newStep h.getId; let a ← getGoals
    setGoals [g2]; newStep h.getId; let b ← getGoals
    setGoals (a ++ b ++ rest)
  | _ => throwError "either"
/-- `claim h : p`: first p is to be proved, under the hypothesis there is; then it is known, as h -/
elab "claim " h:ident " : " p:term : tactic => withMainContext do
  let (``FollowsFrom, #[V, S, e, _]) := (← instantiateMVars (← whnfR (← (← getMainGoal).getType))).getAppFnArgs | throwError "claim"
  let p ← Term.elabTermEnsuringType p (some (mkApp (mkConst ``QF) V))
  Term.synthesizeSyntheticMVarsNoPostponing
  let t := mkApp4 (mkConst ``FollowsFrom) V S e (← instantiateMVars p)
  let g ← getMainGoal
  let v ← mkFreshExprSyntheticOpaqueMVar t
  let (_, g') ← (← g.assert h.getId t v).intro1P
  replaceMainGoal [v.mvarId!, g']
/-- the abbreviations of the namespace `PM.WithoutRed.Code` written out -/
def openCode (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  Meta.transform e (pre := fun e => do
    let e' := e.headBeta
    if let .const n _ := e'.getAppFn then
      if (`PM.WithoutRed.Code).isPrefixOf n && (← isReducible n) then
        if let some e := ← unfoldDefinition? e' then return .visit e.headBeta
    return .continue e')
/-- h, its statement with those abbreviations written out -/
elab "written% " h:term : term => do
  let h ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let h ← instantiateMVars h
  mkExpectedTypeHint h (← openCode (← inferType h))
/-- `granted% hS k ψ`: that there is a letter of the kind k with the values ψ; as `given%`, but the abbreviations in ψ are written out first -/
elab "granted% " hS:term:max k:term:max ψ:term : term => do
  let get (h : Syntax) (ty : Option Expr) : TermElabM Expr := do
    let h ← Term.elabTermEnsuringType h ty
    Term.synthesizeSyntheticMVarsNoPostponing
    openCode h
  let c ← SpareRed.formsCtx (← get hS none)
  let k ← SpareRed.ByForms.kindForm (← get k (some (mkConst ``PM.Arg)))
  let to (m : Expr) (t : Expr) := mkArrow (mkApp c.V (SpareRed.ByForms.tyOf m)) t
  let q := mkApp (mkConst ``QF) c.V
  let ty ← match k.getAppFnArgs with
    | (``PM.Arg.cls, #[m]) => to m q
    | (``PM.Arg.rel, #[m, n]) => to m (← to n q)
    | _ => throwError "no class or relation"
  SpareRed.givenFacts c k (← get ψ (some ty))
end PM.WithoutRed

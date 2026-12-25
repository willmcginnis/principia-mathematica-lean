import PM.WithoutRed.InExchange
/-!
  Proofs by hand of what a proposition comes to in a structure, and the commands that settle a proposition of the library with them.

  - `fo!` proves it by `grind`, after putting the individuals at hand for the variables of `(x)` and `(∃x)`, for which `grind` finds no instances where `x` stands beside `=` only.
  - `class% fun u => Pu` and `rel% fun u v => Puv` are proofs that some predicative function agrees with P, where that is granted; `fam%`, `rels%` and `classRel%` the same for classes of classes, classes
    of relations, and relations of a class to an individual.
  - `granted c`, `identical c`, `needs c` and `needs_units c`: see each below. The library's proposition c is read by PM/WithoutRed/Reader.lean, and the proofs made by PM/WithoutRed/Settle.lean.
-/
namespace FoSearch
open Lean Meta Elab Tactic PM PM.WithoutRed PM.WithoutRed.Sem
/-- the type of the individuals or of the letters for classes and relations -/
def isDen (t : Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  if t.consumeMData.isAppOfArity ``PStruct.den 2 then return true
  unless t.isApp do return false
  return t.appFn!.isFVar && (← whnfR (← inferType t)).isSort && !(← whnfR (← inferType t)).isProp
def grindIt (g : MVarId) (hard : Bool) : TacticM Bool := do
  let s ← saveState
  tryCatchRuntimeEx (do
    let t ← if hard then `(tactic| grind (splits := 14) (ematch := 9) (gen := 10) (instances := 2500)) else `(tactic| grind)
    let rest ← withTheReader Core.Context (fun c => { c with maxHeartbeats := (if hard then 60 else 15) * 1000 * 1000 }) <| withCurrHeartbeats <| evalTacticAt t g
    if rest.isEmpty then return true
    s.restore; return false)
    fun _ => do s.restore; return false
/-- take apart what can be taken apart without a choice -/
partial def open_ (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isForall then let (_, g) ← g.intro1P; return ← open_ g
  if t.isAppOf ``Not then let (_, g) ← g.intro1P; return ← open_ g
  if t.isAppOf ``And || t.isAppOf ``Iff then
    let gs ← g.constructor
    return (← gs.mapM open_).flatten
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); return []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    if ty.isAppOf ``Exists || ty.isAppOf ``And then
      let gs ← g.cases d.fvarId
      return (← gs.toList.mapM fun s => open_ s.mvarId).flatten
  return [g]
/-- the instances at the letters at hand of what is said of all x, or denied of some -/
def instances (g : MVarId) (types : Name → Bool) : MetaM MVarId := g.withContext do
  let mut letters := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isDen d.type then letters := letters.push d.toExpr
  let mut new := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    let _ := types
    if ty.isForall && !d.binderInfo.isInstImplicit then
      if (← isDen ty.bindingDomain!) && ty.bindingInfo! == .default then
        for v in letters do
          if ← isDefEq (← inferType v) ty.bindingDomain! then
            new := new.push (← instantiateMVars (ty.bindingBody!.instantiate1 v), mkApp d.toExpr v)
    else if let (``Not, #[p]) := ty.getAppFnArgs then
      let p ← whnfR p
      if let (``Exists, #[d', f]) := p.getAppFnArgs then
        if ← isDen d' then
          for v in letters do
            if ← isDefEq (← inferType v) d' then
              let q := (mkApp f v).headBeta
              let pf ← withLocalDeclD `h q fun h => do mkLambdaFVars #[h] (mkApp d.toExpr (mkApp4 (mkConst ``Exists.intro [1]) d' f v h))
              new := new.push (mkNot q, pf)
  let mut g := g
  let known ← g.withContext do (← getLCtx).foldlM (init := #[]) fun acc d => do return acc.push (← instantiateMVars d.type)
  for (t, p) in new do
    if known.contains t then continue
    let (_, g') ← (← g.assert `inst t p).intro1P
    g := g'
  return g
partial def search (depth : Nat) (g : MVarId) : TacticM Bool := do
  let s ← saveState
  for g in ← open_ g do
    unless ← one g do s.restore; return false
  return true
where
  one (g : MVarId) : TacticM Bool := do
    if ← grindIt g false then return true
    if depth == 0 then return false
    let s ← saveState
    let t ← g.withContext do whnfR (← instantiateMVars (← g.getType))
    -- a witness
    if let (``Exists, #[d, f]) := t.getAppFnArgs then
      let vs ← g.withContext do
        let mut vs := #[]
        for v in ← getLCtx do
          if v.isImplementationDetail then continue
          if ← isDen v.type then if ← isDefEq v.type d then vs := vs.push v.toExpr
        return vs
      for v in vs.reverse do
        let ok ← try
            let m ← g.withContext do mkFreshExprSyntheticOpaqueMVar (mkApp f v).headBeta
            g.assign (mkApp4 (mkConst ``Exists.intro [1]) d f v m)
            search (depth - 1) m.mvarId!
          catch _ => pure false
        if ok then return true
        s.restore
      -- or none, and so a contradiction
      let ok ← try
          let gs ← evalTacticAt (← `(tactic| refine Classical.byContradiction fun h => ?_)) g
          match gs with
          | [g] => search (depth - 1) g
          | _ => pure false
        catch _ => pure false
      if ok then return true
      s.restore
      return false
    let ok ← try
        let g ← instances g fun _ => true
        let gs ← open_ g
        let mut ok := true
        for g in gs do
          if ok then ok ← if depth ≥ 2 then search (depth - 1) g else grindIt g true
        pure ok
      catch _ => pure false
    if ok then return true
    s.restore
    return false
elab "fo_search " n:num : tactic => do
  let g ← getMainGoal
  unless ← search n.getNat g do throwError "nothing found"
  replaceMainGoal []
def ind0 : Expr := mkApp (mkConst ``Arg.ind) (mkConst ``Ty.ind)
partial def kindOfTy (τ : Expr) : MetaM Expr := do
  let τ ← whnfR τ
  match τ.getAppFnArgs with
  | (``Ty.fn1, #[a, _]) => return mkApp (mkConst ``Arg.cls) (← kindOfTy a)
  | (``Ty.fn2, #[a, b, _]) => return mkApp2 (mkConst ``Arg.rel) (← kindOfTy a) (← kindOfTy b)
  | _ => return ind0
/-- the structure at hand, that it is good, and the letter i with what is known of it -/
def surroundings : MetaM SymbolReader.Ctx := do
  let mut c : Option (Expr × Expr) := none
  let mut idt := none; let mut no := none
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``Good then c := some (ty.appArg!, d.toExpr)
    if let (``Not, #[p]) := ty.getAppFnArgs then if p.isAppOf ``Idt then no := some d.toExpr
    if ty.isForall then
      let r ← forallTelescope ty fun xs b => do
        if xs.size == 2 && b.isAppOf ``Iff && b.appArg!.isAppOf ``Sem.Same && b.appFn!.appArg!.isAppOf ``Sem.Ho then
          let ρ := b.appFn!.appArg!.getAppArgs[3]!
          if ρ.isFVar then if (← ρ.fvarId!.getUserName).eraseMacroScopes == `i then return some (ρ, d.toExpr)
        return none
      if r.isSome then idt := r
  let some (M, g) := c | throwError "no structure"
  return { M, g, idt, no := if idt.isSome then none else no, tables := pm.readTables.get (← getOptions) }
/-- the proof that some predicative function has the table t -/
def tableOf (k : Expr) (P : Expr) : MetaM Expr := do
  let args ← SymbolReader.subKinds k
  let ctx ← surroundings
  let (r, _) ← ((SymbolReader.comp? ⟨k, args, P⟩).run ctx).run {}
  let some r := r | throwError "not granted: {P}"
  return r
/-- `class% fun u => Pu`: some predicative function agrees with P, u being an individual; `rel%` for two individuals; `fam%` for u a letter for a class, and `rels%` for a relation -/
def tableTerm (k : Expr) (t : Term) : Term.TermElabM Expr := do
  let ctx ← surroundings
  let ty ← (← SymbolReader.subKinds k).foldrM (init := mkSort .zero) fun j ty => do
    mkArrow (mkApp2 (mkConst ``PStruct.den) ctx.M (← SymbolReader.tyOf j)) ty
  let t ← Term.elabTermEnsuringType t ty
  Term.synthesizeSyntheticMVarsNoPostponing
  tableOf k (← instantiateMVars t)
def kC : Expr := mkApp (mkConst ``Arg.cls) ind0
def kL : Expr := mkApp2 (mkConst ``Arg.rel) ind0 ind0
/-- the same for a relation between a class and an individual -/
elab "classRel% " t:term : term => tableTerm (mkApp2 (mkConst ``Arg.rel) kC ind0) t
elab "class% " t:term : term => tableTerm kC t
elab "rel% " t:term : term => tableTerm kL t
elab "fam% " t:term : term => tableTerm (mkApp (mkConst ``Arg.cls) kC) t
/-- the same for a function of an argument, or of two, of any kind -/
elab "tab% " k:term:max t:term : term => do
  let k ← Term.elabTermEnsuringType k (mkConst ``Arg)
  Term.synthesizeSyntheticMVarsNoPostponing
  tableTerm (← instantiateMVars k) t
elab "rels% " t:term : term => tableTerm (mkApp (mkConst ``Arg.cls) kL) t
end FoSearch
set_option hygiene false in
/-- what is known of identity between individuals: `sy`, `re`, `tr`, that members are given up to it (`mem`, `hol`, `hor`), and that two individuals are distinct where it is not predicative -/
macro "facts" : tactic => `(tactic| (
  obtain ⟨re, sy, tr⟩ := PM.WithoutRed.Sem.equivalence ‹PM.WithoutRed.Good _›
  have mem := @PM.WithoutRed.Sem.in_sub _ ‹PM.WithoutRed.Good _›
  have hol := @PM.WithoutRed.Sem.ho_subl _ ‹PM.WithoutRed.Good _›
  have hor := @PM.WithoutRed.Sem.ho_subr _ ‹PM.WithoutRed.Good _›
  first | (have apart := PM.WithoutRed.Sem.two ‹PM.WithoutRed.Good _› ‹¬ PM.WithoutRed.Sem.Idt _›) | skip
  clear ‹PM.WithoutRed.Good _›))
set_option hygiene false in
/-- `u ∈ᵢ α` in a proof given to one of the commands below: u is a member of the class α of individuals, in the structure at hand -/
macro:50 u:term:51 " ∈ᵢ " a:term:51 : term => `(PM.WithoutRed.Sem.In (M := PM.WithoutRed.ofLetters V @ap1 @ap2) (PM.Arg.ind PM.Ty.ind) $a $u)
set_option hygiene false in
/-- `x ∈ᶜ κ`: the class x is a member of the class κ of classes -/
macro:50 u:term:51 " ∈ᶜ " a:term:51 : term => `(PM.WithoutRed.Sem.In (M := PM.WithoutRed.ofLetters V @ap1 @ap2) (PM.Arg.cls (PM.Arg.ind PM.Ty.ind)) $a $u)
set_option hygiene false in
/-- `x ≈ᵢ y`: the individual x is y -/
macro:50 u:term:51 " ≈ᵢ " a:term:51 : term => `(PM.WithoutRed.Sem.Same (M := PM.WithoutRed.ofLetters V @ap1 @ap2) (PM.Arg.ind PM.Ty.ind) $u $a)
set_option hygiene false in
/-- `R⟪x, y⟫ᵢ`: x has the relation R to y, both individuals -/
macro:max R:term:max noWs "⟪" u:term ", " a:term "⟫ᵢ" : term => `(PM.WithoutRed.Sem.Ho (M := PM.WithoutRed.ofLetters V @ap1 @ap2) (PM.Arg.ind PM.Ty.ind) (PM.Arg.ind PM.Ty.ind) $R $u $a)
set_option hygiene false in
/-- the letters for relations between individuals, and those for classes of them -/
macro "Relᵢ" : term => `((PM.WithoutRed.ofLetters V @ap1 @ap2).den (PM.Ty.ind.pred2 PM.Ty.ind))
set_option hygiene false in
macro "Clsᵢ" : term => `((PM.WithoutRed.ofLetters V @ap1 @ap2).den PM.Ty.ind.pred1)
macro "fo!" n:(num)? : tactic => match n with
  | some n => `(tactic| (facts; fo_search $n))
  | none => `(tactic| (facts; fo_search 2))

macro "fo?" : tactic => `(tactic| first | fo | fo!)
namespace FoSearch
open Lean Meta Elab Tactic Command PM PM.WithoutRed PM.WithoutRed.Sem SymbolReader
def tryOne (g : MVarId) (ty pf : Expr) : TacticM Bool := do
  let s ← saveState
  let (_, g') ← (← g.assert `inst ty pf).intro1P
  if ← grindIt g' false then return true
  s.restore
  return false
partial def combos (g : MVarId) (cands : Array Expr) (ty pf : Expr) : StateRefT Nat TacticM Bool := do
  if (← get) ≥ 160 then return false
  let ty := ty.headBeta
  if ← (if ty.isForall && ty.bindingInfo! == .default then isDen ty.bindingDomain! else pure false) then
    -- a letter of the proposition, or a quantifier of it: both are open to choice
    for c in cands do
      if ← isDefEq (← inferType c) ty.bindingDomain! then
        if ← combos g cands (ty.bindingBody!.instantiate1 c) (mkApp pf c) then return true
    return false
  modify (· + 1)
  tryOne g ty pf
/-- the same, with a search at each stage -/
partial def combos' (g : MVarId) (cands : Array Expr) (ty pf : Expr) : StateRefT Nat TacticM Bool := do
  if (← get) ≥ 60 then return false
  modify (· + 1)
  let ty := ty.headBeta
  let ok ← (do
    let s ← saveState
    let (_, g') ← (← g.assert `inst ty pf).intro1P
    if ← tryCatchRuntimeEx (search 1 g') (fun _ => pure false) then return true
    s.restore
    return false : TacticM Bool)
  if ok then return true
  if ← (if ty.isForall && ty.bindingInfo! == .default then isDen ty.bindingDomain! else pure false) then
    for c in cands do
      if ← isDefEq (← inferType c) ty.bindingDomain! then
        if ← combos' g cands (ty.bindingBody!.instantiate1 c) (mkApp pf c) then return true
  return false
/-- From `h`, that a proposition as read is true for all letters, a contradiction: at two individuals, the empty and the universal class and relation, and, where there are classes of one
    individual, at these. -/
elab "refute" : tactic => do
  let d ← mkIdent <$> pure `PM.WithoutRed.Sem
  let _ := d
  evalTactic (← `(tactic| (
    obtain ⟨o, t, hot⟩ := PM.WithoutRed.Sem.two ‹PM.WithoutRed.Good _› ‹¬ PM.WithoutRed.Sem.Idt _›
    obtain ⟨a1, ha1⟩ := class% fun _ => False
    obtain ⟨a2, ha2⟩ := class% fun _ => True
    obtain ⟨r1, hr1⟩ := rel% fun _ _ => False
    obtain ⟨r2, hr2⟩ := rel% fun _ _ => True)))
  let s ← saveState
  try evalTactic (← `(tactic| obtain ⟨a, b, hab, ⟨s1, hs1⟩, s2, hs2⟩ := more)) catch _ => s.restore
  evalTactic (← `(tactic| facts))
  let g ← getMainGoal
  let h ← g.withContext do
    let some d := (← getLCtx).findFromUserName? `h | throwError "no h"
    return d.toExpr
  let ok ← g.withContext do
    let mut cands : Array Expr := #[]
    for d in ← getLCtx do if !d.isImplementationDetail then if ← isDen d.type then cands := cands.push d.toExpr
    let ty ← instantiateMVars (← inferType h)
    let (r, _) ← (combos g cands ty h).run 0
    if r then pure true else do
      let (r, _) ← (combos' g cands ty h).run 0
      pure r
  unless ok do throwError "no letters found"
  replaceMainGoal []

/-! ## The commands -/
def number (c : Name) : String := ((c.getString!.drop 1).toString)
def star (c : Name) : String := match (number c).splitOn "_" with
  | [a, b] => s!"✱{a}·{b}"
  | _ => c.getString!
def big (x : TermElabM Unit) : CommandElabM Unit := liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := 100000 }) x
def orFo (t : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) (d : TSyntax ``Lean.Parser.Tactic.tacticSeq) := t.getD d
syntax byProof := " by " tacticSeq
/-- `granted c … (by t)? (by t')?` -/
elab "granted " cs:(ppSpace ident)+ t:(byProof)? t':(byProof)? : command => do
  let d ← `(tacticSeq| fo?)
  for c in cs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    big do try record (`PM.WithoutRed ++ .mkSimple s!"pred_{number n}") (← grantedProof n (((t.map fun s => ⟨s.raw[1]⟩)).getD d) (((t'.map fun s => ⟨s.raw[1]⟩)).getD d)) s!"{star n} is a theorem of every system that grants what the third reading grants." catch e => throwErrorAt c "{n}: {e.toMessageData}"
elab "identical " cs:(ppSpace ident)+ t:(byProof)? : command => do
  let d ← `(tacticSeq| fo?)
  for c in cs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let t : TSyntax ``Lean.Parser.Tactic.tacticSeq := match t with | some s => ⟨s.raw[1]⟩ | none => d
    big do try record (`PM.WithoutRed ++ .mkSimple s!"identity_{number n}") (← identicalProof n t) s!"If identity between individuals is predicative, {star n}." catch e => throwErrorAt c "{n}: {e.toMessageData}"
/-- `fails_c`: no system within the bounds of the third reading proves c, from `needs_c` -/
def failsProof (c needs by_ : Name) : TermElabM (Expr × Expr) := do
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => do
      mkForallFVars #[V] (mkApp3 (mkConst ``IndividualsOnly) V (mkConst ``Reading.second) (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => propositionT c V fun xs p => do mkForallFVars (#[V] ++ xs) (← thm (mkApp Sf V) p)
      let Q ← withLocalDecl `V .default famTy fun V => do mkLambdaFVars #[V] (← propositionT c V fun xs p => do bindAll V xs p)
      let pf ← withLocalDeclD `h all fun h => do
        let hQ ← withLocalDecl `V .default famTy fun V => propositionT c V fun xs p => do
          let mut q := p; let mut pf := mkAppN (mkApp h V) xs
          for x in xs.reverse do
            let τ := (← inferType x).appArg!
            let φ ← mkLambdaFVars #[x] q
            pf := mkAppN (mkConst ``QThm.gen) #[V, mkApp Sf V, τ, φ, ← mkLambdaFVars #[x] pf]
            q := mkApp3 (mkConst ``QF.all) V τ φ
          mkLambdaFVars #[V] pf
        mkLambdaFVars #[h] (mkAppN (mkConst by_) #[Q, mkConst needs, Sf, hS, hQ])
      return (← mkForallFVars #[Sf, hS] (mkNot all), ← mkLambdaFVars #[Sf, hS] pf)
def needsCmd (cs : Array (TSyntax `ident)) (more : Bool) (t : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) : CommandElabM Unit := do
  let d ← `(tacticSeq| refute)
  for c in cs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let doc := if more then s!"If {star n} for all letters, and there are two classes of one individual, then identity between individuals is predicative."
      else s!"If {star n} for all letters, then identity between individuals is predicative."
    let nn := Name.mkStr `PM.WithoutRed s!"needs_{number n}"
    let nf := Name.mkStr `PM.WithoutRed s!"fails_{number n}"
    big do
      try
        record nn (← needsProof n more (t.getD d)) doc
        record nf (← failsProof n nn (if more then ``fails_by_units else ``fails_by)) s!"{star n} is not a theorem of a system within the bounds of the third reading."
      catch e => throwErrorAt c "{n}: {e.toMessageData}"
elab "needs " cs:(ppSpace ident)+ t:(byProof)? : command => needsCmd cs false (t.map fun s => ⟨s.raw[1]⟩)
elab "needs_units " cs:(ppSpace ident)+ t:(byProof)? : command => needsCmd cs true (t.map fun s => ⟨s.raw[1]⟩)
end FoSearch

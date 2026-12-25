-- The map of which propositions of ✱40 to ✱81 need the axiom of reducibility (docs/REDUCIBILITY_MAP_40_TO_81.md). For each
-- numbered proposition of the chapters named in the environment variable RED_MAP_CHAPTERS this finds the theorems on it in
-- PM/WithoutRed/, compares the statement of each with the library's own, made here again, and writes a line of JSON to the file
-- RED_MAP_OUT. Run by map_40_to_81.py.
--
-- What is checked of each theorem: that it is one, accepted by Lean's kernel, without any axiom; and that what it says of the
-- proposition is the library's statement, with individuals for its kinds and a letter for a predicative function for each class or
-- relation. The condition on the systems is written down as it stands in the theorem, and a theorem with any other premiss is refused.
-- What is derived must be derived in the system of which the condition speaks.
-- A letter that does not occur in the formula, or what stands before it and is neither a letter nor a premiss, is refused, unless the library's
-- theorem has as many such letters. Of a converse, `c ⊃ … ⊃ X`, it is checked that c is the library's statement, for all letters or at some.
-- What stands between c and X, and X, are written down by the names of their definitions, "not" before X where it is denied. These are tags;
-- the theorem has the exact words. A condition that some letter meets, by a theorem `some_…` whose statement is compared, is left out.
import Lean
import PM
open Lean Meta Elab Command PM
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Map40to81
def I : Expr := mkApp (mkConst ``Arg.ind) (mkConst ``Ty.ind)
/-- the library's statement for V and S, with individuals for its kinds, and a letter for a predicative function for each class or relation -/
partial def statement (V S : Expr) (ty : Expr) (xs : Array Expr) : MetaM Expr := do
  let .forallE n d b _ := ty | mkForallFVars xs ty.headBeta
  if d.isAppOf ``PM.Reducibility then return ← withLocalDeclD `inst d fun i => do
    let t ← statement V S (b.instantiate1 i) xs
    if t.containsFVar i.fvarId! then throwError "the class occurs"
    return t
  if d.isConstOf ``Arg then return ← statement V S (b.instantiate1 I) xs
  if let (``Arg.Sym, #[_, k]) := d.getAppFnArgs then if !k.isAppOf ``Arg.ind then
    return ← withLocalDeclD n (mkApp V (mkApp (mkConst ``Arg.ty) k)) fun φ => statement V S (b.instantiate1 (mkApp3 (mkConst ``Arg.app) V k φ)) (xs.push φ)
  withLocalDeclD n d fun x => statement V S (b.instantiate1 x) (xs.push x)
def library (V S : Expr) (c : Name) : MetaM Expr := do statement V S (← instantiateForall (← getConstInfo c).type #[V, S]) #[]
/-- the letter for a predicative function that e is an application of -/
def letterOf (e : Expr) : Expr := match e.headBeta.eta.getAppFnArgs with
  | (``Arg.app, #[_, _, φ]) => φ
  | _ => e
/-- is e, once its abbreviations are written out, the application of a letter for a predicative function? -/
def ofLetter (e : Expr) (fuel : Nat := 8) : MetaM Bool := lambdaTelescope e.headBeta fun _ b => do
  let mut b := b.headBeta
  for _ in [0:fuel] do
    if b.isAppOf ``Arg.app && b.getAppNumArgs ≥ 3 then return true
    let some b' ← unfoldDefinition? b | return false
    b := b'.headBeta
  return false
/-- A premiss, if it is another than these two: that a letter is given, a theorem of every system; and that a letter for a predicative function is extensional, a theorem of every system that grants
    matrices. -/
def premiss? (whole : Expr) : MetaM (Option Expr) := forallTelescope whole.headBeta fun _ d => do
  let d := d.headBeta
  match d.getAppFnArgs with
  | (``QThm, #[_, _, q]) => match q.headBeta.getAppFnArgs with
    | (``QF.symGiven, #[_, k, X]) => if (← whnfR k).isAppOf ``Arg.ind || (← ofLetter X) then return none else return some whole
    | _ => return some whole
  | (``PM.Kind.Ext, _) => if ← ofLetter d.appArg! then return none else return some whole
  | (``PM.PairExt, args) => if ← args.anyM ofLetter then return none else return some whole
  | _ => return some whole
/-- the formula p, if t says that p is derived in the system S for the letters V, and not in another -/
def derived (V S t : Expr) : MetaM (Option Expr) := do
  let (``QThm, #[V', S', p]) := (← instantiateMVars t).getAppFnArgs | return none
  return if V' == V && S'.headBeta == S.headBeta then some p else none
/-- Is the type of x that of a letter for an individual or a function? -/
def isLetter (V x : Expr) : MetaM Bool := do
  let .app f τ ← instantiateMVars (← inferType x) | return false
  return f == V && (← inferType τ).isConstOf ``Ty
/-- Is it that of a letter for a formula, `V τ → … → QF V`? There always is one, so that nothing is supposed by it. -/
def isFormula (V x : Expr) : MetaM Bool := do
  forallTelescope (← instantiateMVars (← inferType x)) fun ys b => do
    return !ys.isEmpty && b == mkApp (mkConst ``QF) V && (← ys.allM (isLetter V ·))
/-- the letters among xs that do not occur in q; none if something else stands there that does not: neither a proof nor a letter for an individual or a function -/
def idle (V : Expr) (xs : Array Expr) (q : Expr) : MetaM (Option Nat) := do
  let mut n := 0
  for x in xs do
    if (← isProof x) || q.containsFVar x.fvarId! then continue
    unless ← isLetter V x do return none
    n := n + 1
  return some n
/-- Has the theorem with the letters xs and the formula q no more letters without use than the library's theorem l? -/
def noneIdle (V S l : Expr) (xs : Array Expr) (q : Expr) : MetaM Bool := do
  forallTelescope l fun ys t => do
    let some p ← derived V S t | return false
    let some m ← idle V ys p | return false
    let some n ← idle V xs q | return false
    return n ≤ m
structure Agrees where
  /-- a letter for a function of any kind in the library's theorem is here one for a predicative function -/
  predicative : Bool
  /-- the premisses other than those of `premiss?`: of the library's theorem that are not here, and that are here and not there -/
  less : List Expr
  more : List Expr
/-- Is q, with the letters and the premisses xs, the formula that the library's theorem l says is derived, for as many letters, in whatever order? -/
def agree (V S l : Expr) (xs : Array Expr) (q : Expr) : MetaM (Option Agrees) := withNewMCtxDepth do
  unless ← noneIdle V S l xs q do return none
  let ys ← xs.filterM fun x => return !(← isProof x)
  let (ms, _, t) ← forallMetaTelescope l
  let some p ← derived V S t | return none
  unless ← isDefEq p q do return none
  let zs ← ms.filterM fun x => return !(← isProof x)
  -- a letter that does not occur in the formula is left out on both sides
  let zs := (← zs.mapM instantiateMVars).filter (!·.isMVar)
  let ls := zs.map fun z => if ys.contains z then z else letterOf z
  let ys := ys.filter fun y => q.containsFVar y.fvarId!
  unless ls.size == ys.size && ls.all (ys.contains ·) && ys.all (ls.contains ·) do return none
  let of (hs : Array Expr) : MetaM (List Expr) := do (← hs.filterM isProof).toList.filterMapM fun h => do premiss? (← instantiateMVars (← inferType h))
  let there ← of ms; let here ← of xs
  let less ← there.filterM fun d => return !(← here.anyM (isDefEq d ·))
  let more ← here.filterM fun d => return !(← there.anyM (isDefEq d ·))
  return some { predicative := zs != ls, less, more }
def plain (e : Expr) : MetaM String := do
  return " ".intercalate ((toString (← ppExpr e)).split Char.isWhitespace |>.toList.map (·.toString) |>.filter (· ≠ ""))
/-- What is found out of a theorem: does it say of the proposition what its name promises, on which condition, for predicative functions only, and under which premiss besides -/
structure Found where
  ok : Bool := false
  cond : String := ""
  predicative : Bool := false
  g : String := ""
/-- the formula q as the proposition, or as the proposition under one premiss g -/
def found (V S : Expr) (cond : String) (l : Expr) (body : Expr) (under pos : Bool) : MetaM Found := forallTelescope body fun xs t => do
  -- a proof may have no premiss besides, and a refutation may leave none out
  let good (a : Agrees) := if pos then a.more.isEmpty else a.less.isEmpty
  let some q ← derived V S t | return {}
  unless under do if let some a ← agree V S l xs q then return { ok := good a, cond, predicative := a.predicative }
  let (``QF.imp, #[_, g, q]) := q.getAppFnArgs | return {}
  let some a ← agree V S l xs q | return {}
  return { ok := good a, cond, predicative := a.predicative, g := toString (g.getAppFn.constName?.getD `other) }
/-- `¬ ∀ V, …` for the systems `Sf V`: is `…` the library's statement, or this under the premiss that identity is given? Before Sf and the bound on it only a reading may stand. -/
def fails (t c : Name) : MetaM Found := do
  forallTelescope (← getConstInfo t).type fun xs b => do
    unless b.isAppOf ``Not && xs.size ≥ 2 do return {}
    for x in xs[0:xs.size - 2] do unless (← inferType x).isConstOf ``PM.WithoutRed.Reading do return {}
    let .forallE _ (.forallE _ (.const ``Ty _) (.sort _) _) (.app (.const ``Sys _) (.bvar 0)) _ ← inferType xs[xs.size - 2]! | return {}
    let Sf := xs[xs.size - 2]!
    let cond ← forallBoundedTelescope (← inferType xs.back!) (some 1) fun vs d => do plain (d.replaceFVars vs #[mkConst `V])
    forallBoundedTelescope b.appArg! (some 1) fun vs body => do
      let f ← found vs[0]! (mkApp Sf vs[0]!) cond (← library vs[0]! (mkApp Sf vs[0]!) c) body false false
      return if f.g == "" || f.g == "PM.WithoutRed.Identity" then f else {}
/-- `∀ {V S}, condition → …`: is `…` the library's statement, or this under a premiss? -/
def holds (t c : Name) (under : Bool) : MetaM Found := do
  forallBoundedTelescope (← getConstInfo t).type (some 2) fun vs body => do
    let l ← library vs[0]! vs[1]! c
    if let .forallE _ d b _ := body then
      if (← isProp d) && d.getUsedConstants.any (fun n => (`PM.WithoutRed).isPrefixOf n) then
        return ← withLocalDeclD `hS d fun h => do found vs[0]! vs[1]! (← plain d) l (b.instantiate1 h) under true
    found vs[0]! vs[1]! "" l body under true
/-- What a converse says -/
structure Gives where
  ok : Bool := false
  /-- what is supposed besides, by the names of the definitions; and whether its letter occurs in what follows -/
  given : List (String × Bool) := []
  /-- what follows, "not" before it where it is denied -/
  what : String := ""
def sound (t : Name) : MetaM Unit := do
  let .thmInfo _ ← getConstInfo t | throwError "{t} is no theorem"
  let ax ← collectAxioms t
  unless ax.isEmpty do throwError "{t} uses {ax}"
def short (e : Expr) : String := ((e.getAppFn.constName?.getD `other).replacePrefix `PM.WithoutRed .anonymous).toString
/-- Is p the library's statement l, for all letters or at some? No premiss of the library's may be missing. -/
partial def isInstance (l p : Expr) : MetaM Bool := do
  if ← withNewMCtxDepth do
    let (ms, _, t) ← forallMetaTelescope l
    let (``QThm, #[_, _, q]) := t.getAppFnArgs | return false
    unless ← isDefEq q p do return false
    let left ← (← ms.filterM isProof).filterMapM fun h => do premiss? (← instantiateMVars (← inferType h))
    -- ♀ may stand for the double function whose value is always the same individual: it meets the condition on ♀ (`double_const`)
    let left ← left.filterM fun h => do if h.isAppOf ``PM.Double then return !(← constant h.appArg!) else return true
    return left.isEmpty
  then return true
  let (``QF.all, #[_, τ, φ]) := p.getAppFnArgs | return false
  let .lam n _ _ _ := φ.headBeta.eta | withLocalDeclD `x (← inferLetter p τ) fun x => isInstance l (mkApp φ x).headBeta
  withLocalDeclD n φ.headBeta.bindingDomain! fun x => isInstance l (φ.headBeta.beta #[x])
where
  constant (e : Expr) : MetaM Bool := do
    unless (← getEnv).contains `PM.WithoutRed.double_const do return false
    lambdaTelescope e fun xs b => return xs.size == 2 && !xs.any (b.containsFVar ·.fvarId!)
  inferLetter (p _τ : Expr) : MetaM Expr := do
  let .forallE _ d _ _ ← whnf (← inferType p.appArg!) | throwError "no letter"
  return d
/-- `∀ {V S}, Presupposes .presupposed S → ⊢ : c . ⊃ . g . ⊃ … ⊃ . X`: is c the library's statement? Each g may speak of one letter for a function, and no two of the same. -/
def gives (t c : Name) : MetaM Gives := do
  forallBoundedTelescope (← getConstInfo t).type (some 2) fun vs body => do
    let l ← library vs[0]! vs[1]! c
    let .forallE _ d _ _ := body | return {}
    unless d == mkApp3 (mkConst ``PM.WithoutRed.Presupposes) vs[0]! (mkConst ``PM.WithoutRed.Apparent.presupposed) vs[1]! do return {}
    withLocalDeclD `hS d fun h => do
      forallTelescope (body.bindingBody!.instantiate1 h) fun xs t => do
        -- letters only: no premiss, whether it stands alone or beside a letter in one binder
        unless ← xs.allM (fun x => return (← isLetter vs[0]! x) || (← isFormula vs[0]! x)) do return {}
        let some q ← derived vs[0]! vs[1]! t | return {}
        unless ← noneIdle vs[0]! vs[1]! l xs q do return {}
        let (``QF.imp, #[_, p, r]) := q.getAppFnArgs | return {}
        -- `Units V`: there are two classes of one individual
        let (p, first) := match p.getAppFnArgs with
          | (``QF.and, #[_, p', u]) => if u.isAppOf ``PM.WithoutRed.Units then (p', ["Units"]) else (p, [])
          | _ => (p, [])
        unless ← isInstance l p do return {}
        let mut given := first.map fun n => (n, #[])
        let mut r := r
        let mut seen : List FVarId := []
        repeat
          let r' ← if r.isAppOf ``QF.imp || r.isAppOf ``PM.WithoutRed.UnitIdentity then pure r else do
            let some e ← unfoldDefinition? r | break
            if e.headBeta.isAppOf ``QF.imp then pure e.headBeta else break
          let (``QF.imp, #[_, g, k]) := r'.getAppFnArgs | break
          let of ← xs.filterM fun x => do return g.containsFVar x.fvarId! && !((← inferType x) matches .app _ (.const ``Ty.ind _))
          if of.any fun x => seen.contains x.fvarId! then given := given ++ [("other", #[])]
          seen := seen ++ of.toList.map (·.fvarId!)
          given := given ++ [(if of.size ≤ 1 then short g else "other", of)]
          r := k
        let what := if r.isAppOf ``QF.neg then "not " ++ short r.appArg! else short r
        return { ok := true, given := given.map fun (n, of) => (n, of.any fun x => r.containsFVar x.fvarId!), what }
/-- Does `some_n` say, for every system S that grants what the third reading does, `⊢ (∃x) . n x`, and suppose nothing else? -/
def someLetter (n : String) : MetaM Bool := do
  let t := `PM.WithoutRed ++ .mkSimple s!"some_{n}"; let d := `PM.WithoutRed ++ .mkSimple n
  unless (← getEnv).contains t && (← getEnv).contains d do return false
  sound t
  forallBoundedTelescope (← getConstInfo t).type (some 2) fun vs body => do
    unless vs.size == 2 do return false
    let .forallE _ h b _ := body | return false
    unless h == mkApp3 (mkConst ``PM.WithoutRed.Presupposes) vs[0]! (mkConst ``PM.WithoutRed.Apparent.presupposed) vs[1]! do return false
    let (``QThm, #[V, S, q]) := b.getAppFnArgs | return false
    unless V == vs[0]! && S == vs[1]! do return false
    let (``QF.ex, #[_, a, φ]) := q.headBeta.getAppFnArgs | return false
    withLocalDeclD `x (mkApp V a) fun x => return (mkApp φ x).headBeta == mkApp2 (mkConst d) V x
/-! Does the statement speak of a sign that is defined by identity between individuals as a relation, that is, does `𝐈` between individuals occur in it when the library's definitions are put out? -/
partial def reach (env : Environment) (target n : Name) : StateM (Std.HashMap Name Bool) Bool := do
  if n == target then return true
  if let some b := (← get)[n]? then return b
  modify (·.insert n false)
  let mut r := false
  if (`PM).isPrefixOf n then
    if let some (.defnInfo d) := env.find? n then
      for c in d.value.getUsedConstants do
        if ← reach env target c then r := true
  modify (·.insert n r)
  return r
abbrev Occ := StateT (Std.HashMap Expr Bool × Std.HashMap Name Bool) MetaM
mutual
partial def occ (target : Name) (e : Expr) : Occ Bool := do
  if let some b := (← get).1[e]? then return b
  let r ← go target e
  modify fun (s, t) => (s.insert e r, t)
  return r
partial def go (target : Name) (e : Expr) : Occ Bool := do
  match e with
  | .lam _ d b _ | .forallE _ d b _ => return (← occ target d) || (← occ target b)
  | .letE _ _ v b _ => occ target (b.instantiate1 v)
  | .mdata _ b | .proj _ _ b => occ target b
  | .const n us => unf target n us #[]
  | .app .. =>
    let f := e.getAppFn; let args := e.getAppArgs
    if f.isLambda then return ← occ target e.headBeta
    for a in args do
      if !(a.isAppOf ``Arg.ind || a.isAppOf ``Arg.cls || a.isAppOf ``Arg.rel) then if ← occ target a then return true
    if let .const n us := f then unf target n us args else occ target f
  | _ => return false
partial def unf (target n : Name) (us : List Level) (args : Array Expr) : Occ Bool := do
  if n == target then return args.any fun a => a.isAppOf ``Arg.ind
  let (r, t) := (reach (← getEnv) target n).run (← get).2
  modify fun (s, _) => (s, t)
  unless r do return false
  let some (.defnInfo d) := (← getEnv).find? n | return false
  occ target ((d.value.instantiateLevelParams d.levelParams us).beta args)
end
def speaks (c : Name) : MetaM Bool := do
  withLocalDeclD `V (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V => withLocalDeclD `S (mkApp (mkConst ``Sys) V) fun S => do
    forallTelescope (← library V S c) fun _ p => return (← (occ ``QF.symIdent p).run ({}, {})).1
/-- theorems that give a proposition from something granted, and those by which it gives something back -/
def fromNames := ["identity_", "with_sums_", "with_exclusive_", "with_unit_", "granted_", "byL_", "with_product_"]
def backNames := ["needs_", "sums_", "gives_", "gives_sums_", "gives_exclusive_", "gives_unit_"]
def row (n : String) : MetaM Json := do
  let c := `PM ++ .mkSimple ("q" ++ n)
  let env ← getEnv
  let th (p : String) := `PM.WithoutRed ++ .mkSimple (p ++ n)
  let mut verdicts : Array Json := #[]
  let mut predicative := false
  for (p, s) in [("pred_", ""), ("individuals_", ""), ("fails_", ""), ("letters_", ""), ("notWithin_", ""), ("not_", "_functions"), ("not_", "_individuals")] do
    let t := `PM.WithoutRed ++ .mkSimple (p ++ n ++ s)
    unless env.contains t do continue
    sound t
    let pos := p == "pred_" || p == "individuals_"
    let f ← if pos then holds t c false else fails t c
    if f.ok && (!pos || f.g == "") then
      predicative := predicative || f.predicative
      verdicts := verdicts.push (.mkObj [("v", if pos then "S" else "N"), ("by", t.getString!), ("if", f.cond), ("identity", f.g != "")])
    -- for some a second theorem, `letters_…`, says it of the library's statement
    else unless !pos && env.contains (th "letters_") do throwError "{t} does not say of {c} what its name promises"
  let mut from_ : Array Json := #[]
  for p in fromNames do
    if env.contains (th p) then
      sound (th p)
      let f ← holds (th p) c true
      unless f.ok do throwError "{th p} does not say that {c} follows"
      from_ := from_.push (.mkObj [("by", (th p).getString!), ("from", f.g)])
  let mut back : Array Json := #[]
  for p in backNames do
    if env.contains (th p) then
      sound (th p)
      let g ← gives (th p) c
      unless g.ok do throwError "{th p} is no converse of {c}"
      -- a condition is written down, unless a theorem of its own says that some letter meets it, and that letter does not occur in what follows
      let given ← g.given.filterMapM fun (n, follows) => do if !follows && (← someLetter n) then return none else return some n
      back := back.push (.mkObj [("by", (th p).getString!), ("if", toJson given), ("gives", g.what)])
  return .mkObj [("name", "q" ++ n), ("I", ← speaks c), ("verdicts", .arr verdicts), ("predicative", predicative), ("from", .arr from_), ("back", .arr back)]
end Map40to81
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some chapters ← IO.getEnv "RED_MAP_CHAPTERS" | return
  let some out ← IO.getEnv "RED_MAP_OUT" | return
  let mut lines := #[]
  for ch in chapters.splitOn "," do
    for (c, _) in env.constants.map₁.toList do
      let .str `PM s := c | continue
      unless s.startsWith s!"q{ch}_" && (s.drop (ch.length + 2)).all Char.isDigit do continue
      let j ← liftTermElabM do try Map40to81.row (s.drop 1).toString catch e => throwError "{s}: {e.toMessageData}"
      lines := lines.push j.compress
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")

-- The export of ✱9–✱13·101 with reducibility, step 1 of 2: read the derivations from Lean's environment
-- (the counterpart of ExportDerivations.lean for `PM.QThm`, which that file, a source of pm.mm, leaves as
-- it is). Run from the repository root after `lake build`:
--   [PM_MM_RAMIFIED_OUT=FILE] lake env lean scripts/pm_mm/ExportRamified.lean
-- (with PM_MM_RAMIFIED_OUT, the trees are written to FILE as JSON; without it, only the summary is printed)
-- It reads the roots of the export (data/pm_mm_ramified_roots.txt, the 119 numbered propositions) at individuals,
-- and every theorem their proofs cite at the types each citation names (one entry per theorem and types: a
-- theorem of ✱10 cited at individuals and at predicative functions of an individual is two entries), and
-- writes, for each, its binders, hypotheses, conclusion
-- and proof as a tree whose nodes are exactly the applications in the proof term of
--   - a constructor of `PM.QThm` (✱1·1–✱1·6, ✱10·1 `inst`, ✱10·11 `gen`, ✱10·12 `distrib`, ✱12·1 `red1`,
--     ✱12·11 `red2`), with its formula, function and variable arguments as written in the term;
--   - another theorem of `PM` (a reference, read in turn), or a theorem of `PM.QL` (a ✱1–✱5 theorem with
--     formulas of ✱10 put in, which the Metamath file cites from Part 1);
--   - a hypothesis, applied to variables if it is one of the form ∀ y, …;
--   - a cast between two `QThm` types.
-- A premise ∀ y, … given as `fun y => d` is a node `bind` with its variable. Everything else in a proof term
-- is reduced on the spot as the kernel would (a `let` or `have`, a beta-redex, the `Trans` instances of a
-- `calc` chain, any definition that is not a theorem of `PM`). Formulas are printed in the notation of
-- metamath/pm-ramified.mm (scripts/pm_mm/RamifiedBase.lean), with Lean's names for every variable, except
-- that a binder whose token a variable in scope already prints as is given a spare name instead (as
-- RamifiedBase.lean does), so that no printed formula confuses two variables; the writer (step 2,
-- scripts/pm_mm/ramified_writer.py) chooses the Metamath names of what the term leaves open. A declaration
-- it cannot read is listed with the reason, never written half. Nothing here decides what is provable.
import Lean
import PM.Star13
open Lean Meta

namespace PMRamifiedExport

def version : String := "0.2.0"

def tyInd : Expr := mkConst ``PM.Ty.ind
def tyP1 : Expr := mkApp (mkConst ``PM.Ty.pred1) tyInd
def tyP2 : Expr := mkApp2 (mkConst ``PM.Ty.pred2) tyInd tyInd

/-- The roots: the subject of the export, `data/pm_mm_ramified_roots.txt` (another file if PM_MM_RAMIFIED_ROOTS is
    set), each at individuals (every `Ty` binder instantiated with `Ty.ind`). -/
def roots : MetaM (List (Name × List Expr)) := do
  let path := (← IO.getEnv "PM_MM_RAMIFIED_ROOTS").getD "data/pm_mm_ramified_roots.txt"
  let mut out : List (Name × List Expr) := []
  for l in (← IO.FS.lines path) do
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    let n := l.toName
    let info ← getConstInfo n
    let mut k := 0
    let mut t := info.type
    repeat
      match t.consumeMData with
      | .forallE _ d b _ =>
        if d.isConstOf ``PM.Ty then k := k + 1
        t := b
      | _ => break
    out := out ++ [(n, List.replicate k tyInd)]
  return out

def tyTag (τ : Expr) : MetaM String := do
  if ← isDefEq τ tyInd then return "ind"
  if ← isDefEq τ tyP1 then return "p1"
  if ← isDefEq τ tyP2 then return "p2"
  throwError "export: a type the file does not use: {← ppExpr τ}"

def tyOfTag : String → Expr
  | "p1" => tyP1 | "p2" => tyP2 | _ => tyInd

/-- The sort of a variable's type (as RamifiedBase.lean's `sortOf`). -/
partial def sortOf (t : Expr) : MetaM String := do
  let t ← instantiateMVars t
  if t.isAppOfArity ``PM.QF 1 then return "wff"
  if t.isForall then
    let r ← forallTelescope t fun xs b => do
      unless b.isAppOfArity ``PM.QF 1 do throwError "export: not a formula-valued function: {← ppExpr t}"
      let mut s := "ab"
      for x in xs do
        match ← sortOf (← inferType x) with
        | "ind" => s := s ++ "0"
        | "p1" => s := s ++ "1"
        | "p2" => s := s ++ "2"
        | k => throwError "export: an argument of sort {k}"
      return s
    return r
  if t.isApp && t.getAppFn.isFVar && t.getAppNumArgs == 1 then return ← tyTag t.appArg!
  throwError "export: no sort for {← ppExpr t}"

def suffix : String → String
  | "p1" => "!" | "p2" => "!!" | "ab00" => "2" | "ab000" => "3" | "ab1" => "'" | "ab2" => "''"
  | _ => ""

def stemOf (n : Name) : String :=
  match n.eraseMacroScopes.toString with
  | "φ" => "ph" | "ψ" => "ps" | "χ" => "ch" | "θ" => "th" | s => s.replace "'" "p"

def tokOf (x : Expr) : MetaM String := do
  let d ← x.fvarId!.getDecl
  return stemOf d.userName ++ suffix (← sortOf d.type)

/-- The tokens of the variables of the formula language in the local context. -/
def scopeToks : MetaM (Array String) := do
  let mut out : Array String := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    try out := out.push (stemOf d.userName ++ suffix (← sortOf d.type)) catch _ => pure ()
  return out

/-- Names a binder may be given instead of its own, by sort (RamifiedBase.lean has the same list). -/
def spare : String → List Name
  | "ind" => [`x, `y, `z, `w, `u, `v, `t, `i, `j, `k, `m, `n, `o]
  | "p1" => [`x, `y, `z, `w, `f, `g, `φ, `ψ, `m, `n, `o, `h, `k]
  | "ab0" => [`φ, `ψ, `χ, `θ]
  | _ => []

/-- The name a new binder of type `ty` is printed with: its own, unless a variable in scope already
    prints as that token (printing it would confuse the two), then the first spare name that does not. -/
def freshName (n : Name) (ty : Expr) : MetaM Name := do
  let k ← sortOf ty
  let used ← scopeToks
  if !used.contains (stemOf n ++ suffix k) then return n
  for m in spare k do
    if !used.contains (stemOf m ++ suffix k) then return m
  throwError "export: no name for a variable of sort {k} outside {used}"

/-- A formula or term in the file's notation (RamifiedBase.lean's `fml`), unfolding any definition that is
    not one of PM's signs. -/
partial def fml (e : Expr) (fuel : Nat := 2000) : MetaM String := do
  if fuel == 0 then throwError "export: formula unfolding did not terminate"
  let e := (← instantiateMVars e).consumeMData.headBeta
  match e with
  | .fvar _ => tokOf e
  | .lam n ty b _ =>
    withLocalDeclD (← freshName n ty) ty fun x => do
      return s!"( \\ {← tokOf x} . {← fml (b.instantiate1 x) fuel} )"
  | _ =>
    let f := e.getAppFn
    let as := e.getAppArgs
    match f with
    | .const c _ =>
      let p (i : Nat) := fml as[i]! fuel
      if c == ``PM.QF.neg && as.size == 2 then return s!"-. {← p 1}"
      if c == ``PM.QF.or && as.size == 3 then return s!"( {← p 1} \\/ {← p 2} )"
      if c == ``PM.QF.imp && as.size == 3 then return s!"( {← p 1} -> {← p 2} )"
      if c == ``PM.QF.and && as.size == 3 then return s!"( {← p 1} /\\ {← p 2} )"
      if c == ``PM.QF.iff && as.size == 3 then return s!"( {← p 1} <-> {← p 2} )"
      if c == ``PM.QF.all && as.size == 3 then return s!"( all {← p 2} )"
      if c == ``PM.QF.app1 && as.size == 5 then return s!"( {← p 3} {← p 4} )"
      if c == ``PM.QF.app2 && as.size == 7 then return s!"( {← p 4} {← p 5} {← p 6} )"
      if c == ``PM.QF.ex && as.size == 3 then return s!"( ex {← p 2} )"
      if c == ``PM.QF.fimp && as.size == 4 then return s!"( fimp {← p 2} {← p 3} )"
      if c == ``PM.QF.fiff && as.size == 4 then return s!"( fiff {← p 2} {← p 3} )"
      if c == ``PM.QF.all2 && as.size == 4 then return s!"( all2 {← p 3} )"
      if c == ``PM.QF.all3 && as.size == 5 then return s!"( all3 {← p 4} )"
      if c == ``PM.QF.ex2 && as.size == 4 then return s!"( ex2 {← p 3} )"
      if c == ``PM.QF.ex3 && as.size == 5 then return s!"( ex3 {← p 4} )"
      if c == ``PM.QF.fimp2 && as.size == 5 then return s!"( fimp2 {← p 3} {← p 4} )"
      if c == ``PM.QF.fiff2 && as.size == 5 then return s!"( fiff2 {← p 3} {← p 4} )"
      if c == ``PM.QF.ident && as.size == 4 then return s!"( {← p 2} = {← p 3} )"
      if (`PM.QF).isPrefixOf c || c == ``PM.QF then throwError "export: cannot print {← ppExpr e}"
      let e' ← whnfCore e
      if e' != e then return ← fml e' (fuel - 1)
      if let some e'' ← unfoldDefinition? e then return ← fml e'' (fuel - 1)
      throwError "export: cannot print {← ppExpr e}"
    | .fvar _ =>
      let mut s ← fml f fuel
      for a in as do s := s!"( {s} {← fml a fuel} )"
      return s
    | _ => throwError "export: cannot print {← ppExpr e}"

def valueOf? (info : ConstantInfo) : Option Expr :=
  match info with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | _ => none

def qthmArg? (t : Expr) : Option Expr :=
  if t.isAppOfArity ``PM.QThm 3 then some t.appArg! else none

/-- What a binder of a theorem's type is. -/
inductive Kind where
  | skip | inst | formula | var | fn | hyp | allHyp
  deriving BEq, Repr

def kindOf (t : Expr) : MetaM Kind := do
  let t ← instantiateMVars t
  if t.isConstOf ``PM.Ty then return .skip
  if t.isAppOfArity ``PM.Sys 1 then return .skip
  if t.isForall then
    let (isTy, isHyp, isFn) ← forallTelescope t fun xs b => do
      return (b.isSort && xs.size == 1, (qthmArg? b).isSome, b.isAppOfArity ``PM.QF 1)
    if isTy then return .skip
    if isHyp then return .allHyp
    if isFn then return .fn
  if t.isAppOfArity ``PM.QF 1 then return .formula
  if (qthmArg? t).isSome then return .hyp
  if t.isAppOfArity ``PM.Reducibility 2 || t.isAppOfArity ``PM.Comprehension 2 then return .inst
  if t.isApp && t.getAppFn.isFVar && t.getAppNumArgs == 1 then return .var
  throwError "export: a binder of a shape the export does not read: {← ppExpr t}"

def label (n : Name) (tags : List String) : String :=
  let base := (n.replacePrefix `PM .anonymous).toString
  if tags.all (· == "ind") then base else base ++ "-" ++ "-".intercalate tags

structure St where
  hyps : Std.HashMap FVarId Nat := {}
  queue : Array (Name × List String) := #[]
  inlined : NameSet := {}

abbrev M := StateRefT St MetaM

def constructors : List Name :=
  [``PM.QThm.mp, ``PM.QThm.taut, ``PM.QThm.add, ``PM.QThm.perm, ``PM.QThm.assoc, ``PM.QThm.sum,
   ``PM.QThm.inst, ``PM.QThm.gen, ``PM.QThm.distrib, ``PM.QThm.red1, ``PM.QThm.red2]

def isReadable (n : Name) : MetaM Bool := do
  unless (`PM).isPrefixOf n do return false
  let info ← getConstInfo n
  unless info matches .thmInfo _ do return false
  forallTelescope info.type fun _ b => return (qthmArg? b).isSome

mutual
/-- The tree of a proof term of type `QThm S _`. -/
partial def deriv (e : Expr) (fuel : Nat := 100000) : M Json := do
  if fuel == 0 then throwError "export: proof unfolding did not terminate"
  let e ← instantiateMVars e
  match e with
  | .mdata _ b => return ← deriv b fuel
  | .letE _ _ v b _ => return ← deriv (b.instantiate1 v) (fuel - 1)
  | _ => pure ()
  let e := e.headBeta
  if e.isLet || e.isMData then return ← deriv e (fuel - 1)
  let f := e.getAppFn
  let as := e.getAppArgs
  if let .fvar id := f then
    match (← get).hyps.get? id with
    | some i =>
      let mut at_ : Array Json := #[]
      for a in as do at_ := at_.push (toJson (← fml a))
      return Json.mkObj [("hyp", toJson i), ("at", Json.arr at_)]
    | none => throwError "export: a free variable in a proof position: {← ppExpr e}"
  if let .proj tn i st := f then
    -- a projection of an instance (the `Trans` of a `calc` chain): unfold the instance, then reduce
    let e' ← whnfCore (mkAppN (.proj tn i (← whnf st)) as)
    if e' == e then throwError "export: cannot reduce the projection {← ppExpr e}"
    return ← deriv e' (fuel - 1)
  let .const n _ := f | throwError "export: unexpected proof term: {← ppExpr e}"
  if constructors.contains n then return ← rule n as fuel
  if n == ``PM.QThm.compr1 || n == ``PM.QThm.compr2 then throwError "export: comprehension in a proof"
  if n == ``Eq.mp || n == ``Eq.mpr || n == ``cast then
    if as.size == 4 then
      let some tgt := qthmArg? (← whnfR (← inferType e)) | throwError "export: a cast to a non-QThm type"
      return Json.mkObj [("cast", toJson (← fml tgt)), ("of", ← deriv as[3]! (fuel - 1))]
  if (`PM.QL).isPrefixOf n then
    let info ← getConstInfo n
    let mut ty := info.type
    let mut fs : Array Json := #[]
    for a in as do
      let .forallE bn d b _ ← whnf ty | throwError "export: {n} over-applied"
      if d.isAppOfArity ``PM.QF 1 then fs := fs.push (Json.mkObj [("binder", toJson bn.toString), ("f", toJson (← fml a))])
      ty := b.instantiate1 a
    return Json.mkObj [("ql", toJson ((n.replacePrefix `PM.QL .anonymous).toString)), ("f", Json.arr fs)]
  if ← isReadable n then return ← reference n as fuel
  let e' ← whnfCore e
  if e' != e then return ← deriv e' (fuel - 1)
  let info ← getConstInfo n
  if let some v := valueOf? info then
    if (`PM).isPrefixOf n then modify fun s => { s with inlined := s.inlined.insert n }
    return ← deriv ((v.instantiateLevelParams info.levelParams f.constLevels!).beta as) (fuel - 1)
  throwError "export: cannot read the proof term {← ppExpr e}"

/-- A premise of the form ∀ y, …: `fun y => d` binds y; anything else is applied to new variables. Each
    variable is named as `freshName` says, so that no variable in scope prints as it. -/
partial def premise (e : Expr) (fuel : Nat) : M Json := do
  go (← whnfR (← inferType e)) #[] #[]
where
  go (t : Expr) (ys : Array Expr) (bound : Array Json) : M Json := do
    match t with
    | .forallE n d b _ =>
      withLocalDeclD (← freshName n d) d fun y => do
        go (b.instantiate1 y) (ys.push y) (bound.push (toJson (← tokOf y)))
    | _ => return Json.mkObj [("bind", Json.arr bound), ("of", ← deriv (mkAppN e ys).headBeta (fuel - 1))]

partial def rule (n : Name) (as : Array Expr) (fuel : Nat) : M Json := do
  let r := (n.replacePrefix `PM.QThm .anonymous).toString
  let fs (is : List Nat) : M Json := do
    let mut out : Array Json := #[]
    for i in is do out := out.push (toJson (← fml as[i]!))
    return Json.arr out
  match r with
  | "mp" => return Json.mkObj [("rule", toJson r), ("f", ← fs [2, 3]),
      ("d", Json.arr #[← deriv as[4]! (fuel - 1), ← deriv as[5]! (fuel - 1)])]
  | "taut" => return Json.mkObj [("rule", toJson r), ("f", ← fs [2])]
  | "add" | "perm" => return Json.mkObj [("rule", toJson r), ("f", ← fs [2, 3])]
  | "assoc" | "sum" => return Json.mkObj [("rule", toJson r), ("f", ← fs [2, 3, 4])]
  | "inst" => return Json.mkObj [("rule", toJson r), ("ty", toJson (← tyTag as[2]!)), ("f", ← fs [3, 4])]
  | "gen" => return Json.mkObj [("rule", toJson r), ("ty", toJson (← tyTag as[2]!)), ("f", ← fs [3]),
      ("d", Json.arr #[← premise as[4]! fuel])]
  | "distrib" => return Json.mkObj [("rule", toJson r), ("ty", toJson (← tyTag as[2]!)), ("f", ← fs [3, 4])]
  | "red1" => return Json.mkObj [("rule", toJson r), ("ty", toJson (← tyTag as[2]!)), ("f", ← fs [4])]
  | "red2" => return Json.mkObj [("rule", toJson r), ("ty", toJson #[← tyTag as[2]!, ← tyTag as[3]!]),
      ("f", ← fs [5])]
  | _ => throwError "export: rule {n}"

/-- A citation of another theorem of `PM`, its arguments read against its binders; queued at its types. -/
partial def reference (n : Name) (as : Array Expr) (fuel : Nat) : M Json := do
  let info ← getConstInfo n
  let mut ty := info.type
  let mut tags : Array String := #[]
  let mut args : Array Json := #[]
  let mut ds : Array Json := #[]
  for a in as do
    let .forallE bn d b _ ← whnf ty | throwError "export: {n} over-applied"
    match ← kindOf d with
    | .skip => if d.isConstOf ``PM.Ty then tags := tags.push (← tyTag a)
    | .inst => pure ()
    | .formula | .var | .fn => args := args.push (Json.mkObj [("binder", toJson bn.toString), ("f", toJson (← fml a))])
    | .hyp => ds := ds.push (← deriv a (fuel - 1))
    | .allHyp => ds := ds.push (← premise a fuel)
    ty := b.instantiate1 a
  if (qthmArg? (← whnf ty)).isNone then throwError "export: {n} partially applied"
  let key := (n, tags.toList)
  unless (← get).queue.contains key do modify fun s => { s with queue := s.queue.push key }
  return Json.mkObj [("ref", toJson (label n tags.toList)), ("args", Json.arr args), ("d", Json.arr ds)]
end

/-- Instantiate the `Ty` binders of `t` (a type or a value) with `tys`, the others with new locals. -/
partial def telescope (t : Expr) (tys : List Expr) (isLam : Bool) (acc : Array Expr)
    (k : Array Expr → Expr → MetaM α) : MetaM α := do
  match t.consumeMData, isLam with
  | .forallE n d b bi, false | .lam n d b bi, true =>
    if d.isConstOf ``PM.Ty then
      match tys with
      | τ :: rest => telescope (b.instantiate1 τ) rest isLam acc k
      | [] => throwError "export: more Ty binders than types given"
    else withLocalDecl n bi d fun x => telescope (b.instantiate1 x) tys isLam (acc.push x) k
  | t', _ =>
    unless tys.isEmpty do throwError "export: fewer Ty binders than types given"
    k acc t'

/-- The binders of a hypothesis ∀ y, …, each named as `freshName` says. -/
partial def hypTelescope (t : Expr) (bound : Array Json) (k : Array Json → Expr → MetaM α) : MetaM α := do
  match t.consumeMData with
  | .forallE n d b _ =>
    withLocalDeclD (← freshName n d) d fun y => do hypTelescope (b.instantiate1 y) (bound.push (toJson (← tokOf y))) k
  | b => k bound b

/-- One theorem at its types. -/
def exportOne (n : Name) (tags : List String) : M Json := do
  let info ← getConstInfo n
  let some v := valueOf? info | throwError "export: {n} has no value"
  let tys := tags.map tyOfTag
  let q0 := (← get).queue
  let (j, q) ← telescope info.type tys false #[] fun xs body => do
    let mut binders : Array Json := #[]
    let mut hyps : Array Json := #[]
    let mut hmap : Std.HashMap FVarId Nat := {}
    for x in xs do
      let t ← inferType x
      let nm := (← x.fvarId!.getDecl).userName.toString
      match ← kindOf t with
      | .skip | .inst => pure ()
      | .formula | .var | .fn =>
        binders := binders.push (Json.mkObj [("name", toJson nm), ("token", toJson (← tokOf x)),
          ("sort", toJson (← sortOf t))])
      | .hyp =>
        hmap := hmap.insert x.fvarId! hyps.size
        hyps := hyps.push (Json.mkObj [("binder", toJson nm), ("f", toJson (← fml (qthmArg? t).get!))])
      | .allHyp =>
        let h ← hypTelescope t #[] fun bound b => do
          return Json.mkObj [("binder", toJson nm), ("bind", Json.arr bound), ("f", toJson (← fml (qthmArg? b).get!))]
        hmap := hmap.insert x.fvarId! hyps.size
        hyps := hyps.push h
    let some c := qthmArg? body | throwError "export: {n} does not conclude a QThm"
    let concl ← fml c
    let value := (v.instantiateLevelParams info.levelParams (info.levelParams.map mkLevelParam)).beta
      (← allArgs info.type tys xs)
    let (proof, st) ← (deriv value).run { hyps := hmap, queue := q0 }
    let inl := st.inlined.toList.map (·.toString) |>.toArray.qsort (· < ·)
    return (Json.mkObj [("name", toJson n.toString), ("label", toJson (label n tags)), ("types", toJson tags),
      ("binders", Json.arr binders), ("hyps", Json.arr hyps), ("concl", toJson concl), ("proof", proof),
      ("inlined", toJson inl)], st.queue)
  modify fun s => { s with queue := q }
  return j
where
  allArgs (t : Expr) (tys : List Expr) (xs : Array Expr) : MetaM (Array Expr) := do
    let mut out : Array Expr := #[]
    let mut t := t
    let mut tys := tys
    let mut i := 0
    repeat
      match t.consumeMData with
      | .forallE _ d b _ =>
        if d.isConstOf ``PM.Ty then
          match tys with
          | τ :: rest => out := out.push τ; t := b.instantiate1 τ; tys := rest
          | [] => throwError "export: more Ty binders than types given"
        else
          let x := xs[i]!
          out := out.push x; t := b.instantiate1 x; i := i + 1
      | _ => break
    return out

def run : M Json := do
  let mut out : Array Json := #[]
  let mut notRead : Array Json := #[]
  let mut done : Array (Name × List String) := #[]
  for (r, tys) in (← roots) do
    let mut tags : List String := []
    for τ in tys do tags := tags ++ [← tyTag τ]
    modify fun s => { s with queue := s.queue.push (r, tags) }
  repeat
    let q := (← get).queue
    let some key := q.find? (fun k => !done.contains k) | break
    done := done.push key
    try
      out := out.push (← exportOne key.1 key.2)
    catch err =>
      notRead := notRead.push (Json.mkObj [("name", toJson key.1.toString), ("types", toJson key.2),
        ("reason", toJson (← err.toMessageData.toString))])
  return Json.mkObj [("tool", toJson "ExportRamified.lean"), ("version", toJson version),
    ("lean", toJson Lean.versionString), ("theorems", Json.arr out), ("not_read", Json.arr notRead)]

end PMRamifiedExport

open PMRamifiedExport in
#eval show MetaM Unit from do
  let (j, _) ← run.run {}
  if let some outFile ← IO.getEnv "PM_MM_RAMIFIED_OUT" then IO.FS.writeFile outFile (j.compress ++ "\n")
  let th := (j.getObjValD "theorems").getArr?.toOption.getD #[]
  let nr := (j.getObjValD "not_read").getArr?.toOption.getD #[]
  let names := th.map fun t => (t.getObjValD "label").getStr?.toOption.getD "?"
  IO.println s!"ExportRamified {version}: {th.size} declarations at their types read, {nr.size} not read"
  IO.println s!"read: {" ".intercalate names.toList}"
  for x in nr do IO.println s!"not read: {x.compress}"
  unless nr.isEmpty do throwError "ExportRamified: {nr.size} declarations not read"

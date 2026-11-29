-- pm.mm export, step 1 of 2: read the derivation objects of ✱1–✱5 from Lean's environment.
-- Run by scripts/pm_mm/pm_mm.py (`lake env lean scripts/pm_mm/ExportDerivations.lean`), which sets
-- PM_MM_ROOTS (a file of Lean names, one per line) and PM_MM_OUT (the JSON file this writes);
-- docs/PM_MM.md describes the format and what is trusted.
--
-- For every root, and every theorem a root's proof refers to, this reads the declaration's type and its
-- proof term (the kernel's `Expr`, as stored in the environment; nothing is re-elaborated) and writes
--   * its formula binders (`p : F`) and hypotheses (`h : Thm φ`), and its conclusion `Thm ψ`;
--   * its proof as a tree whose nodes are exactly the applications in the proof term of
--     - a constructor of `PM.Thm` (`mp`: ✱1·1; `taut`, `add`, `perm`, `assoc`, `sum`: ✱1·2–✱1·6),
--     - another theorem of the same shape (a reference, exported in turn),
--     - a hypothesis,
--     - a cast `Eq.mp` / `Eq.mpr` / `cast` between two `Thm` types (written with its target),
--   with the formula arguments of each node as written in the term.
-- Everything else in a proof term is unfolded on the spot, as the kernel would reduce it: a `let` or
-- `have`, a beta-redex, and a theorem or definition that is not of that shape (`Pf.dist Γ a b` for a
-- concrete list `Γ`: its `List.rec` is reduced on the list). Formulas are read in PM's notation: the
-- constructors `F.neg`, `F.or` and the definitions `F.imp`, `F.and`, `F.iff` (✱1·01, ✱3·01, ✱4·01)
-- are kept; every other definition (the statement definitions `s2_05`, `ctx`, `Pf`) is unfolded.
-- A theorem whose type has a binder of another type (a list `Γ : List F`) is not of that shape: it is a
-- schema over lists, which a Metamath statement cannot express; it is reported, with the reason, and
-- inlined wherever a proof uses it at a concrete list. Nothing here decides what is provable: the
-- Metamath verifiers check every step pm_mm.py writes.
import Lean
import PM.Replay2
import PM.Complete
open Lean Meta

namespace PMMM

def version : String := "0.1.0"

/-- The primitive rules: constructor name, the name pm.mm uses, and its number of formula arguments
    (`mp` also takes two derivations). -/
def primitives : List (Name × String × Nat) :=
  [(``PM.Thm.mp, "mp", 2), (``PM.Thm.taut, "taut", 1), (``PM.Thm.add, "add", 2),
   (``PM.Thm.perm, "perm", 2), (``PM.Thm.assoc, "assoc", 3), (``PM.Thm.sum, "sum", 3)]

def connectives : List (Name × String × Nat) :=
  [(``PM.F.neg, "neg", 1), (``PM.F.or, "or", 2), (``PM.F.imp, "imp", 2), (``PM.F.and, "and", 2),
   (``PM.F.iff, "iff", 2)]

/-- A formula in PM's notation, as JSON: `{"v": name}`, `{"atom": s}` (`F.var` of a literal), or
    `{"c": connective, "a": [arguments]}`. Unfolds every definition but the three of PM. -/
partial def formula (e : Expr) (fuel : Nat := 10000) : MetaM Json := do
  if fuel == 0 then throwError "pm_mm: formula unfolding did not terminate: {e}"
  let e ← instantiateMVars e
  let e := e.consumeMData.headBeta
  if let .fvar id := e then
    return Json.mkObj [("v", toJson (← id.getDecl).userName.toString)]
  if let .const n _ := e.getAppFn then
    let args := e.getAppArgs
    if let some (_, c, k) := connectives.find? (·.1 == n) then
      if args.size == k then
        let mut as : Array Json := #[]
        for a in args do as := as.push (← formula a fuel)
        return Json.mkObj [("c", toJson c), ("a", Json.arr as)]
    if n == ``PM.F.var && args.size == 1 then
      if let .lit (.strVal s) := args[0]!.consumeMData then
        return Json.mkObj [("atom", toJson s)]
      throwError "pm_mm: F.var of something other than a string literal: {e}"
  let e' ← whnfCore e
  if e' != e then return ← formula e' (fuel - 1)
  if let some e'' ← unfoldDefinition? e then return ← formula e'' (fuel - 1)
  throwError "pm_mm: cannot read as a formula: {e}"

/-- `Thm φ` (behind any definition, e.g. `Pf Γ φ`) ↦ `φ`. -/
def thmArg? (t : Expr) : MetaM (Option Expr) := do
  let t ← whnf t
  if t.isAppOfArity ``PM.Thm 1 then return some t.appArg! else return none

/-- The binders of a constant's type, if it is a theorem schema pm.mm can state: every binder a
    formula (`F`) or a derivation (`Thm _`), the conclusion a `Thm _`. -/
def isSchema (n : Name) : MetaM Bool := do
  let info ← getConstInfo n
  unless info matches .thmInfo _ do return false
  forallTelescope info.type fun xs body => do
    for x in xs do
      let t ← inferType x
      unless t.isConstOf ``PM.F || (← thmArg? t).isSome do return false
    return (← thmArg? body).isSome

/-- The value of a definition or theorem (never an `opaque` constant, which the kernel does not unfold). -/
def valueOf? (info : ConstantInfo) : Option Expr :=
  match info with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | _ => none

/-- The value of a constant applied to arguments (delta, then beta). -/
def delta? (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  let info ← getConstInfo n
  let some v := valueOf? info | return none
  return some ((v.instantiateLevelParams info.levelParams us).beta e.getAppArgs)

/-- The rules (constructors of `Thm`) and theorem schemas a constant's value names, and, through the
    theorems of `PM` that are not schemas (which the export inlines), theirs: what the derivation uses,
    read from the term directly, to compare with the steps the export writes. -/
partial def usesOf (n : Name) (seen : NameSet := {}) : MetaM (NameSet × NameSet) := do
  let some v := valueOf? (← getConstInfo n) | return ({}, {})
  let mut direct : NameSet := {}
  let mut via : NameSet := {}
  let mut seen := seen.insert n
  for c in v.getUsedConstants do
    if primitives.any (·.1 == c) then direct := direct.insert c
    else if (← getEnv).contains c && (`PM).isPrefixOf c && (← getConstInfo c) matches .thmInfo _ then
      if ← isSchema c then direct := direct.insert c
      else if !seen.contains c then
        seen := seen.insert c
        let (d, w) ← usesOf c seen
        for x in d do via := via.insert x
        for x in w do via := via.insert x
  return (direct, via)

structure St where
  hyps : Std.HashMap FVarId Nat := {}
  refs : NameSet := {}
  inlined : NameSet := {}

abbrev M := StateRefT St MetaM

/-- The derivation tree of a proof term of type `Thm _`. -/
partial def deriv (e : Expr) (fuel : Nat := 100000) : M Json := do
  if fuel == 0 then throwError "pm_mm: proof unfolding did not terminate"
  let e ← instantiateMVars e
  match e with
  | .mdata _ b => return ← deriv b fuel
  | .letE _ _ v b _ => return ← deriv (b.instantiate1 v) (fuel - 1)
  | _ => pure ()
  let e := e.headBeta
  if let .fvar id := e then
    match (← get).hyps.get? id with
    | some i => return Json.mkObj [("hyp", toJson i)]
    | none => throwError "pm_mm: a free variable in a proof position: {e}"
  let .const n _ := e.getAppFn
    | throwError "pm_mm: unexpected proof term (not an application of a constant): {e}"
  let args := e.getAppArgs
  if let some (_, r, k) := primitives.find? (·.1 == n) then
    let fs ← args[0:k].toArray.mapM fun a => formula a
    let ds ← args[k:].toArray.mapM fun a => deriv a (fuel - 1)
    unless args.size == k + (if r == "mp" then 2 else 0) do
      throwError "pm_mm: {n} applied to {args.size} arguments"
    return Json.mkObj [("rule", toJson r), ("f", Json.arr fs), ("d", Json.arr ds)]
  if n == ``Eq.mp || n == ``Eq.mpr || n == ``cast then
    if args.size == 4 then
      let some tgt ← thmArg? (← inferType e) | throwError "pm_mm: a cast to a type that is not Thm: {e}"
      let src := args[3]!
      return Json.mkObj [("cast", ← formula tgt), ("of", ← deriv src (fuel - 1))]
  if ← isSchema n then
    let info ← getConstInfo n
    -- read the arguments against the binders
    let mut ty := info.type.instantiateLevelParams info.levelParams (e.getAppFn.constLevels!)
    let mut fargs : Array Json := #[]
    let mut dargs : Array Json := #[]
    for a in args do
      let ty' ← whnf ty
      let .forallE bn d b _ := ty' | throwError "pm_mm: {n} over-applied"
      if d.isConstOf ``PM.F then
        fargs := fargs.push (Json.mkObj [("binder", toJson bn.toString), ("f", ← formula a)])
      else
        dargs := dargs.push (← deriv a (fuel - 1))
      ty := b.instantiate1 a
    if (← thmArg? ty).isNone then throwError "pm_mm: {n} partially applied in {e}"
    modify fun s => { s with refs := s.refs.insert n }
    return Json.mkObj [("ref", toJson n.toString), ("f", Json.arr fargs), ("d", Json.arr dargs)]
  -- not a node: reduce it, as the kernel would
  let e' ← whnfCore e
  if e' != e then return ← deriv e' (fuel - 1)
  if let some e'' ← delta? e then
    modify fun s => { s with inlined := s.inlined.insert n }
    return ← deriv e'' (fuel - 1)
  throwError "pm_mm: cannot read the proof term {e}"

/-- One theorem: binders, hypotheses, conclusion and proof. -/
def exportThm (n : Name) : M Json := do
  let info ← getConstInfo n
  let some v := valueOf? info | throwError "pm_mm: {n} has no value"
  forallTelescope info.type fun xs body => do
    let mut vars : Array Json := #[]
    let mut hyps : Array Json := #[]
    let mut binders : Array Json := #[]
    let mut hmap : Std.HashMap FVarId Nat := {}
    for x in xs do
      let t ← inferType x
      let nm := (← x.fvarId!.getDecl).userName.toString
      if t.isConstOf ``PM.F then
        vars := vars.push (toJson nm)
        binders := binders.push (Json.mkObj [("name", toJson nm), ("kind", toJson "F")])
      else
        let some φ ← thmArg? t | throwError "pm_mm: {n}: binder {nm} is neither F nor Thm"
        binders := binders.push (Json.mkObj [("name", toJson nm), ("kind", toJson "Thm"),
          ("hyp", toJson hyps.size)])
        hmap := hmap.insert x.fvarId! hyps.size
        hyps := hyps.push (Json.mkObj [("binder", toJson nm), ("f", ← formula φ)])
    let some ψ ← thmArg? body | throwError "pm_mm: {n}: conclusion is not Thm"
    let concl ← formula ψ
    modify fun s => { s with hyps := hmap }
    let proof ← deriv (v.beta xs)
    let env ← getEnv
    let doc ← findDocString? env n
    let mod := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!.toString
      | none => ""
    let line := match ← findDeclarationRanges? n with
      | some r => r.selectionRange.pos.line
      | none => 0
    let (direct, via) ← usesOf n
    let names (s : NameSet) : Json := toJson (s.toList.map (·.toString) |>.toArray.qsort (· < ·))
    return Json.mkObj [("name", toJson n.toString), ("module", toJson mod), ("line", toJson line),
      ("uses", names direct), ("uses_via_inlined", names via),
      ("inlined", names (← get).inlined),
      ("doc", toJson (doc.getD "")), ("vars", Json.arr vars), ("hyps", Json.arr hyps), ("binders", Json.arr binders),
      ("concl", concl), ("proof", proof)]

/-- Export the roots and every theorem their proofs refer to; report the roots that are not schemas. -/
def run (roots : List Name) : M Json := do
  let mut done : NameSet := {}
  let mut out : Array Json := #[]
  let mut skipped : Array Json := #[]
  let mut todo : Array Name := #[]
  for r in roots do
    if !(← getEnv).contains r then
      skipped := skipped.push (Json.mkObj [("name", toJson r.toString), ("reason", toJson "not in the environment")])
    else if ← isSchema r then todo := todo.push r
    else
      let t ← ppExpr (← getConstInfo r).type
      skipped := skipped.push (Json.mkObj [("name", toJson r.toString),
        ("reason", toJson s!"not a schema over formulas: its type is {t}")])
  let mut inlined : NameSet := {}
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    modify fun s => { s with refs := {}, inlined := {} }
    try
      out := out.push (← exportThm n)
    catch err =>
      skipped := skipped.push (Json.mkObj [("name", toJson n.toString),
        ("reason", toJson s!"the exporter cannot read it: {← err.toMessageData.toString}")])
      continue
    let st ← get
    for m in st.inlined do inlined := inlined.insert m
    for m in st.refs do
      unless done.contains m do todo := todo.push m
  return Json.mkObj [("tool", toJson "ExportDerivations.lean"), ("version", toJson version),
    ("lean", toJson Lean.versionString), ("roots", toJson (roots.map (·.toString))),
    ("theorems", Json.arr out), ("not_exported", Json.arr skipped),
    ("inlined", toJson (inlined.toList.map (·.toString) |>.toArray.qsort (· < ·)))]

end PMMM

open PMMM in
#eval show MetaM Unit from do
  let some rootsFile ← IO.getEnv "PM_MM_ROOTS" | throwError "set PM_MM_ROOTS"
  let some outFile ← IO.getEnv "PM_MM_OUT" | throwError "set PM_MM_OUT"
  let lines := (← IO.FS.readFile rootsFile).splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (fun l => l ≠ "" && !l.startsWith "#")
  let roots := lines.map String.toName
  let (j, _) ← (run roots).run {}
  IO.FS.writeFile outFile (j.compress ++ "\n")
  IO.println s!"pm_mm export: {roots.length} roots written to {outFile}"

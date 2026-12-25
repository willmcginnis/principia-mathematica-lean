-- Every theorem's name and statement, and the definitions the statements use, for data/statements.tsv
-- (docs/VERIFICATION.md, "The list of statements"). Run by scripts/statement_list.py, which writes the list
-- and compares it with those of earlier releases; by hand, after `lake build`:
-- `lake env lean Checks/StatementList.lean`. Each line printed is one JSON object
-- `{"name", "kind", "canon", "text"}`; the last is `{"declarations": <their number>}`.
--
-- Printed: every theorem written in the source of the modules imported below and of those they import (Lean's
-- own left out), private ones included (Lean's own companions of a declaration, as `injEq`, are not written in the
-- source); and every definition, inductive type and other constant of those modules that one of these
-- statements uses, directly or through other definitions.
--
-- `canon` is what is compared: the elaborated type (for a definition or an opaque constant also its value, for an
-- inductive type its constructors' types, for a structure also its fields' names in order, which say what each
-- projection selects) in the canonical text of Checks/Canon.lean, without binder names, and here also
-- without what is not part of the statement:
-- - a proof inside a statement or a definition is printed as `proof`, whatever proves it;
-- - Lean's numbered helper definitions (`match_1`, `_f`) are replaced by their values, since their names and
--   numbers depend on which declarations come first;
-- - universe parameters are numbered in order, without their names.
-- A definition of these modules is named, not replaced by its value, and has its own line, so that a changed
-- definition is one changed line; the statement definitions `PM.s<N>_<M>` of PM/Statements.lean are replaced
-- by their bodies, as for the lock of released names. `text` is the signature as Lean prints it, for the
-- reader; it is not compared with earlier releases.
--
-- The imports, other than Lean's, are the roots of lakefile.toml's libraries; scripts/statement_list.py fails if
-- they are not.
import Lean
import PM
import Checks.PinnedStatements
import Checks.Canon
import Checks.StructureFiles
open Lean Meta PMCanon

namespace StatementList

/-- Whether `c` is declared in a module of this repository: one whose name begins as that of a module imported
    above does, Lean's own left out. -/
def ours (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i =>
    let first := env.header.moduleNames[i.toNat]!.getRoot
    first != `Init && first != `Lean && env.header.imports.any (·.module.getRoot == first)
  | none => false

/-- A helper definition Lean made for one of ours, as `PM.QF.eval.match_1`. -/
def isHelper (env : Environment) (c : Name) : Bool :=
  ours env c && (privateToUserName c).isInternalDetail && env.find? c matches some (.defnInfo _)

/-- `e` with its proofs erased, and the helper definitions and the statement definitions `PM.s<N>_<M>`
    replaced by their values. -/
def normal (e : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform e (pre := fun e => do
    if e.isSort then return .done e
    if ← isProof e then return .done (mkConst `proof)
    if let .const c us := e.getAppFn then
      if isHelper env c || isStatementDef c then
        let v ← instantiateValueLevelParams (← getConstInfo c) us
        return .visit (v.beta e.getAppArgs)
    return .continue)

/-- The canonical text of `e`, an expression of a declaration with the universe parameters `us`, and the
    constants the text names. -/
def text (us : List Name) (e : Expr) : MetaM (String × Array Name) := do
  let numbered := (List.range us.length).map fun i => Level.param (.mkSimple s!"u{i + 1}")
  let e ← normal (e.instantiateLevelParams us numbered)
  return (canon e, e.getUsedConstants)

/-- The declaration on whose line `c` is compared: for the constructors, recursors and projections of an
    inductive type, the type. -/
partial def owner (env : Environment) (c : Name) : Name :=
  match env.find? c with
  | some (.ctorInfo d) => d.induct
  | some (.recInfo d) => d.getMajorInduct
  | _ =>
    if let some d := env.getProjectionFnInfo? c then d.ctorName.getPrefix
    else if isAuxRecursor env c || isNoConfusion env c then owner env c.getPrefix
    else c

/-- The kind of `c`, its canonical text, and the constants the text names. -/
def content (c : Name) : MetaM (String × String × Array Name) := do
  let info ← getConstInfo c
  let (type, used) ← text info.levelParams info.type
  match info with
  | .thmInfo _ => return ("theorem", type, used)
  | .defnInfo d =>
    let (value, used') ← text d.levelParams d.value
    return ("definition", s!"{type} := {value}", used ++ used')
  | .inductInfo d =>
    let mut s := type
    let mut all := used
    for k in d.ctors do
      let i ← getConstInfo k
      let (t, u) ← text i.levelParams i.type
      s := s ++ s!" | {k} : {t}"
      all := all ++ u
    if let some i := getStructureInfo? (← getEnv) c then s := s ++ s!" | fields {i.fieldNames.toList}"
    return ("inductive", s, all)
  | .opaqueInfo d =>
    let (value, used') ← text d.levelParams d.value
    return ("opaque", s!"{type} := {value}", used ++ used')
  | .axiomInfo _ => return ("axiom", type, used)
  | _ => return ("constant", type, used)

/-- The signature of `c` as Lean prints it, on one line, without the name. -/
def signature (c : Name) : MetaM String := do
  let f ← withOptions (fun o => (o.set `pp.deepTerms true).set `pp.maxSteps 1000000) <|
    PrettyPrinter.ppSignature c
  let words := (f.fmt.pretty (width := 1000000)).splitOn "\n" |>.flatMap (·.splitOn " ")
  let s := " ".intercalate (words.filter (· ≠ ""))
  for n in [c, privateToUserName c] do
    if s.startsWith (n.toString ++ " ") then
      return String.ofList (s.toList.drop (n.toString.length + 1))
  return s

/-- Print the line of `c`; return the constants its canonical text names. -/
def line (c : Name) : MetaM (Array Name) := do
  let (kind, t, used) ← content c
  IO.println (Json.mkObj [("name", toJson c.toString), ("kind", toJson kind), ("canon", toJson t),
    ("text", toJson (← signature c))]).compress
  return used

def main : MetaM Unit := do
  let env ← getEnv
  let mut todo : Array Name := #[]
  for (c, info) in env.constants.toList do
    unless info matches .thmInfo _ do continue
    if ours env c && (← findDeclarationRanges? c).isSome then todo := todo.push c
  let mut seen : NameSet := {}
  let mut count := 0
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    count := count + 1
    for k in ← line c do
      let k := owner env k
      if ours env k && !(env.find? k matches some (.thmInfo _)) then todo := todo.push k
  IO.println (Json.mkObj [("declarations", toJson count)]).compress

end StatementList

-- one command prints every statement, so the time that Lean allows for one command is not enough
set_option maxHeartbeats 0 in
run_meta StatementList.main

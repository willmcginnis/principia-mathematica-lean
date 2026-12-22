-- The subject of a Metamath export of ✱9–✱13·101 with reducibility: what its derivations use.
-- Run from the repository root: `lake env lean scripts/pm_mm/RamifiedSubject.lean` (after `lake build`).
-- It reads `data/pm_mm_ramified_roots.txt` (one Lean name per line; another file if PM_MM_RAMIFIED_ROOTS
-- names one, as tests/ramified_subject_negative.sh does) and `metamath/pm.mm`, writes nothing, and fails,
-- with the reason, if a check below fails.
--
-- For every root, and every declaration of `PM` its proof refers to (transitively, through theorems and
-- definitions; the constructors of `QF` and `Ty`, and the macros of `PM.QF`, are formulas and types and are
-- not followed), this reads the proof term as stored in the environment and reports:
--   * the rules of `PM.QThm` the closure applies (the primitive propositions of ✱1 and ✱10's alternative
--     method, and ✱12·1, ✱12·11), and fails if it applies comprehension (`compr1`, `compr2`), which is not
--     among PM's primitive propositions (docs/TYPES_DESIGN.md, decision 6);
--   * the roots whose closure applies ✱12·1 or ✱12·11, and fails unless they are exactly ✱12·1, ✱12·11 and
--     ✱13·101 (or those of the three that are among the roots): PM says of ✱13·101, p. 177, "It will be
--     observed that the proof uses the axiom of reducibility"; that it is the first numbered proposition
--     after ✱12 whose proof does is an observation of this repository;
--   * the ✱1–✱5 theorems the closure cites through `PM.QL` (each a `liftThm` of a theorem of PM/Replay.lean
--     or PM/Replay2.lean) that are not a `$p` of `metamath/pm.mm`, the database the export would extend,
--     and fails unless they are exactly `notInPmMm` below;
--   * the shapes of the binders of every theorem of the closure, and fails on a shape outside the list
--     `allowed` below: the shapes a Metamath statement of the export has to express;
--   * any constant outside `PM` the closure uses, and fails on one outside `foreign` below.
-- Nothing here decides what is provable or writes a database.
import Lean
import PM.Star13
open Lean Meta

namespace PMRamified

def version : String := "0.1.0"

/-- The rules of `QThm`, with PM's numbers (PM/Quant.lean). -/
def rules : List (Name × String) :=
  [(``PM.QThm.mp, "mp ✱1·1"), (``PM.QThm.taut, "taut ✱1·2"), (``PM.QThm.add, "add ✱1·3"),
   (``PM.QThm.perm, "perm ✱1·4"), (``PM.QThm.assoc, "assoc ✱1·5"), (``PM.QThm.sum, "sum ✱1·6"),
   (``PM.QThm.inst, "inst ✱10·1"), (``PM.QThm.gen, "gen ✱10·11"), (``PM.QThm.distrib, "distrib ✱10·12"),
   (``PM.QThm.compr1, "compr1 (comprehension)"), (``PM.QThm.compr2, "compr2 (comprehension)"),
   (``PM.QThm.red1, "red1 ✱12·1"), (``PM.QThm.red2, "red2 ✱12·11")]

def comprehension : List Name := [``PM.QThm.compr1, ``PM.QThm.compr2]
def reducibility : List Name := [``PM.QThm.red1, ``PM.QThm.red2]

/-- The roots whose closure may apply ✱12·1 or ✱12·11. -/
def expectedRed : List Name := [``PM.q12_1, ``PM.q12_11, ``PM.q13_101]

/-- The ✱1–✱5 theorems the closure cites that `metamath/pm.mm` does not hold. Its subject is the ✱1–✱5
    theorems whose closure avoids `PM.Pf.hy` (data/pm_mm_roots.txt). In this subject ✱4·71 is cited by
    the proof of ✱10·55 and ✱5·61 by that of ✱10·57; both must be in the database before those two are
    exported. -/
def notInPmMm : List Name := [``PM.t4_71, ``PM.t5_61]

/-- Constants outside `PM` a closure may use: the `Trans` of the `calc` chains (PM/Chain.lean) and the
    numerals of the type `Ty.pred1 a := Ty.fn1 a 0`. -/
def foreign : List Name := [``Trans, ``Trans.mk, ``Trans.trans, ``Nat, ``OfNat.ofNat, ``instOfNatNat]

/-- Formula and type vocabulary: recorded, not followed. -/
def isVocabulary (n : Name) : Bool :=
  (`PM.QF).isPrefixOf n || (`PM.Ty).isPrefixOf n ||
    [``PM.QF, ``PM.Ty, ``PM.QThm, ``PM.Sys, ``PM.Reducibility].contains n

def valueOf? (info : ConstantInfo) : Option Expr :=
  match info with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | _ => none

/-- The shape of a binder's type, in words. Definitions of `PM` that stand for a `QThm` (the `QImp`,
    `QIff` of PM/Chain.lean) are unfolded first. -/
partial def shape (t : Expr) : MetaM String := do
  let t ← instantiateMVars t
  if t.isConstOf ``PM.Ty then return "Ty"
  if t.isAppOfArity ``PM.Sys 1 then return "Sys V"
  if t.isAppOfArity ``PM.QF 1 then return "formula"
  if t.isAppOfArity ``PM.QThm 3 then return "derivation"
  if t.isAppOfArity ``PM.Reducibility 2 then return "[Reducibility S]"
  if t.isForall then
    let r ← forallTelescope t fun xs b => do
      let mut s : Array String := #[]
      for x in xs do s := s.push (← shape (← inferType x))
      return " → ".intercalate s.toList ++ " → " ++ (← shape b)
    return r
  if t.isApp && t.getAppFn.isFVar && t.getAppNumArgs == 1 then return "variable"
  if t.isSort then return "Sort"
  if let .const n _ := t.getAppFn then
    if (`PM).isPrefixOf n then
      if let some t' ← unfoldDefinition? t then return ← shape t'
  return s!"other: {← ppExpr t}"

/-- The shapes a statement of the export has to express. -/
def allowed : List String :=
  ["Ty", "Ty → Sort", "Sys V", "[Reducibility S]", "formula", "variable", "derivation",
   "variable → formula", "variable → variable → formula", "variable → variable → variable → formula",
   "variable → derivation", "variable → variable → derivation"]

/-- The `$p` labels of a Metamath database, comments removed. -/
def provedLabels (text : String) : NameSet := Id.run do
  let flat := text.map fun c => if c == '\n' || c == '\t' || c == '\r' then ' ' else c
  let toks := flat.splitOn " " |>.filter (· ≠ "")
  let mut out : NameSet := {}
  let mut inComment := false
  let mut prev := ""
  for t in toks do
    if inComment then
      if t == "$)" then inComment := false
      continue
    if t == "$(" then inComment := true; continue
    if t == "$p" then out := out.insert (Name.mkSimple prev)
    prev := t
  return out

structure Closure where
  order : Array Name := #[]
  rulesUsed : NameSet := {}
  lifts : NameSet := {}
  vocabulary : NameSet := {}
  foreignUsed : NameSet := {}

/-- Every declaration of `PM` the roots' values refer to, transitively. -/
partial def closure (roots : Array Name) : MetaM Closure := do
  let mut c : Closure := {}
  let mut seen : NameSet := {}
  let mut todo := roots
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    c := { c with order := c.order.push n }
    let some v := valueOf? (← getConstInfo n) | continue
    for k in v.getUsedConstants do
      if rules.any (·.1 == k) then c := { c with rulesUsed := c.rulesUsed.insert k }
      else if (`PM.QL).isPrefixOf k then c := { c with lifts := c.lifts.insert k }
      else if isVocabulary k then c := { c with vocabulary := c.vocabulary.insert k }
      else if (`PM).isPrefixOf k then
        let info ← getConstInfo k
        if info matches .thmInfo _ || info matches .defnInfo _ then todo := todo.push k
        else c := { c with vocabulary := c.vocabulary.insert k }
      else c := { c with foreignUsed := c.foreignUsed.insert k }
  return c

/-- The ✱1–✱5 theorem a lift `PM.QL.t…` is made from: the theorem of `PM` its value names whose conclusion
    is a `PM.Thm`. -/
def liftBase (n : Name) : MetaM Name := do
  let some v := valueOf? (← getConstInfo n) | throwError "ramified subject: {n} has no value"
  let mut found : Array Name := #[]
  for k in v.getUsedConstants do
    unless (`PM).isPrefixOf k do continue
    let info ← getConstInfo k
    unless info matches .thmInfo _ do continue
    if k == ``PM.liftThm then continue
    let isThm ← forallTelescope info.type fun _ b => do
      return (← whnf b).isAppOfArity ``PM.Thm 1
    if isThm then found := found.push k
  match found.toList with
  | [k] => return k
  | _ => throwError "ramified subject: {n} is not a lift of one ✱1–✱5 theorem: {found.toList}"

def names (s : NameSet) : String :=
  ", ".intercalate ((s.toList.map (·.toString)).toArray.qsort (· < ·)).toList

def ruleNames (s : NameSet) : String :=
  ", ".intercalate (rules.filter (s.contains ·.1) |>.map (·.2))

def run (roots : Array Name) (db : NameSet) : MetaM Unit := do
  let mut failures : Array String := #[]
  for r in roots do
    let some info := (← getEnv).find? r | throwError "ramified subject: {r} is not in the environment"
    unless info matches .thmInfo _ do throwError "ramified subject: {r} is not a theorem"
    let ok ← forallTelescope info.type fun _ b => return b.isAppOfArity ``PM.QThm 3
    unless ok do throwError "ramified subject: {r}: its conclusion is not a QThm"
  let c ← closure roots
  let thms ← c.order.filterM fun n => return (← getConstInfo n) matches .thmInfo _
  let defs ← c.order.filterM fun n => return (← getConstInfo n) matches .defnInfo _
  IO.println s!"ramified subject {version}: {roots.size} roots; closure {c.order.size} declarations of PM ({thms.size} theorems, {defs.size} definitions: {names (defs.foldl (·.insert ·) {})})"
  IO.println s!"rules applied: {ruleNames c.rulesUsed}"
  let compr := comprehension.filter c.rulesUsed.contains
  IO.println s!"comprehension in the closure: {compr.length}"
  unless compr.isEmpty do failures := failures.push s!"the closure applies comprehension: {compr}"
  -- which roots reach ✱12·1 / ✱12·11
  let mut redRoots : Array Name := #[]
  for r in roots do
    let cr ← closure #[r]
    if reducibility.any cr.rulesUsed.contains then redRoots := redRoots.push r
  IO.println s!"roots whose proofs apply ✱12·1 or ✱12·11: {names (redRoots.foldl (·.insert ·) {})}"
  let expected := expectedRed.filter roots.contains
  unless redRoots.toList.all expected.contains && expected.all redRoots.contains do
    failures := failures.push s!"roots applying reducibility {redRoots.toList}, expected {expected}"
  if roots.contains ``PM.q13_101 then
    let c13 ← closure #[``PM.q13_101]
    IO.println s!"closure of PM.q13_101: {c13.order.size} declarations, {c13.lifts.size} lifts of ✱1–✱5; rules applied: {ruleNames c13.rulesUsed}"
  -- the lifts, against metamath/pm.mm
  let mut missing : Array Name := #[]
  for l in c.lifts do
    let b ← liftBase l
    let label := b.replacePrefix `PM .anonymous
    unless db.contains label do missing := missing.push b
  IO.println s!"lifts of ✱1–✱5: {c.lifts.size}; not a $p of metamath/pm.mm: {missing.size} ({names (missing.foldl (·.insert ·) {})})"
  unless missing.toList.all notInPmMm.contains && notInPmMm.all missing.contains do
    failures := failures.push s!"lifted theorems not in pm.mm: {missing.toList}, expected {notInPmMm}"
  -- binder shapes
  let mut counts : Std.HashMap String Nat := {}
  let mut odd : Array String := #[]
  for n in thms do
    let ss ← forallTelescope (← getConstInfo n).type fun xs _ => do
      let mut acc : Array String := #[]
      for x in xs do acc := acc.push (← shape (← inferType x))
      return acc
    for s in ss do
      counts := counts.insert s (counts.getD s 0 + 1)
      unless allowed.contains s do odd := odd.push s!"{n}: {s}"
  for s in allowed do
    if let some k := counts.get? s then IO.println s!"  binders {s}: {k}"
  IO.println s!"binder shapes outside the expected set: {odd.size}"
  for o in odd do IO.println s!"  {o}"
  unless odd.isEmpty do failures := failures.push s!"{odd.size} binders of another shape"
  -- constants outside PM
  let strange := c.foreignUsed.toList.filter (!foreign.contains ·)
  IO.println s!"constants outside PM: {names c.foreignUsed}; unexpected: {strange.length}"
  unless strange.isEmpty do failures := failures.push s!"unexpected constants outside PM: {strange}"
  unless failures.isEmpty do
    throwError "ramified subject: {failures.size} checks failed: {failures.toList}"
  IO.println "ramified subject: all checks passed"

end PMRamified

open PMRamified in
#eval show MetaM Unit from do
  let path := (← IO.getEnv "PM_MM_RAMIFIED_ROOTS").getD "data/pm_mm_ramified_roots.txt"
  let lines := (← IO.FS.readFile path).splitOn "\n"
    |>.map (·.trimAscii.toString) |>.filter (fun l => l ≠ "" && !l.startsWith "#")
  let db := provedLabels (← IO.FS.readFile "metamath/pm.mm")
  run (lines.map String.toName).toArray db

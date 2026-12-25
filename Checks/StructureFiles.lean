import Lean
import PM.Quant
/-!
  Which declarations may use Lean's axioms without a line of their own in `tests/expected_axiom_users.txt`: those of the files that `tests/structure_files.txt` names, if their statement does not speak of a
  derivation. AllAxioms.lean and the kernel census apply this rule.

  What counts as a derivation is the list `derivations`: every proof system that the library defines. Other predicates for what is derived come to one of
  these when they are written out, and are found in that way: `QThmWith` by its first rule, `Der`, `CDer`, `PM.AppendixB.Provable` and `FollowsFrom` by their definitions. The
  systems themselves (`Sys V`, `sysWithin`, `sysOrders`, the sets of axioms of PM/WithoutRed/AppendixB/) are arguments of these predicates, and derive nothing by themselves.
  A statement that a formula is true in a structure (`PStruct.holds`) speaks of no derivation.
-/
namespace StructureFiles
open Lean
/-- the modules of the files named in `tests/structure_files.txt`; run from the root of the repository -/
def listed : IO (List Name) := do
  let lines ← IO.FS.lines "tests/structure_files.txt"
  return lines.toList.filterMap fun l =>
    let l := ((l.splitOn "#").headD "").trimAscii.toString
    if l.endsWith ".lean" then some (((l.dropEnd 5).toString.splitOn "/").foldl Name.mkStr .anonymous) else none
/-- The proof systems of the library: ✱1 to ✱5 (`Thm`), ✱10's method (`QThm`), the same as a finite proof (`QProof`), ✱9's method (`Thm9`) and the same if every
bound variable has to occur (`Thm9NoDummy`), classes and relations as objects (`CThm`), and that of Appendix B (`BThm`). `tests/test_axiom_users.py` finds each of them in the library, and
tries the rule on it. -/
def derivations : List Name := [`PM.Thm, `PM.QThm, `PM.QProof, `PM.F9.Thm9, `PM.F9.Thm9NoDummy, `PM.CThm, `PM.AppendixB.BThm]
/-- Is one of these constants in `derivations`, or a definition or a structure of this library that comes to one of them when it is written out? -/
partial def reaches (env : Environment) (cs : Array Name) : StateM NameSet Bool := do
  for c in cs do
    if derivations.contains c then return true
    -- by its module, not by its name: a private definition, or one outside the namespace PM, is looked through too
    let ours := match env.getModuleIdxFor? c with | some k => (`PM).isPrefixOf env.header.moduleNames[k.toNat]! | none => true
    if (← get).contains c || !ours then continue
    modify (·.insert c)
    let inside := match env.find? c with
      | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
      | some (.inductInfo d) => d.ctors.toArray.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants)).getD #[]
      | _ => #[]
    if ← reaches env inside then return true
  return false
/-- The statement speaks of one of the `derivations`, by name or by way of a definition: it says that something is derived, or that it is not. -/
def speaksOfDerivation (env : Environment) (i : ConstantInfo) : Bool := ((reaches env i.type.getUsedConstants).run {}).1
/-- c is in one of the files and does not speak of a derivation. -/
def aboutStructures (env : Environment) (files : List Name) (c : Name) : Bool := match env.getModuleIdxFor? c, env.find? c with
  | some k, some i => files.contains env.header.moduleNames[k.toNat]! && !speaksOfDerivation env i
  | _, _ => false
/-- The declarations of the library's modules whose names are outside the namespace `PM`, and which speak of a derivation: AllAxioms.lean, which goes by names, looks at these too. -/
def derivationsOutside (env : Environment) : Array Name := (env.constants.fold (init := (#[], {})) fun (acc, seen) c i =>
  let ours := match env.getModuleIdxFor? c with | some k => (`PM).isPrefixOf env.header.moduleNames[k.toNat]! | none => true
  if !ours || (`PM).isPrefixOf c || c.isInternal || c.toString.startsWith "_private.PM." then (acc, seen) else
    -- what was looked through for one declaration without coming to a derivation is not looked through again
    match (reaches env i.type.getUsedConstants).run seen with
    | (true, _) => (acc.push c, seen)
    | (false, seen) => (acc, seen)).1
end StructureFiles

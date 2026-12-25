-- Axiom audit of every declaration whose name starts with `PM` (theorems, definitions, helpers, models,
-- including `PM.sound`), and of every private declaration of the PM modules (`_private.PM.…`), not just
-- the selection printed by AxiomCheck.lean. Compiler-internal auxiliaries (`match_`, `proof_`, `eq_` …)
-- are reached through the declarations that use them, since `collectAxioms` is transitive.
-- The pinned statements are imported too: their check theorems (`PM.check_pinned_…`) are under `PM`.
-- A declaration in a file that tests/structure_files.txt lists is counted apart, unless its statement speaks of a derivation (Checks/StructureFiles.lean).
-- Other non-internal names in those modules are looked at if their statements speak of derivations; they are not in the two counts.
-- Run with `lake env lean AllAxioms.lean`; it reports how many were checked and lists any that use an axiom.
import Lean
import PM
import Checks.PinnedStatements
import Checks.StructureFiles
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let pub := env.constants.fold (init := #[]) fun acc c _ =>
    if (`PM).isPrefixOf c && !c.isInternal then acc.push c else acc
  let priv := env.constants.fold (init := #[]) fun acc c _ =>
    if c.toString.startsWith "_private.PM." then acc.push c else acc
  let files ← StructureFiles.listed
  let mut apart : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for c in pub ++ priv ++ StructureFiles.derivationsOutside env do
    let axs ← liftCoreM (Lean.collectAxioms c)
    if axs.size > 0 then
      if StructureFiles.aboutStructures env files c then apart := apart + 1 else bad := bad.push (c, axs)
  logInfo m!"checked {pub.size} declarations under PM and {priv.size} private PM declarations; {apart} declarations in the files listed in tests/structure_files.txt use an axiom; {bad.size} use an axiom: {bad}"

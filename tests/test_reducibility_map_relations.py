"""docs/REDUCIBILITY_MAP_RELATIONS.md and data/reducibility_map_relations.json: the page shows the data; Lean finds the committed
labels again for a part of the map; the theorems by hand reach the systems that the page names; and the programs do not refute
theorems, prove what fails or grant what is not on the list."""
import json
import os
import pathlib
import sys
import tempfile
import subprocess
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import DATA, ROOT, run

FALSE_CLAIMS = """import PM.WithoutRed.Domain
open PM PM.WithoutRed
example := failsWithMatrices% q31_11
example := failsForIndividuals% q35_1
example := sparedMore% q31_1 any
example := sparedMore% q20_3 any
example : ¬ ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)), QThm (sysWithin .individuals) (QF.ex (τ := Ty.pred1 .ind) fun f =>
    QF.fiff (domOf R) fun x => .app1 f x) := not_12_1_dom (fun _ => sysWithin .individuals) fun _ => matrixIndividuals_matrices
"""
FOUND = """import PM.WithoutRed.Domain
open PM PM.WithoutRed
example := failsWithMatrices% q34_3
example := failsForIndividuals% q34_21
example := failsForIndividuals% q34_24
"""
EVERY_READING = """import PM.WithoutRed.Assigned
import PM.WithoutRed.Tagged
open PM PM.WithoutRed
-- a proposition that fails on the third reading, and the example of p. 61, in the systems of all three
example := fails_37_351 .first (fun _ => sysMatrices) fun _ => individualsOnly_matrices
example := fails_37_351 .first (fun _ => sysOnIndividuals) fun _ => individualsOnly_onIndividuals
example (w : Apparent) := fails_37_351 .second (fun _ => sysWithin w) fun _ => individualsOnly_within w
example (third : Bool) := fails_37_351 .first (fun _ => sysAssigned third) fun _ => individualsOnly_assigned third
example := not_12_1_some .first (fun _ => sysMatrices) fun _ => individualsOnly_matrices
example := not_12_1_some .first (fun _ => sysOnIndividuals) fun _ => individualsOnly_onIndividuals
example (w : Apparent) := not_12_1_some .second (fun _ => sysWithin w) fun _ => individualsOnly_within w
-- F!{x̂(xRy)} as a function of y is not granted for every F and R in any of the three
example := not_12_1_context .first (fun _ => sysMatrices) fun _ => individualsOnly_matrices
example := not_12_1_context .first (fun _ => sysOnIndividuals) fun _ => individualsOnly_onIndividuals
example := not_12_1_context .first (fun _ => sysOnFunctions) fun _ => matrixIndividuals_onFunctions.individualsOnly
example (w : Apparent) := not_12_1_context .second (fun _ => sysWithin w) fun _ => individualsOnly_within w
-- those that fail on the third where a class or a function stands for an individual
example (w : Apparent) := not_33_13_to_functions .second (fun _ => sysWithin w) fun _ => individualsOnly_within w
example (w : Apparent) := fails_38_2_class (fun _ => sysWithin w) fun _ => individualsOnly_within w
example (w : Apparent) := fails_38_3_functions (fun _ => sysWithin w) fun _ => upToTwo_within w
-- ✱37·71 and ✱37·711 on the first two, whatever functions of individuals are granted
example := not_37_71_functions (fun _ => sysMatrices) fun _ => matricesOnly_matrices
example := not_37_71_functions (fun _ => sysOnIndividuals) fun _ => matricesOnly_onIndividuals
example := not_37_711_functions (fun _ => sysOnIndividuals) fun _ => matricesOnly_onIndividuals
"""
CONTEXTS = """import PM.WithoutRed.Given
open PM PM.WithoutRed QF
-- the four propositions of ✱37 in a system that grants F!{x̂(xRy)} for every F and R in addition to what the third reading's system grants
example {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (h : ∀ (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred1 (Ty.pred1 .ind))),
    Rep1 S fun y => cls (fun x => .app2 R x y) fun θ => .app1 F θ) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :=
  have h' := context_conv hS.low κ (fun R => h R κ) R
  And.intro (And.intro (given_37_71 hS R β κ (h R κ)) (given_37_711 hS R β κ h'))
    (And.intro (given_37_712 hS R β κ (h R κ)) (given_37_713 hS R β κ h'))
-- they are the propositions that fail on the third reading: with the refutations they show that its system does not grant so much
abbrev Referents := ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))),
    Rep1 (sysWithin .presupposed) fun y => cls (fun x => .app2 R x y) fun θ => .app1 κ θ
abbrev Relata := ∀ (V : Ty → Type) (R : V (Ty.pred2 .ind .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))),
    Rep1 (sysWithin .presupposed) fun x => cls (fun y => .app2 R x y) fun θ => .app1 κ θ
example : ¬ Referents := fun h => fails_37_71 .second (fun _ => sysWithin .presupposed) (fun _ => individualsOnly_within .presupposed)
  fun V R β κ _ => given_37_71 (presupposes_within .presupposed) R β κ (h V R κ)
example : ¬ Relata := fun h => fails_37_711 .second (fun _ => sysWithin .presupposed) (fun _ => individualsOnly_within .presupposed)
  fun V R β κ _ => given_37_711 (presupposes_within .presupposed) R β κ (h V R κ)
example : ¬ Referents := fun h => fails_37_712 .second (fun _ => sysWithin .presupposed) (fun _ => individualsOnly_within .presupposed)
  fun V R β κ _ => given_37_712 (presupposes_within .presupposed) R β κ (h V R κ)
example : ¬ Relata := fun h => fails_37_713 .second (fun _ => sysWithin .presupposed) (fun _ => individualsOnly_within .presupposed)
  fun V R β κ _ => given_37_713 (presupposes_within .presupposed) R β κ (h V R κ)
"""
GIVEN = """import PM.WithoutRed.Given
open PM PM.WithoutRed QF
variable {V : Ty → Type} {S : Sys V} (κ : V (Ty.pred1 (Ty.pred1 .ind)))
example (hS : Presupposes .presupposed S) :
    Rep1 S fun θ : V (Ty.pred1 .ind) => ex fun α : V (Ty.pred1 .ind) => QF.and (.app1 κ α) (.app1 κ θ) := given% hS
-- an apparent relation is of no higher order than φ!ẑ, but φ!ẑ does not presuppose relations
example : Within .orders fun φ : V (Ty.pred1 .ind) => .all fun R : V (Ty.pred2 .ind .ind) => .all fun x : V .ind => .or (.app1 φ x) (.app2 R x x) :=
  ⟨.all (Ty.pred2 .ind .ind) (.all .ind (.or (.app1 (.place (.s (.s .z))) (.place .z)) (.app2 (.place (.s .z)) (.place .z) (.place .z)))),
    Frm.ok_iff rfl, rfl⟩
"""
NOT_GIVEN = GIVEN.replace("Presupposes .presupposed", "Presupposes .individuals") + """
example (hS : Presupposes .presupposed S) : Rep1 S fun x : V .ind => ex fun α : V (Ty.pred1 .ind) => QF.and (.app1 κ α) (.app1 α x) := given% hS
example (hS : Presupposes .presupposed S) : Rep1 S fun φ : V (Ty.pred1 .ind) =>
    .all fun R : V (Ty.pred2 .ind .ind) => .all fun x : V .ind => .or (.app1 φ x) (.app2 R x x) := given% hS
"""

def lean(text):
    """(exit code, output) of Lean on a file with this text."""
    with tempfile.TemporaryDirectory() as tmp:
        f = pathlib.Path(tmp) / "Text.lean"
        f.write_text(text, encoding="utf-8")
        return run(["lake", "env", "lean", str(f)])


class TestRelationsMap(unittest.TestCase):
    def test_page(self):
        code, out = run([sys.executable, "scripts/reducibility_map/relations_map.py", "--page"])
        self.assertEqual(code, 0, out)

    def test_labels_found_again(self):
        rows = json.loads((DATA / "reducibility_map_relations.json").read_text(encoding="utf-8"))
        want = [r for r in rows if r["name"].startswith("q31_1")]
        self.assertGreater(len(want), 10)
        with tempfile.TemporaryDirectory() as tmp:
            out = pathlib.Path(tmp) / "out.jsonl"
            env = dict(os.environ, RED_MAP_CHAPTERS="31.1", RED_MAP_OUT=str(out))
            proc = subprocess.run(["lake", "env", "lean", "scripts/reducibility_map/Map.lean"], cwd=ROOT, env=env,
                                  capture_output=True, text=True, timeout=1800)
            self.assertEqual(proc.returncode, 0, proc.stdout)
            lines = out.read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[-1], "done")
        self.assertEqual([json.loads(line) for line in lines[:-1]], want)

    def test_refuters(self):
        """what the refuters find only by dropping an idle quantifier, or by putting a class for an identity"""
        code, out = lean(FOUND)
        self.assertEqual(code, 0, out)

    def test_every_reading(self):
        """what the page says of the systems of the three readings, and of those where F!(φ!ẑ, x) is granted as a function of x"""
        code, out = lean(EVERY_READING)
        self.assertEqual(code, 0, out)

    def test_contexts(self):
        """what the page says of ✱37·71·711·712·713 if F!{x̂(xRy)} is granted as a function of y"""
        code, out = lean(CONTEXTS)
        self.assertEqual(code, 0, out)

    def test_given(self):
        """an apparent class is granted in a function of a class where apparent functions are, and never in one of an individual; an apparent
        relation is not granted in a function of φ!ẑ"""
        code, out = lean(GIVEN)
        self.assertEqual(code, 0, out)
        code, out = lean(NOT_GIVEN)
        self.assertNotEqual(code, 0)
        self.assertEqual(out.count("an apparent variable not granted"), 3, out)
        self.assertEqual(out.count(": error"), 3, out)

    def test_false_claims_refused(self):
        code, out = lean(FALSE_CLAIMS)
        self.assertNotEqual(code, 0)
        self.assertEqual(out.count("nothing found"), 2, out)  # ✱31·11 and ✱35·1 are not refuted
        self.assertEqual(out.count("not written"), 2, out)  # no predicative function for a letter of any order
        self.assertEqual(out.count(": error"), 5, out)  # and `sysWithin .individuals` grants more than matrices


if __name__ == "__main__":
    unittest.main()

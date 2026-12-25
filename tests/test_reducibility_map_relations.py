"""docs/REDUCIBILITY_MAP_RELATIONS.md and data/reducibility_map_relations.json: the page shows the data; Lean finds the committed
labels again for a part of the map, under the conditions that the second part of the page names for them; the theorems by hand reach the
systems that the page names; and the programs do not refute theorems, prove what fails or grant what is not on the list."""
import copy
import json
import os
import pathlib
import sys
import tempfile
import subprocess
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import DATA, ROOT, run

sys.path.insert(0, str(ROOT / "scripts" / "reducibility_map"))
import relations_map  # noqa: E402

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
import PM.WithoutRed.Given
import PM.WithoutRed.Tagged
import PM.WithoutRed.RenamingMatrices
open PM PM.WithoutRed
-- a proposition that fails on the third reading, and the example of p. 61, in the systems of all three
example := fails_37_351 .first (fun _ => sysMatrices) fun _ => firstOrderOnly_matrices
example := fails_37_351 .first (fun _ => sysOnIndividuals) fun _ => individualsOnly_onIndividuals.firstOrder
example (w : Apparent) := fails_37_351 .second (fun _ => sysWithin w) fun _ => firstOrderOnly_within w
example (third : Bool) := fails_37_351 .first (fun _ => sysAssigned third) fun _ => (individualsOnly_assigned third).firstOrder
example := not_12_1_some .first (fun _ => sysMatrices) fun _ => individualsOnly_matrices
example := not_12_1_some .first (fun _ => sysOnIndividuals) fun _ => individualsOnly_onIndividuals
example (w : Apparent) := not_12_1_some .second (fun _ => sysWithin w) fun _ => individualsOnly_within w
-- F!{x̂(xRy)} as a function of y is not granted for every F and R in any of the three
example := not_12_1_context .first (fun _ => sysMatrices) fun _ => individualsOnly_matrices
example := not_12_1_context .first (fun _ => sysOnIndividuals) fun _ => individualsOnly_onIndividuals
example := not_12_1_context .first (fun _ => sysOnFunctions) fun _ => matrixIndividuals_onFunctions.individualsOnly
example (w : Apparent) := not_12_1_context .second (fun _ => sysWithin w) fun _ => individualsOnly_within w
-- those that fail on the third where a class or a function stands for an individual
example (w : Apparent) := not_33_13_to_functions .second (fun _ => sysWithin w) fun _ => firstOrderOnly_within w
example (w : Apparent) := fails_38_2_class_double (fun _ => sysWithin w) fun _ => firstOrderOnly_within w
example (w : Apparent) := fails_38_3_functions (fun _ => sysWithin w) fun _ => upToTwo_within w
-- ✱38·1 fails on the third for x ♀ y = c, and is a theorem for ∩ between predicative classes of individuals
example (w : Apparent) := fails_38_1 .second (fun _ => sysWithin w) fun _ => firstOrderOnly_within w
example {V : Ty → Type} := @inter_38_1 V (sysWithin .presupposed) individuals_within
-- ✱38·2 for a class x and x ♀ y = c fails on the second as well, and with the restricted matrices, and is a theorem on the first
example := fails_38_2_class_double (fun _ => sysOnIndividuals) fun _ => individualsOnly_onIndividuals_second.firstOrder
example := fails_38_2_class_double (fun _ => sysBuilt false) fun _ => individualsOnly_built.firstOrder
example {V : Ty → Type} := @matrices_38_2_class V
-- for individuals it is a theorem with the restricted matrices, with the numbers as letters, for each ♀ that meets the condition
example := matrices_38_2 (letteredLow_built (fun _ => Nat) letters_nat)
-- ✱37·71 and ✱37·711 on the first two, whatever functions of individuals are granted
example := not_37_71_functions (fun _ => sysMatrices) fun _ => matricesOnly_matrices
example := not_37_71_functions (fun _ => sysOnIndividuals) fun _ => matricesOnly_onIndividuals
example := not_37_711_functions (fun _ => sysOnIndividuals) fun _ => matricesOnly_onIndividuals
-- the system that goes by order, as p. 56 does, meets what each label of the third reading asks of a system
example {V : Ty → Type} (hV : Letters (V .ind)) : Presupposes .presupposed (sysWithin (V := V) .orders) ∧ Lettered (sysWithin (V := V) .orders) :=
  ⟨presupposed_orders, lettered_orders V hV⟩
example {V : Ty → Type} : IndividualsOnly .second (sysWithin (V := V) .orders) ∧ FirstOrderOnly .second (sysWithin (V := V) .orders) ∧
    UpToTwo (sysWithin (V := V) .orders) ∧ WrittenOnly (sysWithin (V := V) .orders) :=
  ⟨individualsOnly_within _, firstOrderOnly_within _, upToTwo_within _, writtenOnly_within _⟩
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
EXTENDED = """import PM.WithoutRed.LimitContexts
import PM.WithoutRed.WithContexts
import PM.WithoutRed.NoProduct
import PM.WithoutRed.NotGivenClasses
import PM.WithoutRed.RenamingMatrices
open PM PM.WithoutRed QF
-- where statements F!{x̂(xRy)} are granted besides: a law with ᗡ in its premiss becomes a theorem on the first reading, one about products does not,
example := fun V => contexts_37_43 V (withContexts sysMatrices) forContexts_matrixContexts
example := not_34_35_pairs (fun _ => withContexts sysMatrices) fun _ => matrixPairs_matrices
-- and that becomes one where they are granted as functions of two individuals, and about classes defined by formulas
example := fun V => statements_34_35 V (withStatements sysMatrices) forStatements_matrixStatements
-- the associative law and the image law of ✱37·6 fail there as well
example := (failsWithContexts% q34_21) (fun _ => withStatements sysMatrices) fun _ => matrixContexts_statements
example := not_37_6_either.2 (fun _ => withStatements sysMatrices) fun _ => matrixContexts_statements
-- ✱37·351 fails on all three readings with these statements, and ✱38·1 with it
example := fails_37_351 .first (fun _ => withStatements sysMatrices) fun _ => firstOrderOnly_matrixStatements
example := fails_37_351 .first (fun _ => withStatements sysOnIndividuals) fun _ => firstOrderOnly_onIndividualsStatements
example (w : Apparent) := fails_37_351 .second (fun _ => withStatements (sysWithin w)) fun _ => firstOrderOnly_withinStatements w
example (w : Apparent) := fails_38_1 .second (fun _ => withStatements (sysWithin w)) fun _ => firstOrderOnly_withinStatements w
-- ✱37·712 fails on the first two and is a theorem on the third
example := not_37_712_functions (fun _ => withStatements sysMatrices) fun _ => matricesOnly_matrixStatements
example := not_37_712_functions (fun _ => withStatements sysOnIndividuals) fun _ => matricesOnly_onIndividualsStatements
example := fun V => contexts_37_712 V (withContexts (sysWithin .presupposed)) presupposesContexts_withinContexts
-- on the second reading nothing changes: what D‘R asks for there is that D be given, which no such statement makes it
example := not_33_13_functions (fun _ => withStatements sysOnIndividuals) fun _ => matricesOnly_onIndividualsStatements
-- ✱38·2, and on the third reading ✱38·22·23·3, stay theorems, with other letters for letters
example {V : Ty → Type} (hV : Letters (V .ind)) := matrices_38_2 (letteredLow_statements V hV)
example {V : Ty → Type} (hV : Letters (V .ind)) := pred_38_3 (lettered_statements V hV)
"""
NOT_EXTENDED = """import PM.WithoutRed.WithContexts
import PM.WithoutRed.NoProduct
open PM PM.WithoutRed QF
-- a law about products is neither refuted in the wider extension nor proved in the narrower, by these theorems
example := not_34_35_pairs (fun _ => withStatements sysMatrices) fun _ => matrixPairs_matrices
example := fun V => statements_34_35 V (withContexts sysMatrices) forStatements_matrixStatements
example := fun V => contexts_37_43 V sysMatrices forContexts_matrixContexts
"""
CLASSES = """import PM.WithoutRed.RenamingClasses
import PM.WithoutRed.FiniteValuesByHand
import PM.WithoutRed.CountableValues
import PM.WithoutRed.FirstOrderImages
import PM.WithoutRed.ClosedClasses
import PM.WithoutRed.Uniform
import PM.WithoutRed.Twofold
open PM PM.WithoutRed QF
-- where classes and relations of individuals may be arguments: F!{x̂(xRy)} as a function of R, and F!(x̂(xRy), z) as one of y and z
example {V : Ty → Type} (F : V (Ty.pred1 (Ty.pred1 .ind))) (y : V .ind) :
    Rep1 (withClasses (sysMatrices (V := V))) fun R : V (Ty.pred2 .ind .ind) => cls (fun x => .app2 R x y) fun θ => .app1 F θ :=
  forClasses_matrices.one (φ := fun e : Env V [Ty.pred2 .ind .ind] => cls (fun x => .app2 e.1 x y) fun θ => .app1 F θ)
    (.cls F (.app2 (.place (.s .z)) (.place .z) (.const y) (.inr rfl)))
example {V : Ty → Type} (R : V (Ty.pred2 .ind .ind)) (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) :
    Rep2 (withClasses (sysMatrices (V := V))) fun y z => cls (fun x => .app2 R x y) fun θ => .app2 F θ z :=
  forClasses_matrices.two (φ := fun e : Env V [.ind, .ind] => cls (fun x => .app2 R x e.1) fun θ => .app2 F θ e.2.1)
    (.two (.cls fun e : Env V [.ind, .ind, .ind] => .app2 R e.1 e.2.1) (.spot (fun e => e.2.1) (.place (.s .z))) (.const F)
      (fun _ e => e ▸ .app2 (.const R) (.place .z) (.place (.s .z)) (.inr rfl)) (fun _ => False.elim) (fun _ => False.elim) fun _ => False.elim)
-- what becomes a theorem on the first two readings, by hand and by the search; and where D is given, ᗡ is
example := fun V => classes_37_712 V (withClasses sysMatrices) forClasses_matrices
example := fun V => classes_37_24 V (withClasses sysOnIndividuals) forClasses_onIndividuals
example : isTheorem% q33_51 ForClasses := classes% q33_51
example {V : Ty → Type} {S : Sys V} (hS : ForClasses S) : QThm S (imp (GivenD V .ind .ind) (GivenConvD V .ind .ind)) :=
  qsyl (EmptyGiven.of_D hS.low) (hS.under convD_individuals)
-- on the first reading also what becomes one with statements about classes as functions of individuals
example := fun V => statements_34_35 V (withClasses sysMatrices) forStatements_matrixClasses
-- ✱38·2 for individuals and each ♀ that meets the condition, with matrices, and with classes and relations as arguments; and for any ♀ on the second reading
example {V : Ty → Type} (hV : Letters (V .ind)) := matrices_38_2 (letteredLow_matrices V hV)
example {V : Ty → Type} (hV : Letters (V .ind)) := matrices_38_2 (letteredLow_classes V hV)
example {V : Ty → Type} := individuals_38_2 (S := withClasses (sysOnIndividuals (V := V))) forIndividuals_onIndividuals.withClasses
-- and for a class x where x ♀ y = c, on both: F!(φ!ẑ, x) as a function of x, F and φ being assigned, is granted with the statements about classes
example {V : Ty → Type} := @classes_38_2_class V (withClasses sysMatrices) forClasses_matrices
example {V : Ty → Type} := @classes_38_2_class V (withClasses sysOnIndividuals) forClasses_onIndividuals
example {V : Ty → Type} (F : V (Ty.pred2 (Ty.pred1 .ind) .ind)) (φ : V (Ty.pred1 .ind)) : Rep1 (withClasses (sysOnIndividuals (V := V))) fun x => .app2 F φ x :=
  forClasses_onIndividuals.one (φ := fun e : Env V [.ind] => .app2 F φ e.1) (.app2 (.const F) (.const φ) (.place .z) (.inr rfl))
-- the statements and matrices alone do not give what the second reading has: ✱34·1 fails in a system that grants them
example := not_34_1_individuals (fun _ => sysMatrices) fun _ => matrixIndividuals_matrices
example := (firstFails% q34_1) (fun _ => withClasses sysMatrices) fun _ => matrixClasses_matrices
example {V : Ty → Type} : ForClasses (withClasses (sysMatrices (V := V))) := forClasses_matrices
-- what fails on both: in the structures with finitely many values, with countably many, with first-order formulas, and in that of ✱38
example := (falls% q33_13 [1] 0) (fun _ => withClasses sysMatrices) fun _ => classesOnly_matrices
example := (falls% q33_13 [1] 0) (fun _ => withClasses sysOnIndividuals) fun _ => classesOnly_onIndividuals
example := not_33_44_classes (fun _ => withClasses sysOnIndividuals) fun _ => classesOnly_onIndividuals
example := not_32_2_classes (fun _ => withClasses sysOnIndividuals) fun _ => classesOnly_onIndividuals
example := not_37_5_classes (fun _ => withClasses sysOnIndividuals) fun _ => individualClasses_onIndividuals
example := not_38_1_classes (fun _ => withClasses sysMatrices) fun _ => individualClasses_matrices
-- and on the first alone
example := (firstFails% q34_21) (fun _ => withClasses sysMatrices) fun _ => matrixClasses_matrices
-- ✱33·13 is a theorem again on the second reading, if x̂{(∃y) . xRy} may be the argument of F! too
example {V : Ty → Type} {S : Sys V} (hS : ForClasses S) (hd : ∀ R : V (Ty.pred2 .ind .ind), Rep1 S (domOf R))
    (h : ∀ F : V (Ty.pred1 (Ty.pred1 .ind)), Rep1 S fun R : V (Ty.pred2 .ind .ind) => cls (domOf R) fun θ => .app1 F θ) :
    ∀ (R : V (Ty.pred2 .ind .ind)) (x : V .ind), QThm S (iff (descCls (𝐃 ʻ pf2 R) fun γ => x ∈ γ) (ex fun y => relHolds x (pf2 R) y)) := back_33_13 hS hd h
example {V : Ty → Type} : ∀ R : V (Ty.pred2 .ind .ind), Rep1 (withClasses (sysOnIndividuals (V := V))) (domOf R) :=
  fun R => QThm.mono (S := sysOnIndividuals) (S' := withClasses sysOnIndividuals) id id (fun _ h => Or.inl h) (fun _ h => Or.inl h) (dom_onIndividuals R)
-- where F!(R!(x̂, y)) is granted as a function of R and y, and no statements about classes are, ✱37·712 and ✱37·713 fail on the first two readings
example {V : Ty → Type} (N : Names V) (F : V (Ty.pred1 (Ty.pred1 .ind))) := rep2_function N (S := sysMatrices) rfl F
example := not_37_712_functions_only (fun _ N => withFunctions N sysMatrices) fun _ N => functionsOnly_matrices N
example := not_37_713_functions_only (fun _ N => withFunctions N sysOnIndividuals) fun _ N => functionsOnly_onIndividuals N
-- and it is this proposition that is a theorem where the statements are granted
example {V : Ty → Type} {S : Sys V} (hS : ForClasses S) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind))) :
    QThm S (iff (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ γ)))) := classes_37_712 V S hS R β κ
"""
NOT_CLASSES = """import PM.WithoutRed.FiniteValuesByHand
import PM.WithoutRed.ClosedClasses
import PM.WithoutRed.Uniform
import PM.WithoutRed.Twofold
open PM PM.WithoutRed QF
-- a law with images is no theorem of the narrower extension by the proof for classes and relations as arguments
example := fun V => classes_37_24 V (withStatements sysMatrices) forClasses_matrices
-- the bound for the first reading has not the second in it, and that for the first two not the third
example := (firstFails% q34_21) (fun _ => withClasses sysOnIndividuals) fun _ => matrixClasses_matrices
example := not_38_1_classes (fun _ => withClasses (sysWithin .presupposed)) fun _ => individualClasses_onIndividuals
-- the refutation for functions as arguments does not reach a system that grants the statements about classes besides
example := not_37_712_functions_only (fun _ N => withFunctions N (withClasses sysMatrices)) fun _ N => functionsOnly_matrices N
-- what is a theorem is not refuted, and what fails is not proved
example := falls% q33_51 [1] 0
example := classes% q33_13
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

def conditions():
    """Lean for the two tables of the program: what a system meets that meets another condition, and what one with nothing granted meets"""
    ways = " | ".join(f"exact h.{way}" for way in ("low", "forIndividuals", "individuals", "statements", "statements.contexts", "grants", "grants.low",
                                                   "grants.individuals", "grants.forIndividuals"))
    implied = "\n".join(f"example (h : {a} S) : {b} S := by first | {ways}" for a, meets in relations_map.MEETS.items() for b in meets)
    return f"""import PM.WithoutRed.ClosedClasses
import PM.WithoutRed.RenamingMatrices
import PM.WithoutRed.Tagged
open PM PM.WithoutRed
variable {{V : Ty → Type}} {{S : Sys V}}
{implied}
example (hc : S.compr = false) (hr : S.red = false) : {" ∧ ".join(f"{name} S" for name in sorted(relations_map.BARE))} := by
  have no {{P : Prop}} (h : S.compr = true) : P := by rw [hc] at h; cases h
  repeat' constructor
  all_goals first | exact hr | exact fun h => no h
example (hc : S.compr = false) : ¬ UpToTwo S := fun h => Bool.noConfusion (hc.symm.trans h.low.compr)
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
        rows = [json.loads(line) for line in lines[:-1]]
        relations_map.check_granted(rows, relations_map.PAGE.read_text(encoding="utf-8"))
        self.assertEqual(rows, want)

    def test_granted(self):
        """a label is refused if its theorem asks more of a system, or limits it more, than the second part of the page says for its column"""
        page = relations_map.PAGE.read_text(encoding="utf-8")
        data = {r["name"]: r for r in json.loads((DATA / "reducibility_map_relations.json").read_text(encoding="utf-8"))}

        def check(name, text=page, **asks):
            row = {"name": name, **{k: v for k, v in copy.deepcopy(data[name]).items() if k in asks}, "asks": asks}
            relations_map.check_granted([row], text)

        check("q34_1", P1="MatrixIndividuals", P2="ForIndividuals", C1="MatrixClasses", C2="ForIndividuals", P3="Presupposes .individuals")
        check("q38_2", P1="LetteredLow", C1="LetteredLow", P2="ForIndividuals", K="FirstOrderOnly .second")
        check("q33_51", C1="ForClasses", C2="ForClasses")
        check("q33_13", P1="MatricesOnly", C1="ClassesOnly", C2="ClassesOnly")
        check("q34_351", P1="MatrixPairs")
        check("q37_71", P1="IndividualsOnly .first", P3="IndividualsOnly .second")
        check("q38_3", P1="FirstOrderOnly .first", P3="Lettered", K="UpToTwo")
        less = page.replace("| 2, with classes | 10 and 11 |", "| 2, with classes | 11 |")  # the table as it stood once
        fewer = page.replace("18 (x); ✱34·351·361", "18 (x); ✱34·361")  # one left out of a list
        self.assertTrue(page not in (less, fewer))
        for text, name, asks in (
                (less, "q34_1", {"C2": "ForIndividuals"}),
                (fewer, "q34_351", {"P1": "MatrixPairs"}),
                (page, "q34_1", {"P2": "Presupposes .individuals"}),  # a proof that asks for more than the column's reading grants
                (page, "q34_1", {"C1": "ClassesOnly .first"}),  # a condition that the page does not name
                (page, "q37_71", {"P1": "FirstOrderOnly .first"}),  # one of the five for which the table names another
                (page, "q34_35", {"P1": "MatrixPairs"}),  # not one of the ten
                (page, "q33_13", {"P1": "LetteredLow"}),
                (page, "q33_13", {"C1": "MatrixClasses", "C2": "ClassesOnly"}),  # it fails on both, and this bound has not the second in it
                (page, "q38_3", {"P3": "Presupposes .presupposed"}),  # its mark says (l)
                (page, "q34_1", {})):
            with self.subTest(name=name, asks=asks), self.assertRaises(SystemExit):
                row = {"name": name, **copy.deepcopy(data[name]), "asks": asks} if not asks else None
                relations_map.check_granted([row], text) if row else check(name, text, **asks)
        # a condition that no theorem asks for, though it is as strong
        found = {("P2", "S", "ForIndividuals"): {"✱34·1"}}
        more = page.replace("| 2, first-order for individuals | 10 |", "| 2, first-order for individuals | 12 |")
        self.assertNotIn(("P2", "S", "ForIndividuals"), relations_map.unused(relations_map.bounds(page), found))
        self.assertIn(("P2", "S", "Presupposes .individuals"), relations_map.unused(relations_map.bounds(more), found))

    def test_wrong_tables(self):
        """the page is refused, without Lean, if its table of the conditions does not say for each label which condition is meant, if a list in it has another
        proposition than those with the label, and if a sentence gives an item by the wrong number"""
        page = relations_map.PAGE.read_text(encoding="utf-8")
        rows = json.loads((DATA / "reducibility_map_relations.json").read_text(encoding="utf-8"))
        self.assertEqual(relations_map.page(page, rows), page)
        first, second = "| 1, matrices | 9; ✱38·2: 14 | 17 (f); 18 (x); ✱34·", "| 2, first-order for individuals | 10 | 17 (f); 22 (e); "
        for old, new, why in (
                (first, first + "302·", "not for the propositions it names"),  # a theorem on the first reading
                ("| 23; ✱38·3: 27 |", "| 23; ✱38·3·999: 27 |", "not for the propositions it names"),  # PM has no ✱38·999
                ("| 23; ✱38·3: 27 |", "| 23; ✱38·3: 27; ✱38·3: 23 |", "has 2 entries"),
                ("| 23; ✱38·3: 27 |", "| 23; ✱38·3: 23 and 27 |", "another form"),
                (second + "✱37·71·711·712·713: 20 (e) |", second + "20 (e) |", "has 2 entries"),
                (second, second + "22 (x); ", "not for the propositions it names"),  # no label there has the mark (x)
                ("or one of 17 to 26 and 28, which", "or one of 17 to 27 and 28, which", "nothing granted"),  # 27 asks for matrices
                ("or one of 17 to 26 and 28, which", "or one of 9 to 28 and 1, which", "nothing granted"),
                ("what item 13 names, and for what 16 names", "what item 16 names, and for what 13 names", "does not say"),
                ("are its items 5, 6 and 7", "are its items 6, 5 and 7", "does not say")):
            with self.subTest(new=new), self.assertRaisesRegex(SystemExit, why):
                self.assertEqual(page.count(old), 1)
                relations_map.page(page.replace(old, new), rows)

    def test_words_and_definitions(self):
        """the page is refused if the words of an item, or a definition in Lean that it names, are not those which a reader last compared"""
        page, defs = relations_map.PAGE.read_text(encoding="utf-8"), relations_map.definitions()
        relations_map.check_compared(page, defs)
        old = "- **17. `MatricesOnly`** (`Entries.lean`). With a function among"
        self.assertEqual(page.count(old), 1)
        with self.assertRaisesRegex(SystemExit, "17 MatricesOnly$"):
            relations_map.check_compared(page.replace(old, old.replace("a function", "an individual")), defs)
        # a definition that an item names, and one that such a definition uses
        for name, old, new, items in (("MatrixPairs", "Written2 false", "Written2 true", "19 MatrixPairs"), ("brings", "brings a τ || brings b τ", "brings a τ", "3 Formulas written out")):
            self.assertIn(old, defs[name])
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, items):
                relations_map.check_compared(page, {**defs, name: defs[name].replace(old, new)})

    def test_conditions(self):
        """which conditions a system meets with another, and with nothing granted, as the program has it"""
        code, out = lean(conditions())
        self.assertEqual(code, 0, out)

    def test_each_condition_once(self):
        """the page is refused if it names a condition twice, or in its first part, or refers to an item that it has not"""
        page = relations_map.PAGE.read_text(encoding="utf-8")
        self.assertEqual(relations_map.items(page)[9], "Low false")
        for old, new in (("- **10. `ForIndividuals`**", "- **10. `ForClasses`**"), ("- **10. `ForIndividuals`**", "- **9. `ForIndividuals`**"),
                         ("## An example\n", "## An example\n\nThis asks for `Low false`.\n"), ("(item 30)", "(item 77)"),
                         ("| 3, presupposed | 12;", "| 3, presupposed | the restricted matrices;")):
            with self.subTest(new=new), self.assertRaises(SystemExit):
                self.assertEqual(page.count(old), 1)
                relations_map.bounds(page.replace(old, new))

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

    def test_extensions(self):
        """what becomes of the labels if statements about classes are granted as functions of individuals, in two extensions"""
        code, out = lean(EXTENDED)
        self.assertEqual(code, 0, out)
        code, out = lean(NOT_EXTENDED)
        self.assertNotEqual(code, 0)
        self.assertEqual(out.count(": error"), 3, out)

    def test_classes(self):
        """what the page says of the first two readings if classes and relations of individuals may be arguments, and if functions may and classes not"""
        code, out = lean(CLASSES)
        self.assertEqual(code, 0, out)
        code, out = lean(NOT_CLASSES)
        self.assertNotEqual(code, 0)
        self.assertEqual(out.count(": error"), 6, out)

    def test_counts_with_classes(self):
        """39 of what fails on the first reading and 21 of what fails on the second are theorems if classes and relations may be arguments"""
        rows = json.loads((DATA / "reducibility_map_relations.json").read_text(encoding="utf-8"))
        became = {k: [r["name"] for r in rows if r[k]["v"] == "N" and r[c]["v"] == "S"] for k, c in (("P1", "C1"), ("P2", "C2"))}
        self.assertEqual({k: len(names) for k, names in became.items()}, {"P1": 39, "P2": 21})
        self.assertLess(set(became["P2"]), set(became["P1"]))
        self.assertEqual({k: sum(r[k]["v"] == "N" for r in rows) for k in ("P1", "C1", "P2", "C2", "P3")}, {"P1": 336, "C1": 297, "P2": 251, "C2": 230, "P3": 14})

    def test_changes_in_the_extensions(self):
        """the data name just the labels N that become S: 18 on the first reading, seven in the narrower extension, and four on the third"""
        rows = json.loads((DATA / "reducibility_map_relations.json").read_text(encoding="utf-8"))
        found = {(key, how): [r["name"] for r in rows if r.get("with", {}).get(key) == how] for key in ("P1", "P2", "P3") for how in ("contexts", "statements")}
        self.assertEqual(found, {
            ("P1", "contexts"): ["q37_12", "q37_262", "q37_263", "q37_43", "q37_431", "q37_44", "q37_441"],
            ("P1", "statements"): ["q34_35", "q34_351", "q34_361", "q34_73", "q34_84", "q34_841", "q35_48", "q35_481", "q37_321", "q37_322", "q37_323"],
            ("P2", "contexts"): [], ("P2", "statements"): [],
            ("P3", "contexts"): ["q37_71", "q37_711", "q37_712", "q37_713"], ("P3", "statements"): []})
        self.assertTrue(all(r[key]["v"] == "N" for r in rows for key in r.get("with", {})))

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

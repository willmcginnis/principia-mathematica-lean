"""docs/REDUCIBILITY_MAP_40_TO_81.md and data/reducibility_map_40_to_81.json: Lean finds the committed verdicts again, each a theorem on
the library's own statement, and the page has their figures and lists. Refused are a theorem that speaks of another proposition than its name
says; a refutation with a premiss of its own; a converse of another proposition; a converse with a condition that is not written down; and a page
with another number."""
import importlib.util
import os
import pathlib
import re
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run

SCRIPT = os.path.join(ROOT, "scripts", "reducibility_map", "map_40_to_81.py")
LEAN = os.path.join(ROOT, "scripts", "reducibility_map", "Map40to81.lean")


sys.path.insert(0, os.path.dirname(SCRIPT))  # for `lowest_types_count`


def load():
    spec = importlib.util.spec_from_file_location("map_40_to_81", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class Map40To81(unittest.TestCase):
    def test_check(self):
        code, out = run([sys.executable, SCRIPT, "--check"])
        self.assertEqual(code, 0, out)

    def test_page_with_another_number(self):
        module = load()
        rows = module.json.loads(module.DATA.read_text(encoding="utf-8"))
        text = module.PAGE.read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as tmp:
            module.PAGE = pathlib.Path(tmp) / "page.md"
            for a, b in (("397 are not**", "396 are not**"), ("467 of the 743", "466 of the 743"), ("·931", "·932"), ("211 of the 247", "234 of the 247"), ("the same 743", "the same 744"), ("the same 397", "the same 398"), ("the 28 are theorems.", "the 29 are theorems."),
                         ("of the 152", "of the 153"), ("the 36 give", "the 37 give"), ("All the 397", "All the 398"), ("·21·22 only", "·21 only"), ("The 28 also hold", "The 36 also hold"), ("one of the 28", "one of the 36"),
                         ("Similar classes: the 28", "Similar classes: the 36"), ("the 28 are `the28_given`", "the 36 are `the28_given`"),
                         ("so the 397 are", "so the 394 are"), ("✱72·93·931, ✱73·25·28 and", "✱72·93·931 and"), ("but for six", "but for five")):
                found = list(re.finditer(r"\s+".join(map(re.escape, a.split())), text))  # the page breaks its lines anywhere
                self.assertTrue(found, a)
                module.PAGE.write_text(text[:found[-1].start()] + b + text[found[-1].end():], encoding="utf-8")
                with self.assertRaises(SystemExit):
                    module.check_page(rows)

    def test_condition_of_a_converse(self):
        """A converse that supposes besides that R holds of one pair alone is not counted as outright, and is refused if nothing says that a class of one individual is enough."""
        module = load()
        plain = {"by": "gives_71_16", "gives": "IdGiven"}
        self.assertEqual(module.gives_identity({"name": "q71_16", "back": [plain]}), "outright")
        self.assertEqual(module.gives_identity({"name": "q71_16", "back": [{**plain, "if": ["SqOf"]}, {"by": "gives_unit_71_16", "gives": "UnitIdentity"}]}), "if")
        with self.assertRaises(SystemExit):
            module.gives_identity({"name": "q71_16", "back": [{**plain, "if": ["SqOf"]}]})

    def test_planted(self):
        """`pred_40_12` is on ✱40·12 and not on ✱40·14; `fails_40_13` is on ✱40·13 and not on ✱40·141. A refutation of the theorem ✱40·12 from a false premiss
        before the family of systems is refused, and so is one from any premiss on the family. `needs_51_15` is a converse of ✱51·15 and not of ✱51·16, `gives_71_16`
        supposes something besides, and a converse with a premiss of its own is refused.
        Refused too are a letter that stands for nothing (`no : Empty`) and an individual that does not occur. So are a premiss that stands
        beside a letter in one binder, and a conclusion, or a bound, in a system with reducibility. A letter
        for a formula in x is allowed (`gives_62_44`, with its condition written down), but not one with a premiss in its values or in its arguments. A denial is written down as one; and a theorem named
        `some_SqOf` that says nothing does not count."""
        source = pathlib.Path(LEAN).read_text(encoding="utf-8")
        source = source[:source.index("#eval show CommandElabM Unit")] + """
open PM.WithoutRed PM.WithoutRed.Letters
theorem planted1 (no : False) : pmFailsIndividuals% q40_12 := no.elim
theorem planted2 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (h : QThm S (Identity V)) : QThm S (.imp (.all fun κ => .all fun α => pmForm% q40_13 S κ α) (Identity V)) :=
  QThm.mp h (QL.t2_02 _ _)
theorem planted3 {V : Ty → Type} {S : Sys V} (no : Empty) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (α : V (Ty.pred1 .ind)) : QThm S (pmForm% q40_13 S κ α) := no.elim
theorem planted4 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (no : Empty) : QThm S (.imp (.all fun κ => .all fun α => pmForm% q40_13 S κ α) (Identity V)) := no.elim
theorem planted5 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (a : V .ind) : QThm S (.imp (.all fun κ => .all fun α => pmForm% q40_13 S κ α) (Identity V)) := sorry
theorem planted6 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) : QThm S (.imp (.all fun κ => .all fun α => pmForm% q40_13 S κ α) (.neg (Identity V))) := sorry
theorem planted7 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (b : V .ind) (r : {R : V (Ty.pred2 .ind .ind) // QThm S (SqOf R b)}) : QThm S (.imp (pmForm% q71_16 S r.val) (IdGiven b)) :=
  FollowsFrom.done (.imp_i fun _ _ h => .mp (.mp (.of (gives_71_16 hS r.val b)) h) (.of r.property))
theorem planted8 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (κ : V (Ty.pred1 (Ty.pred1 .ind))) (α : V (Ty.pred1 .ind)) : QThm (Sys.full S.style) (pmForm% q40_13 S κ α) := PM.q40_13 ..
theorem planted9 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) : QThm (Sys.full S.style) (.imp (.all fun κ => .all fun α => pmForm% q40_13 S κ α) (Identity V)) := sorry
theorem planted10 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed (Sys.full S.style)) : QThm S (.imp (.all fun κ => .all fun α => pmForm% q40_13 S κ α) (Identity V)) := sorry
theorem planted11 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (ψ : V .ind → {p : QF V // QThm S p}) : QThm S (.imp (.all fun κ => .all fun α => pmForm% q40_13 S κ α) (.imp (.all fun x => (ψ x).val) (Identity V))) := sorry
theorem planted12 {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (ψ : (x : V .ind) → QThm S (Identity V) → QF V) : QThm S (.imp (.all fun κ => .all fun α => pmForm% q40_13 S κ α) (.imp (.all fun x => ψ x sorry) (Identity V))) := sorry
theorem PM.WithoutRed.some_SqOf {V : Ty → Type} {S : Sys V} (b : V .ind) (h : QThm S (QF.ex fun R => SqOf R b)) : QThm S (QF.ex fun R => SqOf R b) := h
run_cmd liftTermElabM do
  let a ← Map40to81.holds ``PM.WithoutRed.pred_40_12 ``PM.q40_12 false
  let b ← Map40to81.holds ``PM.WithoutRed.pred_40_12 ``PM.q40_14 false
  let c ← Map40to81.fails ``PM.WithoutRed.fails_40_13 ``PM.q40_13
  let d ← Map40to81.fails ``PM.WithoutRed.fails_40_13 ``PM.q40_141
  let e ← Map40to81.fails ``planted1 ``PM.q40_12
  logInfo m!"found {a.ok} {b.ok} {c.ok} {d.ok} {e.ok}"
  let a ← Map40to81.gives ``PM.WithoutRed.needs_51_15 ``PM.q51_15
  let b ← Map40to81.gives ``PM.WithoutRed.needs_51_15 ``PM.q51_16
  let c ← Map40to81.gives ``PM.WithoutRed.gives_71_16 ``PM.q71_16
  let d ← Map40to81.gives ``planted2 ``PM.q40_13
  logInfo m!"converses {a.ok} {a.given} {b.ok} {c.ok} {c.given} {d.ok}"
  let a ← Map40to81.holds ``planted3 ``PM.q40_13 false
  let b ← Map40to81.gives ``planted4 ``PM.q40_13
  let c ← Map40to81.gives ``planted5 ``PM.q40_13
  let d ← Map40to81.gives ``planted6 ``PM.q40_13
  logInfo m!"hidden {a.ok} {b.ok} {c.ok} {d.ok} {d.what}"
  let a ← Map40to81.gives ``planted7 ``PM.q71_16
  let b ← Map40to81.holds ``planted8 ``PM.q40_13 false
  let c ← Map40to81.gives ``planted9 ``PM.q40_13
  let d ← Map40to81.gives ``planted10 ``PM.q40_13
  logInfo m!"another system {a.ok} {b.ok} {c.ok} {d.ok}"
  let a ← Map40to81.gives ``PM.WithoutRed.gives_62_44 ``PM.q62_44
  let b ← Map40to81.gives ``PM.WithoutRed.gives_72_26 ``PM.q72_26
  let c ← Map40to81.gives ``planted11 ``PM.q40_13
  let d ← Map40to81.gives ``planted12 ``PM.q40_13
  logInfo m!"formula {a.ok} {a.given.length} {b.ok} {b.given.length} {c.ok} {d.ok}"
  logInfo m!"some letter {← Map40to81.someLetter "Wholly"} {← Map40to81.someLetter "SqOf"}"
"""
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp) / "T.lean"
            path.write_text(source, encoding="utf-8")
            code, out = run(["lake", "env", "lean", str(path)])
        self.assertEqual(code, 0, out)
        self.assertIn("found true false true false false", out)
        self.assertIn("converses true [] false true [(SqOf, false)] false", out)
        self.assertIn("hidden false false false true not Identity", out)
        self.assertIn("another system false false false false", out)
        self.assertIn("formula true 1 true 1 false false", out)
        self.assertIn("some letter true false", out)


if __name__ == "__main__":
    unittest.main()

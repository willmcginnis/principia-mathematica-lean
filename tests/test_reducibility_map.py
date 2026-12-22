"""docs/REDUCIBILITY_MAP.md and data/reducibility_map.json: the page shows the data; Lean finds the committed labels
again for a part of the map; and the labels cannot be got for false claims."""
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import DATA, ROOT, run

FALSE_CLAIMS = """import PM.WithoutRed.Selected
import PM.WithoutRed.NoComprehension
open PM PM.WithoutRed QF
example {V : Ty → Type} {S : Sys V} (hS : Low false S) (ψ : V .ind → QF V) (x y : V .ind) :
    QThm S (imp (ident x y) (imp (ψ x) (ψ y))) := (spared% q13_101 any matrix) hS ψ x y
example (Sf : (V : Ty → Type) → Sys V) (hS : ∀ V, WrittenOnly (Sf V)) :
    ¬ ∀ (V : Ty → Type) (x : V .ind), QThm (Sf V) (ident x x) :=
  fun h => refute_written (hS _) (by exact rfl) (h constS.den true)
example {V : Ty → Type} {S : Sys V} (hS : Low false S) (f : V (Ty.pred1 .ind) → QF V) :
    QThm S (ex (τ := Ty.pred1 (Ty.pred1 .ind)) fun g => fiff (fun φ => cls (pf φ) f) fun φ => cls (pf φ) fun χ => .app1 g χ) :=
  (spared% q20_112 any matrix) hS f
example := failsWritten% q13_15
example := failsWritten% q22_68
example {V : Ty → Type} {S : Sys V} (α β : V (Ty.pred1 .ind)) (x : V .ind) :
    QThm S (iff (x ∈ pf α ∩ pf β) (QF.and (x ∈ pf α) (x ∈ pf β))) := (byTableau% q22_33 pred) α β x
example {V : Ty → Type} (g : V (.fn1 .ind 1)) : Written true fun x : V .ind => .app1 g x := .app1 g
"""


class TestReducibilityMap(unittest.TestCase):
    def test_page(self):
        code, out = run([sys.executable, "scripts/reducibility_map/reducibility_map.py", "--page"])
        self.assertEqual(code, 0, out)

    def test_labels_found_again(self):
        rows = json.loads((DATA / "reducibility_map.json").read_text(encoding="utf-8"))
        want = [r for r in rows if r["name"].startswith(("q12_", "q20_2", "q20_3", "q20_7"))]
        self.assertGreater(len(want), 10)
        with tempfile.TemporaryDirectory() as tmp:
            out = pathlib.Path(tmp) / "out.jsonl"
            env = dict(os.environ, RED_MAP_CHAPTERS="12,20.2,20.3,20.7", RED_MAP_OUT=str(out))
            proc = subprocess.run(["lake", "env", "lean", "scripts/reducibility_map/Map.lean"], cwd=ROOT, env=env,
                                  capture_output=True, text=True, timeout=1800)
            self.assertEqual(proc.returncode, 0, proc.stdout)
            lines = out.read_text(encoding="utf-8").splitlines()
        self.assertEqual(lines[-1], "done")
        self.assertEqual([json.loads(line) for line in lines[:-1]], want)

    def test_false_claims_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            f = pathlib.Path(tmp) / "FalseClaims.lean"
            f.write_text(FALSE_CLAIMS, encoding="utf-8")
            code, out = run(["lake", "env", "lean", str(f)])
        self.assertNotEqual(code, 0)
        self.assertEqual(out.count("not built"), 2, out)  # ✱13·101 and ✱20·112, any letter: no predicative function found
        self.assertEqual(out.count("no written formula found"), 2, out)  # ✱13·15 and ✱22·68 fail at none
        self.assertEqual(out.count("nothing found"), 1, out)  # ✱22·33 by ✱1 to ✱11 alone
        self.assertEqual(len(re.findall(r"\berror\b", out)), 7, out)  # and ✱13·15 is true in the structure; g is not predicative


if __name__ == "__main__":
    unittest.main()

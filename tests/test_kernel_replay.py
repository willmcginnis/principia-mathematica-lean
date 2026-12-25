"""A declaration that Lean's kernel did not check is found, by name (scripts/kernel_replay.py,
docs/VERIFICATION.md, "The kernel replay").

In a small library of the test's own (tests/run_all.sh runs the script on the repository's):
- the untouched library passes;
- a theorem stating `False`, with a wrong proof, under the option that skips the kernel: the build succeeds, and the
  replay fails and names it;
- the same option set for a whole library in lakefile.toml, and a wrong equation: no Lean file has the option's name, so
  tests/forbidden_keywords.sh passes, and the replay fails and names the theorem;
- a file under PM/ that nothing imports, which `lake build` therefore does not build: the replay fails and names
  the module, also when a compiled copy of it is there; and so for a library that `lake build` leaves out;
- a compiled module whose source file is gone, which the kernel would reject: its files are deleted, and no others,
  it is named, and the replay passes.
And, in the repository, no line of a Lean file outside the built modules, which neither this script nor the list of
statements reads, begins with a theorem's declaration, except in the two files that need one of their own to work.
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, small_library
from test_regeneration import tracked

sys.path.insert(0, str(ROOT / "scripts"))
import kernel_replay

LIBRARY = {"PM.lean": "import PM.Trap\n", "PM/Trap.lean": "theorem PM.trap : True := trivial\n",
           "Checks/Canon.lean": "import PM\ntheorem PM.canon : True := trivial\n"}
UNCHECKED = """import Lean
set_option debug.skipKernelTC true in
theorem PM.planted_source : False := by run_tac Lean.Elab.Tactic.closeMainGoal `planted (Lean.mkConst ``True.intro)
"""
UNCHECKED_BY_LAKEFILE = """import Lean
theorem PM.planted_equation : 2 + 2 = 5 := by run_tac Lean.Elab.Tactic.closeMainGoal `planted (Lean.mkConst ``True.intro)
"""


class TestKernelReplay(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        small_library(self.root, LIBRARY)
        for f in ("scripts/kernel_replay.py", "tests/forbidden_keywords.sh"):
            (self.root / f).parent.mkdir()
            shutil.copy(ROOT / f, self.root / f)
        self.build()

    def sh(self, *cmd):
        p = subprocess.run(cmd, cwd=self.root, capture_output=True, text=True, timeout=3600)
        return p.returncode, p.stdout + p.stderr

    def build(self):
        code, out = self.sh("lake", "build")
        self.assertEqual(code, 0, out[-3000:])

    def replay(self, *modules):
        return self.sh(sys.executable, "scripts/kernel_replay.py", *modules)

    def test_planted_faults(self):
        code, out = self.replay()
        self.assertEqual(code, 0, out)
        self.assertIn("3 modules, their declarations accepted again", out)

        trap = self.root / "PM/Trap.lean"
        trap.write_text(UNCHECKED, encoding="utf-8")
        self.build()
        code, out = self.replay()
        self.assertEqual(code, 1, out)
        self.assertIn("found a problem in PM.Trap", out)
        self.assertIn("PM.planted_source", out)
        self.assertEqual(self.sh("bash", "tests/forbidden_keywords.sh", ".")[0], 1)

        with open(self.root / "lakefile.toml", "a", encoding="utf-8") as f:
            f.write("leanOptions.debug.skipKernelTC = true\n")  # of Checks, the last library
        trap.write_text(LIBRARY["PM/Trap.lean"], encoding="utf-8")
        (self.root / "Checks/Canon.lean").write_text(UNCHECKED_BY_LAKEFILE, encoding="utf-8")
        self.build()
        self.assertEqual(self.sh("bash", "tests/forbidden_keywords.sh", "."), (0, "none\n"))
        code, out = self.replay()
        self.assertEqual(code, 1, out)
        self.assertIn("found a problem in Checks.Canon", out)
        self.assertIn("PM.planted_equation", out)

    def compile(self, module, text):
        """Write a module's source file and compile it where `lake build` puts its outputs, though nothing imports it."""
        source = self.root / (module.replace(".", "/") + ".lean")
        for top in ("lib/lean", "ir"):
            (self.root / ".lake/build" / top / module.replace(".", "/")).parent.mkdir(parents=True, exist_ok=True)
        source.parent.mkdir(exist_ok=True)
        source.write_text(text, encoding="utf-8")
        out = ".lake/build/{}/" + module.replace(".", "/")
        code, said = self.sh("lake", "env", "lean", "-o", out.format("lib/lean") + ".olean", "-i",
                             out.format("lib/lean") + ".ilean", "-c", out.format("ir") + ".c", str(source))
        self.assertEqual(code, 0, said)
        return source

    def outputs(self):
        return {str(f.relative_to(self.root)) for f in (self.root / ".lake/build").rglob("*") if f.is_file()}

    def test_module_not_built(self):
        alone = "theorem PM.alone : True := trivial\n"
        (self.root / "PM/Trap").mkdir()
        (self.root / "PM/Trap/Alone.lean").write_text(alone, encoding="utf-8")
        self.build()
        for compiled in (False, True):
            with self.subTest(compiled=compiled):
                if compiled:  # as a cache can bring it back
                    self.compile("PM.Trap.Alone", alone)
                code, out = self.replay("PM.Trap")
                self.assertEqual(code, 1, out)
                self.assertIn("not built by `lake build`", out)
                self.assertTrue(out.endswith("imports them: PM.Trap.Alone\n"), out)

    def test_library_not_built(self):
        with open(self.root / "lakefile.toml", "a", encoding="utf-8") as f:
            f.write('\n[[lean_lib]]\nname = "Extra"\n')
        self.compile("Extra", "theorem PM.extra : True := trivial\n")
        code, out = self.replay("Extra")  # it is not among the default targets
        self.assertEqual(code, 1, out)
        self.assertIn("not built by `lake build`", out)
        (self.root / "Extra.lean").unlink()
        code, out = self.replay()
        self.assertEqual(code, 1, out)
        self.assertIn("no source file for Extra", out)

    def test_output_without_source(self):
        before = self.outputs()
        source = self.compile("PM.Trap.Gone", UNCHECKED)
        self.assertEqual(len(self.outputs() - before), 3)
        source.unlink()
        code, out = self.replay("PM.Trap")
        self.assertEqual(code, 0, out)
        self.assertIn("PM.Trap.Gone has no source file: its 3 files in .lake/build deleted", out)
        self.assertEqual(self.outputs(), before)

    def test_nothing_to_replay_is_a_failure(self):
        code, out = self.replay("PM.NoSuchModule")
        self.assertEqual(code, 1, out)
        self.assertIn("nothing to replay", out)


class TestTheoremsNotReplayed(unittest.TestCase):
    def test_theorems_outside_the_built_modules(self):
        built = {str(kernel_replay.source(m).relative_to(ROOT)) for m in kernel_replay.reached(kernel_replay.roots(built=True))}
        states = re.compile(r"^\s*(@\[.*\]\s*)?((private|protected|noncomputable|scoped|local)\s+)*(theorem|lemma)\s", re.M)
        self.assertIn("PM/Star24.lean", built)
        self.assertEqual({f for f in tracked() if f.endswith(".lean") and f not in built
                          and states.search(re.sub(r"/-.*?-/", "", (ROOT / f).read_text(encoding="utf-8"), flags=re.S))},
                         {"RedCheck.lean", "scripts/mutation/StatementMutation.lean",
                          # scripts/second_statement.py --check builds these two and asks which axioms they use
                          "Checks/SecondStatement/ByHand.lean", "Checks/SecondStatement/Compare.lean"},
                         "a theorem in a file that `lake build` does not build (CONTRIBUTING.md)")


if __name__ == "__main__":
    unittest.main()

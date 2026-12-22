"""What scripts/release_check.sh and tests/run_all.sh say when a step fails or is left out.

`scripts/release_check.sh` must exit 0 and end with "all release checks passed" only when every check ran and
passed. Each script is copied into a scratch directory and run there with stand-ins for `lake`, `python3`
and the scripts it calls, so no Lean and no checker runs: only the control flow is tested. Each stand-in
writes down how it was called, and the calls named in FAIL fail.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

# Every line a step of the two scripts looks for in Lean's output, whatever the file.
LEAN_SAYS = """signature disagrees with their proof: 0 of them
flagged as using reducibility without asking: true
no parameter S : Sys: 0 of them
failing in Sys.full of some style: 0 of them
disagreements: 0"
ledgers: 1 rows checked against their proofs; 0 propositions used but not listed; 0 citations not used by the proof
ledgers: 0 claimed uses not used by the proof
✱9 ledger: 1 rows checked against their proofs; 0 propositions used but not listed
✱9 ledger: 0 claimed uses not used by the proof
"kind": "simul", "reading": "C"
comprehension in the closure: 0
binder shapes outside the expected set: 0
ramified subject: all checks passed
152 declarations at their types read, 0 not read
counterparts: 54 checked by Lean
Mathlib counterparts: 14 checked by Lean against Mathlib 0df444a
"""
STAND_IN = """#!/bin/bash
echo "$(basename "$0") $*" >> "$CALLS"
case "$(basename "$0") $*" in
  "lake env lean "*) cat "$LEAN_SAYS" ;;
  "python3 -m unittest "*) echo "$UNITTEST_SAYS" ;;
esac
[ -z "${FAIL:-}" ] || case "$(basename "$0") $*" in *"$FAIL"*) exit "${FAIL_CODE:-1}" ;; esac
"""
SETTINGS = {"PM_MM_METAMATH": "/x/metamath", "PM_MM_CHECKMM": "/x/checkmm", "PM_MM_MMVERIFY": "/x/mmverify.py",
            "COUNTERPART_SOURCES": "/x/src"}
CLAUSE_SEARCH = "lake env lean ClauseSearch.lean"
EXTERNAL = "python3 scripts/external_checkers.py --nanoda-upstream require"
STANDING = "python3 -m unittest"
SOURCES = "--verify-counterparts"


class Scripts(unittest.TestCase):
    def run_script(self, script, **env):
        """(exit code, last line, output, calls) of the script run with stand-ins, with these settings only."""
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            for sub in ("scripts", "tests", "bin", "Checks/MathlibCounterparts"):
                (d / sub).mkdir(parents=True)
            for f in ("scripts/release_check.sh", "tests/run_all.sh"):
                shutil.copy(ROOT / f, d / f)
            for f in ("bin/lake", "bin/python3", "tests/forbidden_keywords.sh", "tests/ledger_negative.sh",
                      "tests/ramified_subject_negative.sh"):
                (d / f).write_text(STAND_IN, encoding="utf-8")
                (d / f).chmod(0o755)
            (d / "lean_says").write_text(LEAN_SAYS, encoding="utf-8")
            (d / "calls").touch()
            base = {k: v for k, v in os.environ.items()
                    if not k.startswith(("PM_MM_", "SKIP_")) and k not in ("COUNTERPART_SOURCES", "FAIL")}
            base.update(PATH=f"{d / 'bin'}:{os.environ['PATH']}", CALLS=str(d / "calls"), TMPDIR=str(d),
                        LEAN_SAYS=str(d / "lean_says"), UNITTEST_SAYS="OK")
            r = subprocess.run(["bash", str(d / script)], env={**base, **env}, capture_output=True, text=True,
                               encoding="utf-8")
            out = r.stdout + r.stderr
            return r.returncode, out.strip().splitlines()[-1], out, (d / "calls").read_text(encoding="utf-8")

    def release(self, **env):
        return self.run_script("scripts/release_check.sh", **env)

    def incomplete(self, result, *named):
        """The run passed but left something out: it says so, names each, and does not exit 0."""
        code, last, out, _ = result
        self.assertEqual(code, 3, out)
        self.assertTrue(last.startswith("not a complete release check"), out)
        for what in named:
            self.assertIn(what, last)
        self.assertNotIn("all release checks passed", out)

    def test_complete_run(self):
        code, last, out, calls = self.release(**SETTINGS)
        self.assertEqual((code, last), (0, "all release checks passed"), out)
        for step in (CLAUSE_SEARCH, STANDING, EXTERNAL, "mutate.py --full", SOURCES):
            self.assertIn(step, calls)
        self.assertEqual(calls.count("external_checkers.py"), 2)   # the pin, and the step, once

    def test_zero_means_not_skipped(self):
        code, last, out, calls = self.release(**SETTINGS, SKIP_STANDING="0", SKIP_SLOW="0", SKIP_EXTERNAL="0")
        self.assertEqual((code, last), (0, "all release checks passed"), out)
        self.assertIn(CLAUSE_SEARCH, calls)

    def test_skip_slow_does_not_reach_the_standing_checks(self):
        code, _, out, calls = self.release(**SETTINGS, SKIP_SLOW="1")
        self.assertEqual(code, 0, out)
        self.assertIn(CLAUSE_SEARCH, calls)

    def test_partial_run_is_not_a_pass(self):
        result = self.release(**SETTINGS, SKIP_STANDING="1")
        self.incomplete(result, "tests/run_all.sh (SKIP_STANDING)")
        self.assertNotIn(STANDING, result[3])
        self.assertIn(SOURCES, result[3])
        result = self.release(SKIP_STANDING="1")
        self.incomplete(result, "tests/run_all.sh (SKIP_STANDING)", "COUNTERPART_SOURCES is not set")
        self.assertNotIn(SOURCES, result[3])

    def test_a_missing_setting_stops_it(self):
        for name in SETTINGS:
            with self.subTest(missing=name):
                code, last, out, calls = self.release(**{**SETTINGS, name: ""})
                self.assertEqual((code, calls), (1, ""), out)
                self.assertIn(f"not set: {name} ", last)

    def test_the_documented_run_has_the_settings_and_the_pins(self):
        doc = (ROOT / "docs" / "VERIFICATION.md").read_text(encoding="utf-8")
        block = next(b for b in doc.split("```")[1::2] if b.rstrip().endswith("\nscripts/release_check.sh"))
        for name in SETTINGS:
            self.assertIn(f' {name}="$D/', block)
        pins = json.loads((ROOT / "data" / "naming" / "counterparts.json").read_text(encoding="utf-8"))["repositories"]
        for name, r in pins.items():
            self.assertTrue(r["url"].endswith(f"/{name}"))
            self.assertIn(f"{r['url'].removeprefix('https://github.com/')}@{r['commit']}", block)

    def test_a_skipped_python_test_is_named(self):
        self.incomplete(self.release(**SETTINGS, UNITTEST_SAYS="OK (skipped=2)"),
                        "Python tests that skipped themselves: 2")

    def test_a_failed_step_fails(self):
        for step in ("--pin-only", "lake exe cache get", STANDING, CLAUSE_SEARCH, EXTERNAL, "mutate.py --full",
                     "lake env lean MathlibCounterparts.lean", SOURCES):
            for rc in ("1", "137"):
                with self.subTest(step=step, rc=rc):
                    code, _, out, _ = self.release(**SETTINGS, FAIL=step, FAIL_CODE=rc)
                    self.assertEqual(code, 1, out)
                    self.assertNotIn("all release checks passed", out)

    def test_run_all_names_what_it_leaves_out(self):
        code, last, out, calls = self.run_script("tests/run_all.sh")
        self.assertEqual((code, last), (0, "all checks passed"), out)
        self.assertIn("external_checkers.py", calls)
        code, last, out, calls = self.run_script("tests/run_all.sh", SKIP_SLOW="1", SKIP_EXTERNAL="1",
                                                 UNITTEST_SAYS="OK (skipped=11)")
        self.assertEqual(code, 0, out)
        self.assertNotEqual(last, "all checks passed")
        for what in ("ClauseSearch.lean (SKIP_SLOW)", "the external checkers (SKIP_EXTERNAL)",
                     "Python tests that skipped themselves: 11"):
            self.assertIn(f"\nLEFT OUT: {what}", out)
        self.assertNotIn("ClauseSearch", calls)
        self.assertNotIn("external_checkers.py", calls)
        code, last, out, _ = self.run_script("tests/run_all.sh", FAIL=STANDING,
                                             UNITTEST_SAYS="FAILED (failures=1, skipped=2)")
        self.assertEqual((code, last), (1, "failed: Python tests"), out)

    def test_run_all_without_the_last_line_of_the_python_tests(self):
        code, last, out, _ = self.run_script("tests/run_all.sh", UNITTEST_SAYS="cut short")
        self.assertEqual(code, 1, out)
        self.assertTrue(last.startswith("failed: the Python tests' last line"), out)


if __name__ == "__main__":
    unittest.main()

"""The search for forbidden keywords (tests/forbidden_keywords.sh, a step of run_all.sh) exempts one line of
one file only: `unsafe def main` in scripts/prove2me/extract_commands.lean.

Each case is a scratch tree outside the repository, so no fixture lies in the tree the search scans: the
exempt line in its own file passes; the same line in another file under scripts/, or outside scripts/,
fails; another `unsafe` line in the exempt file fails. The option and the function that add a declaration
unchecked by the kernel are found, also in a file with bytes that are not text. A `grep` that fails makes the
search exit 2, and not say "none". The repository itself passes.
"""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

SCRIPT = ROOT / "tests" / "forbidden_keywords.sh"
EXEMPT = "scripts/prove2me/extract_commands.lean"
MAIN = "unsafe def main (args : List String) : IO UInt32 := do"


def scan(files):
    """Run the search on a scratch tree with the given files (path -> text); return (exit code, output)."""
    with tempfile.TemporaryDirectory() as tmp:
        for path, text in files.items():
            p = pathlib.Path(tmp) / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8", errors="surrogateescape")
        r = subprocess.run(["bash", str(SCRIPT), tmp], capture_output=True, encoding="utf-8",
                           errors="surrogateescape", timeout=120)
        return r.returncode, r.stdout + r.stderr


class TestForbiddenKeywords(unittest.TestCase):
    def test_exempt_line_in_its_file(self):
        code, out = scan({EXEMPT: f"import Lean\n\n{MAIN}\n  return 0\n"})
        self.assertEqual((code, out.strip()), (0, "none"))

    def test_same_line_in_another_file_under_scripts(self):
        for other in ("scripts/other_tool.lean", "scripts/prove2me/other_tool.lean",
                      "scripts/other/extract_commands.lean", "scripts/prove2me/extract_commands.lean.lean"):
            with self.subTest(other=other):
                code, out = scan({EXEMPT: f"{MAIN}\n  return 0\n", other: f"{MAIN}\n  return 0\n"})
                self.assertEqual(code, 1, out)
                self.assertIn(f"./{other}:1:{MAIN}", out)
                self.assertNotIn(f"./{EXEMPT}:", out)

    def test_same_line_outside_scripts(self):
        code, out = scan({"PM/Tool.lean": f"{MAIN}\n  return 0\n"})
        self.assertEqual(code, 1, out)
        self.assertIn("./PM/Tool.lean:1:", out)

    def test_other_unsafe_line_in_the_exempt_file(self):
        code, out = scan({EXEMPT: f"{MAIN}\n  return 0\n\nunsafe def helper : IO Unit := pure ()\n"})
        self.assertEqual(code, 1, out)
        self.assertIn(f"./{EXEMPT}:4:unsafe def helper", out)
        self.assertNotIn(f"./{EXEMPT}:1:", out)

    def test_ways_around_the_kernel(self):
        for line in ("set_option debug.skipKernelTC true in", "  Lean.addDeclWithoutChecking decl",
                     "  withOptions (debug.skipKernelTC.set · true) do"):
            with self.subTest(line=line):
                code, out = scan({"PM/Trap.lean": f"import Lean\n{line}\n"})
                self.assertEqual(code, 1, out)
                self.assertIn(f"./PM/Trap.lean:2:{line}", out)

    def test_a_file_that_is_not_all_text(self):
        for byte in ("\0", "\udcff"):  # a NUL byte, and one that is not UTF-8
            with self.subTest(byte=byte):
                code, out = scan({"PM/Trap.lean": f"-- {byte}\nset_option debug.skipKernelTC true in -- {byte}\n"})
                self.assertEqual(code, 1, out)
                self.assertIn("./PM/Trap.lean:2:set_option debug.skipKernelTC", out)

    def test_a_search_that_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            grep = pathlib.Path(tmp) / "bin" / "grep"
            grep.parent.mkdir()
            for option in ("-arnE", "-avE"):  # the search, and the filter for the exempt line
                with self.subTest(option=option):
                    grep.write_text(f'#!/bin/sh\n[ "$1" != {option} ] || exit 2\nexec {shutil.which("grep")} "$@"\n')
                    grep.chmod(0o755)
                    r = subprocess.run(["bash", str(SCRIPT), tmp], capture_output=True, text=True, timeout=120,
                                       env={**os.environ, "PATH": f"{grep.parent}:{os.environ['PATH']}"})
                    self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
                    self.assertNotIn("none", r.stdout)

    def test_repository_passes(self):
        r = subprocess.run(["bash", str(SCRIPT), str(ROOT)], capture_output=True, text=True, timeout=600)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, "none"), r.stdout + r.stderr)


if __name__ == "__main__":
    unittest.main()

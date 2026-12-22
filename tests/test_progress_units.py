"""docs/PROGRESS.md's paragraph on the checks' unit is generated, and its figures are the checks'.

A release review found that the paragraph, then written by hand, kept the counts of an earlier revision
(485 declarations, 276 numbered assertions from ✱9 on, 272 proved, 460 proved in all) under tables of a
later one (629, 420, 416, 604), while it said that its figures were for the commit named with the tables.
scripts/progress.py now generates it with the tables, from the same files at the same commit.

RedCheck.lean, StyleCheck.lean and scripts/progress.py each listed the digits a proposition's name may begin with, and the
first two left out ✱40 without saying so. Their counts are now also compared with data/statements.tsv, so that the test
does not rest on the three filters differing."""
import importlib.util
import re
import subprocess
import unittest

from common import ROOT, run

DOC = ROOT / "docs" / "PROGRESS.md"


def progress():
    spec = importlib.util.spec_from_file_location("progress", ROOT / "scripts" / "progress.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class TestProgressUnits(unittest.TestCase):
    def test_regions_are_their_regeneration(self):
        """Both generated regions are what progress.py generates at the commit the tables name."""
        p = progress()
        t = DOC.read_text(encoding="utf-8")
        m = re.search(r"from the files at commit `([0-9a-f]+)`", p.region(t, p.REGION))
        self.assertIsNotNone(m, "the tables do not name their commit")
        p.LEAN_REF = m.group(1)
        d = p.compute()
        self.assertEqual(p.region(t, p.REGION_UNITS), p.markdown_units(d),
                         "the paragraph on the checks' unit is not progress.py's: run scripts/progress.py --update")
        self.assertEqual(p.region(t, p.REGION), p.markdown(d),
                         "the tables are not progress.py's at their commit: run scripts/progress.py --update")

    def test_figures_are_the_checks(self):
        """The total progress.py computes for the working tree is the count RedCheck and StyleCheck print."""
        snap = subprocess.run(["git", "-C", str(ROOT), "stash", "create"], capture_output=True, text=True,
                              check=True).stdout.strip() or "HEAD"   # the tracked working tree, as a commit
        p = progress()
        p.LEAN_REF = snap
        total = p.compute()["check_unit"]["total"]
        rc, out = run(["lake", "env", "lean", "RedCheck.lean"])
        self.assertEqual(rc, 0, out[-2000:])
        red = re.search(r"\((\d+) PM propositions\)", out)
        rc, out = run(["lake", "env", "lean", "StyleCheck.lean"])
        self.assertEqual(rc, 0, out[-2000:])
        style = re.search(r"^(\d+) PM propositions;", out, re.M)
        self.assertIsNotNone(red, "RedCheck's count not found")
        self.assertIsNotNone(style, "StyleCheck's count not found")
        self.assertEqual((int(red.group(1)), int(style.group(1))), (total, total))
        self.assertEqual(total, len(self.names()), "the three leave out propositions that the list of statements has")

    @staticmethod
    def names():
        """The PM propositions in data/statements.tsv, the list Lean gives of every theorem. The names are read
        here and not by the filters of RedCheck.lean, StyleCheck.lean and scripts/progress.py, which once took the first
        digits 1, 2, 3 and 9 only."""
        rows = (ROOT / "data" / "statements.tsv").read_text(encoding="utf-8").splitlines()[1:]
        names = [r.split("\t")[0] for r in rows if r.split("\t")[1] == "theorem"]
        return [n for n in names if re.fullmatch(r"PM\.(q\d[^.]*|QL\.[^.]+)", n)]

    def test_every_chapter_with_names_is_there(self):
        """The list has a proposition of every chapter from ✱9 on that has a file PM/Star<N>.lean."""
        there = {int(m[1]) for n in self.names() if (m := re.match(r"PM\.q(\d+)", n))}
        files = {int(m[1]) for f in (ROOT / "PM").glob("Star*.lean") if (m := re.fullmatch(r"Star(\d+)", f.stem))}
        self.assertLessEqual({n for n in files if n >= 9}, there)


if __name__ == "__main__":
    unittest.main()

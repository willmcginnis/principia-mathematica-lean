"""pm.mm (docs/PM_MM.md): the committed database, index and table are what scripts/pm_mm/pm_mm.py writes
from the Lean derivations, every statement of the database is its Lean theorem's (Lean checks it), and the
counts docs/PM_MM.md gives are the index's. With PM_MM_METAMATH set to a metamath.exe binary, the database
also verifies and a copy with one step of a proof altered does not (skipped without it: the verifiers are
not part of this repository; docs/PM_MM.md says how the six of set.mm's CI are run on it).
"""
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run

sys.path.insert(0, str(ROOT / "scripts" / "pm_mm"))
import pm_mm  # noqa: E402

METAMATH = os.environ.get("PM_MM_METAMATH")


def index():
    return json.loads((ROOT / "data" / "pm_mm_index.json").read_text(encoding="utf-8"))


def db_text():
    return (ROOT / "metamath" / "pm.mm").read_text(encoding="utf-8")


def metamath_accepts(path):
    p = subprocess.run([METAMATH, f'read "{path}"', "verify proof *", "quit"], capture_output=True, text=True)
    return p.returncode == 0 and not re.search(r"\?(Error|Warning)", p.stdout + p.stderr), p.stdout[-1500:]


class TestPmMm(unittest.TestCase):
    def test_up_to_date(self):
        """The committed outputs are what the exporter produces now (this runs lake build and Lean)."""
        code, out = run([sys.executable, "scripts/pm_mm/pm_mm.py", "--check"])
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn("Lean accepts all", out)

    def test_wrong_statement_is_caught(self):
        """The statement check is not vacuous: a statement changed in the database fails it."""
        text = db_text()
        old = "t2_02 $p |- ( q -> ( p -> q ) ) $="
        self.assertIn(old, text)
        bad = text.replace(old, "t2_02 $p |- ( q -> ( q -> p ) ) $=")
        with self.assertRaises(pm_mm.ExportError) as cm:
            pm_mm.check_statements(bad, index())
        self.assertIn("t2_02", str(cm.exception))

    def test_subject_accounted_for(self):
        """Every root is exported or listed as not exported, with a reason; nothing else is listed."""
        ix = index()
        roots = [l.strip() for l in (ROOT / "data" / "pm_mm_roots.txt").read_text(encoding="utf-8").splitlines()
                 if l.strip() and not l.startswith("#")]
        exported = {e["lean"] for e in ix["theorems"]}
        missing = {n["lean"]: n["reason"] for n in ix["not_exported"]}
        for r in roots:
            self.assertTrue((r in exported) != (r in missing), r)
            if r in missing:
                self.assertTrue(missing[r].strip(), r)
        self.assertEqual(ix["subject"]["count"], len(roots))
        self.assertEqual(ix["subject"]["exported"], len([r for r in roots if r in exported]))
        for e in ix["theorems"]:
            self.assertEqual(e["label"], e["lean"][len("PM."):])
            self.assertEqual(e["pm"] is None, not re.fullmatch(r"PM\.(t|pm)\d+_\d+", e["lean"]), e["lean"])

    def test_base_traced_to_pm(self):
        """Each $a from PM names its number and page, as data/vol1.jsonl has them; each other $a says why
        it is there; the database's comments say the same."""
        vol1 = pm_mm.load_vol1()
        text = db_text()
        for e in index()["base"]:
            if e["from_pm"]:
                self.assertEqual(vol1[e["pm"]]["page"], e["page"], e["label"])
                self.assertIn(f"{e['label']}: PM {e['pm']} ({e['pm_name']}), Vol. I (1910) p. {e['page']}.", text)
                self.assertTrue(e["label"].startswith(("ax-", "df-")), e["label"])
            else:
                self.assertTrue(e["why"].strip(), e["label"])
                self.assertTrue(e["label"].startswith(("cv-", "w")), e["label"])
        self.assertIn("$( ---- Not from PM's text: Metamath scaffolding (constants, variables, syntax). $)", text)
        self.assertIn("$( ---- Not from PM's text: Metamath scaffolding (the use of definitions). $)", text)

    def test_docs_counts(self):
        """docs/PM_MM.md's counts are the index's."""
        ix = index()
        doc = (ROOT / "docs" / "PM_MM.md").read_text(encoding="utf-8")
        s = ix["subject"]
        self.assertIn(f"**{s['exported']} of the {s['count']}**", doc)
        self.assertIn(f"{len(ix['theorems'])} theorems", doc)
        for n in s["not_exported"]:
            self.assertIn(f"`{n['lean']}`", doc)

    def test_compressed_numbers(self):
        """Metamath's compressed-proof numbering (spec, appendix B)."""
        for n, s in {1: "A", 20: "T", 21: "UA", 40: "UT", 41: "VA", 120: "YT", 121: "UUA", 620: "YYT"}.items():
            self.assertEqual(pm_mm.encode_num(n), s, n)

    def test_plant_alters_one_step(self):
        text = db_text()
        bad, what = pm_mm.plant(text, "t2_02")
        self.assertNotEqual(bad, text)
        diff = [(a, b) for a, b in zip(text, bad) if a != b]
        self.assertEqual(diff, [("A", "B")], what)

    @unittest.skipUnless(METAMATH, "PM_MM_METAMATH is not set")
    def test_verifies_and_planted_fails(self):
        ok, out = metamath_accepts(ROOT / "metamath" / "pm.mm")
        self.assertTrue(ok, out)
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "planted.mm"
            p.write_text(pm_mm.plant(db_text(), "t2_02")[0], encoding="utf-8")
            ok, out = metamath_accepts(p)
            self.assertFalse(ok, out)


if __name__ == "__main__":
    unittest.main()

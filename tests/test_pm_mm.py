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
    @classmethod
    def setUpClass(cls):
        """The tests that run Lean read the .olean files of the exporter's modules: build them first."""
        code, out = run(["lake", "build"] + pm_mm.MODULES)
        if code != 0:
            raise RuntimeError(f"lake build failed:\n{out[-3000:]}")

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

    def test_statement_check_catches_hypotheses_and_base(self):
        """An $e dropped, a definition with its sides reversed or changed, and a changed primitive
        proposition each fail the statement check."""
        text, ix = db_text(), index()
        hyp = "    syl.2 $e |- ( b -> c ) $.\n"
        self.assertIn(hyp, text)
        with self.assertRaises(pm_mm.ExportError) as cm:
            pm_mm.statements_lean(text.replace(hyp, ""), ix)
        self.assertIn("syl", str(cm.exception))
        df_and = "df-and $a |- [ ( p /\\ q ) =Df -. ( -. p \\/ -. q ) ] $."
        self.assertIn(df_and, text)
        for bad, label in [
                (df_and.replace("( p /\\ q ) =Df -. ( -. p \\/ -. q )", "-. ( -. p \\/ -. q ) =Df ( p /\\ q )"), "df-and"),
                (df_and.replace("-. ( -. p \\/ -. q )", "-. ( -. p \\/ q )"), "df-and"),
                ("df-and $a |- [ ( p /\\ q ) =Df -. ( -. p \\/ -. q ) ] $.", None)]:
            if label is None:   # a primitive proposition changed instead
                altered = text.replace("ax-add $a |- ( q -> ( p \\/ q ) ) $.", "ax-add $a |- ( q -> ( q \\/ p ) ) $.")
                self.assertNotEqual(altered, text)
                label = "ax-add"
            else:
                altered = text.replace(df_and, bad)
            with self.assertRaises(pm_mm.ExportError) as cm:
                pm_mm.check_statements(altered, ix)
            self.assertIn(label, str(cm.exception))

    def test_guards_fire(self):
        """The checks of the exporter's own output can fail: an ax- step instantiated with a judgment, and
        a proof citing other rules or theorems than the Lean term names, each stop the run."""
        b = pm_mm.Builder(["p", "q", "r", "s"])
        ok = b.apply("ax-add", {"p": pm_mm.P, "q": pm_mm.Q}, [])[0]
        pm_mm.judgment_free(ok, b.frames)
        bad = b.apply("ax-add", {"p": pm_mm.dfj(pm_mm.P, pm_mm.P), "q": pm_mm.Q}, [])[0]
        with self.assertRaises(pm_mm.ExporterBug):
            pm_mm.judgment_free(bad, b.frames)
        self.assertFalse(issubclass(pm_mm.ExporterBug, pm_mm.ExportError))   # build's per-theorem except misses it
        t = {"name": "PM.x", "uses": ["PM.Thm.add", "PM.syl"], "uses_via_inlined": [], "inlined": []}
        self.assertEqual(pm_mm.term_match(t, {"ax-add", "syl", "df-imp", "cv-mp"}), "equal")
        for cited in [{"ax-perm", "syl"}, {"ax-add"}, {"ax-add", "syl", "kI"}]:
            with self.assertRaises(pm_mm.ExporterBug):
                pm_mm.term_match(t, cited)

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
        sources = json.loads((ROOT / "data" / "pm_mm_sources.json").read_text(encoding="utf-8"))["quotes"]
        names = json.loads((ROOT / "data" / "naming" / "pm_names.json").read_text(encoding="utf-8"))["names"]
        text = db_text()
        for e in index()["base"]:
            if e["from_pm"]:
                self.assertEqual(vol1[e["pm"]]["page"], e["page"], e["label"])
                quoted = sources[e["pm"]]["text"] if e["pm"] in sources else vol1[e["pm"]]["statement"]
                self.assertEqual(e["transcription"], quoted, e["label"])
                self.assertIn(pm_mm.ascii_text(quoted), text, e["label"])
                self.assertEqual(e["pm_name"], next((n["name"] for n in names if n["number"] == e["pm"]), None))
                name = f" ({e['pm_name']})" if e["pm_name"] else ""
                self.assertIn(f"{e['label']}: PM {e['pm']}{name}, Vol. I (1910) p. {e['page']}.", text)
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
        numbered = [e for e in ix["theorems"] if e["pm"]]
        self.assertIn(f"{len(numbered)}\nof them PM propositions", doc)
        self.assertIn(f"{len(ix['theorems']) - len(numbered)} derived rules", doc)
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
            self.assertRegex(out, r'\?Error .* label\s+"t2_02"')      # read, and rejected at the altered proof

    def test_exporter_paths(self):
        """The exporter on theorems written for this test: a cast and two inlined theorems are exported;
        a `sorry`, an axiom, a cast that unfolding cannot justify, and a theorem citing one of them are
        listed as not exported, each with its reason. (The repository has no cast and inlines nothing.)"""
        lean = (ROOT / "scripts" / "pm_mm" / "ExportDerivations.lean").read_text(encoding="utf-8")
        cut = lean.index("open PMMM in\n#eval")
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "T.lean").write_text(lean[:cut] + TEST_DECLS + "\n" + lean[cut:], encoding="utf-8")
            (d / "roots.txt").write_text("\n".join(f"PM.PMMMTest.{n}" for n in TEST_ROOTS) + "\n", encoding="utf-8")
            env = dict(os.environ, PM_MM_ROOTS=str(d / "roots.txt"), PM_MM_OUT=str(d / "out.json"))
            p = subprocess.run(["lake", "env", "lean", str(d / "T.lean")], cwd=ROOT, capture_output=True,
                               text=True, env=env)
            self.assertEqual(p.returncode, 0, p.stdout[-3000:] + p.stderr[-2000:])
            export = json.loads((d / "out.json").read_text(encoding="utf-8"))
            sources = json.loads((ROOT / "data" / "pm_mm_sources.json").read_text(encoding="utf-8"))
            text, ix, _ = pm_mm.build(export, sources, "test")
            got = {e["lean"]: e for e in ix["theorems"]}
            why = {n["lean"]: n["reason"] for n in ix["not_exported"]}
            self.assertEqual(got["PM.PMMMTest.castOk"]["casts"], 1)
            self.assertIn("PM.Pf.intro", got["PM.PMMMTest.castOk"]["inlined"])
            self.assertIn("PM.Pf.dist", got["PM.PMMMTest.distOk"]["inlined"])
            self.assertIn("cannot read", why["PM.PMMMTest.withSorry"])
            self.assertIn("cannot read", why["PM.PMMMTest.usesAx"])
            self.assertIn("differ after unfolding", why["PM.PMMMTest.badCast"])
            self.assertIn("not (yet) exported", why["PM.PMMMTest.citesBad"])
            if METAMATH:
                (d / "t.mm").write_text(text, encoding="utf-8")
                ok, out = metamath_accepts(d / "t.mm")
                self.assertTrue(ok, out)


TEST_ROOTS = ["castOk", "distOk", "withSorry", "usesAx", "badCast", "citesBad"]
TEST_DECLS = """
namespace PM.PMMMTest
open PM F
theorem castOk (a b : F) (d : Pf [a] b) : Thm (imp a b) := Pf.intro (Γ := []) d
theorem distOk (g a b : F) : Thm (imp (imp g (imp a b)) (imp (imp g a) (imp g b))) := Pf.dist [g] a b
theorem withSorry (p : F) : Thm p := sorry
axiom badAx (p : F) : Thm p
theorem usesAx (p : F) : Thm (neg p) := badAx (neg p)
axiom badEq (p : F) : p = neg p
theorem badCast (p : F) (h : Thm p) : Thm (neg p) := Eq.mp (congrArg Thm (badEq p)) h
theorem citesBad (p : F) : Thm (neg (neg p)) := usesAx (neg p)
end PM.PMMMTest
"""


if __name__ == "__main__":
    unittest.main()

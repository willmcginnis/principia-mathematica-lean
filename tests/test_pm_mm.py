"""pm.mm (docs/PM_MM.md): the committed databases (pm.mm and pm-unfolded.mm), index and table are what
scripts/pm_mm/pm_mm.py writes from the Lean derivations, every statement of each database is its Lean
theorem's (Lean checks it), pm-unfolded.mm is pm.mm unfolded and assumes only ~, v and *1.1-*1.6, the index
names the commit the sources were taken from, and the counts docs/PM_MM.md gives are the index's. With
PM_MM_METAMATH set to a metamath.exe binary, both databases also verify, a copy of each with one step of a
proof altered does not, and pm.mm with one false definitional rule added proves a falsehood (skipped
without it: the verifiers are not part of this repository; docs/PM_MM.md says how the six of set.mm's CI
are run on them).
"""
import contextlib
import hashlib
import io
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


def unfolded_text():
    return (ROOT / "metamath" / "pm-unfolded.mm").read_text(encoding="utf-8")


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
        self.assertIn("statements of pm-unfolded.mm as the statements of their Lean theorems", out)
        for f in ["metamath/pm.mm", "metamath/pm-unfolded.mm", "data/pm_mm_index.json", "docs/PM_MM_INDEX.md"]:
            self.assertIn(f"{f}: up to date", out)

    def test_stale_unfolded_fails_check(self):
        """--check fails when pm-unfolded.mm is not what the exporter writes (one statement tampered),
        and in the same run still finds pm.mm up to date."""
        text = unfolded_text()
        old = "t2_02 $p |- ( -. q \\/ ( -. p \\/ q ) ) $="
        self.assertIn(old, text)
        saved = pm_mm.OUT_UNFOLDED
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "pm-unfolded.mm"
            p.write_text(text.replace(old, "t2_02 $p |- ( -. q \\/ ( -. q \\/ p ) ) $="), encoding="utf-8")
            err = io.StringIO()
            try:
                pm_mm.OUT_UNFOLDED = p
                with contextlib.redirect_stderr(err):
                    code = pm_mm.main(["--check", "--no-lean-statements"])
            finally:
                pm_mm.OUT_UNFOLDED = saved
        self.assertEqual(code, 1, err.getvalue()[-2000:])
        self.assertIn(f"{p} differs from what the exporter produces", err.getvalue())
        self.assertIn("metamath/pm.mm: up to date", err.getvalue())

    def test_unfolded_is_pm_mm_unfolded(self):
        """pm-unfolded.mm assumes only wn, wo, *1.1 and *1.2-*1.6 (unfolded), has no defined sign and no
        judgment, and has pm.mm's theorems in pm.mm's order, each statement and $e pm.mm's unfolded; the
        index's account of both databases is what the files contain."""
        u, t = unfolded_text(), db_text()
        toks = pm_mm.mm_tokens(u)
        self.assertEqual([toks[i - 1] for i, x in enumerate(toks) if x == "$a"], pm_mm.UNFOLDED_BASE)
        for bad in ["->", "/\\", "<->", "[", "]", "=Df", "wi", "wa", "wb", "wdf"]:
            self.assertNotIn(bad, toks)
        self.assertFalse([x for x in toks if x.startswith(("cv-", "df-"))])
        def labels(text):
            ts = pm_mm.mm_tokens(text)
            return [ts[i - 1] for i, x in enumerate(ts) if x == "$p"]
        self.assertEqual(labels(u), labels(t))
        self.assertEqual(len(labels(u)), len(index()["theorems"]))
        pu, pt = pm_mm.parse_mm_db(u), pm_mm.parse_mm_db(t)
        unf = lambda toks: pm_mm.mm(pm_mm.prim(pm_mm.read_mm_formula(toks))).split()   # noqa: E731
        for lab in labels(t):
            hyps, concl = pt[lab]
            self.assertEqual(pu[lab], ([unf(h) for h in hyps], unf(concl)), lab)
        for ax in pm_mm.UNFOLDED_BASE[2:]:
            hyps, concl = pm_mm.AXIOMS[ax]
            self.assertEqual(pu[ax], ([pm_mm.mm(pm_mm.prim(h)).split() for h in hyps],
                                      pm_mm.mm(pm_mm.prim(concl)).split()), ax)
        dbs = {d["file"]: d for d in index()["databases"]}
        for rel, text in [("metamath/pm.mm", t), ("metamath/pm-unfolded.mm", u)]:
            self.assertEqual(dbs[rel], pm_mm.database_entry(rel, text), rel)
            self.assertEqual(dbs[rel]["sha256"], hashlib.sha256((ROOT / rel).read_bytes()).hexdigest(), rel)

    def test_unfolding_guards_fire(self):
        """The unfolding keeps a theorem's own hypothesis through a definitional step, and stops the run on
        a definitional step it cannot drop: a df- step outside a cv-mp, and a cv-mp between formulas that
        differ after unfolding."""
        b = pm_mm.Builder(["p", "q", "r", "s"])
        h = pm_mm.Node("x.1")
        fitted, k = b.fit(h, pm_mm.imp(pm_mm.P, pm_mm.Q), pm_mm.disj(pm_mm.neg(pm_mm.P), pm_mm.Q), "x")
        self.assertEqual(k, 1)
        self.assertIs(pm_mm.Unfolder(set()).tr(fitted, "x"), h)
        with self.assertRaises(pm_mm.ExporterBug) as cm:
            pm_mm.Unfolder(set()).tr(b.df_step(pm_mm.imp(pm_mm.P, pm_mm.Q)), "x")
        self.assertIn("df-imp", str(cm.exception))
        bad = b.apply("cv-mp", {"p": pm_mm.P, "q": pm_mm.Q}, [h, pm_mm.Node("x.2")])[0]
        with self.assertRaises(pm_mm.ExporterBug) as cm:
            pm_mm.Unfolder(set()).tr(bad, "x")
        self.assertIn("differ after unfolding", str(cm.exception))

    def test_source_commit(self):
        """The commit the index names is an ancestor of HEAD, and the files the export reads, taken from that
        commit (not from the working tree), have the index's source digest. A source file that is not in it
        gives no commit, with the reason."""
        sc = index()["source_commit"]
        self.assertTrue(sc["commit"], sc.get("none_because"))
        self.assertEqual(run(["git", "-C", str(ROOT), "merge-base", "--is-ancestor", sc["commit"], "HEAD"])[0], 0)
        h = hashlib.sha256()
        for f in pm_mm.source_files():
            rel = f.relative_to(ROOT).as_posix()
            blob = subprocess.run(["git", "-C", str(ROOT), "show", f"{sc['commit']}:{rel}"], capture_output=True,
                                  check=True).stdout
            h.update(rel.encode() + b"\0" + blob + b"\0")
        self.assertEqual(h.hexdigest(), index()["source_digest"])
        saved = pm_mm.source_files
        with tempfile.NamedTemporaryFile(dir=ROOT / ".lake", suffix=".txt") as extra:
            try:
                pm_mm.source_files = lambda: saved() + [pathlib.Path(extra.name)]
                commit, why = pm_mm.source_commit()
            finally:
                pm_mm.source_files = saved
        self.assertIsNone(commit)
        self.assertIn("is not in commit", why)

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
        self.assertIn("$( ---- Not from PM's text: constants, variables, formula building, the syntax of judgments. $)",
                      text)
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
        dbs = {d["file"]: d for d in ix["databases"]}
        d, u = dbs["metamath/pm.mm"], dbs["metamath/pm-unfolded.mm"]
        c = d["assumed_by_class"]
        self.assertIn(f"{d['assumed']} assumed statements", doc)
        self.assertIn(f"{len(c['from_pm'])} from PM", doc)
        self.assertIn(f"{len(c['formula_building'])} formula-building", doc)
        self.assertIn(f"{len(c['scaffolding_not_from_pm'])} scaffolding statements not from PM", doc)
        for lab in c["formula_building"] + c["scaffolding_not_from_pm"]:
            self.assertIn(f"`{lab}`", doc)
        self.assertIn(f"assumes only {u['assumed']}", doc)
        self.assertEqual(u["assumed"], len(pm_mm.UNFOLDED_BASE))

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
        for name, text in [("pm.mm", db_text()), ("pm-unfolded.mm", unfolded_text())]:
            ok, out = metamath_accepts(ROOT / "metamath" / name)
            self.assertTrue(ok, name + out)
            with tempfile.TemporaryDirectory() as d:
                p = pathlib.Path(d) / "planted.mm"
                p.write_text(pm_mm.plant(text, "t2_02")[0], encoding="utf-8")
                ok, out = metamath_accepts(p)
                self.assertFalse(ok, name + out)
                self.assertRegex(out, r'\?Error .* label\s+"t2_02"')      # read, and rejected at the altered proof

    @unittest.skipUnless(METAMATH, "PM_MM_METAMATH is not set")
    def test_false_rule_proves_a_falsehood(self):
        """Why pm-unfolded.mm matters: pm.mm with one false definitional rule added proves -. ( p \\/ -. p ),
        and the verifier accepts it. pm-unfolded.mm has no definitional rule to add one beside."""
        text = db_text() + ("cv-bad $a |- [ ( p \\/ -. p ) =Df -. ( p \\/ -. p ) ] $.\n"
                            "bad $p |- -. ( p \\/ -. p ) $= w.p w.p wn wo w.p w.p wn wo wn w.p t2_11 w.p cv-bad cv-mp $.\n")
        self.assertIn("t2_11 $p |- ( p \\/ -. p ) $=", text)
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "false-rule.mm"
            p.write_text(text, encoding="utf-8")
            ok, out = metamath_accepts(p)
        self.assertTrue(ok, out)

    def test_exporter_paths(self):
        """The exporter on theorems written for this test: a cast and two inlined theorems are exported
        (and unfolded for pm-unfolded.mm); a `sorry`, an axiom, a cast that unfolding cannot justify, and a
        theorem citing one of them are listed as not exported, each with its reason. (The repository has no
        cast and inlines nothing.)"""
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
            unfolded = []
            text, ix, _ = pm_mm.build(export, sources, "test", unfolded=unfolded)
            got = {e["lean"]: e for e in ix["theorems"]}
            why = {n["lean"]: n["reason"] for n in ix["not_exported"]}
            self.assertEqual(got["PM.PMMMTest.castOk"]["casts"], 1)
            self.assertIn("PM.Pf.intro", got["PM.PMMMTest.castOk"]["inlined"])
            self.assertIn("PM.Pf.dist", got["PM.PMMMTest.distOk"]["inlined"])
            self.assertIn("cannot read", why["PM.PMMMTest.withSorry"])
            self.assertIn("cannot read", why["PM.PMMMTest.usesAx"])
            self.assertIn("differ after unfolding", why["PM.PMMMTest.badCast"])
            self.assertIn("not (yet) exported", why["PM.PMMMTest.citesBad"])
            self.assertIn("castOk $p", unfolded[0])
            if METAMATH:
                for name, t in [("t.mm", text), ("t-unfolded.mm", unfolded[0])]:
                    (d / name).write_text(t, encoding="utf-8")
                    ok, out = metamath_accepts(d / name)
                    self.assertTrue(ok, name + out)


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

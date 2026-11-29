"""pm.mm (docs/PM_MM.md): the committed databases (pm.mm and pm-unfolded.mm), index and table are what
scripts/pm_mm/pm_mm.py writes from the Lean derivations, every statement of each database is its Lean
theorem's (Lean checks it), pm-unfolded.mm is pm.mm unfolded and assumes only ~, v and *1.1-*1.6, the index
names the commit the sources were taken from, and the counts docs/PM_MM.md gives are the index's.

TestPmMmVerifiers runs three Metamath verifiers, each named by an environment variable:
PM_MM_METAMATH (metamath.exe), PM_MM_CHECKMM (checkmm) and PM_MM_MMVERIFY (mmverify.py, run with this
Python). scripts/pm_mm/fetch_verifiers.sh DIR fetches and builds them at the commits it pins and prints
the three settings. Each verifier must accept both databases and reject a copy of each with one step of a
proof altered, must accept a proof of a falsehood from pm.mm with one false definitional rule added and
reject the same proof without the rule, and must accept both databases written from the theorems of
TEST_DECLS; metamath.exe must also find, for every theorem, the axioms the index lists. Each verdict is read
as that tool reports it (`verdict`), so a program that verifies nothing fails every test of the verifier
it stands in for (metamath.exe, mmverify.py), or every test that needs a rejection (checkmm). A verifier
that is not named is skipped, unless PM_MM_REQUIRE_VERIFIERS=1 (as in CI): then a missing verifier, or one
that does not identify itself as that verifier, fails the class's setup.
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

# The three verifiers, each named by an environment variable (scripts/pm_mm/fetch_verifiers.sh prints them).
VERIFIERS = {"PM_MM_METAMATH": "metamath.exe", "PM_MM_CHECKMM": "checkmm", "PM_MM_MMVERIFY": "mmverify.py"}
# Set (to anything but "" or "0"), a verifier that is not named, or not that verifier, fails; CI sets it.
REQUIRE = os.environ.get("PM_MM_REQUIRE_VERIFIERS", "") not in ("", "0")
FETCH_SCRIPT = ROOT / "scripts" / "pm_mm" / "fetch_verifiers.sh"
# metamath.exe's closing line after `verify proof *`. It exits 0 whatever it finds, and prints this line
# even after an error in a proof (measured on a planted pm-unfolded.mm), so an accept needs this line and
# no line of its output starting with `?` (`?Error`, `?Warning`, `?Sorry, couldn't open the file`).
METAMATH_DONE = "All proofs in the database were verified"


def index():
    return json.loads((ROOT / "data" / "pm_mm_index.json").read_text(encoding="utf-8"))


def db_text():
    return (ROOT / "metamath" / "pm.mm").read_text(encoding="utf-8")


def unfolded_text():
    return (ROOT / "metamath" / "pm-unfolded.mm").read_text(encoding="utf-8")


def tool(argv, stdin=None):
    """(exit code, stdout + stderr) of a verifier; stdin is closed unless text is given."""
    p = subprocess.run([str(a) for a in argv], capture_output=True, text=True, timeout=600,
                       **({"input": stdin} if stdin is not None else {"stdin": subprocess.DEVNULL}))
    return p.returncode, p.stdout + p.stderr


def identifies_itself(var):
    """None if the program `var` names says it is that verifier, else why not."""
    path = os.environ.get(var)
    if not path:
        return f"{var} is not set"
    argv, expect = {"PM_MM_METAMATH": ([path], "Metamath - Version"),     # its banner, then `exit`
                    "PM_MM_CHECKMM": ([path], "Syntax: checkmm <filename>"),  # its usage line
                    "PM_MM_MMVERIFY": ([sys.executable, path, "-h"], "usage: mmverify.py")}[var]
    try:
        _, out = tool(argv, stdin="exit\n" if var == "PM_MM_METAMATH" else None)
    except (OSError, subprocess.SubprocessError) as e:
        return f"{var}={path}: {e}"
    return None if expect in out else f"{var}={path} does not print {expect!r}: {out[-300:]!r}"


def verdict(var, path):
    """('accept' | 'reject' | 'unclear', output) of the verifier `var` names on the database `path`, read as
    that verifier reports it (measured at the commits scripts/pm_mm/fetch_verifiers.sh pins):
    metamath.exe by its output (it exits 0 either way), checkmm by its exit code (0, or 255 on an error),
    mmverify.py by its exit code (0, or 1 on an MMError) and, for an accept, its line 'No errors were found.'.
    Anything else (a crash, a missing file, no output) is 'unclear', which no test accepts."""
    exe = os.environ[var]
    if var == "PM_MM_METAMATH":
        code, out = tool([exe, f'read "{path}"', "verify proof *", "quit"])
        if code == 0 and METAMATH_DONE in out and not re.search(r"(?m)^\?", out):
            return "accept", out
        return ("reject" if code == 0 and re.search(r"(?m)^\?Error", out) else "unclear"), out
    if var == "PM_MM_CHECKMM":
        code, out = tool([exe, path])
        return {0: "accept", 255: "reject"}.get(code, "unclear"), out
    code, out = tool([sys.executable, exe, "-v", "1", path])
    if code == 0 and "No errors were found." in out:
        return "accept", out
    return ("reject" if code == 1 and "MMError" in out else "unclear"), out


def fetch_pins():
    """The pins of scripts/pm_mm/fetch_verifiers.sh: {'METAMATH_EXE': {'REPO': ..., 'COMMIT': ...}, ...}."""
    pins = {}
    for m in re.finditer(r"(?m)^([A-Z_]+)_(REPO|COMMIT|SHA256)=(\S+)$", FETCH_SCRIPT.read_text(encoding="utf-8")):
        pins.setdefault(m.group(1), {})[m.group(2)] = m.group(3)
    return pins


# pm.mm with one false definitional rule added proves -. ( p \/ -. p ) from t2_11 (p \/ -. p); without the
# rule the same proof cites a label that does not exist and must be rejected.
FALSE_RULE = "cv-bad $a |- [ ( p \\/ -. p ) =Df -. ( p \\/ -. p ) ] $.\n"
FALSE_PROOF = "bad $p |- -. ( p \\/ -. p ) $= w.p w.p wn wo w.p w.p wn wo wn w.p t2_11 w.p cv-bad cv-mp $.\n"

_built = []


def built_test_export():
    """pm.mm, its index and pm-unfolded.mm written by pm_mm.build from the theorems of TEST_DECLS (the
    exporter's own file with them added, run once and kept)."""
    if not _built:
        code, out = run(["lake", "build"] + pm_mm.MODULES)
        if code != 0:
            raise RuntimeError(f"lake build failed:\n{out[-3000:]}")
        lean = (ROOT / "scripts" / "pm_mm" / "ExportDerivations.lean").read_text(encoding="utf-8")
        cut = lean.index("open PMMM in\n#eval")
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "T.lean").write_text(lean[:cut] + TEST_DECLS + "\n" + lean[cut:], encoding="utf-8")
            (d / "roots.txt").write_text("\n".join(f"PM.PMMMTest.{n}" for n in TEST_ROOTS) + "\n", encoding="utf-8")
            env = dict(os.environ, PM_MM_ROOTS=str(d / "roots.txt"), PM_MM_OUT=str(d / "out.json"))
            p = subprocess.run(["lake", "env", "lean", str(d / "T.lean")], cwd=ROOT, capture_output=True,
                               text=True, env=env)
            if p.returncode != 0:
                raise RuntimeError(f"the exporter failed on TEST_DECLS:\n{p.stdout[-3000:]}{p.stderr[-2000:]}")
            export = json.loads((d / "out.json").read_text(encoding="utf-8"))
        sources = json.loads((ROOT / "data" / "pm_mm_sources.json").read_text(encoding="utf-8"))
        unfolded = []
        text, ix, _ = pm_mm.build(export, sources, "test", unfolded=unfolded)
        _built.append((text, ix, unfolded[0]))
    return _built[0]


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
            blob = subprocess.run(["git", "-C", str(ROOT), "cat-file", "blob", f"{sc['commit']}:{rel}"],
                                  capture_output=True, check=True).stdout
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

    def test_exporter_paths(self):
        """The exporter on theorems written for this test: a cast and two inlined theorems are exported
        (and unfolded for pm-unfolded.mm); a `sorry`, an axiom, a cast that unfolding cannot justify, and a
        theorem citing one of them are listed as not exported, each with its reason. (The repository has no
        cast and inlines nothing.) TestPmMmVerifiers has the verifiers check the two databases written."""
        _, ix, unfolded = built_test_export()
        got = {e["lean"]: e for e in ix["theorems"]}
        why = {n["lean"]: n["reason"] for n in ix["not_exported"]}
        self.assertEqual(got["PM.PMMMTest.castOk"]["casts"], 1)
        self.assertIn("PM.Pf.intro", got["PM.PMMMTest.castOk"]["inlined"])
        self.assertIn("PM.Pf.dist", got["PM.PMMMTest.distOk"]["inlined"])
        self.assertIn("cannot read", why["PM.PMMMTest.withSorry"])
        self.assertIn("cannot read", why["PM.PMMMTest.usesAx"])
        self.assertIn("differ after unfolding", why["PM.PMMMTest.badCast"])
        self.assertIn("not (yet) exported", why["PM.PMMMTest.citesBad"])
        self.assertIn("castOk $p", unfolded)

    def test_verifier_pins_named_and_run_in_ci(self):
        """docs/PM_MM.md names each verifier's repository and the commit scripts/pm_mm/fetch_verifiers.sh
        pins (the pins are read from the script, so a new pin fails this until the page names it); each
        file fetched by URL has its sha256 pinned; the CI workflow fetches them and runs every check with
        all three named and required."""
        pins = fetch_pins()
        self.assertEqual(sorted(pins), ["CHECKMM", "METAMATH_EXE", "MMVERIFY"])
        doc = (ROOT / "docs" / "PM_MM.md").read_text(encoding="utf-8")
        for name, pin in pins.items():
            self.assertRegex(pin["COMMIT"], r"\A[0-9a-f]{40}\Z", name)
            self.assertIn(pin["REPO"].removeprefix("https://"), doc, name)
            self.assertIn(f"`{pin['COMMIT']}`", doc, name)
            if name != "METAMATH_EXE":      # fetched by git at the commit; the others by URL
                self.assertRegex(pin.get("SHA256", ""), r"\A[0-9a-f]{64}\Z", name)
        ci = (ROOT / ".github" / "workflows" / "check.yml").read_text(encoding="utf-8")
        self.assertIn("bash scripts/pm_mm/fetch_verifiers.sh ", ci)
        self.assertIn("hashFiles('scripts/pm_mm/fetch_verifiers.sh')", ci)
        step = ci[ci.index("- name: Run all checks"):]
        for var in list(VERIFIERS) + ["PM_MM_REQUIRE_VERIFIERS"]:
            self.assertIn(var, step, var)
        self.assertIn("bash tests/run_all.sh", step)


class TestPmMmVerifiers(unittest.TestCase):
    """The databases checked by the Metamath verifiers named in the environment (module docstring)."""

    @classmethod
    def setUpClass(cls):
        if REQUIRE:
            bad = [why for why in map(identifies_itself, VERIFIERS) if why]
            if bad:
                raise AssertionError("PM_MM_REQUIRE_VERIFIERS is set, so every verifier must be named and "
                                     "identify itself: " + "; ".join(bad))

    def need(self, var):
        if not os.environ.get(var):
            self.skipTest(f"{var} is not set ({VERIFIERS[var]})")

    def assert_verdict(self, var, path, want, label=None):
        got, out = verdict(var, path)
        self.assertEqual(got, want, f"{VERIFIERS[var]} on {path}: {out[-2000:]}")
        if label and var == "PM_MM_METAMATH":
            self.assertRegex(out, rf'(?s)\?Error.*?label\s+"{label}"')     # rejected at the altered proof
        elif label and var == "PM_MM_CHECKMM":
            self.assertIn(f"theorem {label} ", out)

    def check_databases(self, var):
        """Both databases are accepted; a copy of each with one step of t2_02's proof altered is rejected."""
        self.need(var)
        for name, text in [("pm.mm", db_text()), ("pm-unfolded.mm", unfolded_text())]:
            self.assert_verdict(var, ROOT / "metamath" / name, "accept")
            with tempfile.TemporaryDirectory() as d:
                p = pathlib.Path(d) / f"planted-{name}"
                p.write_text(pm_mm.plant(text, "t2_02")[0], encoding="utf-8")
                self.assert_verdict(var, p, "reject", "t2_02")

    def check_false_rule(self, var):
        """Why pm-unfolded.mm matters: pm.mm with one false definitional rule added proves -. ( p \\/ -. p ),
        and the verifier accepts it; the same proof without the rule is rejected (the control: what is
        accepted is the rule's doing). pm-unfolded.mm has no definitional rule to add one beside."""
        self.need(var)
        text = db_text()
        self.assertIn("t2_11 $p |- ( p \\/ -. p ) $=", text)
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "false-rule.mm"
            p.write_text(text + FALSE_RULE + FALSE_PROOF, encoding="utf-8")
            self.assert_verdict(var, p, "accept")
            p = pathlib.Path(d) / "no-rule.mm"
            p.write_text(text + FALSE_PROOF, encoding="utf-8")
            self.assert_verdict(var, p, "reject", "bad")

    def check_test_theorems(self, var):
        """Both databases written from the theorems of TEST_DECLS (a cast, two inlined theorems) verify."""
        self.need(var)
        text, _, unfolded = built_test_export()
        with tempfile.TemporaryDirectory() as d:
            for name, t in [("t.mm", text), ("t-unfolded.mm", unfolded)]:
                (pathlib.Path(d) / name).write_text(t, encoding="utf-8")
                self.assert_verdict(var, pathlib.Path(d) / name, "accept")

    def test_metamath_databases(self):
        self.check_databases("PM_MM_METAMATH")

    def test_checkmm_databases(self):
        self.check_databases("PM_MM_CHECKMM")

    def test_mmverify_databases(self):
        self.check_databases("PM_MM_MMVERIFY")

    def test_metamath_false_rule(self):
        self.check_false_rule("PM_MM_METAMATH")

    def test_checkmm_false_rule(self):
        self.check_false_rule("PM_MM_CHECKMM")

    def test_mmverify_false_rule(self):
        self.check_false_rule("PM_MM_MMVERIFY")

    def test_metamath_test_theorems(self):
        self.check_test_theorems("PM_MM_METAMATH")

    def test_checkmm_test_theorems(self):
        self.check_test_theorems("PM_MM_CHECKMM")

    def test_mmverify_test_theorems(self):
        self.check_test_theorems("PM_MM_MMVERIFY")

    def test_metamath_axioms_agree_with_index(self):
        """For every theorem of pm.mm, metamath.exe's `show trace_back ... /axioms` finds the ax-, df- and
        cv- statements the index lists (pm_mm.py audit)."""
        self.need("PM_MM_METAMATH")
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = pm_mm.audit(str(ROOT / "metamath" / "pm.mm"), os.environ["PM_MM_METAMATH"], None, index())
        self.assertEqual(code, 0, err.getvalue()[-2000:])
        n = len(index()["theorems"])
        self.assertIn(f"metamath.exe trace_back: {n} of {n} theorems agree with the index", err.getvalue())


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

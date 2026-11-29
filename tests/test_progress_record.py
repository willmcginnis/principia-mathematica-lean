"""The progress record, its history and its charts are what git and the data give, and nothing in them is
typed by hand.

data/progress.json is what scripts/progress.py measures at the commit it names; data/progress_history.json
is measured from git at each dated release of CHANGELOG.md (docs/HISTORY.md); the generated regions of
docs/PROGRESS.md are progress.py's at that commit; the charts of docs/charts/ and the regions that show them
are what scripts/render.py draws from those files and data/roadmap.json. `progress.py --check` and
`render.py --check` (steps of tests/run_all.sh) must pass, and each planted difference below must make
them fail: a number changed in the record, in a measured point of the history or in a generated region, a
figure entered for a release that cannot be measured, a release added to CHANGELOG.md without measuring
it, a record naming a commit outside HEAD's history, a file the record is measured from changed in a
commit after the record's (in a scratch clone), a file the measurement reads left out of its INPUTS, a
release that a committed history measured no longer measured, and an edited chart, region or data file.
An error of the script itself is not recorded as a release that cannot be measured.

The counts of the standing checks in the record are counted from files (progress.checks()); here each
definition is compared with the check's own output for the working tree, so that a count cannot drift
from what the check does. And README.md, which changes only at a major milestone, must not carry the
record's routine figures. Runs `lake env lean`, so the project must be built.
"""
import copy
import html
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))  # for `common`, however the tests are run
from common import ROOT, run


def module(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(ROOT / "scripts"))
    spec.loader.exec_module(mod)
    return mod


class ProgressRecord(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.base = Path(cls.tmp.name)
        cls.record = json.loads((ROOT / "data" / "progress.json").read_text(encoding="utf-8"))
        cls.history = json.loads((ROOT / "data" / "progress_history.json").read_text(encoding="utf-8"))

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def progress(self, **files):
        """progress.py as a module, with some of the files it checks replaced by scratch copies."""
        p = module("progress")
        for attr, text in files.items():
            path = self.base / f"{attr}-{len(list(self.base.iterdir()))}"
            path.write_text(text, encoding="utf-8")
            setattr(p, attr, str(path))
        return p

    def test_check_passes(self):
        code, out = run([sys.executable, "scripts/progress.py", "--check"], timeout=600)
        self.assertEqual(code, 0, out)

    def test_a_changed_record_fails(self):
        r = copy.deepcopy(self.record)
        r["vol1"]["proved"] += 1
        problems = self.progress(RECORD=json.dumps(r, ensure_ascii=False, indent=1) + "\n").check()
        self.assertTrue(any("data/progress.json differs" in x for x in problems), problems)

    def test_a_changed_history_point_fails(self):
        h = copy.deepcopy(self.history)
        point = next(pt for pt in h["points"] if pt["measured"])
        point["vol1"]["followed"] -= 1
        problems = self.progress(HISTORY=json.dumps(h, ensure_ascii=False, indent=1) + "\n").check()
        self.assertTrue(any("data/progress_history.json differs" in x for x in problems), problems)

    def test_a_figure_typed_for_an_unmeasurable_release_fails(self):
        h = copy.deepcopy(self.history)
        point = next(pt for pt in h["points"] if not pt["measured"])
        point.update({"measured": True, "vol1": {"assertions": 3231, "stated": 188, "proved": 188, "followed": 188}})
        problems = self.progress(HISTORY=json.dumps(h, ensure_ascii=False, indent=1) + "\n").check()
        self.assertTrue(any("data/progress_history.json differs" in x for x in problems), problems)

    def test_a_changed_region_fails(self):
        text = (ROOT / "docs" / "PROGRESS.md").read_text(encoding="utf-8")
        region = text.split("<!-- progress-parts:start -->")[1].split("<!-- progress-parts:end -->")[0]
        changed = text.replace(region, region.replace("188 of 188", "189 of 188", 1))
        self.assertNotEqual(changed, text)
        problems = self.progress(PROGRESS_MD=changed).check()
        self.assertTrue(any("docs/PROGRESS.md differs" in x for x in problems), problems)

    def test_a_release_not_measured_fails(self):
        text = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
        first = re.search(r"^## .*$", text, re.M)
        changed = text[:first.start()] + "## 99.0.0 — 2099-01-01\n\n- planted\n\n" + text[first.start():]
        problems = self.progress(CHANGELOG=changed).check()
        self.assertTrue(any("99.0.0 2099-01-01" in x for x in problems), problems)

    def test_a_commit_outside_the_history_fails(self):
        r = copy.deepcopy(self.record)
        r["meta"]["commit"] = "0" * 40
        problems = self.progress(RECORD=json.dumps(r, ensure_ascii=False, indent=1) + "\n").check()
        self.assertTrue(problems and "not HEAD or an ancestor of HEAD" in problems[0], problems)

    def test_an_input_changed_after_the_record_fails(self):
        """In a scratch clone, a commit after HEAD that changes one input of the measurement (a comment line
        in tests/expected_axiom_users.txt) makes check() fail, naming the file, before anything else."""
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True,
                              check=True).stdout.strip()
        with tempfile.TemporaryDirectory() as d:
            clone = Path(d) / "clone"
            subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", str(ROOT), str(clone)], check=True)
            subprocess.run(["git", "-C", str(clone), "checkout", "-q", "--detach", head], check=True)
            p = module("progress")
            p.LEAN_GIT = str(clone)
            self.assertEqual(p.changed_inputs(self.record["meta"]["commit"]), [])
            target = clone / "tests" / "expected_axiom_users.txt"
            target.write_text(target.read_text(encoding="utf-8") + "# planted\n", encoding="utf-8")
            env = {"GIT_AUTHOR_NAME": "test", "GIT_AUTHOR_EMAIL": "test@example.invalid",
                   "GIT_COMMITTER_NAME": "test", "GIT_COMMITTER_EMAIL": "test@example.invalid",
                   "PATH": os.environ.get("PATH", "")}
            subprocess.run(["git", "-C", str(clone), "commit", "-q", "-am", "planted"], check=True, env=env)
            problems = p.check()
            self.assertEqual(len(problems), 1, problems)
            self.assertIn("tests/expected_axiom_users.txt", problems[0])
            self.assertIn("run python3 scripts/progress.py --update", problems[0])

    def test_a_read_left_out_of_the_inputs_fails(self):
        p = module("progress")
        p.INPUTS = [x for x in p.INPUTS if x != "docs/STAR9_READINGS.md"]
        problems = p.check()
        self.assertTrue(any("docs/STAR9_READINGS.md, which its INPUTS do not cover" in x for x in problems),
                        problems)

    def test_a_release_no_longer_measured_fails(self):
        """A release that the committed history measures, turned into one that cannot be measured, fails both
        as a difference and as a measurement lost; the measured releases never shrink."""
        p = module("progress")
        self.assertEqual(p.lost_measurements(self.history["points"]), {})
        h = copy.deepcopy(self.history)
        point = next(pt for pt in h["points"] if pt["measured"])
        for k in ("vol1", "by_range"):
            point.pop(k)
        point.update({"measured": False, "reason": "planted"})
        lost = p.lost_measurements(h["points"])
        self.assertIn((point["version"], point["date"]), lost)
        problems = self.progress(HISTORY=json.dumps(h, ensure_ascii=False, indent=1) + "\n").check()
        self.assertTrue(any("no longer measures the release" in x and point["date"] in x for x in problems),
                        problems)

    def test_a_release_whose_date_changes_is_not_lost(self):
        """A release whose date changes is no longer the release the committed history measured: it is not
        reported as a measurement lost (the history is checked against the changelog on its own)."""
        p = module("progress")
        h = copy.deepcopy(self.history)
        point = next(pt for pt in h["points"] if pt["measured"])
        old = (point["version"], point["date"])
        point["date"] = "1900-01-01"
        lost = p.lost_measurements(h["points"])
        self.assertNotIn(old, lost)
        self.assertEqual(lost, {})

    def test_a_fault_of_the_script_is_not_a_release_not_measurable(self):
        """Only a missing file or field, or a failed git command, makes a release not measurable; any other
        error of compute() stops the measurement."""
        p = module("progress")

        def broken():
            raise TypeError("planted")
        p.compute = broken
        with self.assertRaises(TypeError):
            p.measure("HEAD")
        p.compute = lambda: {}["vol1"]
        self.assertEqual(p.measure("HEAD")["measured"], False)

    def test_history_follows_its_rules(self):
        p = module("progress")
        through = self.history["meta"]["through_commit"]
        self.assertEqual(through, self.record["meta"]["commit"])
        changelog = subprocess.run(["git", "show", f"{through}:CHANGELOG.md"], cwd=ROOT, capture_output=True,
                                   text=True, check=True).stdout
        self.assertEqual([(pt["version"], pt["date"]) for pt in self.history["points"]],
                         list(reversed(p.releases(changelog))))
        for pt in self.history["points"]:
            with self.subTest(release=pt["date"]):
                self.assertIn(pt["rule"], self.history["meta"]["rules"])
                if pt["measured"]:
                    self.assertNotIn("reason", pt)
                    v = pt["vol1"]
                    self.assertLessEqual(v["followed"], v["proved"])
                    self.assertLessEqual(v["proved"], v["stated"])
                else:
                    self.assertTrue(pt["reason"])
                    self.assertNotIn("vol1", pt)
        self.assertTrue(self.history["points"][-1]["measured"], "the newest release must be measurable")

    def test_checks_count_what_the_checks_print(self):
        snap = subprocess.run(["git", "stash", "create"], cwd=ROOT, capture_output=True, text=True,
                              check=True).stdout.strip() or "HEAD"   # the tracked working tree, as a commit
        p = module("progress")
        p.LEAN_REF = snap
        counted = {c["id"]: c for c in p.checks()}
        code, out = run(["lake", "env", "lean", "AxiomCheck.lean"])
        self.assertEqual(code, 0, out[-2000:])
        free = len(re.findall(r"does not depend on any axioms", out))
        deps = len(re.findall(r"' depends on axioms: \[", out))
        self.assertEqual((counted["axiomcheck"]["count"], counted["axiomcheck"]["total"]), (free, free + deps))
        code, out = run(["lake", "env", "lean", "Checks/LedgerCheck.lean"])
        self.assertEqual(code, 0, out[-2000:])
        m = re.search(r"ledgers: (\d+) rows checked against their proofs", out)
        self.assertIsNotNone(m, out[-2000:])
        self.assertEqual(counted["ledgercheck"]["count"], int(m.group(1)))
        m = re.search(r"✱9 ledger: (\d+) rows checked against their proofs \((\d+) rows not stated, built into "
                      r"the syntax; (\d+) open", out)
        self.assertIsNotNone(m, out[-2000:])
        nine = counted["ledgercheck9"]
        self.assertEqual((nine["count"], nine["not_stated"], nine["open"]), tuple(int(x) for x in m.groups()))
        self.assertEqual(nine["total"], nine["count"] + nine["not_stated"] + nine["open"])
        expected = [l for l in (ROOT / "tests" / "expected_axiom_users.txt").read_text(encoding="utf-8").splitlines()
                    if l.split("#")[0].strip()]
        self.assertEqual(counted["allaxioms"]["count"], len(expected))  # test_axiom_users ties the list to AllAxioms

    def test_readme_carries_no_routine_figure(self):
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        numbers = set(re.findall(r"\d[\d,]*", readme))
        v1 = self.record["vol1"]
        routine = {v1["stated"], v1["proved"], v1["followed"]}
        routine |= {c[k] for c in self.record["vol1_by_range"].values() if c["proved"] < c["assertions"]
                    for k in ("stated", "proved", "followed") if c[k]}
        found = sorted(n for n in routine if f"{n:,}" in numbers or str(n) in numbers)
        self.assertEqual(found, [], "README.md states a figure that routine updates change; it belongs on "
                                    "docs/PROGRESS.md")


def bump(text, part, key):
    """A JSON record with one of its counts changed by one."""
    d = json.loads(text)
    d[part][key] += 1
    return json.dumps(d, ensure_ascii=False, indent=1) + "\n"


def finish_a_task(text):
    """data/roadmap.json with the first unfinished task that reaches a milestone marked done."""
    d = json.loads(text)
    reach = {r for m in d["milestones"] for r in m["reached_by"]}
    leaf = next(lf for g in d["groups"] for sg in g["subgroups"] for lf in sg["leaves"]
                if lf["id"] in reach and lf["status"] != "done")
    leaf["status"] = "done"
    return json.dumps(d, ensure_ascii=False, indent=2) + "\n"


class RenderedCharts(unittest.TestCase):
    FILES = ["README.md", "docs/PROGRESS.md", "docs/HISTORY.md", "data/progress.json",
             "data/progress_history.json", "data/roadmap.json"]

    def scratch(self, tmp):
        """render.py as a module, reading and writing a scratch copy of its files."""
        r = module("render")
        for rel in self.FILES + [str(p.relative_to(ROOT)) for p in (ROOT / "docs" / "charts").glob("*.svg")]:
            (tmp / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / rel, tmp / rel)
        r.REPO, r.DATA, r.CHARTS_DIR = tmp, tmp / "data", tmp / "docs" / "charts"
        return r

    def test_check_passes(self):
        code, out = run([sys.executable, "scripts/render.py", "--check"])
        self.assertEqual(code, 0, out)
        self.assertIn("match the data", out)

    def test_every_chart_is_a_pair(self):
        svgs = sorted(p.name for p in (ROOT / "docs" / "charts").glob("*.svg"))
        names = sorted({n.rsplit("-", 1)[0] for n in svgs})
        self.assertEqual(svgs, sorted(f"{n}-{t}.svg" for n in names for t in ("light", "dark")))
        code, out = run([sys.executable, "scripts/check_svg.py", *[f"docs/charts/{n}" for n in svgs]])
        self.assertEqual(code, 0, out)
        self.assertEqual(out.count("ok   "), len(svgs), out)

    def test_chapter_labels_come_from_the_record(self):
        """The labels of ✱9 and ✱10 in the chapters chart are drawn from the record's flags (`star10_method`,
        `own_method`), not from the chapter numbers: ✱9 and ✱10 counted by ✱10's method, ✱9 by its own
        method pointed to its page; with the flags cleared, the same rows read as any other."""
        charts = module("charts")
        record = json.loads((ROOT / "data" / "progress.json").read_text(encoding="utf-8"))
        by = {c["chapter"]: c for c in record["vol1_by_chapter"]}
        self.assertEqual(charts.chapter_note(by[9]),
                         f"{by[9]['proved']} of {by[9]['assertions']} proved by ✱10's method; "
                         "✱9's own method: docs/STAR9_READINGS.md")
        self.assertEqual(charts.chapter_note(by[10]),
                         f"{by[10]['proved']} of {by[10]['assertions']} proved by ✱10's method; "
                         "no per-proposition ledger")
        self.assertEqual([c for c in by if by[c]["star10_method"]], [9, 10])
        self.assertEqual([c for c in by if by[c]["own_method"]], [9])
        cleared = {**by[9], "star10_method": False, "own_method": None}
        self.assertEqual(charts.chapter_note(cleared), f"{by[9]['proved']} of {by[9]['assertions']} proved; no ledger")
        svg = (ROOT / "docs" / "charts" / "chapters-light.svg").read_text(encoding="utf-8")
        self.assertIn(html.escape(charts.chapter_note(by[9])), svg)   # the chart's description, escaped as XML
        self.assertIn("PM/Found9/, ledger data/star9f_ledger.json", svg)

    def test_planted_edits_fail(self):
        for what, rel, edit in [
            ("a chart", "docs/charts/volumes-light.svg", lambda t: t.replace("proved", "proven", 1)),
            ("a region", "docs/HISTORY.md", lambda t: t.replace(" / ", " | ", 1)),
            ("the record", "data/progress.json", lambda t: bump(t, "vol1", "proved")),
            ("the roadmap", "data/roadmap.json", finish_a_task),
        ]:
            with self.subTest(what), tempfile.TemporaryDirectory() as d:
                r = self.scratch(Path(d))
                self.assertEqual(r.main(["--check"]), 0)
                path = Path(d) / rel
                text = path.read_text(encoding="utf-8")
                self.assertNotEqual(edit(text), text)
                path.write_text(edit(text), encoding="utf-8")
                self.assertEqual(r.main(["--check"]), 1)


if __name__ == "__main__":
    unittest.main()

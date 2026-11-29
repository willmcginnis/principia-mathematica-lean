"""The progress record, its history and its charts are what git and the data give, and nothing in them is
typed by hand.

data/progress.json is what scripts/progress.py measures at the commit it names; data/progress_history.json
is measured from git at each dated release of CHANGELOG.md (docs/HISTORY.md); the generated regions of
docs/PROGRESS.md are progress.py's at that commit; the charts of docs/charts/ and the regions that show them
are what scripts/render.py draws from those files and data/roadmap.json. `progress.py --check` and
`render.py --check` (steps of tests/run_all.sh) must pass, and each planted difference below must make
them fail: a number changed in the record, in a measured point of the history or in a generated region, a
figure entered for a release that cannot be measured (in a fixture where one release cannot), a release
added to CHANGELOG.md without measuring it, a release heading removed, two reordered, a heading with a
hyphen where its em dash goes, a record naming a commit outside HEAD's history, a file the record is
measured from changed in a commit after the record's (in a scratch clone), a file the measurement reads
left out of its INPUTS, a release that a committed history measured no longer measured (also when that
history is on a side branch a merge did not keep, in a scratch repository), and an edited chart, region or
data file. Only a file, or a field of a record in one, that the commit lacks makes a release not
measurable; any other error, of the script or of git, stops the measurement.

The history's commits are checked here independently of progress.py: each is the last commit of the
first-parent line under its release's heading and dated on or before the release's day; two cases an
external review measured are pinned (2026-10-13: 460 proved; 2026-10-15: 683 along PM's lines). In a
scratch repository, a release whose heading is corrected afterwards (its date, or a version added) keeps
its commit. The item lists that give the totals are read from the commit measured.

The counts of the standing checks in the record are counted from files (progress.checks()); here each
definition is compared with the check's own output for the working tree, so that a count cannot drift
from what the check does. And README.md, which changes only at a major milestone, must not carry the
record's routine figures where they could appear: in its regions generated from data/progress.json and in
its statement of where the figures are. Runs `lake env lean`, so the project must be built.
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


IDENTITY = {"GIT_AUTHOR_NAME": "test", "GIT_AUTHOR_EMAIL": "test@example.invalid",
            "GIT_COMMITTER_NAME": "test", "GIT_COMMITTER_EMAIL": "test@example.invalid"}


class Scratch:
    """A scratch git repository whose commits are made with a test identity and given dates (UTC)."""

    def __init__(self, path):
        self.path = Path(path)
        self.path.mkdir(parents=True)
        self.git("init", "-q", "-b", "main")

    def git(self, *args, day="2026-01-01"):
        env = {**IDENTITY, "PATH": os.environ.get("PATH", ""), "GIT_CONFIG_GLOBAL": os.devnull,
               "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_DATE": f"{day}T12:00:00+0000",
               "GIT_COMMITTER_DATE": f"{day}T12:00:00+0000"}
        return subprocess.run(["git", "-C", str(self.path), *args], check=True, capture_output=True, text=True,
                              env=env).stdout.strip()

    def commit(self, day, files):
        """A commit dated `day` with the files {path: text}; its hash."""
        for rel, text in files.items():
            (self.path / rel).parent.mkdir(parents=True, exist_ok=True)
            (self.path / rel).write_text(text, encoding="utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", f"at {day}", day=day)
        return self.git("rev-parse", "HEAD")


def changelog(*headings):
    """A CHANGELOG.md with these release headings, newest first."""
    return "# Changelog\n\n" + "".join(f"{h}\n\n- an entry\n\n" for h in headings)


def history_json(points):
    """A data/progress_history.json with these (version, date, measured) points."""
    return json.dumps({"points": [{"version": v, "date": d, "measured": m} for v, d, m in points]}) + "\n"


# The figures README.md must not state, read where they could appear: its regions that render.py writes from
# data/progress.json, and its statement of where the figures are. Numbers are read whole: 3,231 is one number,
# and a comma or a full stop after a number is punctuation; ✱-labels, link targets, code and the regions'
# generated stamp are not prose.
README_REGIONS = ("star9-own-method", "chart-volumes")
WHERE_THE_FIGURES_ARE = "**The current figures are on"


def readme_numbers(readme):
    parts = [readme.split(f"<!-- generated:{r}:start -->", 1)[1].split(f"<!-- generated:{r}:end -->", 1)[0]
             for r in README_REGIONS]
    parts.append(readme.split(WHERE_THE_FIGURES_ARE, 1)[1].split("\n\n", 1)[0])
    text = " ".join(parts)
    text = re.sub(r"<sub>.*?</sub>", " ", text, flags=re.S)
    text = re.sub(r'<[^>]*\balt="([^"]*)"[^>]*>', r" \1 ", text)   # an image: its alternative text
    text = re.sub(r"<[^>]+>", " ", text)
    text = re.sub(r"\]\([^)]*\)", "] ", text)                         # link targets
    text = re.sub(r"`[^`]*`", " ", text)                              # code
    text = re.sub(r"✱[\d·]+", " ", text)                              # proposition labels
    return {int(x.replace(",", "")) for x in re.findall(r"\d{1,3}(?:,\d{3})+(?!\d)|\d+", text)}


def routine_figures(record):
    """The record's figures that routine updates change: Vol I's counts, and those of each range not done."""
    v1 = record["vol1"]
    routine = {v1["stated"], v1["proved"], v1["followed"]}
    routine |= {c[k] for c in record["vol1_by_range"].values() if c["proved"] < c["assertions"]
                for k in ("stated", "proved", "followed") if c[k]}
    return routine


def routine_figures_in_readme(readme, record):
    return sorted(routine_figures(record) & readme_numbers(readme))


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
        """A fixture, not the real history (whose early releases may become measurable): the measurement of
        one release's commit is made to find a file missing, so that the release cannot be measured, and the
        committed history, which has figures for it, then differs from what git gives."""
        p = self.progress()
        pt = next(x for x in self.history["points"] if x["measured"])
        real = p.measure

        def measure(ref, lists=None):
            if ref == pt["commit"]:
                return {"measured": False, "reason": "planted"}
            return real(ref, lists)
        p.measure = measure
        problems = p.check()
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
        self.assertTrue(any("the release 99.0.0 — 2099-01-01, which the history" in x for x in problems), problems)

    def test_a_release_removed_or_reordered_fails(self):
        """The releases of CHANGELOG.md are compared, in order, with those the history was measured for, in
        both directions: a heading removed after the record, or two headings swapped, fails."""
        text = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
        self.assertEqual(text.count("\n## 2026-10-13\n"), 1)
        removed = text.replace("\n## 2026-10-13\n", "\n", 1)
        problems = self.progress(CHANGELOG=removed).check()
        self.assertTrue(any("2026-10-13, which CHANGELOG.md no longer has" in x for x in problems), problems)
        swapped = text.replace("\n## 2026-10-13\n", "\n## SWAP\n", 1).replace("\n## 2026-10-12\n", "\n## 2026-10-13\n", 1)
        swapped = swapped.replace("\n## SWAP\n", "\n## 2026-10-12\n", 1)
        self.assertNotEqual(swapped, text)
        problems = self.progress(CHANGELOG=swapped).check()
        self.assertTrue(any("in another order" in x for x in problems), problems)

    def test_a_heading_not_in_the_release_form_fails(self):
        """A release heading with a hyphen where the em dash goes is not read as a release; check() says so
        instead of leaving it out."""
        p = module("progress")
        self.assertEqual(p.unrecognised_headings((ROOT / "CHANGELOG.md").read_text(encoding="utf-8")), [])
        text = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
        first = re.search(r"^## .*$", text, re.M)
        changed = text[:first.start()] + "## 99.0.0 - 2099-01-01\n\n- planted\n\n" + text[first.start():]
        self.assertNotIn(("99.0.0", "2099-01-01"), p.releases(changed))
        problems = self.progress(CHANGELOG=changed).check()
        self.assertTrue(any("'## 99.0.0 - 2099-01-01'" in x and "not a release heading" in x for x in problems),
                        problems)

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
        """Only `Absent`, a file or a field the commit lacks, raised where it is read, makes a release not
        measurable, with its own message as the reason; any other error stops the measurement: a fault of the
        script (a KeyError of its own lookups, a TypeError) and a failed git command."""
        p = module("progress")

        def raising(e):
            def compute(lists=None):
                raise e
            return compute
        for e in (TypeError("planted"), KeyError("vol1")):
            p.compute = raising(e)
            with self.subTest(type(e).__name__), self.assertRaises(type(e)):
                p.measure("HEAD")
        p.compute = lambda lists=None: {}["vol1"]
        with self.assertRaises(KeyError):
            p.measure("HEAD")
        p.compute = raising(p.Absent("the commit has no file X, which the measurement reads"))
        self.assertEqual(p.measure("HEAD"), {"measured": False,
                                             "reason": "the commit has no file X, which the measurement reads"})
        p = module("progress")
        with self.assertRaises(subprocess.CalledProcessError):
            p.measure("0" * 40)   # no such commit: git fails, which is not a fact about a commit's files

    def test_absent_is_raised_where_a_file_or_field_is_read(self):
        """A file the commit lacks, read with LG, and a field a committed record lacks, read from `rows`, are
        `Absent`, with a reason in this script's words that names the file; the real history's reasons are
        such reasons, never git's own text."""
        p = module("progress")
        with self.assertRaises(p.Absent) as cm:
            p.LG("data/no_such_file.json")
        self.assertEqual(str(cm.exception), "the commit has no file data/no_such_file.json, which the "
                                            "measurement reads")
        row = p.rows("data/replay2_ledger.json")[0]
        with self.assertRaises(p.Absent) as cm:
            row["no_such_field"]
        self.assertEqual(str(cm.exception), "a record of data/replay2_ledger.json has no field 'no_such_field', "
                                            "which the measurement reads")
        self.assertIsNone(row.get("no_such_field"))
        for pt in self.history["points"]:
            if not pt["measured"]:
                with self.subTest(release=pt["date"]):
                    self.assertRegex(pt["reason"], r"^(the commit has no file \S+|a record of \S+ has no field "
                                                   r"'\w+'), which the measurement reads$|^no commit |^every commit ")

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

    def test_each_commit_is_chosen_by_its_rule(self):
        """Independently of progress.py's choice, from git: a "newest entry" commit is on the first-parent
        line, its CHANGELOG.md's newest release is the point's, it is dated on or before the release's date,
        and no later commit of the line through the record's commit is both; a "commit date" commit is the
        last of the line dated on or before the release's date, and the release is older than the first
        commit with a CHANGELOG.md. The dates are UTC days, as git records them."""
        release = re.compile(r"^## (?:(\d+\.\d+\.\d+) — )?(\d{4}-\d{2}-\d{2})[ \t]*$", re.M)
        env = {**os.environ, "TZ": "UTC"}
        through = self.history["meta"]["through_commit"]
        out = subprocess.run(["git", "log", "--first-parent", "--reverse", "--format=%H %cd",
                              "--date=format-local:%Y-%m-%d", through], cwd=ROOT, capture_output=True, text=True,
                             check=True, env=env).stdout.split("\n")
        line = [x.split(" ") for x in out if x]

        def rels(c):
            r = subprocess.run(["git", "show", f"{c}:CHANGELOG.md"], cwd=ROOT, capture_output=True, text=True)
            return [(v or None, d) for v, d in release.findall(r.stdout)] if r.returncode == 0 else None
        now = rels(through)
        every = [rels(c) for c, _ in line]

        def under(rel):
            # the commit's newest release; a heading since corrected stands for the one now at its place
            if not rel:
                return None
            if rel[0] in now:
                return rel[0]
            at = now[len(now) - len(rel)] if len(rel) <= len(now) else None
            return at if at not in rel else None
        heads = [under(rel) for rel in every]
        first_changelog = next(k for k, rel in enumerate(every) if rel is not None)
        for pt in self.history["points"]:
            if not pt["commit"]:
                continue
            with self.subTest(release=pt["date"]):
                k = [c for c, _ in line].index(pt["commit"])
                self.assertEqual(line[k][1], pt["commit_date"])
                self.assertLessEqual(pt["commit_date"], pt["date"])
                key = (pt["version"], pt["date"])
                if pt["rule"] == "newest entry":
                    self.assertEqual(heads[k], key)
                    later = [j for j in range(k + 1, len(line)) if heads[j] == key and line[j][1] <= pt["date"]]
                    self.assertEqual(later, [], "a later commit of the release, on or before its date")
                else:
                    self.assertEqual(pt["rule"], "commit date")
                    self.assertLess(pt["date"], line[first_changelog][1])
                    self.assertNotIn(key, heads)
                    self.assertFalse(k + 1 < len(line) and line[k + 1][1] <= pt["date"])

    def test_two_releases_measured_by_a_review(self):
        """An external review measured the trees of these two releases' days: 2026-10-13 has 460 assertions
        proved (✱22 and ✱23, committed on 2026-10-14 and listed under that release, are not counted), and
        2026-10-15 has 683 along PM's lines (the 11 proofs of 1b3c4e6, committed on 2026-10-16 and listed
        under that release, are not counted)."""
        pts = {(pt["version"], pt["date"]): pt for pt in self.history["points"]}
        self.assertTrue(pts[(None, "2026-10-13")]["commit"].startswith("672f6ab8"))
        self.assertEqual(pts[(None, "2026-10-13")]["vol1"]["proved"], 460)
        self.assertTrue(pts[(None, "2026-10-15")]["commit"].startswith("0ec7fd73"))
        self.assertEqual(pts[(None, "2026-10-15")]["vol1"]["followed"], 683)

    def test_a_corrected_heading_keeps_its_commit(self):
        """In a scratch repository: a release whose heading is corrected after a later release is written (its
        date, or a version added) is measured at the last commit made under its old heading and dated on or
        before its corrected date, not left without a commit; and a release whose every commit is dated after
        it is not measurable, with that reason."""
        with tempfile.TemporaryDirectory() as d:
            for what, old, new, expect in [
                ("a date corrected", "## 2026-01-10", "## 2026-01-01", "c2"),
                ("a version added", "## 2026-01-01", "## 0.1.0 — 2026-01-01", "c2"),
            ]:
                with self.subTest(what):
                    repo = Scratch(Path(d) / what.replace(" ", "-"))
                    c = {"c1": repo.commit("2026-01-01", {"CHANGELOG.md": changelog(old)}),
                         "c2": repo.commit("2026-01-01", {"CHANGELOG.md": changelog(old) + "more\n"}),
                         "c3": repo.commit("2026-01-02", {"CHANGELOG.md": changelog("## 2026-01-02", old)}),
                         "c4": repo.commit("2026-01-03", {"CHANGELOG.md": changelog("## 2026-01-02", new)})}
                    p = module("progress")
                    p.LEAN_GIT = str(repo.path)
                    p.measure = lambda ref, lists=None: {"measured": True, "vol1": {"at": ref}}
                    points = {pt["date"]: pt for pt in p.history("HEAD")["points"]}
                    self.assertEqual(points["2026-01-01"]["commit"], c[expect])
                    self.assertEqual(points["2026-01-01"]["rule"], "newest entry")
                    self.assertTrue(points["2026-01-01"]["measured"])
                    self.assertEqual(points["2026-01-02"]["commit"], c["c3"])
            repo = Scratch(Path(d) / "late")
            repo.commit("2026-01-02", {"CHANGELOG.md": changelog("## 2026-01-01")})
            p = module("progress")
            p.LEAN_GIT = str(repo.path)
            pt = p.history("HEAD")["points"][0]
            self.assertEqual((pt["commit"], pt["measured"]), (None, False))
            self.assertIn("dated after the release's date", pt["reason"])

    def test_a_history_on_a_merged_side_branch_is_read(self):
        """In a scratch repository: a release measured only in a side branch's committed history, which a
        merge did not keep, is still a measurement lost (git's history simplification would leave that
        commit out of `git log -- <path>`)."""
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            path = "data/progress_history.json"
            r1, r2 = (None, "2026-01-01"), (None, "2026-01-02")
            repo.commit("2026-01-01", {path: history_json([(*r1, True)]), "f": "a\n"})
            repo.git("checkout", "-q", "-b", "side")
            side = repo.commit("2026-01-02", {path: history_json([(*r1, True), (*r2, True)])})
            repo.git("checkout", "-q", "main")
            repo.commit("2026-01-02", {path: history_json([(*r1, True), (*r2, False)]), "f": "b\n"})
            repo.git("merge", "-q", "-s", "ours", "-m", "merge", "side", day="2026-01-03")
            simplified = repo.git("log", "--format=%H", "HEAD", "--", path).split()
            self.assertNotIn(side, simplified)
            p = module("progress")
            p.LEAN_GIT = str(repo.path)
            points = [{"version": None, "date": r1[1], "measured": True},
                      {"version": None, "date": r2[1], "measured": False}]
            self.assertEqual(p.lost_measurements(points), {r2: side})

    def test_the_item_lists_are_those_of_the_commit_measured(self):
        """The totals come from data/vol1_items.json at the commit measured, not from the working tree: in a
        scratch clone, a commit that makes one assertion of the list a definition changes the total at that
        commit and only there."""
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True,
                              check=True).stdout.strip()
        with tempfile.TemporaryDirectory() as d:
            clone = Path(d) / "clone"
            subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", str(ROOT), str(clone)], check=True)
            subprocess.run(["git", "-C", str(clone), "checkout", "-q", "--detach", head], check=True)
            items = json.loads((clone / "data" / "vol1_items.json").read_text(encoding="utf-8"))
            k = next(k for k, x in enumerate(items) if x["cat"] == "assertion" and x["range"] == "60-97")
            items[k]["cat"] = "Df"
            (clone / "data" / "vol1_items.json").write_text(json.dumps(items, ensure_ascii=False, indent=1) + "\n",
                                                           encoding="utf-8")
            env = {**IDENTITY, "PATH": os.environ.get("PATH", "")}
            subprocess.run(["git", "-C", str(clone), "commit", "-q", "-am", "planted"], check=True, env=env)
            p = module("progress")
            p.LEAN_GIT = str(clone)
            p.LEAN_REF = "HEAD"
            self.assertEqual(p.compute()["vol1"]["assertions"], self.record["vol1"]["assertions"] - 1)
            p.LEAN_REF = head
            self.assertEqual(p.compute()["vol1"]["assertions"], self.record["vol1"]["assertions"])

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
        self.assertEqual(routine_figures_in_readme(readme, self.record), [],
                         "README.md states a figure that routine updates change; it belongs on docs/PROGRESS.md")

    def test_a_routine_figure_in_the_readme_is_found(self):
        """The same check on copies of README.md: a routine figure followed by a comma or a full stop in a
        region generated from the record, or in the statement of where the figures are, is found; a number in
        a ✱-label is not a figure; and a figure in the README's permanent prose (the 188 ✱2–✱5 proofs) does
        not trip the check when a routine count comes to equal it."""
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        v1 = self.record["vol1"]
        proved = v1["proved"]
        for where in ("<!-- generated:star9-own-method:start -->\n", WHERE_THE_FIGURES_ARE):
            for after in (",", ".", ""):
                with self.subTest(where=where.strip(), after=after):
                    planted = readme.replace(where, f"{where}{proved}{after} ", 1)
                    self.assertIn(proved, routine_figures_in_readme(planted, self.record))
        planted = readme.replace("<!-- generated:star9-own-method:start -->\n",
                                 f"<!-- generated:star9-own-method:start -->\n✱9·{proved} ", 1)
        self.assertEqual(routine_figures_in_readme(planted, self.record), [])
        self.assertIn("Of the 188 ✱2–✱5 proofs", readme)
        record = copy.deepcopy(self.record)
        record["vol1_by_range"]["✱9–✱14"]["proved"] = 188
        self.assertEqual(routine_figures_in_readme(readme, record), [])
        self.assertIn(3231, readme_numbers(readme.replace(WHERE_THE_FIGURES_ARE, WHERE_THE_FIGURES_ARE + " 3,231", 1)))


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

"""The progress record, its history and its charts are what git and the data give, and nothing in them is
typed by hand.

data/progress.json is what scripts/progress.py measures at the commit it names; data/progress_history.json
gives each dated release of CHANGELOG.md a commit that it stores and keeps (docs/HISTORY.md); the generated
regions of docs/PROGRESS.md are progress.py's at that commit; the charts of docs/charts/ and the regions that
show them are what scripts/render.py draws from those files and data/roadmap.json. `progress.py --check` and
`render.py --check` (steps of tests/run_all.sh) must pass, and each planted difference below must make
them fail: a number changed in the record, in a measured point of the history or in a generated region, a
figure entered for a release that cannot be measured (in a fixture where one release cannot), a release
added to CHANGELOG.md without measuring it (also under a heading indented by a space), a record naming a
commit outside HEAD's history, a file the record is measured from changed in a commit after the record's
(in a scratch clone), a file the measurement reads left out of its INPUTS, a release that a committed
history measured no longer measured (also when that history is on a side branch a merge did not keep, in a
scratch repository) or no longer in the history with nothing to say what became of it, a history that
cannot be continued, and an edited chart, region (README.md's included) or data file. CHANGELOG.md's
releases are compared with the history's, a heading removed, two swapped, one added and one with a hyphen
where its em dash goes, at the margin or indented, in a scratch repository. Only a file, or a field of a
record in one, that the commit lacks makes a release not measurable; any other error, of the script or of
git, stops the measurement.

The history's commits are checked here independently of progress.py (`selection_errors`): for every row,
the candidates are the commits of the first-parent line whose CHANGELOG.md's newest heading is the row's
release (or a heading the "renamed" table takes to it) and that are dated, in UTC, on or before its date; a
row without a commit is right only when it has none, a row's commit must qualify, and the newest release's
must be the last candidate that descends from it. Two cases an external review measured are pinned
(2026-10-13: 460 proved; 2026-10-15: 683 proofs compared with PM), and every commit the history committed at the
record's commit stored is kept. In scratch repositories: a stored commit is kept and only the newest
release's moves; a branch landed by a merge commit or by a fast-forward keeps its measurement; a newest
release with no qualifying commit is recorded as not measurable and passes these checks; any change to the
headings stored (one corrected, one replaced in its place, one deleted, one heading given to a different
release) stops the history until the "renamed" table states it, nothing being inferred, and a corrected
heading then keeps its commit; a stored commit that is no longer an ancestor stops it too. The item lists
that give the totals are read from the commit measured. In a scratch clone, an update at a commit whose
docs/STAR9_READINGS.md predates the summary row of what each reading derives by any route takes that row
from the rule uses, and an update stopped by a summary table it cannot read leaves every file it writes
as it was.

The counts of the standing checks in the record are counted from files (progress.checks()); here each
definition is compared with the check's own output for the working tree, so that a count cannot drift
from what the check does. Vol II's assertion total and proved share are null. And README.md, which changes
only at a major milestone: its regions are render.py's (checked by `render.py --check`), and its paragraph
on where the figures are is pinned here, word for word, with each thing it names tied to the record's field
it is generated from. Runs `lake env lean`, so the project must be built.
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
        self.git("config", "gc.auto", "0")
        self.git("config", "maintenance.auto", "false")
        self.n = 0

    def git(self, *args, day="2026-01-01"):
        env = {**IDENTITY, "PATH": os.environ.get("PATH", ""), "GIT_CONFIG_GLOBAL": os.devnull,
               "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_DATE": f"{day}T12:00:00+0000",
               "GIT_COMMITTER_DATE": f"{day}T12:00:00+0000"}
        return subprocess.run(["git", "-C", str(self.path), *args], check=True, capture_output=True, text=True,
                              env=env).stdout.strip()

    def commit(self, day, files):
        """A commit dated `day` with the files {path: text} (and a file of its own, so that every commit changes
        something and no two branches change the same one); its hash."""
        self.n += 1
        for rel, text in {**files, f"commits/{self.n}": f"{day}\n"}.items():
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


def stubbed(repo):
    """progress.py as a module, working in the scratch repository `repo`, with every commit measurable and
    measured as one assertion stated, proved and followed (what is measured is not what these tests are
    about)."""
    p = module("progress")
    p.LEAN_GIT = str(repo.path)
    p.measure = lambda ref, lists=None: {"measured": True, "vol1": {"stated": 1, "proved": 1, "followed": 1},
                                         "by_range": {}}
    return p


def refresh(repo, p, day):
    """What `progress.py --update` and the record commit after it do, in a scratch repository: the history
    through HEAD, written to data/progress_history.json and committed, dated `day`; (history, record commit)."""
    h = p.history("HEAD")
    return h, repo.commit(day, {"data/progress_history.json": p.dumps(h)})


# The last commit of the first-parent line whose docs/STAR9_READINGS.md has no summary row of what each
# reading derives without an exchange rule, by any route (the row came with the separate derivation of ✱9·31).
OLD_SUMMARY_TABLE = "ae7b8bbfe7abab29aef58accfa58733392ec9042"


def by_name(h):
    return {name_of(pt["version"], pt["date"]): pt for pt in h["points"]}


# ---------------------------------------------------------------- the history's rules, checked without progress.py

# A release heading of CHANGELOG.md, indented by up to three spaces as a Markdown heading may be.
RELEASE_HEADING = re.compile(r"^ {0,3}## (?:(\d+\.\d+\.\d+) — )?(\d{4}-\d{2}-\d{2})[ \t]*$", re.M)


def name_of(version, date):
    return f"{version} — {date}" if version else date


def git_in(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=True,
                          env={**os.environ, "TZ": "UTC", "LC_ALL": "C"}).stdout


def is_ancestor(repo, a, b):
    return subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", a, b],
                          capture_output=True).returncode == 0


def rule_errors(history):
    """Why the points of a data/progress_history.json do not each carry a rule it states and either figures
    in order or a reason ([] if they do). A release without a commit, the newest included, is not measured
    and has a reason."""
    errs = []
    for pt in history["points"]:
        name = name_of(pt["version"], pt["date"])
        if pt["rule"] not in history["meta"]["rules"]:
            errs.append(f"{name}: the rule {pt['rule']!r} is not one the file states")
        if pt["measured"]:
            v = pt.get("vol1", {})
            if "reason" in pt:
                errs.append(f"{name}: measured, with a reason")
            if not v.get("followed", 0) <= v.get("proved", 0) <= v.get("stated", 0):
                errs.append(f"{name}: figures out of order: {v}")
        else:
            if not pt.get("reason"):
                errs.append(f"{name}: not measured, with no reason")
            if "vol1" in pt:
                errs.append(f"{name}: not measured, with figures")
        if pt["commit"] is None and pt["measured"]:
            errs.append(f"{name}: measured at no commit")
    return errs


def selection_errors(repo, history):
    """Why the commits of `history` (a data/progress_history.json) do not follow its rules in the repository
    `repo`, worked out from git without progress.py ([] if they do). For every row, the candidates: the
    commits of the first-parent line through the commit the history runs through whose CHANGELOG.md's newest
    heading is the row's release, or a heading the history's "renamed" table takes to it, and that are dated,
    in UTC, on or before the release's date. A row without a commit is right only when it has no candidates
    (and, for a release older than the first commit with a CHANGELOG.md, no commit before that one is dated
    on or before it); a row's commit must be an ancestor of the commit the history runs through, by any
    parent, dated as recorded, and qualify by its rule: by "newest entry", its CHANGELOG.md's newest heading
    stands for the release and the commit is dated on or before that heading's date (the release's own,
    unless the heading has since been corrected); by "commit date", it is a commit of the line before the
    first CHANGELOG.md dated on or before the release's date (or a corrected heading's), and the last such
    while the heading is uncorrected. The newest release's commit must be the last candidate that descends
    from it, unless CHANGELOG.md has an entry under "## Unreleased". Commits stored earlier are not required to be the last candidate: they are kept."""
    through = history["meta"]["through_commit"]
    renamed = history.get("renamed", {})
    fmt = ["--date=format-local:%Y-%m-%d"]
    line = [x.split(" ") for x in git_in(repo, "log", "--first-parent", "--reverse", "--format=%H %cd", *fmt,
                                          through).split("\n") if x]
    now = [name_of(v or None, d) for v, d in RELEASE_HEADING.findall(git_in(repo, "show", f"{through}:CHANGELOG.md"))]

    def newest(c):
        """The newest release heading of c's CHANGELOG.md, as named; None without one or without the file."""
        r = subprocess.run(["git", "-C", str(repo), "show", f"{c}:CHANGELOG.md"], capture_output=True, text=True)
        m = RELEASE_HEADING.search(r.stdout) if r.returncode == 0 else None
        return name_of(m.group(1), m.group(2)) if m else None

    def has_changelog(c):
        return subprocess.run(["git", "-C", str(repo), "cat-file", "-e", f"{c}:CHANGELOG.md"],
                              capture_output=True).returncode == 0

    def stands_for(h):
        seen = set()
        while h is not None and h not in now:
            if h in seen or h not in renamed:
                return None
            seen.add(h)
            h = renamed[h]
        return h

    under = [stands_for(newest(c)) for c, _ in line]
    first = next((k for k, (c, _) in enumerate(line) if has_changelog(c)), None)
    ancestors = set(git_in(repo, "rev-list", through).split())
    errs = []
    if [name_of(pt["version"], pt["date"]) for pt in history["points"]] != list(reversed(now)):
        errs.append("the points are not CHANGELOG.md's releases, oldest first")
    for pt in history["points"]:
        name, c = name_of(pt["version"], pt["date"]), pt["commit"]
        candidates = [line[k][0] for k, (_, d) in enumerate(line) if under[k] == name and d <= pt["date"]]
        older = first is not None and pt["date"] < line[first][1] and name not in under
        if c is None:
            if candidates:
                errs.append(f"{name}: no commit, but {candidates[-1][:7]} qualifies")
            if older and any(d <= pt["date"] for _, d in line[:first]):
                errs.append(f"{name}: no commit, but a commit before the first CHANGELOG.md is dated on or before it")
            if not pt.get("reason"):
                errs.append(f"{name}: no commit and no reason")
            continue
        if c not in ancestors:
            errs.append(f"{name}: {c[:7]} is not an ancestor of {through[:7]}")
            continue
        day = git_in(repo, "log", "-1", "--format=%cd", *fmt, c).strip()
        if pt["commit_date"] != day:
            errs.append(f"{name}: {c[:7]} is dated {day}, recorded as {pt['commit_date']}")
        # the headings that stand for this release: its own, and those the "renamed" table takes to it (a
        # commit stored under a heading since corrected qualified by that heading's date, and is kept)
        aliases = [n for n in renamed if stands_for(n) == name]
        if pt["rule"] == "newest entry":
            made_under = newest(c)
            if stands_for(made_under) != name:
                errs.append(f"{name}: the newest heading of {c[:7]}'s CHANGELOG.md is not this release's")
            elif day > made_under[-10:]:
                errs.append(f"{name}: {c[:7]} is dated {day}, after the date of the heading it was made under, "
                            f"{made_under}")
            above = RELEASE_HEADING.split(git_in(repo, "show", f"{through}:CHANGELOG.md"))[0]
            if name == now[0] and not above.partition("## Unreleased")[2].strip():
                later = [x for x in candidates if x != c and is_ancestor(repo, c, x)]
                if later:
                    errs.append(f"{name}: the newest release, but {later[-1][:7]}, a later candidate descending "
                                f"from {c[:7]}, qualifies")
        elif pt["rule"] == "commit date":
            k = next((k for k, (x, _) in enumerate(line) if x == c), None)
            if not older:
                errs.append(f"{name}: by commit date, but the release is not older than the first CHANGELOG.md "
                            "or is some commit's newest heading")
            elif k is None or k >= first:
                errs.append(f"{name}: {c[:7]} is not a commit of the first-parent line before the first CHANGELOG.md")
            elif day > max([pt["date"]] + [n[-10:] for n in aliases]):
                errs.append(f"{name}: {c[:7]} is dated {day}, after the release's date and those of the headings "
                            "the \"renamed\" table takes to it")
            elif not aliases and k + 1 < first and line[k + 1][1] <= pt["date"]:
                errs.append(f"{name}: a later commit of the line before the first CHANGELOG.md is dated on or "
                            "before the release")
        else:
            errs.append(f"{name}: unknown rule {pt['rule']!r}")
    return errs


# ---------------------------------------------------------------- README.md's paragraph on where the figures are

# Hand-written, and pinned here word for word (whitespace aside): it says where each kind of figure is and
# states none. Each thing it says those pages give is a generated part of the page (its start marker), made
# from fields of the record (data/progress.json) or of its history (data/progress_history.json).
COVERAGE_PARAGRAPH = (
    "**The current figures are on [docs/PROGRESS.md](docs/PROGRESS.md)**: by volume, range, part and chapter "
    "of PM, what the standing checks cover, and what is not yet done; how they grew, release by release, is on "
    "[docs/HISTORY.md](docs/HISTORY.md). Those pages and the charts take each routine update; this page changes "
    "only at a major milestone ([docs/MAINTAINING.md](docs/MAINTAINING.md)).")
COVERAGE_PARTS = [
    ("by volume", "docs/PROGRESS.md", "<!-- progress:start -->", "record", ("vol1", "vol2", "vol3")),
    ("range", "docs/PROGRESS.md", "<!-- progress:start -->", "record", ("vol1_by_range",)),
    ("part", "docs/PROGRESS.md", "<!-- progress-parts:start -->", "record", ("vol1_by_chapter",)),
    ("chapter", "docs/PROGRESS.md", "<!-- progress:start -->", "record", ("vol1_by_chapter",)),
    ("what the standing checks cover", "docs/PROGRESS.md", "<!-- generated:checks-table:start -->", "record",
     ("checks",)),
    ("what is not yet done", "docs/PROGRESS.md", "<!-- progress:start -->", "record", ("milestones",)),
    ("release by release", "docs/HISTORY.md", "<!-- generated:history-table:start -->", "history", ("points",)),
]


def coverage_paragraph_errors(readme):
    """Why README.md's paragraph on where the figures are is not the pinned one ([] if it is)."""
    start = readme.find("**The current figures are on")
    if start < 0:
        return ["README.md has no paragraph beginning '**The current figures are on'"]
    paragraph = readme[start:].split("\n\n", 1)[0]
    if " ".join(paragraph.split()) != " ".join(COVERAGE_PARAGRAPH.split()):
        return [f"README.md's paragraph on where the figures are differs from the pinned one: {paragraph!r}"]
    return []

def opening_count_errors(readme, record):
    """Why the count of proved assertions in README.md's opening is not the record's ([] if it is)."""
    want = f"The main system [proves {record['vol1']['proved']:,}](docs/PROGRESS.md) of the {record['vol1']['assertions']:,} numbered assertions of Volume I"
    opening = " ".join(readme.split("\n## ", 1)[0].split())
    return [] if want in opening else [f"README.md's opening does not say {want!r}"]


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
        """A release added to CHANGELOG.md and not measured fails, its heading at the margin or indented by a
        space (a Markdown heading all the same, so read as a release)."""
        text = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
        first = RELEASE_HEADING.search(text)   # the newest release heading, however it is indented
        for indent in ("", " "):
            with self.subTest(indent=len(indent)):
                changed = text[:first.start()] + f"{indent}## 99.0.0 — 2099-01-01\n\n- planted\n\n" + text[first.start():]
                problems = self.progress(CHANGELOG=changed).check()
                self.assertTrue(any("the release 99.0.0 — 2099-01-01, which the history" in x for x in problems),
                                problems)

    def test_releases_are_compared_with_the_history(self):
        """In a scratch repository whose commit has three releases: CHANGELOG.md compared with that commit's,
        in both directions and in order (changelog_problems, a part of check()). As committed it passes; a
        heading removed, two swapped, one added (also indented by a space) and one with a hyphen where its em
        dash goes (indented by three spaces) each fail."""
        rels = ("## 2026-01-03", "## 2026-01-02", "## 2026-01-01")
        cases = [
            ("as committed", changelog(*rels), None),
            ("a heading removed", changelog(rels[0], rels[2]), "2026-01-02, which CHANGELOG.md no longer has"),
            ("two swapped", changelog(rels[1], rels[0], rels[2]), "in another order"),
            ("one added", changelog("## 2026-01-04", *rels), "has the release 2026-01-04, which the history"),
            ("one added, indented", changelog(" ## 0.1.0 — 2026-01-04", *rels),
             "has the release 0.1.0 — 2026-01-04, which the history"),
            ("a hyphen, indented", changelog("   ## 0.1.0 - 2026-01-04", *rels), "not a release heading"),
        ]
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            c = repo.commit("2026-01-03", {"CHANGELOG.md": changelog(*rels)})
            for what, text, expect in cases:
                with self.subTest(what):
                    p = self.progress(CHANGELOG=text)
                    p.LEAN_GIT = str(repo.path)
                    problems = p.changelog_problems(c)
                    if expect is None:
                        self.assertEqual(problems, [])
                    else:
                        self.assertTrue(any(expect in x for x in problems), problems)

    def test_a_heading_not_in_the_release_form_fails(self):
        """A release heading with a hyphen where the em dash goes is not read as a release; check() says so
        instead of leaving it out. Indented by up to three spaces it is found the same; four make it code."""
        p = module("progress")
        self.assertEqual(p.unrecognised_headings((ROOT / "CHANGELOG.md").read_text(encoding="utf-8")), [])
        text = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
        first = RELEASE_HEADING.search(text)   # the newest release heading, however it is indented
        changed = text[:first.start()] + "## 99.0.0 - 2099-01-01\n\n- planted\n\n" + text[first.start():]
        self.assertNotIn(("99.0.0", "2099-01-01"), p.releases(changed))
        problems = self.progress(CHANGELOG=changed).check()
        self.assertTrue(any("'## 99.0.0 - 2099-01-01'" in x and "not a release heading" in x for x in problems),
                        problems)
        for indent, found in ((" ", True), ("   ", True), ("    ", False)):
            with self.subTest(indent=len(indent)):
                planted = text[:first.start()] + f"{indent}## 99.0.0 - 2099-01-01\n\n- planted\n\n" + text[first.start():]
                self.assertEqual(p.unrecognised_headings(planted), [f"{indent}## 99.0.0 - 2099-01-01"] if found else [])
                planted = text[:first.start()] + f"{indent}## 99.0.0 — 2099-01-01\n\n- planted\n\n" + text[first.start():]
                self.assertEqual(("99.0.0", "2099-01-01") in p.releases(planted), found)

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
            # git may start maintenance in the background after a commit; it would still be writing
            # when the scratch directory is removed
            for key, value in (("gc.auto", "0"), ("maintenance.auto", "false")):
                subprocess.run(["git", "-C", str(clone), "config", key, value], check=True)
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

    def test_an_update_that_stops_and_one_at_an_older_table(self):
        """In a scratch clone. A commit whose summary table has neither the row of what each reading derives
        by any route nor the older table's "not derived": `progress.py --update` stops, and
        data/progress.json, data/progress_history.json and docs/PROGRESS.md are as they were (each text is
        computed before any file is opened for writing). Then `--ref OLD_SUMMARY_TABLE --update`, whose table
        predates that row, writes a record naming that commit, the row taken from the row of results whose
        proofs use the rule: 27 under A, 27 in C and in L, whose proofs of ✱9·31 then used it, 28 under B."""
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True,
                              check=True).stdout.strip()
        written = ("data/progress.json", "data/progress_history.json", "docs/PROGRESS.md")
        with tempfile.TemporaryDirectory() as d:
            clone = Path(d) / "clone"
            subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", str(ROOT), str(clone)], check=True)
            for key, value in (("gc.auto", "0"), ("maintenance.auto", "false")):
                subprocess.run(["git", "-C", str(clone), "config", key, value], check=True)
            subprocess.run(["git", "-C", str(clone), "checkout", "-q", "--detach", head], check=True)

            def update(*args):
                p = subprocess.run([sys.executable, str(clone / "scripts" / "progress.py"), "--update", *args],
                                   cwd=clone, capture_output=True, text=True, timeout=600)
                return p.returncode, p.stdout + p.stderr

            page = clone / "docs" / "STAR9_READINGS.md"
            text = page.read_text(encoding="utf-8")
            broken = re.sub(r"(?m)^\| [^|\n]*derived without an exchange rule, by any route[^\n]*\n", "", text)
            self.assertNotEqual(broken, text)
            page.write_text(broken, encoding="utf-8")
            subprocess.run(["git", "-C", str(clone), "commit", "-q", "-am", "planted"], check=True,
                           env={**IDENTITY, "PATH": os.environ.get("PATH", "")})
            before = {f: (clone / f).read_bytes() for f in written}
            code, out = update()
            self.assertNotEqual(code, 0, out)
            self.assertIn("has no one summary table", out)
            self.assertEqual({f: (clone / f).read_bytes() for f in written}, before)

            subprocess.run(["git", "-C", str(clone), "checkout", "-q", "--detach", head], check=True)
            subprocess.run(["git", "-C", str(clone), "restore", "--source", OLD_SUMMARY_TABLE,
                            "--worktree", "--", "data/progress_history.json"], check=True)
            code, out = update("--ref", OLD_SUMMARY_TABLE)
            self.assertEqual(code, 0, out)
            record = json.loads((clone / "data" / "progress.json").read_text(encoding="utf-8"))
            self.assertEqual(record["meta"]["commit"], OLD_SUMMARY_TABLE)
            self.assertEqual({r["reading"]: (r["derived"], r["derived_without_rule"])
                              for r in record["star9_own_method"]["readings"]},
                             {"A": (27, 27), "C": (28, 27), "L": (28, 27), "B": (28, 28)})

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
        renamed = self.history["renamed"]
        self.assertEqual(p.lost_measurements(self.history["points"], renamed), {})
        self.assertEqual(p.unaccounted_releases(self.history["points"], renamed), {})
        h = copy.deepcopy(self.history)
        point = next(pt for pt in h["points"] if pt["measured"])
        for k in ("vol1", "by_range"):
            point.pop(k)
        point.update({"measured": False, "reason": "planted"})
        lost = p.lost_measurements(h["points"], renamed)
        self.assertIn((point["version"], point["date"]), lost)
        problems = self.progress(HISTORY=json.dumps(h, ensure_ascii=False, indent=1) + "\n").check()
        self.assertTrue(any("no longer measures the release" in x and point["date"] in x for x in problems),
                        problems)

    def test_a_release_gone_from_the_history_is_accounted_for(self):
        """In a scratch repository whose committed history measures two releases: a release that a committed
        history measured and that is no longer in the history (its heading changed) must be accounted for by
        the "renamed" table: without an entry it is reported, and it alone; taken to its heading now, it is lost
        only if that release is not measured; marked null (removed), it is neither. And check() reports such a
        release, on a copy of the real history with one heading changed and its table as committed."""
        p = module("progress")
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            repo.commit("2026-01-02", {"data/progress_history.json": history_json([(None, "2026-01-01", True),
                                                                                   (None, "2026-01-02", True)])})
            p.LEAN_GIT = str(repo.path)
            old, new = (None, "2026-01-01"), (None, "2025-12-31")
            points = [{"version": None, "date": new[1], "measured": True},
                      {"version": None, "date": "2026-01-02", "measured": True}]
            self.assertEqual(list(p.unaccounted_releases(points, {})), [old])
            self.assertEqual(p.lost_measurements(points, {}), {})
            table = {"2026-01-01": "2025-12-31"}
            self.assertEqual((p.unaccounted_releases(points, table), p.lost_measurements(points, table)), ({}, {}))
            points[0].update({"measured": False, "reason": "planted"})
            self.assertEqual(list(p.lost_measurements(points, table)), [new])
            removed = {"2026-01-01": None}
            self.assertEqual((p.unaccounted_releases(points, removed), p.lost_measurements(points, removed)),
                             ({}, {}))
        p = module("progress")
        h = copy.deepcopy(self.history)
        point = next(pt for pt in h["points"] if pt["measured"])
        planted = p.release_name((point["version"], point["date"]))
        point["date"] = "1900-01-01"
        problems = self.progress(HISTORY=json.dumps(h, ensure_ascii=False, indent=1) + "\n").check()
        self.assertTrue(any(f"no longer has the release {planted}, which" in x and "does not say what became of it"
                            in x for x in problems), problems)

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
        """The history's points are CHANGELOG.md's releases at the commit it runs through, oldest first, each
        with a rule the file states and either figures in order or a reason (rule_errors); a release with no
        commit, the newest included, is not measured and says why."""
        p = module("progress")
        through = self.history["meta"]["through_commit"]
        self.assertEqual(through, self.record["meta"]["commit"])
        changelog_text = subprocess.run(["git", "show", f"{through}:CHANGELOG.md"], cwd=ROOT, capture_output=True,
                                        text=True, check=True).stdout
        self.assertEqual([(pt["version"], pt["date"]) for pt in self.history["points"]],
                         list(reversed(p.releases(changelog_text))))
        self.assertEqual(rule_errors(self.history), [])
        planted = copy.deepcopy(self.history)
        planted["points"][0]["reason"] = "planted"
        planted["points"][0]["measured"] = True
        planted["points"][0]["vol1"] = {"stated": 1, "proved": 2, "followed": 0}
        self.assertTrue(rule_errors(planted))

    def test_each_commit_is_chosen_by_its_rule(self):
        """Independently of progress.py's choice, from git (selection_errors): every row's candidates, null
        rows included."""
        self.assertEqual(selection_errors(ROOT, self.history), [])

    def test_stored_commits_are_kept(self):
        """Every release that the history committed at the record's commit gave a commit keeps it, under its
        heading or the one the "renamed" table takes it to (none, if the table marks it removed); the newest
        release's may only have moved to a commit that descends from it."""
        through = self.history["meta"]["through_commit"]
        stored = json.loads(git_in(ROOT, "show", f"{through}:data/progress_history.json"))
        before = {name_of(pt["version"], pt["date"]): pt["commit"] for pt in stored["points"] if pt["commit"]}
        now = by_name(self.history)
        renamed = self.history["renamed"]
        newest = name_of(self.history["points"][-1]["version"], self.history["points"][-1]["date"])
        self.assertTrue(before)
        for name, c in before.items():
            seen = set()
            while name not in now and name in renamed and name not in seen:
                seen.add(name)
                name = renamed[name]
            if name is None:
                continue   # removed, as the table states
            with self.subTest(release=name):
                self.assertIn(name, now)
                if name == newest:
                    self.assertTrue(is_ancestor(ROOT, c, now[name]["commit"]), (c, now[name]["commit"]))
                else:
                    self.assertEqual(now[name]["commit"], c)

    def test_two_releases_measured_by_a_review(self):
        """An external review measured the trees of these two releases' days: 2026-10-13 has 460 assertions
        proved (✱22 and ✱23, committed on 2026-10-14 and listed under that release, are not counted), and
        2026-10-15 has 683 proofs compared with PM (the 11 proofs of 1b3c4e6, committed on 2026-10-16 and listed
        under that release, are not counted)."""
        pts = {(pt["version"], pt["date"]): pt for pt in self.history["points"]}
        self.assertTrue(pts[(None, "2026-10-13")]["commit"].startswith("672f6ab8"))
        self.assertEqual(pts[(None, "2026-10-13")]["vol1"]["proved"], 460)
        self.assertTrue(pts[(None, "2026-10-15")]["commit"].startswith("0ec7fd73"))
        self.assertEqual(pts[(None, "2026-10-15")]["vol1"]["followed"], 683)

    def test_a_stored_commit_is_kept_and_only_the_newest_moves(self):
        """In a scratch repository, refreshed as --update and its record commit would: the newest release's
        commit moves to the last commit of its day that descends from it; once a newer heading appears it is
        frozen, although git alone, without the stored history, would now choose a later commit of that day."""
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            p = stubbed(repo)
            c1 = repo.commit("2026-01-01", {"CHANGELOG.md": changelog("## 2026-01-01")})
            h, _ = refresh(repo, p, "2026-01-01")
            self.assertEqual(by_name(h)["2026-01-01"]["commit"], c1)
            c3 = repo.commit("2026-01-01", {"work": "more\n"})
            h, r4 = refresh(repo, p, "2026-01-01")
            self.assertEqual(by_name(h)["2026-01-01"]["commit"], c3)      # the newest moves
            c5 = repo.commit("2026-01-02", {"CHANGELOG.md": changelog("## 2026-01-02", "## 2026-01-01")})
            h, r6 = refresh(repo, p, "2026-01-02")
            self.assertEqual(by_name(h)["2026-01-01"]["commit"], c3)      # frozen: r4 is not taken
            self.assertEqual(by_name(h)["2026-01-02"]["commit"], c5)
            self.assertEqual(selection_errors(repo.path, h), [])
            repo.commit("2026-01-03", {"work": "the next day\n"})
            h = p.history("HEAD")
            self.assertEqual(by_name(h)["2026-01-01"]["commit"], c3)
            self.assertEqual(by_name(h)["2026-01-02"]["commit"], r6)      # the last of its day, from c5
            self.assertEqual(selection_errors(repo.path, h), [])
            self.assertEqual(rule_errors(h), [])
            p.stored_history = lambda ref: None                           # git alone
            self.assertEqual(by_name(p.history("HEAD"))["2026-01-01"]["commit"], r4)

    def test_work_for_the_next_release_is_not_counted_for_the_last(self):
        """In a scratch repository: an entry under "## Unreleased" freezes the newest release's commit on its own day; an
        empty "## Unreleased" does not."""
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            p = stubbed(repo)
            released = changelog("## 2026-01-01")
            repo.commit("2026-01-01", {"CHANGELOG.md": released})
            refresh(repo, p, "2026-01-01")
            c2 = repo.commit("2026-01-01", {"CHANGELOG.md": released.replace("\n## ", "\n## Unreleased\n\n## ", 1)})
            h, _ = refresh(repo, p, "2026-01-01")
            self.assertEqual(by_name(h)["2026-01-01"]["commit"], c2)
            repo.commit("2026-01-01", {"CHANGELOG.md": released.replace("\n## ", "\n## Unreleased\n\n- new\n\n## ", 1)})
            h, _ = refresh(repo, p, "2026-01-01")
            self.assertEqual(by_name(h)["2026-01-01"]["commit"], c2)
            self.assertEqual(selection_errors(repo.path, h), [])

    def test_a_newest_release_with_no_qualifying_commit(self):
        """In a scratch repository: a heading of 2026-11-30 first committed on 2026-12-01 (UTC) gives the newest
        release no commit; it is recorded as not measurable, with the reason, and passes rule_errors and
        selection_errors, whose candidate set for it is empty."""
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            p = stubbed(repo)
            repo.commit("2026-11-29", {"CHANGELOG.md": changelog("## 2026-11-29")})
            refresh(repo, p, "2026-11-29")
            repo.commit("2026-12-01", {"CHANGELOG.md": changelog("## 2026-11-30", "## 2026-11-29")})
            h = p.history("HEAD")
            pt = h["points"][-1]
            self.assertEqual((pt["date"], pt["commit"], pt["measured"]), ("2026-11-30", None, False))
            self.assertIn("dated after the release's date", pt["reason"])
            self.assertEqual(rule_errors(h), [])
            self.assertEqual(selection_errors(repo.path, h), [])

    def test_the_selection_check_fails_on_a_wrong_choice(self):
        """selection_errors itself, on copies of a scratch history: a row given no commit where one qualifies,
        a commit that does not qualify (another release's; one of the release's own heading dated after its
        day), a commit date misrecorded, and a newest release held at an earlier commit than the last that
        descends from it each fail it."""
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            p = stubbed(repo)
            c1 = repo.commit("2026-01-01", {"CHANGELOG.md": changelog("## 2026-01-01")})
            refresh(repo, p, "2026-01-01")
            late = repo.commit("2026-01-02", {"work": "under the old heading, the next day\n"})
            c3 = repo.commit("2026-01-02", {"CHANGELOG.md": changelog("## 2026-01-02", "## 2026-01-01")})
            repo.commit("2026-01-02", {"work": "more\n"})
            h = p.history("HEAD")
            self.assertEqual(selection_errors(repo.path, h), [])
            for what, edit, fragment in [
                ("no commit where one qualifies", lambda pts: pts[0].update(commit=None, commit_date=None),
                 "qualifies"),
                ("another release's commit", lambda pts: pts[0].update(commit=c3, commit_date="2026-01-02"),
                 "is not this release's"),
                ("its own heading, a day late", lambda pts: pts[0].update(commit=late, commit_date="2026-01-02"),
                 "after the date of the heading it was made under"),
                ("a commit date misrecorded", lambda pts: pts[0].update(commit_date="2026-01-02"), "recorded as"),
                ("the newest held back", lambda pts: pts[1].update(commit=c3), "a later candidate"),
            ]:
                with self.subTest(what):
                    planted = copy.deepcopy(h)
                    edit(planted["points"])
                    errs = selection_errors(repo.path, planted)
                    self.assertTrue(any(fragment in e for e in errs), errs)
            self.assertEqual(h["points"][0]["commit"], c1)

    def test_landing_keeps_a_stored_commit(self):
        """In a scratch repository, a branch whose history measures a release dated 2026-01-02 lands on a main
        that has the older release only. By a merge commit dated the next day, after a commit of main's own:
        the release keeps the commit the branch stored, an ancestor through the merge's second parent, though
        no commit of main's first-parent line qualifies (git alone would give it none) and nothing is lost. By
        a fast-forward, then a commit of the next day: the newest release moves to the last commit of its day
        that descends from the one stored."""
        with tempfile.TemporaryDirectory() as d:
            for how in ("merge commit", "fast-forward"):
                with self.subTest(how):
                    repo = Scratch(Path(d) / how.replace(" ", "-"))
                    p = stubbed(repo)
                    repo.commit("2026-01-01", {"CHANGELOG.md": changelog("## 2026-01-01")})
                    refresh(repo, p, "2026-01-01")
                    repo.git("checkout", "-q", "-b", "branch")
                    b1 = repo.commit("2026-01-02", {"CHANGELOG.md": changelog("## 2026-01-02", "## 2026-01-01")})
                    _, rb = refresh(repo, p, "2026-01-02")
                    repo.git("checkout", "-q", "main")
                    if how == "merge commit":
                        repo.commit("2026-01-03", {"main-only": "main's own work\n"})
                        repo.git("merge", "-q", "--no-ff", "-m", "merge", "branch", day="2026-01-03")
                        self.assertNotIn(b1, repo.git("log", "--first-parent", "--format=%H", "HEAD").split())
                        expect = b1
                    else:
                        repo.git("merge", "-q", "--ff-only", "branch", day="2026-01-03")
                        repo.commit("2026-01-03", {"work": "the next day\n"})
                        expect = rb
                    h = p.history("HEAD")
                    pt = by_name(h)["2026-01-02"]
                    self.assertEqual((pt["commit"], pt["measured"]), (expect, True))
                    self.assertEqual(selection_errors(repo.path, h), [])
                    refresh(repo, p, "2026-01-03")
                    self.assertEqual(p.lost_measurements(h["points"], h["renamed"]), {})
                    if how == "merge commit":
                        p.stored_history = lambda ref: None               # git alone
                        self.assertIsNone(by_name(p.history("HEAD"))["2026-01-02"]["commit"])

    def test_a_corrected_heading_keeps_its_commit(self):
        """In a scratch repository: a release whose heading is corrected after a later release is written (its
        date, also to a day before its stored commit, or a version added; the same place, every other heading
        unchanged) stops the history until the "renamed" table states the correction: nothing is inferred.
        With the entry committed, the release keeps the commit stored for it, the next refresh keeps both, and
        the independent check accepts the kept commit."""
        with tempfile.TemporaryDirectory() as d:
            for what, old, new in [("a date corrected", "2026-01-10", "2026-01-01"),
                                   ("a date corrected to before its commit", "2026-01-01", "2025-12-31"),
                                   ("a version added", "2026-01-01", "0.1.0 — 2026-01-01")]:
                with self.subTest(what):
                    repo = Scratch(Path(d) / what.replace(" ", "-"))
                    p = stubbed(repo)
                    c1 = repo.commit("2026-01-01", {"CHANGELOG.md": changelog(f"## {old}")})
                    refresh(repo, p, "2026-01-01")
                    repo.commit("2026-01-02", {"CHANGELOG.md": changelog("## 2026-01-02", f"## {old}")})
                    _, r = refresh(repo, p, "2026-01-02")
                    repo.commit("2026-01-03", {"CHANGELOG.md": changelog("## 2026-01-02", f"## {new}")})
                    with self.assertRaises(p.HistoryError) as cm:
                        p.history("HEAD")
                    self.assertIn(repr(old), str(cm.exception))
                    self.assertIn('"renamed"', str(cm.exception))
                    stored = json.loads((repo.path / "data" / "progress_history.json").read_text(encoding="utf-8"))
                    stored["renamed"] = {old: new}
                    repo.commit("2026-01-03", {"data/progress_history.json": json.dumps(stored)})
                    h = p.history("HEAD")
                    self.assertEqual((by_name(h)[new]["commit"], by_name(h)[new]["measured"]), (c1, True))
                    self.assertEqual(by_name(h)["2026-01-02"]["commit"], r)
                    self.assertEqual(h["renamed"], {old: new})
                    self.assertEqual(selection_errors(repo.path, h), [])
                    refresh(repo, p, "2026-01-03")
                    h3 = p.history("HEAD")
                    self.assertEqual((by_name(h3)[new]["commit"], h3["renamed"]), (c1, {old: new}))

    def test_a_change_to_the_headings_stops_until_the_table_states_it(self):
        """In a scratch repository, each change to the headings stored stops the history (HistoryError, naming
        the heading and the "renamed" table) rather than give a stored commit to a release by its place: a
        heading corrected while another is inserted (2026-01-02 becomes 2026-01-04 and 2026-01-03 is added
        below it), a heading deleted between two others, and a heading replaced in its place by another
        release's (2026-01-03 deleted and 2026-01-02 inserted where it was). Once the table says what became
        of the heading, and is committed, it is honoured: the corrected release keeps its commit and the
        inserted one, never a newest entry, is not measurable; the deleted and the replaced ones are gone,
        accounted for."""
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "inserted")
            p = stubbed(repo)
            c1 = repo.commit("2026-01-01", {"CHANGELOG.md": changelog("## 2026-01-01")})
            refresh(repo, p, "2026-01-01")
            c2 = repo.commit("2026-01-02", {"CHANGELOG.md": changelog("## 2026-01-02", "## 2026-01-01")})
            refresh(repo, p, "2026-01-02")
            repo.commit("2026-01-05", {"CHANGELOG.md": changelog("## 2026-01-05", "## 2026-01-04", "## 2026-01-03",
                                                                 "## 2026-01-01")})
            with self.assertRaises(p.HistoryError) as cm:
                p.history("HEAD")
            self.assertIn("'2026-01-02'", str(cm.exception))
            self.assertIn('"renamed"', str(cm.exception))
            stored = json.loads((repo.path / "data" / "progress_history.json").read_text(encoding="utf-8"))
            stored["renamed"] = {"2026-01-02": "2026-01-04"}
            repo.commit("2026-01-05", {"data/progress_history.json": json.dumps(stored)})
            h = p.history("HEAD")
            pts = by_name(h)
            self.assertEqual((pts["2026-01-04"]["commit"], pts["2026-01-01"]["commit"]), (c2, c1))
            self.assertEqual((pts["2026-01-03"]["commit"], pts["2026-01-03"]["measured"]), (None, False))
            self.assertIn("no commit of the first-parent line has this release", pts["2026-01-03"]["reason"])
            self.assertEqual(selection_errors(repo.path, h), [])

            for what, after, gone in [("deleted", ("2026-01-03", "2026-01-01"), "2026-01-02"),
                                      ("replaced in its place", ("2026-01-04", "2026-01-02", "2026-01-01"),
                                       "2026-01-03")]:
                with self.subTest(what):
                    repo = Scratch(Path(d) / what.replace(" ", "-"))
                    p = stubbed(repo)
                    days = ("2026-01-01", "2026-01-02", "2026-01-03") if what == "deleted" else \
                        ("2026-01-01", "2026-01-03", "2026-01-04")
                    c = {}
                    for k, day in enumerate(days):
                        c[day] = repo.commit(day, {"CHANGELOG.md": changelog(*[f"## {x}" for x in
                                                                               reversed(days[:k + 1])])})
                        refresh(repo, p, day)
                    repo.commit("2026-01-04", {"CHANGELOG.md": changelog(*[f"## {x}" for x in after])})
                    with self.assertRaises(p.HistoryError) as cm:
                        p.history("HEAD")
                    self.assertIn(repr(gone), str(cm.exception))
                    self.assertIn("no heading is matched by its place", str(cm.exception))
                    stored = json.loads((repo.path / "data" / "progress_history.json").read_text(encoding="utf-8"))
                    stored["renamed"] = {gone: None}
                    repo.commit("2026-01-04", {"data/progress_history.json": json.dumps(stored)})
                    h = p.history("HEAD")
                    self.assertEqual(sorted(by_name(h)), sorted(after))
                    self.assertEqual(by_name(h)["2026-01-01"]["commit"], c["2026-01-01"])
                    self.assertNotIn(c[gone], [pt["commit"] for pt in h["points"]])
                    self.assertEqual((p.unaccounted_releases(h["points"], h["renamed"]),
                                      list(p.unaccounted_releases(h["points"], {}))), ({}, [(None, gone)]))

    def test_a_heading_given_to_another_release_takes_two_commits(self):
        """In a scratch repository with 2026-01-05, 2026-01-03, 2026-01-02 and 2026-01-01 stored: correcting
        2026-01-03 to 2026-01-04 and 2026-01-02 to 2026-01-03 at once gives one heading to a different release,
        which the "renamed" table cannot state: it stops, and says to make the two corrections in two separate
        commits. Made so (the second removing the first's entry, whose heading is now the other release's), each
        release keeps its own commit and no measurement is lost. A known limit, pinned here as
        docs/MAINTAINING.md states it: the independent check then reads the commit kept for the release that
        gave its heading up as made under the other release's heading, and reports it."""
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            p = stubbed(repo)
            days = ("2026-01-01", "2026-01-02", "2026-01-03", "2026-01-05")
            c = {}
            for k, day in enumerate(days):
                c[day] = repo.commit(day, {"CHANGELOG.md": changelog(*[f"## {x}" for x in reversed(days[:k + 1])])})
                refresh(repo, p, day)
            path = repo.path / "data" / "progress_history.json"
            both = changelog("## 2026-01-05", "## 2026-01-04", "## 2026-01-03", "## 2026-01-01")
            stored = json.loads(path.read_text(encoding="utf-8"))
            stored["renamed"] = {"2026-01-03": "2026-01-04", "2026-01-02": "2026-01-03"}
            repo.commit("2026-01-06", {"CHANGELOG.md": both, "data/progress_history.json": json.dumps(stored)})
            with self.assertRaises(p.HistoryError) as cm:
                p.history("HEAD")
            self.assertIn("still has the heading '2026-01-03'", str(cm.exception))
            self.assertIn("two separate commits", str(cm.exception))
            repo.git("reset", "-q", "--hard", "HEAD~1")
            stored = json.loads(path.read_text(encoding="utf-8"))
            stored["renamed"] = {"2026-01-03": "2026-01-04"}
            repo.commit("2026-01-06", {"CHANGELOG.md": changelog("## 2026-01-05", "## 2026-01-04", "## 2026-01-02",
                                                                 "## 2026-01-01"),
                                       "data/progress_history.json": json.dumps(stored)})
            refresh(repo, p, "2026-01-06")
            stored = json.loads(path.read_text(encoding="utf-8"))
            stored["renamed"] = {"2026-01-02": "2026-01-03"}
            repo.commit("2026-01-06", {"CHANGELOG.md": both, "data/progress_history.json": json.dumps(stored)})
            h = p.history("HEAD")
            pts = by_name(h)
            self.assertEqual((pts["2026-01-04"]["commit"], pts["2026-01-03"]["commit"]),
                             (c["2026-01-03"], c["2026-01-02"]))
            self.assertEqual((p.lost_measurements(h["points"], h["renamed"]),
                              p.unaccounted_releases(h["points"], h["renamed"])), ({}, {}))
            self.assertEqual(selection_errors(repo.path, h),
                             [f"2026-01-04: the newest heading of {c['2026-01-03'][:7]}'s CHANGELOG.md is not this "
                              "release's"])

    def test_a_stored_commit_no_longer_in_the_history_stops(self):
        """In a scratch repository: a stored commit that is not a commit of the repository, or is one but not
        an ancestor of HEAD (as after a history rewrite), stops the history with HistoryError naming the
        release, instead of a commit chosen again in silence; set to null and committed, the commit is chosen
        from git again."""
        with tempfile.TemporaryDirectory() as d:
            repo = Scratch(Path(d) / "repo")
            p = stubbed(repo)
            c1 = repo.commit("2026-01-01", {"CHANGELOG.md": changelog("## 2026-01-01")})
            refresh(repo, p, "2026-01-01")
            repo.git("checkout", "-q", "-b", "side")
            side = repo.commit("2026-01-01", {"side": "x\n"})
            repo.git("checkout", "-q", "main")
            path = repo.path / "data" / "progress_history.json"
            good = path.read_text(encoding="utf-8")
            for what, bad in (("no such commit", "f" * 40), ("not an ancestor", side)):
                with self.subTest(what):
                    stored = json.loads(good)
                    stored["points"][0]["commit"] = bad
                    repo.commit("2026-01-01", {"data/progress_history.json": json.dumps(stored)})
                    with self.assertRaises(p.HistoryError) as cm:
                        p.history("HEAD")
                    self.assertIn("2026-01-01", str(cm.exception))
                    self.assertIn('"commit" to null', str(cm.exception))
            stored = json.loads(good)
            stored["points"][0]["commit"] = None
            repo.commit("2026-01-01", {"data/progress_history.json": json.dumps(stored)})
            self.assertEqual(p.history("HEAD")["points"][0]["commit"],
                             repo.git("rev-parse", "HEAD"))   # the last commit of 2026-01-01, from git
            self.assertNotEqual(c1, repo.git("rev-parse", "HEAD"))

    def test_check_reports_a_history_that_cannot_be_continued(self):
        """check() turns HistoryError into a problem, with its message."""
        p = self.progress()

        def history(ref, lists=None):
            raise p.HistoryError("planted")
        p.history = history
        problems = p.check()
        self.assertTrue(any("cannot be continued" in x and "planted" in x for x in problems), problems)

    def test_an_unread_table_entry_stops_the_update(self):
        """In a scratch clone: a "renamed" entry in the working tree's data/progress_history.json that is not
        committed would be overwritten unread by --update, which reads the table from the commit; --update
        stops (exit 2) and writes nothing."""
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True,
                              check=True).stdout.strip()
        with tempfile.TemporaryDirectory() as d:
            clone = Path(d) / "clone"
            subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", str(ROOT), str(clone)], check=True)
            # git may start maintenance in the background after a commit; it would still be writing
            # when the scratch directory is removed
            for key, value in (("gc.auto", "0"), ("maintenance.auto", "false")):
                subprocess.run(["git", "-C", str(clone), "config", key, value], check=True)
            subprocess.run(["git", "-C", str(clone), "checkout", "-q", "--detach", head], check=True)
            path = clone / "data" / "progress_history.json"
            h = json.loads(path.read_text(encoding="utf-8"))
            h["renamed"] = {**h.get("renamed", {}), "1999-01-01": None}
            path.write_text(json.dumps(h, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
            before = {f: (clone / f).read_bytes() for f in ("data/progress.json", "data/progress_history.json",
                                                             "docs/PROGRESS.md")}
            r = subprocess.run([sys.executable, "scripts/progress.py", "--update"], cwd=clone, capture_output=True,
                               text=True, timeout=600, env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
            self.assertEqual(r.returncode, 2, r.stderr[-2000:])
            self.assertIn("not committed", r.stderr)
            self.assertEqual({f: (clone / f).read_bytes() for f in before}, before)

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
            # git may start maintenance in the background after a commit; it would still be writing
            # when the scratch directory is removed
            for key, value in (("gc.auto", "0"), ("maintenance.auto", "false")):
                subprocess.run(["git", "-C", str(clone), "config", key, value], check=True)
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
        m = re.search(r"✱9 ledger: (\d+) rows checked against their proofs \((\d+) rows on types and "
                      r"significance, not stated; (\d+) open", out)
        self.assertIsNotNone(m, out[-2000:])
        nine = counted["ledgercheck9"]
        self.assertEqual((nine["count"], nine["not_stated"], nine["open"]), tuple(int(x) for x in m.groups()))
        self.assertEqual(nine["total"], nine["count"] + nine["not_stated"] + nine["open"])
        expected = [l for l in (ROOT / "tests" / "expected_axiom_users.txt").read_text(encoding="utf-8").splitlines()
                    if l.split("#")[0].strip()]
        self.assertEqual(counted["allaxioms"]["count"], len(expected))  # test_axiom_users ties the list to AllAxioms
    def test_vol2_has_no_assertion_total_or_share(self):
        """Vol II's assertions are not yet counted: data/progress.json gives its assertion total and its proved
        share as null, not a share of its numbered labels; docs/PROGRESS.md's table gives its counts, its
        labels in the volumes chart's words (scripts/charts.py) and a dash for the share."""
        v2 = self.record["vol2"]
        self.assertIsNone(v2["assertions"])
        self.assertIsNone(v2["proved_pct"])
        p, charts = module("progress"), module("charts")
        self.assertEqual(p.vol2_labels_text(v2), charts.vol2_labels_text(v2))
        self.assertIn("the assertion total is unknown", p.vol2_labels_text(v2))
        row = next(x for x in (ROOT / "docs" / "PROGRESS.md").read_text(encoding="utf-8").splitlines()
                   if x.startswith("| **Vol II**"))
        cells = [c.strip() for c in row.strip().strip("|").split("|")]
        self.assertEqual(cells[1:], [p.n(v2["stated"]), p.n(v2["proved"]), p.n(v2["followed"]),
                                     charts.vol2_labels_text(v2) + "ᶜ", "—"])
        self.assertEqual((p.share_cell(None), p.share_cell(0.0)), ("—", f"`{p.bar(0.0)}` 0%"))

    def test_the_count_in_the_opening(self):
        """README.md's opening has the record's count of proved assertions; with another count the check fails."""
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertEqual(opening_count_errors(readme, self.record), [])
        self.assertTrue(opening_count_errors(readme, json.loads(bump(json.dumps(self.record), "vol1", "proved"))))

    def test_the_coverage_paragraph_is_pinned(self):
        """README.md's paragraph on where the figures are is the pinned one, word for word, and states no
        figure; each thing it says the pages give is a generated part of that page, made from a field the
        record (or its history) has. The same check fails on a copy with a figure typed into it, and the
        README's generated regions are render.py's (RenderedCharts.test_planted_edits_fail)."""
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertEqual(coverage_paragraph_errors(readme), [])
        self.assertIsNone(re.search(r"\d", COVERAGE_PARAGRAPH))
        for phrase, page, marker, source, fields in COVERAGE_PARTS:
            with self.subTest(phrase):
                self.assertIn(phrase, COVERAGE_PARAGRAPH)
                self.assertIn(marker, (ROOT / page).read_text(encoding="utf-8"))
                data = self.record if source == "record" else self.history
                for field in fields:
                    self.assertIn(field, data)
        # whitespace-tolerant, as the pin is: the paragraph may be wrapped anywhere
        planted, n = re.subn(r"by\s+volume,(\s+)range,",
                             lambda m: f"by volume ({self.record['vol1']['proved']} proved),{m.group(1)}range,",
                             readme, count=1)
        self.assertEqual(n, 1)
        self.assertTrue(coverage_paragraph_errors(planted))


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
        """render.py --check fails on each edit, in a scratch copy: a chart, a region of docs/HISTORY.md, a
        figure typed into README.md's sentence on ✱9 by its own method or into the alternative text of its
        chart (regions written from data/progress.json), the record, and the roadmap."""
        for what, rel, edit in [
            ("a chart", "docs/charts/volumes-light.svg", lambda t: t.replace("proved", "proven", 1)),
            ("a region", "docs/HISTORY.md", lambda t: t.replace(" / ", " | ", 1)),
            ("a figure in README.md's ✱9 sentence", "README.md",
             lambda t: t.replace("this repository derives ", "this repository derives 1 more, ", 1)),
            ("a figure in README.md's chart text", "README.md",
             lambda t: t.replace("Vol II, whose assertion total", "Vol I has 1 proved. Vol II, whose assertion total", 1)),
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

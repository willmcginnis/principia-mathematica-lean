"""A released statement changes, or a released theorem goes, only when CHANGELOG.md says so
(scripts/statement_list.py, docs/VERIFICATION.md, "The list of statements").

`TestLibrary` builds a small library of its own with the repository's lister, as the first release of a scratch git
repository. Edits that touch no statement pass once the list is written again; every edit that changes one, or a
definition it rests on, fails by name, though the list was written again with it, and passes once it is named. A
library or root of lakefile.toml that Checks/StatementList.lean does not import stops the script.
`TestReleases` checks, without Lean, on scratch git repositories, which earlier lists are compared and what counts as
naming a change: among them branches older than a release, a release recorded with a list that was out of date, one
whose commits are dated after its day, and a missing list.
`TestSurroundings`, with a stand-in for `lake`: the list is the same in a locale that is not UTF-8, output of the
lister that is cut short stops the script, and so does a missing git.
"""
import contextlib
import io
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, small_library

sys.path.insert(0, str(ROOT / "scripts"))
import progress
import statement_list as sl

ENTRY = "- Changed or removed statements: "


class Repository(unittest.TestCase):
    """A scratch git repository, `self.root`, that the script takes for its own. CHANGELOG.md and
    data/progress_history.json are read and written there, so each branch has its own."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name) / "repo"
        for target, name, value in ((sl, "ROOT", self.root), (progress, "LEAN_GIT", self.root),
                                    (progress, "measure", lambda ref, lists=None: {"measured": True})):
            patch = mock.patch.object(target, name, value)
            patch.start()
            self.addCleanup(patch.stop)
        self.root.mkdir()
        self.date = "2026-01-01T12:00:00Z"  # of the commits made
        self.git("init", "-q", "-b", "main")

    def git(self, *a):
        env = {"PATH": os.environ.get("PATH", ""), "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
               "GIT_AUTHOR_DATE": self.date, "GIT_COMMITTER_DATE": self.date,
               "GIT_AUTHOR_NAME": "test", "GIT_AUTHOR_EMAIL": "test@example.invalid", "GIT_COMMITTER_NAME": "test", "GIT_COMMITTER_EMAIL": "test@example.invalid"}
        return subprocess.run(["git", *a], cwd=self.root, check=True, capture_output=True, text=True, env=env).stdout.strip()

    def text(self, path, new=None):
        if new is not None:
            (self.root / path).write_text(new, encoding="utf-8")
        return (self.root / path).read_text(encoding="utf-8")

    def begin(self):
        """No release yet."""
        (self.root / "data").mkdir(parents=True, exist_ok=True)
        self.text("CHANGELOG.md", "# Changelog\n")
        self.text(progress.HISTORY_FILE, '{"renamed": {}, "points": []}')

    def heading(self, version, text="", day="2026-01-02"):
        """A new release's heading, with the text under it. What is committed next is dated on its day."""
        self.date = f"{day}T12:00:00Z"
        head, *rest = self.text("CHANGELOG.md").split("\n## ")
        self.text("CHANGELOG.md", "\n## ".join([head, f"{version} — {day}\n\n{text}\n", *rest]))

    def entry(self, text):
        """The newest release's text, instead of what it has."""
        head, newest, *rest = self.text("CHANGELOG.md").split("\n## ")
        self.text("CHANGELOG.md", "\n## ".join([head, newest.split("\n")[0] + f"\n\n{text}\n", *rest]))

    def library(self, r):
        """Lean files that stand for a library with the statements `r`, one for each."""
        (self.root / "PM").mkdir(exist_ok=True)
        for f in (self.root / "PM").glob("*.lean"):
            f.unlink()
        for name, (_, digest, _) in r.items():
            self.text(f"PM/{name}.lean", digest)

    def commit(self, r=None):
        """Commit everything; with `r`, a library with these statements, and its list."""
        if r is not None:
            self.library(r)
            self.text(sl.LIST, sl.dumps(r))
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "x")
        return self.git("rev-parse", "HEAD")

    def record(self):
        """The record commit: the history that `progress.py --update` writes, but for the figures."""
        self.text(progress.HISTORY_FILE, progress.dumps(progress.history("HEAD")))
        self.git("commit", "-q", "-m", "record", "--", progress.HISTORY_FILE)

    def script(self, r, *args):
        """scripts/statement_list.py on a library with the statements `r`; (exit code, output)."""
        out = io.StringIO()
        with mock.patch.object(sl, "statements", lambda: r), mock.patch.object(sys, "argv", ["statement_list.py", *args]), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = sl.main()
        return code, out.getvalue()

    def assertPasses(self, r):
        code, out = self.script(r, "--check")
        self.assertEqual(code, 0, out)

    def assertNamed(self, r, *names):
        """The check fails for exactly these names, and for nothing else."""
        code, out = self.script(r, "--check")
        self.assertEqual(code, 1, out)
        self.assertNotIn("is not up to date", out)
        self.assertEqual([l for l in out.split("\n") if l.startswith(ENTRY)],
                         [ENTRY + ", ".join(f"`{n}`" for n in names) + "."], out)
        return out

    def assertStops(self, r, said):
        """Nothing could be compared: exit code 2."""
        code, out = self.script(r, "--check")
        self.assertEqual(code, 2, out)
        self.assertIn(said, out)


class TestLibrary(Repository):
    """The lister and the script on a small library, built."""

    LIBRARY = """import PM.Models
/-- A statement definition: it has no line of its own, and is written out in the theorems. -/
def PM.s1_1 : Prop := True ↔ True
theorem PM.check_s1_1 : PM.s1_1 := Iff.rfl
theorem PM.first (n : Nat) : n + 0 = n := rfl
theorem PM.weaker (p q : Prop) : p ∧ q ↔ q ∧ p := And.comm
theorem PM.removed : True := trivial
theorem PM.argument (n : Nat) : n = n := rfl
def PM.sound : Prop := ∀ n : Nat, n + 0 = n
theorem PM.is_sound : PM.sound := fun _ => rfl
structure PM.Goals where
  claim : Prop
  fallback : Prop
def PM.goals : PM.Goals := ⟨∀ n : Nat, n + 0 = n, True⟩
theorem PM.checked : PM.goals.claim := fun _ => rfl
def PM.inner : Nat := 1
opaque PM.hidden : Nat := PM.inner
opaque PM.other : Nat := 1
theorem PM.of_hidden : PM.hidden = PM.hidden ∧ PM.other = PM.other := ⟨rfl, rfl⟩
structure PM.Pair where
  size : Nat
theorem PM.pair_size : PM.Pair.size (PM.Pair.mk 1) = 1 := rfl
theorem PM.inside : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
"""
    MODELS = """def PM.last : List Nat → Nat
  | [] => 0
  | _ :: _ => 1
theorem PM.last_nil : PM.last [] = 0 := rfl
"""

    def setUp(self):
        super().setUp()
        lister = (ROOT / "Checks/StatementList.lean").read_text(encoding="utf-8").splitlines(keepends=True)
        small_library(self.root, {
            "PM.lean": self.LIBRARY, "PM/Models.lean": self.MODELS, ".gitignore": ".lake\n",
            "Checks/Canon.lean": (ROOT / "Checks/Canon.lean").read_text(encoding="utf-8"),
            "Checks/StatementList.lean": "import Lean\nimport PM\nimport Checks.Canon\n"
                                         + "".join(l for l in lister if not l.startswith("import "))})

    def edit(self, path, *pairs):
        text = self.text(path)
        for old, new in pairs:
            self.assertEqual(text.count(old), 1, old)
            text = text.replace(old, new)
        self.text(path, text)

    def built(self):
        """The statements of the library, built."""
        p = subprocess.run(["lake", "build"], cwd=self.root, capture_output=True, text=True, timeout=3600)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        return sl.statements()

    def test_planted_faults(self):
        self.begin()
        self.heading("1.0.0", day="2026-01-01")
        before = self.built()
        self.assertEqual(self.script(before)[0], 0)
        self.commit()
        self.record()
        self.assertPasses(before)
        self.assertNotIn("PM.s1_1", before)

        # no statement is touched: a comment, a proof written another way, also one inside a statement, two theorems in
        # the other order, a bound variable renamed, and a new theorem, whose definition comes before one that matches on
        # the same patterns and so takes over the helper definition Lean makes for them
        first = "theorem PM.first (n : Nat) : n + 0 = n := rfl\n"
        weaker = "theorem PM.weaker (p q : Prop) : p ∧ q ↔ q ∧ p := "
        self.edit("PM.lean", (first + weaker + "And.comm\n", "-- a comment\n" + weaker + "⟨And.symm, And.symm⟩\n"
                              + first.replace("(n : Nat) : n + 0 = n", "(m : Nat) : m + 0 = m")),
                  ("Nat.zero_lt_two", "(by decide)"))
        self.text("PM/Models.lean", "def PM.new : List Nat → Nat\n  | [] => 7\n  | _ :: _ => 8\n"
                                    "theorem PM.new_nil : PM.new [] = 7 := rfl\n" + self.MODELS)
        r = self.built()
        code, out = self.script(r, "--check")  # the list is to be written again, and that is all
        self.assertEqual(code, 1, out)
        self.assertIn("(4 lines differ: PM.first, PM.inside, PM.new, PM.new_nil)", out)
        self.assertNotIn("not named in CHANGELOG.md", out)
        self.assertEqual(self.script(r)[0], 0)
        self.assertPasses(r)

        faults = {
            "PM.check_s1_1": [("PM.s1_1 : Prop := True ↔ True", "PM.s1_1 : Prop := True → True"), ("Iff.rfl", "id")],
            "PM.weaker": [("p ∧ q ↔ q ∧ p := ⟨And.symm, And.symm⟩", "p ∧ q → q ∧ p := And.symm")],
            "PM.removed": [("theorem PM.removed : True := trivial\n", "")],
            "PM.argument": [("argument (n : Nat)", "argument {n : Nat}")],
            # and `PM.is_sound` says something else in the same words
            "PM.sound": [("PM.sound : Prop := ∀ n : Nat, n + 0 = n", "PM.sound : Prop := (∀ n : Nat, n + 0 = n) ∧ True"),
                         ("PM.is_sound : PM.sound := fun _ => rfl", "PM.is_sound : PM.sound := ⟨fun _ => rfl, trivial⟩")],
            # `goals.claim` is then `True`, and neither the text of `checked` nor that of `goals` says so
            "PM.Goals": [("  claim : Prop\n  fallback : Prop\n", "  fallback : Prop\n  claim : Prop\n"),
                         ("PM.goals.claim := fun _ => rfl", "PM.goals.claim := trivial")],
            "PM.inner": [("inner : Nat := 1", "inner : Nat := 2")],  # used only by an opaque constant's value
            "PM.other": [("other : Nat := 1", "other : Nat := 2")],  # an opaque constant's value
            # the structure goes, and `pair_size`, which does not name it, is about two definitions with the old names
            "PM.Pair": [("structure PM.Pair where\n  size : Nat\n",
                         "def PM.Pair.mk (_ : Nat) : Nat := 0\ndef PM.Pair.size (_ : Nat) : Nat := 1\n")]}
        for pairs in faults.values():
            self.edit("PM.lean", *pairs)
        r = self.built()
        code, out = self.script(r, "--check")
        self.assertEqual(code, 1, out)
        self.assertIn("is not up to date", out)
        self.assertEqual(self.script(r)[0], 0)
        self.assertNamed(r, *sorted(faults))
        self.commit()  # and committing the list with them hides nothing
        out = self.assertNamed(r, *sorted(faults))
        for said in ("PM.weaker: statement changed", "PM.sound: definition changed", "PM.removed: gone\n",
                     "PM.Pair: gone, or"):
            self.assertIn(said, out)
        self.heading("1.1.0", ENTRY + ", ".join(f"`{n}`" for n in faults) + ".")
        self.assertPasses(r)

    def test_a_library_not_listed(self):
        text = self.text("lakefile.toml")
        sl.check_imports()
        for new, said in ((text + '\n[[lean_lib]]\nname = "Extra"\n', "add Extra"),
                          (text.replace('"Checks.Canon"', '"Checks.Canon", "Checks.More"'), "add Checks.More"),
                          (text.replace('"Checks.Canon"', ""), "remove Checks.Canon")):
            with self.subTest(said=said):
                self.text("lakefile.toml", new)
                with self.assertRaisesRegex(sl.Unreadable, said + "$"):
                    sl.statements()


def rows(**changes):
    """A small list: `a`, `b` and `x.c` are theorems, `d` a definition; a change is a digest, or None for gone."""
    out = {"a": "1", "b": "1", "x.c": "1", "d": "1"} | {k.replace("_", "."): v for k, v in changes.items()}
    return {n: ("definition" if n == "d" else "theorem", dig, f": {n}{dig}") for n, dig in out.items() if dig}


class TestReleases(Repository):
    """Release 1.0.0 has the list of `rows()`."""

    def setUp(self):
        super().setUp()
        self.begin()
        self.heading("1.0.0", day="2026-01-01")
        self.commit(rows())
        self.record()

    def merge(self, branch, r):
        """A merge commit of `branch` with this branch's files and the list `r`."""
        self.git("merge", "-q", "--no-commit", "-s", "ours", branch)
        return self.commit(r)

    def test_what_fails(self):
        self.assertPasses(rows())
        for r, names in ((rows(a="2"), ["a"]), (rows(b=None, x_c="2"), ["b", "x.c"]), (rows(d="2"), ["d"]),
                         (rows(d=None), ["d"])):
            with self.subTest(names=names):
                self.commit(r)
                self.assertNamed(r, *names)
        self.commit(rows(new="1"))
        self.assertPasses(rows(new="1"))

    def test_what_names_a_change(self):
        r = rows(a="2", x_c="2")
        self.heading("1.1.0")
        self.commit(r)
        for text, missing in (("- `a` and `x.c` are used by a new theorem.", ["a", "x.c"]),
                              (ENTRY + "`a`.\n- `x.c` is used by a new theorem.", ["x.c"]),
                              (ENTRY + "`a`.\n+ The discussion of `x.c` was corrected.", ["x.c"]),
                              (ENTRY + "`a`.\n2. The discussion of `x.c` was corrected.", ["x.c"]),
                              (ENTRY + "`a`.\n  The proof of `x.c` is shorter.", ["x.c"]),
                              (ENTRY + "`x.*`.", ["a"]), (ENTRY + "`a`, `x`.", ["x.c"]),
                              (ENTRY + "`a`,\n  `x.c`.", []), ("**Changed or removed statements:** `a`, `x.*`", []),
                              ("+ Changed or removed statements: `a`.\n" + ENTRY + "`x.c`.", []),
                              # not shown on the page: in a comment or a fenced block, closed or not
                              (f"<!--\n{ENTRY}`a`.\n-->\n{ENTRY}`x.c`.", ["a"]),
                              (f"{ENTRY}`x.c`.\n<!-- {ENTRY}\n{ENTRY}`a`.", ["a"]),
                              (f"```\n{ENTRY}`a`.\n```\n{ENTRY}`x.c`.", ["a"]),
                              (f"~~~~ text\n~~~\n{ENTRY}`a`.\n~~~~\n{ENTRY}`x.c`.", ["a"]),
                              (f"{ENTRY}`x.c`.\n```\n{ENTRY}`a`.", ["a"])):
            with self.subTest(text=text):
                self.entry(text)
                if missing:
                    self.assertNamed(r, *missing)
                else:
                    self.assertPasses(r)
        self.entry(f"<!--\n{ENTRY}`a`, `x.c`.\n-->")  # and the release's own record commit fails too
        self.commit()
        self.record()
        self.assertNamed(r, "a", "x.c")
        for text in ("`a`, and `x.c` by the way.", "`a` `x.c`.", "a, x.c.", "`a`, `*`.", "`a`,\n- `x.c`."):
            with self.subTest(text=text):
                self.entry(ENTRY + text)
                self.assertStops(r, "CHANGELOG.md, line 5: ")

    def test_an_entry_counts_only_above_the_release_changed(self):
        self.entry(ENTRY + "`a`.")
        self.commit(rows(a="2"))
        self.assertNamed(rows(a="2"), "a")
        changelog = self.text("CHANGELOG.md")  # a next release that has no number yet
        self.text("CHANGELOG.md", changelog.replace("\n## ", f"\n## Unreleased\n\n{ENTRY}`a`.\n\n## ", 1))
        self.assertPasses(rows(a="2"))

    def test_a_list_out_of_date_when_recorded(self):
        stale, twice = sl.dumps(rows()), sl.dumps(rows(a="2")) + "a\ttheorem\t1\t: a1\n"
        self.git("tag", "start")
        for name, r, text, listed, code in (("new", rows(new="1"), "", stale, 1), ("a", rows(a="2"), ENTRY + "`a`.", stale, 1),
                                            ("a", rows(a="2"), ENTRY + "`a`.", twice, 2)):
            with self.subTest(name=name, code=code):
                self.git("switch", "-q", "-C", "try", "start")
                self.heading("1.1.0", text)
                self.library(r)
                self.text(sl.LIST, listed)
                work = self.commit()
                self.record()
                # the list brought up to date after the record commit, and a second record, are not enough
                for step in (lambda: None, lambda: self.commit(r), self.record):
                    step()
                    found, out = self.script(r, "--check")
                    self.assertEqual(found, code, out)
                    self.assertIn(sl.AGAIN, out)
                    self.assertNotIn(ENTRY, out)
                self.git("branch", "-f", "pushed")
                self.git("reset", "-q", "--hard", work)  # what the message says
                self.commit(r)
                self.record()
                self.assertPasses(r)
                self.commit(rows(**{name: "3"}))
                self.assertNamed(rows(**{name: "3"}), name)
                if code == 1:  # if it was pushed all the same, a new release ends it
                    self.git("switch", "-q", "pushed")
                    self.heading("1.2.0", text)
                    self.commit(r)
                    self.record()
                    self.assertPasses(r)

    def test_a_new_theorem_corrected_before_the_push(self):
        self.heading("1.1.0")
        self.commit(rows(new="1"))
        self.record()
        self.commit(rows(new="2"))
        self.assertIn("If that release is not pushed yet, drop its record commit and record again",
                      self.assertNamed(rows(new="2"), "new"))
        self.git("reset", "-q", "--hard", "HEAD~2")
        self.commit(rows(new="2"))
        self.record()
        self.assertPasses(rows(new="2"))

    def test_commits_after_the_day_of_the_heading(self):
        for heading_first in (False, True):
            with self.subTest(heading_first=heading_first):
                self.git("switch", "-q", "-c", f"midnight-{heading_first}", "main")
                self.heading("1.1.0", day="2026-01-02")
                if heading_first:
                    self.commit()
                self.date = "2026-01-03T00:10:00Z"
                self.commit(rows(new="1"))
                self.record()
                # the history names no commit for the release, or one that does not have the theorem
                stored = progress.stored_history("HEAD")[0][-1][1]["commit"]
                self.assertEqual(stored, self.git("rev-parse", "HEAD~2") if heading_first else None)
                self.assertPasses(rows(new="1"))
                self.heading("1.2.0", day="2026-01-03")
                self.commit(rows(new="2"))
                self.assertNamed(rows(new="2"), "new")
                self.record()
                self.assertNamed(rows(new="2"), "new")

    def test_a_branch_older_than_the_release(self):
        self.heading("1.1.0", ENTRY + "`a`.")
        self.commit(rows(a="2"))
        self.git("branch", "old")
        self.commit(rows(a="2"))
        self.record()
        self.git("switch", "-q", "old")  # works on without that record, and changes `a` again
        self.commit(rows(a="3"))
        self.assertPasses(rows(a="3"))  # on the branch by itself, 1.1.0 is still to come
        self.git("switch", "-q", "main")
        self.merge("old", rows(a="3"))
        self.assertNamed(rows(a="3"), "a")
        self.heading("1.2.0")
        self.commit(rows(a="3"))
        self.assertNamed(rows(a="3"), "a")
        self.record()
        self.assertNamed(rows(a="3"), "a")  # the release's own record commit fails too
        self.entry(ENTRY + "`a`.")
        self.assertPasses(rows(a="3"))

    def test_branches_that_land(self):
        self.text(".gitattributes", (ROOT / ".gitattributes").read_text(encoding="utf-8"))  # merge=union for the list
        self.commit()
        for name in ("one", "two", "three"):
            self.git("switch", "-q", "-c", name, "main")
            self.commit(rows(**{name: "1"}))
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--ff-only", "one")
        self.git("merge", "-q", "--no-ff", "--no-edit", "two")
        self.assertEqual(sl.loads(self.text(sl.LIST), "merged"), rows(one="1", two="1"))  # both sides' lines
        self.commit(rows(one="1", two="1"))
        self.assertPasses(rows(one="1", two="1"))
        self.git("switch", "-q", "three")
        self.git("rebase", "-q", "main")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--ff-only", "three")
        landed = {"one": "1", "two": "1", "three": "1"}
        self.commit(rows(**landed))
        self.assertPasses(rows(**landed))
        self.commit(rows(**landed, a="2"))
        self.assertNamed(rows(**landed, a="2"), "a")
        # new since the last release: free to change until the next, and not after
        for change in ("2", None):
            r = rows(**landed | {"two": change})
            self.commit(r)
            self.assertPasses(r)
        self.heading("1.1.0")
        self.commit(rows(**landed))
        self.record()
        self.assertPasses(rows(**landed))
        for name in landed:
            self.commit(rows(**landed | {name: "2"}))
            self.assertNamed(rows(**landed | {name: "2"}), name)

    def test_two_releases_on_one_day(self):
        self.heading("1.1.0", ENTRY + "`a`.")
        self.commit(rows(a="2"))
        self.record()
        self.heading("1.2.0")
        self.commit(rows(a="3"))
        self.record()
        self.assertNamed(rows(a="3"), "a")
        self.entry(ENTRY + "`a`.")
        self.commit()
        self.heading("1.3.0", day="2026-01-03")
        self.commit(rows(a="3"))
        self.record()
        self.assertPasses(rows(a="3"))  # named once is enough

    def test_the_first_list(self):
        # the list is added after a release that has none
        self.git("switch", "-q", "--orphan", "other")
        self.begin()
        self.heading("1.0.0", ENTRY + "`a`.", day="2026-01-01")
        self.commit()
        self.record()
        self.text(sl.LIST, sl.dumps(rows()))
        self.assertStops(rows(), f"no commit has {sl.LIST} yet")
        self.commit(rows())
        self.assertPasses(rows())
        self.commit(rows(a="2"))
        self.assertNotIn("record again", self.assertNamed(rows(a="2"), "a"))
        self.heading("1.1.0")
        self.commit(rows(a="2"))
        self.record()
        self.assertNamed(rows(a="2"), "a")
        self.entry(ENTRY + "`a`.")
        self.assertPasses(rows(a="2"))

    def test_a_missing_baseline(self):
        self.heading("1.1.0")
        (self.root / sl.LIST).unlink()  # a release without the list
        self.commit()
        self.record()
        self.commit(rows())
        self.assertStops(rows(), sl.AGAIN)

    def test_a_heading_corrected(self):
        self.text("CHANGELOG.md", self.text("CHANGELOG.md").replace("2026-01-01", "2026-01-02"))
        self.commit(rows())
        self.assertStops(rows(), "CHANGELOG.md has no such heading")
        h = json.loads(self.text(progress.HISTORY_FILE))
        h["renamed"] = {"1.0.0 — 2026-01-01": "1.0.0 — 2026-01-02"}
        self.text(progress.HISTORY_FILE, json.dumps(h))
        self.commit(rows(a="2"))
        self.assertNamed(rows(a="2"), "a")

    def test_a_release_recorded_on_two_branches(self):
        self.heading("1.1.0", ENTRY + "`a`.")
        self.commit()
        self.git("branch", "old")
        self.commit(rows(a="2"))
        self.record()
        self.git("switch", "-q", "old")
        self.commit(rows(a="3"))
        self.record()
        self.git("switch", "-q", "main")
        self.merge("old", rows(a="3"))
        self.assertStops(rows(a="3"), "on another branch")

    def test_a_shallow_clone(self):
        self.git("clone", "-q", "--depth", "1", self.root.as_uri(), "shallow")
        with mock.patch.object(progress, "LEAN_GIT", self.root / "shallow"):
            self.assertStops(rows(), "shallow clone")

    def test_a_list_edited_by_hand_or_broken(self):
        good = sl.dumps(rows())
        a, b, *_ = good.splitlines()[1:]
        for bad in ("", good + "\n", good.replace("\ttheorem\t", "\t", 1), good.replace(": a1", ": edited"),
                    good.replace("name\t", "<<<<<<< HEAD\nname\t", 1), good.replace(f"{a}\n{b}", f"{b}\n{a}"),
                    good.replace(a, f"{a}\n{a}")):
            with self.subTest(bad=bad[:40]):
                self.assertNotEqual(bad, good)
                self.text(sl.LIST, bad)
                code, out = self.script(rows(), "--check")
                self.assertEqual(code, 1, out)
                self.assertIn("is not up to date", out)


class TestSurroundings(unittest.TestCase):
    """The script run with a stand-in for `lake`, which prints one theorem, in a folder that is no git repository."""

    LINE = '{"name": "PM.a✱1", "kind": "theorem", "canon": "φ", "text": ": ⊢ φ∨ψ"}'

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name) / "repo"
        for d in ("scripts", "data", "bin"):
            (self.root / d).mkdir(parents=True)
        for f in (ROOT / "scripts").glob("*.py"):
            (self.root / "scripts" / f.name).write_bytes(f.read_bytes())
        (self.root / "lakefile.toml").write_text('[[lean_lib]]\nname = "PM"\n', encoding="utf-8")
        (self.root / "CHANGELOG.md").write_text("## 1.0.0 — 2026-01-01\n", encoding="utf-8")
        self.printed(self.LINE, '{"declarations": 1}')

    def printed(self, *lines):
        """What the lister prints."""
        lake = self.root / "bin/lake"
        lake.write_text("#!/bin/sh\ncase \"$*\" in\n*--deps-json*) echo '" + '{"imports": [{"errors": [], "result": '
                        '{"imports": [{"module": "PM"}]}}]}' + "' ;;\n*) echo '" + "\n".join(lines) + "' ;;\nesac\n",
                        encoding="utf-8")
        lake.chmod(0o755)

    def script(self, *args, **env):
        p = subprocess.run([sys.executable, "scripts/statement_list.py", *args], cwd=self.root, capture_output=True,
                           env=env, timeout=600)
        return p.returncode, (p.stdout + p.stderr).decode("utf-8")

    def test_a_locale_that_is_not_utf8(self):
        code, out = self.script(PATH=f"{self.root}/bin", LC_ALL="C", PYTHONUTF8="0", PYTHONCOERCECLOCALE="0")
        self.assertEqual(code, 0, out)
        self.assertIn("PM.a✱1\ttheorem\t", (self.root / sl.LIST).read_text(encoding="utf-8"))
        self.assertIn(": ⊢ φ∨ψ\n", (self.root / sl.LIST).read_text(encoding="utf-8"))

    def test_output_cut_short(self):
        end = '{"declarations": 1}'
        for lines in ((self.LINE,), (end,), (self.LINE, '{"declarations": 2}'), (self.LINE, end, end),
                      (self.LINE, end, self.LINE), (self.LINE.replace('"text"', '"other"'), end), (self.LINE[:-1], end)):
            with self.subTest(lines=lines):
                self.printed(*lines)
                code, out = self.script(PATH=f"{self.root}/bin")
                self.assertEqual(code, 2, out)
                self.assertIn("output is not complete", out)
                self.assertFalse((self.root / sl.LIST).exists())

    def test_without_git(self):
        self.assertEqual(self.script(PATH=f"{self.root}/bin")[0], 0)
        for path, said in ((f"{self.root}/bin", "'git'"), (f"{self.root}/bin:{os.environ['PATH']}", "not a git repository")):
            code, out = self.script("--check", PATH=path, GIT_CEILING_DIRECTORIES=str(self.root.parent))
            self.assertEqual(code, 2, out)
            self.assertIn(said, out)
            self.assertNotIn("Traceback", out)


if __name__ == "__main__":
    unittest.main()

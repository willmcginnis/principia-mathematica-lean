"""The source editor of scripts/mutation/mutate.py, and its list of examined findings.

`mutate.py --full` recompiles theorems with one hypothesis replaced by `True` (a class argument removed),
editing a copy of the source file (docs/STATEMENT_MUTATION.md). An edit that hit the wrong binder, or
none, would make a needed hypothesis look needed for the wrong reason, or skip it silently. These tests
pin the edit on each binder form the repository uses, without running Lean; the driver runs `lake build`
before it analyses anything, and stops if the build fails; a mutant that the proof accepts, and one on
which the kernel is stopped before it has an answer, each fail the run unless they are listed, the second
never counted as rejected; the quick tier is a step of tests/run_all.sh
and a check an export must pass before upload, the full tier a step of scripts/release_check.sh; and every
finding listed in scripts/mutation/expected.json has a class the file explains.
"""
import contextlib
import importlib.util
import inspect
import io
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest
from collections import Counter
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

spec = importlib.util.spec_from_file_location("mutate", ROOT / "scripts" / "mutation" / "mutate.py")
mutate = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mutate)

SOURCE = """namespace X
/-- a docstring -/
theorem foo {a : Nat} (p q : F) (h1 h2 : Thm p) {h3 : Thm q} [Reducibility S]
    (h4 : n < 3 := by decide) : Thm p → Thm q :=
  bar h1 h2
theorem after : True := trivial
"""


def record(binder, kind="premise", ty=""):
    return {"module": "X", "decl": "PM.X.foo", "line": 3, "endLine": 5, "binder": binder, "kind": kind,
            "type": ty}


def edit(binder, kind="premise", ty=""):
    return mutate.drop_hypothesis(record(binder, kind, ty), SOURCE.split("\n"))


class SourceEditor(unittest.TestCase):
    def signature(self, text):
        return text.split("\n")[2] + "\n" + text.split("\n")[3]

    def test_grouped_binder(self):
        text, why = edit("h2")
        self.assertIsNone(why)
        self.assertIn("(h1 : Thm p) (h2 : True) {h3 : Thm q}", self.signature(text))

    def test_bracket_kept(self):
        text, _ = edit("h3")
        self.assertIn("{h3 : True}", self.signature(text))

    def test_default_value_dropped(self):
        text, _ = edit("h4")
        self.assertIn("(h4 : True) :", self.signature(text))

    def test_class_removed(self):
        text, why = edit("inst", "class", "PM.Reducibility S")
        self.assertIsNone(why)
        self.assertNotIn("Reducibility", text)

    def test_cut_after_the_theorem(self):
        text, _ = edit("h1")
        self.assertNotIn("theorem after", text)
        self.assertIn("bar h1 h2", text)

    def test_only_the_binder_changes(self):
        text, _ = edit("h1")
        self.assertEqual(text.replace("(h1 : True) (h2 : Thm p)", "(h1 h2 : Thm p)"),
                         "\n".join(SOURCE.split("\n")[:5]) + "\n")

    def test_anonymous_premise_not_editable(self):
        text, why = edit("a._@._internal._hyg.0")
        self.assertIsNone(text)
        self.assertEqual(why, "binder not in the signature's text")

    def test_repository_file(self):
        """A theorem of the repository: `syl`'s first premise in PM/Derived.lean."""
        lines = (ROOT / "PM" / "Derived.lean").read_text(encoding="utf-8").split("\n")
        n = next(i for i, x in enumerate(lines) if x.startswith("theorem syl ")) + 1
        h = {"module": "PM.Derived", "decl": "PM.syl", "line": n, "endLine": n + 1, "binder": "h1",
             "kind": "premise", "type": ""}
        text, why = mutate.drop_hypothesis(h, lines)
        self.assertIsNone(why)
        self.assertIn("theorem syl {a b c : F} (h1 : True) (h2 : Thm (imp b c))", text)


class HypothesisVerdict(unittest.TestCase):
    """What is concluded from the errors in a copy in which a hypothesis is `True`."""
    LOCAL = """import X
/-- the theorem -/
theorem foo : P → Q
  | p => half p p
where
  half (h k : P) : Q :=
    bar h
""".split("\n")

    def judge(self, line, errs, rc=1, L=None):
        r = mutate.judge_hypothesis({"line": line}, L or self.LOCAL, rc, errs)
        return r["compiles"], r["harness"], bool(r["noVerdict"])

    def test_command_start(self):
        self.assertEqual(mutate.command_start(self.LOCAL, 6), 3)
        self.assertEqual(mutate.command_start(self.LOCAL, 3), 3)

    def test_helper_that_needs_it(self):
        """The call in line 4 and the helper's own proof both fail."""
        self.assertEqual(self.judge(6, [4, 7]), (False, False, False))
        self.assertEqual(self.judge(6, [4, 6]), (False, False, False))

    def test_only_the_call_fails(self):
        """Nothing is known about the helper then, and the run must say so."""
        self.assertEqual(self.judge(6, [4]), (False, False, True))
        self.assertEqual(self.judge(6, [3]), (False, False, True))

    def test_the_run_keeps_it(self):
        """`run_hyps` hands the missing verdict on, and `main` fails on it (class Crash)."""
        h = {"module": "X", "decl": "PM.X.foo.half", "line": 6, "endLine": 7, "binder": "k", "kind": "premise", "type": "P"}
        for errs, missing in (({4}, True), ({4, 7}, False)):
            with tempfile.TemporaryDirectory() as d, mock.patch.object(mutate, "ROOT", pathlib.Path(d)), \
                    mock.patch.object(mutate, "WORK", pathlib.Path(d) / "work"), \
                    mock.patch.object(mutate, "module_lines", lambda module: self.LOCAL), \
                    mock.patch.object(mutate, "lean", lambda path, env=None: (1, errs, "x.lean:4:0: error: e")):
                (r,) = mutate.run_hyps([h], 1)
            self.assertFalse(r["compiles"])
            self.assertEqual(r["noVerdict"], "an error only in the proof that calls the helper" if missing else None)

    def test_call_on_the_line_above_the_helper(self):
        """`foo := half p p where`, with the helper on the next line."""
        L = ["import X", "theorem foo (p : P) : Q := half p p where", "  half (h k : P) : Q :=", "    bar h"]
        self.assertEqual(self.judge(3, [2], L=L), (False, False, True))

    def test_error_before_the_command(self):
        """For a helper every line above its command is outside; at the margin the line just above may be an attribute."""
        for errs in ([1, 7], [2, 7], [2], [1, 4, 7]):
            self.assertEqual(self.judge(6, errs), (False, True, False))
        for errs in ([1], [1, 4]):
            self.assertEqual(self.judge(3, errs), (False, True, False))
        self.assertEqual(self.judge(3, [2]), (False, False, False))

    def test_theorem(self):
        self.assertEqual(self.judge(3, [4]), (False, False, False))
        self.assertEqual(self.judge(3, [], rc=0), (True, False, False))
        self.assertEqual(self.judge(3, [], rc=1)[0], False)

    def test_repository_file(self):
        """The helpers of the repository that --full edits: each is found under the theorem it belongs to."""
        for module, helper, theorem in (("Absent", "  half {n : Nat} {G : I → den (Ty.pred1", "theorem Dep1.cls "),
                                        ("Absent", "  half {n : Nat} {G : I → den (Ty.pred2", "theorem Dep2.rel "),
                                        ("Presupposed", "  fn {a : Ty} {e : V a", "theorem view_list ")):
            L = (ROOT / "PM" / "WithoutRed" / f"{module}.lean").read_text(encoding="utf-8").split("\n")
            line = next(i for i, x in enumerate(L, 1) if x.startswith(helper))
            self.assertTrue(L[mutate.command_start(L, line) - 1].startswith(theorem))


class BuildFirst(unittest.TestCase):
    """The driver builds before it analyses: run against oleans older than the sources, it would report
    on proofs that are no longer there. `subprocess.run` is replaced, so no Lean runs."""

    def run_main(self, build_rc):
        calls = []

        def fake_run(cmd, **kw):
            calls.append(cmd)
            if cmd[:2] == ["lake", "build"]:
                return subprocess.CompletedProcess(cmd, build_rc, "", "error: stale" if build_rc else "")
            raise RuntimeError("analysed")   # the meta-program would run here

        saved, argv = mutate.subprocess.run, sys.argv
        mutate.subprocess.run, sys.argv = fake_run, ["mutate.py", "--quick"]
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                mutate.main()
        except (SystemExit, RuntimeError) as e:
            return calls, e
        finally:
            mutate.subprocess.run, sys.argv = saved, argv
        return calls, None

    def test_targets_are_the_imports(self):
        self.assertEqual(mutate.build_targets(), ["PM", "Checks.PinnedStatements"])

    def test_build_before_analysis(self):
        calls, e = self.run_main(0)
        self.assertEqual(calls[0], ["lake", "build", "PM", "Checks.PinnedStatements"])
        self.assertEqual(calls[1][:3], ["lake", "env", "lean"])
        self.assertIsInstance(e, RuntimeError)

    def test_failed_build_stops_the_run(self):
        calls, e = self.run_main(1)
        self.assertEqual(len(calls), 1)
        self.assertIsInstance(e, SystemExit)
        self.assertIn("lake build failed", str(e.code))


REFUSED = (1, {5}, "x.lean:5:6: error: type mismatch")   # what Lean answers when a hypothesis is needed


def run_full(answer=REFUSED, part2=(), listed=(), counts=None, reelab=(), mode="--full"):
    """`mutate.py --full` with the records of the meta-program and Lean's answer replaced, so that no Lean runs:
    (exit code, output). `part2` is added to the records, `listed` to the `undecided` list of expected.json.
    Its `counts` are those of the records, unless `counts` gives others. `reelab` is what `run_reelab` finds."""
    slip = {"part": "mut", "decl": "PM.Thm.perm", "op": "substOcc q p", "i": 1, "taut": False, "survives": False,
            "src": "(PM.F.imp (PM.F.or p q) (PM.F.or p p))"}
    perm = {**statement("PM.Thm.perm"), "module": "PM.Basic", "isF": True, "taut": True, "src": "s"}
    n = Counter(r["decl"] for r in part2 if r["part"] == "mut")
    part2 = [{"mutants": n[r["decl"]], **r} if r["part"] == "stmt" else r for r in part2]
    recs = [{"part": "hypSummary", "theorems": 1, "hypotheses": 1, "byKind": [], "plantedFlagged": [],
             "plantedExpected": 0, "generated": []}, {**perm, "mutants": 1}, slip, {**record("h1"), "part": "hypAll"},
            *part2]
    expected = json.loads(mutate.EXPECTED.read_text(encoding="utf-8"))
    expected["undecided"] = [{"id": x, "class": "not decided (bound)"} for x in listed]
    expected["counts"] = expected["quick"] = counts if counts is not None else mutate.count_mutants(
        [r for r in recs if r["part"] == "stmt"], [r for r in recs if r["part"] == "mut"])
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d) / "expected.json"
        path.write_text(json.dumps(expected), encoding="utf-8")
        with mock.patch.object(mutate, "ROOT", pathlib.Path(d)), \
                mock.patch.object(mutate, "WORK", pathlib.Path(d) / "work"), \
                mock.patch.object(mutate, "EXPECTED", path), \
                mock.patch.object(mutate, "build", lambda: None), \
                mock.patch.object(mutate, "run_meta", lambda *a, **kw: recs), \
                mock.patch.object(mutate, "audit_report", lambda recs: None), \
                mock.patch.object(mutate, "run_reelab", lambda *a: list(reelab)), \
                mock.patch.object(mutate, "module_lines", lambda module: SOURCE.split("\n")), \
                mock.patch.object(mutate, "lean", lambda path, env=None: answer), \
                mock.patch.object(sys, "argv", ["mutate.py", mode, "--jobs", "1"]), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            try:
                mutate.main()
            except SystemExit as e:
                return e.code, out.getvalue()
    return 0, out.getvalue()


class Crash(unittest.TestCase):
    """`--full` recompiles a theorem without a hypothesis and expects Lean to refuse it. A Lean that is killed,
    or stops without saying where an error is, has refused nothing, and must fail the run."""

    def test_an_error_before_the_theorem_fails(self):
        """A fault of the harness fails the run, and is not reported as a hypothesis that can go."""
        code, out = run_full((1, {1}, "x.lean:1:0: error: e"))
        self.assertEqual(code, 1, out)
        self.assertIn("harness: error before PM.X.foo", out)
        self.assertNotIn("compiles without it", out)

    def test_an_error_in_the_theorem_passes(self):
        code, out = run_full(REFUSED)
        self.assertEqual(code, 0, out)
        self.assertIn("statement mutation: no unexpected finding", out)

    def test_the_time_names_the_number_of_jobs(self):
        """The time of a full run says little without it, and the number is the machine's if none is given."""
        self.assertRegex(run_full(REFUSED)[1], r"(?m)^wall time: \d+ s with --jobs 1 \(lake build ")
        self.assertRegex(run_full(REFUSED, mode="--quick")[1], r"(?m)^wall time: \d+ s \(lake build ")

    def test_a_crash_fails(self):
        for rc, errs in ((-9, set()), (137, set()), (1, set()), (-9, {5}), (0, {5})):
            with self.subTest(rc=rc, errs=errs):
                code, out = run_full((rc, errs, ""))
                self.assertEqual(code, 1, out)
                self.assertIn(f"no verdict: Lean ended with exit code {rc}", out)


def statement(decl, control=True, why=None):
    return {"part": "stmt", "decl": decl, "module": "PM.M", "isF": False, "control": control,
            "controlUndecided": why, "fallbacks": 0}


def mutant(decl, i, survives, why=None):
    return {"part": "mut", "decl": decl, "op": "negate", "i": i, "survives": survives, "undecided": why,
            "taut": False, "src": "", "mutant": "p.neg"}


class Replayed(unittest.TestCase):
    """The replay of the proof scripts of ✱1–✱5: only an error of Lean's in the theorem is a rejection. A review found
    that an unknown tautology result, a missing source, a fault of the rendering and Lean's giving up at a limit could
    each pass for one, or be passed over. No Lean runs, but for `test_what_lean_says_when_it_gives_up`."""

    BLOCKS = [("control", 2, 4, 6), ("negate#0", 7, 9, 11), ("negate#1", 12, 14, 16)]
    TAUT = {("PM.x", "negate#0"): True, ("PM.x", "negate#1"): False}
    F = {**statement("PM.f"), "isF": True, "taut": True, "src": "p"}

    def results(self, rc, errs, out=""):
        return {r["key"]: (r["compiles"], r["noVerdict"])
                for r in mutate.reelab_results("PM.x", self.BLOCKS, rc, errs, out, self.TAUT)}

    def test_an_error_in_the_theorem_is_a_rejection(self):
        self.assertEqual(self.results(1, {9, 15}), {"control": (True, None), "negate#0": (False, None),
                                                    "negate#1": (False, None)})
        self.assertEqual(self.results(0, set())["negate#0"], (True, None))

    def test_an_error_in_the_definition_is_not(self):
        got = self.results(1, {8, 9, 15})
        self.assertEqual(got["negate#0"], (None, "an error in the mutant's own definition"))
        self.assertEqual(got["negate#1"], (False, None))

    def test_a_limit_is_not(self):
        out = ("x.lean:9:2: error: maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>`\n"
               "x.lean:15:2: error: type mismatch\n  h\n")
        got = self.results(1, {9, 15}, out)
        self.assertEqual((got["negate#0"], got["negate#1"]), ((None, "Lean stopped at a limit"), (False, None)))

    def test_no_proper_end_is_not(self):
        for rc, errs, out in ((137, {9}, ""), (1, set(), ""), (0, {9}, ""), (0, set(), "PANIC at x"), (1, {1}, ""),
                              (1, {17}, "")):
            with self.subTest(rc=rc, errs=errs, out=out):
                self.assertEqual({c for c, _ in self.results(rc, errs, out).values()}, {None})

    def test_it_fails_the_run(self):
        ok = {"decl": "PM.x", "key": "negate#0", "compiles": False, "noVerdict": None, "taut": True}
        self.assertEqual(run_full(reelab=[ok])[0], 0)
        for key in ("control", "negate#0"):
            code, out = run_full(reelab=[{**ok, "key": key, "compiles": None, "noVerdict": "Lean stopped at a limit"}])
            self.assertEqual(code, 1, out)
            self.assertIn(f"no verdict on PM.x:{key}, re-elaborated: Lean stopped at a limit", out)

    def test_a_mutant_that_is_not_classified_fails(self):
        m = {**mutant("PM.f", 0, False), "src": "q"}
        self.assertEqual(mutate.unclassified([self.F, statement("PM.y")], [m, mutant("PM.y", 0, False)]), [])
        for change, why in (({"taut": None}, "whether it is a tautology is not known"), ({"src": ""}, "it has no source"),
                            ({"src": "(PM.F.neg ?)"}, "a part of it was not rendered")):
            for mode in ("--full", "--quick"):
                with self.subTest(change=change, mode=mode):
                    code, out = run_full(part2=[self.F, {**m, **change}], mode=mode,
                                         reelab=[{"decl": "PM.f", "key": "control", "compiles": True, "taut": True}])
                    self.assertEqual(code, 1, out)
                    self.assertIn(f"not classified: PM.f:negate#0 ({why})", out)
            self.assertEqual(mutate.unclassified([{**self.F, **change}], []), [f"not classified: PM.f ({why})"])

    def test_what_lean_says_when_it_gives_up(self):
        """Runs Lean (about 2 s): the messages of its limits are among those that `gave_up` knows, and that of a wrong
        proof is not."""
        with tempfile.TemporaryDirectory() as d:
            path = pathlib.Path(d) / "x.lean"
            path.write_text("example : (List.range 9999).length = 9999 := by decide\n"
                            "set_option maxHeartbeats 1 in\ntheorem t (p q r s : Prop) : (p ∧ q) ∧ r ∧ s → (s ∧ r) ∧ q ∧ p :=\n"
                            "  by simp_all\nexample : 1 = 2 := rfl\n", encoding="utf-8")
            rc, errs, out = mutate.lean(path)
        self.assertIsNone(mutate.no_verdict(rc, errs, out), out)
        self.assertIn(5, errs, out)
        self.assertEqual(mutate.gave_up(out), errs - {5}, out)
        self.assertGreaterEqual(len(errs), 3, out)


class NotDecided(unittest.TestCase):
    """A mutant on which the kernel is stopped before it has an answer (docs/STATEMENT_MUTATION.md, "Not
    decided"): neither rejected nor accepted, counted, listed by statement, and a failure of the run
    unless expected.json lists it. No Lean runs, but for `test_from_the_kernel_to_the_exit_code`."""

    WHY = "stopped after 7 steps of the kernel"

    def test_all_rejected_passes(self):
        code, out = run_full(part2=[statement("PM.x"), mutant("PM.x", 0, False), mutant("PM.x", 1, False)])
        self.assertEqual(code, 0, out)
        self.assertIn("): 0 of 3 mutants, in 0 of 2 statements", out)

    def test_a_new_one_fails(self):
        part2 = [statement("PM.x"), statement("PM.y"), mutant("PM.x", 0, False), mutant("PM.x", 1, None, self.WHY),
                 mutant("PM.y", 0, None, self.WHY), mutant("PM.y", 1, None, self.WHY)]
        code, out = run_full(part2=part2, listed=["PM.x:negate#1", "PM.y:negate#1"])
        self.assertEqual(code, 1, out)
        self.assertIn("): 3 of 5 mutants, in 2 of 3 statements", out)
        self.assertIn(f"  PM.x: 1 of 2 mutants, 0 of them NEW ({self.WHY})", out)
        self.assertIn(f"  PM.y: 2 of 2 mutants, 1 of them NEW ({self.WHY})", out)
        self.assertIn(f"FAILED:\n  not decided: PM.y:negate#0 ({self.WHY})\n", out)
        self.assertIn("2 statements, 4 mutants, 0 accepted by the original proof term", out)

    def test_a_listed_one_passes_and_is_still_counted(self):
        code, out = run_full(part2=[statement("PM.x"), mutant("PM.x", 0, None, self.WHY)], listed=["PM.x:negate#0"])
        self.assertEqual(code, 0, out)
        self.assertIn("): 1 of 2 mutants, in 1 of 2 statements", out)

    def test_a_listed_one_that_is_decided_is_stale(self):
        code, out = run_full(part2=[statement("PM.x"), mutant("PM.x", 0, False)], listed=["PM.x:negate#0"])
        self.assertEqual(code, 1, out)
        self.assertIn("stale entry of expected.json (undecided): PM.x:negate#0", out)

    def test_an_accepted_one_fails(self):
        """The control: being listed as not decided does not excuse a mutant that the proof accepts."""
        code, out = run_full(part2=[statement("PM.x"), mutant("PM.x", 0, True)], listed=["PM.x:negate#0"])
        self.assertEqual(code, 1, out)
        self.assertIn("NEW survivor: PM.x:negate#0", out)
        self.assertIn("term survivor PM.x:negate#0", out)

    def test_an_undecided_control_fails(self):
        code, out = run_full(part2=[statement("PM.x", None, self.WHY), mutant("PM.x", 0, False)])
        self.assertEqual(code, 1, out)
        self.assertIn(f"control: not decided whether the proof of PM.x checks against its own statement ({self.WHY})", out)

    def test_from_the_kernel_to_the_exit_code(self):
        """Runs Lean (about 20 s). With a bound of one step, all direct comparisons are stopped: those of ✱9·401,
        whose normal forms are flagged, control and mutants. ✱38·1, whose normal forms contain
        constructors that the audit clears, needs no direct comparison, and is decided all the same. The planted
        statement `loose p q` does not depend on q, so its proof accepts one mutant. The driver fails on the
        accepted mutant, the undecided ones and the undecided control, and on nothing else."""
        names = ["PM.F9.f9_401", "PM.q38_1", "PMMutationPlanted.looseStatement"]
        with contextlib.redirect_stdout(io.StringIO()):
            recs = mutate.run_meta("part2", only=",".join(names), name="undecided-test", direct_steps=1)
        stmts = {r["decl"]: r for r in recs if r["part"] == "stmt"}
        muts = [r for r in recs if r["part"] == "mut"]
        self.assertEqual(sorted(stmts), names)
        verdicts = {d: [m["survives"] for m in muts if m["decl"] == d] for d in names}
        self.assertEqual(verdicts["PM.F9.f9_401"], [None] * 25)
        self.assertEqual(verdicts["PM.q38_1"], [False] * 4)
        accepted = [m for m in muts if m["survives"]]
        self.assertEqual([(m["decl"], m["op"], m["mutant"]) for m in accepted],
                         [("PMMutationPlanted.looseStatement", "substOcc q p", "PMMutationPlanted.loose p p")])
        self.assertEqual([stmts[d]["control"] for d in names], [None, True, True])
        self.assertEqual({m["undecided"] for m in muts if m["survives"] is None},
                         {"stopped after 1 steps of the kernel"})
        code, out = run_full(part2=[*stmts.values(), *muts])
        self.assertEqual(code, 1, out)
        failed = out[out.index("FAILED:"):].splitlines()[1:]
        self.assertEqual(sum("  not decided: PM.F9.f9_401:" in x for x in failed), 25)
        self.assertIn("  term survivor PMMutationPlanted.looseStatement:substOcc q p#0", failed)
        self.assertEqual(sum("control: not decided whether the proof of PM.F9.f9_401 " in x for x in failed), 1)
        self.assertEqual(len(failed), 27)


class Counted(unittest.TestCase):
    """A part of the check cannot fall away unseen: --full and --quick compare the statements and mutants of each module
    with those that expected.json lists, by number and by a digest of which they are, and in every mode a statement must
    have a mutant, and as many records of mutants as its own record says, and nothing two records. No Lean runs."""

    PART2 = [statement("PM.x"), mutant("PM.x", 0, False), mutant("PM.x", 1, False)]
    BASIC = {"PM.Basic": [1, 1, "b32c3fd4929b8b93"]}

    def fails(self, message, **kw):
        code, out = run_full(**kw)
        self.assertEqual(code, 1, out)
        self.assertIn(message, out[out.index("FAILED:"):])

    def counts(self, part2):
        """The `counts` of expected.json for a run with these records."""
        return {**self.BASIC, **mutate.count_mutants([part2[0]], part2[1:])}

    def test_the_listed_numbers_pass(self):
        code, out = run_full(part2=self.PART2, counts=self.counts(self.PART2))
        self.assertEqual(code, 0, out)
        self.assertIn("each of the 2 modules: as listed in expected.json, 2 and 3 in all", out)

    def test_any_other_number_fails(self):
        for listed in ([1, 3, "x"], [1, 1, "x"], [2, 2, "x"], [0, 2, "x"]):
            with self.subTest(listed=listed):
                self.fails(f"counts of PM.M: 1 statements and 2 mutants, where expected.json lists {listed[0]} and "
                           f"{listed[1]}", part2=self.PART2, counts={**self.BASIC, "PM.M": listed})

    def test_a_module_that_is_gone_or_new_fails(self):
        self.fails("counts of PM.M: 0 statements and 0 mutants, where expected.json lists 1 and 2",
                   counts=self.counts(self.PART2))
        self.fails("counts of PM.M: 1 statements and 2 mutants, where expected.json lists 0 and 0",
                   part2=self.PART2, counts=self.BASIC)

    def test_a_statement_without_mutants_fails(self):
        self.fails("no mutant of PM.y", part2=[*self.PART2, statement("PM.y")])

    def test_a_lost_record_fails(self):
        self.fails("PM.x: its record gives 3 mutants, and 2 have a record",
                   part2=[{**self.PART2[0], "mutants": 3}, *self.PART2[1:]])
        self.fails("a mutant of PM.y, which has no record", part2=[*self.PART2, mutant("PM.y", 0, False)])

    def test_others_in_the_same_number_fail(self):
        """A review's cases: one mutant lost and another gained, or two exchanged, so that no number changes."""
        listed = self.counts([self.PART2[0], *({**m, "mutant": x} for m, x in zip(self.PART2[1:], "ab"))])
        for a, b in (((0, "a"), (2, "b")), ((0, "b"), (1, "a")), ((0, "a"), (1, "a"))):
            for mode in ("--full", "--quick"):
                with self.subTest(a=a, b=b, mode=mode):
                    self.fails("mutants of PM.M: as many as expected.json lists, but not the same", mode=mode, counts=listed,
                               part2=[self.PART2[0], *({**mutant("PM.x", i, False), "mutant": x} for i, x in (a, b))])

    def test_two_records_of_one_fail(self):
        self.fails("two records of the mutant PM.x:negate#0", part2=[*self.PART2, self.PART2[1]])
        self.fails("two records of the statement PM.x", part2=[*self.PART2, self.PART2[0]])

    def test_compare_methods_counts_too(self):
        """A review's case: one statement asked for has no mutant, and another supplies the verdicts."""
        both = {"controlDirect": True, "controlNormal": True, "defeqMs": 0, "normalMs": 0}
        part2 = [{**statement("PM.x"), **both, "mutants": 1}, {**mutant("PM.x", 0, False), "survivesDirect": False,
                                                              "survivesNormal": False}]
        for more, code in (([], None), ([{**statement("PM.y"), **both, "mutants": 0}], 1)):
            with mock.patch.object(mutate, "build", lambda: None), mock.patch.object(mutate, "audit_report", lambda r: None), \
                    mock.patch.object(mutate, "run_meta", lambda *a, **kw: part2 + more), \
                    mock.patch.object(sys, "argv", ["mutate.py", "--compare-methods", "--only", "PM.x"]), \
                    contextlib.redirect_stdout(io.StringIO()) as out:
                got = None
                try:
                    mutate.main()
                except SystemExit as e:
                    got = e.code
            self.assertEqual(got, code, out.getvalue())
            self.assertEqual("no mutant of PM.y" in out.getvalue(), bool(more))

    def test_the_list_covers_the_chapters(self):
        """Without Lean: each file PM/Star*.lean has in `counts` as many statements as it has theorems named by a
        number alone, so a new chapter that is not in the list fails here at once, and not in the long run only."""
        counts = json.loads(mutate.EXPECTED.read_text(encoding="utf-8"))["counts"]
        found = {}
        for p in sorted((ROOT / "PM").glob("Star*.lean")):
            n = len(re.findall(r"^(?:@\[[^\]]*\]\s*)?theorem q\d[\d_]*(?![\w'])", p.read_text(encoding="utf-8"), re.M))
            if n:
                found[f"PM.{p.stem}"] = n
        self.assertGreater(len(found), 25)
        self.assertEqual({m: c[0] for m, c in counts.items() if m.startswith("PM.Star")}, found)

    def test_the_page_has_the_same_totals(self):
        counts = json.loads(mutate.EXPECTED.read_text(encoding="utf-8"))["counts"].values()
        page = " ".join((ROOT / "docs" / "STATEMENT_MUTATION.md").read_text(encoding="utf-8").split())
        totals = f"{sum(c[1] for c in counts):,} mutants of {sum(c[0] for c in counts):,} statements"
        self.assertTrue(totals in page, f"docs/STATEMENT_MUTATION.md does not say {totals!r}")

    def test_a_panic_fails(self):
        with mock.patch.object(mutate, "lean", lambda *a, **kw: (0, set(), "PANIC at x")), \
                contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as e:
            mutate.run_meta("part2", name="panic-test")
        self.assertIn("panicked", str(e.exception.code))


class Wiring(unittest.TestCase):
    """Where the tiers run (docs/STATEMENT_MUTATION.md, "Where it runs"): --quick in tests/run_all.sh and
    as check 0 of scripts/prove2me/verify.py, which an export must pass before upload; --full in
    scripts/release_check.sh. Check 0 runs with stand-in tools, so no Lean runs."""

    def test_run_all_and_release_check(self):
        run_all = (ROOT / "tests" / "run_all.sh").read_text(encoding="utf-8")
        self.assertRegex(run_all, r"\npython3 scripts/mutation/mutate\.py --quick \|\| fail ")
        release = (ROOT / "scripts" / "release_check.sh").read_text(encoding="utf-8")
        self.assertRegex(release, r'\npython3 scripts/mutation/mutate\.py --full \$\{MUTATION_JOBS:\+--jobs "\$MUTATION_JOBS"\} \|\| fail ')

    def test_export_check_fails_with_the_tool(self):
        spec = importlib.util.spec_from_file_location("verify", ROOT / "scripts" / "prove2me" / "verify.py")
        verify = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(verify)
        self.assertIn('rep["mutation"], ok = mutation_check(P["repo"], skip=no_mutation)',
                      inspect.getsource(verify.main))
        self.assertIn('no_mutation = "--no-mutation" in argv', inspect.getsource(verify.main))
        self.assertIn('failed.append("mutation")', inspect.getsource(verify.main))
        with tempfile.TemporaryDirectory() as d:
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertFalse(verify.mutation_check(d)[1], "a commit without the tool passed")
            tool = pathlib.Path(d) / "scripts" / "mutation" / "mutate.py"
            tool.parent.mkdir(parents=True)
            for rc, passes in ((0, True), (1, False)):
                tool.write_text("import sys\nassert sys.argv[1:] == ['--quick']\n"
                                f"print('statement mutation: stand-in')\nsys.exit({rc})\n")
                with contextlib.redirect_stdout(io.StringIO()):
                    rep, ok = verify.mutation_check(d)
                self.assertEqual((ok, rep["rc"]), (passes, rc))

    def test_no_mutation_only_for_a_commit_without_the_tool(self):
        """--no-mutation (a commit that predates scripts/mutation, such as the 1.0.0 export): the check is
        skipped and the report says so and why; given for a commit that has the tool, the check fails and
        the tool is not run."""
        spec = importlib.util.spec_from_file_location("verify", ROOT / "scripts" / "prove2me" / "verify.py")
        verify = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(verify)
        with tempfile.TemporaryDirectory() as d:
            with contextlib.redirect_stdout(io.StringIO()) as out:
                rep, ok = verify.mutation_check(d, skip=True)
            self.assertTrue(ok)
            self.assertEqual((rep["rc"], rep["skipped"]), (None, True))
            self.assertIn("--no-mutation", rep["reason"])
            self.assertIn("no scripts/mutation/mutate.py", rep["reason"])
            self.assertIn("SKIPPED", out.getvalue())
            json.dumps(rep)
            tool = pathlib.Path(d) / "scripts" / "mutation" / "mutate.py"
            tool.parent.mkdir(parents=True)
            ran = pathlib.Path(d) / "ran"
            tool.write_text(f"open({str(ran)!r}, 'w').close()\n")
            with contextlib.redirect_stdout(io.StringIO()):
                rep, ok = verify.mutation_check(d, skip=True)
            self.assertFalse(ok, "--no-mutation skipped a commit that has the tool")
            self.assertFalse(rep["skipped"])
            self.assertFalse(ran.exists(), "the tool ran under --no-mutation")


class MethodsAgree(unittest.TestCase):
    """The comparison by normal forms gives the same verdicts as the direct one (docs/STATEMENT_MUTATION.md,
    "How a mutant is compared"), on a fixed sample: one statement of each module with mutants up to ✱25,
    and three from ✱38 on, whose normal forms contain constructors that the audit clears, each among
    the quicker ones for the direct comparison. ✱1·4 carries the seeded slip; ✱9·401's normal forms are
    flagged by the audit, so its comparisons fall back to the direct one. Runs Lean (about 20 s); the full
    comparison is `mutate.py --compare-methods`."""

    SAMPLE = ["PM.Thm.perm", "PM.t2_06", "PM.pm2_75", "PM.t4_87", "PM.QL.t4_87", "PM.F9.f9_401",
              "PM.q10_413", "PM.q11_4", "PM.q13_182", "PM.q14_144", "PM.q20_23", "PM.q21_24", "PM.q22_49",
              "PM.q23_73", "PM.q24_482", "PM.q25_402", "PM.q38_1", "PM.q50_1", "PM.q55_1"]

    def test_a_disagreement_fails(self):
        """The report the run fails on, without Lean: one mutant and one control that differ, one fallback, and
        one on which the direct comparison was stopped, which is no agreement and no disagreement."""
        stmt = {"part": "stmt", "decl": "PM.x", "module": "PM.M", "defeqMs": 0, "normalMs": 0,
                "controlDirect": True, "controlNormal": True}
        mut = {"part": "mut", "decl": "PM.x", "op": "negate", "i": 0, "survivesDirect": False}
        recs = [dict(stmt, controlNormal=False), dict(mut, survivesNormal=True), dict(mut, i=1, survivesNormal=None),
                dict(mut, i=2, survivesNormal=False), dict(mut, i=3, survivesNormal=False, survivesDirect=None)]
        with contextlib.redirect_stdout(io.StringIO()) as out:
            problems = mutate.compare_report(recs)
        self.assertEqual(len(problems), 2)
        self.assertIn("2 disagreements, 1 fallbacks, 1 on which the direct comparison was stopped", out.getvalue())

    def test_a_comparison_of_nothing_fails(self):
        """A name that `--only` or `--modules` gives and no statement has, and a run without a mutant on which both
        comparisons gave a verdict."""
        stmt = {"part": "stmt", "decl": "PM.x", "module": "PM.M"}
        mut = {"part": "mut", "decl": "PM.x", "survivesDirect": False, "survivesNormal": False}
        self.assertEqual(mutate.compare_coverage([stmt, mut], "PM.M", "PM.x"), [])
        self.assertEqual(mutate.compare_coverage([stmt, mut], "", ""), [])
        self.assertEqual(mutate.compare_coverage([stmt, mut], "PM.M,PM.N", "PM.x,PM.y"),
                         ["no statement of the module PM.N", "no statement of the declaration PM.y"])
        for one in ("survivesDirect", "survivesNormal"):
            self.assertEqual(mutate.compare_coverage([stmt, {**mut, one: None}], "", ""),
                             ["no mutant has two verdicts, so nothing was compared"])

    recs = None

    @classmethod
    def sample_run(cls):
        if cls.recs is None:
            with contextlib.redirect_stdout(io.StringIO()):
                cls.recs = mutate.run_meta("part2", "both", only=",".join(cls.SAMPLE), name="compare-test")
        return cls.recs

    def test_witness_routed_to_direct(self):
        """The case the audit once missed (docs/STATEMENT_MUTATION.md, "How a mutant is compared"): two
        statements equal for the direct comparison by proof irrelevance, whose normal forms differ
        because a recursor on a proof-valued projection is stuck. With the audit bypassed the two
        comparisons disagree; the audit flags the projection, so `direct` decides and they agree. The
        meta-program fails if the projection is not flagged; this pins the record. The same for the
        second witness, whose proof is a variable of a type that is a proposition only behind an
        irreducible definition (the kernel unfolds it), and for the two unit-like projections, the
        second of a type that is `PUnit` behind an irreducible definition. And the failed
        classification: three propositions containing a subterm whose type cannot be inferred,
        normalized in one state in that order, each falling back (the third once did not)."""
        st = next(r for r in self.sample_run() if r["part"] == "selfTest")
        for key, proof in (("witness", "projection PMNfTest.ProofBox.1"), ("hiddenProofWitness", "variable h")):
            w = st[key]
            self.assertEqual((w["direct"], w["normalAuditBypassed"]), (True, False), key)
            self.assertFalse(w["auditClean"], key)
            self.assertIn(proof, w["proofs"], key)
            self.assertEqual(w["verdict"], w["direct"], key)
        self.assertIn("projection PMNfTest.UnitBox.1", st["unitProjection"])
        self.assertIn("projection PMNfTest.HiddenUnitBox.1", st["hiddenUnitProjection"])
        self.assertEqual(st["failedClassification"],
                         [{"decl": f"PMNfTest.failed{k}", "normalFormReached": False, "auditClean": True,
                           "fellBack": True} for k in ("First", "Second", "Third")])

    def test_planted_constructors_and_bound(self):
        """A constructor of a structure is flagged where it may be applied to the projections of one term, and
        where the kernel finds the planted function equal to the identity it is flagged; the bound of the
        direct comparison leaves an equal and an unequal pair undecided, and without it they are accepted and
        rejected; a proof bound beside a number is flagged as a proof. The meta-program fails otherwise; this pins
        the record."""
        st = next(r for r in self.sample_run() if r["part"] == "selfTest")
        self.assertEqual([(r["decl"].split(".")[-1], r["flagged"], r["equalToArgument"]) for r in st["constructors"]],
                         [("etaPair", True, True), ("etaPairUnderLambda", True, True), ("etaPairUnitField", True, True),
                          ("etaPairUnitFunction", True, True), ("partialPair", True, None),
                          ("swappedPair", False, False), ("literalPair", False, False)])
        self.assertEqual([(r["decl"], r["flagged"]) for r in st["betweenStatements"]],
                         [("PMNfTest.etaPair", [True, True]), ("PMNfTest.unitProjection", [True, True]),
                          ("PMNfTest.closedProof", [True, True])])
        self.assertIn("variable h", st["binders"])
        self.assertEqual([(r["decl"], r["bounded"], r["verdict"]) for r in st["slow"]],
                         [("PMNfTest.slowEqual", None, True), ("PMNfTest.slowUnequal", None, False)])

    def test_identical_verdicts(self):
        recs = self.sample_run()
        with contextlib.redirect_stdout(io.StringIO()):
            problems = mutate.compare_report(recs)
        self.assertEqual(problems, [])
        stmts = {r["decl"]: r for r in recs if r["part"] == "stmt"}
        muts = [r for r in recs if r["part"] == "mut"]
        self.assertEqual(sorted(stmts), sorted(self.SAMPLE))
        compared = [m for m in muts if m["survivesNormal"] is not None]
        self.assertGreater(len(compared), 300)
        self.assertEqual([m for m in muts if m["survivesDirect"] is None], [])
        # every statement but ✱9·401 is decided by its normal forms, mutants and control alike
        for d, s in stmts.items():
            self.assertEqual(s["fallbacks"] == 0, d != "PM.F9.f9_401", d)
            self.assertTrue(s["control"] and s["controlDirect"], d)
        slip = [m for m in muts if m["decl"] == "PM.Thm.perm" and m["src"] == "(PM.F.imp (PM.F.or p q) (PM.F.or p p))"]
        self.assertEqual([(m["survivesDirect"], m["survivesNormal"]) for m in slip], [(False, False)])


class Expected(unittest.TestCase):
    def test_classes_and_ids(self):
        e = json.loads((ROOT / "scripts" / "mutation" / "expected.json").read_text(encoding="utf-8"))
        ids = []
        for cat in mutate.CATEGORIES:
            for x in e[cat]:
                self.assertIn(x["class"], e["classes"], x["id"])
                ids.append(x["id"])
        self.assertEqual(len(ids), len(set(ids)))


if __name__ == "__main__":
    unittest.main()

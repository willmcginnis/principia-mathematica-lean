"""metamath/pm-ramified-compr.mm: pm-ramified.mm without the axiom of reducibility and with comprehension at the
lowest order, written by scripts/pm_mm/ramified_compr.py. The committed file is what the script writes and passes
its checks; its new assumptions, and the theorems that no Lean statement is compared with, are pinned here, apart
from the script; Lean proves each assumption (scripts/pm_mm/ramified_sound.py); every assumption is true, and
✱13·101 false, in a structure of two individuals, and in another with ✱12·11 true (scripts/pm_mm/ramified_models.py);
planted faults are each reported.

TestVerifiers runs the three verifiers of tests/test_pm_mm.py, named by the same environment variables: each
must accept the file, and not a copy in which a proof takes the clause for f!x at f!(x, z), nor one without the
rule of comprehension; and each accepts a copy in which one theorem is another under its label, which the pinned
statements catch, and one in which a proof puts `Lowest q` in for a formula, which the script's checks catch.
"""
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT
import test_pm_mm as pmt  # noqa: E402  (the verifiers, and how their verdicts are read)

sys.path.insert(0, str(ROOT / "scripts" / "pm_mm"))
import pm_ramified  # noqa: E402
import ramified_compr as rc  # noqa: E402
import ramified_models  # noqa: E402
import ramified_sound  # noqa: E402
import ramified_star13_20 as star  # noqa: E402

# the assumptions of Part 7: (hypotheses, statement, `$d` pairs), written here by hand
PINNED = {
    "wlow": ([], "wff Lowest p", []),
    "lo-app1": ([], "|- Lowest ( f! x )", []),
    "lo-app2": ([], "|- Lowest ( f!! x y )", []),
    "lo-neg": (["|- Lowest p"], "|- Lowest -. p", []),
    "lo-or": (["|- Lowest p", "|- Lowest q"], "|- Lowest ( p \\/ q )", []),
    "lo-all": (["|- Lowest p"], "|- Lowest ( all ( \\ x . p ) )", []),
    "lo-conv": (["|- Lowest p", "|- [ p =Df q ]"], "|- Lowest q", []),
    "cmp-1": (["|- Lowest p"], "|- ( ex ( \\ f! . ( fiff ( \\ x . p ) ( \\ x . ( f! x ) ) ) ) )", [["f!", "p"]]),
    "cmp-2": (["|- Lowest p"], "|- ( ex ( \\ f!! . ( all ( \\ x . ( all ( \\ y . ( p <-> ( f!! x y ) ) ) ) ) ) ) )",
              [["f!!", "p"], ["x", "y"]]),
}

# the theorems of Part 8 whose statements Lean does not print, written here by hand: the lemma on judgments and the ten
# whose proofs use comprehension. (hypotheses, statement, `$d` pairs of variables in them); a pair of variables of
# two sorts, such as f!! and z, excludes nothing
THEOREMS = {
    "bt-both": ([], "|- [ ( ( \\ x . ( f!! x x ) ) y ) =Df ( f!! y y ) ]", [["f!!", "x"]]),
    "c13.101": (["|- Lowest p"], "|- ( ( x = y ) -> ( ( ( \\ w . p ) x ) -> ( ( \\ w . p ) y ) ) )", []),
    "c13.12": (["|- Lowest p"], "|- ( ( x = y ) -> ( ( ( \\ w . p ) x ) <-> ( ( \\ w . p ) y ) ) )", []),
    "c13.101-left": ([], "|- ( ( x = y ) -> ( ( f!! x z ) -> ( f!! y z ) ) )", []),
    "c13.101-right": ([], "|- ( ( x = y ) -> ( ( f!! z x ) -> ( f!! z y ) ) )", []),
    "c13.101-both": ([], "|- ( ( x = y ) -> ( ( f!! x x ) -> ( f!! y y ) ) )", []),
    "c13.101-all": ([], "|- ( ( x = y ) -> ( ( all ( \\ z . ( f!! x z ) ) ) -> ( all ( \\ z . ( f!! y z ) ) ) ) )",
                    [["x", "z"], ["y", "z"]]),
    "c13.12-all": ([], "|- ( ( x = y ) -> ( ( all ( \\ z . ( ( f!! x z ) \\/ ( f!! z z ) ) ) ) <-> "
                       "( all ( \\ z . ( ( f!! y z ) \\/ ( f!! z z ) ) ) ) ) )",
                   [["f!!", "z"], ["x", "z"], ["y", "z"]]),
    "c13.12-all-p1": ([], "|- ( ( x = y ) -> ( ( all ( \\ g! . ( ( g! x ) \\/ ( f!! x x ) ) ) ) <-> "
                          "( all ( \\ g! . ( ( g! y ) \\/ ( f!! y y ) ) ) ) ) )",
                      [["f!!", "g!"], ["g!", "x"], ["g!", "y"]]),
    "c13.12-ident": ([], "|- ( ( x = y ) -> ( ( x = z ) <-> ( y = z ) ) )", []),
    "c13.16": ([], "|- ( ( x = y ) -> ( y = x ) )", []),
}

_lean = []


def lean():
    if not _lean:
        _lean.append(rc.lean_side())
    return _lean[0]


def text():
    return rc.OUT.read_bytes().decode("utf-8")


def problems(t, trees=None, thms=None, base=None):
    r, s = lean()
    return rc.problems(t, base or rc.base_text(), trees or r, thms or s)


def not_as_pinned(db, table):
    """The labels of `table` whose assertion in the database is not the one written there."""
    def frame(a):
        return [" ".join(m[2]) for m in a.essentials], " ".join(a.toks), sorted(map(sorted, a.dvs))
    return [lab for lab in table if lab not in db.labels or frame(db.labels[lab]) != table[lab]]


class TestPmRamifiedCompr(unittest.TestCase):
    def test_up_to_date_and_checked(self):
        p = subprocess.run([sys.executable, "scripts/pm_mm/ramified_compr.py", "--check"], cwd=ROOT,
                           capture_output=True, text=True, timeout=1800)
        self.assertEqual(p.returncode, 0, p.stdout[-3000:] + p.stderr[-3000:])
        self.assertIn(" 0 problem(s)", p.stdout)

    def test_the_file_passes(self):
        """The control for the plants below."""
        self.assertEqual(problems(text()), [])

    def test_the_assumptions_are_the_pinned_ones(self):
        db = rc.read_db(text())
        self.assertEqual(list(PINNED), rc.ASSUMED)
        self.assertEqual(not_as_pinned(db, PINNED), [])
        self.assertFalse(pm_ramified.REDUCIBILITY_RULES & set(db.labels))

    def test_the_theorems_not_compared_with_lean_are_the_pinned_ones(self):
        """Every theorem of the file is one of pm-ramified.mm's, one the reader reads, or one of THEOREMS, and those
        state what is written there. A copy in which ✱13·101 at f!(z, x) stands under the label of ✱13·101 at
        f!(x, z), with its proof, has no other fault to report: the table names it. So does it a hypothesis or a
        `$d` that is not the pinned one."""
        t = text()
        db = rc.read_db(t)
        self.assertEqual(not_as_pinned(db, THEOREMS), [])
        base, read = rc.read_db(rc.parts_1_to_6(rc.base_text())), {u["label"] for u in lean()[0]["theorems"]}
        rest = [lab for lab in db.order if db.labels[lab].kind == "$p" and lab not in base.labels and lab not in read
                and lab not in star.labels(False)]
        self.assertEqual(rest, list(THEOREMS))
        swapped = rc.plant("left-for-right", t)
        self.assertEqual(problems(swapped), [])
        self.assertEqual(not_as_pinned(rc.read_db(swapped), THEOREMS), ["c13.101-left"])
        for old, new, lab in (("c13.101.1 $e |- Lowest p $.", "c13.101.1 $e |- Lowest -. p $.", "c13.101"),
                              ("  c13.16 $p", "  $d x y $.\n  c13.16 $p", "c13.16")):
            with self.subTest(lab):
                changed = pm_ramified._replace_once(t, old, new)
                self.assertEqual(not_as_pinned(rc.read_db(changed), THEOREMS), [lab])

    def test_a_citation_changed_in_both_files_fails(self):
        """✱9·2 citing ✱10·1 itself where Lean's proof cites the theorem, in this file and in pm-ramified.mm alike, so
        that the two agree: the comparison with Lean's proof reports it, and nothing else does."""
        both = [pm_ramified.plant("citation-drift", t) for t in (text(), rc.base_text())]
        bad = problems(both[0], base=both[1])
        self.assertEqual(len(bad), 1, bad)
        self.assertTrue(bad[0].startswith("q9_2: its proof does not follow the Lean proof term: ax-10.1 "), bad)

    def test_plants_fail(self):
        t = text()
        for kind, msg in (("letter", "lo-bad: mentions a letter"), ("predicative-quantifier", "'lo-bad'"),
                          ("lowest-put-in", "pr-low: its proof puts `Lowest A` in for a formula variable"),
                          ("without-comprehension", "the assumptions after Part 6 are")):
            with self.subTest(kind):
                bad = problems(rc.plant(kind, t))
                self.assertTrue(any(msg in b for b in bad), bad)

    def test_the_checks_of_pm_ramified_apply(self):
        """The plants of pm_ramified.py on the syntax, on terms of an atomic sort, on a judgment put in for a
        formula and on a proof's citations each fail here too; a label a proof lists and does not use is not
        counted as used."""
        t = text()
        for kind, msg in (("syntax-dv", "wap-p2: a syntax statement with $d"),
                          ("syntax-hypothesis", "wfiff-p1: a syntax statement with a hypothesis"),
                          ("syntax-sort", "wfiff-p1: the syntax statement"),
                          ("predicative-term", "tbad: a syntax axiom builds a term of sort p1"),
                          ("predicative-application", "tbad: a syntax axiom builds a term of sort p1"),
                          ("judgment-put-in", "pr-jdg: its proof puts a judgment in for a formula variable")):
            with self.subTest(kind):
                bad = problems(pm_ramified.plant(kind, t))
                self.assertTrue(any(msg in b for b in bad), bad)
        listed = pm_ramified._replace_in(t, "q9_2", "( q10_1 )", "( q10_1 cmp-1 )")
        self.assertEqual(pm_ramified.cited(listed, rc.read_db(listed))["q9_2"], {"q10_1"})
        self.assertNotIn("cmp-1", pm_ramified.axiom_traces(listed, rc.read_db(listed))["q9_2"])
        drift = pm_ramified._replace_in(t, "impIff_neg", " t4_11 ", " t4_1 ")
        self.assertTrue(any(b.startswith("impIff_neg: its proof does not follow") for b in problems(drift)))

    def test_a_change_on_leans_side_fails(self):
        """A theorem's statement, or a theorem its Lean proof names, changed in Lean's output."""
        reader, thms = lean()
        changed = {k: dict(v) for k, v in thms.items()}
        changed["impIff_neg"]["stmt"] = changed["impIff_neg"]["stmt"].replace("-. p", "p")
        self.assertTrue(any(b.startswith("impIff_neg: statement") for b in problems(text(), thms=changed)))
        trees = {"theorems": [dict(t) for t in reader["theorems"]]}
        for t in trees["theorems"]:
            if t["label"] == "impIff_all":
                t["proof"] = {"ref": "q10_1", "args": [], "d": []}
        self.assertTrue(any(b.startswith("impIff_all: its proof does not follow") for b in problems(text(), trees=trees)))
        fewer = {"theorems": [u for u in reader["theorems"] if u["label"] != "impIff_all"]}
        self.assertIn("impIff_all: a theorem the reader does not read", problems(text(), trees=fewer))
        fewer = {"theorems": [u for u in reader["theorems"] if u["label"] != "q9_2"]}
        self.assertEqual(problems(text(), trees=fewer), ["q9_2: a theorem of Part 6 the reader does not read"])

    def test_part_9(self):
        """Part 9 has the propositions of pm-ramified.mm's Part 7 but the 17 of BY_REDUCIBILITY, and ✱13·15 is in Part 8;
        those that use comprehension are the ones the page names; Lean accepts the statements; a theorem taken out, or
        one of the 17 put in as an assumption, is reported."""
        t = text()
        db = rc.read_db(t)
        proved = {lab for lab in star.STATEMENTS if lab in db.labels}
        self.assertEqual(proved, set(star.STATEMENTS) - set(star.BY_REDUCIBILITY))
        self.assertEqual((len(proved), len(star.BY_REDUCIBILITY)), (28, 17))
        self.assertEqual(ramified_sound.statement_problems(t)[0], [])
        trace = pm_ramified.axiom_traces(t, db)
        page = (ROOT / "docs" / "PM_RAMIFIED.md").read_text(encoding="utf-8")
        for s in star.STATEMENTS.values():
            verdict = ("no proof" if s.label not in proved else "comprehension" if "cmp-1" in trace[s.label] else "logic")
            row = next(ln for ln in page.splitlines() if ln.startswith(f"| {s.number} |"))
            self.assertTrue(row.split("|")[3].strip().startswith(verdict), row)
        gone = pm_ramified._cut(t, "q20_52")
        self.assertIn("q20_52: not proved in the file", problems(gone))
        self.assertTrue(any("Part 9 is not what" in b for b in problems(t + "\n" + star._assumed(t, "q13_12", (
            star.STATEMENTS["q13_12"].statement)))))

    def test_back_to_13_101(self):
        """In a copy with the 17 assumed, ✱13·101 is proved 17 times, each time from one of them and
        with no `$d`, as pm-ramified.mm has it; in a copy with ✱13·101
        assumed, the 14 of ✱13 and ✱14 are proved, and nothing else is assumed. TestVerifiers has both copies accepted."""
        t = text()
        for kind, assumed in (("back", star.BY_REDUCIBILITY), ("forth", ["q13_101"])):
            more = rc.plant(kind, t)
            db, trace = rc.read_db(more), pm_ramified.axiom_traces(more, rc.read_db(more))
            old = rc.read_db(t).labels
            new = [lab for lab in db.order if lab not in old]
            self.assertEqual([lab for lab in new if db.labels[lab].kind == "$a"], assumed)
            mine = [lab for lab in new if db.labels[lab].kind == "$p"]
            if kind == "back":
                self.assertEqual(mine, [f"13.101-{how}-{lab}" for lab in assumed for how in ("at", "by")])
                for lab in assumed:
                    a = db.labels[f"13.101-by-{lab}"]
                    self.assertEqual((" ".join(a.toks), a.essentials, a.dvs), (star.Q13_101, [], set()))
                    self.assertEqual(trace[f"13.101-by-{lab}"] & set(assumed), {lab})
            else:
                self.assertEqual({lab for lab in mine if lab != "desc-at"},
                                 {lab for lab in star.BY_REDUCIBILITY if not lab.startswith("q20")})
                self.assertEqual(len(mine), 15)
                self.assertFalse([lab for lab in mine if "q13_101" not in trace[lab]])
            for lab in assumed:
                stmt = star.Q13_101 if lab == "q13_101" else star.STATEMENTS[lab].statement
                self.assertEqual(" ".join(db.labels[lab].toks), stmt)

    def test_which_theorems_use_what(self):
        """Of the theorems of Part 8, one uses the clause for a quantifier over individuals, none the rule at two individuals; the
        two examples of the step for a quantifier, and ✱13·101 at f!(x, x), use beta into f!(x, x)."""
        t = text()
        t = t[:t.index(rc.MARK9)]
        trace, cites = pm_ramified.axiom_traces(t, rc.read_db(t)), pm_ramified.cited(t, rc.read_db(t))
        self.assertEqual({lab for lab in cites if "bt-both" in cites[lab]}, {"c13.101-both", "c13.12-all", "c13.12-all-p1"})
        self.assertEqual({lab for lab in trace if "lo-all" in trace[lab]}, {"c13.101-all"})
        self.assertEqual({lab for lab in trace if "cmp-2" in trace[lab]}, set())
        self.assertEqual({lab for lab in trace if "cmp-1" in trace[lab]}, {g[0] for g in rc.GLUE})

    def test_the_page_gives_the_files_counts(self):
        db = rc.read_db(text())
        says = [a for a in map(db.labels.get, db.order) if a.kind == "$a" and a.toks[0] == "|-"]
        page = " ".join((ROOT / "docs" / "PM_RAMIFIED.md").read_text(encoding="utf-8").split())
        n = sum(1 for a in says for _ in ramified_sound.identifications(a.variables(), a.dvs))
        self.assertIn(f"with the five definitions of Part 9, it has {len(says)} that assert something", page)
        self.assertIn(f"has Lean prove that file's assumptions, as {n} Lean statements", page)
        used = set().union(*pm_ramified.cited(text(), db).values())
        base = rc.read_db(rc.base_text())
        base_used = set().union(*pm_ramified.cited(rc.base_text(), base).values())
        unused = {a.label for a in says if a.label not in used}
        before = {lab for lab in base.order if lab.startswith(("df-", "cv-")) and base.labels[lab].kind == "$a"
                  and lab not in base_used}
        self.assertEqual(unused & set(rc.ASSUMED), {"lo-conv", "cmp-2"})
        self.assertEqual(unused - set(rc.ASSUMED) - before, {"df-ex-p2", "cv-all-p2", "cv-red-p2"})
        self.assertEqual(before - unused, {"cv-bap2b"})
        self.assertEqual(len(before & unused), 6)
        self.assertIn("In `pm-ramified-compr.mm` no proof uses `lo-conv` or `cmp-2`, which complete the "
                      "principle, nor, now that ✱12·11 is gone, `df-ex-p2`, `cv-all-p2` and `cv-red-p2`. Its proofs do use "
                      "`cv-bap2b`; the other six rules unused in `pm-ramified.mm` are unused here too.", page)
        for g in [rc.BETA] + rc.GLUE:
            self.assertIn(f"`{g[0]}`", page)


class TestSound(unittest.TestCase):
    def test_lean_proves_every_assumption(self):
        self.assertEqual(ramified_sound.problems(text())[0], [])

    def test_lean_refuses_comprehension_without_its_condition(self):
        """cmp-1 at a formula that contains its bound f!. The rule is false then, which TestModels shows: that
        Lean refuses the proof given for the rule shows only that this proof fails."""
        bad = ramified_sound.problems(rc.plant("cmp-dv-off", text()))[0]
        self.assertEqual([b.split(":")[0] for b in bad], ["cmp-1"])


class TestModels(unittest.TestCase):
    def test_the_claims_hold(self):
        out, found = rc.model_problems(text())
        self.assertEqual(out, [])
        self.assertEqual(len(found), len(rc.CLAIMS))

    def test_lowest_inside_a_formula(self):
        """The structures give `Lowest A` a truth value inside a formula too: the claims hold of the copy in which a
        proof puts `Lowest q` in for a formula variable, and of two formulas with `Lowest` inside one is true and one
        false."""
        t = rc.plant("lowest-put-in", text())
        self.assertEqual(rc.model_problems(t)[0], [])
        extra = {**rc.NOT_IN_FILE, "true": ("|- ( Lowest p -> Lowest -. p )", []), "false": ("|- ( q \\/ Lowest p )", [])}
        self.assertEqual(ramified_models.problems(t, [(rc.ONLY_CONSTANT, set(), {"false"}, {"true"})], extra=extra)[0], [])

    def test_with_12_11_added(self):
        """With ✱12·11 added to the file every assumption is true in FIXED, and ✱12·1 and ✱13·101 are false, so
        ✱12·11 does not give them. Of ✱10's rules at functions of two individuals, which the file lacks, only
        ✱10·11 fails there. With the quantifiers over those functions read in the usual way ✱12·11 is false."""
        stmt, dvs = rc.NOT_IN_FILE["12.11"]
        t = text() + "\n${ " + " ".join(f"$d {a} {b} $." for a, b in dvs) + f" ax-12.11 $a {stmt} $. $}}\n"
        self.assertIn(f"ax-12.11 $a {stmt} $.", rc.base_text())
        st, no = rc.FIXED, {"12.1", "13.101"}
        self.assertEqual(ramified_models.problems(t, [(st, set(), no, set())], extra=rc.NOT_IN_FILE)[0], [])
        self.assertEqual(st.p2_rules_false, {"10.11-p2"})
        usual = ramified_models.Structure("usual", 2, st.values["p1"], st.values["p2"], "", lowest="constant")
        self.assertEqual(ramified_models.problems(t, [(usual, {"ax-12.11"}, no, set())], extra=rc.NOT_IN_FILE)[0], [])
        wrong = ramified_models.Structure("wrong", 2, st.values["p1"], st.values["p2"], "", lowest="constant",
                                          p2_quantifiers="fixed")
        out = ramified_models.problems(t, [(wrong, set(), no, set())], extra=rc.NOT_IN_FILE)[0]
        self.assertEqual(out, ["wrong: 10.11-p2, which the file does not assume, is false in it"])

    def test_the_definition_of_a_quantifier_is_kept(self):
        """FIXED reads (∃f) as true and (f) as false because the file defines the one by the other: with both read as
        false `df-ex-p2` would fail. Checked by a copy whose definition lacks a negation."""
        t = pm_ramified._replace_once(text(), "=Df -. ( all ( \\ x!! . -. ( ph'' x!! ) ) ) ]",
                                      "=Df ( all ( \\ x!! . -. ( ph'' x!! ) ) ) ]")
        out = ramified_models.problems(t, [(rc.FIXED, set(), set(), set())], extra=rc.NOT_IN_FILE)[0]
        self.assertTrue(any("['df-ex-p2']" in b for b in out), out)

    def test_plants_are_seen(self):
        """A letter admitted fails in the structure that refutes ✱13·101; comprehension without its `$d` fails
        where every function is a value; a claim that ✱13·101 is true fails."""
        c, full = rc.ONLY_CONSTANT, ramified_models.FULL
        for t, st, msg in ((rc.plant("letter", text()), c, "['lo-bad']"),
                           (rc.plant("cmp-dv-off", text()), full, "['cmp-1']")):
            out = ramified_models.problems(t, [(st, set(), set(), set())], extra=rc.NOT_IN_FILE)[0]
            self.assertTrue(any(msg in b for b in out), out)
        out = ramified_models.problems(text(), [(c, set(), set(), {"13.101"})], extra=rc.NOT_IN_FILE)[0]
        self.assertEqual(out, ["only-constant: 13.101 is false in it"])

    def test_a_value_that_varies_is_not_lowest(self):
        """`Lowest` is read over individual variables the statement does not mention: a rule that would make any
        formula without x of the lowest order fails, although the statement's own variable cannot change it."""
        t = text() + "\n${ $d x p $. lo-bad.1 $e |- Lowest q $. lo-bad $a |- Lowest ( p \\/ ( f! x ) ) $. $}\n"
        out = ramified_models.problems(t, [(rc.ONLY_CONSTANT, set(), set(), set())], extra=rc.NOT_IN_FILE)[0]
        self.assertTrue(any("['lo-bad']" in b for b in out), out)


class TestVerifiers(unittest.TestCase):
    """The file checked by the Metamath verifiers named in the environment (tests/test_pm_mm.py)."""

    def check(self, var):
        if not os.environ.get(var):
            if pmt.REQUIRE:
                self.fail(f"PM_MM_REQUIRE_VERIFIERS is set and {var} is not")
            self.skipTest(f"{var} is not set ({pmt.VERIFIERS[var]})")
        got, out = pmt.verdict(var, rc.OUT)
        self.assertEqual(got, "accept", out[-2000:])
        with tempfile.TemporaryDirectory() as d:
            for kind, want in (("wrong-clause", "reject"), ("without-comprehension", None), ("left-for-right", "accept"),
                               ("lowest-put-in", "accept"), ("back", "accept"), ("forth", "accept")):
                with self.subTest(kind):
                    p = pathlib.Path(d) / f"{kind}.mm"
                    p.write_bytes(rc.plant(kind, text()).encode("utf-8"))
                    got, out = pmt.verdict(var, p)
                    # without the rule, mmverify.py stops on the unknown label, neither an accept nor a rejection
                    self.assertTrue(got == want if want else got != "accept", (got, out[-2000:]))

    def test_metamath_exe(self):
        self.check("PM_MM_METAMATH")

    def test_checkmm(self):
        self.check("PM_MM_CHECKMM")

    def test_mmverify(self):
        self.check("PM_MM_MMVERIFY")


if __name__ == "__main__":
    unittest.main()

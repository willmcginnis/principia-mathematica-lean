"""metamath/pm-ramified.mm, a Metamath export of ✱9–✱13·101 with reducibility, written by
scripts/pm_mm/pm_ramified.py: the committed file is what the script writes, byte for byte, and passes its
checks (each `ax-` and `df-` statement except the five definitions of Part 7 is its Lean declaration's, token for
token, with the typecode of each variable and the `$d` its binders give; Part 1 is pm.mm with four wff variables renamed; every `$a` is classified, and
each that builds a formula or a term is the one data/pm_mm_ramified_syntax.txt lists; no term of an individual
or predicative sort is built; no scaffolding asserts a formula; no assumption but ✱13·01, ✱14·01, ✱14·02 and the syntax of =
mentions identity; each proof of Part 6 cites what its Lean proof term cites); and each statement plant must
fail those checks with its own message.

TestPmRamifiedVerifiers runs the three verifiers of tests/test_pm_mm.py, named by the same environment
variables and read by the same `verdict`: each must accept the file and reject three planted copies, each
with one theorem appended whose proof breaks a rule of the base (a `$d` of ✱10·11 missing; beta passing under a
quantifier over the variable put in; ✱10·1 cited with a function of two individuals for one of one), each at
that theorem, and accept the same theorem written correctly (the control: the rejection is the fault's
doing). That the rejection is at that theorem is read from the output of metamath.exe and checkmm only. A copy
with the `$d x ph` of ✱10·12 removed is accepted by every verifier (a verifier checks proofs against the rules,
not the rules); the statement check catches that plant, and so does the full finite structure of
ramified_models.py. Every verifier also accepts a `$d` put on a syntax statement that no proof here uses, a
proof that cites ✱10·1 itself where Lean's cites the theorem, and a label listed in a proof and not used: the
first two are caught by the statement checks, and the third must not enter the axiom trace.

The exported part (Part 6) has five plants: a proof step replaced by a wrong rule of the same frame (✱1·3 for
✱1·4 or the other way, in the first theorem citing one of them alone), rejected by every verifier at that
theorem, the file itself the control; q13_101's statement changed, q12_11's changed (the two arguments of the
predicative function exchanged) and q10_12's `$d ph x` dropped, each rejected by every verifier and failing
the statement check; and the same `$d` dropped together with the rule's (axiom-dv-off), which no proof then
needs: every verifier accepts that copy, and the statement check, which compares each theorem's `$d` with
Lean's binders, catches the theorem's (the full finite structure catches the rule's). As in
tests/test_pm_mm.py, a verifier that is not named is skipped unless PM_MM_REQUIRE_VERIFIERS=1.

The checks run Lean (`lake env lean scripts/pm_mm/RamifiedBase.lean`) after a `lake build`.
"""
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT
import test_pm_mm as pmt  # noqa: E402  (the verifiers, and how their verdicts are read)

sys.path.insert(0, str(ROOT / "scripts" / "pm_mm"))
import pm_ramified  # noqa: E402
import ramified_models  # noqa: E402
import ramified_sound  # noqa: E402
import ramified_star13_20 as star  # noqa: E402

DB = ROOT / "metamath" / "pm-ramified.mm"

# each statement plant, and a message the check must give for it
EXPECTED = {
    "changed-theorem": "q13_101: statement",
    "theorem-dv-dropped": "q10_12: $d",
    "theorem-dv-off": "q10_12: $d",
    "changed-12.11": "q12_11: statement",
    "changed-added": "t4_71: statement",
    "judgment-put-in": "pr-jdg: its proof puts a judgment in for a formula variable",
    "changed-axiom": "ax-10.12: statement",
    "axiom-dv-off": "ax-10.12: $d",
    "assumed-13.101": "only in the file ['ax-13.101']",
    "scaffolding-asserts": "cv-bsh0: scaffolding that is not a judgment",
    "identity-in-scaffolding": "cv-bad: mentions the sign of identity",
    "predicative-term": "tbad: a syntax axiom builds a term of sort p1",
    "part1-drift": "Part 1 is not metamath/pm.mm renamed",
    "predicative-application": "tbad: a syntax axiom builds a term of sort p1",
    "syntax-dv": "wap-p2: a syntax statement with $d",
    "syntax-hypothesis": "wfiff-p1: a syntax statement with a hypothesis",
    "syntax-sort": "wfiff-p1: the syntax statement",
    "citation-drift": "q9_2: its proof does not follow the Lean proof term: ax-10.1 where the term has q10_1",
}
# each verifier plant: the label of the appended theorem
PROBES = {"missing-dv": "pr-dv", "capture": "pr-cap", "arity": "pr-ar"}

_lean = []


def lean():
    """RamifiedBase.lean's output, run once."""
    if not _lean:
        with tempfile.TemporaryDirectory() as d:
            out = pathlib.Path(d) / "lean.out"
            p = subprocess.run([sys.executable, "scripts/pm_mm/pm_ramified.py", "lean-json", "--out", str(out)],
                               cwd=ROOT, capture_output=True, text=True, timeout=1800)
            if p.returncode != 0:
                raise AssertionError(f"pm_ramified.py lean-json failed:\n{p.stdout[-2000:]}{p.stderr[-2000:]}")
            _lean.append(pm_ramified.parse_lean(out.read_text(encoding="utf-8")))
    return _lean[0]


def db_text():
    return DB.read_bytes().decode("utf-8")


def pm_text():
    return pm_ramified.PM_MM.read_text(encoding="utf-8")


class TestPmRamified(unittest.TestCase):
    def test_up_to_date_and_checked(self):
        """`--check`: the file is what the script writes, byte for byte, and every check passes."""
        p = subprocess.run([sys.executable, "scripts/pm_mm/pm_ramified.py", "--check"], cwd=ROOT,
                           capture_output=True, text=True, timeout=1800)
        self.assertEqual(p.returncode, 0, p.stdout[-3000:] + p.stderr[-3000:])
        self.assertIn("0 problem(s)", p.stdout)

    def test_the_file_passes(self):
        """The committed file passes the checks: the control for the plants below."""
        self.assertEqual(pm_ramified.problems(db_text(), lean(), pm_text()), [])

    def test_lean_prints_every_statement_from_pm(self):
        """Lean prints each ax- and df- label once, and every constructor of PM.QThm is printed or left out
        by name: comprehension (compr1, compr2), never a constructor added later."""
        entries, ctors = lean()[:2]
        self.assertEqual(len(entries), 31)
        printed = {e["lean"] for e in entries.values()}
        self.assertEqual(set(ctors) - printed, pm_ramified.LEFT_OUT)
        self.assertEqual({lab for lab, e in entries.items() if e["system"]}, pm_ramified.REDUCIBILITY)

    def test_statement_plants_fail(self):
        """Each statement plant fails the checks, with its own message."""
        text, lk, pm = db_text(), lean(), pm_text()
        self.assertEqual(set(EXPECTED), set(pm_ramified.STATEMENT_PLANTS))
        for kind, msg in EXPECTED.items():
            with self.subTest(kind):
                bad = pm_ramified.problems(pm_ramified.plant(kind, text), lk, pm)
                self.assertTrue(any(msg in b for b in bad), f"{kind}: {bad}")

    def test_a_changed_lean_statement_fails(self):
        """The comparison reads Lean's side too: a Lean statement changed in its output (as if PM.QThm.red1's
        type had changed) fails the check."""
        entries, ctors, thms, trees = lean()
        changed = {k: dict(v) for k, v in entries.items()}
        changed["ax-12.1"]["stmt"] = changed["ax-12.1"]["stmt"].replace("( f! x )", "( ph x )")
        bad = pm_ramified.problems(db_text(), (changed, ctors, thms, trees), pm_text())
        self.assertTrue(any(b.startswith("ax-12.1: statement") for b in bad), bad)
        more = list(ctors) + ["PM.QThm.extra"]
        bad = pm_ramified.problems(db_text(), (entries, more, thms, trees), pm_text())
        self.assertTrue(any("PM.QThm.extra" in b for b in bad), bad)

    def test_part6_theorems_are_leans(self):
        """Part 6: every theorem is one Lean prints, the writer failed only on NOT_EXPORTED's theorems, and a theorem's statement or $d changed on Lean's side fails the check."""
        entries, ctors, thms, trees = lean()
        labels = pm_ramified.part6_labels(db_text())
        added = pm_ramified.added_labels(db_text())
        self.assertEqual(set(labels) | set(added), set(thms))
        self.assertLessEqual({r.removeprefix("PM.") for r in pm_ramified.ADDED_ROOTS}, set(added))
        self.assertEqual(set(pm_ramified.roots()) - set(labels), set())       # every root is exported
        self.assertFalse(set(labels) & set(pm_ramified.NOT_EXPORTED))
        changed = {k: dict(v) for k, v in thms.items()}
        changed["q10_1"]["stmt"] = changed["q10_1"]["stmt"].replace("( ph y )", "( ph x )")
        changed["q10_12"]["dv"] = [["p", "x"]]
        bad = pm_ramified.problems(db_text(), (entries, ctors, changed, trees), pm_text())
        self.assertTrue(any(b.startswith("q10_1: statement") for b in bad), bad)
        self.assertTrue(any(b.startswith("q10_12: $d") for b in bad), bad)

    def test_each_syntax_statement_is_pinned(self):
        """Any one syntax statement given a `$d`, given a hypothesis or taken out fails the comparison with
        data/pm_mm_ramified_syntax.txt, at that statement; the file as it is passes."""
        db = pm_ramified.read_db(db_text())
        self.assertEqual(pm_ramified.syntax_problems(db), [])
        self.assertEqual({a.label for a in db.syntax}, set(pm_ramified.SYNTAX))
        for a in list(db.syntax):
            with self.subTest(a.label):
                dvs, ess = a.dvs, a.essentials
                a.dvs = {frozenset(("p", "q"))}
                self.assertTrue(any(b.startswith(f"{a.label}: ") for b in pm_ramified.syntax_problems(db)))
                a.dvs, a.essentials = dvs, [("e", "h", ["|-", "p"])]
                self.assertTrue(any(b.startswith(f"{a.label}: ") for b in pm_ramified.syntax_problems(db)))
                a.essentials = ess
                db.syntax.remove(a)
                self.assertTrue(any(b.startswith(f"{a.label}: ") for b in pm_ramified.syntax_problems(db)))
                db.syntax.append(a)
        self.assertEqual(pm_ramified.syntax_problems(db), [])

    def test_the_proofs_follow_the_lean_terms(self):
        """The citations of each proof of Part 6 are compared with its Lean proof term: a term changed on
        Lean's side (its last step another theorem, or two premises exchanged) fails at that theorem, and so
        do trees that are missing or lack a theorem."""
        text, (entries, ctors, thms, trees) = db_text(), lean()
        self.assertEqual(sorted(t["label"] for t in trees), sorted(pm_ramified.part6_labels(text)))

        def bad(new):
            return pm_ramified.problems(text, (entries, ctors, thms, new), pm_text())

        def with_proof(lab, change):
            return [dict(t, proof=change(t["proof"])) if t["label"] == lab else t for t in trees]
        self.assertEqual(bad(with_proof("q9_2", dict)), [])
        out = bad(with_proof("q9_2", lambda n: dict(n, ref="q10_24")))
        self.assertTrue(any("q9_2: its proof does not follow" in b for b in out), out)
        two = next(t["label"] for t in trees if len(t["proof"].get("d", [])) == 2
                   and t["proof"]["d"][0].keys() != t["proof"]["d"][1].keys())
        out = bad(with_proof(two, lambda n: dict(n, d=n["d"][::-1])))
        self.assertTrue(any(f"{two}: its proof does not follow" in b for b in out), out)
        self.assertTrue(any("trees are missing" in b for b in bad(None)))
        self.assertIn("q9_2: a theorem of Part 6 the reader does not read",
                      bad([t for t in trees if t["label"] != "q9_2"]))

    def test_a_label_no_step_uses_is_not_counted(self):
        """A proof that lists ✱12·1 and does not use it does not rest on it (the trace decodes the proof); the
        same label used in it does."""
        text = pm_ramified.plant("unused-label", db_text())
        db = pm_ramified.read_db(text)
        self.assertIn("( q10_1 ax-12.1 )", text)
        self.assertEqual(pm_ramified.cited(text, db)["q9_2"], {"q10_1"})
        self.assertNotIn("ax-12.1", pm_ramified.axiom_traces(text, db)["q9_2"])
        self.assertIn("ax-12.1", pm_ramified.cited(text, db)["q12_1"])
        self.assertEqual(pm_ramified.problems(text, lean(), pm_text()), [])

    def test_the_page_gives_the_files_counts(self):
        """docs/PM_RAMIFIED.md's counts are the file's."""
        text = db_text()
        db = pm_ramified.read_db(text)
        a = [db.labels[lab] for lab in db.order if db.labels[lab].kind == "$a"]
        says = [x for x in a if x.toks[0] == "|-"]
        page = " ".join((ROOT / "docs" / "PM_RAMIFIED.md").read_text(encoding="utf-8").split())
        n = len(pm_ramified.part6_labels(text))
        ax, df = (sum(x.label.startswith(k) for x in says) for k in ("ax-", "df-"))
        lean_statements = sum(1 for x in says for _ in ramified_sound.identifications(x.variables(), x.dvs))
        used = set().union(*pm_ramified.cited(text, db).values())
        unused = [lab for lab in pm_ramified.SCAFFOLD if lab not in used]
        self.assertEqual([x.label for x in says if x.label not in used and x.label not in unused], [])
        pairs = sum(len(x.dvs) for x in says)
        harmless = len(TestRamifiedSound.HARMLESS)
        for s in (f"proves {len(pm_ramified.roots())} numbered propositions",
                  f"the {n - len(pm_ramified.roots())} theorems and instances at other types that their proofs cite",
                  f"No proof in the file uses {len(unused)} of the {len(pm_ramified.SCAFFOLD)} judgment rules: "
                  + ", ".join(f"`{lab}`" for lab in unused) + ".",
                  f"all {ax} primitive propositions are used.",
                  f"The assumptions of `pm-ramified.mm` have {pairs} `$d` pairs",
                  f"holds in {harmless} cases, which Lean proves. In the other {pairs - harmless} Lean refuses",
                  f"{len(a)} assumed statements (`$a`): {len(a) - len(says)} build formulas and terms, and "
                  f"{len(says)} assert", f"| Primitive propositions of PM | {ax} |",
                  f"| Definitions of PM, as judgments | {df} |",
                  f"| Judgment rules, not PM's | {len(pm_ramified.SCAFFOLD)} |",
                  f"{len(pm_ramified.NEW_SCAFFOLD)} for putting", f"{lean_statements} in all",
                  f"{n - 3} of the {n} theorems of Part 6 of `pm-ramified.mm`, all but ✱12·1, ✱12·11 and ✱13·101"):
            self.assertIn(s, page)

    def test_the_file_without_reducibility(self):
        """Without ✱12·1 and ✱12·11, three theorems of Part 6 go, ✱12·1, ✱12·11 and ✱13·101, and those of Part 7 that rest
        on the axiom."""
        text = db_text()
        cut = pm_ramified.plant("without-reducibility", text)
        trace = pm_ramified.axiom_traces(text, pm_ramified.read_db(text))
        rest = {lab for lab in star.labels(True) if trace[lab] & pm_ramified.REDUCIBILITY_RULES}
        gone = set(pm_ramified.part6_labels(text)) - set(pm_ramified.part6_labels(cut))
        self.assertEqual(gone, {"q12_1", "q12_11", "q13_101"})
        db, dbc = pm_ramified.read_db(text), pm_ramified.read_db(cut)
        self.assertEqual(set(db.order) - set(dbc.order), gone | rest | pm_ramified.REDUCIBILITY_RULES)

    def test_axiom_trace_of_13_101(self):
        """The axiom trace of ✱13·101 contains ✱12·1, and no theorem of ✱9–✱11 rests on reducibility; Lean's
        statement of ✱13·101 without its `[Reducibility S]` fails the check (the trace says otherwise)."""
        text = db_text()
        trace = pm_ramified.axiom_traces(text, pm_ramified.read_db(text))
        self.assertIn("ax-12.1", trace["q13_101"])
        self.assertIn("ax-10.11-p1", trace["q13_101"])
        self.assertEqual(trace["q12_11"] & pm_ramified.REDUCIBILITY_RULES, {"ax-12.11"})
        self.assertEqual(trace["q12_1"] & pm_ramified.REDUCIBILITY_RULES, {"ax-12.1"})
        self.assertEqual({lab for lab in trace if "ax-12.11" in trace[lab]}, {"q12_11"})
        for lab in pm_ramified.part6_labels(text):
            if lab.startswith(("q9_", "q10_", "q11_")):
                self.assertFalse(trace[lab] & pm_ramified.REDUCIBILITY_RULES, lab)
        entries, ctors, thms, trees = lean()
        changed = {k: dict(v) for k, v in thms.items()}
        changed["q13_101"]["system"] = []
        bad = pm_ramified.problems(text, (entries, ctors, changed, trees), pm_text())
        self.assertTrue(any(b.startswith("q13_101: its axiom trace") for b in bad), bad)


class TestStar13To20(unittest.TestCase):
    """Part 7, written by scripts/pm_mm/ramified_star13_20.py: the definitions of ✱14 and ✱20 and 45 propositions."""

    # TeX's signs in data/vol1.jsonl, and those of the module's `printed`
    TEX = ((r"\\begin\{align\}|\\end\{align\}|&|\\\\|\s", ""), (r"\\q?quad.*|\[\\text\{\*.*", ""), (r"\\,", ""), (r"\\colon\\ldotp", ":."), (r"\\colon", ":"),
           (r"\\ldotp", "."), (r"\\vdash", "⊢"), (r"\\supset", "⊃"), (r"\\equiv", "≡"), (r"\\exists", "∃"), (r"\\sim", "∼"),
           (r"\\phi", "φ"), (r"\\psi", "ψ"), (r"\\chi", "χ"), (r"\\alpha", "α"), (r"\\text\{E\}", "E"), (r"\\hat\{z\}", "ẑ"),
           (r"\\in(?![a-z])", "∈"), (r"\\[{}]", "|"), (r"[{}]", ""))

    def test_the_formulas_are_the_prints(self):
        """PM's formula of each proposition, with its dots, is that of data/vol1.jsonl, the transcription of the print; and
        it stands in the file's comment."""
        v1, text = pm_ramified.vol1(), db_text()
        self.assertEqual(len(star.STATEMENTS), 45)
        for lab, s in star.STATEMENTS.items():
            with self.subTest(lab):
                tex = v1[star.in_ascii(s.number)]["statement"].replace("\\{", "\\|").replace("\\}", "\\|")
                for a, b in self.TEX:
                    tex = re.sub(a, b, tex)
                mine = re.sub(r"_\{([^}]*)\}", r"_\1", s.printed)
                self.assertEqual(tex.replace("\\|", "|"), re.sub(r"[{}]", "|", re.sub(r"\s", "", mine)))
                self.assertIn(f"$( {lab}: PM {star.in_ascii(s.number)}, Vol. I (1910) p. ", text)

    def test_lean_accepts_the_statements(self):
        """Lean accepts each statement as that of the library's theorem of its name, and not one that was changed."""
        text = db_text()
        self.assertEqual(ramified_sound.statement_problems(text)[0], [])
        self.assertEqual(ramified_sound.statement_problems(text)[1][0], 45)
        changed = text
        for lab, old, new in (("q14_12", "( x = y )", "( y = x )"), ("q13_195", "( ( y = x )", "( ( x = y )"),
                              ("q14_113", "( desc2 ph ps ph2 )", "( desc2 ps ph ph2 )"), ("q20_5", "( desc ph ps )", "( desc ps ph )")):
            i = changed.index(f"\n  {lab} $p ")
            j = changed.index("$=", i)
            changed = changed[:i] + pm_ramified._replace_once(changed[i:j], old, new) + changed[j:]
        self.assertEqual({b.split(":")[0] for b in ramified_sound.statement_problems(changed)[0]},
                         {"q14_12", "q13_195", "q14_113", "q20_5"})
        bad = pm_ramified.problems(changed, lean(), pm_text())
        self.assertEqual({b.split(":")[0] for b in bad}, {"q14_12", "q13_195", "q14_113", "q20_5"}, bad)

    def test_a_changed_definition_is_refused(self):
        """✱14·01 with φb for ψb, and ✱20·01 with its equivalence turned into an implication: Lean refuses both."""
        text = db_text()
        for lab, old, new in (("df-desc", "/\\ ( ps vb ) ) ) ) ] $.", "/\\ ( ph vb ) ) ) ) ] $."),
                              ("df-cls", "( ( fiff ( \\ x . ( ph! x ) ) ps ) /\\ ( ph' ph! ) ) ) ) ] $.",
                               "( ( fimp ( \\ x . ( ph! x ) ) ps ) /\\ ( ph' ph! ) ) ) ) ] $.")):
            with self.subTest(lab):
                bad = ramified_sound.problems(pm_ramified._replace_once(text, old, new))[0]
                self.assertEqual([b.split(":")[0] for b in bad], [lab])

    def test_a_dollar_d_dropped_or_a_theorem_missing_fails(self):
        text = db_text()
        i = text.index("\n  q14_18 $p ")
        j = text.rindex("${", 0, i)
        fewer = text[:j] + pm_ramified._replace_once(text[j:i], "  $d m ph $.\n", "") + text[i:]
        self.assertEqual(pm_ramified.problems(fewer, lean(), pm_text()), [])         # m is no variable of the statement
        db = pm_ramified.read_db(text)
        a = db.labels["q14_12"]
        a.dvs = a.dvs - {frozenset(("ph", "x"))}
        self.assertEqual([b.split(":")[0] for b in star.problems(db, True)], ["q14_12"])
        gone = pm_ramified._cut(text, "q20_52")
        self.assertIn("q20_52: not proved in the file", pm_ramified.problems(gone, lean(), pm_text()))

    def test_what_rests_on_the_axiom(self):
        """The propositions that have no proof without the axiom rest on ✱12·1 here; those of ✱13 and ✱14 cite it through
        ✱13·101 alone, and ✱20·12 and ✱20·3 cite it directly."""
        text = db_text()
        db = pm_ramified.read_db(text)
        trace, cites = pm_ramified.axiom_traces(text, db), pm_ramified.cited(text, db)
        for lab in star.BY_REDUCIBILITY:
            self.assertIn("ax-12.1", trace[lab], lab)
        self.assertEqual({lab for lab in star.labels(True) if "ax-12.1" in cites[lab]}, {"true-pred", "q20_12", "q20_3"})
        self.assertFalse({lab for lab in star.labels(True) if "ax-12.11" in trace[lab]})


class TestRamifiedSound(unittest.TestCase):
    """scripts/pm_mm/ramified_sound.py: Lean proves every assumption of the file, the judgment rules included,
    under every identification of variables their `$d` allow."""

    # the `$d` pairs without which the assumption still holds: ✱12·11 with x or y in φ is ✱12·11 for another
    # function; with x and y the same variable it is ✱12·11 along the diagonal, which Lean proves in a few steps
    # (ramified_sound.DIAGONAL_12_11); a bound variable renamed to itself
    HARMLESS = {("ax-12.11", ("ph2", "x")), ("ax-12.11", ("ph2", "y")), ("ax-12.11", ("x", "y")),
                ("cv-cbv0", ("x", "y")), ("cv-cbv1", ("x!", "y!"))}

    def test_lean_proves_every_assumption(self):
        bad, (n, k) = ramified_sound.problems(db_text())
        self.assertEqual(bad, [])
        db = pm_ramified.read_db(db_text())
        self.assertEqual(n, sum(a.kind == "$a" and a.toks[0] == "|-"
                                for a in (db.labels[lab] for lab in db.order)))
        self.assertGreater(k, n)

    def test_each_dollar_d_dropped(self):
        """With one `$d` pair of one assumption dropped, Lean proves the weakened copy for HARMLESS and refuses
        the proof written for it otherwise. A refusal does not make the copy false; the full structure of
        ramified_models.py does, with a counterexample to each copy refused, and none to the others."""
        text = db_text()
        left, pairs = ramified_sound.surviving_mutants(text)
        self.assertGreater(len(pairs), 80)
        self.assertEqual(left, self.HARMLESS)
        db = pm_ramified.read_db(text)
        true = {k for k, (a, dvs) in ramified_sound.mutants(db)
                if ramified_models.counterexample(ramified_models.FULL, db, a.variables(), dvs,
                                                  [m[2] for m in a.essentials], a.toks) is None}
        self.assertEqual(true, self.HARMLESS)

    def test_a_term_of_an_atomic_sort_is_refused(self):
        """A syntax statement that builds a predicative function, which the reading has no variable for."""
        for kind in ("predicative-term", "predicative-application"):
            with self.subTest(kind):
                self.assertEqual(ramified_sound.problems(pm_ramified.plant(kind, db_text()))[0],
                                 ["tbad: a syntax axiom builds a term of sort p1"])

    def test_a_false_rule_is_refused(self):
        """A judgment rule changed, one without a `$d` it needs (which the statement checks and the verifiers
        accept), and ✱13·101 assumed, are each refused at that rule."""
        text = db_text()
        plant = pm_ramified.plant("false-judgment-rule", text)
        self.assertEqual(pm_ramified.problems(plant, lean(), pm_text()), [])
        self.assertEqual([b.split(":")[0] for b in ramified_sound.problems(plant)[0]], ["cv-ball00"])
        changed = text.replace("cv-bapp2a $a |- [ ( ( \\ x . ( f!! x z ) ) y ) =Df ( f!! y z ) ] $.",
                               "cv-bapp2a $a |- [ ( ( \\ x . ( f!! x z ) ) y ) =Df ( f!! z y ) ] $.")
        self.assertNotEqual(changed, text)
        self.assertEqual([b.split(":")[0] for b in ramified_sound.problems(changed)[0]], ["cv-bapp2a"])
        assumed = pm_ramified.plant("assumed-13.101", text)
        self.assertEqual([b.split(":")[0] for b in ramified_sound.problems(assumed)[0]], ["ax-13.101"])


class TestRamifiedModels(unittest.TestCase):
    """scripts/pm_mm/ramified_models.py: the finite structures that show what the file's assumptions do not prove
    without ✱12·1 or ✱12·11, evaluated on those assumptions: a result about the file, not about PM."""

    def test_the_claims_hold(self):
        out, found = ramified_models.problems(db_text())
        self.assertEqual(out, [])
        self.assertEqual(len(found), len(ramified_models.CLAIMS))

    def test_a_term_of_an_atomic_sort_is_refused(self):
        """The induction needs every term of sort ind, p1 or p2 to be a variable."""
        for kind in ("predicative-term", "predicative-application"):
            with self.subTest(kind):
                self.assertEqual(ramified_models.problems(pm_ramified.plant(kind, db_text())),
                                 (["tbad: a syntax axiom builds a term of sort p1"], []))

    def test_the_rules_at_p2_are_evaluated(self):
        """✱10·1, ✱10·11 and ✱10·12 at functions of two individuals, which the file does not assume, are true
        in the four structures (test_the_claims_hold); each of the last two without a `$d` it needs is not."""
        self.assertEqual(set(ramified_models.P2_RULES), {"10.1-p2", "10.11-p2", "10.12-p2"})
        text = db_text()
        full = [ramified_models.CLAIMS[0]]
        for lab, dvs in (("10.11-p2", []), ("10.12-p2", [("x!!", "p")])):
            with self.subTest(lab):
                hyps, _, stmt = ramified_models.P2_RULES[lab]
                out = ramified_models.problems(text, full, {lab: (hyps, dvs, stmt)})[0]
                self.assertEqual(out, [f"full: {lab}, which the file does not assume, is false in it"])

    def test_the_limit_of_the_result(self):
        """The limit docs/PM_RAMIFIED.md states: with every function of two individuals predicative, as ✱12·11
        makes them here, ✱12·1 is true for a range of the predicative functions of one individual exactly when
        each f!(x, z), z fixed, has one (all 15 ranges of two individuals)."""
        db = pm_ramified.read_db(db_text())
        got = []
        for n in range(1, 5):
            for p1 in itertools.combinations(ramified_models.tables(2), n):
                st = ramified_models.Structure("some", 2, p1, ramified_models.binary(2), "")
                section = ramified_models.extra_rule(db, [], [], ramified_models.EXTRA["12.1-at-f"])
                got.append(tuple(ramified_models.counterexample(st, db, *r) is None
                                 for r in (section, ramified_models.rule(db.labels["ax-12.1"]))))
        self.assertEqual(len(got), 15)
        self.assertEqual(set(got), {(True, True), (False, False)})

    def test_a_wrong_claim_fails(self):
        """Each kind of claim can fail: an assumption said to hold, a statement said true or false."""
        text = db_text()
        c = ramified_models.CONSTANT
        for claims, msg in (([(c, set(), set(), set())], "the assumptions that fail are ['ax-12.1']"),
                            ([(c, {"ax-12.1"}, set(), {"q13_101"})], "q13_101 is false in it"),
                            ([(c, {"ax-12.1"}, {"q12_11"}, set())], "q12_11 is true in it")):
            with self.subTest(msg):
                self.assertTrue(any(msg in b for b in ramified_models.problems(text, claims)[0]))

    def test_a_false_rule_or_theorem_is_seen(self):
        """In the full structure, a rule without a `$d` it needs, and a theorem's statement changed to a false
        one, are each reported; ✱13·101 assumed fails in the structure that refutes it and holds in the one
        that keeps it, so assuming it does not give ✱12·1."""
        text = db_text()
        full = [(ramified_models.FULL, set(), set(), set())]
        out = ramified_models.problems(pm_ramified.plant("false-judgment-rule", text), full)[0]
        self.assertTrue(any("['cv-ball00']" in b for b in out), out)
        i = text.index("\n  q10_25 $p ")
        j = text.index("$=", i)
        stmt = text[i:j]
        self.assertIn("( ( all ph ) -> ( ex ph ) )", stmt)
        false = text[:i] + stmt.replace("( ( all ph ) -> ( ex ph ) )", "( ( ex ph ) -> ( all ph ) )") + text[j:]
        out = ramified_models.problems(false, full)[0]
        self.assertTrue(any("q10_25" in b for b in out), out)
        assumed = pm_ramified.plant("assumed-13.101", text)
        out = ramified_models.problems(assumed, [(ramified_models.CONSTANT, {"ax-12.1", "ax-13.101"}, set(), set()),
                                                 (ramified_models.SEPARATING, {"ax-12.1"}, {"q12_1"}, set())])[0]
        self.assertEqual(out, [])


class TestPmRamifiedVerifiers(unittest.TestCase):
    """The file checked by the Metamath verifiers named in the environment (module docstring)."""

    @classmethod
    def setUpClass(cls):
        if pmt.REQUIRE:
            bad = [why for why in map(pmt.identifies_itself, pmt.VERIFIERS) if why]
            if bad:
                raise AssertionError("PM_MM_REQUIRE_VERIFIERS is set, so every verifier must be named and "
                                     "identify itself: " + "; ".join(bad))

    def need(self, var):
        if not os.environ.get(var):
            self.skipTest(f"{var} is not set ({pmt.VERIFIERS[var]})")

    def assert_verdict(self, var, path, want, label=None):
        got, out = pmt.verdict(var, path)
        self.assertEqual(got, want, f"{pmt.VERIFIERS[var]} on {path}: {out[-2000:]}")
        if label and var == "PM_MM_METAMATH":
            self.assertRegex(out, rf'(?s)\?Error.*?label\s+"{label}"')
        elif label and var == "PM_MM_CHECKMM":
            self.assertIn(f"theorem {label} ", out)

    def check(self, var):
        self.need(var)
        text = db_text()
        self.assert_verdict(var, DB, "accept")
        probes = dict(PROBES, **{"wrong-rule": pm_ramified.wrong_rule_target(text)[0]})
        with tempfile.TemporaryDirectory() as d:
            for kind, label in probes.items():
                with self.subTest(kind):
                    p = pathlib.Path(d) / f"{kind}.mm"
                    p.write_bytes(pm_ramified.plant(kind, text).encode("utf-8"))
                    self.assert_verdict(var, p, "reject", label)
                    c = pathlib.Path(d) / f"{kind}-control.mm"
                    c.write_bytes(pm_ramified.plant(kind + "-control", text).encode("utf-8"))
                    self.assert_verdict(var, c, "accept")
            # what a verifier accepts and the checks above catch, or read rightly (UNSEEN_PLANTS); the last is the
            # file without ✱12·1 and ✱12·11 and what rests on them
            for kind in ("axiom-dv-off", "theorem-dv-off", "judgment-put-in", "syntax-dv", "citation-drift",
                         "unused-label", "false-judgment-rule", "without-reducibility"):
                with self.subTest(kind):
                    p = pathlib.Path(d) / f"{kind}.mm"
                    p.write_bytes(pm_ramified.plant(kind, text).encode("utf-8"))
                    self.assert_verdict(var, p, "accept")
            for kind, label in (("theorem-dv-dropped", "q10_12"), ("changed-theorem", "q13_101"),
                                ("changed-12.11", "q12_11"), ("changed-added", "t4_71")):
                with self.subTest(kind):
                    p = pathlib.Path(d) / f"{kind}.mm"
                    p.write_bytes(pm_ramified.plant(kind, text).encode("utf-8"))
                    self.assert_verdict(var, p, "reject", label)

            # with ✱12·1 alone cut, the proofs that cite it are not accepted (mmverify.py stops on the unknown
            # label with a KeyError, which `verdict` reads as neither an accept nor a rejection)
            p = pathlib.Path(d) / "without-12.1.mm"
            p.write_bytes(pm_ramified.plant("without-12.1", text).encode("utf-8"))
            self.assertNotEqual(pmt.verdict(var, p)[0], "accept")

    def test_metamath_exe(self):
        self.check("PM_MM_METAMATH")

    def test_checkmm(self):
        self.check("PM_MM_CHECKMM")

    def test_mmverify(self):
        self.check("PM_MM_MMVERIFY")


if __name__ == "__main__":
    unittest.main()

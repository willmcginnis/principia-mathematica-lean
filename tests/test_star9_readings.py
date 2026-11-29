"""✱9 under its four readings: docs/STAR9_READINGS.md is up to date, its numbers are pinned, every
line of the proofs that cites a definition is checked under the working reading C except the one that
C takes by ✱8·13, and where C uses ✱8·13 and L uses Switch is pinned. The counts of what PM prints
(12 Dem., 16 hints, 8 proofs with propositions PM does not cite; 48 lines citing a definition, 27 of
them PM's) are pinned against the ledger and the proofs, and against the docs that copy them by hand.

An external review found that ✱9's disjunction did not follow ✱9·07·08 as printed; with the printed
definitions, the step (3)–(4) of PM's proof of ✱9·31, cited as definitional, is not a definitional
rewrite. Landini (2000, §4) had published the flaw. The repair (docs/REPAIRS.md) keeps the printed
reading (A), makes the definitions as printed with Russell's own rule ✱8·13 of the second edition
carried over to ✱9 (C) the working reading, keeps Landini's ✱9+ (L: ✱9·yy, ✱9·zz and his rule Switch)
as a published variant and cross-check, and keeps an alternative convention of our own (B) as a
cross-check. These tests pin the results of each reading, so that a change of a definition or a proof
that moves them fails until the docs say so.
"""
import importlib.util
import json
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run

spec = importlib.util.spec_from_file_location("star9_readings", ROOT / "scripts" / "star9_readings.py")
star9_readings = importlib.util.module_from_spec(spec)
spec.loader.exec_module(star9_readings)

DOC = ROOT / "docs" / "STAR9_READINGS.md"
LEDGER = ROOT / "data" / "star9f_ledger.json"

# The summary of docs/STAR9_READINGS.md: row label prefix -> cells for A, C, L, B.
PINNED = {
    "numbered ✱9 propositions": ["27 of 28", "28 of 28", "28 of 28", "28 of 28"],
    "not derived": ["✱9·31", "none", "none", "none"],
    "✱10·01, ✱10·1, ✱10·11, ✱10·12": ["4 of 4", "4 of 4", "4 of 4", "4 of 4"],
    "p. 142, one apparent variable per letter": ["50 of 70", "65 of 70", "63 of 70", "67 of 70"],
    "\"by definitions\" steps": ["1", "1", "1", "0"],
    "exchange rule; steps of PM's own proofs": ["none (no rule)", "✱8·13: 1 (✱9·31, (3)–(4))",
                                                "Switch: 1 (✱9·31, (3)–(4))", "none (no rule)"],
    "results whose proofs use the rule": ["—", "✱9·31; 15 combinations of p. 142",
                                          "✱9·31, ✱10·1; 15 combinations of p. 142", "—"],
}
# The column heads, in this order.
HEADS = ["A, as printed", "C, as printed + ✱8·13 (working, default)",
         "L, Landini's ✱9+ (published variant, cross-check)", "B, alternative convention (cross-check)"]
# The lines citing a definition that are definitional rewrites under one reading only.
ONE_READING_STEPS = [("f9_31", "[(3).(✱9·03·02)] (4)", "only:B")]
# What PM prints for the 28 numbered propositions (data/star9f_ledger.json, `pm_text`), and the lines of
# PM/Found9/Star9.lean that cite a definition, by what PM prints for the proposition they prove.
COUNTS = {"numbered": 28, "dem": 12, "hint": 16, "dem_under_A": 11, "hint_under_A": 16,
          "lines": 48, "lines_dem": 27, "lines_hint": 20, "lines_none": 1, "rewrites": 47}
EXTRA_USED = ["*9.3", "*9.33", "*9.5", "*9.501", "*9.51", "*9.511", "*9.52", "*9.521"]
NOT_UNDER_A = ["*9.31"]
# Files that copy these counts by hand; each must state them at least once in a checked form.
HAND_COPIED = ["README.md", "docs/ARCHITECTURE.md", "docs/REPAIRS.md", "docs/STAR9_FOUNDATION.md",
               "docs/ROADMAP.md", "data/roadmap.json"]
# The checked forms: "its Dem. lines for 12 [of the 28], our reconstructions of its hints for 16" and
# "(27 in PM's printed demonstrations, 20 in our reconstructions of hints, 1 in [our proof of] ✱10·01)".
DEM_HINT = re.compile(r"Dem\. lines for (\d+)(?: of the (\d+))?, our reconstructions of its hints for (\d+)")
LINES = re.compile(r"\((\d+) in PM's printed demonstrations, (\d+) in our reconstructions of hints, (\d+) "
                   r"in (?:our proof of )?✱10·01\)")
# Where C uses ✱8·13 and L uses Switch (section "Where the exchange rule is used").
RULES = [
    r"- C, ✱8·13: 1\. ✱9·31, step \(3\)–\(4\), in `f9_31_russell` \(1 occurrence, 1 of \(x\)\(∃y\)\)\.",
    r"- L, Switch: 1\. ✱9·31, step \(3\)–\(4\), in `f9_31_switch` \(1 occurrence, 1 of \(x\)\(∃y\)\)\.",
    r"\| ✱9·31 \| `f9_31_russell` \| no \| 1 \| 1 \| `f9_31_switch` \| A does not derive it \| 1 \| 1 \| `f9_31_switch` \|",
    r"\| ✱10·1 \| for every reading \| yes \| 0 \| 0 \| for every reading \| no \| 0 \| 1 \| `exDrinker_plus` \|",
    r"Of 70 combinations, C proves 65: 50 without ✱8·13\n\(exactly those derived under A, the same propositions\), and 15 with it; 5 are\nnot covered\. L proves 63: 48 without Switch",
    r"that need ✱8·13 at all are ✱9·31, and, of the 70 combinations of p\. 142, 15,\nwith 1–2 steps each \(16 of \(x\)\(∃y\), 3 of \(∃x\)\(∃y\)\); 5 combinations are not covered in C",
]


def summary():
    rows = {}
    for line in DOC.read_text(encoding="utf-8").splitlines():
        if line.startswith("| "):
            cells = [c.strip() for c in line.strip("|").split("|")]
            rows[cells[0]] = cells[1:]
    return rows


class Star9Readings(unittest.TestCase):
    def test_report_up_to_date(self):
        code, out = run([sys.executable, "scripts/star9_readings.py", "--check"])
        self.assertEqual(code, 0, out)

    def test_column_order(self):
        """The columns are A, C, L, B: as printed, the working reading, Landini's variant, the
        cross-check."""
        text = DOC.read_text(encoding="utf-8")
        self.assertIn("| | " + " | ".join(HEADS) + " |", text)

    def test_pinned_numbers(self):
        rows = summary()
        for prefix, cells in PINNED.items():
            with self.subTest(row=prefix):
                hits = [k for k in rows if k.startswith(prefix)]
                self.assertEqual(len(hits), 1, f"rows starting with {prefix!r}: {hits}")
                self.assertEqual(rows[hits[0]][:4], cells)

    def test_by_defs_steps_exact_under_working_reading(self):
        """Every line of PM/Found9/Star9.lean that cites a definition (✱1·01, ✱9·01–✱9·08), in PM's
        Dem. lines or in our reconstruction of a hint, is checked by Lean as a definitional rewrite under the working reading C, with `by_defs` in a proof for
        every reading (checked under the definitions as printed, which A and C share, and those of L
        and B), except the step (3)–(4) of ✱9·31, which is a definitional rewrite under B only and
        which C takes by ✱8·13."""
        steps = star9_readings.definitional_steps()
        self.assertGreater(len(steps), 40)
        for thm, line, cite, how in steps:
            with self.subTest(theorem=thm, line=line, cite=cite):
                self.assertIn(how, ("ACLB", "only:B"), "a definitional step not checked under C")
        self.assertEqual([(t, c, h) for t, _, c, h in steps if h != "ACLB"], ONE_READING_STEPS)

    def test_disagreeing_step_is_proved_different_and_taken_by_the_rule(self):
        """The step checked under B only is shown to fail under the definitions as printed and those of
        L by theorems (`f9_31_step`, `f9_31_step_plus`), cited in the report; C takes it by ✱8·13 in
        `f9_31_russell`, L by Switch in `f9_31_switch`."""
        text = DOC.read_text(encoding="utf-8")
        self.assertRegex(text, r"\| `f9_31` \| \d+ \| `\[\(3\)\.\(✱9·03·02\)\] \(4\)` \| B \| different propositions in A and C \(`f9_31_step`\) and in L \(`f9_31_step_plus`\); in C the step is taken by ✱8·13 \(`f9_31_russell`\), in L by Switch \(`f9_31_switch`\) \|")
        star9 = (ROOT / "PM" / "Found9" / "Star9.lean").read_text(encoding="utf-8")
        self.assertRegex(star9, r"theorem f9_31_step \(d : ∀ τ, V τ\)")
        self.assertRegex(star9, r"theorem f9_31_step_plus \(d : ∀ τ, V τ\)")
        self.assertRegex(star9, r"Thm9\.exch rfl \(k₁ := true\) \(k₂ := false\)\n\s+\(\.all fun x => \.here")
        self.assertRegex(star9, r"Thm9\.switch rfl \(\.all fun x => \.here")

    def test_where_the_rule_is_used(self):
        """The measured uses of ✱8·13 in C and of Switch in L are pinned (docs/STAR9_READINGS.md,
        "Where the exchange rule is used")."""
        text = DOC.read_text(encoding="utf-8")
        for pattern in RULES:
            with self.subTest(pattern=pattern):
                self.assertRegex(text, pattern)


def counts():
    """COUNTS recomputed from the ledger and from PM/Found9/Star9.lean (no Lean run needed)."""
    led = {r["id"]: r for r in json.loads(LEDGER.read_text(encoding="utf-8"))}
    numbered = [i for i, r in led.items() if i.startswith("*9.") and r["category"] == "assertion"]
    dem = [i for i in numbered if led[i]["pm_text"] == "dem"]
    hint = [i for i in numbered if led[i]["pm_text"] == "hint"]
    steps = star9_readings.definitional_steps()
    by = lambda k: sum(led[star9_readings.prop_of(s[0])]["pm_text"] == k for s in steps)
    return {"numbered": len(numbered), "dem": len(dem), "hint": len(hint),
            "dem_under_A": len([i for i in dem if i not in NOT_UNDER_A]),
            "hint_under_A": len([i for i in hint if i not in NOT_UNDER_A]),
            "lines": len(steps), "lines_dem": by("dem"), "lines_hint": by("hint"), "lines_none": by("none"),
            "rewrites": sum(s[3] == "ACLB" for s in steps)}, \
        [i for i in numbered if led[i]["extra_used"]]


class Star9Counts(unittest.TestCase):
    """The counts of what PM prints and of the lines citing a definition cannot drift silently."""

    def test_counts_from_ledger_and_proofs(self):
        got, extra = counts()
        self.assertEqual(got, COUNTS)
        self.assertEqual(extra, EXTRA_USED)

    def test_page_states_the_counts(self):
        text = " ".join(DOC.read_text(encoding="utf-8").split())
        c = COUNTS
        for phrase in (
            f"PM prints a demonstration for {c['dem']} of the {c['numbered']} numbered propositions",
            f"only a hint for the other {c['hint']}",
            f"Of the {c['dem_under_A'] + c['hint_under_A']} derived under A, {c['dem_under_A']} follow a "
            f"printed demonstration and {c['hint_under_A']} a reconstructed hint",
            f"{len(EXTRA_USED)} of the {c['numbered']} proofs, under every reading, also use a proposition",
            f"Of the {c['lines']} lines of the proofs that cite a definition ({c['lines_dem']} in PM's printed "
            f"demonstrations, {c['lines_hint']} in our reconstructions of hints, {c['lines_none']} in our "
            f"proof of ✱10·01), {c['rewrites']} are definitional rewrites",
            f"its Dem. lines for {c['dem']}, our reconstructions of its hints for {c['hint']}",
            f"With his definitions the {c['dem_under_A'] + c['hint_under_A']} propositions derived under A "
            "are the same propositions, derived without Switch",
        ):
            with self.subTest(phrase=phrase):
                self.assertIn(phrase, text)

    def test_hand_copied_counts(self):
        """Every hand-copied statement of the counts, in a checked form, equals COUNTS; each file in
        HAND_COPIED has at least one."""
        c = COUNTS
        for name in HAND_COPIED:
            text = " ".join((ROOT / name).read_text(encoding="utf-8").split())
            hits = 0
            for m in DEM_HINT.finditer(text):
                hits += 1
                with self.subTest(file=name, found=m.group(0)):
                    self.assertEqual(int(m.group(1)), c["dem"])
                    self.assertEqual(int(m.group(3)), c["hint"])
                    if m.group(2):
                        self.assertEqual(int(m.group(2)), c["numbered"])
            for m in LINES.finditer(text):
                hits += 1
                with self.subTest(file=name, found=m.group(0)):
                    self.assertEqual([int(g) for g in m.groups()],
                                     [c["lines_dem"], c["lines_hint"], c["lines_none"]])
            with self.subTest(file=name):
                self.assertGreater(hits, 0, f"{name} states none of the counts in a checked form")


if __name__ == "__main__":
    unittest.main()

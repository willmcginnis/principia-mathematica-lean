"""✱9 under its four readings: docs/STAR9_READINGS.md is up to date, its numbers are pinned, every
line of the proofs that cites a definition has its definitional part checked under the working reading C
except the one that C takes by ✱8·13, and where C uses ✱8·13 and L uses Switch is pinned. The counts of
what PM prints (12 Dem., 16 hints; 8 ledger rows with a proposition PM does not cite, 7 under A, C and L;
48 lines citing a definition, 27 of them in PM's Dem., 47 checked under every reading; 3 hints that name
their warrants) are recomputed from the ledger, data/vol1.jsonl and the proofs, and the statements of them
that files copy by hand and `hand_copied` lists are pinned: changing any one number of a pinned statement
fails (`test_hand_copied_counts_catch_mutations`). A statement of the counts that `hand_copied` does not
list is not checked.

An external review found that ✱9's disjunction did not follow ✱9·07·08 as printed; with the printed
definitions, the step (3)–(4) of PM's proof of ✱9·31, cited as definitional, is not a definitional
rewrite. Landini (2000, §4) had published the flaw. The repair (docs/REPAIRS.md) keeps the printed
reading (A), makes the definitions as printed with Russell's own rule ✱8·13 of the second edition
carried over to ✱9 (C) the working reading, keeps our formalization of Landini's ✱9+ (L: ✱9·yy, ✱9·zz and his rule Switch)
as a published variant and cross-check, and keeps an alternative convention of our own (B) as a
cross-check. These tests pin the results of each reading, so that a change of a definition or a proof
that moves them fails until the docs say so.

✱9·31 is derived under the definitions as printed (A) without an exchange rule, by another route than
PM's (PM/Found9/Star9_31Printed.lean). The tests pin it: the table's row of what each reading derives
without an exchange rule by any route, the count of p. 142 with ✱1·2 `x` (✱9·31) by that derivation, and
the README's statements of what A derives along PM's lines and by another route.

With drinkers (PM/Found9/Drinker.lean, PM/Found9/SimulDrinker.lean) every one-variable combination of
p. 142 is proved under A, in C without ✱8·13 and in L, given a variable of every type; the tests pin the
table's rows for them, how many proofs take a drinker, and the page's statement of what C needs ✱8·13 for.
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
    "✱1·2–✱1·6 for every ✱9 proposition (`Rep`, p. 142)": [
        "given a variable of every type (`rep_all`)", "given a variable of every type (`rep_all`), without ✱8·13",
        "given a variable of every type (`rep_all`), with Switch", "given a variable of every type (`rep_all`)"],
    "✱9's method agrees with ✱10's (`star9_iff_star10_all`)": ["given a variable of every type"] * 4,
    "numbered ✱9 propositions": ["27 of 28", "28 of 28", "28 of 28", "28 of 28"],
    "not derived along PM's lines": ["✱9·31", "none", "none", "none"],
    "✱9·2–✱9·521 derived without an exchange rule, by any route": ["28 of 28", "28 of 28", "28 of 28",
                                                                    "28 of 28"],
    "✱10·01, ✱10·1, ✱10·11, ✱10·12": ["4 of 4", "4 of 4", "4 of 4", "4 of 4"],
    "p. 142, one apparent variable per letter: combinations covered in `Simul.lean`": [
        "51 of 70", "65 of 70", "63 of 70", "67 of 70"],
    "p. 142 with drinkers": ["70 of 70", "70 of 70, without ✱8·13", "70 of 70", "not attempted (Notes)"],
    "of which the proof uses a drinker": ["19", "19", "7", "—"],
    "\"by definitions\" steps": ["1", "1", "1", "0"],
    "exchange rule; steps of PM's own proofs": ["none (no rule)", "✱8·13: 1 (✱9·31, (3)–(4))",
                                                "Switch: 1 (✱9·31, (3)–(4))", "none (no rule)"],
    "results whose proofs use the rule": [
        "—", "✱9·31 along PM's lines; 14 combinations of p. 142 by the search (with drinkers, all 70 without it)",
        "✱9·31 along PM's lines, ✱10·1; 14 combinations of p. 142 by the search, and the 7 it leaves, with drinkers; "
        "✱1·2–✱1·6 for every ✱9 proposition, given a variable of every type (`rep_all`), and what is proved from it",
        "—"],
}
# The column heads, in this order.
HEADS = ["A, as printed", "C, as printed + ✱8·13 (working, default)",
         "L, our formalization of Landini's ✱9+ (published variant, cross-check)", "B, alternative convention (cross-check)"]
# The lines citing a definition that are definitional rewrites under one reading only.
ONE_READING_STEPS = [("f9_31", "[(3).(✱9·03·02)] (4)", "only:B")]
# What PM prints for the 28 numbered propositions (data/star9f_ledger.json, `pm_text`), and the lines of
# PM/Found9/Star9.lean that cite a definition, by what PM prints for the proposition they prove and by
# what their definitional part rewrites (`step_kinds`: the line before, what ✱9·1 or ✱9·13 on the same
# line gives from it, or a cited proposition's instance); `range_*` for ✱9·3–✱9·521 (PM_CLAIMS A10).
COUNTS = {"numbered": 28, "dem": 12, "hint": 16, "dem_under_A": 11, "hint_under_A": 16,
          "lines": 48, "lines_dem": 27, "lines_hint": 20, "lines_none": 1, "rewrites": 47,
          "before": 42, "after_inference": 4, "of_cited": 1, "dem_lines_checked": 26,
          "lines_hint_pm": 1, "range": 22, "range_dem": 9, "range_hint": 13, "hints_warranted": 3}
EXTRA_USED = ["*9.3", "*9.33", "*9.5", "*9.501", "*9.51", "*9.511", "*9.52", "*9.521"]
# The rows whose extra is used under each reading (✱9·3's ✱2·08 only under B: `EXTRA_READINGS`).
EXTRA_BY_READING = {r: [i for i in EXTRA_USED if i != "*9.3"] for r in ("A", "C", "L")} | {"B": EXTRA_USED}
# The numbered propositions that reading A does not derive along PM's lines, and those it derives by another
# route, without an exchange rule (PM/Found9/Star9_31Printed.lean).
NOT_UNDER_A = ["*9.31"]
OTHER_ROUTE_UNDER_A = ["*9.31"]
FOUND9_LINES = 8095  # PM/Found9/*.lean and PM/Found9.lean, as docs/STAR9_FOUNDATION.md §9 states


def star(i):
    return i.replace("*", "✱").replace(".", "·")


def own_method_sentence(c):
    """The sentence on ✱9 by its own method that scripts/render.py writes on README.md and docs/PROGRESS.md
    from data/progress.json (whose figures progress.py reads from this page's summary table and the ledger):
    pinned to COUNTS, NOT_UNDER_A and OTHER_ROUTE_UNDER_A, so that it cannot drift from them. It states
    reading A's convention for two quantifiers of the same kind (R2), which ✱9 leaves undefined and which ✱9·3
    needs."""
    a = c["dem_under_A"] + c["hint_under_A"]
    assert OTHER_ROUTE_UNDER_A == NOT_UNDER_A == ["*9.31"]
    return (f"under reading A, which uses the printed definitions and takes the left quantifier first where ✱9 "
            f"gives no order, this repository derives {a} of the {c['numbered']} numbered assertions "
            f"(✱9·2–✱9·521) along PM's lines. Of those, {c['dem_under_A']} follow printed demonstrations and "
            f"{c['hint_under_A']} reconstruct hints. {', '.join(star(i) for i in NOT_UNDER_A)} is not derived "
            "along PM's lines under A; it is derived there by another route, without an exchange rule. "
            f"Readings C, L and B each derive all {c['numbered']} along PM's lines. What each reading "
            "derives, how, and with what qualifications")


def hand_copied(c, ex):
    """The statements of the counts that files copy by hand, or that a script writes from a source these
    tests do not read, and that are pinned, as each must read (whitespace normalized), by file. A number
    changed in any of them fails `test_hand_copied_counts`; a statement not listed here is not checked."""
    a = c["dem_under_A"] + c["hint_under_A"]
    n, e, ea = c["numbered"], len(ex["B"]), len(ex["A"])
    uncited = (f"Across the readings, {e} of the {n} ledger rows record a proposition that the proof uses "
               f"and PM does not cite there")
    by_kind = (f"counted by the kind of proof ({c['lines_dem']} in PM's printed demonstrations, "
               f"{c['lines_hint']} in our reconstructions of hints, {c['lines_none']} in ")
    return {
        # README.md and docs/PROGRESS.md carry the generated sentence on ✱9 by its own method; a count copied
        # into either in a checked form (DEM_HINT, LINES) is also compared with COUNTS.
        "README.md": [own_method_sentence(c)],
        "docs/PROGRESS.md": [own_method_sentence(c)],
        "docs/ARCHITECTURE.md": [
            f"its Dem. lines for {c['dem']} of the {n}, our reconstructions of its hints for {c['hint']}",
        ],
        "docs/REPAIRS.md": [
            f"of the {c['lines']} lines of the Lean proofs that cite a definition, " + by_kind
            + f"✱10·01), the definitional part checks under the definitions as printed on {c['rewrites']} "
            f"(on {c['after_inference']}, lines (2) and (3) of ✱9·5 and ✱9·501",
            f"on {c['of_cited']}, ✱9·25's, as the instance of ✱9·23",
            f"so it checks on {c['dem_lines_checked']} of PM's {c['lines_dem']}",
            f"the other {a} numbered propositions and the four ✱10 items are derived without it",
            f"**[MEAS]**, {c['lines']} of {c['lines']}, PM's {c['lines_dem']} printed lines among them",
            f"both derive the {n} numbered propositions along PM's lines (its Dem. lines for {c['dem']} of "
            f"the {n}, our reconstructions of its hints for {c['hint']})",
        ],
        "docs/STAR9_FOUNDATION.md": [
            f"along PM's Dem. lines for the {c['dem']} it demonstrates, or for the {c['hint']} propositions "
            "PM proves by a hint",
            f"✱9·2–✱9·521 are {n} numbered ✱9 propositions, proved with φ, ψ elementary as in ✱9: along PM's "
            f"Dem. lines for the {c['dem']} it demonstrates in full, along our reconstruction of the hint for "
            f"the other {c['hint']}",
            uncited + f" (`extra_used`); under A, C and L it is {ea} of the {n}, under B {e}",
            f"C: {n} of {n};", f"The other {a} are derived without it", f"A: {a} of {n},",
            f"the same {a} propositions are derived, without Switch",
            f"L: {n} of {n};", f"B: {n} of {n}.",
            f"Of the {c['lines']} lines that cite a definition, " + by_kind
            + f"✱10·01), the definitional part of {c['rewrites']} is checked under all three definitions",
            f"of the {c['lines']} lines of the Lean proofs that cite a definition, " + by_kind
            + f"✱10·01), the definitional part checks under the definitions as printed on {c['rewrites']}, "
            f"on {c['after_inference']} after the rule ✱9·1 or ✱9·13",
            f"Ledger: {n} numbered ✱9 propositions, {n} proved in C",
            f"✱10·11, ✱10·12), {n + 4} of {n + 4} proved",
            f"PM/Found9/*.lean ({FOUND9_LINES} lines with PM/Found9.lean)",
            f"the {c['lines']} lines of PM/Found9/Star9.lean that cite a definition",
            # p. 142 for one apparent variable per letter (§6, §10), as docs/STAR9_READINGS.md counts it.
            "51 of the 70 one-variable combinations under A",
            "65 in C (51 without ✱8·13, the same as A's, and 14 with it)",
            "63 in L (49 without Switch, 14 with it)",
            "14 of the 70 combinations of p. 142 in each",
            # with drinkers (§6, §7, §8)
            "With drinkers (PM/Found9/SimulDrinker.lean): 70 under A, 70 in C, 70 in L",
            "19 combinations take one or two drinkers and none uses ✱8·13",
            "in L, 7 take one or two drinkers, whose proof uses Switch",
            "all 70 under A, in C (without ✱8·13) and in L",
        ],
        "docs/PM_CLAIMS.md": [
            f"✱9·3–✱9·521 (`PM.F9.f9_3` … `PM.F9.f9_521`, `PM/Found9/Star9.lean`), {c['range']} propositions, "
            f"along PM's Dem. lines for the {c['range_dem']} it demonstrates (✱9·3, ✱9·31, ✱9·32, ✱9·34, "
            f"✱9·36, ✱9·4, ✱9·5, ✱9·51, ✱9·52) and along our reconstructions of its hints for the other "
            f"{c['range_hint']}",
            f"carried over to ✱9, all {n} numbered ✱9 propositions",
            f"a published variant kept as a cross-check), all {n}, the same step taken by Switch",
            f"under the definitions as printed (A), {a} along PM's lines, and ✱9·31 by another route",
            f"under B, an alternative convention of our own kept as a cross-check, all {n} (`f9_31`)",
        ],
        "docs/ROADMAP.md": [
            f"{n} of {n} numbered ✱9 propositions proved by ✱9's own method, along PM's lines (its Dem. "
            f"lines for {c['dem']}, our reconstructions of its hints for {c['hint']})",
            f"; {a} under the definitions as printed (A,",
        ],
        "data/roadmap.json": [
            f"along PM's lines (its Dem. lines for {c['dem']}, our reconstructions of its hints for "
            f"{c['hint']})",
            f"; {a} under the definitions as printed (A,",
        ],
        "data/README.md": [
            f"The {n + 4} assertions of `star9f` are the {n} numbered ✱9 propositions and four of ✱10",
            f"with Russell's ✱8·13 carried over: {n + 4} of {n + 4}",
        ],
        "PM/Found9/Star9.lean": [
            f"Dem. ({c['dem']} of the {n} numbered propositions), the proof follows it line by line",
            f"where PM gives only a hint (the other {c['hint']})",
        ],
    }


HAND_COPIED = list(hand_copied(COUNTS, EXTRA_BY_READING))
# The checked forms: "its Dem. lines for 12 [of the 28], our reconstructions of its hints for 16" and
# "(27 in PM's printed demonstrations, 20 in our reconstructions of hints, 1 in [our proof of] ✱10·01)",
# wherever they occur in a file of HAND_COPIED.
DEM_HINT = re.compile(r"Dem\. lines for (?:the )?(\d+)(?: of the (\d+))?(?: it demonstrates in full)?, "
                      r"our reconstructions of its hints for (?:the other )?(\d+)")
LINES = re.compile(r"\((\d+) in PM's printed demonstrations, (\d+) in our reconstructions of hints, (\d+) "
                   r"in (?:our proof of )?✱10·01\)")
# Where C uses ✱8·13 and L uses Switch (section "Where the exchange rule is used").
RULES = [
    r"- C, ✱8·13: 1\. ✱9·31, step \(3\)–\(4\), in `f9_31_russell` \(1 occurrence, 1 of \(x\)\(∃y\)\)\.",
    r"- L, Switch: 1\. ✱9·31, step \(3\)–\(4\), in `f9_31_switch` \(1 occurrence, 1 of \(x\)\(∃y\)\)\.",
    r"\| ✱9·31 \| `f9_31_russell` \| yes, by another route \(`f9_31_printed`\) \| 1 \| 1 \| `f9_31_switch` \| yes \| 1 \| 1 \| `f9_31_switch` \|",
    r"- ✱9·31 by another route than PM's Dem\. \(`f9_31_printed` under A, `f9_31_printed_any` in C, `f9_31_plus_any` in L\): ✱8·13 in C direct 0, through lemmas 0; Switch in L direct 0, through lemmas 0\.",
    r"\| ✱10·1 \| for every reading \| yes \| 0 \| 0 \| for every reading \| no \| 0 \| 1 \| `exDrinker_plus` \|",
    r"Of the 70 combinations, `Simul\.lean` covers 65 in C\. Its 51 cases without ✱8·13 are the same\npropositions covered there under A\. The search supplies 50 of those proofs, and the separate\nderivation of ✱9·31 supplies ✱1·2 x\. The C search supplies 14 further proofs with ✱8·13, leaving\n5 cases uncovered\. In L, `Simul\.lean` covers 63 cases\. Of the 49 proved without Switch, 48 have\nthe same proposition covered in `Simul\.lean` under A\. The 49 include the separate derivation of\n✱1·2 x\. The L search supplies 14 further proofs with Switch, leaving 7 cases uncovered\.",
    r"So ✱8·13 is needed to follow PM's\ndemonstration of ✱9·31, not to derive it\. Of the 70 combinations of p\. 142 the search uses it\nfor 14, with 1–2 steps each \(15 of \(x\)\(∃y\), 3 of \(∃x\)\(∃y\)\), and leaves 5 not covered even with it; with\ndrinkers, given a variable of every type, all 70 are proved in C without it\.",
    r"With drinkers \(PM/Found9/SimulDrinker\.lean\), given a variable of every type, all 70 are\nproved under A's definitions, so under A and in C without ✱8·13, 19 of them with a drinker\n\(`drinker9_printed`\), and all 70 in L, 7 of them with a drinker \(`drinker9_plus`,",
    r"In L, Switch takes the same step of PM's demonstration of ✱9·31,\nwhich is derived without it by the same route \(`f9_31_plus_any`\)",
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
        Dem. lines or in our reconstruction of a hint, has its definitional part (after any rule or
        citation on the same line) checked by Lean under the working reading C, with `by_defs` in a
        proof for every reading (checked under the definitions as printed, which A and C share, and
        those of L and B), except the step (3)–(4) of ✱9·31, which is a definitional rewrite under B
        only and which C takes by ✱8·13."""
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
    """COUNTS, EXTRA_USED and EXTRA_BY_READING recomputed from the ledger, data/vol1.jsonl and
    PM/Found9/Star9.lean (no Lean run needed)."""
    led = {r["id"]: r for r in json.loads(LEDGER.read_text(encoding="utf-8"))}
    numbered = [i for i, r in led.items() if i.startswith("*9.") and r["category"] == "assertion"]
    dem = [i for i in numbered if led[i]["pm_text"] == "dem"]
    hint = [i for i in numbered if led[i]["pm_text"] == "hint"]
    steps = star9_readings.definitional_steps()
    kind = {(t, n): k for t, n, k in star9_readings.step_kinds()}
    prop = star9_readings.prop_of
    by = lambda k: sum(led[prop(s[0])]["pm_text"] == k for s in steps)
    checked = [s for s in steps if s[3] == "ACLB"]
    ph = star9_readings.printed_hints()
    rng = [i for i in numbered if 9.3 <= float(i[1:]) <= 9.521]
    return {"numbered": len(numbered), "dem": len(dem), "hint": len(hint),
            "dem_under_A": len([i for i in dem if i not in NOT_UNDER_A]),
            "hint_under_A": len([i for i in hint if i not in NOT_UNDER_A]),
            "lines": len(steps), "lines_dem": by("dem"), "lines_hint": by("hint"), "lines_none": by("none"),
            "rewrites": len(checked),
            "before": sum(kind[s[:2]] == "before" for s in checked),
            "after_inference": sum(kind[s[:2]] == "inference" for s in checked),
            "of_cited": sum(kind[s[:2]] == "cited" for s in checked),
            "dem_lines_checked": sum(led[prop(s[0])]["pm_text"] == "dem" for s in checked),
            "lines_hint_pm": sum(led[prop(s[0])]["pm_text"] == "hint" and s[2].strip("[]") == ph.get(prop(s[0]))
                                 for s in steps),
            "range": len(rng), "range_dem": len([i for i in rng if i in dem]),
            "range_hint": len([i for i in rng if i in hint]),
            "hints_warranted": len(star9_readings.warranted_hints(led))}, \
        [i for i in numbered if led[i]["extra_used"]], star9_readings.extra_by_reading(led, numbered)


def check_hand_copied(texts):
    """The failures of the hand-copied statements in `texts` (file name -> text): a pinned statement
    missing, or a checked form (DEM_HINT, LINES) whose numbers are not COUNTS."""
    c, bad = COUNTS, []
    for name, phrases in hand_copied(COUNTS, EXTRA_BY_READING).items():
        text = " ".join(texts[name].split())
        bad += [(name, p) for p in phrases if p not in text]
        for m in DEM_HINT.finditer(text):
            if (int(m.group(1)), int(m.group(3))) != (c["dem"], c["hint"]) or \
                    (m.group(2) and int(m.group(2)) != c["numbered"]):
                bad.append((name, m.group(0)))
        for m in LINES.finditer(text):
            if [int(g) for g in m.groups()] != [c["lines_dem"], c["lines_hint"], c["lines_none"]]:
                bad.append((name, m.group(0)))
    return bad


def hand_copied_texts():
    return {name: (ROOT / name).read_text(encoding="utf-8") for name in HAND_COPIED}


class Star9Counts(unittest.TestCase):
    """The counts of what PM prints and of the lines citing a definition cannot drift silently."""

    def test_counts_from_ledger_and_proofs(self):
        got, extra, by_reading = counts()
        self.assertEqual(got, COUNTS)
        self.assertEqual(extra, EXTRA_USED)
        self.assertEqual(by_reading, EXTRA_BY_READING)

    def test_found9_lines(self):
        files = sorted((ROOT / "PM" / "Found9").glob("*.lean")) + [ROOT / "PM" / "Found9.lean"]
        self.assertEqual(sum(f.read_text(encoding="utf-8").count("\n") for f in files), FOUND9_LINES)

    def test_page_states_the_counts(self):
        text = " ".join(DOC.read_text(encoding="utf-8").split())
        c = COUNTS
        a = c['dem_under_A'] + c['hint_under_A']
        for phrase in (
            f"PM prints a demonstration for {c['dem']} of the {c['numbered']} numbered propositions",
            f"only a hint for the other {c['hint']}",
            f"Of the {a} derived under A along PM's lines, {c['dem_under_A']} follow a "
            f"printed demonstration and {c['hint_under_A']} a reconstructed hint",
            f"Across the readings, {len(EXTRA_USED)} of the {c['numbered']} ledger rows record a proposition "
            f"that the proof uses and PM does not cite there",
            f"Under A, C and L it is {len(EXTRA_BY_READING['A'])} of the {c['numbered']}: all but ✱9·3, whose "
            f"✱2·08 (Id) the ledger counts under B only; under B, {len(EXTRA_BY_READING['B'])}. These are "
            "counts of the proof terms' dependencies",
            f"Of the {c['lines']} lines of the proofs that cite a definition, counted by the kind of proof "
            f"({c['lines_dem']} in PM's printed demonstrations, {c['lines_hint']} in our reconstructions of "
            f"hints, {c['lines_none']} in our proof of ✱10·01), the definitional part checks under the "
            f"definitions of every reading on {c['rewrites']}: on {c['before']} the line is the line before in "
            f"the Lean proof, rewritten by definitions (at ✱9·3's line (4), line (2) at the same x); on {c['after_inference']}, lines (2) and (3) of ✱9·5 and of ✱9·501, "
            f"it is what ✱9·1 or ✱9·13, cited on the same line, gives from the line before; on "
            f"{c['of_cited']}, ✱9·25's line, where it is the instance of ✱9·23 that the line cites.",
            "except ✱9·25's, `[✱9·23.(✱9·04)]`, which is PM's printed hint",
            f"Of the {c['hint']} hints, {c['hints_warranted']} name their warrants, ✱9·23's [Id.✱9·13·21], "
            f"✱9·24's [Id.✱9·13·22] and ✱9·25's [✱9·23.(✱9·04)], and the Lean proofs use them; the other "
            f"{c['hint'] - c['hints_warranted']} say only \"As above\", \"Proof as above\" or \"Similar proof\"",
            f"Of the {c['lines_hint']} lines of these reconstructions that cite a definition, the "
            "justifications are ours, except ✱9·25's",
            f"its Dem. lines for {c['dem']}, our reconstructions of its hints for {c['hint']}",
            f"With his definitions the {a} propositions derived under A along PM's lines "
            "are the same propositions, derived without Switch",
            "✱9·31 itself is derived without an exchange rule, by another route than PM's Dem.",
            "The route applies ✱9·1 to a function that contains an apparent variable",
            "is obtained from the completeness of ✱1 (`complete`), not by following PM's proofs in ✱2–✱5",
        ):
            with self.subTest(phrase=phrase):
                self.assertIn(phrase, text)

    def test_hand_copied_counts(self):
        """Every hand-copied statement of the counts (`hand_copied`) is in its file as it must read, and
        every other statement of them in a checked form (DEM_HINT, LINES) equals COUNTS."""
        self.assertEqual(check_hand_copied(hand_copied_texts()), [])

    def test_readme_names_what_reading_A_derives_by_another_route(self):
        """Every statement of README.md of what ✱9 as printed does not derive along PM's lines, or derives only
        by another route ("where ✱9·31 is derived only by another route", "✱9·31 is not derived along PM's
        lines under A"), names exactly NOT_UNDER_A, which is OTHER_ROUTE_UNDER_A; and no statement calls a
        derivation under A open."""
        text = " ".join((ROOT / "README.md").read_text(encoding="utf-8").split())
        found = re.findall(r"(?:where|with) ((?:✱[\d·]+(?:, | and )?)+) (?:is |are )?derived only by another route",
                           text)
        found += re.findall(r"((?:✱[\d·]+(?:, | and )?)+) (?:is|are) not derived along PM's lines under A", text)
        self.assertGreaterEqual(len(found), 2, found)
        self.assertEqual(NOT_UNDER_A, OTHER_ROUTE_UNDER_A)
        for names in found:
            self.assertEqual(re.split(r", | and ", names), [star(i) for i in NOT_UNDER_A])
        self.assertNotRegex(text, r"under A remains? open")
        self.assertNotRegex(text, r"(?:where|with) ✱[\d·]+ (?:is |are )?not derived")

    def test_hand_copied_counts_catch_mutations(self):
        """Changing any one number of any pinned statement, in a copy of its file in memory, fails."""
        texts = hand_copied_texts()
        mutants = 0
        for name, phrases in hand_copied(COUNTS, EXTRA_BY_READING).items():
            norm = " ".join(texts[name].split())
            for p in phrases:
                for m in re.finditer(r"\d+", p):
                    if m.group(0) in ("1", "2", "3") and p[m.end():m.end() + 1] == ")" \
                            and p[m.start() - 1] == "(":
                        continue  # a line label "(2)", not a count
                    before = p[m.start() - 1] if m.start() else " "
                    if before in "·✱_" or before.isalpha():
                        continue  # part of a proposition number or a name
                    mutated = p[:m.start()] + str(int(m.group(0)) + 1) + p[m.end():]
                    mutants += 1
                    with self.subTest(file=name, phrase=p, number=m.group(0)):
                        self.assertNotEqual(check_hand_copied({**texts, name: norm.replace(p, mutated)}), [])
        self.assertGreater(mutants, 60)


if __name__ == "__main__":
    unittest.main()

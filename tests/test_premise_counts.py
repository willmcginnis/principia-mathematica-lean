"""docs/PROGRESS.md's counts of the propositions with a premise that PM does not print are those of the Lean statements.

The counts for Part I and Part II were once of an earlier release after a join. No program writes that paragraph, so this
test counts: a numbered proposition `q<c>_<d>` from ✱22 on has such a premise if its statement in data/statements.tsv, which
Lean writes, has an explicit hypothesis, that is a proposition (that a formula is a theorem, or that a function has equivalent
values for identical arguments) and not a letter. Before ✱22 the only such hypotheses are those of rules in words and of ✱14·3.
"""
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

HYPOTHESIS = re.compile(r"(?:∀ .*)?PM\.(?:QThm S|ClsExt|RelExt|Double|PairExt|Kind\.Ext)\b")
LETTER = re.compile(r"\(*(?:PM\.Arg\.Sym V|V |PM\.QF V)")
WORDS = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five", 6: "six", 7: "seven", 8: "eight", 9: "nine"}


def binders(statement):
    """The binders before a statement's conclusion, each with its brackets."""
    i = 0
    while i < len(statement) and statement[i] in "({[":
        depth, j = 0, i
        while True:
            depth += (statement[j] in "({[⦃") - (statement[j] in ")}]⦄")
            j += 1
            if depth == 0:
                break
        yield statement[i:j]
        i = j
        while i < len(statement) and statement[i] == " ":
            i += 1


def with_premise(text):
    """(chapter -> the numbers of its propositions with a hypothesis, the binders that are neither one nor a letter)."""
    found, unknown = {}, []
    for row in text.splitlines():
        name, kind, _, statement = row.split("\t")
        m = re.fullmatch(r"PM\.q(\d+)_(\d+)", name)
        if kind != "theorem" or not m or int(m[1]) < 22:
            continue
        for b in binders(statement):
            if b[0] != "(":
                continue
            of = b[1:-1].split(" : ", 1)[1]
            if HYPOTHESIS.match(of):
                found.setdefault(int(m[1]), set()).add(m[2])
            elif not LETTER.match(of):
                unknown.append((name, of))
    return found, unknown


def errors(progress, found):
    """Why docs/PROGRESS.md does not have these counts ([] if it has)."""
    def n(a, b):
        return sum(len(v) for c, v in found.items() if a <= c <= b)

    def word(k):
        return WORDS.get(k, str(k))
    flat = " ".join(progress.split())
    part1, part2 = n(22, 43), n(50, 97)
    want = [f"Counted here are {part1 + part2} propositions whose Lean statement has a premise that PM does not print",
            f"{part1} of Part I (", f"which are {word(n(22, 23))} of ✱22 and ✱23, {word(n(30, 38))} of ✱30–✱38, "
            f"{word(n(40, 40))} of ✱40 and {word(n(41, 43))} of ✱41–✱43, and {part2} of Part II."]
    errs = [f"docs/PROGRESS.md does not say {w!r}" for w in want if w not in flat]
    # the last row of each table of Part II; the one of ✱90–✱97 counts one proposition without a number too
    for label, a, b, more in (("✱50–✱56", 50, 56, 0), ("✱60–✱62", 60, 62, 0), ("✱70–✱74", 70, 74, 0),
                              ("✱80–✱85, ✱88", 80, 88, 0), ("✱90–✱97", 90, 97, 1)):
        rows = re.findall(r"(?m)^\| " + label + r" \| [^|]* \| [^|]* \| (\d+) \|", progress)
        if rows != [str(n(a, b) + more)]:
            errs.append(f"docs/PROGRESS.md's table has {rows} for {label}, the statements {n(a, b) + more}")
    return errs


class PremiseCounts(unittest.TestCase):
    def setUp(self):
        self.progress = (ROOT / "docs" / "PROGRESS.md").read_text(encoding="utf-8")
        self.found, self.unknown = with_premise((ROOT / "data" / "statements.tsv").read_text(encoding="utf-8"))

    def test_every_binder_is_read(self):
        self.assertEqual(self.unknown, [])

    def test_the_counts(self):
        self.assertEqual(errors(self.progress, self.found), [])

    def test_a_changed_count_fails(self):
        """One proposition fewer in Part I, or in Part II, makes the check fail."""
        for chapter in (43, 97):
            with self.subTest(chapter):
                less = {c: set(v) for c, v in self.found.items()}
                less[chapter].pop()
                self.assertTrue(errors(self.progress, less))


if __name__ == "__main__":
    unittest.main()

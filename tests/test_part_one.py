"""docs/PROGRESS.md's section on Part I (✱1–✱43) says what is formalized and lists the exceptions. Its numbers, the
assertions it lists as not proved in the main system, and the propositions it lists as having a premise that PM does not
print are compared with data/vol1_items.json and with the statements that Lean gives (data/statements.tsv), and so is the
table of docs/FIDELITY.md that counts those premises. What the section says about the statements themselves (corrections,
notation) is not checked here."""
import json
import re
import unittest

from common import DATA, ROOT

PREMISE = re.compile(r"\bPM\.(?:(Double)|ClsExt|RelExt|QF\.symGiven)\b")


def number(name):
    """The number of a numbered proposition's Lean name (PM.t<c>_<d> for ✱2–✱5, PM.q<c>_<d> from ✱9 on), else None."""
    m = re.fullmatch(r"PM\.[tq](\d+)_(\d+)", name)
    return f"✱{m[1]}·{m[2]}" if m else None


def numbers(text):
    return re.findall(r"✱\d+·\d+", text)


def section(page, heading):
    text = (ROOT / "docs" / page).read_text(encoding="utf-8")
    m = re.search(rf"(?ms)^## {re.escape(heading)}\n(.*?)(?=^## )", text)
    assert m, f"{page} has no section {heading!r}"
    return m[1]


def bullet(text, start):
    """The list item (with its sub-items) that begins with `start`."""
    m = re.search(rf"(?ms)^- {re.escape(start)}.*?(?=^- |^\S|\Z)", text)
    assert m, f"no item {start!r}"
    return m[0]


class TestPartOne(unittest.TestCase):
    def setUp(self):
        items = json.loads((DATA / "vol1_items.json").read_text(encoding="utf-8"))
        self.items = [("✱" + i["id"][1:].replace(".", "·"), i["cat"]) for i in items if i["chapter"] <= 43]
        self.assertions = {i for i, cat in self.items if cat == "assertion"}
        self.statement = {}
        for row in (DATA / "statements.tsv").read_text(encoding="utf-8").splitlines()[1:]:
            name, kind, _, text = row.split("\t")
            if kind == "theorem" and number(name):
                self.statement[number(name)] = text
        self.text = section("PROGRESS.md", "What is formalized of Part I")
        self.flat = " ".join(self.text.split())

    def test_the_numbers(self):
        count = {c: sum(cat == c for _, cat in self.items) for c in ("assertion", "Df", "Pp", "rule/prose")}
        self.assertIn(f"each of its {count['assertion']:,} numbered assertions is proved, and its {count['Df']} definitions, "
                      f"{count['Pp']} primitive propositions and {count['rule/prose']} rules stated in words", self.flat)

    def test_the_assertions_not_proved_in_the_main_system(self):
        rules = numbers(re.search(r"- (✱9·2, .*?) are rules of that system", self.flat)[1])
        first, last = numbers(re.search(r"- (✱9·3 to ✱9·521) are not stated in it", self.flat)[1])
        nine = [i for i, cat in self.items if cat == "assertion" and i.startswith("✱9·")]
        apart = nine[nine.index(first):nine.index(last) + 1]
        syntax = numbers(re.search(r"The assertions (.*?), about significance", self.flat)[1])
        self.assertEqual(self.assertions - set(self.statement), set(apart) | set(syntax))
        self.assertLessEqual(set(rules), self.assertions & set(self.statement))
        proved = len(self.assertions & set(self.statement)) - len(rules)
        self.assertIn(f"{proved:,} of the {len(self.assertions):,} are proved in it", self.flat)
        self.assertIn(f"all its {len(nine)} assertions are proved there", self.flat)

    def test_the_premises(self):
        have = {i for i, text in self.statement.items() if PREMISE.search(text)}
        listed = numbers(bullet(self.text, "**A premise that PM does not print"))
        self.assertEqual(sorted(listed), sorted(have))      # each once, none missing, none too many
        self.assertIn(f"{len(have)} propositions have one in Lean", self.flat)

    def test_the_table_of_premises(self):
        """docs/FIDELITY.md, "Conditions that PM does not print": how many are on a letter, on ♀, on both."""
        table = section("FIDELITY.md", "Conditions that PM does not print")
        rows = re.findall(r"(?m)^\| ✱(\d+)(?:(?:, |–)✱(\d+))? \| (\d+) \| (\d+) \| (\d+) \| (\d+) \|$", table)
        self.assertEqual([r[:2] for r in rows], [("22", "23"), ("30", "38"), ("40", ""), ("41", "43"), ("1", "43")])
        for a, b, *shown in rows:
            found = [{bool(m[1]) for m in PREMISE.finditer(text)} for i, text in self.statement.items()
                     if int(a) <= int(i[1:].split("·")[0]) <= int(b or a)]
            letter, sign = sum(False in f for f in found), sum(True in f for f in found)
            both = sum(len(f) == 2 for f in found)
            self.assertEqual([int(n) for n in shown], [letter, sign, both, letter + sign - both], f"✱{a}–✱{b or a}")
        self.assertIn(f"{rows[-1][5]} have in Lean a premise", " ".join(table.split()))


if __name__ == "__main__":
    unittest.main()

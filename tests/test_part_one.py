"""docs/PROGRESS.md's section on Part I (✱1–✱43) says what is formalized and lists the exceptions. Compared here with
data/vol1_items.json and with the statements that Lean gives (data/statements.tsv): its totals; the assertions it lists as
not proved in the main system, by the reason given; and the propositions it lists as having a letter for something higher
than classes of terms and relations between terms, a premise that PM does not print, or a variable that the formula does
not show. So is the table of docs/FIDELITY.md that counts those premises. What the section says about the statements
themselves (corrections, readings, notation) is not checked here."""
import json
import re
import unittest

from common import DATA, ROOT

PREMISE = re.compile(r"\bPM\.(?:(Double)|ClsExt|RelExt|QF\.symGiven)\b")
HIGHER = re.compile(r"PM\.QF V\) →")                     # a class or relation as an argument
VARIABLE = re.compile(r"V (?:\w+|\([^()]*\))")             # the type of a term
FUNCTIONS = {"F", "G", "φ", "ψ"}                          # letters for a function of a class or relation
CLASSES = {"α", "κ"}                                      # letters for a class; the others are for a relation


def number(name):
    """The number of a numbered proposition's Lean name (PM.t<c>_<d> for ✱2–✱5, PM.q<c>_<d> from ✱9 on), else None."""
    m = re.fullmatch(r"PM\.[tq](\d+)_(\d+)", name)
    return f"✱{m[1]}·{m[2]}" if m else None


def numbers(text):
    return re.findall(r"✱\d+·\d+", text)


def letters(text):
    """The letters a statement (data/statements.tsv) takes before the colon, with their types, and what follows."""
    found, at = [], 0
    while text[at] in "([{":
        depth, end = 0, at
        while True:
            depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(text[end], 0)
            end += 1
            if not depth:
                break
        names, colon, kind = text[at + 1:end - 1].partition(" : ")
        if colon:
            found += [(name, kind) for name in names.split()]
        at = end + 1
    return found, text[at:]


def hidden(text):
    """Whether a statement takes a variable that its formula does not show."""
    found, formula = letters(text)
    return any(VARIABLE.fullmatch(kind) and not re.search(rf"(?<![\w.]){name}(?!\w)", formula) for name, kind in found)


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
        self.theorem, self.statement = {}, {}      # by Lean name; by number, those of the main system
        for row in (DATA / "statements.tsv").read_text(encoding="utf-8").splitlines()[1:]:
            name, kind, _, text = row.split("\t")
            if kind == "theorem":
                self.theorem[name] = text
                if number(name) in self.assertions:
                    self.statement[number(name)] = text
        self.text = section("PROGRESS.md", "What is formalized of Part I")
        self.flat = " ".join(self.text.split())

    def test_the_numbers(self):
        count = {c: sum(cat == c for _, cat in self.items) for c in ("assertion", "Df", "Pp", "rule/prose")}
        self.assertIn(f"each of its {count['assertion']:,} numbered assertions is proved, and its {count['Df']} definitions, "
                      f"{count['Pp']} primitive propositions and {count['rule/prose']} rules stated in words", self.flat)

    def listed(self, pattern, text=None):
        """The numbers that the section lists in the place given by `pattern`."""
        m = re.search(pattern, self.flat if text is None else " ".join(text.split()))
        self.assertIsNotNone(m, pattern)
        return numbers(m[1])

    def test_the_assertions_not_proved_in_the_main_system(self):
        restated = self.listed(r"- (✱9·2, .*?) are rules of that system")
        first, last = self.listed(r"- (✱9·3 to ✱9·521) are not stated in it")
        nine = [i for i, cat in self.items if cat == "assertion" and i.startswith("✱9·")]
        apart = nine[nine.index(first):nine.index(last) + 1]
        rules = self.listed(r"Four of them, (.*?), are proved as rules")
        syntax = self.listed(r"and so are not proved: (.*?)\. ")
        self.assertCountEqual(restated, ["✱9·2", "✱9·25", "✱10·1", "✱10·12"])
        self.assertCountEqual(rules, ["✱20·62", "✱20·633", "✱21·62", "✱21·633"])
        self.assertCountEqual(syntax, ["✱20·631", "✱20·632", "✱21·631", "✱21·632"])
        self.assertEqual(self.assertions - set(self.statement), set(apart) | set(syntax))
        self.assertLessEqual(set(restated) | set(rules), set(self.statement))
        proved = len(self.statement) - len(restated)
        self.assertIn(f"{proved:,} of the {len(self.assertions):,} are proved in it", self.flat)
        self.assertIn(f"all its {len(nine)} assertions are proved there", self.flat)
        # ✱9's own method (PM/Found9/Star9.lean): ✱9·31 is counted in the working reading
        own = {i: "PM.F9.f9_" + ("31_russell" if i == "✱9·31" else i.split("·")[1]) for i in nine}
        self.assertEqual([i for i, name in own.items() if name not in self.theorem], [])
        self.assertEqual([i for i, name in own.items() if hidden(self.theorem[name])], ["✱9·33"])
        self.assertIn("The theorem for ✱9·33 takes a real variable x that the formula does not show", self.flat)

    def same(self, listed, have):
        self.assertEqual(sorted(listed), sorted(have))      # each once, none missing, none too many

    def test_the_higher_letters(self):
        """Of ✱20–✱37: a letter that is a class of classes or of relations, or a relation with a class as a term."""
        names = {i: {name for name, kind in letters(text)[0] if HIGHER.search(kind) and "PM.QThm" not in kind} - FUNCTIONS
                 for i, text in self.statement.items() if 20 <= int(i[1:].split("·")[0]) <= 37}
        have = {i for i, found in names.items() if found}
        classes = {i for i in have if names[i] & CLASSES}
        item = bullet(self.text, "**Classes of classes.**")
        self.same(self.listed(r"The \d+ have a letter one step higher\.(.*?) it is a class of classes", item), classes)
        self.same(self.listed(r"it is a class of classes or of relations\.(.*?) it is a relation that has", item), have - classes)
        flat = " ".join(item.split())
        self.assertIn(f"in all but {len(have)} of them", flat)
        self.assertIn(f"The {len(have)} have a letter", flat)

    def test_the_premises(self):
        have = {i for i, text in self.statement.items() if PREMISE.search(text)}
        self.same(numbers(bullet(self.text, "**A premise that PM does not print")), have)
        self.assertIn(f"{len(have)} propositions have one in Lean", self.flat)
        self.assertIn(f"The {len(have)} propositions</summary>", self.flat)

    def test_the_variables_not_shown(self):
        have = {i for i, text in self.statement.items() if hidden(text)}
        self.same(numbers(bullet(self.text, "**A variable that the formula does not show.")), have)
        self.assertIn(f"{len(have)} propositions are proved given one or two variables", self.flat)
        self.assertIn(f"The {len(have)} propositions</summary>", self.flat)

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

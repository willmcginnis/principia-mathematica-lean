"""The descriptions of helper lemmas in the ledgers from ✱38 on: one for each lemma, and none that leaves out a condition.

A row's `reason` ends with a list "Among the helpers, ...: name: description [propositions]; name: ...". Two reviews
found that the descriptions of `KRel.is` and `KIs.at` said more than the lemmas prove. They were corrected in the ledgers
of ✱41 to ✱54, and the ledger of ✱55 had the old wording again: a new ledger was made from a list of descriptions kept
outside the repository, where they had not been corrected. So a description must be the same in every ledger, and:

- a lemma with a hypothesis that a predicative function gives a letter (`symGiven`) has "predicative function" in its
  description;
- one with a hypothesis that an expression is extensional, or a function the same for identical arguments (`Kind.Ext`,
  `KMap`), has "extensional" or "identical";
- one with a hypothesis that a relation belongs to a function (`KRel`) has "belong".

A description that only names the numbered proposition whose lines or analogue the lemma has says nothing of its
conditions, and is not asked for them. The hypotheses are read in the lemma's own binders, not in a `variable` line.
"""
import collections
import json
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import DATA, ROOT

FIRST = 38  # the earlier ledgers describe some lemmas by what they do in the one row
NAME = r"(?:[A-Z]\w*\.)*[A-Za-z]\w*"
# lemmas described by the numbered proposition that they give in the one row
PER_ROW = {"qimgCompl", "qimgUniv"}
DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:theorem|def) ([\w.]+)", re.M)
# (what the condition is, a hypothesis that states it, a word that names it)
CONDITIONS = [
    ("a predicative function gives a letter", re.compile(r"QThm S \((?:(?:QF\.)?imp \w+ )?\(?symGiven"),
     re.compile("predicative function")),
    ("extensional", re.compile(r"\bKind\.Ext\b|\bKMap\b"), re.compile("extensional|identical")),
    ("a relation belongs to a function", re.compile(r"\bKRel S\b"), re.compile("belong")),
]


def descriptions(reason):
    """(name, description) for each helper in the list of a row's reason."""
    listed = re.search(r"Among the helpers,[^:]*: (.*)", reason, re.S)
    if not listed:
        return
    for item in re.split(rf"; (?={NAME}: )", listed[1].split(" Steps carried under")[0]):
        name, text = item.split(": ", 1)
        yield name, re.sub(r"(?: \[\*[^\]]*\])?\.?$", "", text)


def hypotheses(signature):
    """The contents of the round brackets at the top level of a signature, up to the colon before the statement."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(signature):
        if c in "([{":
            depth += 1
            start = i if depth == 1 else start
        elif c in ")]}":
            depth -= 1
            if depth == 0 and c == ")":
                out.append(signature[start + 1:i])
        elif c == ":" and depth == 0:
            break
    return out


def left_out(signature, text):
    """The conditions of a lemma that its description does not name."""
    said = re.sub(r"\([^()]*\)", "", text)
    if said.startswith("*") or re.search(r"\blines?\b|'s analogue", said):
        return []
    hyps = hypotheses(signature)
    return [what for what, asked, named in CONDITIONS
            if any(asked.search(h) for h in hyps) and not named.search(said)]


class LedgerHelperDescriptions(unittest.TestCase):
    def setUp(self):
        self.found = collections.defaultdict(lambda: collections.defaultdict(list))
        for f in DATA.glob("star*_ledger.json"):
            chapter = f.name[len("star"):-len("_ledger.json")]
            if chapter.isdigit() and int(chapter) >= FIRST:
                for r in json.loads(f.read_text(encoding="utf-8")):
                    for name, text in descriptions(r["reason"]):
                        self.found[name][text].append(r["id"])
        self.assertGreater(len(self.found), 300)  # the lists were read

    def test_one_description_for_each_lemma(self):
        for name, texts in sorted(self.found.items()):
            if name not in PER_ROW:
                with self.subTest(name):
                    self.assertEqual(len(texts), 1, dict(texts))

    def test_no_condition_is_left_out(self):
        signatures = {}
        for p in sorted((ROOT / "PM").rglob("*.lean")):
            text = p.read_text(encoding="utf-8")
            for m in DECLARATION.finditer(text):
                signatures[m[1]] = text[m.end():].split(":=", 1)[0]
        read = [n for n in self.found if n in signatures]
        self.assertGreater(len(read), 300)
        for name in sorted(read):
            for text, rows in self.found[name].items():
                with self.subTest(name, rows=rows):
                    self.assertEqual(left_out(signatures[name], text), [], text)

    def test_a_planted_fault_is_reported(self):
        put = " [Reducibility S] (h : KIs S Φ X) {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) :\n    QThm S (iff p q)"
        self.assertEqual(left_out(put, "the known term is put for the description"), ["extensional"])
        self.assertEqual(left_out(put, "the known term is put for the description in an extensional proposition"), [])
        given = " (h : KRel S R F) {Y : Sym V l} (hY : QThm S (symGiven Y)) : KIs S (R ʻₖ Y) (F Y)"
        old = "R'y is Fy, for a relation R that belongs to F (*30.3's analogue)"
        self.assertEqual(left_out(given, old), ["a predicative function gives a letter"])
        self.assertEqual(left_out(" (hx : QThm S (imp H (symGiven x))) : p", "the class is put for ι'x under Hp"),
                         ["a predicative function gives a letter"])
        reason = "*1.1 is used. Among the helpers, with the propositions each brings: KRel.is: " + old + \
            " [*2.27, *3.3]; qput: put under Hp. Steps carried under an apparent variable are glue."
        self.assertEqual(list(descriptions(reason)), [("KRel.is", old), ("qput", "put under Hp")])


if __name__ == "__main__":
    unittest.main()

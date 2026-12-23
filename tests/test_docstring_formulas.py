"""A docstring of a Lean file gives a formula of PM whole, and is not a placeholder.

A review found thirteen docstrings of PM/Star55.lean broken. A step that took its text from the cells of a table had
cut eleven of them at PM's sign "|", so that ✱55·29 read "`⊢ . ᗡ `.  (x↓) = ι|[✱55·15 . ✱34·42] ...", and two were
the labels "D122" and "D123". `broken` reads every docstring and every module docstring (`/-! ... -/`) and reports

- a code span that is not closed, that begins or ends with a space, or in which a bracket is not closed: it is cut;
- outside the code spans, "|" at the end of a word and before "[" or a capital, or "`." and two spaces: what a cut
  leaves behind;
- a docstring that is a label or a mark for later, and nothing else.
"""
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

DOCSTRING = re.compile(r"/-[-!](.*?)-/", re.S)
FENCE = re.compile(r"```.*?```", re.S)
SPAN = re.compile(r"`([^`]*)`")
PLACEHOLDER = re.compile(r"[A-Z]{1,3}\d+|TODO|FIXME|XXX|\.\.\.|…")


def faults(text):
    """What is broken in the text of one docstring: a list of messages."""
    text = FENCE.sub("", text)
    out = []
    if PLACEHOLDER.fullmatch(text.strip()):
        out.append("a placeholder")
    if text.count("`") % 2:
        return out + ["a code span is not closed"]
    if re.search(r"`\.[ \t]{2,}\S", text):
        out.append('"`." and two spaces')
    flat = re.sub(r"\s+", " ", text)
    for span in SPAN.findall(flat):
        if span != span.strip():
            out.append(f"the code span {span!r} begins or ends with a space")
        for a, b in ("()", "[]", "{}"):
            if span.count(a) != span.count(b):
                out.append(f"the code span {span!r} does not close {a}")
    if (m := re.search(r"\S\|[\[A-Z]", SPAN.sub("", flat))):
        out.append(f'a stray "|" in {m.group()!r}')
    return out


def broken(text):
    """(line, fault) for each broken docstring of a Lean file's text."""
    return [(text.count("\n", 0, m.start()) + 1, f) for m in DOCSTRING.finditer(text) for f in faults(m.group(1))]


class DocstringFormulas(unittest.TestCase):
    def test_repository(self):
        files = [p for p in sorted(ROOT.rglob("*.lean")) if ".lake" not in p.parts]
        spans, found = 0, []
        for p in files:
            text = p.read_text(encoding="utf-8")
            spans += sum(len(SPAN.findall(m.group(1))) for m in DOCSTRING.finditer(text))
            found += [f"{p.relative_to(ROOT)}:{line}: {f}" for line, f in broken(text)]
        self.assertGreater(spans, 5000)  # the docstrings were read
        self.assertEqual(found, [], "\n" + "\n".join(found))

    def test_a_planted_fault_is_reported(self):
        for doc in ("✱55·29 `⊢ . ᗡ `.  (x↓) = ι|[✱55·15 . ✱34·42] x has the premise",
                    "✱55·571 `⊢ . (x ↓ y) `.  S = ι'x ↑ S⃖'y|No hint in the print",
                    "✱55·29 `⊢ . ᗡ ` (x↓) = ι", "✱55·29 ᗡ, (x↓) = ι|[✱55·15]", "✱55·57 `⊢ . R | (x ↓ y`", "✱55·13 `⊢ : z", "D122", "TODO"):
            for text in (f"/-- {doc} -/\ntheorem t : p := h\n", f"/-!\n  {doc}\n-/\n"):
                with self.subTest(text=text):
                    self.assertTrue(broken(text))
        self.assertEqual(broken("\n/-- D123 -/\ntheorem t : p := h\n")[0][0], 2)  # the line

    def test_a_whole_formula_is_not_reported(self):
        for doc in ("✱55·29 `⊢ . ᗡ | (x↓) = ι` [✱55·15 . ✱34·42] x has the premise", "R | (x ↓ y), R| and |R at their terms",
                    "✱55·571 `⊢ . (x ↓ y) | S =\n    ι'x ↑ S⃖'y`. No hint in the print", "V̇", "✱2·01", "C", "F(GY)"):
            with self.subTest(doc=doc):
                self.assertEqual(broken(f"/-- {doc} -/\ntheorem t : p := h\n"), [])


if __name__ == "__main__":
    unittest.main()

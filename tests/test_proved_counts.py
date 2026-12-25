"""The docs' counts of proved propositions and of fidelity labels equal the ledgers' counts.

A review found a count of "proved" propositions that included primitive propositions (✱12·1 and
✱12·11 are taken as primitive, not proved). Here a chapter's proved count is its ledger rows less
those of category `primitive`. Each claim is found in README.md or docs/ by a pattern; a claim the
docs no longer state in this form is skipped (reported as a skip), not failed.
"""
import os
import re
import sys
import unittest
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import docs_text, ledger


def proved(ch):
    return sum(1 for r in ledger(ch) if r["category"] != "primitive")


def fidelity(ch, category=None):
    c = Counter(r["fidelity"] for r in ledger(ch) if category in (None, r["category"]))
    return c["pm-lines"], c["pm-lines+extra"]


def claims():
    """(name, pattern, the numbers the ledgers give for its groups)."""
    star11 = Counter(r["category"] for r in ledger("star11"))
    r2 = Counter(r["fidelity"] for r in ledger("replay2"))
    return [
        ("✱2–✱5 propositions", r"all (\d+) ✱2–✱5 propositions", (len(ledger("replay")),)),
        ("✱11 assertions", r"\*\*✱11\*\* \((\d+) assertions; `star11_ledger\.json`\)", (star11["assertion"],)),
        ("✱11 rules", r"✱11 is counted without its (\w+) numbered rules \(✱11·07",
         ({4: "four"}.get(star11["rule/prose"], str(star11["rule/prose"])),)),
        ("✱13, ✱14 proved", r"\| ✱13, ✱14 \| (\d+) of \d+; (\d+) of \d+", (proved("star13"), proved("star14"))),
        ("✱20, ✱21 proved", r"\| ✱20, ✱21 \| (\d+) of \d+; (\d+) of \d+", (proved("star20"), proved("star21"))),
        ("✱13–✱21 formalized", r"Of the (\d+) formalized ✱13, ✱14, ✱20 and ✱21 propositions \(counting one variant of ✱14·21\)",
         (sum(proved(c) for c in ["star13", "star14", "star20", "star21"]) + 1,)),
        ("✱11 fidelity", r"All \d+ are written from PM's Dem\. or bracketed hint:\s+(\d+)\s+`pm-lines`, (\d+) `pm-lines\+extra`",
         fidelity("star11", "assertion")),
        ("✱13 fidelity", r"✱13 (\d+) / (\d+) of (\d+)", fidelity("star13") + (proved("star13"),)),
        ("✱14 fidelity", r"✱14\s+(\d+) / (\d+) of (\d+)", fidelity("star14") + (proved("star14"),)),
        ("✱20 fidelity", r"✱20 (\d+) / (\d+) of (\d+)", fidelity("star20") + (proved("star20"),)),
        ("✱21 fidelity", r"✱21 (\d+) / (\d+) of (\d+)", fidelity("star21") + (proved("star21"),)),
        ("✱22 fidelity", r"✱22 (\d+) / (\d+) of (\d+)", fidelity("star22") + (proved("star22"),)),
        ("✱24 fidelity", r"✱24 (\d+) / (\d+) of (\d+)", fidelity("star24") + (proved("star24"),)),
        ("✱25 fidelity", r"✱25 (\d+) / (\d+) of (\d+)", fidelity("star25") + (proved("star25"),)),
        ("✱30 fidelity", r"✱30 (\d+) / (\d+) of (\d+)", fidelity("star30") + (proved("star30"),)),
        ("✱31 fidelity", r"✱31 (\d+) / (\d+) of (\d+)", fidelity("star31") + (proved("star31"),)),
        ("✱32 fidelity", r"✱32 (\d+) / (\d+) of (\d+)", fidelity("star32") + (proved("star32"),)),
        ("✱33 fidelity", r"✱33 (\d+) / (\d+) of (\d+)", fidelity("star33") + (proved("star33"),)),
        ("✱34 fidelity", r"✱34 (\d+) / (\d+) of (\d+)", fidelity("star34") + (proved("star34"),)),
        ("✱35 fidelity", r"✱35 (\d+) / (\d+) of (\d+)", fidelity("star35") + (proved("star35"),)),
        ("✱36 fidelity", r"✱36 (\d+) / (\d+) of (\d+)", fidelity("star36") + (proved("star36"),)),
        ("✱37 fidelity", r"✱37 (\d+) / (\d+) of (\d+)", fidelity("star37") + (proved("star37"),)),
        ("✱38 fidelity", r"✱38 (\d+) / (\d+) of (\d+)", fidelity("star38") + (proved("star38"),)),
        ("✱40 fidelity", r"✱40 (\d+) / (\d+) of (\d+)", fidelity("star40") + (proved("star40"),)),
        ("✱41 fidelity", r"✱41 (\d+) / (\d+) of (\d+)", fidelity("star41") + (proved("star41"),)),
        ("✱42 fidelity", r"✱42 (\d+) / (\d+) of (\d+)", fidelity("star42") + (proved("star42"),)),
        ("✱43 fidelity", r"✱43 (\d+) / (\d+) of (\d+)", fidelity("star43") + (proved("star43"),)),
        ("✱50 fidelity", r"✱50 (\d+) / (\d+) of (\d+)", fidelity("star50") + (proved("star50"),)),
        ("✱51 fidelity", r"✱51 (\d+) / (\d+) of (\d+)", fidelity("star51") + (proved("star51"),)),
        ("✱52 fidelity", r"✱52 (\d+) / (\d+) of (\d+)", fidelity("star52") + (proved("star52"),)),
        ("✱53 fidelity", r"✱53 (\d+) / (\d+) of (\d+)", fidelity("star53") + (proved("star53"),)),
        ("✱54 fidelity", r"✱54 (\d+) / (\d+) of (\d+)", fidelity("star54") + (proved("star54"),)),
        ("✱55 fidelity", r"✱55 (\d+) / (\d+) of (\d+)", fidelity("star55") + (proved("star55"),)),
        ("✱56 fidelity", r"✱56 (\d+) / (\d+) of (\d+)", fidelity("star56") + (proved("star56"),)),
        ("✱60 fidelity", r"✱60 (\d+) / (\d+) of (\d+)", fidelity("star60") + (proved("star60"),)),
        ("✱61 fidelity", r"✱61 (\d+) / (\d+) of (\d+)", fidelity("star61") + (proved("star61"),)),
        ("✱62 fidelity", r"✱62 (\d+) / (\d+) of (\d+)", fidelity("star62") + (proved("star62"),)),
        ("✱70 fidelity", r"✱70 (\d+) / (\d+) of (\d+)", fidelity("star70") + (proved("star70"),)),
        ("✱71 fidelity", r"✱71 (\d+) / (\d+) of (\d+)", fidelity("star71") + (proved("star71"),)),
        ("✱72 fidelity", r"✱72 (\d+) / (\d+) of (\d+)", fidelity("star72") + (proved("star72"),)),
        ("✱73 fidelity", r"✱73 (\d+) / (\d+) of (\d+)", fidelity("star73") + (proved("star73"),)),
        ("✱74 fidelity", r"✱74 (\d+) / (\d+) of (\d+)", fidelity("star74") + (proved("star74"),)),
        ("✱80 fidelity", r"✱80 (\d+) / (\d+) of (\d+)", fidelity("star80") + (proved("star80"),)),
        ("✱81 fidelity", r"✱81 (\d+) / (\d+) of (\d+)", fidelity("star81") + (proved("star81"),)),
        ("✱82 fidelity", r"✱82 (\d+) / (\d+) of (\d+)", fidelity("star82") + (proved("star82"),)),
        ("✱83 fidelity", r"✱83 (\d+) / (\d+) of (\d+)", fidelity("star83") + (proved("star83"),)),
        ("✱84 fidelity", r"✱84 (\d+) / (\d+) of (\d+)", fidelity("star84") + (proved("star84"),)),
        ("✱85 fidelity", r"✱85 (\d+) / (\d+) of (\d+)", fidelity("star85") + (proved("star85"),)),
        ("✱88 fidelity", r"✱88 (\d+) / (\d+) of (\d+)", fidelity("star88") + (proved("star88"),)),
        ("✱90 fidelity", r"✱90 (\d+) / (\d+) of (\d+)", fidelity("star90") + (proved("star90"),)),
        ("✱91 fidelity", r"✱91 (\d+) / (\d+) of (\d+)", fidelity("star91") + (proved("star91"),)),
        ("✱92 fidelity", r"✱92 (\d+) / (\d+) of (\d+)", fidelity("star92") + (proved("star92"),)),
        ("✱93 fidelity", r"✱93 (\d+) / (\d+) of (\d+)", fidelity("star93") + (proved("star93"),)),
        ("✱94 fidelity", r"✱94 (\d+) / (\d+) of (\d+)", fidelity("star94") + (proved("star94"),)),
        ("✱95 fidelity", r"✱95 (\d+) / (\d+) of (\d+)", fidelity("star95") + (proved("star95"),)),
        ("✱96 fidelity", r"✱96 (\d+) / (\d+) of (\d+)", fidelity("star96") + (proved("star96"),)),
        ("✱97 fidelity", r"✱97 (\d+) / (\d+) of (\d+)", fidelity("star97") + (proved("star97"),)),
        ("Replay2 follows PM", r"The other (\d+) were first proved with derived rules \(`PM/Derived\.lean`\)\. (\d+) of these",
         (sum(r2.values()), r2["pm-lines"] + r2["pm-lines+extra"])),
        ("Replay2 pm-lines", r"Of the (\d+) that are `pm-lines`", (r2["pm-lines"],)),
        ("Replay2 pm-lines+extra", r"The (\d+) `pm-lines\+extra` proofs need", (r2["pm-lines+extra"],)),
        ("Replay2 unchanged", r"(\d+) are `unchanged`: the transcription", (r2["unchanged"],)),
    ]


class ProvedCounts(unittest.TestCase):
    def test_star12_is_primitive(self):
        rows = ledger("star12")
        self.assertEqual(sorted(r["id"] for r in rows), ["*12.1", "*12.11"])
        self.assertTrue(all(r["category"] == "primitive" for r in rows))
        self.assertRegex(docs_text(), r"✱12 \| no assertions: ✱12·1, ✱12·11 are rules")

    def test_claims(self):
        text = docs_text()
        for name, pattern, want in claims():
            with self.subTest(name):
                found = re.findall(pattern, text)
                if not found:
                    self.skipTest(f"claim not found in the docs: {pattern}")
                for f in found:
                    got = f if isinstance(f, tuple) else (f,)
                    self.assertEqual(tuple(str(x) for x in want), got, f"docs claim {pattern!r}")


if __name__ == "__main__":
    unittest.main()

"""The proof explanations of a Prove2Me export (scripts/prove2me/metadata.py, `explanation`) said of every derivation of
✱2–✱5 that it "follows PM's own demonstration" or "replays PM's demonstration". That is wider than the ledgers, which
record citations: many of the proofs were found by a search from PM's citations, and for many PM prints a hint and no
demonstration. For each of the 188 propositions the explanation must say what its ledger row records and no more. And
the pages of the descriptions must be those of data/vol1_items.json, which has the print's page where the ebook's page
mark stands before the wrong proposition. Needs no Lean toolchain.
"""
import importlib.util
import json
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

METADATA = ROOT / "scripts" / "prove2me" / "metadata.py"
sys.path.insert(0, str(METADATA.parent))  # metadata.py imports export.py from its directory
spec = importlib.util.spec_from_file_location("metadata", METADATA)
metadata = importlib.util.module_from_spec(spec)
spec.loader.exec_module(metadata)

CARD = {"node_deps": [], "helpers": [], "macro_uses_expanded": [], "references_renamed": [], "source": "S", "lean": "L"}


def ledger(name):
    return {x["id"]: x for x in json.loads((ROOT / "data" / name).read_text(encoding="utf-8"))}


class Explanations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.led1, cls.led2 = ledger("replay_ledger.json"), ledger("replay2_ledger.json")
        cls.said = {pm: metadata.explanation(pm, pm, {"latex": "p"}, "$p$", CARD, cls.led1, cls.led2, False)
                    for pm in cls.led1}

    def test_no_claim_that_the_proof_follows_pms(self):
        """Nor the history of a ledger row, which some notes give."""
        self.assertEqual(len(self.said), 188)
        for pm, text in self.said.items():
            with self.subTest(pm):
                self.assertIn("**Proof idea.**", text)
                for claim in ("own demonstration", "replays", "exactly PM's citations", "vol1.jsonl"):
                    self.assertNotIn(claim, text)

    def test_it_says_what_the_ledger_records(self):
        star = metadata.star
        for pm, text in self.said.items():
            with self.subTest(pm):
                if pm in self.led2:
                    row = self.led2[pm]
                    cited, extra = row["cited_used"], row["extra_used"]
                    self.assertIn("PM's demonstration" if row["pm_text"] == "dem" else "PM's hint", text)
                else:
                    row = self.led1[pm]
                    cited, extra = row["cited"], row["extra"]
                    self.assertTrue(row["in_lean"])
                    self.assertEqual("uses no other proposition" in text, not extra)
                for c in cited + extra:
                    self.assertIn(star(c), text)
                self.assertEqual("tacit" in text.lower(), bool(row.get("tacit") or pm in self.led2 and extra))

    def test_pages_are_those_of_the_list_of_items(self):
        code = METADATA.read_text(encoding="utf-8")
        self.assertIn('load("data", "vol1_items.json")', code)
        self.assertNotIn('v.get("page")', code)


if __name__ == "__main__":
    unittest.main()

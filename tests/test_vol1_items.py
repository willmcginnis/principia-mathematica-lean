"""data/vol1_items.json has each numbered item of PM Vol I once, in PM's order, and has every item that
data/vol1.jsonl cites.

The list lacked ✱40·81, ✱71·341, ✱93·12, ✱93·2 and ✱96·31 and had a ✱92·2 that PM does not have: the transcription's
labels of the first two are not in bold, those of the next two have a wrong number, and so has the 1910 print's own
label of ✱96·31. The transcription is not in the repository, so the list is tested against what it says of itself and
against the citations in data/vol1.jsonl. An item that is neither cited there nor out of place can still be missing,
as ✱71·341 was: `scripts/parse_vol1.py`, run on the transcription, prints each label that it does not read.
"""
import json
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import DATA

# the one place where PM prints a smaller number after a larger one (p. 135)
OUT_OF_ORDER = [("*9.02", "*9.011")]
# numbers cited in data/vol1.jsonl, by the row given, that PM does not have: slips of the print or of the transcription
NO_SUCH_ITEM = {("*14.131", "*13.6"), ("*22.61", "*44.58"), ("*31.16", "*21.35"), ("*33.125", "*32.123"),
                ("*43.31", "*35.45"), ("*51.231", "*3.191"), ("*52.173", "*52.5"), ("*52.23", "*2.35"),
                ("*73.701", "*73.030"), ("*94.63", "*91.5020")}
CITATION = re.compile(r"\*\s*(\d+)((?:·\d+)+)")


def out_of_order(items):
    """The pairs of neighbours whose numbers do not increase (as decimals: ✱9·011, ✱9·02, ✱9·1), or whose pages
    decrease. A number that is there twice is found too."""
    key = [(x["chapter"], x["id"].split(".")[1]) for x in items]
    return [(a["id"], b["id"]) for a, b, j, k in zip(items, items[1:], key, key[1:])
            if j >= k or a["page"] > b["page"]]


def cited():
    """(row, number) for each citation in data/vol1.jsonl; ✱10·11·21 cites ✱10·11 and ✱10·21."""
    out = set()
    for line in (DATA / "vol1.jsonl").read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        text = " ".join([r["statement"], r["inline_hint"] or "", *(p["hint"] + " " + p["formula"] for p in r["proof"])])
        out |= {(r["id"], f"*{int(m[1])}.{n}") for m in CITATION.finditer(text) for n in m[2].split("·")[1:]}
    return out


class Vol1Items(unittest.TestCase):
    def setUp(self):
        self.items = json.loads((DATA / "vol1_items.json").read_text(encoding="utf-8"))
        self.ids = {x["id"] for x in self.items}

    def test_each_once_and_in_order(self):
        self.assertEqual(len(self.ids), len(self.items))
        self.assertEqual(out_of_order(self.items), OUT_OF_ORDER)

    def test_every_item_cited_is_listed(self):
        self.assertEqual({(r, n) for r, n in cited() if n not in self.ids}, NO_SUCH_ITEM)

    def test_the_faults_found_would_be_found(self):
        """An item missing, a number that PM does not have, and an item with the page of another."""
        numbers = {n for _, n in cited()}
        for i in ("*24.51", "*40.81", "*93.2", "*96.31"):
            self.assertIn(i, numbers)
        k = next(k for k, x in enumerate(self.items) if x["id"] == "*93.2")
        planted = self.items[:k] + [{**self.items[k], "id": "*92.2", "chapter": 92}] + self.items[k + 1:]
        self.assertIn(("*93.132", "*92.2"), out_of_order(planted))
        planted = [{**x, "page": {"*92.12": 610, "*95.31": 644}.get(x["id"], x["page"])} for x in self.items]
        self.assertEqual(out_of_order(planted), OUT_OF_ORDER + [("*92.12", "*92.121"), ("*95.31", "*95.32")])


if __name__ == "__main__":
    unittest.main()

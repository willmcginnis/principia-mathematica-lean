"""data/vol1_items.json has each numbered item of PM Vol I once and in PM's order.

The list lacked ✱40·81, ✱71·341, ✱93·12, ✱93·2 and ✱96·31 and had a ✱92·2 that PM does not have: the transcription's
labels of the first two are not in bold, those of the next two have a wrong number, and so has the 1910 print's own
label of ✱96·31. It also had ✱3·03, ✱9·131 and ✱11·07 in the wrong category. The transcription is not in the
repository, so the tests compare the list with data/vol1.jsonl, which is parsed from it, and with itself:

- its numbers are those of data/vol1.jsonl but for six added and one removed, named below, and each is there once;
- the numbers increase along the list, with one exception, named;
- the pages never decrease along it (a wrong page that leaves them so is not found);
- every number that the tests read as cited in data/vol1.jsonl is in it, with nine exceptions, named;
- the three categories are as PM gives them.

An item that neither file has and that data/vol1.jsonl does not cite is not found: ✱71·341 and ✱93·12 were such items.
`scripts/parse_vol1.py`, run on the transcription, prints the numbers that open a paragraph, stand before a formula and
have no record. It prints ✱71·341, but not an item whose number has a record from elsewhere, as ✱52·46 has from the
quotation in its chapter's summary.
"""
import json
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import DATA

# items that data/vol1.jsonl has no row for, and its one number that PM does not have (data/README.md)
ADDED = {"*24.51", "*40.81", "*71.341", "*93.12", "*93.2", "*96.31"}
REMOVED = {"*92.2"}
# the one place where PM prints a smaller number after a larger one (p. 135)
OUT_OF_ORDER = [("*9.02", "*9.011")]
# numbers cited in data/vol1.jsonl, by the row given, that PM does not have: slips of the print or of the transcription
NO_SUCH_ITEM = {("*14.131", "*13.6"), ("*31.16", "*21.35"), ("*33.125", "*32.123"), ("*43.31", "*35.45"),
                ("*51.231", "*3.191"), ("*52.173", "*52.5"), ("*52.23", "*2.35"), ("*73.701", "*73.030"),
                ("*94.63", "*91.5020")}
# *10·11, or as the transcription sometimes has it: 10·11, *10.11, *10*11, *10· 11; then any further ·21
CITATION = re.compile(r"(?:\*\s*|(?<![\d·])(?=\d+·))(\d+)([·.*]\s*\d+(?:[·*]\s*\d+)*)")

ROWS = [json.loads(line) for line in (DATA / "vol1.jsonl").read_text(encoding="utf-8").splitlines()]


def wrong_numbers(items):
    """The numbers missing from the list, and those that it should not have."""
    return {x["id"] for x in items} ^ ({r["id"] for r in ROWS} - REMOVED | ADDED)


def out_of_order(items):
    """The pairs of neighbours whose numbers do not increase (as decimals: ✱9·011, ✱9·02, ✱9·1)."""
    key = [(x["chapter"], x["id"].split(".")[1]) for x in items]
    return [(a["id"], b["id"]) for a, b, j, k in zip(items, items[1:], key, key[1:]) if j >= k]


def pages_decrease(items):
    """The pairs of neighbours whose pages decrease."""
    return [(a["id"], b["id"]) for a, b in zip(items, items[1:]) if a["page"] > b["page"]]


def cited():
    """(row, number) for each citation in data/vol1.jsonl; ✱10·11·21 cites ✱10·11 and ✱10·21."""
    out = set()
    for r in ROWS:
        text = " ".join([r["statement"], r["inline_hint"] or "", *(p["hint"] + " " + p["formula"] for p in r["proof"])])
        out |= {(r["id"], f"*{int(m[1])}.{n}") for m in CITATION.finditer(text) for n in re.findall(r"\d+", m[2])}
    return out


class Vol1Items(unittest.TestCase):
    def setUp(self):
        self.items = json.loads((DATA / "vol1_items.json").read_text(encoding="utf-8"))
        self.ids = {x["id"] for x in self.items}

    def test_each_once_and_in_order(self):
        self.assertEqual(wrong_numbers(self.items), set())
        self.assertEqual(len(self.ids), len(self.items))
        self.assertEqual(out_of_order(self.items), OUT_OF_ORDER)
        self.assertEqual(pages_decrease(self.items), [])

    def test_every_item_cited_is_listed(self):
        self.assertEqual({(r, n) for r, n in cited() if n not in self.ids}, NO_SUCH_ITEM)

    def test_three_categories(self):
        """✱3·03 has a Dem. and no Pp, ✱9·131 is headed "Definition", and ✱11·07 ends with "Pp"."""
        cat = {x["id"]: x["cat"] for x in self.items}
        self.assertEqual([cat[i] for i in ("*3.03", "*9.131", "*11.07")], ["rule/prose", "Df", "Pp"])

    def test_the_faults_found_would_be_found(self):
        """An item missing, a number that PM does not have, and an item with the page of another."""
        for i in ("*2.07", "*71.341", "*93.12"):
            self.assertEqual(wrong_numbers([x for x in self.items if x["id"] != i]), {i})
        numbers = {n for _, n in cited()}  # these would be found missing even if data/vol1.jsonl had no row for them
        for i in ("*2.07", "*24.51", "*40.81", "*52.42", "*56.19", "*71.23", "*93.2", "*96.31"):
            self.assertIn(i, numbers)
        planted = [{**x, "id": "*92.2", "chapter": 92} if x["id"] == "*93.2" else x for x in self.items]
        self.assertEqual(wrong_numbers(planted), {"*92.2", "*93.2"})
        self.assertIn(("*93.132", "*92.2"), out_of_order(planted))
        pages = {"*9.02": 136, "*92.12": 610, "*95.31": 644}
        planted = [{**x, "page": pages.get(x["id"], x["page"])} for x in self.items]
        self.assertEqual(pages_decrease(planted), [("*9.02", "*9.011"), ("*92.12", "*92.121"), ("*95.31", "*95.32")])


if __name__ == "__main__":
    unittest.main()

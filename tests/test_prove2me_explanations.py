"""The proof explanations of a Prove2Me export (scripts/prove2me/metadata.py, `explanation`) said of every derivation of
✱2–✱5 that it "follows PM's own demonstration" or "replays PM's demonstration" and, of many, that it "uses exactly PM's
citations". The ledgers do not show the first, and the second was false of the proofs that leave out a proposition PM cites
or use none of them. The explanation of each of the 188 must now say what its ledger row records: which of PM's
citations the proof uses, which it does not, what it adds and what PM leaves tacit. One that says of a citation that it
is used, where the ledger has it as unused, fails.

The ledgers are compared with the proofs too, by the names that the proofs of PM/Replay.lean and PM/Replay2.lean use:
a citation recorded as used must be named there, one recorded as unused must not, and nothing may be used that the row
does not list, but for the propositions behind the tacit steps. PM gives the names Simp, Syll and Transp to several
propositions each; the first ledger lists all of them under `cited` where PM cites by the name, so such a citation counts
as used if one of its propositions is.

The pages of the descriptions must be those of data/vol1_items.json, which has the print's page where the ebook's page
mark stands before the wrong proposition. Needs no Lean toolchain.
"""
import importlib.util
import json
import os
import re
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
CONSTRUCTORS = {"taut": "*1.2", "add": "*1.3", "perm": "*1.4", "assoc": "*1.5", "sum": "*1.6"}
SYLL, JOIN = {"*2.05", "*2.06"}, {"*3.2"}   # behind the tacit steps Syll and ✱3·03 (PM/Replay.lean's header)
NOT_USED = r"PM also cites (.*?), which it does not use\."
NONE_USED = r"uses none of the propositions that PM cites: (.*?)\. It uses "


def data(*name):
    return json.loads((ROOT / "data").joinpath(*name).read_text(encoding="utf-8"))


def ledger(name):
    return {x["id"]: x for x in data(name)}


def named(path):
    """For each theorem of a replay file: the propositions its proof names, and the other identifiers in it."""
    text = re.sub(r"/-.*?-/|--[^\n]*", " ", (ROOT / path).read_text(encoding="utf-8"), flags=re.S)
    out = {}
    for m in re.finditer(r"^theorem t(\d+_\d+)\b.*?:=(.*?)(?=^theorem |^end )", text, re.M | re.S):
        used = {"*" + n.replace("_", ".") for n in re.findall(r"\bt(\d+_\d+)\b", m[2])}
        used |= {CONSTRUCTORS[c] for c in re.findall(r"\bThm\.(taut|add|perm|assoc|sum)\b", m[2])}
        out["*" + m[1].replace("_", ".")] = used, set(re.findall(r"\bsyl\w*", m[2]))
    return out


def ids(text):
    """The propositions a text names, as ids."""
    return {f"*{a}.{b}" for a, b in re.findall(r"✱(\d+)·(\d+)", text)}


def faults(text, row, extra):
    """What an explanation says that its ledger row does not record, or leaves unsaid of it."""
    unused = [x for x in re.findall(NONE_USED if "uses none of" in text else NOT_USED, text)]
    said_unused = ids(unused[0]) if unused else set()
    used = re.search(r"The derivation uses (✱.*?), which PM cites\.", text)
    said_used = ids(used[1]) if used else set()
    added = re.search(r"It (?:also )?uses (✱[^.]*?), which PM does not cite\.", text)
    out = []
    for what, said, has in (("used", said_used, row["cited_used"]), ("unused", said_unused, row["cited_unused"]),
                            ("added", ids(added[1]) if added else set(), extra)):
        if said != set(has):
            out.append(f"{what}: says {sorted(said)}, the ledger has {sorted(has)}")
    if ("Steps that PM leaves tacit:" in text) != bool(row.get("tacit")):
        out.append("tacit")
    return out


class Explanations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.led1, cls.led2 = ledger("replay_ledger.json"), ledger("replay2_ledger.json")
        cls.shared = metadata.shared_names(data("naming", "pm_names.json")["names"])
        cls.said = {pm: cls.explain(cls.led1, cls.led2, pm) for pm in cls.led1}

    @classmethod
    def explain(cls, led1, led2, pm):
        return metadata.explanation(pm, pm, {"latex": "p"}, "$p$", CARD, led1, led2, False, cls.shared)

    def row(self, pm):
        return (self.led2[pm], self.led2[pm]["extra_used"]) if pm in self.led2 else (self.led1[pm], self.led1[pm]["extra"])

    def test_no_claim_that_the_proof_follows_pms(self):
        self.assertEqual(len(self.said), 188)
        for pm, text in self.said.items():
            with self.subTest(pm):
                self.assertIn("**Proof idea.**", text)
                for claim in ("own demonstration", "replays", "exactly PM's citations", "Hilbert term", "vol1.jsonl"):
                    self.assertNotIn(claim, text)

    def test_it_says_what_the_ledger_records(self):
        for pm, text in self.said.items():
            with self.subTest(pm):
                self.assertEqual(faults(text, *self.row(pm)), [])
                if pm in self.led2:
                    self.assertIn("from PM's demonstration" if self.led2[pm]["pm_text"] == "dem" else "PM prints a hint", text)

    def test_a_citation_said_to_be_used_that_is_not_fails(self):
        """The control: a card written from a row that has an unused citation as used."""
        for pm in ("*4.63", "*5.36", "*5.62"):
            row, extra = self.row(pm)
            wrong = {**row, "cited_used": row["cited_used"] + row["cited_unused"], "cited_unused": []}
            led1, led2 = ({}, {pm: wrong}) if pm in self.led2 else ({pm: wrong}, {})
            with self.subTest(pm):
                self.assertTrue(faults(self.explain(led1, led2, pm), row, extra))

    def test_the_ledgers_are_those_of_the_proofs(self):
        first, second = named("PM/Replay.lean"), named("PM/Replay2.lean")
        self.assertEqual(set(second), set(self.led2))
        self.assertEqual(set(first), {pm for pm, r in self.led1.items() if r.get("in_lean")})
        self.assertEqual(set(first), {pm for pm, r in self.led1.items() if "cited_used" in r})
        self.assertEqual(set(first), {pm for pm, r in self.led1.items() if "cited_unused" in r})
        for pm, (used, syl) in {**first, **second}.items():
            row, extra = self.row(pm)
            listed = set(row["cited_used"]) | set(extra)
            tacit = set().union(*(s for t, s in (("Syll", SYLL), ("*3.03", JOIN)) if t in row.get("tacit", [])))
            with self.subTest(pm):
                self.assertEqual(sorted(used - listed - tacit), [], "used, not listed")
                self.assertEqual(sorted(listed - used - (SYLL if syl else set())), [], "listed, not used")
                self.assertEqual(sorted(used & set(row["cited_unused"])), [], "listed as unused, used")

    def test_every_citation_is_used_or_unused(self):
        """In the first ledger only the other propositions of a shared name may be in neither list."""
        names = [set(numbers) for _, numbers in self.shared]
        self.assertEqual(sorted(n for n, _ in self.shared), ["Simp", "Syll", "Transp"])
        for pm, r in self.led1.items():
            if not r.get("in_lean"):
                continue
            cited, used, unused = set(r["cited"]), set(r["cited_used"]), set(r["cited_unused"])
            with self.subTest(pm):
                self.assertTrue(used | unused <= cited and not used & unused)
                for c in cited - used - unused:
                    self.assertTrue(any(c in n and n & used for n in names), c)

    def test_pages_are_those_of_the_list_of_items(self):
        code = METADATA.read_text(encoding="utf-8")
        self.assertIn('load("data", "vol1_items.json")', code)
        self.assertNotIn('v.get("page")', code)


if __name__ == "__main__":
    unittest.main()

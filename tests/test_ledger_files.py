"""Every ledger file parses, ends with a newline, and every row has the fields of its ledger.

A review found that four ledger files had lost their final newline in a rewrite. The schemas below
are the fields each ledger's rows have (required, and optional with their types); a row missing a
field, with a field of the wrong type, or with a field no row of that ledger has, fails. A row whose PM
text refers to an earlier proof without naming a number must be `analogue` or record why it is not. No
row's reason may say that a citation is not used, or that something takes its place, if the row has it in
`cited_used`.
"""
import json
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import DATA

STAR = {"id": str, "page": int, "category": str, "method": str, "cited_used": list, "extra_used": list,
        "cited_unused": list, "note": str, "fidelity": str, "pm_text": str, "tacit": list, "reason": str}
GLUE = {"glue": list, "glue_kind": list}

# file stem: (required fields, optional fields)
SCHEMA = {
    "replay": ({"id": str, "tag": str, "cited": list},
               {"pm_cites": list, "analogue": str, "hint": list, "cited_used": list, "cited_unused": list, "extra": list, "note": str,
                "tacit": list, "uses_unresolved": list, "in_lean": bool, "repair_src": list}),
    "replay2": ({k: STAR[k] for k in STAR if k not in ("page", "category", "tacit")},
                {"pm_cites": list, "tacit": list, "scan_check": dict}),
    "star11": ({**STAR, **GLUE}, {}),
    "star12": (STAR, {}),
    "star13": ({**STAR, **GLUE}, {}),
    "star14": ({**STAR, **GLUE}, {}),
    "star20": ({**STAR, **GLUE}, {}),
    "star21": ({**STAR, **GLUE}, {}),
    "star22": ({**STAR, **GLUE}, {}),
    "star23": ({**STAR, **GLUE}, {}),
    "star24": ({**STAR, **GLUE}, {}),
    "star25": ({**STAR, **GLUE}, {}),
    "star30": ({**STAR, **GLUE}, {}),
    "star31": ({**STAR, **GLUE}, {}),
    "star32": ({**STAR, **GLUE}, {}),
    "star33": ({**STAR, **GLUE}, {}),
    "star34": ({**STAR, **GLUE}, {}),
    "star35": ({**STAR, **GLUE}, {}),
    "star36": ({**STAR, **GLUE}, {}),
    "star37": ({**STAR, **GLUE}, {}),
    "star38": ({**STAR, **GLUE}, {}),
    "star40": ({**STAR, **GLUE}, {}),
    "star41": ({**STAR, **GLUE}, {}),
    "star42": ({**STAR, **GLUE}, {}),
    "star43": ({**STAR, **GLUE}, {}),
    "star50": ({**STAR, **GLUE}, {}),
    "star51": ({**STAR, **GLUE}, {}),
    "star52": ({**STAR, **GLUE}, {}),
    "star53": ({**STAR, **GLUE}, {}),
    "star54": ({**STAR, **GLUE}, {}),
    "star55": ({**STAR, **GLUE}, {}),
    "star56": ({**STAR, **GLUE}, {}),
    "star60": ({**STAR, **GLUE}, {}),
    "star61": ({**STAR, **GLUE}, {}),
    "star62": ({**STAR, **GLUE}, {}),
    "star70": ({**STAR, **GLUE}, {}),
    "star71": ({**STAR, **GLUE}, {}),
    "star72": ({**STAR, **GLUE}, {}),
    "star73": ({**STAR, **GLUE}, {}),
    "star74": ({**STAR, **GLUE}, {}),
    "star80": ({**STAR, **GLUE}, {}),
    "star81": ({**STAR, **GLUE}, {}),
    "star82": ({**STAR, **GLUE}, {}),
    "star83": ({**STAR, **GLUE}, {}),
    "star84": ({**STAR, **GLUE}, {}),
    "star85": ({**STAR, **GLUE}, {}),
    "star88": ({**STAR, **GLUE}, {}),
    "star90": ({**STAR, **GLUE}, {}),
    "star91": ({**STAR, **GLUE}, {}),
    "star92": ({**STAR, **GLUE}, {}),
    "star93": ({**STAR, **GLUE}, {}),
    "star94": ({**STAR, **GLUE}, {}),
    "star95": ({**STAR, **GLUE}, {}),
    "star96": ({**STAR, **GLUE}, {}),
    "star97": ({**STAR, **GLUE}, {}),
    "star9f": ({**STAR, **GLUE}, {}),
}
VALUES = {"fidelity": {"pm-lines", "pm-lines+extra", "unchanged"},
          "category": {"assertion", "rule/prose", "primitive", "type"},
          "pm_text": {"dem", "hint", "none", "analogue"},
          "tag": {"FAITHFUL", "REPAIRED", "UNRESOLVED"}}
GLUE_KINDS = {"chain", "order", "under-exists"}
# a reference to an earlier proof, and the reason a row keeps `hint` when the reference names no number
REFERENCE = re.compile(r"\b(proof as above|as above|similar proof|proof similar|proof as before|as before|"
                       r"proof is analogous|analogous proof|similarly)\b", re.I)
NO_NUMBER_REASON = "PM's reference names no number, ruling 63's analogue is an analogous earlier number"

# "*37.62 and *71.16 are not used", "takes the place of *71.5 and *51.51"; not "*4.11 is not used as Transp"
# (a comma and "and" go on with the list only before its last number: "takes the place of *1.2, and *1.3 is used" ends at *1.2)
N = r"\*\d+\.\d+(?:[./]\d+)*"
SAID_UNUSED = re.compile(rf"({N}(?:(?:, and |, | and ){N})*) (?:is|are) not (?:used|needed)(?! as (?!(?:it|they) stand))|"
                         rf"\bplace of ({N}(?:(?:, and (?={N}(?:\.\s|\.?$|;|:))|, | and ){N})*)")


def said_unused(reason):
    """The numbers that a row's reason says are not used, or are replaced."""
    return {f"*{a}.{b}" for m in SAID_UNUSED.finditer(reason)
            for a, bs in re.findall(r"\*(\d+)\.([\d./]*\d)", m[1] or m[2]) for b in re.split(r"[./]", bs)}


class LedgerFiles(unittest.TestCase):
    def files(self):
        fs = sorted(DATA.glob("*_ledger.json"))
        self.assertTrue(fs, "no ledger files found")
        return fs

    def test_every_ledger_has_a_schema(self):
        self.assertEqual(sorted(f.name[: -len("_ledger.json")] for f in self.files()), sorted(SCHEMA))

    def test_final_newline(self):
        for f in self.files():
            with self.subTest(f.name):
                self.assertTrue(f.read_bytes().endswith(b"\n"), f"{f.name} does not end with a newline")

    def test_rows(self):
        for f in self.files():
            req, opt = SCHEMA[f.name[: -len("_ledger.json")]]
            rows = json.loads(f.read_text(encoding="utf-8"))
            self.assertIsInstance(rows, list, f.name)
            ids = [r.get("id") for r in rows]
            self.assertEqual(len(ids), len(set(ids)), f"{f.name}: duplicate ids")
            for r in rows:
                with self.subTest(file=f.name, id=r.get("id")):
                    self.assertEqual(sorted(set(req) - set(r)), [], "missing fields")
                    self.assertEqual(sorted(set(r) - set(req) - set(opt)), [], "unknown fields")
                    for k, v in r.items():
                        self.assertIsInstance(v, {**req, **opt}[k], k)
                        if k in VALUES:
                            self.assertIn(v, VALUES[k], k)
                    self.assertRegex(r["id"], r"^\*\d+\.\d+$")
                    for k in ("cited_used", "extra_used", "cited_unused", "glue", "cited", "extra"):
                        for x in r.get(k, []):
                            self.assertTrue(isinstance(x, str) and re.fullmatch(r"\*\d+\.\d+|\w+ \(\*\d+\.\d+\)", x),
                                            f"{k}: {x!r}")
                    if "glue" in r:
                        self.assertEqual(len(r["glue"]), len(r["glue_kind"]), "glue and glue_kind differ in length")
                        self.assertLessEqual(set(r["glue_kind"]), GLUE_KINDS)

    def test_references_without_a_number(self):
        """A row whose PM text refers to an earlier proof without naming a number ("Proof as above", "As
        above", "[Similar proof]", …; a citation "by ✱4·41" names no earlier proof) is `analogue`, or keeps
        `hint` with the reason recorded in its note (docs/FIDELITY.md, ruling 63's exceptions)."""
        hints = {}
        for line in (DATA / "vol1.jsonl").read_text(encoding="utf-8").splitlines():
            it = json.loads(line)
            h = re.sub(r"\\text\{(.*)\}", r"\1", it.get("inline_hint") or "")
            if REFERENCE.search(h) and not re.search(r"\*\d+·\d+", re.sub(r"\bby \*\d+·\d+", "", h)):
                hints[it["id"]] = h
        found = []
        for f in self.files():
            for r in json.loads(f.read_text(encoding="utf-8")):
                if r["id"] in hints and "pm_text" in r:
                    found.append(r["id"])
                    with self.subTest(file=f.name, id=r["id"], hint=hints[r["id"]]):
                        self.assertTrue(r["pm_text"] == "analogue" or NO_NUMBER_REASON in r["note"],
                                        f"{r['pm_text']} without the recorded reason")
        self.assertLessEqual({"*9.35", "*9.521", "*22.69"}, set(found))

    def test_not_used_and_used(self):
        """Seven rows of ✱70 and ✱71 said that a citation was not used, or was replaced, and had it in `cited_used`,
        since a helper lemma uses it. Such a row says where it is used."""
        self.assertEqual(said_unused("*37.62.64, *14.21 and *71.16 are not used: x. A takes the place of *71.5 and *51.51, "
                                     "and *37.1 is used. *4.11 is not used as Transp. *9.1 is not used as it stands."),
                         {"*37.62", "*37.64", "*14.21", "*71.16", "*71.5", "*51.51", "*9.1"})
        self.assertEqual(said_unused("A takes the place of *37.62, *37.64, and *71.16. B takes the place of *1.2, and *1.3 and *1.4 "
                                     "are used."), {"*37.62", "*37.64", "*71.16", "*1.2"})
        found = 0
        for f in self.files():
            for r in json.loads(f.read_text(encoding="utf-8")):
                said = said_unused(r.get("reason", ""))
                found += len(said)
                with self.subTest(file=f.name, id=r["id"]):
                    self.assertEqual(sorted(said & set(r.get("cited_used", []))), [], "said to be unused, and in cited_used")
        self.assertGreater(found, 700)  # the sentences were read


if __name__ == "__main__":
    unittest.main()

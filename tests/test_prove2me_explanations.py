"""The proof explanations of a Prove2Me export (scripts/prove2me/metadata.py) said of every derivation of ✱2–✱5 that it
"follows PM's own demonstration" or "replays PM's demonstration", and of 72 that it "uses exactly PM's citations". The
ledgers do not show the first. Of the 72, 22 derivations differ from the numbers listed on their own cards, and four still do
when a name that PM gives to several propositions counts as one citation (docs/EXPORT_LOG.md). Each of the 188 explanations
must now say what its ledger row records: what PM prints as its citations, a name that PM gives to several propositions (Simp, Syll,
Transp) as a name; which of them the proof uses and which not; what it adds; what PM leaves tacit.

`expected` writes that paragraph again from the ledgers, with code and wording of its own and without the generator's
functions, and the two must be equal, character for character. The faults that an earlier form of this test let pass
must fail: another tacit step, one name for another, a second sentence that calls an unused citation used.

expected_prove2me_explanations.txt has all that an explanation says of its own proposition, one line for each, as it was read
against PM's text (Gutenberg #78050) and the proof. A changed line there is to be read in the same way before it is accepted; tests/README.md
says which faults stay possible.

The ledgers are compared with the proofs, by the names in PM/Replay.lean and PM/Replay2.lean and by what the derived rules
of PM/Derived.lean refer to; *use* is defined in docs/FIDELITY.md. The citations that a proof leaves out are pinned here,
since a proof cannot show what PM cites. The pages must be those of data/vol1_items.json on every card, which has the
print's page where the ebook's page mark stands before the wrong proposition. Needs no Lean toolchain.
"""
import copy
import importlib.util
import json
import os
import re
import sys
import unittest
import unittest.mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

METADATA = ROOT / "scripts" / "prove2me" / "metadata.py"
PINS = ROOT / "tests" / "expected_prove2me_explanations.txt"
sys.path.insert(0, str(METADATA.parent))  # metadata.py imports export.py from its directory
spec = importlib.util.spec_from_file_location("metadata", METADATA)
metadata = importlib.util.module_from_spec(spec)
spec.loader.exec_module(metadata)

CARD = {"node_deps": [], "helpers": [], "macro_uses_expanded": [], "references_renamed": [], "source": "S", "lean": "L"}
CONSTRUCTORS = {"taut": "*1.2", "add": "*1.3", "perm": "*1.4", "assoc": "*1.5", "sum": "*1.6"}
# PM's names for one proposition and for several (Vol. I, "Alphabetical list of propositions referred to by names")
ONE = {"Abs": "2·01", "Add": "1·3", "Ass": "3·35", "Assoc": "1·5", "Comm": "2·04", "Comp": "3·43", "Exp": "3·3",
       "Fact": "3·45", "Id": "2·08", "Imp": "3·31", "Perm": "1·4", "Sum": "1·6", "Taut": "1·2"}
SEVERAL = {"Simp": ["2·02", "3·26", "3·27"], "Syll": ["2·05", "2·06", "3·33", "3·34"],
           "Transp": ["2·03", "2·15", "2·16", "2·17", "3·37", "4·1", "4·11"]}
# The citations that a proof leaves out: of the first ledger, then of the second.
OMITTED = {"*2.36": ["Syll"], "*2.85": ["2·83"], "*3.45": ["2·08"], "*4.51": ["4·5", "4·12"], "*4.54": ["4·5", "4·13"],
           "*4.55": ["4·54", "4·12"], "*4.63": ["4·62", "4·11"], "*4.67": ["4·66", "4·11", "4·54"],
           "*5.14": ["Simp", "Transp", "2·21"], "*5.62": ["4·7"],
           "*4.32": ["4·12"], "*5.36": ["4·38"], "*5.54": ["4·44"]}
TACIT_WORDS = {"Syll": "the links of a chain of implications are joined (Syll)",
               "*3.03": "two asserted propositions are joined into their product (✱3·03)",
               "≡ used as ⊃": "an equivalence is used as an implication",
               "≡ read right to left": "the two sides of an equivalence change places",
               "link of a printed ≡-chain": "one link of a chain of equivalences that PM prints as a proposition is taken alone",
               "≡-chain": "the links of a chain of equivalences are joined"}
# The propositions that the derived rules behind each tacit step may refer to.
TACIT_USES = {"Syll": {"*2.05", "*2.06"}, "*3.03": {"*3.2"}, "≡ used as ⊃": {"*3.26", "*3.27"},
              "link of a printed ≡-chain": {"*3.26", "*3.27"}, "≡ read right to left": {"*3.2", "*3.26", "*3.27"}, "≡-chain": {"*2.05", "*3.2", "*3.26", "*3.27"}}


def data(*name):
    return json.loads((ROOT / "data").joinpath(*name).read_text(encoding="utf-8"))


def ledger(name):
    return {x["id"]: x for x in data(name)}


def said(items, word="and"):
    return items[0] if len(items) == 1 else f"{', '.join(items[:-1])} {word} {items[-1]}"


def expected(row):
    """The paragraph on PM's citations, from a ledger row."""
    num = [c[1:].replace(".", "·") for c in row["cited_used"]]
    added = [f"✱{c[1:].replace('.', '·')}" for c in row.get("extra_used", row.get("extra"))]
    cites, direct, by_name, left = [], [], [], []
    for c in row["pm_cites"]:
        if c in SEVERAL:
            cites.append(f"{c} (the name of {said(['✱' + n for n in SEVERAL[c]])})")
            hit = ["✱" + n for n in num if n in SEVERAL[c]]
            by_name += [f"of those called {c}, {said(hit)}"] if hit else []
            left += [] if hit else [f"any of those called {c}"]
        else:
            n = ONE.get(c) or c[1:].replace(".", "·")
            cites.append(f"{c} (✱{n})" if c in ONE else f"✱{n}")
            (direct if n in num else left).append("✱" + n)
    left.sort(key=lambda x: x.startswith("any"))
    text = "**PM's citations and this derivation.** "
    text += (f"PM prints the hint [Syll . Perm . Sum] and says that the proof is exactly analogous to that of "
             f"✱{row['analogue'][1:].replace('.', '·')}, which cites " if "analogue" in row else "PM cites ") + said(cites) + ". "
    if num:
        text += "The derivation uses" + (" " + "; ".join([said(direct)] + by_name) if direct else ", " + "; ".join(by_name)) + ". "
        if left:
            text += f"It does not use {said(left, 'or')}, though PM cites {'it' if len(left) == 1 and left[0][0] == '✱' else 'them'}. "
        text += f"It also uses {said(added)}, which PM does not cite here. " if added else ""
    else:
        text += f"The derivation uses none of these. It uses {said(added)}, which PM does not cite here. "
    if "fidelity" not in row and "note" in row:
        text += row["note"] + " "
    if row.get("tacit"):
        text += "Steps that PM leaves tacit: " + "; ".join(TACIT_WORDS[t] for t in row["tacit"]) + ". "
    return text.rstrip()


def code_of(path):
    return re.sub(r"/-.*?-/|--[^\n]*", " ", (ROOT / path).read_text(encoding="utf-8"), flags=re.S)


def refers_to(body, rules):
    """The propositions that a proof refers to by name, and those that the derived rules it names refer to."""
    out = {"*" + n.replace("_", ".") for n in re.findall(r"\bt(\d+_\d+)\b", body)}
    out |= {CONSTRUCTORS[c] for c in re.findall(r"\bThm\.(taut|add|perm|assoc|sum)\b", body)}
    return out, set().union(*(rules[w] for w in set(re.findall(r"[A-Za-z]\w*", body)) if w in rules))


def derived_rules():
    """For each rule of PM/Derived.lean, Part 1: the propositions it refers to, itself or through an earlier rule."""
    out, part = {}, code_of("PM/Derived.lean").split("theorem pm2_73")[0]
    for m in re.finditer(r"^theorem (\w+) .*?:=\s*(.*?)(?=^theorem |\Z)", part, re.M | re.S):
        a, b = refers_to(m[2], out)
        out[m[1]] = a | b
    return out


def proofs(path, rules):
    return {"*" + m[1].replace("_", "."): refers_to(m[2], rules) for m in re.finditer(
        r"^theorem t(\d+_\d+)\b.*?:=(.*?)(?=^theorem |^end )", code_of(path), re.M | re.S)}


def printed(row):
    """The propositions that PM's citations stand for, each name for all that have it."""
    return {"*" + n.replace("·", ".") for c in row["pm_cites"] for n in SEVERAL.get(c, [ONE.get(c) or c[1:]])}


def ledger_faults(row, direct, through):
    """Where a ledger row and its proof disagree: used and not listed (a tacit step covers only what PM does not cite), listed
    and not used, listed as unused and used, listed as an addition though PM cites it, a tacit step that the proof has not."""
    used, added = direct | through, set(row.get("extra_used", row.get("extra")))
    listed, tacit = set(row["cited_used"]) | added, row.get("tacit", [])
    covered = set().union(*(TACIT_USES[t] for t in tacit)) - printed(row)
    faults = (used - listed - covered, listed - used, used & set(row["cited_unused"]), added & printed(row))
    return [sorted(x) for x in faults if x] + [t for t in tacit if not TACIT_USES[t] & used]


def own(text, pm):
    """What an explanation says of its proposition alone, on one line: the paragraphs that all have are taken out."""
    parts = text.split("\n\n")
    for same in (f"We prove PM {pm}:", "$$\np\n$$", "for all formulas $p$, as a theorem of PM's system ✱1.", "Source proof: S.",
                 "Here *uses* means *refers to*, directly or through a derived rule. An instance of a proposition that a derivation "
                 "writes out from other propositions is not counted. A ledger in the source repository records the comparison."):
        parts.remove(same)
    return f"{pm} " + " ¶ ".join(parts).replace("**PM's citations and this derivation.** ", "", 1)


def omitted(row):
    """The citations that a row says the proof leaves out, as PM prints them."""
    unused, out = {c[1:].replace(".", "·") for c in row["cited_unused"]}, []
    for c in row["pm_cites"]:
        mine = set(SEVERAL.get(c, [ONE.get(c) or c[1:].replace(".", "·")]))
        if mine & unused:
            out.append(c if c in SEVERAL else mine.pop())
    return out


class Explanations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.led1, cls.led2 = ledger("replay_ledger.json"), ledger("replay2_ledger.json")
        cls.names = metadata.numbers_of(data("naming", "pm_names.json")["names"])
        cls.rows = {pm: cls.led2.get(pm, r) for pm, r in cls.led1.items()}
        cls.rules = derived_rules()
        cls.proofs = {**proofs("PM/Replay.lean", cls.rules), **proofs("PM/Replay2.lean", cls.rules)}

    def paragraph(self, pm, row=None):
        """The generator's paragraph on PM's citations, for a proposition's row or for another row in its place."""
        row = row or self.rows[pm]
        leds = ({}, {pm: row}) if pm in self.led2 else ({pm: row}, {})
        text = metadata.explanation(pm, pm, {"latex": "p"}, "$p$", CARD, *leds, False, self.names)
        found = [p for p in text.split("\n\n") if p.startswith("**PM's citations")]
        self.assertEqual(len(found), 1)
        return found[0]

    def test_pms_names(self):
        """The names as written here are those of the data."""
        self.assertEqual({n: [i[1:].replace(".", "·") for i in ids] for n, ids in self.names.items()},
                         {**{k: [v] for k, v in ONE.items()}, **SEVERAL})

    def test_each_paragraph_is_the_ledgers(self):
        self.assertEqual(len(self.rows), 188)
        for pm, row in self.rows.items():
            with self.subTest(pm):
                self.assertEqual(self.paragraph(pm), expected(row))

    def explanation(self, pm, row=None):
        """The whole explanation, for a proposition's row or for another row in its place."""
        leds = [{**led, pm: row} if row and pm in led else led for led in (self.led1, self.led2)]
        return metadata.explanation(pm, pm, {"latex": "p"}, "$p$", CARD, *leds, False, self.names)

    def test_each_explanation_is_the_one_read(self):
        read = [x for x in PINS.read_text(encoding="utf-8").splitlines() if not x.startswith("#")]
        self.assertEqual([x.split(" ", 1)[0] for x in read], list(self.rows))
        for line in read:
            pm = line.split(" ", 1)[0]
            with self.subTest(pm):
                self.assertEqual(own(self.explanation(pm), pm), line)
        # the controls: a sentence outside the compared paragraph, and the numbers for the name Transp
        with unittest.mock.patch.dict(metadata.PROOF_NOTES, {"*4.63": "The derivation uses ✱4·11."}):
            self.assertNotIn(own(self.explanation("*4.63"), "*4.63"), read)
        row = {**self.rows["*2.45"], "pm_cites": ["*2.2", "*2.16", "*2.17"]}
        self.assertNotIn(own(self.explanation("*2.45", row), "*2.45"), read)

    def test_faults_that_passed_once_fail(self):
        """Another tacit step on ✱2·4; Syll called Simp on ✱2·36; a second sentence on ✱4·63 that uses ✱4·11."""
        row = {pm: copy.deepcopy(self.rows[pm]) for pm in ("*2.4", "*2.36", "*4.63")}
        row["*2.4"]["tacit"] = ["*3.03"]
        row["*2.36"]["pm_cites"] = ["Simp" if c == "Syll" else c for c in row["*2.36"]["pm_cites"]]
        for pm in ("*2.4", "*2.36"):
            with self.subTest(pm):
                self.assertNotEqual(self.paragraph(pm, row[pm]), expected(self.rows[pm]))
        second = self.paragraph("*4.63") + " The derivation uses ✱4·11."
        self.assertNotEqual(second, expected(self.rows["*4.63"]))
        for pm in ("*4.63", "*5.36", "*5.62"):   # an unused citation as a used one
            wrong = copy.deepcopy(self.rows[pm])
            wrong["cited_used"], wrong["cited_unused"] = wrong["cited_used"] + wrong["cited_unused"], []
            with self.subTest(pm, fault="unused as used"):
                self.assertNotEqual(self.paragraph(pm, wrong), expected(self.rows[pm]))

    def test_no_claim_that_the_proof_follows_pms(self):
        for pm in self.rows:
            text = self.explanation(pm)
            with self.subTest(pm):
                for claim in ("own demonstration", "replays", "exactly PM's citations", "Hilbert term", "vol1.jsonl"):
                    self.assertNotIn(claim, text)

    def test_the_ledgers_are_those_of_the_proofs(self):
        self.assertEqual(self.rules["syl"], {"*2.05"})
        self.assertEqual(self.rules["sylMid"], {"*2.05", "*2.06"})
        self.assertEqual(self.rules["iffTransh"], {"*2.05", "*3.2", "*3.26", "*3.27"})
        self.assertEqual(set(self.proofs), set(self.rows))
        self.assertEqual({pm for pm, r in self.led1.items() if "cited_used" in r}, set(self.led1) - set(self.led2))
        for pm, row in self.rows.items():
            with self.subTest(pm):
                self.assertEqual(ledger_faults(row, *self.proofs[pm]), [])

    def test_a_proposition_no_rule_refers_to_fails(self):
        """✱2·06 for ✱2·05 on ✱5·3, whose rules `syl` and `sylCons` refer to ✱2·05 only."""
        row = copy.deepcopy(self.rows["*5.3"])
        row["cited_used"] = ["*2.06" if c == "*2.05" else c for c in row["cited_used"]]
        self.assertTrue(ledger_faults(row, *self.proofs["*5.3"]))

    def test_other_faults_of_a_row_fail(self):
        """A tacit step that the proof has not; a citation as an addition; one used only through a derived rule, left out."""
        for pm, key, value in (("*2.4", "tacit", ["Syll", "*3.03"]), ("*2.85", "extra", self.rows["*2.85"]["extra"] + ["*1.3"]),
                               ("*3.44", "cited_used", [c for c in self.rows["*3.44"]["cited_used"] if c not in ("*2.05", "*2.06")])):
            with self.subTest(pm):
                self.assertTrue(ledger_faults({**self.rows[pm], key: value}, *self.proofs[pm]))

    def test_the_omitted_citations(self):
        self.assertEqual({pm: omitted(r) for pm, r in self.rows.items() if omitted(r)}, OMITTED)
        row = copy.deepcopy(self.rows["*4.32"])     # the control: an omission taken out of its row
        row["cited_unused"] = []
        self.assertNotEqual(omitted(row), OMITTED["*4.32"])

    def test_every_citation_is_used_or_unused(self):
        """What PM prints is in the two lists and nothing else is. Of a name that PM gives to several propositions, one that
        is used stands for the name; if none is, those that come before the proposition are all unused."""
        for pm, row in self.rows.items():
            used, unused = ([c[1:].replace(".", "·") for c in row[k]] for k in ("cited_used", "cited_unused"))
            seen = set()
            with self.subTest(pm):
                self.assertFalse(set(used) & set(unused))
                for c in row["pm_cites"]:
                    mine = set(SEVERAL.get(c, [ONE.get(c) or c[1:].replace(".", "·")]))
                    seen |= mine
                    self.assertTrue(mine & set(used + unused), c)
                    if c in SEVERAL and mine & set(used):
                        self.assertFalse(mine & set(unused) - {n[1:].replace(".", "·") for n in row["pm_cites"]}, c)
                    elif c in SEVERAL:
                        self.assertEqual(mine & set(unused), {n for n in mine if n.split("·") < pm[1:].split(".")}, c)
                self.assertEqual(set(used + unused) - seen, set())

    def test_pages_are_those_of_the_list_of_items(self):
        """On every card of an export, made here without Lean: the formulas are stand-ins."""
        pages = {x["id"]: x["page"] for x in data("vol1_items.json")}
        entries = [e for e in data("export_names.json") if e.get("pm") and re.match(r"\*[1-5]\.", e["pm"]) and not e.get("meta")]
        nodes = [{**CARD, "theorem_name": e["export"], "lean": "L", "source": "https://x/blob/c/PM/X.lean#L1",
                  "kind": "constructor" if e["pm"].startswith("*1.") else "theorem"} for e in entries]
        forms = {f"PM.s{e['pm'][1:].replace('.', '_')}": {"latex": "p", "text": "p", "binders": ["p"]} for e in entries}
        cards = metadata.card_metadata(str(ROOT), {"commit": "c" * 40, "nodes": nodes}, forms, metadata.load_config())
        self.assertEqual(len(cards), 193)
        for card in cards.values():
            pm, page = card["pm"], pages[card["pm"]]
            with self.subTest(pm):
                self.assertEqual(card["page"], page)
                self.assertIn(f"Part I, Section A, p. {page}.", card["natural_language_statement"])
                self.assertIn(f"✱{pm[1:].replace('.', '·')}, p. {page};", card["source"])


if __name__ == "__main__":
    unittest.main()

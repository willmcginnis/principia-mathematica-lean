"""A ledger row does not say "*N.M is not used" when a helper of the proof has the lines of ✱N·M.

A review of ✱74 to ✱97 found 47 places where a row said so flatly, though the proof goes through a lemma that is the
cited proposition in another form, as under a hypothesis. Other rows of the same ledgers say "The lines of *N.M are in
H". `LINES` names the lemmas of that sort and their propositions. The test follows each proof through its lemmas in the
source, stopping at the numbered propositions, and asks for the second wording where it meets one of them.

It knows only the lemmas of `LINES`, and reads names and not terms: a lemma used by dot notation alone (`h.at`) is not
seen. `cited_unused` may still have the proposition, since the numbered theorem itself is not used.
"""
import glob
import json
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import DATA, ROOT

FIRST = 74
LINES = """
    qancDistinct=91.541 qancDom=90.14 qancField=90.14 qancFirst=90.311 qancId=90.15 qancImageSub=90.21
    qancInd=90.112 qancLast=90.31 qancLeft=90.1,90.13 qancLimField=90.41 qancMake=90.1 qancMakeBack=90.11
    qancPotidSum=91.513,91.55 qancRight=90.13 qancRpo=91.54 qancSelf=90.12 qancStep=90.151,90.16
    qancStepBack=90.172 qancTake=90.1 qancTakeBack=90.11 qancTrans=90.17 qapart=24.39 qbackMake=37.17,37.171
    qbackTake=37.17,37.171 qcdomHas=33.14 qconvTwice=31.33 qdiffAt=51.222 qdomHas=33.14 qdomIsField=33.181
    qdomLimIdent=50.52 qequiCdom=37.322 qequiDom=37.321 qequiPart=95.45 qequiPartnerL=95.222 qequiStep=95.132
    qfieldAll=43.3,43.311 qfieldCdomEq=33.182 qfieldDomEq=33.181 qfieldLeft=33.17 qfieldMono=33.265
    qfieldRight=33.17 qherCompl=90.101 qherFun=37.61 qherMake=37.171 qherTake=37.171 qidentSides=50.5,50.52
    qimgIdSum=91.543 qimgSplit=90.33,90.331 qimgSum=37.221 qinDomEps=37.23 qlimAll=35.66 qlimAllDom=35.63
    qlimAtField=50.64,50.65 qlimField=50.64,50.65 qmanyAny=71.171 qmapInterL=22.481
    qmemFam=97.1 qmemRelata=32.181 qmultIn=88.2 qmultOut=88.2 qoneExists=71.163
    qpotIn=91.12 qpotOut=91.12 qpotSelfUnder=91.351 qpotidCases=91.23 qpotidField=91.27 qpotidIn=91.14
    qpotidOut=91.14 qpotidSub=91.17 qprodCdomIn=34.36,34.38 qprodDomIn=34.36,34.38 qprodSumL=34.26
    qprodSumR=34.25 qprodTurn=34.2 qprodTurnL=34.2 qrefCommute=91.33 qrefSplit=91.22,91.221
    qreferentsProd=37.3,37.302 qrelCl=60.2 qrelProdL=43.1,43.11 qrelProdR=43.101 qrpoFirst=91.52 qrpoIn=41.13
    qrpoLast=91.52 qselectingGraph=71.17 qselsLeft=82.41 qselsLeftReturn=82.41 qselsMake=80.14 qselsMany=81.1
    qselsSame=80.23 qselsSum=80.5 qselsViaMem=80.14 qsplitSub=22.621 qstCommute=34.27,91.301 qstInd=91.17,91.171
    qsumDiff=22.9 qsumDiffNull=53.18 qsym35_102=36.13 qsymMem=20.3 qtsCommute=34.27,91.3 qtsConv=91.521
    qtsIdSubAnc=91.55 qtsImageId=91.262 qtsInd=91.13,91.15,91.17,91.171 qunitHas=51.16 qweak=3.41
"""
DECLARATION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected )?(theorem|def|abbrev|structure|inductive|"
                         r"instance|end|namespace|section|open|variable|scoped|include|macro|syntax|notation)\b *([\w.']*)", re.M)
NUMBERED = re.compile(r"q\d+_\d+")
CLAIM = re.compile(r"((?:\*\d+\.\d+(?:, | and )?)+) (?:is|are) not used\.")


def lines_of():
    table = {}
    for item in LINES.split():
        helper, numbers = item.split("=")
        for number in numbers.split(","):
            table.setdefault(number, []).append(helper)
    return table


def proofs():
    """The text of each theorem of PM/, statement and proof, without comments."""
    out = {}
    for path in glob.glob(os.path.join(ROOT, "PM", "*.lean")):
        with open(path, encoding="utf-8") as f:
            text = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", f.read(), flags=re.S))
        found = list(DECLARATION.finditer(text))
        for one, following in zip(found, found[1:] + [None]):
            if one[1] == "theorem":
                out[one[2]] = text[one.end():following.start() if following else len(text)]
    return out


def helpers(name, text, cache):
    """The lemmas that the proof of `name` goes through, up to the numbered propositions."""
    seen, todo = set(), [name]
    while todo:
        one = todo.pop()
        if one in seen:
            continue
        seen.add(one)
        if one != name and NUMBERED.fullmatch(one):
            continue
        if one not in cache:
            cache[one] = {w for w in re.findall(r"[A-Za-z_][\w']*", text[one]) if w in text}
        todo.extend(cache[one])
    return seen


class LinesInHelpers(unittest.TestCase):
    def setUp(self):
        self.text, self.table, self.cache = proofs(), lines_of(), {}

    def test_table(self):
        self.assertEqual([], sorted({h for hs in self.table.values() for h in hs} - set(self.text)))

    def test_rows(self):
        bad, rows, said = [], 0, 0
        for path in glob.glob(os.path.join(DATA, "star*_ledger.json")):
            chapter = re.search(r"star(\d+)_ledger", path)
            if not chapter or int(chapter[1]) < FIRST:
                continue
            with open(path, encoding="utf-8") as f:
                ledger = json.load(f)
            for row in ledger:
                rows += 1
                name = "q" + row["id"][1:].replace(".", "_")
                used = helpers(name, self.text, self.cache)
                said += "The lines of *" in row["reason"]
                for claim in CLAIM.finditer(row["reason"]):
                    for number in re.findall(r"\*(\d+\.\d+)", claim[1]):
                        through = [h for h in self.table.get(number, []) if h in used]
                        if through:
                            bad.append(f"{row['id']}: *{number} is said to be not used; see {', '.join(through)}")
        self.assertEqual([], bad)
        self.assertGreater(rows, 800)
        self.assertGreater(said, 100)  # so that the test is known to meet such rows


if __name__ == "__main__":
    unittest.main()

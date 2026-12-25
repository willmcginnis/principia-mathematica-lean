"""The descriptions of helper lemmas in the ledgers from ✱38 on: one for each lemma, with everything the lemma asks for.

A row's `reason` ends with a list "Among the helpers, ...: name: description [propositions]; name: ...". Three reviews
found descriptions that said more than the lemmas prove, and each time they were mended from a list made by hand. So the
test reads each lemma's signature, with the hypotheses that `variable` and `include` bring into it, and asks that

- every lemma named in a list be found, and have the same description in every ledger;
- the description have the standard phrase for each condition of the signature (`CONDITIONS`; data/README.md explains the
  phrases). A description by a numbered proposition ("*24.14's analogue") is asked for them too;
- a hypothesis of any other form belong to a lemma of `READ`, whose descriptions were compared with it by a reader.

It does not judge whether a phrase is said of the right letter, or whether the rest of a description is right.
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
GIVEN = r"(?:symGiven|red p\w* el\w*)\b"
APPARENT = r"\bArg\.app\b|\(p[A-Z]? \w+\)|\bPairExt\b"


def descriptions(reason):
    """(name, description) for each helper in the list of a row's reason."""
    listed = re.search(r"Among the helpers,[^:]*: (.*)", reason, re.S)
    if not listed:
        return
    for item in re.split(rf"; (?={NAME}: )", listed[1].split(" Steps carried under")[0]):
        name, text = item.split(": ", 1)
        yield name, re.sub(r"(?: \[\*[^\]]*\])?\.?$", "", text)


def split_signature(text):
    """(explicit hypotheses and letters, statement): the contents of the round brackets before the colon, and the rest."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(text):
        if c in "([{":
            depth += 1
            start = i if depth == 1 else start
        elif c in ")]}":
            depth -= 1
            if depth == 0 and c == ")":
                out.append(" ".join(text[start + 1:i].split()))
        elif c == ":" and depth == 0:
            return out, " ".join(text[i + 1:].split())
    return out, ""


def signature_end(text):
    """Where the signature ends: at `:=`, or at the first line of a definition by cases, outside brackets."""
    depth = 0
    for i, c in enumerate(text):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and (text.startswith(":=", i) and not re.search(r"\blet \w+ $", text[:i]) or text.startswith("\n  | ", i)):
            return i
    return len(text)


def signatures(text):
    """{full name: (hypotheses, statement)} for the theorems, definitions and instances of a Lean file."""
    text = re.sub(r"/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m[0]), text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    out, scopes = {}, [("", {}, [])]  # of each open scope: the prefix of names, its `variable`s by name, those included
    once = []
    for m in re.finditer(r"^(namespace|section|mutual|end|variable|include|omit|(?:@\[[^\]]*\]\s*)?(?:theorem|def|instance))\b"
                         r"[ \t]*([^\n]*)", text, re.M):
        word, rest = m[1], m[2].strip()
        prefix, variables, included = scopes[-1]
        if word in ("namespace", "section", "mutual"):
            scopes.append((prefix + rest + "." if word == "namespace" else prefix, dict(variables), list(included)))
        elif word == "end":
            if len(scopes) > 1:
                scopes.pop()
        elif word == "variable":
            block = re.match(r"(?:[^\n]+)(?:\n[ \t]+[^\n]*)*", text[m.start(2):])[0]
            for h in split_signature(block + " :")[0]:
                if " : " in h:
                    variables.update({name: h for name in h.split(" : ", 1)[0].split()})
        elif word in ("include", "omit"):
            names = rest.removesuffix(" in").split()
            if rest.endswith(" in"):
                once += names if word == "include" else ["-" + n for n in names]
            elif word == "include":
                included += names
            else:
                included[:] = [n for n in included if n not in names]
        else:
            here = text[m.start(2):]
            name = re.match(r"[\w.]+", here)
            if name:
                sig = here[name.end():]
                sig = sig[:signature_end(sig)]
                hyps, statement = split_signature(sig)
                used = [n for n in included if "-" + n not in once] + [n for n in once if n[0] != "-"]
                used += [n for n in variables if n not in used and re.search(rf"\b{re.escape(n)}\b", sig)]
                before = list(dict.fromkeys(variables[n] for n in used if n in variables))
                out[re.sub(r"^PM\.(?:QF\.)?", "", prefix + name[0])] = (before + hyps, statement)
            once = []
    return out


def asserted(hypothesis):
    """B, where the hypothesis asserts B, or B under a condition A."""
    m = re.search(r": (?:∀ [^,]*, )?QThm S \((.*)\)$", hypothesis)
    if not m:
        return ""
    body = m[1]
    if (cond := re.match(r"(?:QF\.)?imp ", body)):
        i, depth = cond.end(), 0
        while i < len(body) and (depth or body[i] != " "):
            depth += (body[i] in "([{") - (body[i] in ")]}")
            i += 1
        body = body[i + 1:]
        body = body[1:-1] if body.startswith("(") and body.endswith(")") else body
    return body


def letters_given(hyps):
    """How many letters the hypotheses ask a predicative function for."""
    return sum(len(re.findall(GIVEN, b)) for h in hyps if re.match(rf"(?:QF\.and |\()*{GIVEN}", b := asserted(h)))


def agreement(h):
    """Does h assert, for all values of apparent variables, an equivalence, or an identity of the values of two functions?"""
    b = asserted(h)
    return bool(re.search(r": ∀ ", h) and re.search(APPARENT, h) and
                (re.match(r"(?:QF\.)?iff ", b) or re.match(r"[A-Z] .*=ₖ", b)))


def hypothesis(pattern):
    return lambda hyps, _: any(re.search(pattern, h) for h in hyps)


# (what the signature asks, the test for it, the standard phrase as a pattern)
CONDITIONS = [
    ("a predicative function gives a letter", lambda hyps, _: letters_given(hyps) == 1, "predicative functions? gives?"),
    ("predicative functions give letters", lambda hyps, _: letters_given(hyps) > 1,
     "predicative functions give|(?:predicative function gives?.*){2}"),
    ("a letter is given, in a hypothesis of another form", hypothesis(GIVEN), "predicative function"),
    ("an expression is extensional", hypothesis(r"\b(?:Kind\.)?Ext\b"), "extensional"),
    ("a function preserves identity", hypothesis(r"\bKMap\b|\bKFun\b"), "preserves? identity"),
    ("a predicative function gives each value of a function", hypothesis(r"\bKFun\b"), "value.*predicative function gives"),
    ("a relation belongs to a function", hypothesis(r"\bKRel\b"), "belongs?"),
    ("a description has a known term", hypothesis(r"\bKIs\b"), "known terms?"),
    ("a sign has the condition of ✱38", hypothesis(r"\bDouble S\b"), "condition on ♀"),
    ("a description exists", hypothesis(r": .*(?:\bsymE\b|E‼|\bsymImgE\b|\bexists1\b)"), "E!"),
    ("a letter is a value of an apparent variable",
     lambda hyps, statement: "Arg.app" in statement or hypothesis(APPARENT)(hyps, ""), "values? of the apparent variables?"),
    ("two expressions or functions agree at such values", lambda hyps, _: any(map(agreement, hyps)), "agree"),
    ("the theorem takes a variable that its statement does not show",
     lambda hyps, statement: any((m := re.match(r"(\w+) : V [\w.(]", h)) and not re.search(rf"\b{m[1]}\b", " ".join(
         [statement, *(g for g in hyps if g is not h)])) for h in hyps), "given variables?"),
]
# lemmas with a hypothesis that no condition covers. Their descriptions were compared with it by a reader
READ = set("""
    KIs.eq KIs.eqL KIs.eqR KIs.out KIs.outL KRel.partDown KRel.partJoin KRel.partJoinIn KRel.partNone KRel.partOnly
    KRel.partSelf Kind.IsKind.descPut Kind.qimpAll Kind.qimpAndIffCongr Kind.qimpEx qabsurd qacrossAt qallPowBase
    qallPowId qallPowLift qallPowTake qancCdomTest qancCover qancDistinct qancDomTest qancInd qancIndBack qancLeft
    qancPowerOut qancRight qancSelf qancStep qancStepBack qancTake qancTakeBack qancTrans qancestralGiven qandCongrL
    qandCongrR qandIffCongr qandMono qapart qapartLess qapartSame qapartSub qbackAt qbackCompl qbackFn qbackLim
    qbackProdAt qbackProdImage qbegSim qbothOfCdom qbothOfDom qcaseIn qcases qcdomHas qcdomOver qcdomPut qchainAbove
    qchainApart qchainBack qchainCover qchainDom qchainLeast qchainNone qchainPut qchainRest qchainSim qchainSmaller
    qchainTurn qchainWhole qclash qcommuteLimit qcommuteRpo qcomp qconvIn qconvOne qconvOut qconvSplit qcorrImgL
    qcorrImgR qcorrIn qcorrL qcorrOne qcorrSubL qcorrTurn qcoupleExcl qcoupleMono qded qdescHas qdescHasOut
    qdiffOther qdisjointOf qdomHas qdomOver qdomOverAny qdomPut qdomsIn qdomsOut qdomsSim qdomsUnionIn qepsOne
    qeqTake qeqTransUnder qequiApply qequiBack qequiCdoms qequiCorrCdom qequiCorrDom qequiDoms qequiFactor
    qequiFactors qequiGenSim qequiInd qequiLess qequiLessAt qequiNotR qequiPart qequiSameCdom qequiSameDom
    qequiSameL qequiSameR qequiSim qequiStep qequiSumOne qequiSwap qequiTwice qexDivers qexclMany
    qexclNonemptyReferents qexclOut qexclReferents qexclSame qfactorBegLeft qfactorBegRight qfactorCdomSub
    qfactorGeneration qfactorLeft qfactorMissLeft qfactorMissRight qfactorRight qfactorTurn qfamAll qfamBeg
    qfamEndValue qfamFullDom qfamGenClosed qfamGenImg qfamImgSub qfamLoopAt qfamLoopPass qfamNonemptyRecip
    qfamOfMember qfamRecip qfamSame qfamSingle qfamStepDom qfamStepSel qfieldCdomEq qfieldDomEq qfieldLeft
    qfieldMono qfieldRight qforwardImage qfourCases qgenAnc qgenImage qgenIn qgenIsDom qgenIsField qhalf qhalfR
    qherCompl qherTake qiffIn qiffNeg qiffUnder qimgBeyond qimgCorr qimgCorrIn qimgIdSum qimgIn qimgMono qimgNullOff
    qimgReturn qimgReturnSub qimgSplit qimgSubCdom qimgSubDom qimpIffCongr qimpIffTrans qimpIffTransL qimpIffTransR
    qimpImpTrans qimpMpH qinterAll qinvUnit qjoinCancel qjoinL qjoinOut qjoinR qjoinedIn qjunctionAhead
    qjunctionAncSplit qjunctionBefore qjunctionBoth qjunctionEnter qjunctionLoop qjunctionNext qjunctionPair
    qjunctionPrev qjunctionSingle qjunctionVia qlaterCdom qlessBack qlessIn qlessNot qlessSum qlimAll qlimAllDom
    qlimAtField qlimCdom qlimCorr qlimCorrDom qlimL qlimOneOne qlimOneOneDom qlimOther qlimR qlimShort qlimSim
    qlimSimDom qloopAt qloopPowers qmanyOut qmeetIn qmeetL qmeetPart qmeetR qminApart qminNext qminPower qmpIff
    qmprIff qmultGraph qmultIn qmultOut qnamedGiven qnegUnder qnullPut qoneBoth qoneClsSub qoneClsSubR qoneGives
    qoneGivesR qoneL qoneOut qoneR qonlyFirst qorCongr qorIffCongr qorOut qparCorr qparLeft qparRight qpartAt
    qpartsMem qpartsOut qpostCases qpostCompare qpostNoCycle qpostRestrict qpostRestrictedField qpostSides
    qpostTrans qpotFactor qpotIn qpotLeftImage qpotLift qpotOut qpotToId qpotidBothSub qpotidField qpotidOut
    qpotidRightId qpotidSub qpowerRange qprodIn qprodLimitEq qprodManyLim qprodMono qprodOneLim qprodOut qprodPutL
    qprodPutR qprodReturn qprodReturnAll qprodSubCdom qput qrJoinL qrJoinOut qrJoinR qrMeetL qrSubL qrSubR qrSubTake
    qrSubTrans qrefCommute qrefPower qrefSplit qrefute qrelProductImage qrlSubsets qrpoIn qsameImg qsameImgIff
    qsameSides qsameSub qselRelAt qselectingGraph qselsAdd qselsApart qselsArg qselsArgSub qselsAtDom qselsBack
    qselsBackR qselsByRefs qselsCdom qselsDomEq qselsDomainsOfImage qselsDrop qselsFactor qselsFactors qselsFromDom
    qselsGivenCls qselsGivenRel qselsHalf qselsImgIn qselsIsLim qselsIsPair qselsLeft qselsLeftReturn qselsLess
    qselsLessValue qselsLim qselsLimit qselsMake qselsMany qselsMeetOne qselsMid qselsMinus qselsMove qselsOfCls
    qselsOnUnits qselsOne qselsOver qselsPair qselsPart qselsProd qselsProdDom qselsProdImage qselsRest
    qselsReturnFull qselsSame qselsSplit qselsSub qselsSum qselsSumOf qselsSumsApart qselsSwap qselsThrough
    qselsTurn qselsTwoHas qselsTwoIs qselsTwoOut qselsUnitOut qselsValue qselsValueIs qselsVia qselsViaIn
    qselsViaMem qselsViaOut qselsWhole qsidedJoin qsidedLinks qsimOf qstCommute qstInd qsubBothPut qsubFieldClass
    qsubMeet qsubNamed qsubOfEq qsubTake qsubTrans qsumCorr qsumDomsAll qsumDomsOut qsumLess qsumSelCdom qsumSelOut
    qsym24_411 qsym24_48 qsym33_18 qsymEqSymm qsymEqTrans qthreeOfFour qtsCommute qtsConv qtsCriterion qtsFactor
    qtsIdSubAnc qtsImageId qtsInd qturnUnder qturnedBeg qturnedGen qtypeOf qunderBoth qunionAll qvaluesPass qweak
""".split())


def left_out(signature, text):
    """The conditions of a lemma whose standard phrase its description does not have."""
    return [what for what, asks, phrase in CONDITIONS if asks(*signature) and not re.search(phrase, text)]


def not_covered(signature):
    """The hypotheses that no condition covers."""
    hyps, statement = signature
    return [h for h in hyps if re.search(r": .*\bQThm S\b|→ .*QThm", h) and
            not any(asks([h], "") for _, asks, _ in CONDITIONS)]


class LedgerHelperDescriptions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.found = collections.defaultdict(lambda: collections.defaultdict(list))
        for f in DATA.glob("star*_ledger.json"):
            chapter = f.name[len("star"):-len("_ledger.json")]
            if chapter.isdigit() and int(chapter) >= FIRST:
                for r in json.loads(f.read_text(encoding="utf-8")):
                    for name, text in descriptions(r["reason"]):
                        cls.found[name][text].append(r["id"])
        cls.signatures = {}
        for p in sorted((ROOT / "PM").glob("*.lean")):
            cls.signatures.update(signatures(p.read_text(encoding="utf-8")))

    def test_every_lemma_is_found(self):
        self.assertGreater(len(self.found), 500)  # the lists were read
        self.assertEqual(sorted(set(self.found) - set(self.signatures)), [])

    def test_one_description_for_each_lemma(self):
        for name, texts in sorted(self.found.items()):
            with self.subTest(name):
                self.assertEqual(len(texts), 1, dict(texts))

    def test_no_condition_is_left_out(self):
        for name in sorted(set(self.found) & set(self.signatures)):
            for text, rows in self.found[name].items():
                with self.subTest(name, rows=rows):
                    self.assertEqual(left_out(self.signatures[name], text), [], text)

    def test_other_hypotheses_were_read(self):
        other = {n for n in set(self.found) & set(self.signatures) if not_covered(self.signatures[n])}
        self.assertEqual(sorted(other), sorted(READ))

    def test_a_planted_fault_is_reported(self):
        """What the reviews found, each in a signature of the form in which it occurred."""
        def left(signature, text, before=""):
            return left_out(signatures(f"namespace PM\n{before}theorem t {signature} := h\nend PM\n")["t"], text)
        old, new = "the known term is put for the description", " in an extensional proposition"
        ext = "(h : KIs S Φ X) {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) :\n    QThm S (iff p q)"
        self.assertEqual((left(ext, old), left(ext, old + new)), (["an expression is extensional"], []))
        given = "(h : KRel S R F) {Y : Sym V l} (hY : QThm S (symGiven Y)) : KIs S (R ʻₖ Y) (F Y)"
        self.assertEqual(left(given, "R'y is Fy when R belongs to F"),
                         ["a predicative function gives a letter", "a letter is given, in a hypothesis of another form"])
        two = "(hX : QThm S (imp H (symGiven X))) (hY : QThm S (imp H (symGiven Y))) : QThm S (imp H p)"
        self.assertEqual(left(two, "*22.41's analogue, when a predicative function gives alpha"),
                         ["predicative functions give letters"])
        self.assertEqual(left(two, "*22.41's analogue, when predicative functions give alpha and β"), [])
        # "given" is wider than the values of an apparent variable, in a hypothesis and in the statement
        value = "a letter is a value of an apparent variable"
        for s in ("(h : ∀ φ, QThm S (imp A (G (Arg.app k φ)))) : QThm S (imp A (G X))",
                  "(φ : V k.ty) : QThm S (iff (Arg.app k φ ∈ₖ α) p)", "(φ : V k.ty) : let x := Arg.app k φ\n    QThm S (G x)"):
            self.assertEqual(left(s, "for every x that a predicative function gives"), [value], s)
            self.assertEqual(left(s, "for every value of the apparent variable x"), [], s)
        # the agreement of two functions
        agree = "(e : ∀ θ, QThm S (F (Arg.app l θ) =ₖ G (Arg.app l θ))) : QThm S (R =ₖ T)"
        self.assertEqual(left(agree, "for values of the apparent variable y"), ["two expressions or functions agree at such values"])
        self.assertEqual(left(agree, "if F and G agree at every value of the apparent variable y"), [])
        # a hypothesis that `variable` and `include` bring in, or a mention of its name, and not after `end`
        before = "section\nvariable (h : KRel S A F)\n    (hx : QThm S (symGiven x))\ninclude h\n"
        self.assertEqual(left(": QThm S p", "PM's lines", before), ["a relation belongs to a function"])
        self.assertEqual(left(": QThm S p", "PM's lines", before + "end\n"), [])
        self.assertEqual(left(": QThm S p", "PM's lines", before + "omit h in\n"), [])
        self.assertEqual(left("(y : V a) : QThm S p", "*24.1's analogue"),
                         ["the theorem takes a variable that its statement does not show"])
        self.assertEqual(left("(y : V a) : QThm S (φ y)", "*24.1's analogue"), [])
        self.assertEqual(not_covered((["h : QThm S (imp H A)", "hx : QThm S (symGiven x)"], "")), ["h : QThm S (imp H A)"])

    def test_the_lists_are_read(self):
        reason = "*1.1 is used. Among the helpers, with the propositions each brings: KRel.is: for F: a value " + \
            "[*2.27, *3.3]; qput: put under Hp. Steps carried under an apparent variable are glue."
        self.assertEqual(list(descriptions(reason)), [("KRel.is", "for F: a value"), ("qput", "put under Hp")])

    def test_the_phrases_are_explained(self):
        """data/README.md has each standard phrase."""
        page = " ".join((DATA / "README.md").read_text(encoding="utf-8").split())
        for what, _, phrase in CONDITIONS:
            with self.subTest(what):
                self.assertTrue(re.search(phrase, page), f"data/README.md does not have {phrase!r}")


if __name__ == "__main__":
    unittest.main()

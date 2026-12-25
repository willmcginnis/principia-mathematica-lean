#!/usr/bin/env python3
"""pm_ramified.py: writes metamath/pm-ramified.mm, a Metamath export of PM ✱9–✱13·101 with the axiom of
reducibility (✱12·1, ✱12·11) under ✱10's alternative method, with propositions of ✱13, ✱14 and ✱20 added, and its checks.

The file is built under these design choices, which are not yet decided: the export is written from the Lean
proof terms (as pm.mm's is), but for Part 7; types are fixed (one typecode per type used: individuals `ind`, predicative
functions of one and of two individuals `p1`, `p2`; any other function is schematic and has no stated
order); a real function variable is a term applied to variables
(`( ph y )` is Lean's `φ y`), and putting a variable into a function is beta, stated as pm.mm's judgment
`[ A =Df B ]` widened by rules for abstraction and application (a judgment, never an equality); ✱4·71 and
✱5·61, which pm.mm lacks, are added to this file only, with the theorems of ✱4 their proofs cite. Part 1 is
pm.mm (its base and its 193 theorems) with four wff variables renamed, then the added theorems (ADDED_ROOTS
and what they cite, written by pm_mm.py's own exporter, its checks included, from the Lean proof terms). If
pm.mm comes to hold them, nothing is added and the file follows by regeneration. Part 2 is the syntax of the
new sorts, Part 3 PM's primitive propositions and definitions of ✱10–✱13·01, Part 4 the judgment rules
(scaffolding, not PM's), Part 5 nine judgment lemmas derived from them, Part 6 the theorems of ✱9–✱13·101: every theorem scripts/pm_mm/ExportRamified.lean reads (the
119 roots of data/pm_mm_ramified_roots.txt at individuals and what their proofs cite, at the types cited),
each written from its Lean proof term by scripts/pm_mm/ramified_writer.py, except those NOT_EXPORTED lists
with the reason (none today; the build fails if the writer fails on another, or writes one of them). Part 7 is
written by scripts/pm_mm/ramified_star13_20.py: definitions of ✱14 and ✱20, and propositions of ✱13, ✱14 and ✱20 whose
proofs are not from Lean.

    python3 scripts/pm_mm/pm_ramified.py             write metamath/pm-ramified.mm (after the checks)
    python3 scripts/pm_mm/pm_ramified.py --check     exit 1 unless the file is what this script writes,
                                                     byte for byte, and passes every check below
    python3 scripts/pm_mm/pm_ramified.py check-file F [--lean-json J]
                                                     the checks below on the database F (not that it is
                                                     up to date); J: Lean's output, from `lean-json`
    python3 scripts/pm_mm/pm_ramified.py lean-json --out J   run the Lean side once and keep its output
                                                     (the statements, and the trees of the proofs)
    python3 scripts/pm_mm/pm_ramified.py plant KIND --out F  a copy with one planted fault (PLANTS) or a
                                                     control, for tests/test_pm_ramified.py

The checks (`problems`), each a reason to exit 1:
  1. Part 1 is metamath/pm.mm from its first section on, token for token outside comments, with exactly the
     wff variables x, y, z, ph renamed x0, y0, z0, ph0 (RENAME): the individual variables of ✱9–✱13 are
     x, y, z, and checkmm refuses one token declared with two typecodes; pm.mm itself is unchanged.
  2. Every statement from PM (an `ax-` or `df-` label), but the five definitions of Part 7 (which ramified_sound.py has
     Lean prove by unfolding), is, token for token, the statement Lean prints for the
     declaration it names (scripts/pm_mm/RamifiedBase.lean, run under `lake env lean`): its hypotheses in
     order, its conclusion, the typecode of every variable in them, and its `$d` pairs among them, which
     Lean derives from its binders. The labels Lean prints and the file's `ax-` and `df-` labels but those
     five are the same set, and every constructor of PM.QThm is printed or left out by name (comprehension, LEFT_OUT).
     Only ✱12·1 and ✱12·11 carry the system flag of reducibility.
  3. Every `$a` is in exactly one list: syntax (SYNTAX), from PM (the labels Lean prints) or scaffolding
     (SCAFFOLD); every `$p` is a pm.mm theorem or a lemma of Part 5 (DERIVED); every `$f` is a known
     typecode and a variable whose token has its sort's suffix (SUFFIX). Every syntax statement is the one
     data/pm_mm_ramified_syntax.txt lists by hand, apart from this script: the sort it builds, its signs and
     variables, their sorts, with no hypothesis and no `$d`.
  4. No syntax axiom builds a term of an atomic sort (`ind`, `p1`, `p2`): only variables are of those sorts,
     so no formula or function term can stand where a quantifier over predicative functions expects one (one
     such axiom would make ✱10·1 at `p1` comprehension).
  5. Every scaffolding statement is a judgment `[ A =Df B ]`, with judgments as its hypotheses, except
     `cv-mp` (from |- A and [ A =Df B ], |- B): no scaffolding asserts a formula.
  6. The sign of identity `=` occurs in no assumption but `wident`, which builds x = y, `df-ident` (✱13·01), and the
     definitions `df-desc` and `df-descex` of Part 7 (✱14·01, ✱14·02), which PM states with it. Theorems may state it.
  7. Every theorem of Part 6, and every one added to Part 1, is, token for token, the statement Lean prints
     for the declaration and types its label names (RamifiedBase.lean with PM_MM_RAMIFIED_THMS): its hypotheses, conclusion, the typecode of
     every variable, and exactly the `$d` pairs among them that Lean's binders give (a `$d` dropped from a
     theorem whose proof does not need it passes every verifier; this check catches it). Its axiom trace
     (the `$a` its proof rests on, through every theorem it cites) contains ✱12·1 or ✱12·11 exactly when
     Lean's statement needs `[Reducibility S]`: ✱12·1, ✱12·11 and ✱13·101, and no theorem of ✱9–✱11.
  8. No proof puts a judgment in for a formula variable, which Metamath allows since a judgment is a wff: no
     proof uses `wdf`, the only statement that builds one.
  9. The proof of every theorem of Part 6, with its judgment steps left out, applies the rules, theorems and
     hypotheses that its Lean proof term applies, each to the proofs of the same premises (`citation_problems`:
     the emitted proof is decoded and compared with the reader's tree). One addition is allowed: a hypothesis
     ∀ y, … may be generalized over its variables (✱10·11) and instantiated at others (✱10·1, with ✱1·1). A
     verifier accepts any valid proof, so it does not see a proof that cites something else.
 10. Part 7 has the theorems of scripts/pm_mm/ramified_star13_20.py, each with the statement written there and, for a
     numbered proposition, the `$d` its binders give. Its five definitions and its statements are compared with Lean's
     by scripts/pm_mm/ramified_sound.py, and its proofs with nothing: there is no Lean proof behind them.

None of these checks asks whether a judgment rule is true: `--check` accepts a file whose PART4 states a false
one, provided this script writes it. scripts/pm_mm/ramified_sound.py, which has Lean prove each `$a |-`, the
scaffolding included, and scripts/pm_mm/ramified_models.py, whose finite structures show what the file does
not prove without ✱12·1 or ✱12·11 (docs/PM_RAMIFIED.md says how far that goes), do. `plant
without-reducibility` is the file cut down to what rests on neither.

A verifier that accepts the file shows that the lemmas of Part 5, pm.mm's theorems and the theorems of Part 6
follow from its `$a`; tests/test_pm_ramified.py runs the three verifiers CI pins on it and on planted copies.
Building the file runs Lean five times: `lake build PM.Star13`, the reader, the statement printer, and, for the
theorems added to Part 1, pm_mm.py's exporter and its statement check.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from mmkit import (read_db, tokenize, Assertion, Builder, Step, Hyp, MMError, wrap, COMMENT,  # noqa: E402
                   proofs, term_builders)
import pm_mm  # noqa: E402
import ramified_star13_20 as star  # noqa: E402
import ramified_writer  # noqa: E402

__version__ = "0.5.0"

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
PM_MM = ROOT / "metamath" / "pm.mm"
OUT = ROOT / "metamath" / "pm-ramified.mm"
LEAN_SCRIPT = "scripts/pm_mm/RamifiedBase.lean"
READER_SCRIPT = "scripts/pm_mm/ExportRamified.lean"
ROOTS = ROOT / "data" / "pm_mm_ramified_roots.txt"
VOL1 = ROOT / "data" / "vol1.jsonl"
ITEMS = ROOT / "data" / "vol1_items.json"
SYNTAX_FILE = ROOT / "data" / "pm_mm_ramified_syntax.txt"

RENAME = {"x": "x0", "y": "y0", "z": "z0", "ph": "ph0"}
PART1_START = "$( ---- Not from PM's text: constants, variables, formula building, the syntax of judgments. $)"
MARK = {n: f"$( ==== Part {n}" for n in range(1, 7)}
MARK7 = "$( ==== Part 7"                 # the end of Part 6, in pm-ramified.mm and in pm-ramified-compr.mm
MARK_ADDED = "$( ==== Added to Part 1"

# ✱1–✱5 theorems the proofs of Part 6 cite and pm.mm lacks (scripts/pm_mm/RamifiedSubject.lean finds them):
# each is added after pm.mm's, with the theorems its proof cites that pm.mm lacks too
ADDED_ROOTS = ["PM.t4_71", "PM.t5_61"]

# The theorems the reader reads that the writer does not write, each with the reason. The build fails if the
# writer fails on any other, or writes one of these: a change either way is seen.
NOT_EXPORTED = {}
REDUCIBILITY_RULES = {"ax-12.1", "ax-12.11"}

# sorts (typecodes) and the suffix a variable token of each sort carries (RamifiedBase.lean's `suffix`)
SUFFIX = {"wff": "", "ind": "", "ab0": "", "p1": "!", "p2": "!!", "ab00": "2", "ab000": "3", "ab1": "'",
          "ab2": "''"}
ATOMIC = {"ind", "p1", "p2"}
# QThm's constructors that are not in this file: comprehension is not among PM's primitive propositions
LEFT_OUT = {"PM.QThm.compr1", "PM.QThm.compr2"}
REDUCIBILITY = {"ax-12.1", "ax-12.11"}

PM_SYNTAX = ["wn", "wo", "wi", "wa", "wb", "wdf"]
NEW_SYNTAX = ["wap", "wap-p1", "wap-p2", "wapp1", "wapp2", "wall", "wall-p1", "wall-p2", "tlam", "tlam-p1",
              "tlam-p2", "tlam2", "tlam3", "tap2", "tap3", "wex", "wex-p1", "wex-p2", "wfimp", "wfimp-p1",
              "wfiff", "wfiff-p1", "wall2", "wall3", "wex2", "wex3", "wfimp2", "wfiff2", "wident"]
SYNTAX = PM_SYNTAX + NEW_SYNTAX + star.SYNTAX
PM_SCAFFOLD = ["cv-refl", "cv-sym", "cv-trans", "cv-neg", "cv-or", "cv-mp"]
NEW_SCAFFOLD = ["cv-beta0", "cv-bvac0", "cv-bneg0", "cv-bor0", "cv-bap0", "cv-bapp0",
                "cv-bapp2a", "cv-bapp2b", "cv-ball00", "cv-bsh0", "cv-ball01", "cv-beta1", "cv-bvac1", "cv-bneg1", "cv-bor1", "cv-bap1",
                "cv-bapp1", "cv-ball11", "cv-bsh1", "cv-ball10", "cv-all0", "cv-all1", "cv-all-p2",
                "cv-red0", "cv-red1", "cv-red-p2", "cv-cbv0", "cv-cbv1", "cv-eta0", "cv-eta1", "cv-bl2",
                "cv-bl3", "cv-bap2a", "cv-bap2b", "cv-bap3a", "cv-bap3b", "cv-bap3c", "cv-bap3d"]
SCAFFOLD = PM_SCAFFOLD + NEW_SCAFFOLD
DERIVED = ["cv-imp", "cv-and", "cv-iff", "bt-imp0", "bt-and0", "bt-iff0", "bt-imp1", "bt-and1", "bt-iff1"]
IDENTITY_OK = {"wident", "df-ident", "df-desc", "df-descex"}     # ✱14·01 and ✱14·02 are defined by x = b

# PM's number, and a note, for each statement from PM; its words are quoted from data/vol1.jsonl
FROM_PM = {
    "ax-10.1": ("*10.1", "individuals (Lean PM.QThm.inst at PM.Ty.ind)"),
    "ax-10.11": ("*10.11", "individuals (PM.QThm.gen). PM states it in words: if phi y is true whatever "
                           "possible argument y may be, then (x).phi x is true; the y of the hypothesis is "
                           "bound there, hence $d y ph"),
    "ax-10.12": ("*10.12", "individuals (PM.QThm.distrib)"),
    "ax-10.1-p1": ("*10.1", "predicative functions of an individual (PM.QThm.inst at Ty.pred1 Ty.ind)"),
    "ax-10.11-p1": ("*10.11", "predicative functions of an individual (PM.QThm.gen)"),
    "ax-10.12-p1": ("*10.12", "predicative functions of an individual (PM.QThm.distrib)"),
    "ax-12.1": ("*12.1", "the axiom of reducibility for a function of an individual (PM.QThm.red1, which "
                         "needs the system's flag S.red = true): f ranges over the predicative functions"),
    "ax-12.11": ("*12.11", "the axiom of reducibility for a function of two individuals (PM.QThm.red2), as "
                           "the constructor states it, without the sign of *11.06"),
    "df-ex": ("*10.01", "at individuals (PM.QF.ex)"), "df-ex-p1": ("*10.01", "at p1 (PM.QF.ex)"),
    "df-ex-p2": ("*10.01", "at p2, for the statement of *12.11 (PM.QF.ex)"),
    "df-fimp": ("*10.02", "at individuals (PM.QF.fimp)"), "df-fimp-p1": ("*10.02", "at p1 (PM.QF.fimp)"),
    "df-fiff": ("*10.03", "at individuals (PM.QF.fiff)"), "df-fiff-p1": ("*10.03", "at p1 (PM.QF.fiff)"),
    "df-all2": ("*11.01", "PM.QF.all2"), "df-all3": ("*11.02", "PM.QF.all3"), "df-ex2": ("*11.03", "PM.QF.ex2"),
    "df-ex3": ("*11.04", "PM.QF.ex3"), "df-fimp2": ("*11.05", "PM.QF.fimp2"), "df-fiff2": ("*11.06", "PM.QF.fiff2"),
    "df-ident": ("*13.01", "PM.QF.ident at individuals: phi ranges over the predicative functions"),
}


def log(msg):
    print(msg, file=sys.stderr)


# ------------------------------------------------------------------------------------------------
# Part 1: pm.mm, renamed
# ------------------------------------------------------------------------------------------------
def rename_outside_comments(text):
    out, pos = [], 0
    for m in COMMENT.finditer(text):
        out.append(_rename(text[pos:m.start()]))
        out.append(m.group(0))
        pos = m.end()
    out.append(_rename(text[pos:]))
    return "".join(out)


def _rename(s):
    return re.sub(r"(?<!\S)(x|y|z|ph)(?!\S)", lambda m: RENAME[m.group(1)], s)


def pm_region(pm_text):
    i = pm_text.index(PART1_START)
    return pm_text[i:]


def added_theorems(pm_text, v1):
    """[(label, block)] for ADDED_ROOTS and what their proofs cite that pm.mm lacks, in order: the blocks
    pm_mm.py writes from the Lean proof terms (scripts/pm_mm/ExportDerivations.lean), after its own checks
    (each proof cites the rules and theorems its Lean term names; Lean checks each statement, token for
    token), renamed as Part 1 is."""
    have = pm_mm.parse_mm_db(pm_text)
    want = [r for r in ADDED_ROOTS if pm_mm.label_of(r) not in have]
    if not want:
        return []
    with tempfile.TemporaryDirectory() as d:
        rf, out = pathlib.Path(d) / "roots.txt", pathlib.Path(d) / "export.json"
        rf.write_text("".join(r + "\n" for r in want), encoding="utf-8")
        p = subprocess.run(["lake", "env", "lean", str(pm_mm.LEAN_FILE)], cwd=ROOT, capture_output=True, text=True,
                           env=dict(os.environ, PM_MM_ROOTS=str(rf), PM_MM_OUT=str(out)))
        if p.returncode != 0:
            raise SystemExit(f"{pm_mm.LEAN_FILE} failed:\n{p.stdout[-3000:]}{p.stderr[-3000:]}")
        export = json.loads(out.read_text(encoding="utf-8"))
    sources = json.loads(pm_mm.SOURCES_FILE.read_text(encoding="utf-8"))
    text, index, _ = pm_mm.build(export, sources, "(the theorems pm-ramified.mm adds)")
    if index["not_exported"]:
        raise SystemExit(f"the theorems added to Part 1: not exported: {index['not_exported']}")
    pm_mm.check_statements(text, index, name="the theorems added to Part 1")
    mine = pm_mm.parse_mm_db(text)
    differ = [lab for lab in mine if lab in have and mine[lab] != have[lab]]
    if differ:
        raise SystemExit(f"the theorems added to Part 1 cite {differ}, which pm.mm states otherwise")
    blocks = []
    for e in index["theorems"]:
        lab = e["label"]
        if lab in have:
            continue
        m = re.search(rf"(?ms)^  \$\( {re.escape(lab)}: [^$]*\$\)\n(.*?^ +{re.escape(lab)} \$p .*?\$\.(?:\n  \$\}})?)$", text)
        if not m:
            raise SystemExit(f"the theorems added to Part 1: no block of {lab}")
        where = f"PM {e['pm']}, Vol. I (1910) p. {v1[e['pm']]['page']}" if e["pm"] else "a lemma of the Lean repository"
        why = "cited by Part 6" if e["lean"] in want else "cited by a theorem added here"
        blocks.append((lab, f"  $( {lab}: {where}; Lean {e['lean']}; {why}. $)\n" + rename_outside_comments(m.group(1))))
    return blocks


# ------------------------------------------------------------------------------------------------
# Parts 2-4: the base, fixed text with PM's words read from the transcription
# ------------------------------------------------------------------------------------------------
def vol1():
    """The rows of data/vol1.jsonl, with the pages of data/vol1_items.json: these are those of the print also where the
    ebook's page mark stands before the wrong proposition (✱11·71 is on p. 166)."""
    out = {}
    for line in VOL1.read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        out.setdefault(r["id"], r)
    for i in json.loads(ITEMS.read_text(encoding="utf-8")):
        if i["id"] in out:
            out[i["id"]]["page"] = i["page"]
    return out


def pm_comment(label, v1):
    num, note = FROM_PM[label]
    r = v1[num]
    words = r["statement"].replace("$", "")
    return (f"$( {label}: PM {num}, Vol. I (1910) p. {r['page']}. Formula as data/vol1.jsonl extracts it from "
            f"the transcription (a fragment: words, and an opening parenthesis, may be missing): {words}. "
            f"Here: {note}. Checked against Lean by scripts/pm_mm/pm_ramified.py. $)")


PART2 = r"""
$( ---- The sorts: one typecode per type used (fixed types). ind: individuals (Lean V Ty.ind); p1, p2:
   predicative functions of one and of two individuals (V (Ty.pred1 Ty.ind), V (Ty.pred2 Ty.ind Ty.ind)),
   PM's phi!x and f!(x, y); ab0, ab00, ab000: real function variables of one, two, three individuals (Lean's
   phi : V ind -> QF V, as terms); ab1, ab2: functions of a p1, of a p2. Terms of ind, p1, p2 are variables
   only (no syntax axiom builds one), so only variables are ever bound. A variable token's suffix names its
   sort: ! p1, !! p2, 2 ab00, 3 ab000, ' ab1, '' ab2, none ind, ab0 and wff. $)
$c ind p1 p2 ab0 ab1 ab2 ab00 ab000 $.
$c all \ . ex fimp fiff all2 all3 ex2 ex3 fimp2 fiff2 = $.
$v x y z w u v t i j k $.
$v x! y! z! w! f! g! ph! ps! $.
$v x!! y!! f!! g!! $.
$v ph ps ch th $.
$v ph' ps' ch' $.
$v ph'' $.
$v ph2 ps2 ch2 $.
$v ph3 ps3 $.
v.x $f ind x $.
v.y $f ind y $.
v.z $f ind z $.
v.w $f ind w $.
v.u $f ind u $.
v.v $f ind v $.
v.t $f ind t $.
v.i $f ind i $.
v.j $f ind j $.
v.k $f ind k $.
v.x_p $f p1 x! $.
v.y_p $f p1 y! $.
v.z_p $f p1 z! $.
v.w_p $f p1 w! $.
v.f_p $f p1 f! $.
v.g_p $f p1 g! $.
v.ph_p $f p1 ph! $.
v.ps_p $f p1 ps! $.
v.x_pp $f p2 x!! $.
v.y_pp $f p2 y!! $.
v.f_pp $f p2 f!! $.
v.g_pp $f p2 g!! $.
v.ph $f ab0 ph $.
v.ps $f ab0 ps $.
v.ch $f ab0 ch $.
v.th $f ab0 th $.
v.ph_f $f ab1 ph' $.
v.ps_f $f ab1 ps' $.
v.ch_f $f ab1 ch' $.
v.ph_ff $f ab2 ph'' $.
v.ph2 $f ab00 ph2 $.
v.ps2 $f ab00 ps2 $.
v.ch2 $f ab00 ch2 $.
v.ph3 $f ab000 ph3 $.
v.ps3 $f ab000 ps3 $.

$( ---- Formula building, as Lean's QF builds formulas (PM/Quant.lean). A real function variable applied to
   a variable is a formula (Lean phi y); a predicative function applied to individuals is one (QF.app1,
   QF.app2: f!x, f!(x, y)); (x).phi x is ( all ph ) (QF.all phi); Lean's fun x => p is ( \ x . p ). A
   function of two or three individuals applied to its first argument is a function of the rest (Lean's
   partial application phi x), so phi(x, y) is ( ( ph2 x ) y ). $)
wap $a wff ( ph x ) $.
wap-p1 $a wff ( ph' x! ) $.
wap-p2 $a wff ( ph'' x!! ) $.
wapp1 $a wff ( f! x ) $.
wapp2 $a wff ( f!! x y ) $.
wall $a wff ( all ph ) $.
wall-p1 $a wff ( all ph' ) $.
wall-p2 $a wff ( all ph'' ) $.
tlam $a ab0 ( \ x . p ) $.
tlam-p1 $a ab1 ( \ x! . p ) $.
tlam-p2 $a ab2 ( \ x!! . p ) $.
tlam2 $a ab00 ( \ x . ph ) $.
tlam3 $a ab000 ( \ x . ph2 ) $.
tap2 $a ab0 ( ph2 x ) $.
tap3 $a ab00 ( ph3 x ) $.
$( syntax for the defined signs of *10.01-*10.03, *11.01-*11.06 and *13.01, so that statements read as Lean
   states them; they assert nothing, and the df- judgments of Part 3 say what they abbreviate. $)
wex $a wff ( ex ph ) $.
wex-p1 $a wff ( ex ph' ) $.
wex-p2 $a wff ( ex ph'' ) $.
wfimp $a wff ( fimp ph ps ) $.
wfimp-p1 $a wff ( fimp ph' ps' ) $.
wfiff $a wff ( fiff ph ps ) $.
wfiff-p1 $a wff ( fiff ph' ps' ) $.
wall2 $a wff ( all2 ph2 ) $.
wall3 $a wff ( all3 ph3 ) $.
wex2 $a wff ( ex2 ph2 ) $.
wex3 $a wff ( ex3 ph3 ) $.
wfimp2 $a wff ( fimp2 ph2 ps2 ) $.
wfiff2 $a wff ( fiff2 ph2 ps2 ) $.
wident $a wff ( x = y ) $.
"""

PART3_AX = [
    ("ax-10.1", "ax-10.1 $a |- ( ( all ph ) -> ( ph y ) ) $."),
    ("ax-10.11", "${ $d y ph $. ax-10.11.1 $e |- ( ph y ) $. ax-10.11 $a |- ( all ph ) $. $}"),
    ("ax-10.12", "${ $d x p $. $d x ph $.\n  ax-10.12 $a |- ( ( all ( \\ x . ( p \\/ ( ph x ) ) ) ) -> ( p \\/ ( all ph ) ) ) $. $}"),
    ("ax-10.1-p1", "ax-10.1-p1 $a |- ( ( all ph' ) -> ( ph' y! ) ) $."),
    ("ax-10.11-p1", "${ $d y! ph' $. ax-10.11-p1.1 $e |- ( ph' y! ) $. ax-10.11-p1 $a |- ( all ph' ) $. $}"),
    ("ax-10.12-p1", "${ $d x! p $. $d x! ph' $.\n  ax-10.12-p1 $a |- ( ( all ( \\ x! . ( p \\/ ( ph' x! ) ) ) ) -> ( p \\/ ( all ph' ) ) ) $. $}"),
    ("ax-12.1", "${ $d f! ph $.\n  ax-12.1 $a |- ( ex ( \\ f! . ( fiff ph ( \\ x . ( f! x ) ) ) ) ) $. $}"),
    ("ax-12.11", "${ $d f!! ph2 $. $d x y $. $d x ph2 $. $d y ph2 $.\n"
                 "  ax-12.11 $a |- ( ex ( \\ f!! . ( all ( \\ x . ( all ( \\ y . ( ( ( ph2 x ) y ) <-> ( f!! x y ) ) ) ) ) ) ) ) $. $}"),
]
PART3_DF = [
    ("df-ex", "${ $d x ph $. df-ex $a |- [ ( ex ph ) =Df -. ( all ( \\ x . -. ( ph x ) ) ) ] $. $}"),
    ("df-ex-p1", "${ $d x! ph' $. df-ex-p1 $a |- [ ( ex ph' ) =Df -. ( all ( \\ x! . -. ( ph' x! ) ) ) ] $. $}"),
    ("df-ex-p2", "${ $d x!! ph'' $. df-ex-p2 $a |- [ ( ex ph'' ) =Df -. ( all ( \\ x!! . -. ( ph'' x!! ) ) ) ] $. $}"),
    ("df-fimp", "${ $d x ph $. $d x ps $. df-fimp $a |- [ ( fimp ph ps ) =Df ( all ( \\ x . ( ( ph x ) -> ( ps x ) ) ) ) ] $. $}"),
    ("df-fimp-p1", "${ $d x! ph' $. $d x! ps' $.\n  df-fimp-p1 $a |- [ ( fimp ph' ps' ) =Df ( all ( \\ x! . ( ( ph' x! ) -> ( ps' x! ) ) ) ) ] $. $}"),
    ("df-fiff", "${ $d x ph $. $d x ps $. df-fiff $a |- [ ( fiff ph ps ) =Df ( all ( \\ x . ( ( ph x ) <-> ( ps x ) ) ) ) ] $. $}"),
    ("df-fiff-p1", "${ $d x! ph' $. $d x! ps' $.\n  df-fiff-p1 $a |- [ ( fiff ph' ps' ) =Df ( all ( \\ x! . ( ( ph' x! ) <-> ( ps' x! ) ) ) ) ] $. $}"),
    ("df-all2", "${ $d x y $. $d x ph2 $. $d y ph2 $.\n  df-all2 $a |- [ ( all2 ph2 ) =Df ( all ( \\ x . ( all ( \\ y . ( ( ph2 x ) y ) ) ) ) ) ] $. $}"),
    ("df-all3", "${ $d x y $. $d x z $. $d y z $. $d x ph3 $. $d y ph3 $. $d z ph3 $.\n"
                "  df-all3 $a |- [ ( all3 ph3 ) =Df ( all ( \\ x . ( all2 ( \\ y . ( \\ z . ( ( ( ph3 x ) y ) z ) ) ) ) ) ) ] $. $}"),
    ("df-ex2", "${ $d x y $. $d x ph2 $. $d y ph2 $.\n  df-ex2 $a |- [ ( ex2 ph2 ) =Df ( ex ( \\ x . ( ex ( \\ y . ( ( ph2 x ) y ) ) ) ) ) ] $. $}"),
    ("df-ex3", "${ $d x y $. $d x z $. $d y z $. $d x ph3 $. $d y ph3 $. $d z ph3 $.\n"
               "  df-ex3 $a |- [ ( ex3 ph3 ) =Df ( ex ( \\ x . ( ex2 ( \\ y . ( \\ z . ( ( ( ph3 x ) y ) z ) ) ) ) ) ) ] $. $}"),
    ("df-fimp2", "${ $d x y $. $d x ph2 $. $d y ph2 $. $d x ps2 $. $d y ps2 $.\n"
                 "  df-fimp2 $a |- [ ( fimp2 ph2 ps2 ) =Df ( all2 ( \\ x . ( \\ y . ( ( ( ph2 x ) y ) -> ( ( ps2 x ) y ) ) ) ) ) ] $. $}"),
    ("df-fiff2", "${ $d x y $. $d x ph2 $. $d y ph2 $. $d x ps2 $. $d y ps2 $.\n"
                 "  df-fiff2 $a |- [ ( fiff2 ph2 ps2 ) =Df ( all2 ( \\ x . ( \\ y . ( ( ( ph2 x ) y ) <-> ( ( ps2 x ) y ) ) ) ) ) ] $. $}"),
    ("df-ident", "df-ident $a |- [ ( x = y ) =Df ( all ( \\ ph! . ( ( ph! x ) -> ( ph! y ) ) ) ) ] $."),
]

PART4 = r"""
$( ==== Part 4. Not from PM's text: the judgment rules, scaffolding. Putting a variable into a function is
   beta, as the judgment [ A =Df B ] of Part 1 widened from 'the same formula once the definitions are
   unfolded' to 'the same formula once the definitions are unfolded and every abstraction applied to a
   variable is reduced, up to the names of bound variables and to eta under a quantifier'. The rules are
   modelled on hol.mm's ax-beta, ax-17, ax-distrc, ax-distrl and ax-hbl1, stated as judgments, never as an
   equality: no rule mentions the sign of identity, and none asserts a formula. They are used only through
   cv-mp. $)

$( Beta for an abstraction over an individual, applied to an individual y: at x itself; where x does not
   occur; through -. and \/; at a function variable or a predicative function applied to x; at a predicative
   function of two individuals with x in its first or its second place (what *12.11 needs; there is no
   single rule for both places at once); through a quantifier over another individual (both $d: no
   capture), over x itself (shadowing), or over a p1. $)
cv-beta0 $a |- [ ( ( \ x . p ) x ) =Df p ] $.
${ $d x p $. cv-bvac0 $a |- [ ( ( \ x . p ) y ) =Df p ] $. $}
cv-bneg0 $a |- [ ( ( \ x . -. p ) y ) =Df -. ( ( \ x . p ) y ) ] $.
cv-bor0 $a |- [ ( ( \ x . ( p \/ q ) ) y ) =Df ( ( ( \ x . p ) y ) \/ ( ( \ x . q ) y ) ) ] $.
${ $d x ph $. cv-bap0 $a |- [ ( ( \ x . ( ph x ) ) y ) =Df ( ph y ) ] $. $}
cv-bapp0 $a |- [ ( ( \ x . ( f! x ) ) y ) =Df ( f! y ) ] $.
${ $d x z $. cv-bapp2a $a |- [ ( ( \ x . ( f!! x z ) ) y ) =Df ( f!! y z ) ] $. $}
${ $d x z $. cv-bapp2b $a |- [ ( ( \ x . ( f!! z x ) ) y ) =Df ( f!! z y ) ] $. $}
${ $d x z $. $d y z $.
  cv-ball00 $a |- [ ( ( \ x . ( all ( \ z . p ) ) ) y ) =Df ( all ( \ z . ( ( \ x . p ) y ) ) ) ] $. $}
cv-bsh0 $a |- [ ( ( \ x . ( all ( \ x . p ) ) ) y ) =Df ( all ( \ x . p ) ) ] $.
cv-ball01 $a |- [ ( ( \ x . ( all ( \ z! . p ) ) ) y ) =Df ( all ( \ z! . ( ( \ x . p ) y ) ) ) ] $.

$( The same for an abstraction over a predicative function of an individual, applied to one. $)
cv-beta1 $a |- [ ( ( \ x! . p ) x! ) =Df p ] $.
${ $d x! p $. cv-bvac1 $a |- [ ( ( \ x! . p ) y! ) =Df p ] $. $}
cv-bneg1 $a |- [ ( ( \ x! . -. p ) y! ) =Df -. ( ( \ x! . p ) y! ) ] $.
cv-bor1 $a |- [ ( ( \ x! . ( p \/ q ) ) y! ) =Df ( ( ( \ x! . p ) y! ) \/ ( ( \ x! . q ) y! ) ) ] $.
${ $d x! ph' $. cv-bap1 $a |- [ ( ( \ x! . ( ph' x! ) ) y! ) =Df ( ph' y! ) ] $. $}
cv-bapp1 $a |- [ ( ( \ x! . ( x! z ) ) y! ) =Df ( y! z ) ] $.
${ $d x! z! $. $d y! z! $.
  cv-ball11 $a |- [ ( ( \ x! . ( all ( \ z! . p ) ) ) y! ) =Df ( all ( \ z! . ( ( \ x! . p ) y! ) ) ) ] $. $}
cv-bsh1 $a |- [ ( ( \ x! . ( all ( \ x! . p ) ) ) y! ) =Df ( all ( \ x! . p ) ) ] $.
cv-ball10 $a |- [ ( ( \ x! . ( all ( \ z . p ) ) ) y! ) =Df ( all ( \ z . ( ( \ x! . p ) y! ) ) ) ] $.

$( Congruence under a quantifier and inside a redex, and change of bound variable. The two rules at p2 are
   what the statement of *12.11 needs, whose sign of *11.06 stands under the quantifier over predicative
   functions of two individuals; no proof in this file needs beta or a change of variable at p2. $)
${ cv-all0.1 $e |- [ p =Df q ] $. cv-all0 $a |- [ ( all ( \ x . p ) ) =Df ( all ( \ x . q ) ) ] $. $}
${ cv-all1.1 $e |- [ p =Df q ] $. cv-all1 $a |- [ ( all ( \ x! . p ) ) =Df ( all ( \ x! . q ) ) ] $. $}
${ cv-all-p2.1 $e |- [ p =Df q ] $. cv-all-p2 $a |- [ ( all ( \ x!! . p ) ) =Df ( all ( \ x!! . q ) ) ] $. $}
${ cv-red0.1 $e |- [ p =Df q ] $. cv-red0 $a |- [ ( ( \ x . p ) y ) =Df ( ( \ x . q ) y ) ] $. $}
${ cv-red1.1 $e |- [ p =Df q ] $. cv-red1 $a |- [ ( ( \ x! . p ) y! ) =Df ( ( \ x! . q ) y! ) ] $. $}
${ cv-red-p2.1 $e |- [ p =Df q ] $. cv-red-p2 $a |- [ ( ( \ x!! . p ) y!! ) =Df ( ( \ x!! . q ) y!! ) ] $. $}
${ $d x y $. $d y p $. cv-cbv0.1 $e |- [ ( ( \ x . p ) y ) =Df q ] $.
  cv-cbv0 $a |- [ ( all ( \ x . p ) ) =Df ( all ( \ y . q ) ) ] $. $}
${ $d x! y! $. $d y! p $. cv-cbv1.1 $e |- [ ( ( \ x! . p ) y! ) =Df q ] $.
  cv-cbv1 $a |- [ ( all ( \ x! . p ) ) =Df ( all ( \ y! . q ) ) ] $. $}

$( Eta under a quantifier (Lean writes (y).phi(x, y) as .all (phi x)). $)
${ $d x ph $. cv-eta0 $a |- [ ( all ph ) =Df ( all ( \ x . ( ph x ) ) ) ] $. $}
${ $d x! ph' $. cv-eta1 $a |- [ ( all ph' ) =Df ( all ( \ x! . ( ph' x! ) ) ) ] $. $}

$( Functions of two and three individuals (curried): beta at the first argument of an abstraction of two or
   three arguments, and at a function variable whose first argument is the one put in (the second alone is
   cv-bap0 at ( ph2 y )), with or without the other arguments the same variable. $)
${ $d x y $. $d y z $.
  cv-bl2 $a |- [ ( ( ( \ x . ( \ y . p ) ) z ) w ) =Df ( ( \ y . ( ( \ x . p ) z ) ) w ) ] $. $}
${ $d x y $. $d x z $. $d y u $. $d z u $.
  cv-bl3 $a |- [ ( ( ( ( \ x . ( \ y . ( \ z . p ) ) ) u ) v ) w ) =Df ( ( ( \ y . ( \ z . ( ( \ x . p ) u ) ) ) v ) w ) ] $. $}
${ $d x ph2 $. $d x y $. cv-bap2a $a |- [ ( ( \ x . ( ( ph2 x ) y ) ) z ) =Df ( ( ph2 z ) y ) ] $. $}
${ $d x ph2 $. cv-bap2b $a |- [ ( ( \ x . ( ( ph2 x ) x ) ) z ) =Df ( ( ph2 z ) z ) ] $. $}
${ $d x ph3 $. $d x y $. $d x w $.
  cv-bap3a $a |- [ ( ( \ x . ( ( ( ph3 x ) y ) w ) ) z ) =Df ( ( ( ph3 z ) y ) w ) ] $. $}
${ $d x ph3 $. $d x w $.
  cv-bap3b $a |- [ ( ( \ x . ( ( ( ph3 x ) x ) w ) ) z ) =Df ( ( ( ph3 z ) z ) w ) ] $. $}
${ $d x ph3 $. $d x y $.
  cv-bap3c $a |- [ ( ( \ x . ( ( ( ph3 x ) y ) x ) ) z ) =Df ( ( ( ph3 z ) y ) z ) ] $. $}
${ $d x ph3 $.
  cv-bap3d $a |- [ ( ( \ x . ( ( ( ph3 x ) x ) x ) ) z ) =Df ( ( ( ph3 z ) z ) z ) ] $. $}
"""


# ------------------------------------------------------------------------------------------------
# Part 5: judgment lemmas, derived (proved, not assumed)
# ------------------------------------------------------------------------------------------------
class J:
    """A judgment [ lhs =Df rhs ] (token strings) and its proof."""

    def __init__(self, step, lhs, rhs):
        self.step, self.lhs, self.rhs = step, lhs, rhs


def trans(*js):
    j = js[0]
    for k in js[1:]:
        if j.rhs != k.lhs:
            raise MMError(f"trans: {j.rhs} | {k.lhs}")
        j = J(Step("cv-trans", [j.step, k.step]), j.lhs, k.rhs)
    return j


def sym(j):
    return J(Step("cv-sym", [j.step]), j.rhs, j.lhs)


def refl(a):
    return J(Step("cv-refl", p=a), a, a)


def jneg(j):
    return J(Step("cv-neg", [j.step]), f"-. {j.lhs}", f"-. {j.rhs}")


def jor(j1, j2):
    return J(Step("cv-or", [j1.step, j2.step]), f"( {j1.lhs} \\/ {j2.lhs} )", f"( {j1.rhs} \\/ {j2.rhs} )")


def jlemma(kind, j1, j2):
    sign = {"imp": "->", "and": "/\\", "iff": "<->"}[kind]
    return J(Step(f"cv-{kind}", [j1.step, j2.step]), f"( {j1.lhs} {sign} {j2.lhs} )", f"( {j1.rhs} {sign} {j2.rhs} )")


def dfj(kind, a, b):
    rhs = {"imp": f"( -. {a} \\/ {b} )", "and": f"-. ( -. {a} \\/ -. {b} )",
           "iff": f"( ( {a} -> {b} ) /\\ ( {b} -> {a} ) )"}[kind]
    sign = {"imp": "->", "and": "/\\", "iff": "<->"}[kind]
    return J(Step(f"df-{kind}", p=a, q=b), f"( {a} {sign} {b} )", rhs)


def cong_lemma(kind):
    """cv-imp, cv-and, cv-iff: the judgment inside a defined sign, from df-imp, df-and, df-iff and pm.mm's
    cv- rules (cv-iff through cv-imp and cv-and)."""
    lab = f"cv-{kind}"
    j1, j2 = J(Hyp(f"{lab}.1"), "p", "q"), J(Hyp(f"{lab}.2"), "r", "s")
    if kind == "imp":
        body = jor(jneg(j1), j2)
    elif kind == "and":
        body = jneg(jor(jneg(j1), jneg(j2)))
    else:
        body = jlemma("and", jlemma("imp", j1, j2), jlemma("imp", j2, j1))
    return trans(dfj(kind, "p", "r"), body, sym(dfj(kind, "q", "s"))).step


def beta_lemma(kind, lvl):
    """bt-imp0 ... bt-iff1: beta through a defined sign, from its df-, cv-red, cv-bor, cv-bneg."""
    x, y = ("x", "y") if lvl == "0" else ("x!", "y!")

    def R(t):
        return f"( ( \\ {x} . {t} ) {y} )"

    xy = {x: x, y: y}      # the frame's own variables are x, y (or x!, y!): put them in as themselves

    def red(j):
        return J(Step(f"cv-red{lvl}", [j.step], **xy), R(j.lhs), R(j.rhs))

    def bneg(t):
        return J(Step(f"cv-bneg{lvl}", p=t, **xy), R(f"-. {t}"), f"-. {R(t)}")

    def bor(a, b):
        return J(Step(f"cv-bor{lvl}", p=a, q=b, **xy), R(f"( {a} \\/ {b} )"), f"( {R(a)} \\/ {R(b)} )")
    p, q = "p", "q"
    if kind == "imp":
        j = trans(red(dfj("imp", p, q)), bor(f"-. {p}", q), jor(bneg(p), refl(R(q))), sym(dfj("imp", R(p), R(q))))
    elif kind == "and":
        j = trans(red(dfj("and", p, q)), bneg(f"( -. {p} \\/ -. {q} )"),
                  jneg(trans(bor(f"-. {p}", f"-. {q}"), jor(bneg(p), bneg(q)))), sym(dfj("and", R(p), R(q))))
    else:
        pq, qp = f"( {p} -> {q} )", f"( {q} -> {p} )"
        bimp = lambda a, b: J(Step(f"bt-imp{lvl}", p=a, q=b, **xy), R(f"( {a} -> {b} )"), f"( {R(a)} -> {R(b)} )")  # noqa: E731
        band = J(Step(f"bt-and{lvl}", p=pq, q=qp, **xy), R(f"( {pq} /\\ {qp} )"), f"( {R(pq)} /\\ {R(qp)} )")
        j = trans(red(dfj("iff", p, q)), band, jlemma("and", bimp(p, q), bimp(q, p)), sym(dfj("iff", R(p), R(q))))
    return j.step


def lemma_statement(lab):
    if lab.startswith("cv-"):
        sign = {"cv-imp": "->", "cv-and": "/\\", "cv-iff": "<->"}[lab]
        return f"|- [ ( p {sign} r ) =Df ( q {sign} s ) ]", [(f"{lab}.1", "|- [ p =Df q ]"), (f"{lab}.2", "|- [ r =Df s ]")]
    kind, lvl = lab[3:-1], lab[-1]
    x, y = ("x", "y") if lvl == "0" else ("x!", "y!")
    sign = {"imp": "->", "and": "/\\", "iff": "<->"}[kind]
    R = lambda t: f"( ( \\ {x} . {t} ) {y} )"  # noqa: E731
    return f"|- [ {R(f'( p {sign} q )')} =Df ( {R('p')} {sign} {R('q')} ) ]", []


LEMMA_COMMENT = {
    "cv-imp": "the judgment inside ->, from df-imp, cv-neg, cv-or",
    "cv-and": "the judgment inside /\\, from df-and, cv-neg, cv-or",
    "cv-iff": "the judgment inside <->, from df-iff, cv-imp, cv-and",
    "bt-imp0": "beta through -> (an individual put in), from df-imp, cv-red0, cv-bor0, cv-bneg0",
    "bt-and0": "beta through /\\ (an individual put in), from df-and, cv-red0, cv-bor0, cv-bneg0",
    "bt-iff0": "beta through <-> (an individual put in), from df-iff, cv-red0, bt-imp0, bt-and0",
    "bt-imp1": "beta through -> (a predicative function put in), as bt-imp0",
    "bt-and1": "beta through /\\ (a predicative function put in), as bt-and0",
    "bt-iff1": "beta through <-> (a predicative function put in), as bt-iff0",
}


def proved_block(text_so_far, label, stmt, hyps, step, dvs=(), comment=""):
    """The text of `label $p stmt` with its proof, built on the database so far."""
    block = [f"$( {label}: {comment} $)" if comment else None, "${"]
    block = [b for b in block if b is not None]
    for a, b in dvs:
        block.append(f"  $d {a} {b} $.")
    for hl, hs in hyps:
        block.append(f"  {hl} $e {hs} $.")
    trial = text_so_far + "\n".join(block + [f"  {label} $p {stmt} $= ? $.", "$}"]) + "\n"
    db = read_db(trial)
    rpn, concl = Builder(db, {hl: hs.split() for hl, hs in hyps}).build(step)
    if concl != stmt.split():
        raise MMError(f"{label}: the proof proves {' '.join(concl)}, not {stmt}")
    return "\n".join(block + [f"  {label} $p {stmt} $=\n{wrap(rpn)} $.", "$}"]) + "\n"


# ------------------------------------------------------------------------------------------------
# the file
# ------------------------------------------------------------------------------------------------
def header(pm_text):
    digest = hashlib.sha256(pm_text.encode("utf-8")).hexdigest()
    return f"""$( pm-ramified.mm: a Metamath export of Principia Mathematica *9-*13.101, with propositions of *13, *14 and *20
   (Whitehead and Russell, Vol. I, 1910) with the axiom of reducibility, under *10's alternative method, written by
   scripts/pm_mm/pm_ramified.py {__version__}. Do not edit: regenerate.

   Built under design choices that are not yet decided: the export is written from the Lean proof terms, but for Part 7;
   types are fixed (one typecode per type used); a real function variable is a term applied to variables
   and putting a variable in is beta, a judgment, never an equality; *4.71 and *5.61, which pm.mm lacks,
   are added here only.

   What it keeps of PM's orders is one distinction. Individuals and predicative functions of individuals
   (p1, p2) are sorts of their own, and a quantifier may range over them. Any other function is schematic: no
   order is stated for it, and no quantifier ranges over it. 'Predicative' is meant as PM p. 172 defines it, a
   function that is a matrix. No rule here tests the order of a formula, since there is no comprehension rule.
   This is a fragment at fixed types, not PM's hierarchy of orders.

   Part 1 is metamath/pm.mm, sha256
   {digest},
   from its first section on, with its wff variables x, y, z, ph renamed x0, y0, z0, ph0 (x, y, z are
   individuals here; checkmm refuses a token declared with two typecodes); its statements and proofs are
   otherwise pm.mm's. Added after it: *4.71 and *5.61, which the proofs of *10.55 and *10.57 cite, and the
   theorems their proofs cite that pm.mm lacks. Part 2: the sorts and formula building. Part 3, from PM's
   text: *10.1, *10.11, *10.12 at individuals and at predicative functions of an individual, *12.1, *12.11,
   and the definitions *10.01-*10.03, *11.01-*11.06, *13.01. Part 4, not from PM: the judgment rules
   (scaffolding). Part 5: nine judgment lemmas derived from Parts 1 and 4. Part 6: the theorems of *9-*13.101
   (the numbered propositions of data/pm_mm_ramified_roots.txt at individuals, and the theorems their Lean
   proofs cite at the types cited), each written from its Lean proof term, one citation per node (a hypothesis
   given for every y and used at another variable is generalized and instantiated), with the judgment steps
   where Lean's kernel identified two formulas derived from Parts 1, 4 and 5; scripts/pm_mm/pm_ramified.py
   lists those not written, with the reason. Part 7: the definitions *14.01, *14.02, *14.03, *20.01 and *20.02, and
   45 propositions of *13, *14 and *20, whose proofs were expanded by a program from outlines written for this file
   (scripts/pm_mm/ramified_star13_20.py); they are not Lean's and do not follow PM's steps.

   What is checked (pm_ramified.py --check): Part 1 is pm.mm renamed, token for token, up to the theorems
   added, each of which is its Lean theorem's statement; each ax- and df-
   statement (Part 1's included; not the five of Part 7, which ramified_sound.py checks) is, token for token, its
   Lean declaration's statement at the types used,
   printed by Lean (scripts/pm_mm/RamifiedBase.lean) with the typecode of each variable and the $d its
   binders give; every $a is syntax, from PM or scaffolding by name; each syntax statement is the one listed
   by hand in data/pm_mm_ramified_syntax.txt, and none builds a term of an individual or predicative sort; no
   scaffolding asserts a formula; the sign = occurs in no $a but wident, its syntax, df-ident (*13.01), and
   df-desc and df-descex (*14.01, *14.02);
   each theorem of Part 6 is its Lean declaration's statement at its types, token for token, with exactly the
   $d Lean's binders give, its proof cites what the Lean proof term cites, and its axiom trace contains *12.1
   or *12.11 exactly when Lean's statement needs reducibility.
   scripts/pm_mm/ramified_sound.py has Lean prove every $a |- statement, the scaffolding included, read as
   docs/PM_RAMIFIED.md says: a judgment as the equality of two formulas of Lean. What is not checked by any
   program: the induction from there to every theorem of the file (docs/PM_RAMIFIED.md). A verifier that accepts
   this file shows that each $p follows from the $a; tests/test_pm_ramified.py runs the three verifiers CI
   pins on it and on planted copies.

   Labels: ax- PM's primitive propositions and rule, df- PM's definitions, w and t formula and term
   building (wdf the syntax of judgments), cv- scaffolding ($a) and the derived cv-imp, cv-and, cv-iff
   ($p), bt- derived beta lemmas; in Part 6 a theorem's label is its Lean name without PM., then its types
   if they are not all individuals (q10_1-p1: PM.q10_1 at predicative functions of an individual). $)
"""


def part6_header():
    extra = ramified_writer.EXTRA_VARS
    floats = "".join(f"v.{t.replace('!', '_p')} $f {k} {t} $.\n" for k, t in extra)
    return (f"\n{MARK[6]}. The theorems of *9-*13.101 at their types, each written from its Lean proof term by "
            f"scripts/pm_mm/ramified_writer.py {ramified_writer.__version__}, under design choices not decided yet. "
            f"Its statement, hypotheses and $d are Lean's (checked by scripts/pm_mm/pm_ramified.py against "
            f"RamifiedBase.lean); its proof cites the base, pm.mm's theorems and the theorems above it. Variables "
            f"first: names Lean's binders use that the base lacks, and spares. $)\n"
            f"$v {' '.join(t for _, t in extra)} $.\n" + floats)


def theorem_comment(t, v1):
    """A Part 6 theorem's comment: its Lean name and types, and PM's number if it is a root."""
    name = t["name"]
    types = ", ".join(t["types"]) or "formulas only"
    num = None
    m = re.fullmatch(r"PM\.q(\d+)_(\d+)", name)
    if m:
        num = f"*{m.group(1)}.{m.group(2)}"
    where = f"PM {num}, Vol. I (1910) p. {v1[num]['page']}" if num and num in v1 else "a lemma of the Lean repository"
    return f"$( {t['label']}: {where}; Lean {name} at {types}. $)"


def export_part6(text, reader, thm_entries, v1):
    """Part 6 appended to `text` (the base): (text, report) where report maps each theorem the reader read to
    ('written', stats) or ('not written', reason)."""
    text = text + part6_header()
    known, report = {}, {}
    for t in ramified_writer.order(reader["theorems"]):
        lab = t["label"]
        deps = sorted({r for r in _refs(t["proof"]) if r in report and report[r][0] != "written"})
        e = thm_entries.get(lab)
        if e is None or "fail" in e:
            report[lab] = ("not written", "Lean does not print its statement: " + (e or {}).get("fail", "no entry"))
            continue
        if deps:
            report[lab] = ("not written", f"cites {', '.join(deps)}, not written")
            continue
        try:
            block, stats = ramified_writer.write_theorem(text, t, known, e["dv"])
        except MMError as err:
            report[lab] = ("not written", str(err).split("\n")[0])
            continue
        text += "\n" + theorem_comment(t, v1) + "\n" + block
        known[lab] = t
        report[lab] = ("written", stats)
    return text, report


def _refs(n, acc=None):
    acc = set() if acc is None else acc
    if isinstance(n, dict):
        if "ref" in n:
            acc.add(n["ref"])
        for v in n.values():
            _refs(v, acc)
    elif isinstance(n, list):
        for v in n:
            _refs(v, acc)
    return acc


def build_text(added, reader=None, thm_entries=None):
    """The file: the base, with the theorems `added` to Part 1 (added_theorems), and Part 6 when the reader's
    trees and Lean's statements are given. Returns (text, report)."""
    pm_text = PM_MM.read_text(encoding="utf-8")
    v1 = vol1()
    parts = [header(pm_text)]
    parts.append(f"{MARK[1]}. metamath/pm.mm, its wff variables x y z ph renamed x0 y0 z0 ph0. $)\n")
    parts.append(rename_outside_comments(pm_region(pm_text)).rstrip("\n") + "\n")
    if added:
        parts.append(f"\n{MARK_ADDED}: theorems of *1-*5 that Part 6 cites and pm.mm lacks, with those their "
                     f"proofs cite, written from their Lean proof terms by scripts/pm_mm/pm_mm.py. $)\n\n"
                     + "\n\n".join(b for _, b in added) + "\n")
    parts.append(f"\n{MARK[2]}. Not from PM's text: sorts, variables, formula building. $)")
    parts.append(PART2)
    parts.append(f"{MARK[3]}. From PM's text: *10.1, *10.11, *10.12 at two types, *12.1, *12.11, and the "
                 f"definitions (*10.01-*10.03, *11.01-*11.06, *13.01) as judgments. $)\n")
    for label, st in PART3_AX + PART3_DF:
        parts.append(pm_comment(label, v1) + "\n" + st + "\n")
    parts.append(PART4)
    parts.append(f"\n{MARK[5]}. Judgment lemmas, derived from Parts 1 and 4 (proved, not assumed). $)\n")
    text = "".join(parts)
    for lab in DERIVED:
        stmt, hyps = lemma_statement(lab)
        step = cong_lemma(lab[3:]) if lab.startswith("cv-") else beta_lemma(lab[3:-1], lab[-1])
        text += "\n" + proved_block(text, lab, stmt, hyps, step, comment=LEMMA_COMMENT[lab])
    if reader is None:
        return text, {}
    text, report = export_part6(text, reader, thm_entries, v1)
    return star.part(text, MARK7, True, {num: r["page"] for num, r in v1.items()}), report


def unexpected(report):
    """Differences between what the writer did not write and NOT_EXPORTED, as messages."""
    out = []
    for lab, (state, why) in sorted(report.items()):
        if state != "written" and lab not in NOT_EXPORTED:
            out.append(f"{lab}: not written: {why}")
    for lab in sorted(NOT_EXPORTED):
        if lab not in report:
            out.append(f"{lab}: listed in NOT_EXPORTED but not read")
        elif report[lab][0] == "written":
            out.append(f"{lab}: listed in NOT_EXPORTED but written; take it off the list")
    return out


# ------------------------------------------------------------------------------------------------
# the Lean side
# ------------------------------------------------------------------------------------------------
def lake_build():
    b = subprocess.run(["lake", "build", "PM.Star13"], cwd=ROOT, capture_output=True, text=True)
    if b.returncode != 0:
        raise SystemExit(f"lake build PM.Star13 failed:\n{b.stdout[-3000:]}{b.stderr[-3000:]}")


def lean_output(labels=()):
    """RamifiedBase.lean's output as text, with the statements of the theorems `labels` (Part 6) too."""
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ)
        if labels:
            f = pathlib.Path(d) / "thms.txt"
            f.write_text("".join(lab + "\n" for lab in labels), encoding="utf-8")
            env["PM_MM_RAMIFIED_THMS"] = str(f)
        p = subprocess.run(["lake", "env", "lean", LEAN_SCRIPT], cwd=ROOT, capture_output=True, text=True,
                           env=env)
    if p.returncode != 0:
        raise SystemExit(f"{LEAN_SCRIPT} failed:\n{p.stdout[-3000:]}{p.stderr[-3000:]}")
    return p.stdout


def run_lean(labels=()):
    """RamifiedBase.lean's output parsed (parse_lean), and the reader's trees. Builds their import first."""
    lake_build()
    return parse_lean(lean_output(labels) + tree_line(run_reader()))


def tree_line(reader):
    """The reader's trees as a line of `lean-json`'s output."""
    return "TREES " + json.dumps(reader["theorems"], ensure_ascii=False) + "\n"


def run_reader():
    """ExportRamified.lean's trees of the roots and their closure (JSON)."""
    with tempfile.TemporaryDirectory() as d:
        out = pathlib.Path(d) / "trees.json"
        p = subprocess.run(["lake", "env", "lean", READER_SCRIPT], cwd=ROOT, capture_output=True, text=True,
                           env=dict(os.environ, PM_MM_RAMIFIED_OUT=str(out)))
        if p.returncode != 0:
            raise SystemExit(f"{READER_SCRIPT} failed:\n{p.stdout[-3000:]}{p.stderr[-3000:]}")
        return json.loads(out.read_text(encoding="utf-8"))


def parse_lean(out):
    """(entries of the base by label, QThm's constructors, theorems by label, the reader's trees or None): a
    theorem Lean could not print is {'label': …, 'fail': reason}."""
    entries, ctors, thms, trees = {}, None, {}, None
    for line in out.splitlines():
        if line.startswith("ENTRY "):
            e = json.loads(line[6:])
            into = thms if e["kind"] == "thm" else entries
            if e["label"] in into:
                raise SystemExit(f"Lean printed {e['label']} twice")
            into[e["label"]] = e
        elif line.startswith("THMFAIL "):
            e = json.loads(line[8:])
            thms[e["label"]] = {"label": e["label"], "fail": e["reason"]}
        elif line.startswith("CTORS "):
            ctors = json.loads(line[6:])
        elif line.startswith("TREES "):
            trees = json.loads(line[6:])
    if not entries or ctors is None:
        raise SystemExit(f"no ENTRY or CTORS line in Lean's output:\n{out[-2000:]}")
    return entries, ctors, thms, trees


def added_labels(text):
    """The labels of the theorems added to Part 1, in order."""
    if MARK_ADDED not in text:
        return []
    return re.findall(r"(?m)^ +(\S+) \$p ", text[text.index(MARK_ADDED):text.index(MARK[2])])


def part6_labels(text):
    """The labels of the theorems of Part 6, in order."""
    if MARK[6] not in text:
        return []
    return re.findall(r"(?m)^  (\S+) \$p ", text[text.index(MARK[6]):].split(MARK7)[0])


# ------------------------------------------------------------------------------------------------
# the checks
# ------------------------------------------------------------------------------------------------
def region(text, n):
    """The text of Part n (after its marker comment, up to the next part's; Part 1's up to the theorems
    added to it)."""
    i = text.index(MARK[n])
    i = text.index("$)", i) + 2
    j = text.index(MARK[n + 1], i) if n + 1 in MARK else len(text)
    if n == 1 and MARK_ADDED in text:
        j = text.index(MARK_ADDED, i)
    return text[i:j]


def suffix_ok(tok, sort):
    want = SUFFIX[sort]
    others = {s for s in set(SUFFIX.values()) if len(s) > len(want) and tok.endswith(s)}
    stem = tok[:len(tok) - len(want)] if want else tok
    return tok.endswith(want) and not others and stem.isalpha()


def syntax_table(file):
    """data/pm_mm_ramified_syntax.txt, the statements `file` must have: label -> (its tokens, the sort built first;
    variable -> sort). A fifth field names the one file that has the statement; without it both have it."""
    out = {}
    for line in SYNTAX_FILE.read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            lab, tc, pattern, sorts, *only = (f.strip() for f in line.split("|"))
            if only in ([], [file]):
                out[lab] = ([tc] + pattern.split(), dict(x.split() for x in sorts.split(",")))
    return out


def syntax_problems(db, file="pm-ramified.mm"):
    """Each difference between the syntax statements of the database and those the list kept by hand has for `file`
    (check 3)."""
    want, out = syntax_table(file), []
    have = {a.label: a for a in db.syntax}
    out += [f"{lab}: a syntax statement {SYNTAX_FILE.name} does not list" for lab in have if lab not in want]
    out += [f"{lab}: {SYNTAX_FILE.name} lists it, and the file has no such syntax statement"
            for lab in want if lab not in have]
    for lab, a in have.items():
        if a.essentials:
            out.append(f"{lab}: a syntax statement with a hypothesis")
        if a.dvs:
            out.append(f"{lab}: a syntax statement with $d {sorted(tuple(sorted(p)) for p in a.dvs)}")
        if lab in want and (a.toks, a.variables()) != want[lab]:
            out.append(f"{lab}: the syntax statement {' '.join(a.toks)!r} of {a.variables()} is not the one "
                       f"{SYNTAX_FILE.name} lists")
    return out


def citation_problems(db, decoded, trees):
    """Each theorem of Part 6 whose emitted proof does not cite what its Lean proof term cites (check 9).
    `trees`: the reader's theorems. The two are walked together from the conclusion."""
    out = []
    for t in trees:
        lab = t["label"]
        if lab not in decoded:
            out.append(f"{lab}: the reader reads it, and the file has no proof of it")
            continue
        why = _citation_difference(db, decoded[lab], t)
        if why:
            out.append(f"{lab}: its proof does not follow the Lean proof term: {why}")
    return out


def _citation_difference(db, proof, thm):
    seen = set()

    def kids(i):
        lab, ks = proof.nodes[i]
        a = db.labels[lab]
        return [k for m, k in zip(a.mand, ks) if m[0] == "e"] if isinstance(a, Assertion) else []

    def logical(i):                      # through the judgment steps: cv-mp takes |- A to |- B, A =Df B
        while proof.nodes[i][0] == "cv-mp":
            i = kids(i)[0]
        return i

    def label(i):
        return proof.nodes[i][0]

    def hypothesis(i, n):
        """i is the hypothesis itself, or its instance: generalized over its variables, then instantiated."""
        want, h = f"{thm['label']}.{n['hyp'] + 1}", thm["hyps"][n["hyp"]]
        if label(i) == want:
            return None
        for _ in n["at"]:
            if label(i) != "ax-mp" or label(logical(kids(i)[1])) not in ("ax-10.1", "ax-10.1-p1"):
                return f"{label(i)} where the term has the hypothesis {want}"
            i = logical(kids(i)[0])
        for _ in h.get("bind", []):
            if label(i) not in ("ax-10.11", "ax-10.11-p1"):
                return f"{label(i)} where the term has the hypothesis {want}"
            i = logical(kids(i)[0])
        return None if label(i) == want else f"{label(i)} where the term has the hypothesis {want}"

    def walk(i, n):
        i = logical(i)
        n = n["of"] if "bind" in n else n            # a premise ∀ y, …: the proof under its binders
        if (i, id(n)) in seen:
            return None
        seen.add((i, id(n)))
        if "hyp" in n:
            return hypothesis(i, n)
        if "ref" in n or "ql" in n:
            want = n.get("ref") or n["ql"]
        elif n["rule"] in ramified_writer.RULES:
            want = ramified_writer.RULES[n["rule"]][0]
        else:
            want = ramified_writer.TY_RULES[(n["rule"], n["ty"] if isinstance(n["ty"], str) else ",".join(n["ty"]))][0]
        if label(i) != want:
            return f"{label(i)} where the term has {want}"
        ks, ds = kids(i), n.get("d", [])
        if len(ks) != len(ds):
            return f"{want} with {len(ks)} premises where the term has {len(ds)}"
        return next((w for w in map(walk, ks, ds) if w), None)
    return walk(proof.root, thm["proof"])


def problems(text, lean, pm_text):
    """Every reason the database `text` fails the checks (module docstring); [] if none. `lean` is
    parse_lean's output, with the reader's trees."""
    entries, ctors, thms, trees = lean
    out = []
    # 1. Part 1 is pm.mm renamed
    try:
        mine = tokenize(region(text, 1))
    except ValueError:
        return ["the file has no Part 1 to Part 5 markers"]
    want = tokenize(rename_outside_comments(pm_region(pm_text)))
    if mine != want:
        k = next((i for i, (a, b) in enumerate(zip(mine, want)) if a != b), min(len(mine), len(want)))
        out.append(f"Part 1 is not metamath/pm.mm renamed: first difference at token {k}: "
                   f"{' '.join(mine[k:k + 8])!r} | {' '.join(want[k:k + 8])!r}")
    try:
        db = read_db(text)
    except (MMError, ValueError, IndexError) as e:
        return out + [f"the database does not read: {e}"]
    try:
        decoded = proofs(text, db)
    except MMError as e:
        return out + syntax_problems(db) + [f"a proof does not decode: {e}"]
    pm_db = read_db(pm_text)
    pm_theorems = {lab for lab in pm_db.order if pm_db.labels[lab].kind == "$p"}
    pm_floats = {lab for lab, a in pm_db.labels.items() if isinstance(a, tuple) and a[0] == "f"}
    # 3. every $f, $a and $p is accounted for
    for lab, a in db.labels.items():
        if isinstance(a, tuple) and a[0] == "f":
            tc, v = a[1], a[2]
            if tc not in SUFFIX:
                out.append(f"{lab}: $f of an unknown typecode {tc}")
            elif lab not in pm_floats and not suffix_ok(v, tc):
                out.append(f"{lab}: the variable {v} of sort {tc} lacks its sort's suffix {SUFFIX[tc]!r}")
    from_pm = {lab for lab in db.order if db.labels[lab].kind == "$a" and lab.startswith(("ax-", "df-"))}
    exported = added_labels(text) + part6_labels(text)      # the theorems compared with Lean's below
    part7 = set(star.labels(True))
    for lab in db.order:
        a = db.labels[lab]
        if a.kind == "$p":
            if lab not in pm_theorems and lab not in DERIVED and lab not in exported and lab not in part7:
                out.append(f"{lab}: a $p that is neither a pm.mm theorem, one added to Part 1, a lemma of Part "
                           f"5 nor a theorem of Part 6 or Part 7")
            continue
        classes = [c for c, ok in (("syntax", lab in SYNTAX), ("from PM", lab in from_pm),
                                   ("scaffolding", lab in SCAFFOLD)) if ok]
        if len(classes) != 1:
            out.append(f"{lab}: an $a in {len(classes)} of the lists syntax, from PM, scaffolding")
        if a.toks[0] != "|-" and lab not in SYNTAX:
            out.append(f"{lab}: a syntax axiom not in SYNTAX")
        if a.toks[0] == "|-" and lab in SYNTAX:
            out.append(f"{lab}: in SYNTAX but asserts |-")
    for lab in SYNTAX + SCAFFOLD + DERIVED:
        if lab not in db.labels:
            out.append(f"{lab}: listed but not in the file")
    # 2. from PM: Lean's statements
    if set(entries) != from_pm - set(star.JUDGMENTS):
        out.append(f"the ax- and df- labels are not those Lean prints: only in the file "
                   f"{sorted(from_pm - set(star.JUDGMENTS) - set(entries))}, only Lean's {sorted(set(entries) - from_pm)}")
    for lab in sorted(from_pm & set(entries)):
        a, e = db.labels[lab], entries[lab]
        hyps = [" ".join(m[2]) for m in a.essentials]
        if hyps != e["hyps"]:
            out.append(f"{lab}: hypotheses {hyps} are not Lean's {e['hyps']} ({e['lean']})")
        if " ".join(a.toks) != e["stmt"]:
            out.append(f"{lab}: statement {' '.join(a.toks)!r} is not Lean's {e['stmt']!r} ({e['lean']})")
        mv = a.variables()
        lean_vars = {t: k for t, k in e["vars"].items() if t in (e["stmt"] + " " + " ".join(e["hyps"])).split()}
        if mv != lean_vars:
            out.append(f"{lab}: variables and typecodes {sorted(mv.items())} are not Lean's {sorted(lean_vars.items())}")
        dv = sorted(tuple(sorted(p)) for p in a.dvs)
        ldv = sorted(tuple(sorted(p)) for p in e["dv"])
        if dv != ldv:
            out.append(f"{lab}: $d {dv} are not those Lean's binders give {ldv}")
        if bool(e["system"]) != (lab in REDUCIBILITY) or (e["system"] and e["system"] != ["S.red = true"]):
            out.append(f"{lab}: system flags {e['system']} (only ax-12.1 and ax-12.11 may need S.red = true)")
    out += syntax_problems(db)
    # 7. Part 6 and the theorems added to Part 1: each theorem's statement is Lean's, and its axiom trace has
    # reducibility exactly when Lean's statement needs the system to have it
    trace = axiom_traces(text, db)
    for lab in exported:
        a, e = db.labels.get(lab), thms.get(lab)
        if e is None or "fail" in e:
            out.append(f"{lab}: a theorem whose statement Lean does not print"
                       + (f" ({e['fail']})" if e else ""))
            continue
        hyps = [" ".join(m[2]) for m in a.essentials]
        if hyps != e["hyps"]:
            out.append(f"{lab}: hypotheses {hyps} are not Lean's {e['hyps']} ({e['lean']})")
        if " ".join(a.toks) != e["stmt"]:
            out.append(f"{lab}: statement {' '.join(a.toks)!r} is not Lean's {e['stmt']!r} ({e['lean']})")
        mv = a.variables()
        lean_vars = {t: k for t, k in e["vars"].items() if t in (e["stmt"] + " " + " ".join(e["hyps"])).split()}
        if mv != lean_vars:
            out.append(f"{lab}: variables and typecodes {sorted(mv.items())} are not Lean's {sorted(lean_vars.items())}")
        dv = sorted(tuple(sorted(p)) for p in a.dvs)
        ldv = sorted(tuple(sorted(p)) for p in e["dv"])
        if dv != ldv:
            out.append(f"{lab}: $d {dv} are not those Lean's binders give {ldv}")
        red = sorted(trace[lab] & REDUCIBILITY_RULES)
        if bool(red) != bool(e["system"]) or (e["system"] and e["system"] != ["Reducibility S"]):
            out.append(f"{lab}: its axiom trace has {red or 'no reducibility'}, but Lean's statement needs "
                       f"{e['system'] or 'nothing of the system'}")
    out += star.problems(db, True)                          # 10
    printed = {e["lean"] for e in entries.values()}
    for c in ctors:
        if c not in printed and c not in LEFT_OUT:
            out.append(f"the constructor {c} of PM.QThm is neither in the base nor left out by name")
    # 4. no term of an atomic sort but a variable
    out += term_builders(db, ATOMIC)
    # 5. scaffolding asserts no formula
    for lab in SCAFFOLD:
        a = db.labels.get(lab)
        if not a or lab == "cv-mp":
            continue
        for toks in [a.toks] + [m[2] for m in a.essentials]:
            if toks[:2] != ["|-", "["] or toks[-1] != "]" or "=Df" not in toks:
                out.append(f"{lab}: scaffolding that is not a judgment: {' '.join(toks)}")
    for lab in db.order:
        a = db.labels[lab]
        if a.kind == "$a" and lab not in SCAFFOLD and lab not in from_pm and a.toks[0] == "|-":
            out.append(f"{lab}: an assertion outside the lists")
    # 8. no judgment is put in for a formula variable
    for lab, labs in cited(text, db).items():
        if "wdf" in labs:
            out.append(f"{lab}: its proof puts a judgment in for a formula variable (it builds one with wdf)")
    # 9. each proof of Part 6 cites what its Lean proof term cites
    if trees is None:
        out.append("the reader's trees are missing, so the proofs' citations are not compared")
    else:
        out += citation_problems(db, decoded, trees)
        read = {t["label"] for t in trees}
        out += [f"{lab}: a theorem of Part 6 the reader does not read" for lab in part6_labels(text) if lab not in read]
    # 6. identity only in *13.01 (a theorem of Part 6 may state it: it is proved, not assumed)
    for lab in db.order:
        a = db.labels[lab]
        if lab in exported or lab in part7:
            continue
        if "=" in a.toks or any("=" in m[2] for m in a.essentials):
            if lab not in IDENTITY_OK:
                out.append(f"{lab}: mentions the sign of identity =, which only *13.01 may")
    return out


def cited(text, db):
    """For each $p, the assertions its proof uses: the proof is decoded, and a label that its list names and
    no step uses is not counted."""
    return {lab: {x for x in p.used() if isinstance(db.labels[x], Assertion)} for lab, p in proofs(text, db).items()}


def axiom_traces(text, db):
    """For each $p, the `$a |-` its proof rests on, through every $p it cites."""
    cites = cited(text, db)
    memo = {}

    def tr(lab):
        if lab in memo:
            return memo[lab]
        memo[lab] = set()
        out = set()
        for c in cites.get(lab, ()):
            if db.labels[c].kind == "$a":
                if db.labels[c].toks[0] == "|-":
                    out.add(c)
            else:
                out |= tr(c)
        memo[lab] = out
        return out
    sys.setrecursionlimit(max(10000, sys.getrecursionlimit()))
    return {lab: tr(lab) for lab in cites}


# ------------------------------------------------------------------------------------------------
# planted copies (tests/test_pm_ramified.py)
# ------------------------------------------------------------------------------------------------
def probe(text, label, stmt, step, hyps=(), dvs=()):
    """`text` with one theorem appended, its proof built from `step`."""
    return text + "\n" + proved_block(text, label, stmt, hyps, step, dvs=dvs)


def plant(kind, text):
    """A copy of `text` with one fault (or its control, `…-control`): verifier plants (a proof the
    verifiers must reject, its control one they must accept) and statement plants (the checks above must
    fail; the verifiers may accept, as for axiom-dv-off)."""
    if kind in ("missing-dv", "missing-dv-control"):
        # *10.11 cited with its y free in ph: rejected without $d y ph
        return probe(text, "pr-dv", "|- ( all ph )", Step("ax-10.11", [Hyp("pr-dv.1")]),
                     hyps=[("pr-dv.1", "|- ( ph y )")], dvs=[("y", "ph")] if kind.endswith("control") else [])
    if kind in ("capture", "capture-control"):
        # beta passing under a quantifier over the variable put in: ( ( \ x . ( all ( \ y . ( ph x ) ) ) ) y )
        # would become (y).phi y, which is false; cv-ball00's $d y z forbids it
        z = "z" if kind.endswith("control") else "y"
        stmt = f"|- [ ( ( \\ x . ( all ( \\ {z} . ( ph x ) ) ) ) y ) =Df ( all ( \\ {z} . ( ( \\ x . ( ph x ) ) y ) ) ) ]"
        dvs = [("x", "z"), ("y", "z")] if z == "z" else [("x", "y")]
        return probe(text, "pr-cap", stmt, Step("cv-ball00", x="x", y="y", z=z, p="( ph x )"), dvs=dvs)
    if kind in ("arity", "arity-control"):
        # *10.1 cited with a function of two individuals where one of one is expected: refused by sorts
        ok = probe(text, "pr-ar", "|- ( ( all ph ) -> ( ph y ) )", Step("ax-10.1", ph="ph", y="y"))
        if kind.endswith("control"):
            return ok
        i = ok.rindex("pr-ar $p")
        return ok[:i] + ok[i:].replace("( all ph )", "( all ph2 )").replace("( ph y )", "( ph2 y )") \
            .replace("v.ph ", "v.ph2 ", 1)
    if kind == "changed-axiom":
        return _replace_once(text, "-> ( p \\/ ( all ph ) ) ) $.", "-> ( ( all ph ) \\/ p ) ) $.")
    if kind == "axiom-dv-off":
        return _replace_once(text, "${ $d x p $. $d x ph $.\n  ax-10.12 $a", "${ $d x p $.\n  ax-10.12 $a")
    if kind == "assumed-13.101":
        return text + "\n${ $d ph! ps $. ax-13.101 $a |- ( ( x = y ) -> ( ( ps x ) -> ( ps y ) ) ) $. $}\n"
    if kind == "scaffolding-asserts":
        return _replace_once(text, "cv-bsh0 $a |- [ ( ( \\ x . ( all ( \\ x . p ) ) ) y ) =Df ( all ( \\ x . p ) ) ] $.",
                             "cv-bsh0 $a |- ( ( ( ph x ) <-> ( ph y ) ) -> ( ph y ) ) $.")
    if kind == "identity-in-scaffolding":
        return _replace_once(text, "cv-bapp0 $a |- [ ( ( \\ x . ( f! x ) ) y ) =Df ( f! y ) ] $.",
                             "cv-bapp0 $a |- [ ( ( \\ x . ( f! x ) ) y ) =Df ( f! y ) ] $.\n"
                             "cv-bad $a |- [ ( x = y ) =Df ( y = x ) ] $.")
    if kind == "predicative-term":
        return _replace_once(text, "tap3 $a ab00 ( ph3 x ) $.", "tap3 $a ab00 ( ph3 x ) $.\ntbad $a p1 ( \\ x . p ) $.")
    if kind == "predicative-application":
        return _replace_once(text, "tap3 $a ab00 ( ph3 x ) $.", "tap3 $a ab00 ( ph3 x ) $.\ntbad $a p1 ( f!! y ) $.")
    if kind == "syntax-dv":
        # a function of f!! no longer applied to a variable it contains: no proof here needs it, so every verifier accepts
        return _replace_once(text, "wap-p2 $a wff ( ph'' x!! ) $.", "${ $d ph'' x!! $.\n  wap-p2 $a wff ( ph'' x!! ) $. $}")
    if kind == "syntax-hypothesis":
        return _replace_once(text, "wfiff-p1 $a wff ( fiff ph' ps' ) $.",
                             "${ wfiff-p1.1 $e |- ( all ph' ) $.\n  wfiff-p1 $a wff ( fiff ph' ps' ) $. $}")
    if kind == "syntax-sort":
        # the sign of *10.03 between a function of a predicative function and one of an individual
        return _replace_once(text, "wfiff-p1 $a wff ( fiff ph' ps' ) $.", "wfiff-p1 $a wff ( fiff ph' ps ) $.")
    if kind == "citation-drift":
        # *9.2 cites *10.1 as a primitive proposition where the Lean term cites the theorem PM.q10_1
        return _replace_in(text, "q9_2", "( q10_1 )", "( ax-10.1 )")
    if kind == "false-judgment-rule":
        # cv-ball00 without its $d y z: beta may pass under a quantifier over the variable put in
        return _replace_once(text, "${ $d x z $. $d y z $.\n  cv-ball00 $a", "${ $d x z $.\n  cv-ball00 $a")
    if kind == "unused-label":
        # *9.2's proof lists *12.1 and no step uses it: its axiom trace must not have it
        return _replace_in(text, "q9_2", "( q10_1 )", "( q10_1 ax-12.1 )")
    if kind == "changed-theorem":
        # an exported statement changed: q13_101 with its consequent's two sides exchanged
        return _replace_once(text, "q13_101 $p |- ( ( x = y ) -> ( ( ps x ) -> ( ps y ) ) ) $=",
                             "q13_101 $p |- ( ( x = y ) -> ( ( ps y ) -> ( ps x ) ) ) $=")
    if kind == "changed-12.11":
        # *12.11 with the predicative function's two arguments exchanged: true of the converse, not Lean's
        return _replace_once(text, "q12_11 $p |- ( ex ( \\ f!! . ( fiff2 ph2 ( \\ x . ( \\ y . ( f!! x y ) ) ) ) ) ) $=",
                             "q12_11 $p |- ( ex ( \\ f!! . ( fiff2 ph2 ( \\ x . ( \\ y . ( f!! y x ) ) ) ) ) ) $=")
    if kind in ("theorem-dv-dropped", "theorem-dv-off"):
        # q10_12's $d x ph (Lean's binder gives it) removed; with theorem-dv-off also the rule's (axiom-dv-off),
        # so that no proof needs it and every verifier accepts the copy
        i = text.index("\n  q10_12 $p ") + 1
        j = text.rindex("${", 0, i)
        out = text[:j] + _replace_once(text[j:i], "  $d ph x $.\n", "") + text[i:]
        return plant("axiom-dv-off", out) if kind == "theorem-dv-off" else out
    if kind == "changed-added":
        # a theorem added to Part 1 changed: *4.71 with its product's factors exchanged
        return _replace_once(text, "t4_71 $p |- ( ( p -> q ) <-> ( p <-> ( p /\\ q ) ) ) $=",
                             "t4_71 $p |- ( ( p -> q ) <-> ( p <-> ( q /\\ p ) ) ) $=")
    if kind == "without-reducibility":
        return without_reducibility(text)
    if kind == "without-12.1":
        return _cut(text, "ax-12.1")
    if kind in ("wrong-rule", "wrong-rule-control"):
        if kind.endswith("control"):
            return text
        lab, old, new = wrong_rule_target(text)
        i = text.index("$=", text.index(f"\n  {lab} $p "))
        j = text.index(")", i)
        head = text[i:j + 1]
        if f" {old} " not in head:
            raise SystemExit(f"plant: {old} is not among the labels of {lab}'s proof")
        return text[:i] + head.replace(f" {old} ", f" {new} ", 1) + text[j + 1:]
    if kind == "judgment-put-in":
        # *1.2 at a judgment: a proof every verifier accepts and no formula of PM or Lean answers to
        return probe(text, "pr-jdg", "|- ( ( [ q =Df q ] \\/ [ q =Df q ] ) -> [ q =Df q ] )",
                     Step("ax-taut", p="[ q =Df q ]"))
    if kind == "part1-drift":
        return _replace_once(text, "ax-perm $a |- ( ( p \\/ q ) -> ( q \\/ p ) ) $.",
                             "ax-perm $a |- ( ( p \\/ q ) -> ( p \\/ p ) ) $.")
    raise SystemExit(f"unknown plant {kind}")


def _replace_in(text, label, old, new):
    """`text` with `old` in the proof of `label` (named there once) replaced."""
    i = text.index("$=", text.index(f"\n  {label} $p "))
    j = text.index("$.", i)
    return text[:i] + _replace_once(text[i:j], old, new) + text[j:]


def wrong_rule_target(text):
    """(theorem, rule, wrong rule): the first theorem of Part 6 whose proof cites ✱1·3 (ax-add) or ✱1·4
    (ax-perm) and not the other; its plant cites the other in its place, a rule of the same frame (p, q)."""
    p6 = text[text.index(MARK[6]):]
    for m in re.finditer(r"(?m)^  (\S+) \$p [^$]*\$=\s*\(([^)]*)\)", p6):
        labs = m.group(2).split()
        for a, b in (("ax-add", "ax-perm"), ("ax-perm", "ax-add")):
            if a in labs and b not in labs:
                return m.group(1), a, b
    raise SystemExit("plant: no theorem of Part 6 cites ax-add or ax-perm alone")


def _cut(text, label):
    """`text` without the statement `label` of Part 3 or Part 6, its comment and its block."""
    m = re.search(rf"(?ms)^\$\( {re.escape(label)}: .*?\$\}}\n", text)
    if not m or f" {label} $" not in m.group(0).replace("\n", " ") or m.group(0).count("$}") != 1:
        raise SystemExit(f"no block of {label} to cut")
    return text[:m.start()] + text[m.end():]


def without_reducibility(text):
    """The file without ✱12·1 and ✱12·11 and without the theorems that rest on them."""
    db = read_db(text)
    trace = axiom_traces(text, db)
    for lab in [t for t in db.order if trace.get(t, set()) & REDUCIBILITY_RULES] + sorted(REDUCIBILITY_RULES):
        text = _cut(text, lab)
    return text


VERIFIER_PLANTS = ["missing-dv", "capture", "arity", "wrong-rule"]
STATEMENT_PLANTS = ["changed-axiom", "axiom-dv-off", "assumed-13.101", "scaffolding-asserts",
                    "identity-in-scaffolding", "predicative-term", "part1-drift", "changed-theorem",
                    "theorem-dv-dropped", "theorem-dv-off", "changed-12.11", "changed-added", "judgment-put-in",
                    "predicative-application", "syntax-dv", "syntax-hypothesis", "syntax-sort", "citation-drift"]
# changes that `problems` accepts: a label no step uses, which must not enter the axiom trace, and a false
# judgment rule, which ramified_sound.py and ramified_models.py must refuse
UNSEEN_PLANTS = ["unused-label", "false-judgment-rule"]
CUTS = ["without-reducibility", "without-12.1"]      # the file without an axiom (the boundary of *13.101)
PLANTS = (VERIFIER_PLANTS + [k + "-control" for k in VERIFIER_PLANTS] + STATEMENT_PLANTS + UNSEEN_PLANTS
          + CUTS)


def _replace_once(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"plant: expected one {old!r}, found {text.count(old)}")
    return text.replace(old, new)


# ------------------------------------------------------------------------------------------------
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true")
    sub = ap.add_subparsers(dest="cmd")
    c = sub.add_parser("check-file")
    c.add_argument("file")
    c.add_argument("--lean-json")
    lj = sub.add_parser("lean-json")
    lj.add_argument("--out", required=True)
    pl = sub.add_parser("plant")
    pl.add_argument("kind", choices=PLANTS)
    pl.add_argument("--out", required=True)
    pl.add_argument("--db", default=str(OUT))
    args = ap.parse_args(argv)
    if args.cmd and args.check:
        ap.error("--check takes no subcommand")
    pm_text = PM_MM.read_text(encoding="utf-8")
    if args.cmd == "lean-json":
        text = OUT.read_bytes().decode("utf-8") if OUT.exists() else ""
        out = lean_output(added_labels(text) + part6_labels(text)) + tree_line(run_reader())
        parse_lean(out)
        pathlib.Path(args.out).write_text(out, encoding="utf-8")
        return 0
    if args.cmd == "plant":
        text = pathlib.Path(args.db).read_bytes().decode("utf-8")
        pathlib.Path(args.out).write_bytes(plant(args.kind, text).encode("utf-8"))
        return 0
    if args.cmd == "check-file":
        text = pathlib.Path(args.file).read_bytes().decode("utf-8")
        lean = (parse_lean(pathlib.Path(args.lean_json).read_text(encoding="utf-8")) if args.lean_json
                else run_lean(added_labels(text) + part6_labels(text)))
        bad = problems(text, lean, pm_text)
        for b in bad:
            print(f"FAIL {b}")
        print(f"pm_ramified {__version__}: {args.file}: {len(bad)} problem(s)")
        return 1 if bad else 0
    lake_build()
    reader = run_reader()
    added = added_theorems(pm_text, vol1())
    lean = parse_lean(lean_output([lab for lab, _ in added] + [t["label"] for t in reader["theorems"]])
                      + tree_line(reader))
    text, report = build_text(added, reader, lean[2])
    bad = problems(text, lean, pm_text) + unexpected(report)
    for b in bad:
        print(f"FAIL {b}")
    summary = export_summary(report) + (f", {len(added)} added to Part 1" if added else "")
    if args.check:
        on_disk = OUT.read_bytes().decode("utf-8") if OUT.exists() else None
        if on_disk != text:
            print(f"FAIL {OUT.relative_to(ROOT)} is not what pm_ramified.py {__version__} writes; regenerate")
            bad.append("stale")
        print(f"pm_ramified {__version__}: {len(lean[0])} statements from PM and {summary}, checked against "
              f"Lean; {len(bad)} problem(s)")
        return 1 if bad else 0
    if bad:
        print("not written")
        return 1
    OUT.write_bytes(text.encode("utf-8"))
    print(f"pm_ramified {__version__}: wrote {OUT.relative_to(ROOT)} ({len(lean[0])} statements from PM and "
          f"{summary}, checked against Lean)")
    for lab, (state, why) in sorted(report.items()):
        if state != "written":
            print(f"not written: {lab}: {why}")
    return 0


def roots():
    return [ln.strip()[3:] for ln in ROOTS.read_text(encoding="utf-8").splitlines()
            if ln.strip() and not ln.startswith("#")]


def export_summary(report):
    written = [lab for lab, (state, _) in report.items() if state == "written"]
    rs = roots()
    return (f"{len(written)} of the {len(report)} theorems the reader reads, {sum(r in written for r in rs)} of "
            f"the {len(rs)} roots")


if __name__ == "__main__":
    sys.exit(main())

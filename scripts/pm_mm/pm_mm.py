#!/usr/bin/env python3
"""pm.mm: Principia Mathematica ✱1–✱5 as a Metamath database, exported from the Lean derivations.

    scripts/pm_mm/pm_mm.py                  build: lake build, run the Lean exporter, write the outputs
    scripts/pm_mm/pm_mm.py --check          the same in memory; exit 1 if a committed output differs
    scripts/pm_mm/pm_mm.py --from-json F    use an export already made (F = the exporter's JSON); the header
                                            then names no source digest and no source commit. With --check
                                            it exits 1 before anything is built: F's sources are not known,
                                            so it cannot show that the committed outputs are up to date
    scripts/pm_mm/pm_mm.py --keep-json F    also write the exporter's JSON to F (refused with --check, exit
                                            2: --check writes none of the outputs and no JSON)
    scripts/pm_mm/pm_mm.py --check --no-lean-statements
                                            --check without the Lean check of the statements. Without
                                            --check, --no-lean-statements is refused (exit 2): every output
                                            written has had its statements checked
    --from-json, --keep-json and --no-lean-statements are refused (exit 2) with audit, plant and sources,
    and --check with audit and plant, before anything is read or written.
    scripts/pm_mm/pm_mm.py audit --metamath BIN [--knife BIN] [--db FILE]
                                            per theorem, the axioms metamath.exe (and metamath-knife) find,
                                            against data/pm_mm_index.json; exit 1 on a disagreement
    scripts/pm_mm/pm_mm.py sources --html pg78050-images.html
                                            re-read the quotations of data/pm_mm_sources.json from the
                                            transcription; with --check, exit 1 if they differ
    scripts/pm_mm/pm_mm.py --version

Outputs (docs/PM_MM.md says what they are and what is trusted):
    metamath/pm.mm            the database
    metamath/pm-unfolded.mm   the same theorems and proofs with every definition unfolded: only -. and v,
                              *1.1 and *1.2-*1.6, no definitional step (written from the same proof trees)
    data/pm_mm_index.json     every $a and $p: its PM number and reference, Lean name, axioms used; the
                              commit the sources were taken from; each database's assumptions
    docs/PM_MM_INDEX.md       the same as tables

Step 1 is scripts/pm_mm/ExportDerivations.lean, which reads each theorem's proof term from Lean's
environment and writes it as a tree of the steps the term is made of (rules of PM.Thm, references to
other theorems, hypotheses, casts). Step 2, here, writes each tree as a Metamath proof, one Metamath step
for each node, and adds the definitional steps where the kernel used a definition (✱1·01, ✱3·01, ✱4·01)
silently: when the formula a node proves and the formula its use requires differ, they must be equal
once the three definitions are unfolded, and the step between them is written out from the definitions.
The exporter searches for nothing. A theorem with a node that does not fit is not exported (listed with
the reason, as is every theorem citing it); a failed check of the exporter's own output (term_match, on
the proof tree and again on each proof as written in both databases, judgment_free, and the unfolding of a
proof for pm-unfolded.mm) stops the run. Before anything is written, Lean checks each $p of both databases
with its $e hypotheses, each ax- statement and pm.mm's df- statements against the Lean declaration each
names, in both directions (`check_statements`). The syntax statements ($f, formula building, wdf) and the
cv- statements have no Lean counterpart: they are fixed text of this file, each $a is classified in the
index, every $f must be `wff <variable>` (`parse_mm_db`), and pm-unfolded.mm has none of them but wn, wo
and the $f. If a file the export reads changes while it runs, the run stops. Python standard library only.
"""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

VERSION = "0.3.1"
RELEASED = "2026-11-29"

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
LEAN_FILE = ROOT / "scripts" / "pm_mm" / "ExportDerivations.lean"
ROOTS_FILE = ROOT / "data" / "pm_mm_roots.txt"
SOURCES_FILE = ROOT / "data" / "pm_mm_sources.json"
VOL1 = ROOT / "data" / "vol1.jsonl"
EXPORT_NAMES = ROOT / "data" / "export_names.json"
OUT_MM = ROOT / "metamath" / "pm.mm"
OUT_UNFOLDED = ROOT / "metamath" / "pm-unfolded.mm"
OUT_INDEX = ROOT / "data" / "pm_mm_index.json"
OUT_DOC = ROOT / "docs" / "PM_MM_INDEX.md"
# The Lean modules the exporter imports, in import order (their sources are hashed into the header).
MODULES = ["PM.Basic", "PM.Statements", "PM.Replay", "PM.Derived", "PM.Replay2", "PM.Complete"]
GUTENBERG_SHA256 = "080479efccf705a165c5c7699ea1c66d239c7d639db0a6c12e8a2087ebf44ec9"
# metamath.exe's closing line after `verify proof *`. At the pinned commit it exits 0 whatever it finds and
# prints this line even after an error in a proof, so a run is read as complete only with exit 0, this line,
# and no line starting with `?` (`?Error`, `?Warning`, `?Sorry, couldn't open the file`). The line must be a
# line of its own, as src/mmcmds.c prints it ("... verified in %1.2f s." or, without a clock, "...
# verified."), not text inside another line (an echoed file name).
METAMATH_DONE = "All proofs in the database were verified"
METAMATH_DONE_LINE = re.compile(r"(?m)^All proofs in the database were verified(?: in \d+\.\d\d s)?\.$")
# mmverify.py's line on an accept (with -v 1), likewise a line of its own.
MMVERIFY_OK_LINE = re.compile(r"(?m)^No errors were found\.$")

# ---------------------------------------------------------------------------------------------- logging
LEVELS = {"debug": 10, "info": 20, "warn": 30, "error": 40}
LOG_LEVEL = LEVELS.get(os.environ.get("PM_MM_LOG_LEVEL", "info"), 20)


def log(level, msg):
    """Timestamped, leveled log line to stderr; `error` always prints."""
    if LEVELS[level] >= LOG_LEVEL or level == "error":
        ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        print(f"{ts} {level.upper():5} pm_mm: {msg}", file=sys.stderr)


class ExportError(Exception):
    """Raised in `build`'s step for one theorem: the theorem cannot be exported faithfully, and it is listed
    as not exported, with this reason. Raised anywhere else, it stops the run (exit 2)."""


class ExporterBug(Exception):
    """A check of the exporter's own output failed: the run stops (exit 2)."""


# ---------------------------------------------------------------------------------------------- formulas
# A formula is a tuple: ("v", name) | ("neg", a) | ("or", a, b) | ("imp", a, b) | ("and", a, b)
# | ("iff", a, b) | ("df", a, b), the last for pm.mm's judgment [ a =Df b ] (scaffolding, never in a
# formula exported from Lean).
ARITY = {"neg": 1, "or": 2, "imp": 2, "and": 2, "iff": 2}
DEFINED = {"imp", "and", "iff"}
SYNTAX_LABEL = {"neg": "wn", "or": "wo", "imp": "wi", "and": "wa", "iff": "wb", "df": "wdf"}
GREEK = {"φ": "ph", "ψ": "ps", "χ": "ch", "θ": "th", "τ": "ta", "η": "et", "ζ": "ze", "σ": "si",
         "ρ": "rh", "μ": "mu", "λ": "la", "κ": "ka", "α": "al", "β": "be", "γ": "ga", "δ": "de",
         "ε": "ep", "Γ": "Ga", "₀": "0", "₁": "1", "₂": "2", "₃": "3", "₄": "4", "'": "'"}
CONSTANTS = ["(", ")", "-.", "\\/", "->", "/\\", "<->", "[", "]", "=Df", "wff", "|-"]


def var_token(name):
    """A Lean binder name as a Metamath variable (printable ASCII, no `$`)."""
    out = "".join(GREEK.get(ch, ch) for ch in name)
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", out) or out in CONSTANTS:
        raise ExportError(f"binder name {name!r} has no Metamath variable")
    return out


def read_formula(j):
    """The exporter's JSON formula as a tuple."""
    if "v" in j:
        return ("v", var_token(j["v"]))
    if "atom" in j:
        raise ExportError(f"a propositional constant F.var {j['atom']!r}: not a schema, not exported")
    c, args = j["c"], j["a"]
    if ARITY.get(c) != len(args):
        raise ExportError(f"connective {c} with {len(args)} arguments")
    return (c,) + tuple(read_formula(a) for a in args)


def unfold1(f):
    """One step of ✱1·01, ✱3·01 or ✱4·01 at the head."""
    c = f[0]
    if c == "imp":
        return ("or", ("neg", f[1]), f[2])
    if c == "and":
        return ("neg", ("or", ("neg", f[1]), ("neg", f[2])))
    if c == "iff":
        return ("and", ("imp", f[1], f[2]), ("imp", f[2], f[1]))
    raise ValueError(f)


def prim(f):
    """The formula with every defined sign unfolded: in ∼ and ∨ only."""
    if f[0] == "v":
        return f
    if f[0] in DEFINED:
        return prim(unfold1(f))
    return (f[0],) + tuple(prim(a) for a in f[1:])


def mm(f):
    """A formula as Metamath tokens."""
    c = f[0]
    if c == "v":
        return f[1]
    if c == "neg":
        return f"-. {mm(f[1])}"
    op = {"or": "\\/", "imp": "->", "and": "/\\", "iff": "<->", "df": "=Df"}[c]
    if c == "df":
        return f"[ {mm(f[1])} =Df {mm(f[2])} ]"
    return f"( {mm(f[1])} {op} {mm(f[2])} )"


def fvars(f, acc=None):
    acc = [] if acc is None else acc
    if f[0] == "v":
        if f[1] not in acc:
            acc.append(f[1])
    else:
        for a in f[1:]:
            fvars(a, acc)
    return acc


def subst(f, s):
    if f[0] == "v":
        return s[f[1]]
    return (f[0],) + tuple(subst(a, s) for a in f[1:])


def show(f):
    return mm(f)


# ---------------------------------------------------------------------------------------------- the base
# What pm.mm asserts before the theorems. Each entry: label, kind, Metamath statement (hypotheses, then
# conclusion), and where it comes from. `pm` entries are traced to PM's text in data/pm_mm_sources.json
# and data/vol1.jsonl; `scaffold` entries are not in PM and say why they are there.
P, Q, R, S = ("v", "p"), ("v", "q"), ("v", "r"), ("v", "s")


def imp(a, b):
    return ("imp", a, b)


def disj(a, b):
    return ("or", a, b)


def neg(a):
    return ("neg", a)


def dfj(a, b):
    return ("df", a, b)


# Syntax axioms: (label, typecode-wff formula over p, q)
SYNTAX = [("wn", neg(P)), ("wo", disj(P, Q)), ("wi", imp(P, Q)), ("wa", ("and", P, Q)),
          ("wb", ("iff", P, Q)), ("wdf", dfj(P, Q))]
# Logical axioms: label -> (hypotheses, conclusion)
AXIOMS = {
    "ax-mp": ([P, imp(P, Q)], Q),
    "ax-taut": ([], imp(disj(P, P), P)),
    "ax-add": ([], imp(Q, disj(P, Q))),
    "ax-perm": ([], imp(disj(P, Q), disj(Q, P))),
    "ax-assoc": ([], imp(disj(P, disj(Q, R)), disj(Q, disj(P, R)))),
    "ax-sum": ([], imp(imp(Q, R), imp(disj(P, Q), disj(P, R)))),
    "df-imp": ([], dfj(imp(P, Q), disj(neg(P), Q))),
    "df-and": ([], dfj(("and", P, Q), neg(disj(neg(P), neg(Q))))),
    "df-iff": ([], dfj(("iff", P, Q), ("and", imp(P, Q), imp(Q, P)))),
    "cv-refl": ([], dfj(P, P)),
    "cv-sym": ([dfj(P, Q)], dfj(Q, P)),
    "cv-trans": ([dfj(P, Q), dfj(Q, R)], dfj(P, R)),
    "cv-neg": ([dfj(P, Q)], dfj(neg(P), neg(Q))),
    "cv-or": ([dfj(P, Q), dfj(R, S)], dfj(disj(P, R), disj(Q, S))),
    "cv-mp": ([P, dfj(P, Q)], Q),
}
# The Lean constructor of PM.Thm for each rule the exporter names, and its formula binders in order.
RULES = {"mp": ("ax-mp", ["p", "q"]), "taut": ("ax-taut", ["p"]), "add": ("ax-add", ["p", "q"]),
         "perm": ("ax-perm", ["p", "q"]), "assoc": ("ax-assoc", ["p", "q", "r"]),
         "sum": ("ax-sum", ["p", "q", "r"])}
# Which PM item each `ax-`/`df-` statement renders, and the Lean declaration that is the same thing. PM's
# name for an item, where it has one, comes from data/naming/pm_names.json (PM's own list of propositions
# referred to by names, in the transcription).
PM_ITEMS = {
    "ax-mp": ("*1.1", "PM.Thm.mp"), "ax-taut": ("*1.2", "PM.Thm.taut"), "ax-add": ("*1.3", "PM.Thm.add"),
    "ax-perm": ("*1.4", "PM.Thm.perm"), "ax-assoc": ("*1.5", "PM.Thm.assoc"), "ax-sum": ("*1.6", "PM.Thm.sum"),
    "df-imp": ("*1.01", "PM.F.imp"), "df-and": ("*3.01", "PM.F.and"), "df-iff": ("*4.01", "PM.F.iff"),
}
PM_NAMES = ROOT / "data" / "naming" / "pm_names.json"
SCAFFOLD_WHY = {
    "wn": "syntax: -. p is a wff. PM's counterpart is *1.7 (if p is an elementary proposition, ~p is one), "
          "a primitive proposition about which signs are propositions; Metamath states formation as syntax "
          "axioms, which a proof cites where it builds a formula with that sign (one that substitutes only "
          "variables, as t2_07's does, cites none)",
    "wo": "syntax: ( p \\/ q ) is a wff. PM's counterpart is *1.71 (if p and q are elementary propositions, "
          "p v q is one); stated as a syntax axiom, as for wn",
    "wi": "syntax for the defined sign of *1.01, so that statements can be written as PM writes them; "
          "it asserts nothing (a wff-builder), and df-imp says what it abbreviates",
    "wa": "syntax for the defined sign of *3.01 (PM's dot), as for wi; df-and says what it abbreviates",
    "wb": "syntax for the defined sign of *4.01, as for wi; df-iff says what it abbreviates",
    "wdf": "syntax of the judgment [ A =Df B ], 'A and B are the same formula once the definitions are "
           "unfolded'. Metamath has no definitions and no definitional equality; PM's definitions are "
           "rules about the symbolism ('Df', p. 98). The judgment is the place where they are used",
    "cv-refl": "[ A =Df A ]: every formula is its own unfolding",
    "cv-sym": "a definition may be read in either direction",
    "cv-trans": "two replacements in a row are one",
    "cv-neg": "a replacement inside ~",
    "cv-or": "a replacement inside v (both sides at once)",
    "cv-mp": "a formula may be replaced by one with the same unfolding: what PM does silently whenever it "
             "uses a definition, and what Lean's kernel does by unfolding F.imp, F.and, F.iff. Without "
             "it no definition could be used",
}


def mand_vars(hyps, concl, order):
    """Metamath's mandatory variables of a frame, in the order of their $f statements."""
    seen = set()
    for f in hyps + [concl]:
        seen.update(fvars(f))
    return [v for v in order if v in seen]


# ---------------------------------------------------------------------------------------------- proofs
_INTERN = {}


class Node:
    """A step of a Metamath proof: a label applied to the proofs of its mandatory hypotheses. Equal
    steps (same label, equal sub-proofs) get the same `key`, an interned integer."""
    __slots__ = ("label", "kids", "key")

    def __init__(self, label, kids=()):
        self.label = label
        self.kids = tuple(kids)
        self.key = _INTERN.setdefault((label, tuple(k.key for k in self.kids)), len(_INTERN))


def syn(f):
    """The syntax proof that f is a wff."""
    if f[0] == "v":
        return Node(f"w.{f[1]}")
    return Node(SYNTAX_LABEL[f[0]], [syn(a) for a in f[1:]])


class Builder:
    """Writes Metamath proofs from the exporter's trees. `frames`: label -> (vars order, hyps, concl)."""

    def __init__(self, order):
        self.order = order
        self.frames = {}
        for lab, (hyps, concl) in AXIOMS.items():
            self.frames[lab] = (mand_vars(hyps, concl, order), hyps, concl)
        self.uses = {}        # label -> set of labels its proof cites directly

    def apply(self, label, sub, hyp_proofs):
        """A step citing `label` under the substitution `sub` (by variable), with proofs of its $e's."""
        vs, hyps, concl = self.frames[label]
        missing = [v for v in vs if v not in sub]
        if missing:
            raise ExportError(f"{label}: no substitution for {missing}")
        node = Node(label, [syn(sub[v]) for v in vs] + list(hyp_proofs))
        return node, subst(concl, sub), [subst(h, sub) for h in hyps]

    def df_step(self, f):
        """|- [ f =Df unfold1(f) ]."""
        lab = {"imp": "df-imp", "and": "df-and", "iff": "df-iff"}[f[0]]
        node, concl, _ = self.apply(lab, {"p": f[1], "q": f[2]}, [])
        assert concl == dfj(f, unfold1(f))
        return node

    def conv(self, y, x):
        """|- [ y =Df x ], for formulas with the same unfolding: unfold only where they differ."""
        if y == x:
            return self.apply("cv-refl", {"p": y}, [])[0]
        if y[0] == x[0] == "neg":
            return self.apply("cv-neg", {"p": y[1], "q": x[1]}, [self.conv(y[1], x[1])])[0]
        if y[0] == x[0] == "or":
            return self.apply("cv-or", {"p": y[1], "q": x[1], "r": y[2], "s": x[2]},
                              [self.conv(y[1], x[1]), self.conv(y[2], x[2])])[0]
        if y[0] in DEFINED:
            u = unfold1(y)
            return self.apply("cv-trans", {"p": y, "q": u, "r": x}, [self.df_step(y), self.conv(u, x)])[0]
        if x[0] in DEFINED:
            u = unfold1(x)
            back = self.apply("cv-sym", {"p": x, "q": u}, [self.df_step(x)])[0]
            return self.apply("cv-trans", {"p": y, "q": u, "r": x}, [self.conv(y, u), back])[0]
        raise ExportError(f"not the same formula after unfolding: {show(y)} and {show(x)}")

    def fit(self, node, have, want, where):
        """Use a proof of `have` where `want` is required (a definitional step if they differ)."""
        if have == want:
            return node, 0
        if prim(have) != prim(want):
            raise ExportError(f"{where}: the proof gives {show(have)}, its use requires {show(want)}, and "
                              "they differ after unfolding *1.01, *3.01, *4.01")
        return self.apply("cv-mp", {"p": have, "q": want}, [node, self.conv(have, want)])[0], 1

    def proof(self, j, thm, stats):
        """(node, conclusion) for one node of the exporter's tree, inside theorem `thm`."""
        if "hyp" in j:
            i = j["hyp"]
            return Node(f"{thm['label']}.{i + 1}"), thm["hyps"][i]
        if "rule" in j:
            label, binders = RULES[j["rule"]]
            fs = [read_formula(f) for f in j["f"]]
            if len(fs) != len(binders):
                raise ExportError(f"{thm['lean']}: rule {j['rule']} with {len(fs)} formulas")
            sub = dict(zip(binders, fs))
            kids = [self.proof(d, thm, stats) for d in j["d"]]
            _, concl, hyps = self.apply(label, sub, [])
            if len(kids) != len(hyps):      # before pairing them: zip would drop a surplus derivation
                raise ExportError(f"{thm['lean']}: {label} with {len(kids)} derivations, {len(hyps)} needed")
            fitted = []
            for (n, have), want in zip(kids, hyps):
                n2, k = self.fit(n, have, want, f"{thm['lean']}, {label}")
                stats["df_steps"] += k
                fitted.append(n2)
            stats["uses"].add(label)
            return self.apply(label, sub, fitted)[0], concl
        if "ref" in j:
            lean = j["ref"]
            label = label_of(lean)
            if label not in self.frames:
                raise ExportError(f"{thm['lean']} refers to {lean}, which is not (yet) exported")
            sub = {var_token(a["binder"]): read_formula(a["f"]) for a in j["f"]}
            kids = [self.proof(d, thm, stats) for d in j["d"]]
            vs, hyps, concl = self.frames[label]
            for v in vs:
                if v not in sub:
                    raise ExportError(f"{thm['lean']}: reference to {lean} without its binder {v}")
            want_hyps = [subst(h, sub) for h in hyps]
            if len(kids) != len(want_hyps):
                raise ExportError(f"{thm['lean']}: {lean} with {len(kids)} derivations, {len(want_hyps)} needed")
            fitted = []
            for (n, have), want in zip(kids, want_hyps):
                n2, k = self.fit(n, have, want, f"{thm['lean']}, {lean}")
                stats["df_steps"] += k
                fitted.append(n2)
            stats["uses"].add(label)
            return self.apply(label, sub, fitted)[0], subst(concl, sub)
        if "cast" in j:
            want = read_formula(j["cast"])
            n, have = self.proof(j["of"], thm, stats)
            n2, k = self.fit(n, have, want, f"{thm['lean']}, a cast")
            stats["df_steps"] += k
            stats["casts"] += 1
            return n2, want
        raise ExportError(f"{thm['lean']}: unknown node {sorted(j)}")


def judgment_free(root, frames):
    """No `ax-` step and no cited theorem is instantiated with a formula containing a judgment: then every
    judgment of the proof is a `df-`/`cv-` step (docs/PM_MM.md, the proof-level argument)."""
    seen, stack = set(), [root]
    while stack:
        n = stack.pop()
        if n.key in seen:
            continue
        seen.add(n.key)
        if n.label in frames and not n.label.startswith(("df-", "cv-")):
            for k in n.kids[:len(frames[n.label][0])]:
                if has_label(k, "wdf"):
                    raise ExporterBug(f"{n.label} is instantiated with a judgment")
        stack.extend(n.kids)


def has_label(n, label):
    return n.label == label or any(has_label(k, label) for k in n.kids)


def term_match(t, cited):
    """The rules and theorems the written proof cites, against those the Lean term names (`uses`, read by
    the Lean exporter from the term, and through inlined theorems `uses_via_inlined`). Equal, unless a
    theorem was inlined (a recursor's other branches name more): then the proof's must be among them."""
    core = {c for c in cited if not c.startswith(("df-", "cv-"))}
    rule_label = {f"PM.Thm.{r}": lab for r, (lab, _) in RULES.items()}

    def lab(n):
        return rule_label.get(n) or label_of(n)
    direct = {lab(n) for n in t["uses"]}
    via = {lab(n) for n in t["uses_via_inlined"]}
    if not t["inlined"]:
        if core != direct:
            raise ExporterBug(f"{t['name']}: the proof cites {sorted(core - direct)} that the Lean term does not "
                              f"name, and omits {sorted(direct - core)} that it does")
        return "equal"
    if not core <= direct | via:
        raise ExporterBug(f"{t['name']}: the proof cites {sorted(core - direct - via)} that the Lean term does not name")
    return "contained (inlined theorems)"


def cited_labels(root, statements):
    """The $a and $p labels a proof cites (syntax, $f and $e excluded), read off the proof itself."""
    seen, out, stack = set(), set(), [root]
    while stack:
        n = stack.pop()
        if n.key in seen:
            continue
        seen.add(n.key)
        if n.label in statements and n.label not in dict(SYNTAX):
            out.add(n.label)
        stack.extend(n.kids)
    return out


def written_citations(text):
    """{label: the $a and $p labels its proof, as written in the database `text`, refers to (syntax and $f
    labels excluded)}: read back from the text, not from the proof tree. A compressed proof's letters number
    the mandatory hypotheses first ($f of the variables of its $e and statement, in $v order, then its $e),
    then the labels in its parentheses, then the saved steps; only labels its letters refer to count."""
    toks = mm_tokens(text)
    variables, hyps_stack, out, i = [], [[]], {}, 0
    syntax = dict(SYNTAX)
    while i < len(toks):
        t = toks[i]
        if t == "$v":
            j = toks.index("$.", i)
            variables += toks[i + 1:j]
            i = j
        elif t == "${":
            hyps_stack.append([])
        elif t == "$}":
            hyps_stack.pop()
        elif i + 1 < len(toks) and toks[i + 1] == "$e":
            j = toks.index("$.", i)
            hyps_stack[-1].append(toks[i + 2:j])
            i = j
        elif i + 1 < len(toks) and toks[i + 1] == "$p":
            j = toks.index("$=", i)
            k = toks.index("$.", j)
            hyps = [h for frame in hyps_stack for h in frame]
            used = {x for f in hyps + [toks[i + 2:j]] for x in f}
            m = sum(1 for v in variables if v in used) + len(hyps)
            if toks[j + 1] != "(" or ")" not in toks[j + 1:k]:
                raise ExporterBug(f"{t}: its proof is not compressed")
            r = toks.index(")", j)
            labels, letters = toks[j + 2:r], "".join(toks[r + 1:k])
            if not re.fullmatch(r"[A-Z]*", letters):
                raise ExporterBug(f"{t}: its proof has letters outside A-Z")
            refs, n = set(), 0
            for ch in letters:
                if ch == "Z":
                    continue
                if ch >= "U":
                    n = n * 5 + ord(ch) - ord("U") + 1
                    continue
                n = n * 20 + ord(ch) - ord("A") + 1
                if m < n <= m + len(labels):
                    refs.add(labels[n - m - 1])
                n = 0
            out[t] = {x for x in refs if x not in syntax and not x.startswith("w.")}
            i = k
        i += 1
    return out


def check_written_citations(text, terms, name):
    """term_match on each theorem's proof as written in the database `text` (written_citations), for each
    exported theorem's Lean term in `terms` ({label: the exporter's JSON of the theorem}); ExporterBug if
    one differs, or if a theorem is missing."""
    written = written_citations(text)
    for lab, t in terms.items():
        if lab not in written:
            raise ExporterBug(f"{name}: no proof of {lab}")
        try:
            term_match(t, written[lab])
        except ExporterBug as e:
            raise ExporterBug(f"{name}, as written: {e}") from None


def label_of(lean):
    """The pm.mm label of a Lean theorem: its name without the `PM.` namespace."""
    if not lean.startswith("PM."):
        raise ExportError(f"{lean} is not in namespace PM")
    lab = lean[3:]
    if not re.fullmatch(r"[A-Za-z0-9_.-]+", lab):
        raise ExportError(f"{lean} has no Metamath label")
    return lab


# ---------------------------------------------------------------------------------------------- compression
def encode_num(n):
    """Metamath's compressed-proof number (1-based): A–T for the last digit, U–Y above it."""
    n -= 1
    s = chr(ord("A") + n % 20)
    n //= 20
    while n > 0:
        n -= 1
        s = chr(ord("U") + n % 5) + s
        n //= 5
    return s


def compress(root, mandatory):
    """A compressed proof: ( labels ) and the letters; a step used twice or more is saved (Z) once."""
    count = {}
    nodes = {}
    stack = [root]
    while stack:                       # in-degree in the DAG of distinct steps
        n = stack.pop()
        count[n.key] = count.get(n.key, 0) + 1
        if count[n.key] == 1:
            nodes[n.key] = n
            stack.extend(n.kids)
    labels = []
    seen = set()

    def collect(n):
        if n.key in seen:
            return
        seen.add(n.key)
        for k in n.kids:
            collect(k)
        if n.label not in mandatory and n.label not in labels:
            labels.append(n.label)
    sys.setrecursionlimit(max(10000, sys.getrecursionlimit()))
    collect(root)
    number = {lab: i + 1 for i, lab in enumerate(mandatory)}
    for i, lab in enumerate(labels):
        number[lab] = len(mandatory) + i + 1
    saved = {}
    out = []

    def emit(n):
        if n.key in saved:
            out.append(encode_num(saved[n.key]))
            return
        for k in n.kids:
            emit(k)
        out.append(encode_num(number[n.label]))
        if n.kids and count[n.key] > 1:
            out.append("Z")
            saved[n.key] = len(mandatory) + len(labels) + len(saved) + 1
    emit(root)
    return labels, "".join(out)


def wrap(words, width=100, indent="    "):
    lines, cur = [], indent
    for w in words:
        if len(cur) + len(w) + 1 > width and cur.strip():
            lines.append(cur.rstrip())
            cur = indent
        cur += w + " "
    if cur.strip():
        lines.append(cur.rstrip())
    return lines


def wrap_letters(s, width=96, indent="    "):
    return [indent + s[i:i + width] for i in range(0, len(s), width)]


def ascii_text(s):
    """Text for a Metamath comment: printable ASCII, no `$`."""
    table = {"✱": "*", "·": ".", "∼": "~", "∨": "v", "⊃": "->", "≡": "==", "⊢": "|-", "—": "--",
             "–": "-", "…": "...", "“": '"', "”": '"', "‘": "'", "’": "'", "Γ": "Gamma", "φ": "phi",
             "ψ": "psi", "∧": "/\\", "→": "->", "↔": "<->", "¬": "-.", "×": "x", "≠": "!="}
    out = "".join(table.get(ch, ch) for ch in s)
    out = "".join(ch if 32 <= ord(ch) < 127 else f"U+{ord(ch):04X}" for ch in out)
    out = out.replace("$", "(dollar)")
    return re.sub(r"\s+", " ", out).strip()


# ---------------------------------------------------------------------------------------------- PM metadata
def pm_number(lean, doc):
    """PM's number of a Lean theorem (`*2.02`), or None for a helper with no number. A `t…` theorem's
    docstring starts with its number; a disagreement stops the export."""
    m = re.fullmatch(r"PM\.(?:t|pm)(\d+)_(\d+)", lean)
    if not m:
        return None
    num = f"*{m.group(1)}.{m.group(2)}"
    dm = re.match(r"\s*(\*\d+\.\d+)\b", doc or "")
    if lean.startswith("PM.t") and (not dm or dm.group(1) != num):
        raise ExportError(f"{lean}: its docstring does not start with {num}: {doc[:40]!r}")
    return num


def load_vol1():
    rows = {}
    for line in VOL1.read_text(encoding="utf-8").splitlines():
        o = json.loads(line)
        rows.setdefault(o["id"], o)
    return rows


def load_export_names():
    by_lean = {}
    for e in json.loads(EXPORT_NAMES.read_text(encoding="utf-8")):
        by_lean.setdefault(e["lean"], e)
    return by_lean


# ---------------------------------------------------------------------------------------------- the Lean step
def source_files():
    """Every file the export reads (its outputs are not among them)."""
    files = [ROOT / (m.replace(".", "/") + ".lean") for m in MODULES]
    files += [LEAN_FILE, pathlib.Path(__file__).resolve(), ROOTS_FILE, SOURCES_FILE, VOL1, EXPORT_NAMES,
              PM_NAMES, ROOT / "lean-toolchain", ROOT / "lakefile.toml"]
    return files


def source_bytes():
    """The bytes of every file the export reads, as it reads them from the working tree: {path: bytes}.
    The source digest is computed from these bytes, and the source commit is named only if they are, byte
    for byte, that commit's blobs (no line-ending or other filter between them; .gitattributes keeps these
    files at LF line endings in every checkout)."""
    return {f.relative_to(ROOT).as_posix(): f.read_bytes() for f in source_files()}


def source_digest(files=None):
    files = source_bytes() if files is None else files
    h = hashlib.sha256()
    for rel, data in files.items():
        h.update(rel.encode() + b"\0" + data + b"\0")
    return h.hexdigest()


def git(*args, raw=False):
    """git's output (stripped text, or the raw bytes with raw=True); ExportError if it fails."""
    p = subprocess.run(["git", "-C", str(ROOT)] + list(args), capture_output=True)
    if p.returncode != 0:
        err = p.stderr.decode("utf-8", "replace").strip()[-300:]
        raise ExportError(f"git {' '.join(args)} failed (rc {p.returncode}): {err}")
    return p.stdout if raw else p.stdout.decode("utf-8").strip()


def source_commit(files=None):
    """(commit, None) for the last commit that changed a file the export reads, when every one of those
    files is, in the working tree, byte for byte its blob at that commit (`files`: source_bytes()); else
    (None, why). The outputs are not among those files, so the commit that adds regenerated outputs leaves
    the answer unchanged; a change to a source file is named only once it is committed (then regenerate
    and commit the outputs)."""
    files = source_bytes() if files is None else files
    rels = list(files)
    try:
        # rev-list, not log: its output does not depend on the user's git config (log.showSignature, ...)
        commit = git("rev-list", "-1", "HEAD", "--", *rels)
    except (OSError, ExportError) as e:
        return None, f"not read from git ({e})"
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        return None, "no commit contains the source files"
    for rel in rels:
        try:
            # the blob as committed: cat-file applies no filter (no line-ending conversion)
            committed = git("cat-file", "blob", f"{commit}:{rel}", raw=True)
        except ExportError:
            return None, f"{rel} is not in commit {commit[:12]}"
        if files[rel] != committed:
            return None, (f"{rel} is not byte for byte its blob at commit {commit[:12]} (commit it, then "
                          "regenerate; or a checkout converted its line endings)")
    return commit, None


def run_lean(out_json):
    log("info", "lake build " + " ".join(MODULES))
    p = subprocess.run(["lake", "build"] + MODULES, cwd=ROOT, capture_output=True, text=True)
    if p.returncode != 0:
        raise ExportError(f"lake build failed (rc {p.returncode}):\n{p.stdout[-3000:]}{p.stderr[-3000:]}")
    env = dict(os.environ, PM_MM_ROOTS=str(ROOTS_FILE), PM_MM_OUT=str(out_json))
    log("info", f"lake env lean {LEAN_FILE.relative_to(ROOT)}")
    p = subprocess.run(["lake", "env", "lean", str(LEAN_FILE)], cwd=ROOT, capture_output=True, text=True,
                       env=env)
    if p.returncode != 0:
        raise ExportError(f"the Lean exporter failed (rc {p.returncode}):\n{p.stdout[-5000:]}{p.stderr[-3000:]}")
    log("info", p.stdout.strip())


# ---------------------------------------------------------------------------------------------- build
def read_roots():
    return [l.strip() for l in ROOTS_FILE.read_text(encoding="utf-8").splitlines()
            if l.strip() and not l.startswith("#")]


def topo(theorems):
    """Theorems in an order where each comes after those its proof cites (ties: Lean's own order)."""
    rank = {m: i for i, m in enumerate(MODULES)}
    by = {t["name"]: t for t in theorems}
    deps = {t["name"]: set() for t in theorems}

    def refs(j, acc):
        if isinstance(j, dict):
            if "ref" in j:
                acc.add(j["ref"])
            for v in j.values():
                refs(v, acc)
        elif isinstance(j, list):
            for v in j:
                refs(v, acc)
    for t in theorems:
        refs(t["proof"], deps[t["name"]])
        deps[t["name"]] &= set(by)
    key = lambda n: (rank.get(by[n]["module"], 99), by[n]["line"], n)
    done, order = set(), []
    pending = sorted(by, key=key)
    while pending:
        progress = False
        for n in list(pending):
            if deps[n] <= done:
                order.append(n)
                done.add(n)
                pending.remove(n)
                progress = True
                break
        if not progress:
            raise ExportError(f"circular references among {pending[:5]}")
    return [by[n] for n in order]


def build(export, sources, digest, commit=(None, "not recorded (a test build)"), unfolded=None):
    """(pm.mm text, index object, markdown table) from the exporter's JSON. `commit`: source_commit()'s
    answer. If `unfolded` is a list, pm-unfolded.mm's text is appended to it."""
    vol1 = load_vol1()
    names = load_export_names()
    roots = export["roots"]
    root_set = set(roots)
    theorems = topo(export["theorems"])
    # variables: p q r s first (the base uses them), then every binder name, in a fixed order
    order = ["p", "q", "r", "s"]
    for t in theorems:
        for v in t["vars"]:
            tok = var_token(v)
            if tok not in order:
                order.append(tok)
    order = order[:4] + sorted(order[4:])
    b = Builder(order)
    labels_taken = set(b.frames) | {lab for lab, _ in SYNTAX} | {f"w.{v}" for v in order}
    entries, blocks, failures, units, terms = [], [], [], [], {}
    for t in theorems:
        lean = t["name"]
        try:
            lab = label_of(lean)
            if lab in labels_taken or lab in order or lab in CONSTANTS:
                raise ExportError(f"label {lab} is already taken")
            toks = [var_token(v) for v in t["vars"]]
            if len(set(toks)) != len(toks):
                raise ExportError(f"two binders of {lean} have the same Metamath variable")
            thm = {"label": lab, "lean": lean,
                   "hyps": [read_formula(h["f"]) for h in t["hyps"]], "concl": read_formula(t["concl"])}
            stats = {"df_steps": 0, "casts": 0, "uses": set()}
            node, have = b.proof(t["proof"], thm, stats)
            node, k = b.fit(node, have, thm["concl"], f"{lean}, its statement")
            stats["df_steps"] += k
            vs = mand_vars(thm["hyps"], thm["concl"], order)
            hyp_labels = [f"{lab}.{i + 1}" for i in range(len(thm["hyps"]))]
            mandatory = [f"w.{v}" for v in vs] + hyp_labels
            plist, letters = compress(node, mandatory)
            judgment_free(node, b.frames)
            match = term_match(t, cited_labels(node, set(b.frames)))
        except ExportError as e:
            failures.append({"lean": lean, "reason": str(e), "root": lean in root_set})
            log("warn", f"not exported: {lean}: {e}")
            continue
        terms[lab] = t
        labels_taken.add(lab)
        labels_taken.update(hyp_labels)
        b.frames[lab] = (vs, thm["hyps"], thm["concl"])
        b.uses[lab] = cited_labels(node, set(b.frames))
        pm = pm_number(lean, t["doc"])
        exp = names.get(lean)
        page = vol1[pm]["page"] if pm in vol1 else None
        entries.append({
            "label": lab, "lean": lean, "pm": pm, "pm_page": page,
            "kind": "PM proposition" if pm else "derived rule (Lean helper, no PM number)",
            "export_name": exp["export"] if exp else None,
            "module": t["module"], "file": t["module"].replace(".", "/") + ".lean", "line": t["line"],
            "in_subject": lean in root_set,
            "lean_binders": [[bd["kind"], var_token(bd["name"]) if bd["kind"] == "F" else bd["hyp"]]
                             for bd in t["binders"]],
            "hypotheses": [mm(h) for h in thm["hyps"]], "statement": mm(thm["concl"]),
            "definitional_steps": stats["df_steps"], "casts": stats["casts"],
            "inlined": t["inlined"], "lean_term_match": match,
            "cites": sorted(cited_labels(node, set(b.frames) | {lab})), "proof_letters": len(letters),
            "doc": t["doc"].strip(),
        })
        head = f"{lab}: " + (f"PM {pm}, Vol. I (1910) p. {page}" if pm else "a derived rule (no PM number)") + \
            f". Lean {lean}, {t['module'].replace('.', '/')}.lean line {t['line']}" + \
            ("" if lean in root_set else "; not in the subject list, exported because a proof cites it") + "."
        blocks.append(theorem_block(head, lab, thm["hyps"], thm["concl"], hyp_labels, plist, letters))
        units.append((lab, head, thm, vs, hyp_labels, node))
    # axiom use, transitively
    closure = {}
    for e in entries:
        acc = set()
        for u in b.uses[e["label"]]:
            acc |= {u} if u in AXIOMS else closure[u]
        closure[e["label"]] = acc
    for e in entries:
        used = closure[e["label"]]
        e["axioms"] = {"pm_primitive": sorted(u for u in used if u.startswith("ax-")),
                       "pm_definitions": sorted(u for u in used if u.startswith("df-")),
                       "scaffolding": sorted(u for u in used if u.startswith("cv-"))}
    by_pm = {}
    for e in entries:
        if e["pm"]:
            by_pm.setdefault(e["pm"], []).append(e["label"])
    for e in entries:
        others = [l for l in by_pm.get(e["pm"], []) if l != e["label"]]
        if others:
            e["same_pm_number_as"] = others
    not_exported = [{"lean": n["name"], "reason": n["reason"], "root": n["name"] in root_set}
                    for n in export["not_exported"]] + failures
    exported_roots = [e for e in entries if e["in_subject"]]
    base = base_entries(vol1, sources)
    sc = {"commit": commit[0],
          "means": "the last commit that changed a file the export reads (pm_mm.py's source_files: the Lean "
                   "files, the two exporter files, the subject list, the data files); each of those files is, "
                   "where the outputs were generated, what it is at that commit"}
    if commit[1]:
        sc["none_because"] = commit[1]
    index = {
        "tool": f"scripts/pm_mm/pm_mm.py {VERSION} ({RELEASED}); {export['tool']} {export['version']}",
        "lean": export["lean"], "source_digest": digest, "source_commit": sc,
        "databases": None,
        "subject": {"file": "data/pm_mm_roots.txt", "count": len(roots),
                    "exported": len(exported_roots), "not_exported": [n for n in not_exported if n["root"]]},
        "base": base,
        "theorems": entries,
        "not_exported": not_exported,
        "inlined": export["inlined"],
    }
    text = mm_text(base, blocks, order, index)
    utext = unfolded_text(base, units, order, index, set(b.frames))
    # the same check as term_match above, on each proof as written, read back from the two texts
    check_written_citations(text, terms, "pm.mm")
    check_written_citations(utext, terms, "pm-unfolded.mm")
    index["databases"] = [database_entry("metamath/pm.mm", text), database_entry("metamath/pm-unfolded.mm", utext)]
    if unfolded is not None:
        unfolded.append(utext)
    return text, index, index_markdown(index)


def theorem_block(head, lab, hyps, concl, hyp_labels, plist, letters):
    """One theorem of a database: its comment, its $e hypotheses (in a block) and its compressed proof."""
    lines = [f"  $( {ascii_text(head)} $)"]
    ind = "  "
    if hyps:
        lines.append("  ${")
        ind = "    "
        for hl, h in zip(hyp_labels, hyps):
            lines.append(f"{ind}{hl} $e |- {mm(h)} $.")
    lines.append(f"{ind}{lab} $p |- {mm(concl)} $=")
    lines += wrap(["("] + plist + [")"], indent=ind + "  ")
    lines += wrap_letters(letters, indent=ind + "  ")
    lines[-1] += " $."
    if hyps:
        lines.append("  $}")
    return "\n".join(lines)


# ---------------------------------------------------------------------------------------------- unfolded
# pm-unfolded.mm asserts only these: the syntax of -. and \/, PM's *1.1 and *1.2-*1.6, unfolded.
UNFOLDED_BASE = ["wn", "wo", "ax-mp", "ax-taut", "ax-add", "ax-perm", "ax-assoc", "ax-sum"]
# The classes of the $a statements, for the index (docs/PM_MM.md, "What the verifiers show").
FORMULA_BUILDING = ["wn", "wo", "wi", "wa", "wb"]
SCAFFOLDING = ["wdf", "cv-refl", "cv-sym", "cv-trans", "cv-neg", "cv-or", "cv-mp"]


class Unfolder:
    """A pm.mm proof with every definition unfolded: a syntax step of ->, /\\, <-> becomes the -. and \\/
    steps of its unfolding (*1.01, *3.01, *4.01); a cv-mp step (from |- A and [ A =Df B ], |- B) becomes
    the proof of its first premise, after checking that A and B have the same unfolding; every other step
    is kept, with its arguments unfolded. A df-, cv- or wdf step anywhere else stops the run (ExporterBug):
    the proof would then use a judgment some other way, and is not unfolded by dropping steps. The verifiers
    check that each result is a valid proof of its statement (an invalid step makes them reject
    pm-unfolded.mm); that it is the pm.mm proof with its definitional steps dropped rests on this code."""

    def __init__(self, cited):
        self.cited = cited            # the labels a step may keep: ax- rules and exported theorems
        self.memo = {}

    def formula(self, n, where):
        """The formula a translated syntax proof builds."""
        if n.label == "wn":
            return neg(self.formula(n.kids[0], where))
        if n.label == "wo":
            return disj(self.formula(n.kids[0], where), self.formula(n.kids[1], where))
        if n.label.startswith("w.") and not n.kids:
            return ("v", n.label[2:])
        raise ExporterBug(f"{where}: {n.label} in a syntax proof after unfolding")

    def tr(self, n, where):
        if n.key in self.memo:
            return self.memo[n.key]
        lab = n.label
        kids = lambda: [self.tr(k, where) for k in n.kids]   # noqa: E731
        if lab in ("wn", "wo"):
            r = Node(lab, kids())
        elif lab == "wi":
            a, b = kids()
            r = Node("wo", [Node("wn", [a]), b])
        elif lab == "wa":
            a, b = kids()
            r = Node("wn", [Node("wo", [Node("wn", [a]), Node("wn", [b])])])
        elif lab == "wb":
            a, b = kids()
            ab, ba = Node("wo", [Node("wn", [a]), b]), Node("wo", [Node("wn", [b]), a])
            r = Node("wn", [Node("wo", [Node("wn", [ab]), Node("wn", [ba])])])
        elif lab == "cv-mp":
            fa, fb = self.formula(self.tr(n.kids[0], where), where), self.formula(self.tr(n.kids[1], where), where)
            if fa != fb:
                raise ExporterBug(f"{where}: a cv-mp step joins {show(fa)} and {show(fb)}, which differ after "
                                  "unfolding")
            r = self.tr(n.kids[2], where)
        elif lab == "wdf" or lab.startswith(("df-", "cv-")):
            raise ExporterBug(f"{where}: step {lab} outside the judgment of a cv-mp step: the proof cannot be "
                              "unfolded by dropping its definitional steps")
        elif lab in self.cited:
            r = Node(lab, kids())
        elif not n.kids and (lab.startswith("w.") or re.fullmatch(r".+\.\d+", lab)):
            r = n                     # a variable's $f, or a theorem's own $e
        else:
            raise ExporterBug(f"{where}: unexpected step {lab}")
        self.memo[n.key] = r
        return r


def unfolded_text(base, units, order, index, frames):
    """pm-unfolded.mm: the theorems of pm.mm, from the same proof trees, with every definition unfolded."""
    cited = {lab for lab in frames if lab.startswith("ax-")} | {u[0] for u in units}
    unf = Unfolder(cited)
    by = {e["label"]: e for e in base}
    blocks, seen = [], set()
    for lab, head, thm, vs, hyp_labels, node in units:
        hyps, concl = [prim(h) for h in thm["hyps"]], prim(thm["concl"])
        uvs = mand_vars(hyps, concl, order)
        if uvs != vs:
            raise ExporterBug(f"{lab}: its variables change when it is unfolded ({vs} -> {uvs})")
        u = unf.tr(node, lab)
        plist, letters = compress(u, [f"w.{v}" for v in vs] + hyp_labels)
        bad = [x for x in plist if not (x in UNFOLDED_BASE or x in seen or x.startswith("w."))]
        if bad:
            raise ExporterBug(f"{lab}: the unfolded proof cites {bad}")
        seen.add(lab)
        blocks.append(theorem_block(head, lab, hyps, concl, hyp_labels, plist, letters))
    sc = index["source_commit"]
    H = ["$( pm-unfolded.mm: the theorems of pm.mm with every definition unfolded, generated by",
         "   scripts/pm_mm/pm_mm.py " + VERSION + " in the same run as pm.mm, from the same proof trees. Do not",
         "   edit: regenerate (docs/PM_MM.md).",
         "",
         "   Source digest (as in pm.mm): " + index["source_digest"] + ".",
         "   Source commit: " + (sc["commit"] if sc["commit"] else "none (" + ascii_text(sc["none_because"]) + ")") + ".",
         f"   Theorems: {len(units)} ($p), those of pm.mm, with the same labels and in the same order.",
         "",
         "   What is asserted ($a): the syntax of -. and \\/ (wn, wo), PM's rule *1.1 (ax-mp) and its",
         "   primitive propositions *1.2-*1.6 (ax-taut, ax-add, ax-perm, ax-assoc, ax-sum), each as in pm.mm",
         "   with ( p -> q ) written ( -. p \\/ q ), as *1.01 defines it. No defined sign, no judgment",
         "   [ A =Df B ], no df- and no cv- statement.",
         "",
         "   Each statement and $e is pm.mm's with ->, /\\ and <-> replaced by *1.01, *3.01 and *4.01",
         "   (( p <-> q ) is ( ( p -> q ) /\\ ( q -> p ) ), then unfolded). Each proof is written by",
         "   pm_mm.py from pm.mm's, step for step: a syntax step of ->, /\\ or <-> is written as the steps",
         "   of its unfolding, and each definitional step (a cv-mp and the judgment it uses) is replaced by",
         "   the proof of its first premise, which has the same unfolding (pm_mm.py checks it); every other",
         "   step is kept. That correspondence rests on pm_mm.py; a verifier would accept any valid proof.",
         "",
         "   A verifier that accepts this database checks the theorems of this file only: that each",
         "   follows from the statements above alone. That each statement and $e here is the one of",
         "   pm.mm unfolded is checked by Lean when the two databases are generated: pm_mm.py has Lean",
         "   check each $p of both with its $e, and their ax- statements (and pm.mm's df-), token for",
         "   token, against the Lean statement of the declaration of the same name (for this file, with",
         "   ->, /\\, <-> unfolded by Lean's definitions). The syntax statements ($f, wn, wo) have no",
         "   Lean counterpart; pm_mm.py requires every $f to be wff and a variable.",
         "   The two together are argument (A) of docs/PM_MM.md, for these theorems. $)"]
    out = ["\n".join(H), "", "$c ( ) -. \\/ wff |- $.", "$v " + " ".join(order) + " $."]
    out += [f"w.{v} $f wff {v} $." for v in order]
    for lab, f in SYNTAX:
        if lab in UNFOLDED_BASE:
            out.append(f"{lab} $a wff {mm(f)} $.")
    out.append("")
    for lab in [x for x in UNFOLDED_BASE if x.startswith("ax-")]:
        e = by[lab]
        hyps, concl = AXIOMS[lab]
        c = (f"{lab}: PM {e['pm']}" + (f" ({e['pm_name']})" if e["pm_name"] else "") +
             f", Vol. I (1910) p. {e['page']}, as in pm.mm with -> unfolded by *1.01.")
        out.append(f"$( {ascii_text(c)} $)")
        if hyps:
            out.append("${")
            out += [f"  {lab}.{i + 1} $e |- {mm(prim(h))} $." for i, h in enumerate(hyps)]
            out.append(f"  {lab} $a |- {mm(prim(concl))} $.")
            out.append("$}")
        else:
            out.append(f"{lab} $a |- {mm(prim(concl))} $.")
    out.append("")
    out.append("$( ---- The theorems, in pm.mm's order. $)")
    out.append("")
    out.append("\n\n".join(blocks))
    return "\n".join(out) + "\n"


def mm_tokens(text):
    """A database's tokens, comments removed."""
    return re.sub(r"\$\((?:(?!\$\)).)*\$\)", " ", text, flags=re.S).split()


# The Metamath keywords the two databases use, and the only ones read: no $d (this export needs no
# disjoint-variable restriction, and a statement check that compares formulas would not see one), no $[ $].
MM_KEYWORDS = {"$c", "$v", "$f", "$e", "$a", "$p", "$=", "$.", "${", "$}"}


def keywords_ok(toks, where, exc):
    """Raise `exc` if the tokens hold a keyword other than MM_KEYWORDS ($d above all)."""
    for t in toks:
        if t.startswith("$") and t not in MM_KEYWORDS:
            if t == "$d":
                raise exc(f"{where}: a $d statement. No statement of this export has a disjoint-variable "
                          "restriction, and the statement check, which compares formulas, would not see one")
            raise exc(f"{where}: the keyword {t}; only {' '.join(sorted(MM_KEYWORDS))} are read")


def database_entry(rel, text):
    """What the index says of one database: its sha256, its theorems, and its $a statements by class,
    read from the written text."""
    toks = mm_tokens(text)
    keywords_ok(toks, rel, ExporterBug)
    labels = [toks[i - 1] for i, t in enumerate(toks) if t == "$a"]
    classes = {"from_pm": [x for x in labels if x in PM_ITEMS],
               "formula_building": [x for x in labels if x in FORMULA_BUILDING],
               "scaffolding_not_from_pm": [x for x in labels if x in SCAFFOLDING]}
    other = [x for x in labels if not any(x in c for c in classes.values())]
    if other or len(set(labels)) != len(labels):
        raise ExporterBug(f"{rel}: $a statements not classified once: {other or labels}")
    return {"file": rel, "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
            "theorems": toks.count("$p"), "assumed": len(labels), "assumed_by_class": classes}


def base_entries(vol1, sources):
    pm_names = json.loads(PM_NAMES.read_text(encoding="utf-8"))
    out = []
    q = sources["quotes"]
    for lab, f in SYNTAX:
        why = SCAFFOLD_WHY[lab]
        num = {"wn": "*1.7", "wo": "*1.71"}.get(lab)
        if num:
            why += f". PM {num}, Vol. I (1910) p. {q[num]['page']}: {q[num]['text']}"
        if lab == "wdf":
            why += f". PM on 'Df', Vol. I (1910) p. {q['Df']['page']}: {q['Df']['text']}"
        out.append({"label": lab, "kind": "syntax", "from_pm": False, "statement": "wff " + mm(f),
                    "hypotheses": [], "why": why, "pm_counterpart": num})
    for lab, (hyps, concl) in AXIOMS.items():
        e = {"label": lab, "hypotheses": [mm(h) for h in hyps], "statement": mm(concl)}
        if lab in PM_ITEMS:
            num, lean = PM_ITEMS[lab]
            row = vol1[num]
            named = [n for n in pm_names["names"] if n["number"] == num]
            name = named[0]["name"] if named else None
            e.update({"kind": "PM definition" if lab.startswith("df-") else "PM primitive proposition",
                      "from_pm": True, "pm": num, "pm_name": name, "page": row["page"],
                      "volume": "I (1910)", "lean": lean,
                      "transcription": sources["quotes"].get(num, {}).get("text") or row["statement"],
                      "transcription_source": "data/pm_mm_sources.json" if num in sources["quotes"]
                      else "data/vol1.jsonl"})
            note = sources["notes"].get(num)
            if note:
                e["note"] = note
            if named:
                e["pm_names_list"] = {"name": name, "printed": named[0]["printed"],
                                      "source": "data/naming/pm_names.json"}
            if lab == "ax-mp":
                e["also"] = {"pm": "*1.11", "page": q["*1.11"]["page"], "transcription": q["*1.11"]["text"]}
        else:
            e.update({"kind": "scaffolding (definitional identity)", "from_pm": False, "why": SCAFFOLD_WHY[lab]})
        out.append(e)
    return out


def mm_text(base, blocks, order, index):
    by = {e["label"]: e for e in base}
    H = []
    H.append("$( pm.mm: Principia Mathematica *1-*5 (Whitehead and Russell, Vol. I, 1910) as a Metamath")
    H.append("   database, generated by scripts/pm_mm/pm_mm.py " + VERSION + " from the Lean derivations of")
    H.append("   the repository principia-mathematica-lean. Do not edit: regenerate (docs/PM_MM.md).")
    H.append("")
    H.append("   Source digest (sha256 of every file the export reads: the Lean files, the two exporter")
    H.append("   files, the subject list and the data files):")
    H.append("   " + index["source_digest"] + "; Lean " + ascii_text(index["lean"]) + ".")
    sc = index["source_commit"]
    H.append("   Source commit (the last commit that changed one of those files; they are unchanged since):")
    H.append("   " + (sc["commit"] if sc["commit"] else "none (" + ascii_text(sc["none_because"]) + ")") + ".")
    H.append(f"   Theorems: {len(index['theorems'])} ($p), of them {index['subject']['exported']} of the "
             f"{index['subject']['count']} in data/pm_mm_roots.txt;")
    H.append(f"   not exported: {len(index['not_exported'])} (data/pm_mm_index.json says why).")
    H.append("")
    H.append("   What is asserted ($a), in three groups (each statement below says where it comes from):")
    H.append("   1. From PM's text: the primitive propositions *1.2-*1.6 (ax-taut, ax-add, ax-perm, ax-assoc,")
    H.append("      ax-sum), each as PM prints it with the defined sign -> of *1.01; the rule *1.1 (ax-mp; with")
    H.append("      *1.11 for assertions with real variables), which PM states in words, as: from |- p and")
    H.append("      |- ( p -> q ), |- q; and the definitions *1.01, *3.01, *4.01 (df-imp, df-and, df-iff),")
    H.append("      each as one judgment [ definiendum =Df definiens ].")
    H.append("   2. Not from PM's text: formula building (wn, wo, wi, wa, wb) and Metamath scaffolding, the")
    H.append("      syntax of judgments (wdf), the definitional-identity rules (cv-refl, cv-sym, cv-trans,")
    H.append("      cv-neg, cv-or) and the rule that uses them (cv-mp). PM's 'Df' is a rule about the")
    H.append("      symbolism, 'theoretically unnecessary' (p. 98): a definiendum may always be replaced by its")
    H.append("      definiens. Metamath has no definitions, so the replacement is the judgment [ A =Df B ]")
    H.append("      (A and B are the same formula once *1.01, *3.01, *4.01 are unfolded) and cv-mp (from |- A")
    H.append("      and [ A =Df B ], |- B).")
    H.append("   3. Substitution of formulas for p, q, r is Metamath's own: every $a is a schema. PM")
    H.append("      states no substitution rule; it relies on real variables (*1.11).")
    H.append("")
    H.append("   Judgments are wffs (wdf) only because mmj2 and metamath-knife parse every |- statement as a")
    H.append("   wff (a separate typecode was tried: mmj2 rejects it). So an ax- schema can be instantiated")
    H.append("   with a judgment; no proof below does that (pm_mm.py checks it), and argument (B) in")
    H.append("   docs/PM_MM.md covers proofs that would.")
    H.append("")
    H.append("   A verifier that accepts this database shows that each theorem follows from the $a statements")
    H.append("   below, not that they are PM's, and not that its proof is the Lean derivation (any valid")
    H.append("   proof of the same statement would be accepted; that each proof is written step for step")
    H.append("   from the Lean term rests on the exporter, pm_mm.py and ExportDerivations.lean, and on its")
    H.append("   check that a proof cites the rules and theorems the Lean term names). That the scaffolding")
    H.append("   adds nothing to *1.1-*1.6 rests on two things (docs/PM_MM.md gives both in full):")
    H.append("   (A) For the theorems below, through metamath/pm-unfolded.mm, written in the same run from the")
    H.append("       same proofs with every formula unfolded and every judgment step dropped. A verifier that")
    H.append("       accepts that file checks only its own theorems, each from *1.1-*1.6 in -. and \\/; that")
    H.append("       each of its statements is the one below unfolded is checked by Lean when both databases")
    H.append("       are generated: each $p of both with its $e, and their ax- and df- statements, token for")
    H.append("       token, against the Lean statement of the declaration of the same name (for that file,")
    H.append("       with ->, /\\, <-> unfolded by Lean's definitions F.imp, F.and, F.iff). The syntax")
    H.append("       statements ($f, wn, wo, wi, wa, wb, wdf) and the cv- statements have no Lean")
    H.append("       counterpart; pm_mm.py requires every $f to be wff and a variable.")
    H.append("   (B) For any proof, an argument no program checks: give a judgment the value true when its")
    H.append("       two sides unfold to the same formula; every $a is then truth-preserving under every")
    H.append("       valuation, so every $p is; a $p with no $e and no judgment is a tautology, which PM's")
    H.append("       system proves (PM.complete, PM/Complete.lean).")
    H.append("")
    H.append("   Each $p is written from the Lean proof term of the theorem of the same name (label = Lean")
    H.append("   name without PM.), one Metamath step per node of the term, plus a definitional step (cv-mp)")
    H.append("   wherever Lean's kernel unfolded a definition silently. The exporter searches for nothing;")
    H.append("   many of the Lean terms it reads were themselves found by a search over PM's cited")
    H.append("   propositions (PM/Replay.lean). Labels: ax- PM's primitive propositions and rule, df- PM's")
    H.append("   definitions, w formula building (wdf: scaffolding), cv- scaffolding. $)")
    out = ["\n".join(H), ""]
    out.append("$( ---- Not from PM's text: constants, variables, formula building, the syntax of judgments. $)")
    out.append("$c ( ) -. \\/ -> /\\ <-> [ ] =Df wff |- $.")
    out.append("$v " + " ".join(order) + " $.")
    for v in order:
        out.append(f"w.{v} $f wff {v} $.")
    for lab, f in SYNTAX:
        out.append(f"$( {end_dot(ascii_text(by[lab]['why']))} $)")
        out.append(f"{lab} $a wff {mm(f)} $.")
    out.append("")
    out.append("$( ---- From PM's text: the primitive propositions and the rule of inference (*1). $)")
    for lab in ["ax-mp", "ax-taut", "ax-add", "ax-perm", "ax-assoc", "ax-sum"]:
        out.append(base_statement(by[lab]))
    out.append("")
    out.append("$( ---- From PM's text: the definitions (*1.01, *3.01, *4.01), as judgments [ A =Df B ]. $)")
    for lab in ["df-imp", "df-and", "df-iff"]:
        out.append(base_statement(by[lab]))
    out.append("")
    out.append("$( ---- Not from PM's text: Metamath scaffolding (the use of definitions). $)")
    for lab in ["cv-refl", "cv-sym", "cv-trans", "cv-neg", "cv-or", "cv-mp"]:
        out.append(base_statement(by[lab]))
    out.append("")
    out.append("$( ---- The theorems, in an order where each follows those its proof cites. $)")
    out.append("")
    out.append("\n\n".join(blocks))
    return "\n".join(out) + "\n"


def end_dot(s):
    return s if s.endswith(".") else s + "."


def base_statement(e):
    if e.get("from_pm"):
        c = (f"{e['label']}: PM {e['pm']}" + (f" ({e['pm_name']})" if e["pm_name"] else "") +
             f", Vol. I (1910) p. {e['page']}. Transcription: {e['transcription']}")
        if e.get("pm_names_list"):
            c += (f" In PM's list of propositions referred to by names: {e['pm_names_list']['name']}, "
                  f"{e['pm_names_list']['printed']}.")
        if e.get("also"):
            c += f" PM {e['also']['pm']}, p. {e['also']['page']}: {e['also']['transcription']}"
        if e.get("note"):
            c += f" Note: {e['note']}"
        c += f" Lean: {e['lean']}."
    else:
        c = end_dot(f"{e['label']} (scaffolding, not from PM): {e['why']}")
    lines = [f"$( {ascii_text(c)} $)"]
    if e["hypotheses"]:
        lines.append("${")
        for i, h in enumerate(e["hypotheses"]):
            lines.append(f"  {e['label']}.{i + 1} $e |- {h} $.")
        lines.append(f"  {e['label']} $a |- {e['statement']} $.")
        lines.append("$}")
    else:
        lines.append(f"{e['label']} $a |- {e['statement']} $.")
    return "\n".join(lines)


def index_markdown(index):
    L = ["# pm.mm: the index", "",
         "Generated by `scripts/pm_mm/pm_mm.py` with `metamath/pm.mm`, `metamath/pm-unfolded.mm` and",
         "`data/pm_mm_index.json`; do not edit. What pm.mm is and what is trusted: [PM_MM.md](PM_MM.md).", "",
         f"Source digest `{index['source_digest']}`; {index['lean']}.", "",
         "Source commit " + (f"`{index['source_commit']['commit']}`" if index["source_commit"]["commit"] else
                             f"none ({md_cell(index['source_commit']['none_because'])})") +
         f": {index['source_commit']['means']}.", "",
         "## The databases", "",
         "Both are generated in the same run, from the sources that the digest and the commit above name. "
         "*Assumed* is every `$a` statement of the database (`$f` excluded).", "",
         "| database | sha256 | theorems | assumed | from PM | formula-building | scaffolding, not from PM |",
         "|---|---|---|---|---|---|---|"]
    for d in index["databases"]:
        c = d["assumed_by_class"]
        L.append(f"| `{d['file']}` | `{d['sha256']}` | {d['theorems']} | {d['assumed']} | " +
                 " | ".join(f"{len(c[k])}: " + (", ".join(f"`{x}`" for x in c[k]) or "none")
                            for k in ("from_pm", "formula_building", "scaffolding_not_from_pm")) + " |")
    L += ["", "In `metamath/pm-unfolded.mm` the statements from PM are written with ⊃ unfolded by ✱1·01.", "",
          "## From PM's text", "",
          "| label | PM | name | Vol. I (1910) page | Lean | the transcription |", "|---|---|---|---|---|---|"]
    for e in index["base"]:
        if e.get("from_pm"):
            L.append(f"| `{e['label']}` | {e['pm']} | {e['pm_name'] or '—'} | {e['page']} | `{e['lean']}` | "
                     f"{md_cell(e['transcription'])}{(' ' + md_cell(e['note'])) if e.get('note') else ''} |")
    L += ["", "## Not from PM's text: formula building and scaffolding", "",
          "| label | statement | why it is there |", "|---|---|---|"]
    for e in index["base"]:
        if not e.get("from_pm"):
            st = e["statement"] if e["kind"] == "syntax" else \
                (" & ".join(e["hypotheses"]) + " ⇒ " if e["hypotheses"] else "") + "|- " + e["statement"]
            L.append(f"| `{e['label']}` | `{md_cell(st)}` | {md_cell(e['why'])} |")
    s = index["subject"]
    L += ["", "## Theorems", "",
          f"{len(index['theorems'])} theorems; {s['exported']} of the {s['count']} of the subject list "
          "(`data/pm_mm_roots.txt`). *Axioms* is every `ax-` and `df-` statement the proof rests on, "
          "through the theorems it cites; *scaffolding* the `cv-` rules (syntax is not listed).", "",
          "| label | PM | Lean | in the subject | axioms | scaffolding | definitional steps |",
          "|---|---|---|---|---|---|---|"]
    for e in index["theorems"]:
        ax = ", ".join(e["axioms"]["pm_primitive"] + e["axioms"]["pm_definitions"])
        L.append(f"| `{e['label']}` | {e['pm'] or '—'} | `{e['lean']}` ({e['file']}:{e['line']}) | "
                 f"{'yes' if e['in_subject'] else 'no'} | {ax} | {', '.join(e['axioms']['scaffolding']) or '—'} | "
                 f"{e['definitional_steps']} |")
    L += ["", "## Not exported", ""]
    if index["not_exported"]:
        L += ["| Lean | in the subject | why |", "|---|---|---|"]
        for n in index["not_exported"]:
            L.append(f"| `{n['lean']}` | {'yes' if n['root'] else 'no'} | {md_cell(n['reason'])} |")
    else:
        L.append("None.")
    L += ["", "Inlined (unfolded where a proof uses them, at the concrete arguments it gives): " +
          (", ".join(f"`{n}`" for n in index["inlined"]) or "none") + "."]
    return "\n".join(L) + "\n"


def md_cell(s):
    return s.replace("|", "\\|").replace("\n", " ")


# ---------------------------------------------------------------------------------------------- statements
def parse_mm_db(text):
    """Every $p of a database (as pm.mm writes them), and its `ax-`/`df-` statements: label -> ($e formulas,
    statement), token lists. A keyword the databases do not use ($d above all) is an error, and so is a $f
    that is not `wff` and a variable declared by $v: the Lean check gives each variable the type PM.F, which
    is what such a $f says (a `$f |- p` would make every use of p need a proof)."""
    toks = mm_tokens(text)
    keywords_ok(toks, "the database", ExportError)
    out, hyps_stack, variables, i = {}, [[]], set(), 0
    while i < len(toks):
        t = toks[i]
        if t == "$v":
            j = toks.index("$.", i)
            variables.update(toks[i + 1:j])
            i = j
        elif i + 1 < len(toks) and toks[i + 1] == "$f":
            j = toks.index("$.", i)
            body = toks[i + 2:j]
            if len(body) != 2 or body[0] != "wff" or body[1] not in variables:
                raise ExportError(f"{t}: $f {' '.join(body)}; every $f must be wff and a variable")
            i = j
        elif t == "${":
            hyps_stack.append([])
        elif t == "$}":
            hyps_stack.pop()
        elif i + 1 < len(toks) and (toks[i + 1] in ("$e", "$p") or (toks[i + 1] == "$a" and t in BASE_LEAN)):
            j = toks.index("$=" if toks[i + 1] == "$p" else "$.", i)
            body = toks[i + 2:j]
            if body[0] != "|-":
                raise ExportError(f"{t}: typecode {body[0]}")
            if toks[i + 1] == "$e":
                hyps_stack[-1].append(body[1:])
            else:
                out[t] = ([h for frame in hyps_stack for h in frame], body[1:])
            i = toks.index("$.", j) if toks[j] == "$=" else j
        i += 1
    return out


def lean_ident(tok):
    """A Metamath variable as a Lean identifier: quoted, so that no variable can be a keyword of Lean."""
    return f"«{tok}»"


def mm_to_lean(tokens):
    """Metamath formula tokens -> a Lean term over PM.F (names in full, variables quoted)."""
    pos = 0

    def term():
        nonlocal pos
        t = tokens[pos]
        pos += 1
        if t == "-.":
            return f"(PM.F.neg {term()})"
        if t == "(":
            a = term()
            op = tokens[pos]
            pos += 1
            b = term()
            if tokens[pos] != ")":
                raise ExportError(f"unbalanced formula {' '.join(tokens)}")
            pos += 1
            return {"\\/": f"(PM.F.or {a} {b})", "->": f"(PM.F.imp {a} {b})", "/\\": f"(PM.F.and {a} {b})",
                    "<->": f"(PM.F.iff {a} {b})"}[op]
        if re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", t):
            return lean_ident(t)
        raise ExportError(f"unexpected token {t!r}")
    s = term()
    if pos != len(tokens):
        raise ExportError(f"trailing tokens in {' '.join(tokens)}")
    return s


def read_mm_formula(tokens):
    """Metamath formula tokens (as pm.mm writes them) -> a formula tuple."""
    pos = 0
    ops = {"\\/": "or", "->": "imp", "/\\": "and", "<->": "iff"}

    def term():
        nonlocal pos
        t = tokens[pos]
        pos += 1
        if t == "-.":
            return ("neg", term())
        if t == "(":
            a = term()
            op = ops.get(tokens[pos])
            pos += 1
            b = term()
            if op is None or tokens[pos] != ")":
                raise ExportError(f"not a formula: {' '.join(tokens)}")
            pos += 1
            return (op, a, b)
        if re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", t):
            return ("v", t)
        raise ExportError(f"unexpected token {t!r}")
    f = term()
    if pos != len(tokens):
        raise ExportError(f"trailing tokens in {' '.join(tokens)}")
    return f


# The base statements the Lean check restates: label -> (the Lean declaration, its formula parameters in
# order). An `ax-` is checked against the type of that constructor of PM.Thm, a `df-` against the body of
# that definition of PM.F.
BASE_LEAN = {lab: (lean, next((bs for rl, bs in RULES.values() if rl == lab), ["p", "q"]))
             for lab, (_, lean) in PM_ITEMS.items()}
BASE_LEAN_UNFOLDED = {k: v for k, v in BASE_LEAN.items() if k.startswith("ax-")}
DF_SIGN = {"df-imp": "->", "df-and": "/\\", "df-iff": "<->"}
# The connective tokens of a formula as Lean prints it below (everything else is a variable).
SIGN_TOKENS = {"(", ")", "-.", "\\/", "->", "/\\", "<->"}

# The other direction, read by Lean: the statement of each declaration a database names, from the
# declaration itself. `toks` writes a formula as Metamath tokens: the constructors F.neg, F.or and the
# definitions F.imp, F.and, F.iff as the signs -. \/ -> /\ <->, a variable as its name, and every other
# definition (the statement definitions s2_02, ...) unfolded; with `prim`, F.imp, F.and, F.iff are unfolded
# too, by their definitions. pm_mm.py compares what it prints with the database, token for token.
LEAN_READER = r'''
namespace PMMMStatementCheck
open Lean Meta

partial def toks (prim : Bool) (e : Expr) (fuel : Nat := 100000) : MetaM (Array String) := do
  if fuel == 0 then throwError "the formula does not unfold"
  let e := (← instantiateMVars e).consumeMData.headBeta
  if let .fvar id := e then return #[(← id.getDecl).userName.toString]
  if let .const n _ := e.getAppFn then
    let as := e.getAppArgs
    if n == ``PM.F.neg && as.size == 1 then return #["-."] ++ (← toks prim as[0]! (fuel - 1))
    let sign? : Option String :=
      if n == ``PM.F.or then some "\\/"
      else if prim then none
      else if n == ``PM.F.imp then some "->"
      else if n == ``PM.F.and then some "/\\"
      else if n == ``PM.F.iff then some "<->"
      else none
    if let some s := sign? then
      if as.size == 2 then
        return #["("] ++ (← toks prim as[0]! (fuel - 1)) ++ #[s] ++ (← toks prim as[1]! (fuel - 1)) ++ #[")"]
  if let some e' ← unfoldDefinition? e then return ← toks prim e' (fuel - 1)
  let e' ← whnfCore e
  if e' != e then return ← toks prim e' (fuel - 1)
  throwError "not a formula: {e}"

def tokStr (prim : Bool) (e : Expr) : MetaM Json := do
  return toJson (" ".intercalate (← toks prim e).toList)

/-- A theorem's or constructor's statement: each binder in order (`F` and its name, or `Thm` and its
    formula), and the formula of its conclusion `Thm _`. -/
def stmt (prim : Bool) (n : Name) : MetaM Json := do
  let info ← getConstInfo n
  forallTelescope info.type fun xs body => do
    let mut bs : Array Json := #[]
    for x in xs do
      let t ← inferType x
      let nm := (← x.fvarId!.getDecl).userName.toString
      if t.isConstOf ``PM.F then
        bs := bs.push (Json.arr #[toJson "F", toJson nm])
      else
        let t ← whnf t
        unless t.isAppOfArity ``PM.Thm 1 do throwError "the binder {nm} is neither F nor Thm _"
        bs := bs.push (Json.arr #[toJson "Thm", ← tokStr prim t.appArg!])
    let b ← whnf body
    unless b.isAppOfArity ``PM.Thm 1 do throwError "the conclusion is not Thm _"
    return Json.mkObj [("binders", Json.arr bs), ("concl", ← tokStr prim b.appArg!)]

/-- A definition of `PM.F`: its parameters and its body (the body's own signs kept). -/
def defn (n : Name) : MetaM Json := do
  let .defnInfo v ← getConstInfo n | throwError "{n} is not a definition"
  lambdaTelescope v.value fun xs body => do
    let mut ps : Array Json := #[]
    for x in xs do
      unless (← inferType x).isConstOf ``PM.F do throwError "a parameter of {n} is not F"
      ps := ps.push (toJson (← x.fvarId!.getDecl).userName.toString)
    return Json.mkObj [("params", Json.arr ps), ("body", ← tokStr false body)]

def report (prim : Bool) (items : List (String × String × Name)) : MetaM Unit := do
  for (label, kind, n) in items do
    let j ← try
        pure (Json.mkObj [("label", toJson label), ("const", toJson n.toString),
          ("read", ← if kind == "def" then defn n else stmt prim n)])
      catch e => pure (Json.mkObj [("label", toJson label), ("const", toJson n.toString),
          ("error", toJson (← e.toMessageData.toString))])
    IO.println ("PMMM-STATEMENT " ++ j.compress)

end PMMMStatementCheck
'''


def statements_lean(db_text, index, base=None, prim=False):
    """The Lean file of the statement check of one database, read from the database itself, and what Lean
    must print back. Two directions, each from the database's text:
      * each $p, with its $e hypotheses in order, is the type of an `example` whose proof is the Lean
        theorem of the same name applied to explicit arguments, one for each of its binders in order;
        each `ax-` likewise with its constructor of PM.Thm; each `df-` an `example` that its two sides are
        equal by `rfl`. Lean checks each up to unfolding definitions;
      * Lean prints each declaration's own statement (`LEAN_READER`; with `prim`, ->, /\\, <-> unfolded by
        Lean's definitions), which `compare_statements` checks against the database token for token:
        the same hypotheses in the same order, the same conclusion, the same variables.
    `base`: the base statements the database must have, of BASE_LEAN (default all; pm-unfolded.mm has the
    ax-). Returns (text, where: line -> label, items: [(label, kind, Lean name)])."""
    base = BASE_LEAN if base is None else base
    db = parse_mm_db(db_text)
    lines = ["-- Generated by scripts/pm_mm/pm_mm.py (statements check); not part of the build.",
             "import Lean", "import PM.Replay2", "import PM.Complete",
             "set_option autoImplicit false", "set_option relaxedAutoImplicit false", ""]
    where, items = {}, []
    for e in index["theorems"]:
        lab = e["label"]
        if lab not in db:
            raise ExportError(f"{lab} is in the index but not in the database")
        if e["lean"] != f"PM.{lab}":
            raise ExportError(f"{lab}: the index names {e['lean']}, not PM.{lab}")
        hyps, concl = db[lab]
        thm_binders = [x for kind, x in e["lean_binders"] if kind == "Thm"]
        if len(hyps) != len(thm_binders):
            raise ExportError(f"{lab}: {len(hyps)} $e in the database, {len(thm_binders)} Thm binders in Lean")
        if thm_binders != list(range(len(thm_binders))):
            raise ExportError(f"{lab}: the index numbers its Thm binders {thm_binders}, not in order")
        bs, args = [], []
        for kind, x in e["lean_binders"]:
            if kind == "F":
                bs.append(f"({lean_ident(x)} : PM.F)")
                args.append(lean_ident(x))
            else:     # a hypothesis: «$e0», ..., which no variable can be ($ is not in a variable's name)
                bs.append(f"(«$e{x}» : PM.Thm {mm_to_lean(hyps[x])})")
                args.append(f"«$e{x}»")
        where[len(lines) + 1] = lab
        lines.append(f"example {' '.join(bs)} : PM.Thm {mm_to_lean(concl)} := @PM.{lab} {' '.join(args)}")
        items.append((lab, "thm", f"PM.{lab}"))
    if len(db) - len(base) != len(index["theorems"]):
        raise ExportError(f"the database has {len(db) - len(base)} $p and base statements other than "
                          f"{sorted(base)}, the index {len(index['theorems'])} theorems")
    lines.append("")
    for label, (lean, params) in base.items():     # the base, as the database states it
        if label not in db:
            raise ExportError(f"{label} is not in the database")
        hyps, concl = db[label]
        ps = " ".join(lean_ident(v) for v in params)
        where[len(lines) + 1] = label
        if label.startswith("df-"):
            lhs, rhs = judgment_sides(concl)
            sign = DF_SIGN[label]
            if lhs != ["(", params[0], sign, params[1], ")"] or sign in rhs or hyps:
                raise ExportError(f"{label}: not a definition of {sign} over {', '.join(params)}: "
                                  f"{' '.join(concl)}")
            lines.append(f"example ({ps} : PM.F) : {mm_to_lean(lhs)} = {mm_to_lean(rhs)} := rfl")
            items.append((label, "def", lean))
        else:
            hs = " ".join(f"(«$e{i}» : PM.Thm {mm_to_lean(h)})" for i, h in enumerate(hyps))
            args = " ".join([lean_ident(v) for v in params] + [f"«$e{i}»" for i in range(len(hyps))])
            lines.append(f"example ({ps} : PM.F) {hs} : PM.Thm {mm_to_lean(concl)} := @{lean} {args}")
            items.append((label, "rule", lean))
    lines.append(LEAN_READER)
    listed = ", ".join(f'("{lab}", "{kind}", `{lean})' for lab, kind, lean in items)
    lines.append(f"#eval PMMMStatementCheck.report {'true' if prim else 'false'} [{listed}]")
    return "\n".join(lines) + "\n", where, items


def judgment_sides(tokens):
    """[ A =Df B ] -> (A, B), as token lists."""
    if tokens[0] != "[" or tokens[-1] != "]":
        raise ExportError(f"not a judgment: {' '.join(tokens)}")
    depth = 0
    for i, t in enumerate(tokens[1:-1], 1):
        depth += t == "("
        depth -= t == ")"
        if t == "=Df" and depth == 0:
            return tokens[1:i], tokens[i + 1:-1]
    raise ExportError(f"no =Df in {' '.join(tokens)}")


def lean_tokens(s):
    """A formula as Lean printed it -> Metamath tokens (a variable through var_token, as the export names
    it)."""
    return [t if t in SIGN_TOKENS else var_token(t) for t in s.split()]


def compare_statements(db, index, items, printed):
    """{label: why} for each item whose statement in the database `db` (parse_mm_db) is not, token for
    token, the one Lean printed for its declaration (`printed`: label -> the JSON of LEAN_READER)."""
    binders = {e["label"]: e["lean_binders"] for e in index["theorems"]}
    bad = {}
    for label, kind, lean in items:
        got = printed.get(label)
        if got is None or got.get("const") != lean:
            bad[label] = f"Lean printed no statement of {lean}"
            continue
        if "error" in got:
            bad[label] = f"Lean cannot read {lean}: {got['error'][:300]}"
            continue
        hyps, concl = db[label]
        r = got["read"]
        try:
            if kind == "def":
                lhs, rhs = judgment_sides(concl)
                params = [var_token(v) for v in r["params"]]
                want_lhs = ["("] + params[:1] + [DF_SIGN[label]] + params[1:] + [")"]
                if len(params) != 2 or lhs != want_lhs or rhs != lean_tokens(r["body"]) or hyps:
                    bad[label] = (f"the database has [ {' '.join(lhs)} =Df {' '.join(rhs)} ], Lean's {lean} is "
                                  f"{' '.join(want_lhs)} := {r['body']}")
                continue
            fs = [var_token(x) for k, x in r["binders"] if k == "F"]
            hs = [lean_tokens(x) for k, x in r["binders"] if k == "Thm"]
            want_fs = BASE_LEAN[label][1] if kind == "rule" else \
                [x for k, x in binders[label] if k == "F"]
            kinds = [k for k, _ in r["binders"]]
            want_kinds = None if kind == "rule" else [k for k, _ in binders[label]]
            why = []
            if fs != want_fs or (want_kinds is not None and kinds != want_kinds):
                why.append(f"binders {r['binders']} in Lean, {binders.get(label) or want_fs} in the index")
            if hs != hyps:
                why.append(f"$e {[' '.join(h) for h in hyps]} in the database, {[' '.join(h) for h in hs]} in Lean")
            if lean_tokens(r["concl"]) != concl:
                why.append(f"statement {' '.join(concl)} in the database, {r['concl']} in Lean")
            if why:
                bad[label] = "; ".join(why)
        except ExportError as e:
            bad[label] = f"cannot compare: {e}"
    return bad


def statement_check(db_text, index, base=None, prim=False):
    """Run the statement check of one database; return {"lean": [labels whose example Lean rejects],
    "statement": {label: why the database's statement is not Lean's}, "rc": Lean's exit code,
    "output": Lean's output}. `check_statements` requires both empty and rc 0."""
    text, where, items = statements_lean(db_text, index, base, prim)
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "PmMmStatements.lean"
        f.write_text(text, encoding="utf-8")
        p = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True)
    out = p.stdout + p.stderr
    rejected = sorted({where.get(int(m.group(1)), f"line {m.group(1)}")
                       for m in re.finditer(r"PmMmStatements\.lean:(\d+):\d+: error", out)})
    printed = {}
    for line in out.splitlines():
        if line.startswith("PMMM-STATEMENT "):
            j = json.loads(line[len("PMMM-STATEMENT "):])
            printed[j["label"]] = j
    return {"lean": rejected, "statement": compare_statements(parse_mm_db(db_text), index, items, printed),
            "rc": p.returncode, "output": out}


def check_statements(db_text, index, base=None, name="pm.mm", prim=False):
    """Lean checks each $p of the database with its $e, each ax- statement and each df- statement against
    its Lean declaration, in both directions (statements_lean; the syntax and cv- statements have none, and
    parse_mm_db refuses a $f that is not wff and a variable); ExportError if any fails. `prim`: the database is pm-unfolded.mm's kind, its
    statements the Lean statements with ->, /\\, <-> unfolded."""
    base = BASE_LEAN if base is None else base
    r = statement_check(db_text, index, base, prim)
    if r["rc"] != 0 or r["lean"] or r["statement"]:
        detail = "; ".join(f"{k}: {v}" for k, v in sorted(r["statement"].items()))
        raise ExportError(f"the statement check of {name} fails (Lean rc {r['rc']}): Lean rejects the "
                          f"statements of {r['lean'] or 'none'}; not Lean's statement, token for token: "
                          f"{sorted(r['statement']) or 'none'}. {detail[:2000]} {r['output'][-2000:]}")
    n_ax, n_df = (sum(1 for lab in base if lab.startswith(k)) for k in ("ax-", "df-"))
    log("info", f"Lean accepts all {len(index['theorems'])} statements of {name} as the statements of "
                f"their Lean theorems, its {n_ax} ax- statements as Thm's constructors" +
                (f" and its {n_df} df- statements as F's definitions" if n_df else "") +
                ", and each is, token for token, the statement Lean reads from its declaration" +
                (" with ->, /\\, <-> unfolded" if prim else ""))


# ---------------------------------------------------------------------------------------------- audit
def metamath_completed(code, out):
    """A metamath.exe run read as complete and error-free: exit 0, its closing line as a line of its own
    (METAMATH_DONE_LINE), and no line starting with `?`."""
    return code == 0 and bool(METAMATH_DONE_LINE.search(out)) and not re.search(r"(?m)^\?", out)


def mmverify_accepted(code, out):
    """An accept of mmverify.py (run with -v 1): exit 0, its line `No errors were found.` as a line of its
    own, and no MMError anywhere in its output."""
    return code == 0 and bool(MMVERIFY_OK_LINE.search(out)) and "MMError" not in out


def audit(db, metamath, knife, index):
    """Compare the index's axioms with metamath.exe's trace_back (and metamath-knife's -X, ax- only)."""
    labels = [e["label"] for e in index["theorems"]]
    # `verify proof *` last: its closing line (METAMATH_DONE) shows that metamath.exe read the database and
    # ran every command before it; a run that does not start, stops early or exits non-zero is no audit.
    cmds = ([f'read "{db}"', "set width 9999"] + [f"show trace_back {l} /axioms" for l in labels] +
            ["verify proof *", "quit"])
    try:
        p = subprocess.run([metamath] + cmds, capture_output=True, text=True, stdin=subprocess.DEVNULL,
                           timeout=1800)
    except (OSError, subprocess.SubprocessError) as e:
        log("error", f"metamath.exe did not run: {e}")
        return 1
    out = p.stdout + p.stderr
    errors = re.findall(r"(?m)^\?.*$", out)
    if not metamath_completed(p.returncode, out):
        log("error", f"metamath.exe did not complete the audit (rc {p.returncode}; closing line "
                     f"{'printed' if METAMATH_DONE_LINE.search(out) else 'missing'}; lines starting with ?: "
                     f"{errors[:3] or 'none'}): {out[-500:]!r}")
        return 1
    found = {}
    for m in re.finditer(r'Statement "([^"]+)" assumes the following axioms \(\$a statements\):\n((?:  .*\n?)*)', out):
        found[m.group(1)] = {a for a in m.group(2).split() if not a.startswith("w") and a != "(None)"}
    for m in re.finditer(r'Statement "([^"]+)" assumes no axioms', out):
        found[m.group(1)] = set()
    bad = 0
    for e in index["theorems"]:
        mine = set(e["axioms"]["pm_primitive"] + e["axioms"]["pm_definitions"] + e["axioms"]["scaffolding"])
        if found.get(e["label"]) != mine:
            bad += 1
            log("error", f"{e['label']}: index {sorted(mine)}, metamath.exe {sorted(found.get(e['label'], ['?']))}")
    log("info", f"metamath.exe trace_back: {len(labels) - bad} of {len(labels)} theorems agree with the index")
    if knife:
        with tempfile.TemporaryDirectory() as d:
            ax = pathlib.Path(d) / "axiom-use.txt"
            p = subprocess.run([knife, db, "-X", str(ax)], capture_output=True, text=True)
            if p.returncode != 0:
                log("error", f"metamath-knife -X failed (rc {p.returncode}): {p.stderr[-500:]}")
                return 1
            kn = {}
            for line in ax.read_text().splitlines():
                lab, sep, rest = line.partition(":")
                if sep:
                    kn[lab.strip()] = set(rest.split())
        kbad = 0
        for e in index["theorems"]:
            if kn.get(e["label"]) != set(e["axioms"]["pm_primitive"]):
                kbad += 1
                log("error", f"{e['label']}: index ax- {e['axioms']['pm_primitive']}, knife {sorted(kn.get(e['label'], ['?']))}")
        log("info", f"metamath-knife -X (ax- statements only): {len(labels) - kbad} of {len(labels)} agree")
        bad += kbad
    return 1 if bad else 0


# ---------------------------------------------------------------------------------------------- plant
def plant(text, label):
    """A copy of the database with one step of `label`'s proof altered: the first step that cites the
    theorem's first mandatory hypothesis (A) cites its second (B) instead. Every verifier must reject it."""
    m = re.search(r"(?m)^(\s*" + re.escape(label) + r" \$p [^$]*\$=\s+\([^)]*\)\s+)([A-Z\s]+?) \$\.", text)
    if not m:
        raise ExportError(f"no compressed proof of {label}")
    letters = m.group(2)
    pos = [k for k, ch in enumerate(letters) if not ch.isspace()]   # letters may wrap mid-number
    flat = "".join(letters[k] for k in pos)
    j = next((k for k, ch in enumerate(flat) if ch == "A" and (k == 0 or flat[k - 1] not in "UVWXY")), None)
    if j is None:
        raise ExportError(f"{label}'s proof never cites its first hypothesis alone")
    i = pos[j]
    new = letters[:i] + "B" + letters[i + 1:]
    what = (f"{label}: step {len(re.sub(r'[^A-T]', '', flat[:j])) + 1} of the compressed proof cites "
            "mandatory hypothesis 2 instead of 1")
    return text[:m.start(2)] + new + text[m.end(2):], what


# ---------------------------------------------------------------------------------------------- sources
SOURCE_ITEMS = [("*1.1", "*1·1 . Anything", "Pp"), ("*1.11", "*1·11 . When", "Pp."),
                ("*1.7", "*1·7 . If", "Pp."), ("*1.71", "*1·71 . If", "Pp."),
                ("Df", "Here the letters", "theoretically unnecessary.")]


def read_sources(html_path):
    import html as htmlmod
    raw = pathlib.Path(html_path).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if sha != GUTENBERG_SHA256:
        raise ExportError(f"{html_path}: sha256 {sha}, expected {GUTENBERG_SHA256}")
    t = open(html_path, encoding="utf-8").read()   # as scripts/parse_vol1.py reads it (pos is an offset here)
    vol1 = load_vol1()

    def clean(s):
        s = re.sub(r'<img[^>]*data-tex="([^"]*)"[^>]*>', lambda m: " " + htmlmod.unescape(m.group(1)) + " ", s)
        s = re.sub(r"<a [^>]*>\[[0-9]+\]</a>", "", s)
        s = re.sub(r"<[^>]+>", " ", s)
        return re.sub(r"\s+", " ", htmlmod.unescape(s)).strip()
    quotes = {}
    for num, start, end in SOURCE_ITEMS:
        near = vol1["*1.01" if num == "Df" else num]["pos"]
        c = clean(t[max(0, near - 2500):near + 2500])
        i = c.find(start)
        j = c.find(end, i + len(start))
        if i < 0 or j < 0:
            raise ExportError(f"{num}: not found near offset {near}")
        quotes[num] = {"text": c[i:j + len(end)], "near_offset": near,
                       "page": vol1["*1.01" if num == "Df" else num]["page"]}
    return quotes


def sources_obj(quotes):
    return {
        "what": "PM's words for the items of pm.mm that PM states in words: *1.1, *1.11, *1.7, *1.71, and the "
                "paragraph on 'Df' after *1.01. data/vol1.jsonl does not hold these words: its parser keeps "
                "only formulas (its statement of *1.1 is p). Read by "
                "`scripts/pm_mm/pm_mm.py sources --html <pg78050-images.html>` from the transcription "
                "data/vol1.jsonl was parsed from (Project Gutenberg eBook #78050, scripts/README.md), formulas "
                "as their data-tex; near_offset is the vol1.jsonl pos of the item.",
        "transcription_sha256": GUTENBERG_SHA256,
        "quotes": quotes,
        "notes": {
            "*1.4": "data/vol1.jsonl (Gutenberg #78050) reads 'p v q . -> . p v p' at *1.4; the 1910 print "
                    "has 'q v p' (docs/FIDELITY.md, 'What the proofs found in the text': entry 1 of the text "
                    "audit's Vol I list, confirmed by its human check), and the same transcription's list of "
                    "propositions referred to by names (data/naming/pm_names.json) prints Perm with q v p. "
                    "The transcribed variant is not a theorem (PM/Star2.lean, star1_4_variant_not_a_theorem). "
                    "pm.mm, like PM/Basic.lean, has q v p.",
            "*1.1": "PM states *1.1 in words. pm.mm renders it, as PM/Basic.lean's Thm.mp does, as: from |- p and "
                    "|- ( p -> q ), |- q. *1.11 (p. 99) is the same rule for assertions containing real "
                    "variables; in pm.mm every statement is a schema, so ax-mp serves for both.",
        },
    }


# ---------------------------------------------------------------------------------------------- main
def from_json_provenance(path):
    """(source digest, source commit) of a build from an export already made: neither is known."""
    return (ascii_text(f"none (built --from-json {pathlib.Path(path).name}: the export's sources are not known)"),
            (None, "built --from-json: the export's sources are not known"))


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--version", action="version", version=f"pm_mm.py {VERSION} ({RELEASED})")
    ap.add_argument("--check", action="store_true", help="exit 1 if a committed output differs")
    ap.add_argument("--from-json", help="use this export instead of running Lean")
    ap.add_argument("--keep-json", help="also write the exporter's JSON here")
    ap.add_argument("--no-lean-statements", action="store_true",
                    help="with --check only: skip the Lean check of the statements")
    ap.add_argument("--label", help="plant: the theorem whose proof to alter (default t2_02)")
    ap.add_argument("--out", help="plant: where to write the altered copy")
    ap.add_argument("cmd", nargs="?", default="build", choices=["build", "audit", "sources", "plant"])
    ap.add_argument("--metamath")
    ap.add_argument("--knife")
    ap.add_argument("--db", default=str(OUT_MM))
    ap.add_argument("--html")
    a = ap.parse_args(argv)
    if a.cmd != "build":
        # the build's options, refused before anything is read or written (sources takes --check)
        unused = [f for f, v in [("--from-json", a.from_json), ("--keep-json", a.keep_json),
                                 ("--no-lean-statements", a.no_lean_statements),
                                 ("--check", a.check and a.cmd != "sources")] if v]
        if unused:
            log("error", f"{a.cmd} does not take {', '.join(unused)}")
            return 2
    try:
        if a.cmd == "audit":
            if not a.metamath:
                ap.error("audit needs --metamath")
            return audit(a.db, a.metamath, a.knife, json.loads(OUT_INDEX.read_text(encoding="utf-8")))
        if a.cmd == "plant":
            if not a.out:
                ap.error("plant needs --out")
            text, what = plant(pathlib.Path(a.db).read_bytes().decode("utf-8"), a.label or "t2_02")
            pathlib.Path(a.out).write_bytes(text.encode("utf-8"))
            log("info", f"wrote {a.out}: {what}")
            return 0
        if a.cmd == "sources":
            if not a.html:
                ap.error("sources needs --html")
            text = json.dumps(sources_obj(read_sources(a.html)), indent=1, ensure_ascii=False) + "\n"
            return write_or_check([(SOURCES_FILE, text)], a.check)
        if a.from_json and a.check:
            # the export's sources are not known, so no run from F can show the committed outputs up to date
            log("error", "--check with --from-json: the sources of the export F are not known, so this cannot "
                         "show that the committed outputs are what the sources give (run --check without it)")
            return 1
        if a.no_lean_statements and not a.check:
            log("error", "--no-lean-statements is taken only with --check (the headers say that Lean "
                         "checked the statements); use it with --check, or leave it out")
            return 2
        if a.check and a.keep_json:
            log("error", "--keep-json is refused with --check, which writes none of the outputs and no JSON; "
                         "use one or the other")
            return 2
        # read once, first: the digest and the commit are of the same bytes, and they are read again below
        files = None if a.from_json else source_bytes()
        sources = json.loads(SOURCES_FILE.read_text(encoding="utf-8"))
        if a.from_json:
            digest, commit = from_json_provenance(a.from_json)
            export = json.loads(pathlib.Path(a.from_json).read_text(encoding="utf-8"))
        else:
            digest, commit = source_digest(files), source_commit(files)
            with tempfile.TemporaryDirectory() as d:
                out = pathlib.Path(d) / "derivations.json"
                run_lean(out)
                export = json.loads(out.read_text(encoding="utf-8"))
                if a.keep_json:
                    pathlib.Path(a.keep_json).write_bytes(out.read_bytes())
        unfolded = []
        text, index, md = build(export, sources, digest, commit, unfolded)
        if files is not None and source_bytes() != files:
            # the build, the Lean exporter and build() read these files again: the outputs would name the
            # digest and commit of bytes the export may not have used
            changed = sorted(r for r, b in source_bytes().items() if files.get(r) != b)
            raise ExportError(f"a file the export reads changed while it ran ({', '.join(changed) or 'the list'}); "
                              "nothing is written: run it again")
        if a.no_lean_statements:
            log("warn", "--no-lean-statements: the statements were not checked by Lean in this run")
        else:
            check_statements(text, index)
            check_statements(unfolded[0], index, BASE_LEAN_UNFOLDED, "pm-unfolded.mm", prim=True)
        s = index["subject"]
        log("info", f"{len(index['theorems'])} theorems; {s['exported']} of {s['count']} in the subject list; "
                    f"{len(index['not_exported'])} not exported; source commit "
                    f"{index['source_commit']['commit'] or 'none: ' + index['source_commit']['none_because']}")
        return write_or_check([(OUT_MM, text), (OUT_UNFOLDED, unfolded[0]),
                               (OUT_INDEX, json.dumps(index, indent=1, ensure_ascii=False) + "\n"),
                               (OUT_DOC, md)], a.check)
    except (ExportError, ExporterBug) as e:
        log("error", str(e))
        return 2


def write_or_check(files, check):
    """Write each (path, text) as UTF-8 bytes, or with `check` compare each file's bytes with them (no
    newline or other conversion either way: the index records each database's sha256)."""
    if check:
        bad = 0
        for path, text in files:
            old = path.read_bytes() if path.exists() else None
            if old != text.encode("utf-8"):
                bad += 1
                log("error", f"{rel(path)} differs from what the exporter produces")
            else:
                log("info", f"{rel(path)}: up to date")
        return 1 if bad else 0
    for path, text in files:
        path.parent.mkdir(parents=True, exist_ok=True)
        data = text.encode("utf-8")
        path.write_bytes(data)
        log("info", f"wrote {rel(path)} ({len(data)} bytes)")
    return 0


def rel(path):
    path = pathlib.Path(path)
    return path.relative_to(ROOT).as_posix() if path.is_relative_to(ROOT) else str(path)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

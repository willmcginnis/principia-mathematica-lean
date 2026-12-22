#!/usr/bin/env python3
"""Write docs/STAR9_READINGS.md: ✱9 under its four readings (docs/REPAIRS.md).

A, the definitions ✱9·01–✱9·08 as printed; C, the same definitions with Russell's ✱8·13 (second
edition, 1925) carried over to ✱9, the working reading and the default; L, our formalization of Landini's ✱9+ (2000): the
definitions as printed with ✱9·yy, ✱9·zz and the rule Switch, a published variant kept as a
cross-check; B, an alternative convention of our own, kept as a cross-check. The results come from four
sources:

- Checks/Star9Readings.lean (run with `lake env lean`), which reads from the statements of the Lean
  theorems under which readings each ✱9 proposition is derived, prints the combinations of p. 142 that
  each reading's search leaves (PM/Found9/Simul.lean, and with drinkers PM/Found9/SimulDrinker.lean),
  measures where C's proofs use ✱8·13 and L's use Switch, and counts the drinkers in the proofs with
  drinkers;
- PM/Found9/Star9.lean, whose lines that cite a definition ("[(4).(✱9·06)]", in PM's Dem. lines or in
  our reconstruction of a hint) are listed with how Lean checks them: `by_defs` in a proof for every
  reading checks the definitional part of the step (after any inference or citation on the same line)
  under the definitions as printed (A and C), those of L and of B; a plain step in a proof
  stated for one reading is checked under that reading only;
- data/star9f_ledger.json, for what PM prints to follow (`pm_text`: a Dem., a hint or nothing) and for
  the propositions a proof uses that PM does not cite (`extra_used`, with the readings in which it is
  used: `EXTRA_READINGS`);
- data/vol1.jsonl, for PM's printed hints (`inline_hint`), to tell which hints name their warrants
  (checked to be used by the Lean proof) and which justifications in our reconstructions of hints are
  PM's printed hint.

Usage (from the repository root, after `lake build`):
  python3 scripts/star9_readings.py          write docs/STAR9_READINGS.md
  python3 scripts/star9_readings.py --check  exit 1 if the file is not up to date
"""
import json
import pathlib
import re
import subprocess
import sys
import textwrap

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "STAR9_READINGS.md"
STAR9 = ROOT / "PM" / "Found9" / "Star9.lean"
LEDGER = ROOT / "data" / "star9f_ledger.json"
VOL1 = ROOT / "data" / "vol1.jsonl"
READINGS = ["A", "C", "L", "B"]
# A ledger row's `extra_used` lists the propositions PM does not cite that the proof term depends on,
# as Checks/LedgerCheck.lean (check 3) follows the constants of a proof through its helpers; it holds
# for every reading unless listed here. ✱9·3's ✱2·08 (Id) comes in only through B's branch of `allImp`
# (PM/Found9/Base.lean), `exI_or_convention`: its case for a consequent that begins with a universal
# quantifier calls `allE_or_convention`, then `allE` and `inst`, whose B branch is `ai_convention`,
# whose case for an elementary proposition is Id (`eId`). ✱9·3's consequent is elementary, so the case
# it takes is ∃-introduction (`exI`) alone: the counts 7/7/7/8 (A, C, L, B) are of the ledger's
# proof-term dependencies, not of what that case runs. The branch of A and C (the definitions as
# printed) and that of L are ✱9·13 and ✱9·1 alone. The ledger row's `reason` says so;
# `extra_by_reading` checks that it still does.
EXTRA_READINGS = {"*9.3": ("B",)}
EXTRA_REASON = {"*9.3": ("Under the alternative convention B", "Id (*2.08)",
                         "as printed (A and C) and in L it does not")}
NAMES = {"A": "A, as printed", "C": "C, as printed + ✱8·13 (working, default)",
         "L": "L, our formalization of Landini's ✱9+ (published variant, cross-check)",
         "B": "B, alternative convention (cross-check)"}
STMT = {"A": "Reading.printed", "C": "Reading.russell", "L": "Reading.withSwitch",
        "B": "Reading.convention"}
RULE = {"C": "✱8·13", "L": "Switch"}
KINDS = {"AE": "(x)(∃y)", "EA": "(∃x)(y)", "AA": "(x)(y)", "EE": "(∃x)(∃y)"}
# ✱9·31 by another route than PM's Dem., without an exchange rule (PM/Found9/Star9_31Printed.lean): under
# A, in C without ✱8·13, in L without Switch
OTHER_ROUTE = {"A": "PM.F9.f9_31_printed", "C": "PM.F9.f9_31_printed_any", "L": "PM.F9.f9_31_plus_any"}
# combinations of p. 142 besides the all-elementary one, per ✱1 primitive (letters: 1, 2, 2, 3, 3)
COMBOS = {"*1.2": 2, "*1.3": 8, "*1.4": 8, "*1.5": 26, "*1.6": 26}
# a citation of a definition: ✱1·01 or one of ✱9·01–✱9·08, inside parentheses
DEF_CITE = re.compile(r"\((?:[^()]*?)(?:✱1·01|✱9·0[1-8])")


def star(i):
    return i.replace("*", "✱").replace(".", "·")


def lean_results():
    p = subprocess.run(["lake", "env", "lean", "Checks/Star9Readings.lean"], cwd=ROOT,
                       capture_output=True, text=True, timeout=3600)
    if p.returncode != 0:
        raise SystemExit(f"Checks/Star9Readings.lean failed:\n{p.stdout}{p.stderr}")
    rows = [json.loads(l) for l in p.stdout.splitlines() if l.startswith("{")]
    kind = lambda k: [r for r in rows if r["kind"] == k]
    uses = {r: [u for u in kind("use") if u["reading"] == r] for r in ("C", "L")}
    return (kind("prop"), {r["name"]: r for r in kind("decl")},
            {r["reading"]: r["open"] for r in kind("simul")}, uses, kind("combo"))


def definitional_steps():
    """[(theorem, line number, PM's citation, how Lean checks it)] for PM/Found9/Star9.lean.

    A step is a line whose trailing comment cites a definition. The code of the step runs back to the
    line that starts it (`have`, `:=`, or the first line of the proof term)."""
    return [s[:4] for s in _steps()]


def step_kinds():
    """[(theorem, line number, what the definitional part rewrites)] for the steps of
    `definitional_steps`, in the same order: "before", the line before; "inference", what an inference
    on the same line (✱9·1 by `exI`, ✱9·13 by `Thm9.gen`) gives from the line before; "cited", the
    instance of a cited proposition (`f9_23` in ✱9·25)."""
    out = []
    for thm, ln, _, _, span in _steps():
        assert span.count("by_defs") <= 1, f"Star9.lean:{ln}: more than one by_defs in a step"
        m = re.search(r"by_defs\s+(\(\s*)?([\w.]+)", span)
        arg = m.group(2) if m else None  # a plain step (no by_defs) takes the line before
        if arg is None or re.fullmatch(r"h\d+", arg):
            kind = "before"
        elif arg in ("exI", "Thm9.gen"):
            kind = "inference"
        else:
            kind = "cited"
        out.append((thm, ln, kind))
    return out


def _steps():
    lines = STAR9.read_text(encoding="utf-8").split("\n")
    steps, thm, stmt, start, in_doc = [], None, "", 0, False
    for i, line in enumerate(lines):
        # docstrings and block comments (`/-- … -/`, `/-! … -/`) are not proof lines
        if in_doc or line.lstrip().startswith("/-"):
            in_doc = "-/" not in line
            continue
        m = re.match(r"(?:theorem|def) (\S+)", line)
        if m:
            thm, stmt, start = m.group(1), line, i
            continue
        if thm and not stmt.rstrip().endswith(":=") and ":=" not in stmt.split("--")[0]:
            stmt += " " + line
        code, _, comment = line.partition("--")
        if re.match(r"\s*(have |by_defs|fun |Thm9|exI|emp|h\d)", code) or ":=" in code:
            start = i
        if thm is None or not DEF_CITE.search(comment):
            continue
        span = " ".join(l.partition("--")[0] for l in lines[start:i + 1])
        generic = "Reading." not in stmt.split(":=")[0]
        if "by_defs" in span:
            if not generic:
                raise SystemExit(f"Star9.lean:{i + 1}: by_defs in {thm}, which is not stated for every reading")
            how = "ACLB"
        elif generic:
            how = "plain"  # checked by Lean for every reading without splitting: ✱9·01·02 only
        else:
            how = "only:" + ",".join(r for r in READINGS if STMT[r] in stmt)
        steps.append((thm, i + 1, comment.strip(), how, span))
    return steps


def cells_of(f):
    return " | ".join(f(r) for r in READINGS)


def code(n):
    return f"`{n.removeprefix('PM.F9.')}`"


def ledger():
    """The rows of data/star9f_ledger.json, by PM number ("*9.31")."""
    return {r["id"]: r for r in json.loads(LEDGER.read_text(encoding="utf-8"))}


def extra_by_reading(led, numbered):
    """For each reading, the numbered propositions whose proof under it uses a proposition PM does not
    cite there: a row's `extra_used` counts for every reading, or for those of `EXTRA_READINGS`."""
    for i, phrases in EXTRA_REASON.items():
        assert all(p in led[i]["reason"] for p in phrases), f"{i}: the ledger's reason no longer says {phrases}"
        assert led[i]["extra_used"] == ["*2.08"], (i, led[i]["extra_used"])
    extra = [i for i in numbered if led[i]["extra_used"]]
    return {r: [i for i in extra if r in EXTRA_READINGS.get(i, READINGS)] for r in READINGS}


def printed_hints():
    """PM's printed hint for each numbered ✱9 proposition that has one, as Star9.lean cites it:
    "\\text{✱9·23.(✱9·04)}" in data/vol1.jsonl is "✱9·23.(✱9·04)"."""
    out = {}
    for line in VOL1.read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        if r["chapter"] == 9 and r.get("inline_hint"):
            out[r["id"]] = re.sub(r"\\text\{(.*)\}", r"\1", r["inline_hint"]).replace("*", "✱")
    return out


# What a citation in a printed hint stands for in a Lean proof of PM/Found9/Star9.lean.
HINT_TOKENS = {"Id": "eId", "✱9·13": "Thm9.gen", "✱9·21": "f9_21", "✱9·22": "f9_22", "✱9·23": "f9_23",
               "(✱9·04)": "by_defs"}


def hint_parts(h):
    """The citations of a printed hint: "Id.✱9·13·21" is Id, ✱9·13, ✱9·21; "✱9·23.(✱9·04)" is ✱9·23,
    (✱9·04)."""
    out = []
    for part in h.split("."):
        m = re.fullmatch(r"(\(?)✱(\d+)((?:·\d+)+)(\)?)", part)
        if not m:
            out.append(part)
            continue
        for n in m.group(3).split("·")[1:]:
            out.append(f"{m.group(1)}✱{m.group(2)}·{n}{m.group(4)}")
    return out


def proof_body(thm):
    """The proof term of `theorem thm` in PM/Found9/Star9.lean, comments removed."""
    lines = STAR9.read_text(encoding="utf-8").split("\n")
    start = next(i for i, l in enumerate(lines) if re.match(rf"theorem {thm}\b", l))
    body = []
    for l in lines[start:]:
        if body and (l.startswith(("theorem", "def", "/-", "abbrev")) or not l.strip()):
            break
        body.append(l.partition("--")[0])
    return " ".join(body).split(":=", 1)[1]


def warranted_hints(led):
    """The numbered propositions PM proves by a hint that names its warrants ("Id.✱9·13·21"), not
    "As above", "Proof as above" or "Similar proof"; checked that the Lean proof uses each."""
    ph = printed_hints()
    out = [i for i, r in led.items() if i.startswith("*9.") and r["pm_text"] == "hint" and "✱" in ph.get(i, "")]
    for i in out:
        body = proof_body("f" + i[1:].replace(".", "_"))
        for part in hint_parts(ph[i]):
            assert HINT_TOKENS[part] in body, f"{i}: the proof does not use {part} ({HINT_TOKENS[part]})"
    return out


def prop_of(thm):
    """The PM number a theorem of Star9.lean is a proof of, or a step of: `f9_31_dem` is "*9.31"."""
    m = re.match(r"f(\d+)_(\d+)", thm)
    return f"*{m.group(1)}.{m.group(2)}"


def kinds_str(ks):
    """Occurrences of ✱8·13 by the kinds of the quantifiers exchanged, e.g. "2 of (x)(∃y), 1 of (∃x)(∃y)"."""
    counts = {}
    for k in ks:
        counts[k] = counts.get(k, 0) + 1
    return ", ".join(f"{n} of {KINDS.get(k, k)}" for k, n in counts.items())


def render():
    props, decls, simul, uses, combos = lean_results()
    steps = definitional_steps()
    numbered = [p for p in props if p["id"].startswith("*9.")]
    tenth = [p for p in props if p["id"].startswith("*10.")]
    led = ledger()
    dem = [p["id"] for p in numbered if led[p["id"]]["pm_text"] == "dem"]
    hint = [p["id"] for p in numbered if led[p["id"]]["pm_text"] == "hint"]
    assert len(dem) + len(hint) == len(numbered), "a numbered ✱9 proposition with neither a Dem. nor a hint"
    dem_a = [p["id"] for p in numbered if p["id"] in dem and "A" in p["readings"]]
    hint_a = [p["id"] for p in numbered if p["id"] in hint and "A" in p["readings"]]
    extra = [p["id"] for p in numbered if led[p["id"]]["extra_used"]]
    ex = extra_by_reading(led, [p["id"] for p in numbered])
    full = [r for r in READINGS if ex[r] == extra]
    less = [r for r in READINGS if ex[r] != extra]
    assert full and len({tuple(ex[r]) for r in less}) <= 1, ex
    by_text = {k: sum(led[prop_of(s[0])]["pm_text"] == k for s in steps) for k in ("dem", "hint", "none")}
    assert sum(by_text.values()) == len(steps), by_text
    assert [prop_of(s[0]) for s in steps if led[prop_of(s[0])]["pm_text"] == "none"] == ["*10.01"]
    disagree = [s for s in steps if s[3].startswith("only:")]
    assert [led[prop_of(s[0])]["pm_text"] for s in disagree] == ["dem"], disagree  # one of PM's own lines
    kinds = step_kinds()
    assert [(t, n) for t, n, _ in kinds] == [(s[0], s[1]) for s in steps]
    kind_of = {(t, n): k for t, n, k in kinds}
    checked = [s for s in steps if not s[3].startswith("only:")]
    before = [s for s in checked if kind_of[s[:2]] == "before"]
    infer = [s for s in checked if kind_of[s[:2]] == "inference"]
    cited = [s for s in checked if kind_of[s[:2]] == "cited"]
    label = lambda s: re.search(r"\((\d+)\)\s*$", s[2]).group(1)
    infer_props = list(dict.fromkeys(prop_of(s[0]) for s in infer))
    infer_labels = {p: [label(s) for s in infer if prop_of(s[0]) == p] for p in infer_props}
    assert len({tuple(v) for v in infer_labels.values()}) == 1, infer_labels
    assert all("✱9·1." in s[2] or "✱9·13." in s[2] for s in infer), infer
    infer_txt = (" and ".join(f"({x})" for x in infer_labels[infer_props[0]]) + " of "
                 + " and of ".join(star(p) for p in infer_props))
    assert len(cited) == 1, cited
    cited_txt = (f"{star(prop_of(cited[0][0]))}'s line, where it is the instance of "
                 f"{re.search(r'✱[0-9]+·[0-9]+', cited[0][2]).group(0)} that the line cites")
    # justifications in our reconstructions of hints that are PM's printed hint (data/vol1.jsonl)
    ph = printed_hints()
    hint_pm = [s for s in steps if led[prop_of(s[0])]["pm_text"] == "hint"
               and s[2].strip("[]") == ph.get(prop_of(s[0]))]
    hint_pm_txt = "; ".join(f"{star(prop_of(s[0]))}'s, `{s[2]}`" for s in hint_pm)
    warranted = warranted_hints(led)
    unwarranted = [i for i in hint if i not in warranted]
    vague = sorted({ph[i] for i in unwarranted}, key=lambda h: h.lower())
    assert all(i in ph for i in hint) and all("✱" not in h for h in vague), vague
    warranted_txt = (", ".join(f"{star(i)}'s [{ph[i]}]" for i in warranted[:-1]) + f" and "
                     f"{star(warranted[-1])}'s [{ph[warranted[-1]]}]")
    vague_txt = ", ".join(f"\"{h}\"" for h in vague[:-1]) + f" or \"{vague[-1]}\""
    by_text_hint = sum(led[prop_of(s[0])]["pm_text"] == "hint" for s in steps)
    readings_txt = lambda rs: ", ".join(rs[:-1]) + " and " + rs[-1] if len(rs) > 1 else rs[0]
    # Under L's definitions (✱9·yy, ✱9·zz in place of R2's order), the propositions derived under A are
    # the same propositions, and L's proofs of them use no Switch (table (b)).
    l_use = {u["id"]: u for u in uses["L"]}
    a_ids = dem_a + hint_a
    same_l = [i for i in a_ids if l_use[i]["sameAsA"] and l_use[i]["closure"] == 0]
    assert same_l == a_ids, sorted(set(a_ids) - set(same_l))
    diff142 = [c for c in combos if not c["sameAsA"]]
    # ✱9·31 derived by another route than PM's Dem., without an exchange rule
    # (PM/Found9/Star9_31Printed.lean): not along PM's lines, so the first row does not count it
    for r, n in OTHER_ROUTE.items():
        assert decls[n]["exists"] and r in decls[n]["readings"], (n, decls[n])
        assert r not in RULE or decls[n]["uses"][r]["closure"] == 0, (n, decls[n]["uses"])
    assert decls[OTHER_ROUTE["A"]]["readings"] == ["A"] and decls[OTHER_ROUTE["L"]]["readings"] == ["L"]
    c12x = next(c for c in combos if c["id"] == "*1.2 x")  # ✱1·2 with p existential is ✱9·31
    assert c12x["provedA"] and not c12x["searchA"] and c12x["sameAsA"], c12x
    use_of = {r: {u["id"]: u for u in uses[r]} for r in RULE}
    rule_free = {r: [p["id"] for p in numbered if r in p["readings"]
                     and (r not in RULE or use_of[r][p["id"]]["closure"] == 0)] for r in READINGS}
    for r in OTHER_ROUTE:
        if "*9.31" not in rule_free[r]:
            rule_free[r].append("*9.31")
    stars = lambda ids: ", ".join(star(i) for i in ids)
    out = []
    w = out.append
    w("# ✱9 under four readings")
    w("")
    w("Generated by `scripts/star9_readings.py` from `Checks/Star9Readings.lean` (which reads the Lean")
    w("statements and measures where the proofs use the exchange rules) and from the proofs in")
    w("`PM/Found9/Star9.lean`, with what PM prints for each proposition from `data/star9f_ledger.json`; do")
    w("not edit by hand. `tests/test_star9_readings.py` checks that this file is")
    w("up to date and pins its numbers. The readings and the repairs behind them:")
    w("[REPAIRS.md](REPAIRS.md); the foundation: [STAR9_FOUNDATION.md](STAR9_FOUNDATION.md). Every result")
    w("here is **[MEAS]**. The `Simul.lean` coverage figures are those of release 2.5.0, unchanged in")
    w("release 6.0.0. The drinker counts and rule-occurrence measurements are for release 6.0.0.")
    w("")
    w("- **A, as printed**: ✱9·01–✱9·08, with the left quantifier first when both are of the same kind, a")
    w("  case ✱9 leaves undefined (`PF.orPrinted`, `Reading.printed`; R2 in REPAIRS.md). No exchange rule")
    w("  is added. Kept so that what PM printed stays visible.")
    w("- **C, as printed + ✱8·13 (working, default)**: the same definitions, and Russell's rule ✱8·13 of")
    w("  the second edition (1925, Vol. I, Appendix A, p. 636) carried over to ✱9 (`Reading.russell`,")
    w("  `Thm9.exch`; R1, R2 in REPAIRS.md). Russell printed ✱8·13 for the second edition's ✱8, which")
    w("  replaces ✱9. The idea of carrying it over to ✱9 is Landini's (STAR9_FOUNDATION.md §10); the form")
    w("  of the carry-over is ours (R1).")
    w("- **L, our formalization of Landini's ✱9+ (published variant, cross-check)**, his repair of ✱9 (2000,")
    w("  p. 64): ✱9·01–✱9·08 as printed, ✱9·yy and ✱9·zz for two quantifiers of the same kind (`PF.orPlus`),")
    w("  and the rule Switch (`Reading.withSwitch`; R3). Kept as a checked variant, credited; not the default.")
    w("- **B, alternative convention (cross-check)**: a precedence convention of our own read off PM's")
    w("  proofs (`PF.or`, `Reading.convention`; R4). It is not the default and not precedent. It is kept")
    w("  because a second, independent way of reading the text also makes PM's proof of ✱9·31 go through,")
    w("  which shows that the ambiguity there is real, and because where B and C agree, neither repair")
    w("  changes anything beyond ✱9·31.")
    w("")
    w("## Summary")
    w("")
    for para in (
        "What the first row of the table counts, with three qualifications (data/star9f_ledger.json; "
        "section \"Lines that cite a definition\"):",
        "- **A definition that ✱9 does not print.** ✱9 prints no definition of a disjunction of two "
        "quantifiers of the same kind, and one is needed to state ✱9·3 and ✱9·31. A, C and B take the left "
        "side's quantifier first (R2 in REPAIRS.md): the order of PM's own last lines of ✱9·3 and ✱9·31, "
        "of ✱8's rule in the second edition (p. 635) and of the Introduction's definition for two "
        "universal quantifiers (1910 p. 49). L takes Landini's ✱9·yy and ✱9·zz instead (R3). With his "
        f"definitions the {len(same_l)} propositions derived under A along PM's lines are the same "
        "propositions, derived without Switch (table (b)), and ✱9·31 is the same proposition, derived under "
        f"both without a rule by another route (Notes); of the {len(combos)} combinations of p. 142, "
        f"{len(diff142)} are different propositions under the two choices.",
        f"- **Printed demonstrations and hints.** PM prints a demonstration for {len(dem)} of the "
        f"{len(numbered)} numbered propositions ({stars(dem)}) and only a hint for the other {len(hint)}. "
        f"For the {len(dem)} the proofs follow PM's Dem. lines, one Lean step per line except at ✱9·3, "
        "whose Lean proof takes line (4) at each x from line (2) and so has no step for PM's line (3), "
        f"which is line (2) under (x) by ✱9·13. For the {len(hint)} they follow our reconstruction of the "
        "hinted proof, so there the lines are ours, not PM's. "
        f"Of the {len(hint)} hints, {len(warranted)} name their warrants, {warranted_txt}, and the Lean "
        f"proofs use them; the other {len(unwarranted)} say only {vague_txt} (`inline_hint` in "
        "data/vol1.jsonl). "
        f"Of the {by_text_hint} lines of these reconstructions that cite a definition, the "
        f"justifications are ours, except {hint_pm_txt}, which is PM's printed hint. Of the "
        f"{len(dem_a) + len(hint_a)} derived under A along PM's lines, {len(dem_a)} follow a printed "
        f"demonstration and {len(hint_a)} a reconstructed hint.",
        f"- **Propositions PM does not cite.** Across the readings, {len(extra)} of the {len(numbered)} "
        "ledger rows record a proposition that the proof uses and PM does not cite there "
        f"({stars(extra)}; `extra_used` in the ledger). Under {readings_txt(less)} it is "
        f"{len(ex[less[0]])} of the {len(numbered)}: all but "
        + ", ".join(f"{star(i)}, whose " + ", ".join(star(e) for e in led[i]["extra_used"])
                    + " (Id) the ledger counts under "
                    + readings_txt(list(EXTRA_READINGS[i])) + " only"
                    for i in extra if i not in ex[less[0]])
        + f"; under {readings_txt(full)}, {len(extra)}. These are counts of the proof terms' "
        "dependencies; the split by reading is assigned in the generator (`EXTRA_READINGS` in "
        "scripts/star9_readings.py) from the proof's branch structure, and Checks/LedgerCheck.lean checks "
        "the rows' constants pooled across the readings, not the split: ✱9·3's ✱2·08 comes in through "
        "B's branch "
        "of `allImp` (PM/Found9/Base.lean), `exI_or_convention`, whose case for a consequent that begins "
        "with a universal quantifier goes through `allE` and `inst`, whose B branch ends in Id; ✱9·3's consequent is "
        "elementary, and the case it takes is ∃-introduction (✱9·1) alone.",
        f"Of the {len(steps)} lines of the proofs that cite a definition, counted by the kind of proof "
        f"({by_text['dem']} in PM's printed demonstrations, {by_text['hint']} in our reconstructions of "
        f"hints, {by_text['none']} in our proof of ✱10·01), the definitional part checks under the "
        f"definitions of every reading on {len(checked)}: on {len(before)} the line is the line before in "
        f"the Lean proof, rewritten by definitions (at ✱9·3's line (4), line (2) at the same x); on {len(infer)}, lines {infer_txt}, it is what ✱9·1 or ✱9·13, cited "
        f"on the same line, gives from the line before; on {len(cited)}, {cited_txt}. "
        "The remaining one, ✱9·31 from line (3) to line (4), one of PM's printed lines, is not a "
        "definitional rewrite under the definitions as printed (A, C), nor under L's: it is the second of "
        "the two misapplications of ✱9·03 that Landini (2000, §4) identified, his 4→5. In C, Russell's "
        "✱8·13, carried over to ✱9 from Appendix A of the second edition, "
        "takes that step; in L, Switch.",
    ):
        bullet = para.startswith("- ")
        w(textwrap.fill(para, 100, subsequent_indent="  " if bullet else "", break_on_hyphens=False))
        if not (bullet and "**Propositions PM does not cite.**" not in para):
            w("")  # a blank line after a paragraph and after the last bullet
    w("| | " + " | ".join(NAMES[r] for r in READINGS) + " |")
    w("|---|" + "---|" * len(READINGS))
    w(f"| numbered ✱9 propositions (✱9·2–✱9·521) derived along PM's lines (its Dem. lines for {len(dem)}, our reconstructions of its hints for {len(hint)}) | " + cells_of(
        lambda r: f"{sum(r in p['readings'] for p in numbered)} of {len(numbered)}") + " |")
    w("| not derived along PM's lines | " + cells_of(
        lambda r: ", ".join(star(p["id"]) for p in numbered if r not in p["readings"]) or "none") + " |")
    w("| ✱9·2–✱9·521 derived without an exchange rule, by any route (✱9·31 under A, C and L by another "
      "route than PM's; Notes) | " + cells_of(lambda r: f"{len(rule_free[r])} of {len(numbered)}") + " |")
    w("| ✱10·01, ✱10·1, ✱10·11, ✱10·12 (✱10·01 for an elementary φ, ✱10·12 for an elementary p) | " + cells_of(
        lambda r: f"{sum(r in p['readings'] for p in tenth)} of {len(tenth)}") + " |")
    total = sum(COMBOS.values())
    w("| p. 142, one apparent variable per letter: combinations covered in `Simul.lean` (✱1·2 `x`, "
      "which is ✱9·31, by its separate derivation) | " + cells_of(
        lambda r: f"{total - sum(len(v) for v in simul[r].values())} of {total}") + " |")

    def uncovered(r):
        parts = [f"{star(k)} {', '.join('`' + c + '`' for c in v)}" for k, v in simul[r].items() if v]
        return "; ".join(parts) if parts else "none"
    w("| not covered by the search (forms of p, q, r) | " + cells_of(uncovered) + " |")
    # with drinkers (PM/Found9/SimulDrinker.lean): A's and C's from the definitions as printed with any
    # rule (`PrintedDrinker`), L's from its own (`WithSwitchDrinker`); B's not attempted
    drink = {"A": "AD", "C": "AD", "L": "LD"}
    for r, k in drink.items():
        assert all(not v for v in simul[k].values()), (r, simul[k])
    assert all(c["drinkersA"] is not None and c["drinkersL"] is not None for c in combos), combos
    n_dA = sum(1 for c in combos if c["drinkersA"])
    n_dL = sum(1 for c in combos if c["drinkersL"])
    assert decls["PM.F9.PrintedDrinker.t1_6"]["readings"] == ["A", "C"], decls["PM.F9.PrintedDrinker.t1_6"]
    assert decls["PM.F9.PrintedDrinker.t1_6"]["uses"]["C"]["closure"] == 0, decls["PM.F9.PrintedDrinker.t1_6"]
    assert decls["PM.F9.WithSwitchDrinker.t1_6"]["readings"] == ["L"], decls["PM.F9.WithSwitchDrinker.t1_6"]
    assert decls["PM.F9.rep_oneVar_printed"]["readings"] == ["A", "C"]
    assert decls["PM.F9.rep_oneVar_plus"]["readings"] == ["L"]

    def with_drinkers(r):
        if r not in drink:
            return "not attempted (Notes)"
        n = total - sum(len(v) for v in simul[drink[r]].values())
        return f"{n} of {total}" + (", without ✱8·13" if r == "C" else "")
    w("| p. 142 with drinkers (PM/Found9/SimulDrinker.lean), given a variable of every type: combinations "
      "proved (`RepOneVar`) | " + cells_of(with_drinkers) + " |")
    w("| of which the proof uses a drinker | " + cells_of(
        lambda r: str(n_dA) if r in ("A", "C") else (str(n_dL) if r == "L" else "—")) + " |")
    every_p = {r: "given a variable of every type (`distrib_all`)" for r in ("A", "C", "L")}
    every_p["B"] = "yes, from the primitive propositions (`distrib_convention`)"
    assert decls["PM.F9.distrib_convention"]["exists"] and decls["PM.F9.distrib_convention"]["readings"] == ["B"]
    assert decls["PM.F9.Rep.distrib"]["readings"] == READINGS
    w("| ✱10·12 (= ✱9·25) for every p | " + cells_of(lambda r: every_p[r]) + " |")
    assert decls["PM.F9.star9_iff_star10"]["readings"] == READINGS
    for n in ("rep_all", "prenexAdm_all", "prenex_imp_all", "star9_iff_star10_all", "lift_all", "distrib_all"):
        assert decls["PM.F9." + n]["readings"] == READINGS, (n, decls["PM.F9." + n])
    rep_uses = decls["PM.F9.univRule_printed"]
    assert rep_uses["readings"] == ["A", "C"] and rep_uses["uses"]["C"]["closure"] == 0, rep_uses
    assert decls["PM.F9.contractRule_printed"]["uses"]["C"]["closure"] == 0
    assert decls["PM.F9.univRule_plus"]["uses"]["L"]["closure"] > 0
    w("| ✱1·2–✱1·6 for every ✱9 proposition (`Rep`, p. 142) | " + cells_of(
        lambda r: "given a variable of every type (`rep_all`)"
        + {"C": ", without ✱8·13", "L": ", with Switch"}.get(r, "")) + " |")
    w("| ✱9's method agrees with ✱10's (`star9_iff_star10_all`) | " + cells_of(
        lambda r: "given a variable of every type") + " |")
    w(f"| \"by definitions\" steps of the proofs ({len(steps)} lines citing a definition) whose definitional part is not a rewrite under the reading's definitions | " + cells_of(
        lambda r: str(sum(r not in s[3] for s in disagree))) + " |")

    def rule_cell(r):
        if r not in RULE:
            return "none (no rule)"
        n = sum(u["direct"] for u in uses[r] if u["id"].startswith("*9."))
        return f"{RULE[r]}: {n} (✱9·31, (3)–(4))"
    w("| exchange rule; steps of PM's own proofs it takes | " + cells_of(rule_cell) + " |")

    def needing(r):
        if r not in RULE:
            return "—"
        res = [star(u["id"]) + (" along PM's lines" if u["id"] in rule_free[r] else "")
               for u in uses[r] if u["closure"] > 0]
        n = sum(1 for c in combos if c[f"proved{r}"] and (c[f"steps{r}"] or 0) > 0)
        if r == "C":  # with drinkers C proves all of them without ✱8·13 (`PrintedDrinker`)
            return ", ".join(res) + f"; {n} combinations of p. 142 by the search (with drinkers, all {total} without it)"
        # L's proofs with drinkers use Switch through the drinker (`drinker9_plus`): the ones its search leaves
        left_l = sum(len(v) for v in simul["L"].values())
        assert left_l == n_dL, (left_l, n_dL)
        return ", ".join(res) + f"; {n} combinations of p. 142 by the search, and the {left_l} it leaves, with drinkers; " \
            "✱1·2–✱1·6 for every ✱9 proposition, given a variable of every type (`rep_all`), and what is proved from it"
    w("| results whose proofs use the rule | " + cells_of(needing) + " |")
    w("")
    w("Notes:")
    w("")
    w("- In C and in L, ✱9·31 is derived along PM's lines with the step (3)–(4) taken by the exchange rule")
    w("  instead of by definitions (`f9_31_russell`, `f9_31_switch`); that step is not a definitional")
    w("  rewrite under the definitions as printed, which A and C share (`f9_31_step`), nor in L")
    w("  (`f9_31_step_plus`). Landini found this flaw (2000, §4): \"Unique among all the demonstrations of")
    w("  ✱9, this one misapplies the definition ✱9.03.\"")
    w("- ✱9·31 itself is derived without an exchange rule, by another route than PM's Dem.")
    w("  (PM/Found9/Star9_31Printed.lean): under A (`f9_31_printed`), in C without ✱8·13")
    w("  (`f9_31_printed_any`) and in L without Switch (`f9_31_plus_any`), as the same propositions that")
    w("  `f9_31_russell` and `f9_31_switch` prove (pinned in Checks/PinnedStatements.lean). So the rule is")
    w("  needed to follow PM's step (3)–(4), not to derive ✱9·31; under A, ✱9·31 is derived, though not")
    w("  along PM's lines. Two qualifications. The route applies ✱9·1 to a function that contains an")
    w("  apparent variable, and takes as a premise of modus ponens (✱9·12) a proposition that contains")
    w("  apparent variables, as the proofs of ✱9·21 and ✱9·22 already do at their line (3); a reading that")
    w("  allowed ✱9·1 only for elementary functions would block the route, and those proofs. And its one")
    w("  elementary step, an instance of a tautology, is obtained from the completeness of ✱1 (`complete`),")
    w("  not by following PM's proofs in ✱2–✱5.")
    w("- C has A's definitions, so every proposition of C is the proposition A makes of the same")
    w("  expression; it adds one rule. When two quantifiers of the same kind meet, A and C take out the left")
    w("  one and compare what is left again; L takes out both, the left one first. The result can differ")
    w("  only where the left side then has a further quantifier, and it need not (R2, R3).")
    for n in ("PM.F9.exchStep_q10", "PM.F9.switchStep_q10", "PM.F9.switch_wide_unsound",
              "PM.F9.switch_russell", "PM.F9.exch_plus", "PM.F9.Thm9.russell_toPrenex",
              "PM.F9.exch_not_general"):
        assert decls[n]["exists"], n
    assert decls["PM.F9.switch_russell"]["readings"] == ["C"] and decls["PM.F9.exch_plus"]["readings"] == ["L"]
    w("- Both rules are derivable by ✱10's method (`exchStep_q10`, `switchStep_q10`), so C and L are sound")
    w("  in every structure with abstraction (`QModel`) that has an individual (`thm9_sound`); neither is a")
    w("  general exchange of quantifiers (`exch_not_general`, `switch_not_general`). Their side condition")
    w("  (`Sep`) is formalized with a restriction of our own on the other variables of the matrix: each")
    w("  quantifier after the two exchanged binds a variable of one side only. The wording of ✱8·13 states")
    w("  no condition on the other variables; Russell's gloss before it (p. 636) adds a sufficient condition")
    w("  (that the matrix contain a part φx | ψy, and x and y occur in no other part), and the restriction")
    w("  used here is not the gloss. Without the restriction the carried-over ✱8·13 is unsound, and so is")
    w("  our formalization of Switch, which takes the sentence of Switch quoted from Landini's p. 64 for")
    w("  ✱9's prenex formulas (`switch_wide_unsound`; REPAIRS.md, R1). That is a finding about our")
    w("  formalization; it makes no claim about Landini's rule as his paper states it. The rest of his paper")
    w("  states no condition on A's other quantifiers, and his own use of the rule with a further")
    w("  quantifier after the two exchanged (p. 66, the proof of T2.1, line 5) satisfies the restriction.")
    w("- C and L: Landini's Switch is the (x)(∃y) to (∃y)(x) direction of ✱8·13, so it is a derived rule")
    w("  of C (`switch_russell`); every step of ✱8·13 is derivable in L (`exch_plus`: the converse")
    w("  direction without Switch, the exchanges of two quantifiers of the same kind with one step of")
    w("  Switch each). Given a variable of every type, all four readings prove the same propositions")
    w("  (`readings_agree`), and the same expressions, each in the order its definitions give")
    w("  (`readings_agree_read`, PM/Found9/RepAll.lean).")
    for n in ("PM.F9.readings_agree", "PM.F9.readings_agree_read"):
        assert decls[n]["exists"], n
    p_total = total - sum(len(v) for v in simul["P"].values())
    for n in ("PM.F9.rep_prenex", "PM.F9.star9_iff_star10_prenex", "PM.F9.rep_iff_prenexAdm",
              "PM.F9.rep_russell_iff", "PM.F9.rep_iff_ofPrenex"):
        assert decls[n]["exists"], n
    w("- The prenex Switch (R5), our earlier repair, kept for comparison: every theorem of C is a theorem")
    w("  with it (`Thm9.russell_toPrenex`); with it every theorem of B is a theorem of the definitions as")
    w("  printed (`Thm9.convention_toSwitch`), `Rep` for B gives `Rep` there (`Rep.toSwitch`), ✱10·12")
    w(f"  holds for every p without `Rep` (`distrib_switch`), and p. 142 has {p_total} of {total} combinations,")
    w("  given a variable of every type (`PrenexSwitch.t1_2` …). With it, under each choice of definitions for ∨, in")
    w("  every system, `Rep` itself holds, given a variable of every type (`rep_prenex`), so the agreement")
    w("  with ✱10 needs only that assumption (`star9_iff_star10_prenex`). Given a variable of every type,")
    w("  the prenex Switch is admissible under every reading: for two prenex forms X and Y of one")
    w("  expression, ⊢ X gives ⊢ Y without the rule (`prenexAdm_all`).")
    w("- `Rep` holds under every reading, in every system, given a variable of every type, for every ✱9")
    w("  proposition: any number of apparent variables of any types over any Lean function (`rep_all`,")
    w("  PM/Found9/RepAll.lean). Under the definitions as printed the proof uses no rule of the reading, so")
    w("  not ✱8·13 in C; under B it uses none either; in L it uses Switch. The proof uses quantifiers that")
    w("  bind nothing and ✱9·11 for a constant function. Our formalization permits both, and Landini's")
    w("  formation rules for ✱9+ do not permit the first. In a system without comprehension, given a function")
    w("  choosing a variable of every type, ✱1·2–✱1·6 are also proved under every reading with every line of the")
    w("  proof satisfying an occurrence test on values, `PF.NoDummy`, for propositions that satisfy it")
    w("  (`lift_noDummy`, PM/Found9/NoDummy.lean; STAR9_FOUNDATION.md §12, with what this does not say of his")
    w("  calculus).")
    for n in ("PM.F9.drinker9_printed", "PM.F9.drinker9_plus"):
        assert decls[n]["exists"], n
    assert decls["PM.F9.drinker9_printed"]["readings"] == ["A", "C"]
    assert decls["PM.F9.drinker9_printed"]["uses"]["C"]["closure"] == 0
    assert decls["PM.F9.drinker9_plus"]["readings"] == ["L"]
    w("- With drinkers (PM/Found9/Drinker.lean, PM/Found9/SimulDrinker.lean): the drinker")
    w("  (∃c) g (c′) . χc ⊃ χc′, for every elementary function χ and every list g of quantifiers that")
    w("  bind no variable between its two, is a theorem under the definitions as printed with any rule")
    w("  (`drinker9_printed`, from ✱9·1 for a function constant at a proposition with apparent variables,")
    w("  without ✱8·13) and in L (`drinker9_plus`, with Switch), given a variable of every type. ✱9·12")
    w("  with a drinker as the premiss gives an existential quantifier a value chosen before a later")
    w("  universal quantifier of the same type, of which χ implies χ of the later variable. So every")
    w("  combination of p. 142 for one apparent variable per letter is proved under A, in C without ✱8·13")
    w("  and in L (`PrintedDrinker.t1_2` …, `WithSwitchDrinker.t1_2` …; as `Rep` for such letters,")
    w("  `rep_oneVar_printed`, `rep_oneVar_plus`), given a variable of every type. Under B the search, in")
    w("  which ✱9·1 introduces each (∃) from a variable already introduced, finds no proof of the three")
    w("  combinations of ✱1·6 it leaves (PM/Found9/Simul.lean). The drinker step is not used there: the")
    w("  convention takes out every quantifier of the negated premiss, the drinker's (∃c′) among them,")
    w("  before the conclusion's first existential one, and so before the universal one after it whose")
    w("  variable the drinker step gives c′. The three are proved under B as instances of `rep_all`, given a")
    w("  variable of every type.")
    w("")
    render_rules(w, uses, decls, combos, rule_free)
    w("## Lines that cite a definition")
    w("")
    by = {k: [s for s in steps if s[3] == k] for k in ("ACLB", "plain")}
    for para in (
        f"PM/Found9/Star9.lean has {len(steps)} lines whose justification cites a definition (✱1·01, "
        f"✱9·01–✱9·08). By the kind of proof they are in: {by_text['dem']} in PM's printed demonstrations, "
        f"where the justification is PM's; {by_text['hint']} in our reconstructions of its hints, where it "
        f"is ours except {hint_pm_txt}, which is PM's printed hint; and {by_text['none']} in our proof of "
        "✱10·01. Lean checks the definitional part of each: that the line is the same proposition as the "
        f"line before ({len(before) + len(disagree)}), as what ✱9·1 or ✱9·13, cited on the same line, gives "
        f"from the line before ({len(infer)}: lines {infer_txt}), or as the instance of a proposition the "
        f"line cites ({len(cited)}: {star(prop_of(cited[0][0]))}'s line):",
    ):
        w(textwrap.fill(para, 100, break_on_hyphens=False))
    w("")
    w(f"- {len(by['ACLB'])} with `by_defs`, in proofs stated for every reading: checked under the")
    w("  definitions as printed (A and C), those of L and those of B (the proof splits on the reading's")
    w("  definitions);")
    if by["plain"]:
        w(f"- {len(by['plain'])} without, in proofs for every reading (steps by ✱9·01, ✱9·02, which the")
        w("  readings share);")
    w(f"- {len(disagree)} in a proof stated for one reading only, because under the other definitions")
    w("  the two lines are different propositions:")
    w("")
    w("| Theorem | Line of Star9.lean | PM's justification | Checked under | Under the other definitions |")
    w("|---|---|---|---|---|")
    for thm, ln, cite, how in disagree:
        other = ("different propositions in A and C (`f9_31_step`) and in L (`f9_31_step_plus`); in C the "
                 "step is taken by ✱8·13 (`f9_31_russell`), in L by Switch (`f9_31_switch`)") \
            if thm == "f9_31" else "see the theorem"
        w(f"| `{thm}` | {ln} | `{cite}` | {how[5:]} | {other} |")
    w("")
    w("Every line whose definitional part is checked under all three definitions, by theorem:")
    w("")
    w("| Theorem | PM prints | Justifications (PM's in a Dem.; ours in a reconstructed hint, except "
      + ", ".join(star(prop_of(s[0])) + "'s" for s in hint_pm) + ", PM's printed hint) |")
    w("|---|---|---|")
    seen = {}
    for thm, ln, cite, how in steps:
        if how in ("ACLB", "plain"):
            seen.setdefault(thm, []).append(cite)
    prints = {"dem": "Dem.", "hint": "hint", "none": "no proof"}
    for thm, cites in seen.items():
        w(f"| `{thm}` | {prints[led[prop_of(thm)]['pm_text']]} | " + "; ".join(f"`{c}`" for c in cites) + " |")
    w("")
    return "\n".join(out)


def render_rules(w, uses, decls, combos, rule_free):
    """The section "Where the exchange rule is used", for C (✱8·13) and L (Switch)."""
    w("## Where the exchange rule is used")
    w("")
    w("What is counted (Checks/Star9Readings.lean). The rule is ✱8·13 (`Thm9.exch`) in C and Switch")
    w("(`Thm9.switch`) in L. For a Lean declaration, *direct* is the number of occurrences of the rule in")
    w("its own proof term, and *through lemmas* the number of occurrences in the proof terms of the")
    w("declaration and of every declaration it uses, directly or through others, each counted once. A")
    w("lemma stated for other readings only is not followed (a lemma stated for every reading reaches it")
    w("only in another reading's branch), so *through lemmas* is an upper bound on what the reading's")
    w("proof uses. Each occurrence of ✱8·13 is also listed by the kinds of the two quantifiers it")
    w("exchanges, (x)(∃y) or (∃x)(∃y) (none of (∃x)(y) or (x)(y) occurs). For a combination of p. 142 the")
    w("search is run again on the reading's proposition, first without the rule, then with it, except")
    w("✱1·2 `x`, which is ✱9·31: under A, in C and in L it is taken by the separate derivation of ✱9·31")
    w("that uses no rule (`f9_31_printed`, `f9_31_printed_any`, `f9_31_plus_any`), not by the search;")
    w("*steps* is the number of steps of the rule in the proof found (each use of a lemma counts that")
    w("lemma's occurrences). In the last column of (c), each reference to a lemma contributes the Switch")
    w("occurrences in its dependency closure (its count *through lemmas*). This count includes branches")
    w("for other quantifier kinds and does not unfold the recursion for the drinker's particular list `g`.")
    w("\"Derived under A\" means derived under A's definitions, without a rule, as the same proposition: in")
    w("(b) by our proofs, in (c) by the search of Simul.lean, where \"no\" means the search does not find")
    w("it (the drinker columns give the proofs with drinkers, which derive all")
    w(f"{sum(COMBOS.values())} under A, given a variable of every type).")
    w("")
    w("**(a) Steps of PM's own proofs taken by the rule.**")
    w("")
    for r in ("C", "L"):
        pm_steps = [(u["id"], u["decl"], u["direct"], u["kinds"]) for u in uses[r]
                    if u["id"].startswith("*9.") and u["direct"] > 0]
        n_pm = sum(d for _, _, d, _ in pm_steps)
        w(f"- {r}, {RULE[r]}: {n_pm}. " + "; ".join(
            f"{star(i)}, step (3)–(4), in {code(d)} ({k} occurrence{'s' if k != 1 else ''}, {kinds_str(ks)})"
            for i, d, k, ks in pm_steps) + ".")
    w("")
    w("Every other line of the proofs that cites a definition, in PM's Dem. lines or in our reconstruction")
    w("of a hint, has its definitional part checked as a rewrite under each reading's definitions, after the")
    w("inference or citation on the same line where it has one (section \"Lines that cite a definition\").")
    w("")
    w("**(b) The numbered propositions and the ✱10 items.**")
    w("")
    w("| Result | Proof (C) | Derived under A, the same proposition as C's | ✱8·13 in C: direct | through lemmas | Proof (L) | L's proposition is A's | Switch in L: direct | through lemmas | L's lemmas that use it |")
    w("|---|---|---|---|---|---|---|---|---|---|")
    by_id = {}
    for r in ("C", "L"):
        for u in uses[r]:
            by_id.setdefault(u["id"], {})[r] = u
    groups = {}
    order = []
    for i, d in by_id.items():
        c, l = d["C"], d["L"]
        gen = lambda u: u["decl"] == "PM.F9.f" + u["id"][1:].replace(".", "_")
        key = (gen(c), c["underA"], c["direct"], c["closure"], gen(l), l["sameAsA"], l["direct"],
               l["closure"], tuple(l["via"]))
        if key not in groups:
            order.append(key)
        groups.setdefault(key, []).append((i, c, l))
    for key in order:
        rows = groups[key]
        ids = ", ".join(star(i) for i, _, _ in rows)
        c, l = rows[0][1], rows[0][2]
        cdecl = "for every reading" if key[0] else ", ".join(code(x[1]["decl"]) for x in rows)
        ldecl = "for every reading" if key[4] else ", ".join(code(x[2]["decl"]) for x in rows)
        a = "yes" if c["underA"] else "no"
        la = "yes" if l["sameAsA"] else ("no" if l["underA"] else "A does not derive it")
        if [i for i, _, _ in rows] == ["*9.31"] and not c["underA"] and "*9.31" in rule_free["A"]:
            # derived under A by another route than PM's (`f9_31_printed`); ✱1·2 `x` is ✱9·31, and its
            # proposition is the same in A and L
            c12x = next(x for x in combos if x["id"] == "*1.2 x")
            a = f"yes, by another route ({code(OTHER_ROUTE['A'])})"
            la = "yes" if c12x["sameAsA"] else "no"
        vias = ", ".join(code(v) for v in l["via"]) or "none"
        w(f"| {ids} | {cdecl} | {a} | {c['direct']} | {c['closure']} | {ldecl} | {la} | {l['direct']} | {l['closure']} | {vias} |")
    w("")
    oc, ol = decls[OTHER_ROUTE["C"]]["uses"]["C"], decls[OTHER_ROUTE["L"]]["uses"]["L"]
    w(f"- ✱9·31 by another route than PM's Dem. ({code(OTHER_ROUTE['A'])} under A, {code(OTHER_ROUTE['C'])} "
      f"in C, {code(OTHER_ROUTE['L'])} in L): ✱8·13 in C direct {oc['direct']}, through lemmas "
      f"{oc['closure']}; Switch in L direct {ol['direct']}, through lemmas {ol['closure']}.")
    for n, what in (("PM.F9.Rep.distrib",
                     "✱10·12 for every p, given `Rep` and a variable of every type (`Rep.distrib`)"),
                    ("PM.F9.qthm_toF9",
                     "every ✱10 theorem, given `Rep` and a variable of every type (`qthm_toF9`, "
                     "`star9_iff_star10`)")):
        d = decls[n]["uses"]
        cv = ", ".join(code(v) for v in d["C"]["via"]) or "none"
        lv = ", ".join(code(v) for v in d["L"]["via"]) or "none"
        w(f"- {what}: ✱8·13 in C through lemmas {d['C']['closure']} ({cv}); Switch in L through lemmas "
          f"{d['L']['closure']} ({lv}).")
    w("")
    w("**(c) The combinations of p. 142.**")
    w("")
    plain_c = [c for c in combos if c["provedC"] and c["stepsC"] == 0]
    with_c = [c for c in combos if c["provedC"] and c["stepsC"] > 0]
    open_c = [c for c in combos if not c["provedC"]]
    plain_l = [c for c in combos if c["plainL"]]
    plain_la = [c for c in plain_l if c["provedA"] and c["sameAsA"]]
    with_l = [c for c in combos if c["provedL"] and not c["plainL"]]
    open_l = [c for c in combos if not c["provedL"]]
    assert all(c["provedA"] for c in plain_c) and all(not c["provedA"] for c in with_c)
    by_search = [c for c in plain_c if c["searchA"]]
    by_other = [c["id"] for c in plain_c if not c["searchA"]]
    assert by_other == ["*1.2 x"], by_other  # ✱9·31, by its separate derivation
    # C's cases without ✱8·13 are exactly A's in Simul.lean; ✱1·2 x is among L's without Switch
    assert {c["id"] for c in plain_c} == {c["id"] for c in combos if c["provedA"]}
    assert by_other[0] in [c["id"] for c in plain_l], "✱1·2 x in L by its separate derivation"
    w(f"Of the {len(combos)} combinations, `Simul.lean` covers {len(plain_c) + len(with_c)} in C. Its {len(plain_c)} cases without ✱8·13 are the same")
    w(f"propositions covered there under A. The search supplies {len(by_search)} of those proofs, and the separate")
    w(f"derivation of ✱9·31 supplies {star(by_other[0])}. The C search supplies {len(with_c)} further proofs with ✱8·13, leaving")
    w(f"{len(open_c)} cases uncovered. In L, `Simul.lean` covers {len(plain_l) + len(with_l)} cases. Of the {len(plain_l)} proved without Switch, {len(plain_la)} have")
    w(f"the same proposition covered in `Simul.lean` under A. The {len(plain_l)} include the separate derivation of")
    w(f"{star(by_other[0])}. The L search supplies {len(with_l)} further proofs with Switch, leaving {len(open_l)} cases uncovered.")
    w("")
    d_a = [c for c in combos if c["drinkersA"]]
    d_l = [c for c in combos if c["drinkersL"]]
    w(f"With drinkers (PM/Found9/SimulDrinker.lean), given a variable of every type, all {len(combos)} are")
    w(f"proved under A's definitions, so under A and in C without ✱8·13, {len(d_a)} of them with a drinker")
    w(f"(`drinker9_printed`), and all {len(combos)} in L, {len(d_l)} of them with a drinker (`drinker9_plus`,")
    w("whose proof uses Switch); the searches of Simul.lean are tried first. The table lists the")
    w("combinations that a search proves with the rule, that a search leaves open, or that the proof with")
    w("drinkers takes with a drinker.")
    w("")
    w("| Combination | Steps of ✱8·13 in C (kinds) | Steps of Switch in L | Derived under A by the search | L's proposition is A's | Drinkers under A's definitions (A, C) | Drinkers in L (static Switch occurrences through lemmas) |")
    w("|---|---|---|---|---|---|---|")
    for c in combos:
        if not ((c["provedC"] and c["stepsC"] > 0) or (c["provedL"] and not c["plainL"]) or not c["provedC"]
                or not c["provedL"] or c["drinkersA"] or c["drinkersL"]):
            continue
        sc = (f"{c['stepsC']} ({kinds_str(c['kindsC'])})" if c["stepsC"] else "0") if c["provedC"] \
            else "not covered"
        sl = str(c["stepsL"]) if c["provedL"] and not c["plainL"] else ("0" if c["plainL"] else "not covered")
        da = str(c["drinkersA"])
        dl = f"{c['drinkersL']} ({c['stepsLD']})"
        w(f"| {star(c['id'])} | {sc} | {sl} | {'yes' if c['provedA'] else 'no'} | {'yes' if c['sameAsA'] else 'no'} | {da} | {dl} |")
    w("")
    for para in ("Not covered by the search in C: " + ", ".join(star(c["id"]) for c in open_c)
                 + "; each is proved with drinkers, given a variable of every type, without ✱8·13.",
                 "Not covered by the search in L: " + ", ".join(star(c["id"]) for c in open_l)
                 + "; each is proved with drinkers, given a variable of every type."):
        w(textwrap.fill(para, 100, break_on_hyphens=False))
    diff = [c for c in combos if not c["sameAsA"]]
    # what the searches of Simul.lean find among them (✱1·2 `x`, ✱9·31's separate derivation, is not one of
    # them), and that the proofs with drinkers prove each reading's own form of every one
    assert all(c["id"] != "*1.2 x" and c["provedA"] == c["searchA"] for c in diff), diff
    assert all(c["drinkersA"] is not None and c["drinkersL"] is not None for c in diff), diff
    found_a = [c for c in diff if c["searchA"]]
    found_c = [c for c in diff if c["provedC"]]
    assert all(c in found_c for c in found_a), (found_a, found_c)
    names = lambda cs: ", ".join(star(c["id"]) for c in cs) or "none"
    more_c = [c for c in found_c if c not in found_a]
    in_c = (f"those {len(found_a)}" + (" plus " + names(more_c) if more_c else "")) if found_a else names(found_c)
    w("Where L's proposition is not A's and C's (✱9·yy and ✱9·zz take the sides' quantifiers out in pairs): " +
      names(diff) + "; of these, the search of Simul.lean finds " + names(found_a) + " under A, and " +
      in_c + f" in C. Given a variable of every type, A, C and L each prove their own forms of all {len(diff)}.")
    w("")
    ks_c = [k for c in with_c for k in c["kindsC"]]
    n_c = sorted({c["stepsC"] for c in with_c})
    n_l = sorted({c["stepsL"] for c in with_l})
    res_c = [star(u["id"]) for u in uses["C"] if u["closure"] > 0]
    res_l = [star(u["id"]) for u in uses["L"] if u["closure"] > 0]
    others = sum(1 for u in uses["C"] if u["id"].startswith("*9.") and u["closure"] == 0)
    assert res_c == ["✱9·31"] and "*9.31" in rule_free["C"] and "*9.31" in rule_free["L"], (res_c, rule_free)
    w("**(d) In short.** In C, ✱8·13 takes one step of PM's own proofs, the step (3)–(4) of ✱9·31 that")
    w(f"Landini found misapplies ✱9·03; the other {others} numbered propositions of ✱9 and the four ✱10")
    w("items are derived in C without it, each the same proposition as under A, and ✱9·31 itself is")
    w(f"derived without it by another route ({code(OTHER_ROUTE['C'])}). So ✱8·13 is needed to follow PM's")
    w(f"demonstration of ✱9·31, not to derive it. Of the {len(combos)} combinations of p. 142 the search uses it")
    w(f"for {len(with_c)}, with {'–'.join(str(s) for s in (n_c[0], n_c[-1]))} steps each ({kinds_str(ks_c)}), and leaves {len(open_c)} not covered even with it; with")
    w(f"drinkers, given a variable of every type, all {len(combos)} are proved in C without it.")
    assert res_l == ["✱9·31", "✱10·1"], res_l
    w("In L, Switch takes the same step of PM's demonstration of ✱9·31,")
    w(f"which is derived without it by the same route ({code(OTHER_ROUTE['L'])}), and is used for ✱10·1")
    w("for every function (through `exDrinker_plus`, where ✱9·zz puts an existential quantifier of φy")
    w(f"before the universal one whose variable it needs); the search uses it for {len(with_l)} combinations, with")
    w(f"{'–'.join(str(s) for s in (n_l[0], n_l[-1]))} steps each, the proofs with drinkers use it through the drinker (`drinker9_plus`),")
    w("and so does our proof of ✱1·2–✱1·6 for every ✱9 proposition, given a variable of every type")
    w("(`rep_all`, through `univRule_plus`), which in C uses no step of ✱8·13. \"Needed\" and \"uses\" mean: our")
    w("proofs use it. Whether L without Switch, by a longer route, derives ✱10·1 for every function, these")
    w("combinations and, given a variable of every type, ✱1·2–✱1·6 for every ✱9 proposition is open.")
    w("")


def main():
    text = render()
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
            print("docs/STAR9_READINGS.md is not up to date: run python3 scripts/star9_readings.py")
            sys.exit(1)
        print("docs/STAR9_READINGS.md is up to date")
        return
    OUT.write_text(text, encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)}")


if __name__ == "__main__":
    main()

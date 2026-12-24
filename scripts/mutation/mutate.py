#!/usr/bin/env python3
"""Statement mutation: is each statement tied to its proof? (docs/STATEMENT_MUTATION.md)

    python3 scripts/mutation/mutate.py --quick   the export-path tier, well under a minute
    python3 scripts/mutation/mutate.py --full    everything (its time and memory: docs/
                                                 STATEMENT_MUTATION.md, "Results")
    python3 scripts/mutation/mutate.py --compare-methods   Part 2 compared both ways (see below)

Both first run `lake build` on the modules the meta-program imports, so that what is analysed is the
proofs in the sources; then scripts/mutation/StatementMutation.lean (Part 1, unused hypotheses, on every
theorem written in the source; Part 2, statement mutants checked against the original proof term by
the kernel: in --quick on a fixed sample of ✱1–✱5, in --full on all of ✱1–✱5 and, from ✱9 on, on
the theorems named by a PM number alone). --full adds two recompilations:

  re-elaboration   each mutant that is a tautology of a ✱1–✱5 statement proved in a replay file (and
                   every 10th of the others, and the unchanged statement as a control) is compiled with
                   the original proof SCRIPT, the statement's definition `s…` replaced by the mutant.
                   Only a tautology can have a proof at all (✱1–✱5 is sound, `PM.sound`), so these are
                   the mutants a proof by a decision procedure, rather than by PM's derivation, could
                   still prove. The primitive propositions ✱1·2–✱1·6 are `Thm`'s constructors and have
                   no script: their mutants are checked against the proof term only.
  hypotheses       each hypothesis of a theorem proved by tactics (and every 25th of the others) is
                   replaced by `True` (a class argument is removed) in a copy of its file cut after
                   the theorem, and the copy is compiled.

The kernel compares a proof's type with a mutant after bringing both to normal form by its own
reductions (--method normal, the default); --method direct compares the terms as they are, which is much
slower from ✱22 on. --compare-methods runs Part 2 with both on every mutant (or on --modules, --only, all
but --skip) and fails if they differ anywhere (docs/STATEMENT_MUTATION.md, "How a mutant is compared").

A direct comparison, which also decides the statements whose normal forms cannot be relied on, stops
after --direct-steps steps of the kernel, and the meta-program may use MEMORY_MB of memory. A mutant on
which the kernel is stopped is "not decided": it is neither rejected nor accepted, it is counted and
listed by statement, and it makes the run fail unless expected.json lists it.

Findings already examined and accepted are listed, with their classification, in
scripts/mutation/expected.json; anything else makes the run fail. The same file has, for each module, the number of
statements and mutants and a digest of which they are (`counts` for --full, `quick` for --quick): the run fails if they
are others, so that a part of the check cannot fall away unseen. After a chapter is added, put in what the run
prints. Working files go to .lake/mutation/.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN_FILE = "scripts/mutation/StatementMutation.lean"
EXPECTED = ROOT / "scripts" / "mutation" / "expected.json"
WORK = ROOT / ".lake" / "mutation"
ERROR = re.compile(r"^(?P<file>[^\n]*?):(?P<line>\d+):(?P<col>\d+): error")
MESSAGE = re.compile(r"^[^\n]*?:\d+:\d+: (?:error|warning|info)", re.M)
# errors that say Lean gave up, not that the proof is wrong
GAVE_UP = re.compile(r"\(deterministic\) timeout|deterministic timeout|maximum recursion depth|deep recursion|"
                     r"maximum number of heartbeats|excessive memory|out of memory|stack overflow", re.I)
REELAB_SAMPLE = 10   # every n-th non-tautological mutant is re-elaborated too
HYP_SAMPLE = 25      # every n-th hypothesis of a term-mode proof is recompiled too
MEMORY_MB = 8000     # the meta-program's memory (`lean -M`): a kernel comparison that meets it is not decided
CATEGORIES = ("unusedHypotheses", "termSurvivors", "undecided", "scriptSurvivors", "droppableHypotheses")


def lean(path, env=None, options=()):
    """Compile one file; return (exit code, lines with an error, output)."""
    r = subprocess.run(["lake", "env", "lean", *options, str(path)], cwd=ROOT, env=env, capture_output=True,
                       text=True)
    out = r.stdout + r.stderr
    lines = {int(m.group("line")) for m in map(ERROR.match, out.splitlines()) if m}
    return r.returncode, lines, out


def no_verdict(rc, errs, out):
    """Why this end of Lean says nothing about the file: None if Lean exits 0 without an error, or exits 1 and
    says where the errors are. A signal, no memory left, a panic or any other end is no verdict."""
    if rc != (1 if errs else 0):
        return f"Lean ended with exit code {rc}"
    return "Lean panicked" if "PANIC" in out else None


def gave_up(out):
    """The lines of the errors by which Lean says that it stopped at a limit (steps, recursion, memory)."""
    starts = [m.start() for m in MESSAGE.finditer(out)] + [len(out)]
    texts = [out[a:b] for a, b in zip(starts, starts[1:])]
    return {int(m.group("line")) for t in texts if (m := ERROR.match(t)) and GAVE_UP.search(t)}


def module_lines(module, cache={}):
    if module not in cache:
        cache[module] = (ROOT / (module.replace(".", "/") + ".lean")).read_text().split("\n")
    return cache[module]


def build_targets(path=ROOT / LEAN_FILE):
    """The repository's modules the meta-program imports (`import Lean` is the toolchain's)."""
    mods = re.findall(r"^import\s+(\S+)", path.read_text(encoding="utf-8"), re.M)
    return [m for m in mods if m.split(".")[0] != "Lean"]


def build():
    """Bring the oleans of what the meta-program imports up to date, so that it reads the proofs in the
    sources and not those of an earlier build; on an up-to-date tree this takes about a second. The
    recompilations import only modules within the same closure."""
    r = subprocess.run(["lake", "build", *build_targets()], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        print(r.stdout + r.stderr)
        sys.exit("lake build failed: the proofs are not analysed")


def run_meta(mode, method="normal", modules="", only="", skip="", name=None, direct_steps=None):
    """Run the meta-program. `method` is how a proof's type is compared with a mutant: `normal` (the
    kernel's normal forms), `direct` (the terms as they are) or `both`; `modules`, `only` restrict
    Part 2 to some modules or declarations, `skip` leaves some declarations out (comma-separated
    names); `direct_steps` is the bound of a direct comparison, if not the meta-program's own."""
    WORK.mkdir(parents=True, exist_ok=True)
    out = WORK / f"{name or mode}.jsonl"
    env = dict(os.environ, PM_MUTATION_MODE=mode, PM_MUTATION_OUT=str(out), PM_MUTATION_METHOD=method,
               PM_MUTATION_MODULES=modules, PM_MUTATION_ONLY=only, PM_MUTATION_SKIP=skip)
    if direct_steps is not None:
        env["PM_MUTATION_DIRECT_STEPS"] = str(direct_steps)
    rc, _, text = lean(LEAN_FILE, env, ("-M", str(MEMORY_MB)))
    if rc != 0:
        print(text)
        sys.exit(f"{LEAN_FILE} failed")
    if "PANIC" in text:   # Lean goes on after a panic, and exits 0
        print(text)
        sys.exit(f"{LEAN_FILE}: Lean panicked, so its records are not relied on")
    return [json.loads(line) for line in out.read_text().splitlines()]


# ---------------------------------------------------------------- re-elaboration (✱1–✱5, --full)

def has_script(st):
    """A ✱1–✱5 statement proved in a replay file. The others, ✱1·2–✱1·6, are `Thm`'s constructors:
    no proof script, so only the check against the proof term applies to them."""
    return st["isF"] and st["module"] in ("PM.Replay", "PM.Replay2", "PM.Derived")


def unclassified(stmts, muts):
    """A mutant of ✱1–✱5 that cannot be put to its proof script as it should: whether it is a tautology is not
    known, so that it would only be sampled, or it has no source, or one with a part that was not rendered. Returns the
    problems; the statements themselves, which are the controls, are asked for the same."""
    of_f = {s["decl"] for s in stmts if s["isF"]}
    problems = []
    for r in [*(s for s in stmts if s["isF"]), *(m for m in muts if m["decl"] in of_f)]:
        why = ("whether it is a tautology is not known" if r.get("taut") is None else
               "it has no source" if not r.get("src") else
               "a part of it was not rendered" if "?" in r["src"] else None)
        if why:
            problems.append(f"not classified: {r['decl']}" + (f":{r['op']}#{r['i']}" if r["part"] == "mut" else "")
                            + f" ({why})")
    return problems


def reelab_files(stmts, muts):
    """One file per theorem: the control, then each selected mutant, each in its own namespace with
    the statement's definition replaced. Returns [(path, decl, [(key, first line, the theorem's first line, last
    line)])]. Every mutant is classified (`unclassified`), or the run has failed."""
    by_decl = defaultdict(list)
    for m in muts:
        by_decl[m["decl"]].append(m)
    d = WORK / "reelab"
    d.mkdir(parents=True, exist_ok=True)
    files = []
    for st in stmts:
        if not has_script(st):
            continue
        L = module_lines(st["module"])
        theorem = L[st["line"] - 1:st["endLine"]]
        opens = [x for x in L[:st["line"] - 1] if x.startswith("open ")]
        sdef = st["stmtDef"].split(".")[-1]
        binders = " ".join(f"({v} : F)" for v in st["vars"])
        nontaut = [m for m in by_decl[st["decl"]] if m["taut"] is not True]
        chosen = [("control", st["src"])]
        chosen += [(f"{m['op']}#{m['i']}", m["src"]) for m in by_decl[st["decl"]] if m["taut"] is True]
        chosen += [(f"{m['op']}#{m['i']}", m["src"]) for k, m in enumerate(nontaut) if k % REELAB_SAMPLE == 0]
        text = ["import PM"]
        blocks = []
        for k, (key, src) in enumerate(chosen):
            first = len(text) + 1
            text += [f"namespace PM.Mut{k}", *opens, f"def {sdef} {binders} : F := {src}"]
            start = len(text) + 1
            text += [*theorem, f"end PM.Mut{k}"]
            blocks.append((key, first, start, len(text)))
        path = d / (st["decl"].replace(".", "_") + ".lean")
        path.write_text("\n".join(text) + "\n")
        files.append((path, st["decl"], blocks))
    return files


def run_reelab(stmts, muts, jobs):
    files = reelab_files(stmts, muts)
    tautOf = {(m["decl"], f"{m['op']}#{m['i']}"): m["taut"] for m in muts}
    results = []
    with cf.ThreadPoolExecutor(jobs) as ex:
        for (path, decl, blocks), (rc, errs, out) in zip(files, ex.map(lambda f: lean(f[0]), files)):
            results += reelab_results(decl, blocks, rc, errs, out, tautOf)
    return results


def reelab_results(decl, blocks, rc, errs, out, tautOf):
    """What Lean's answer to one file says of the control and of each mutant in it: `compiles`, or `noVerdict` with
    the reason. Only an error in the theorem is a rejection. One in the mutant's own definition is a fault of the
    rendering; one by which Lean gave up at a limit, an error outside every block, and an end of Lean that is no verdict
    (`no_verdict`) say nothing about the proof."""
    stopped = no_verdict(rc, errs, out)
    if not stopped and any(not any(a <= n <= b for _, a, _, b in blocks) for n in errs):
        stopped = "an error outside the statements"
    limits, results = gave_up(out), []
    for key, a, start, b in blocks:
        inside = {n for n in errs if a <= n <= b}
        why = (stopped or ("an error in the mutant's own definition" if any(n < start for n in inside) else
                           "Lean stopped at a limit" if inside & limits else None))
        results.append({"decl": decl, "key": key, "compiles": None if why else not inside, "noVerdict": why,
                        "taut": True if key == "control" else tautOf[(decl, key)]})
    return results


# ---------------------------------------------------------------- hypotheses replaced by True (--full)

OPEN, CLOSE = "([{⦃", ")]}⦄"


def binder_groups(text, start):
    """Top-level binder groups of a signature from `start` up to the colon of its result type."""
    groups, depth, i, g0 = [], 0, start, None
    while i < len(text):
        c = text[i]
        if c in OPEN:
            if depth == 0:
                g0 = i
            depth += 1
        elif c in CLOSE:
            depth -= 1
            if depth == 0:
                groups.append((g0, i + 1))
        elif depth == 0 and c == ":":
            break
        i += 1
    return groups


def split_group(inner):
    depth = 0
    for i, c in enumerate(inner):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif c == ":" and depth == 0 and inner[i + 1:i + 2] != "=":
            return inner[:i], inner[i + 1:]
    return None, inner


def norm(ty):
    return " ".join(ty.replace("PM.", "").split())


def drop_hypothesis(h, L=None):
    """The file (its lines `L`) cut after the theorem, with the hypothesis replaced by `True` (a class
    removed), or None with a reason."""
    L = L if L is not None else module_lines(h["module"])
    text = "\n".join(L[:h["endLine"]]) + "\n"
    name = h["decl"].split(".")[-1]
    line_start = sum(len(x) + 1 for x in L[:h["line"] - 1])
    m = re.compile(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])").search(text, line_start)
    if not m:
        return None, "name not found"
    for a, b in binder_groups(text, m.end()):
        o, c = text[a], text[b - 1]
        names, ty = split_group(text[a + 1:b - 1])
        if h["kind"] == "class":
            if names is None and norm(ty) == norm(h["type"]):
                return text[:a] + text[b:], None
            continue
        if names is None or h["binder"] not in names.split():
            continue
        # split the group around the binder, keeping the order of the binders
        ns = names.split()
        k = ns.index(h["binder"])
        parts = [f"{o}{' '.join(ns[:k])} :{ty}{c}"] if k else []
        parts.append(f"{o}{h['binder']} : True{c}")
        if ns[k + 1:]:
            parts.append(f"{o}{' '.join(ns[k + 1:])} :{ty}{c}")
        return text[:a] + " ".join(parts) + text[b:], None
    return None, "binder not in the signature's text"


def tactic_proof(h):
    L = module_lines(h["module"])
    body = "\n".join(L[h["line"] - 1:h["endLine"]])
    return re.search(r"(:=|=>)\s*(by\b|.*<\|\s*by\b)", body) is not None or "\n  by" in body


COMMANDS = ("theorem", "lemma", "def", "abbrev", "instance", "private", "protected", "noncomputable", "@[")


def command_start(L, line):
    """The line (from 1) on which the command begins that has the declaration at `line`: `line` itself, or, for a
    helper of a `where` clause, which is indented, the line of the theorem or definition that it belongs to."""
    k = line
    while k > 1 and (L[k - 1][:1].isspace() or (k < line and not L[k - 1].startswith(COMMANDS))):
        k -= 1
    return k


def judge_hypothesis(h, L, rc, errs):
    """What Lean's errors (their lines) in a copy say: `compiles`, whether the copy is accepted without the
    hypothesis; `harness`, an error before the command in which the declaration stands, which the edit cannot
    explain; and `noVerdict`. A helper of a `where` clause is called by the proof above it. That proof no longer fits
    the changed signature, whether or not the helper needs the hypothesis. So an error there is no fault of the
    harness, but if the helper's own proof has none, nothing is known about the helper."""
    start = command_start(L, h["line"])
    helper = start < h["line"]
    harness = any(n < (start if helper else start - 1) for n in errs)
    only_callers = helper and errs and not harness and all(n < h["line"] for n in errs)
    return {"compiles": rc == 0 and not errs, "harness": harness,
            "noVerdict": "an error only in the proof that calls the helper" if only_callers else None}


def run_hyps(hyps, jobs):
    tactic = [h for h in hyps if tactic_proof(h)]
    term = [h for h in hyps if not tactic_proof(h)]
    chosen = [(h, "tactic") for h in tactic] + [(h, "term sample") for k, h in enumerate(term)
                                               if k % HYP_SAMPLE == 0]
    d = WORK / "hyp"
    d.mkdir(parents=True, exist_ok=True)
    work, results = [], []
    for k, (h, why) in enumerate(chosen):
        text, reason = drop_hypothesis(h)
        if text is None:
            results.append({**h, "why": why, "compiles": None, "skipped": reason})
            continue
        path = d / f"h{k:04d}.lean"
        path.write_text(text)
        work.append((h, why, path))
    with cf.ThreadPoolExecutor(jobs) as ex:
        for (h, why, path), (rc, errs, out) in zip(work, ex.map(lambda w: lean(w[2]), work)):
            stopped = no_verdict(rc, errs, out) or ("Lean stopped at a limit" if gave_up(out) else None)
            verdict = judge_hypothesis(h, module_lines(h["module"]), rc, errs)
            results.append({**h, "why": why, **verdict, "noVerdict": stopped or verdict["noVerdict"],
                            "file": str(path.relative_to(ROOT))})
    return results


# ---------------------------------------------------------------- the two comparisons, side by side

def compare_report(recs):
    """The verdicts of the two comparisons on every mutant and control of a `both` run. Returns the
    problems: any mutant or control on which they differ. One on which the direct comparison was stopped
    has no second verdict: it is counted as such, not as an agreement."""
    stmts = [r for r in recs if r["part"] == "stmt"]
    muts = [r for r in recs if r["part"] == "mut"]
    rows = defaultdict(Counter)
    problems = []
    for s in stmts:
        c = rows[s["module"]]
        c["statements"] += 1
        c["directMs"] += s["defeqMs"]
        c["normalMs"] += s["normalMs"]
        if s["controlDirect"] is None:
            c["stopped"] += 1
        if s["controlNormal"] is None:
            c["fallbacks"] += 1
        elif s["controlDirect"] is None:
            pass
        elif s["controlNormal"] != s["controlDirect"]:
            c["disagreements"] += 1
            problems.append(f"control of {s['decl']}: direct {s['controlDirect']}, normal forms {s['controlNormal']}")
    mod = {s["decl"]: s["module"] for s in stmts}
    for m in muts:
        c = rows[mod[m["decl"]]]
        c["mutants"] += 1
        if m["survivesDirect"] is None:
            c["stopped"] += 1
        if m["survivesNormal"] is None:
            c["fallbacks"] += 1
        elif m["survivesDirect"] is None:
            pass
        elif m["survivesNormal"] != m["survivesDirect"]:
            c["disagreements"] += 1
            problems.append(f"{m['decl']}:{m['op']}#{m['i']}: direct {m['survivesDirect']}, "
                            f"normal forms {m['survivesNormal']}")
    total = sum(rows.values(), Counter())
    print(f"Both comparisons: {total['statements']} statements (and their controls), {total['mutants']} mutants; "
          f"{total['disagreements']} disagreements, {total['fallbacks']} fallbacks, "
          f"{total['stopped']} on which the direct comparison was stopped")
    print(f"  {'module':18} {'stmts':>5} {'mutants':>7} {'disagree':>8} {'fallback':>8} {'stopped':>8} "
          f"{'direct s':>9} {'normal s':>9}")
    for m, c in sorted(rows.items()) + [("total", total)]:
        print(f"  {m:18} {c['statements']:5} {c['mutants']:7} {c['disagreements']:8} {c['fallbacks']:8} "
              f"{c['stopped']:8} {c['directMs'] / 1000:9.1f} {c['normalMs'] / 1000:9.1f}")
    return problems


def compare_coverage(recs, modules, only):
    """What a `both` run did not compare: a module or a declaration asked for that has no statement, or no mutant
    on which both comparisons gave a verdict. Returns the problems."""
    stmts = [r for r in recs if r["part"] == "stmt"]
    problems = []
    for asked, met, what in ((modules, {s["module"] for s in stmts}, "module"),
                             (only, {s["decl"] for s in stmts}, "declaration")):
        problems += [f"no statement of the {what} {x}" for x in (y.strip() for y in asked.split(","))
                     if x and x not in met]
    if not any(r["survivesDirect"] is not None and r["survivesNormal"] is not None for r in recs if r["part"] == "mut"):
        problems.append("no mutant has two verdicts, so nothing was compared")
    return problems


def digest(stmts, muts):
    """A digest of which statements and mutants there are: each mutant by its statement, its operator, its number and
    its text. It does not depend on the order of the records."""
    items = [[s["decl"]] for s in stmts] + [[m["decl"], m["op"], m["i"], m["src"] or m["mutant"]] for m in muts]
    return hashlib.sha256("\n".join(sorted(map(json.dumps, items))).encode()).hexdigest()[:16]


def count_mutants(stmts, muts):
    """{module: [statements, mutants, digest]}, the mutants counted by their records."""
    module = {s["decl"]: s["module"] for s in stmts}
    out = {}
    for name in sorted(set(module.values())):
        ss = [s for s in stmts if s["module"] == name]
        ms = [m for m in muts if module.get(m["decl"]) == name]
        out[name] = [len(ss), len(ms), digest(ss, ms)]
    return out


def count_report(stmts, muts, listed=None):
    """Nothing fell away unseen. Returns the problems: a statement without a mutant, one whose record gives
    another number than the records of its mutants, a statement or a mutant with two records, and, if `listed` is given (what
    expected.json lists for --full under `counts`, for --quick under `quick`), a module whose statements and mutants
    are not those listed, by their numbers and their digest."""
    n = Counter(m["decl"] for m in muts)
    problems = [f"no mutant of {s['decl']}" for s in stmts if not n[s["decl"]]]
    problems += [f"{s['decl']}: its record gives {s['mutants']} mutants, and {n[s['decl']]} have a record"
                 for s in stmts if s["mutants"] != n[s["decl"]]]
    problems += [f"a mutant of {d}, which has no record" for d in sorted(set(n) - {s["decl"] for s in stmts})]
    problems += [f"two records of the statement {d}" for d, k in Counter(s["decl"] for s in stmts).items() if k > 1]
    problems += [f"two records of the mutant {d}:{op}#{i}"
                 for (d, op, i), k in Counter((m["decl"], m["op"], m["i"]) for m in muts).items() if k > 1]
    if listed is None:
        return problems
    found, none = count_mutants(stmts, muts), [0, 0, None]
    wrong = [m for m in sorted({*found, *listed}) if found.get(m, none) != listed.get(m, none)]
    for m in wrong:
        (a, b, x), (c, d, y) = found.get(m, none), listed.get(m, none)
        problems.append(f"counts of {m}: {a} statements and {b} mutants, where expected.json lists {c} and {d}"
                        if (a, b) != (c, d) else
                        f"mutants of {m}: as many as expected.json lists, but not the same (digest {x}, listed {y})")
    if wrong:
        print("The counts of this run, for expected.json if the change is meant:\n  "
              + ", ".join(f"{json.dumps(m)}: {json.dumps(c)}" for m, c in found.items()))
    else:
        print(f"Statements and mutants of each of the {len(found)} modules: as listed in expected.json, "
              f"{sum(c[0] for c in found.values())} and {sum(c[1] for c in found.values())} in all")
    return problems


def audit_report(recs):
    """The audit of the normal forms (docs/STATEMENT_MUTATION.md): what could make the kernel's comparison
    of two normal forms more than a comparison of trees. Every comparison of a statement whose normal
    forms are flagged falls back to the direct one, so a finding here costs time, not correctness."""
    t = next(r for r in recs if r["part"] == "timing")
    st = next(r for r in recs if r["part"] == "selfTest")
    for key, what in (("witness", "a proof-valued projection"),
                      ("hiddenProofWitness", "a proof whose type is Prop behind an irreducible definition")):
        w = st[key]
        print(f"Planted witness ({what}): direct {w['direct']}, normal forms with the audit "
              f"bypassed {w['normalAuditBypassed']}; flagged {w['proofs']}, so decided by direct: {w['verdict']}")
    fc = st["failedClassification"]
    print(f"Planted failed classification: {len(fc)} normal forms in one state, "
          f"{sum(r['fellBack'] for r in fc)} fell back to direct")
    bs = st["betweenStatements"]
    print(f"Planted flagged terms met again in a second statement: {sum(all(r['flagged']) for r in bs)} of {len(bs)} "
          "flagged both times")
    ct = st["constructors"]
    print(f"Planted constructors of a structure: {sum(r['flagged'] for r in ct)} of {len(ct)} flagged, the others "
          "not equal to their argument")
    print(f"Planted slow comparisons: {len(st['slow'])} not decided when the kernel is stopped, then "
          f"{', '.join('accepted' if r['verdict'] else 'rejected' for r in st['slow'])}")
    if t["method"] == "direct":
        print("Comparison by direct: the proof's type and each mutant as they are")
        return
    fb = sum(r.get("fallbacks", 0) for r in recs if r["part"] == "stmt")
    flags = t["auditProofs"] + t["auditStructCtors"] + t["auditUnitLike"]
    print(f"Comparison by {t['method']}: {fb} fallbacks to the direct comparison (bound "
          f"{t['nfBudget']} steps); audit of {t['auditNodes']} subterms of normal forms: "
          + ("nothing flagged" if not flags else
             f"proofs {t['auditProofs']}, structure constructors {t['auditStructCtors']}, "
             f"unit-like {t['auditUnitLike']}")
          + f"; met and harmless: {t['auditCleared']}")


def undecided_report(stmts, muts, expected, found):
    """The mutants on which the kernel gave no answer (docs/STATEMENT_MUTATION.md, "Not decided"): how many,
    listed by statement with the reason. They are never counted as rejected. Returns the problems: any
    that expected.json does not list."""
    known = {e["id"] for e in expected["undecided"]}
    by_decl = defaultdict(list)
    for m in muts:
        if m["survives"] is None:
            by_decl[m["decl"]].append(m)
    n = sum(map(len, by_decl.values()))
    total = Counter(m["decl"] for m in muts)
    print(f"Not decided (the kernel stopped before an answer; neither accepted nor rejected): {n} of {len(muts)} "
          f"mutants, in {len(by_decl)} of {len(stmts)} statements")
    problems = []
    for decl, ms in sorted(by_decl.items()):
        new = 0
        for m in ms:
            key = f"{decl}:{m['op']}#{m['i']}"
            found["undecided"].add(key)
            if key not in known:
                new += 1
                problems.append(f"not decided: {key} ({m['undecided']})")
        print(f"  {decl}: {len(ms)} of {total[decl]} mutants, {new} of them NEW "
              f"({'; '.join(sorted({m['undecided'] for m in ms}))})")
    return problems


# ---------------------------------------------------------------- report

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--quick", action="store_true")
    g.add_argument("--full", action="store_true")
    g.add_argument("--compare-methods", action="store_true",
                   help="Part 2 with both comparisons on every mutant; fails if they differ anywhere")
    ap.add_argument("--method", choices=("normal", "direct"), default="normal",
                    help="how --quick and --full compare a proof's type with a mutant (default: normal)")
    ap.add_argument("--modules", default="", help="--compare-methods only: these modules (comma-separated)")
    ap.add_argument("--only", default="", help="--compare-methods only: these declarations (comma-separated)")
    ap.add_argument("--skip", default="", help="--compare-methods only: not these declarations (comma-separated)")
    ap.add_argument("--direct-steps", type=int, default=None, metavar="N",
                    help="stop a direct comparison after N steps of the kernel, 0 for no bound "
                         "(default: directStepsDefault in StatementMutation.lean)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    args = ap.parse_args()
    t0 = time.time()
    build()
    t_build = time.time() - t0
    if args.compare_methods:
        recs = run_meta("part2", "both", args.modules, args.only, args.skip, name="compare",
                        direct_steps=args.direct_steps)
        problems = compare_report(recs)
        audit_report(recs)
        missed = compare_coverage(recs, args.modules, args.only)
        missed += count_report([r for r in recs if r["part"] == "stmt"], [r for r in recs if r["part"] == "mut"])
        print(f"wall time: {time.time() - t0:.0f} s (lake build {t_build:.0f} s)")
        if problems:
            print("FAILED: the two comparisons differ:\n  " + "\n  ".join(problems))
        if missed:
            print("FAILED: not compared:\n  " + "\n  ".join(missed))
        if problems or missed:
            sys.exit(1)
        print("compare methods: identical verdicts wherever both gave one")
        return
    mode = "full" if args.full else "quick"
    recs = run_meta(mode, args.method, direct_steps=args.direct_steps)
    t_meta = time.time() - t0 - t_build
    expected = json.loads(EXPECTED.read_text())
    problems = []
    for cat in CATEGORIES:
        for e in expected[cat]:
            if e.get("class") not in expected["classes"]:
                problems.append(f"expected.json: {e['id']} has no known class")
    found = defaultdict(set)   # category -> ids found in this run

    summ = next(r for r in recs if r["part"] == "hypSummary")
    unused = [r for r in recs if r["part"] == "hyp"]
    print(f"Part 1, unused hypotheses: {summ['theorems']} theorems, {summ['hypotheses']} hypotheses "
          f"({', '.join(f'{k} {v}' for d in summ['byKind'] for k, v in d.items())}); unused: {len(unused)}; "
          f"planted cases flagged: {len(summ['plantedFlagged'])} of {summ['plantedExpected']}")
    print(f"  left out as generated by Lean: "
          f"{', '.join(f'{n} {k}' for d in summ['generated'] for k, n in sorted(d.items()))}")
    known = {e["id"] for e in expected["unusedHypotheses"]}
    for r in unused:
        key = f"{r['decl']}:{r['binder']}"
        found["unusedHypotheses"].add(key)
        tag = "accepted" if key in known else "NEW"
        print(f"  {tag}: {r['module'].replace('.', '/')}.lean:{r['line']} {r['decl']} ({r['binder']} : {r['type']}), "
              f"{r['kind']}, {'shallow' if r['shallow'] else 'deep only'}")
        if key not in known:
            problems.append(f"unused hypothesis {key}")

    stmts = [r for r in recs if r["part"] == "stmt"]
    muts = [r for r in recs if r["part"] == "mut"]
    problems += count_report(stmts, muts, expected["counts" if args.full else "quick"])
    not_classified = unclassified(stmts, muts)
    problems += not_classified
    for r in (r for r in recs if r["part"] == "notTaken"):
        print(f"Numbered theorems that Part 2 does not take, with a suffix or in a namespace of their own: "
              f"{len(r['decls'])}")
    for r in stmts:
        if r["control"] is None:
            problems.append(f"control: not decided whether the proof of {r['decl']} checks against its own "
                            f"statement ({r['controlUndecided']})")
        elif not r["control"]:
            problems.append(f"control: the proof of {r['decl']} does not check against its own statement")
    # seeded: the ebook's ✱1·4, p ∨ q . ⊃ . p ∨ p (docs/FIDELITY.md), is one of ✱1·4's mutants, not a
    # tautology, and rejected by the proof
    slip = [m for m in muts if m["decl"] == "PM.Thm.perm" and m["src"] == "(PM.F.imp (PM.F.or p q) (PM.F.or p p))"]
    if not slip or slip[0]["taut"] is not False or slip[0]["survives"] is not False:
        problems.append("seeded: the ebook's reading of ✱1·4 is not a rejected, non-tautological mutant")
    else:
        print(f"Seeded: the ebook's ✱1·4 (p ∨ q . ⊃ . p ∨ p) is mutant {slip[0]['op']}#{slip[0]['i']} of ✱1·4: "
              "not a tautology, rejected")
    audit_report(recs)
    known = {e["id"] for e in expected["termSurvivors"]}
    for isF, label in ((True, "✱1–✱5"), (False, "from ✱9 on")):
        ss = [r for r in stmts if r["isF"] == isF]
        ms = [m for m in muts if (m["src"] != "") == isF]
        if not ss:
            continue
        surv = [m for m in ms if m["survives"]]
        c = Counter((m["op"].split()[0], m["taut"]) for m in ms)
        ops = ["orAnd", "dropAntecedent", "iffImp", "negate", "substOcc", "swap"]
        print(f"Part 2, {label}: {len(ss)} statements, {len(ms)} mutants, {len(surv)} accepted by the "
              f"original proof term")
        taut = "tautology" if isF else "skeleton a tautology"
        for op in ops:
            n = sum(v for (o, _), v in c.items() if o == op)
            print(f"  {op:15} {n:5} mutants, {c[(op, True)]:4} {taut}")
        for m in surv:
            key = f"{m['decl']}:{m['op']}#{m['i']}"
            found["termSurvivors"].add(key)
            print(f"  {'accepted' if key in known else 'NEW'} survivor: {key} {m['mutant']}")
            if key not in known:
                problems.append(f"term survivor {key}")
    problems += undecided_report(stmts, muts, expected, found)

    if args.full:
        t1 = time.time()
        # an unclassified mutant has failed the run; nothing is re-elaborated then, so that none is passed over
        re_res = [] if not_classified else run_reelab(stmts, muts, args.jobs)
        t_re = time.time() - t1
        ctrl = [r for r in re_res if r["key"] == "control"]
        bad = [r["decl"] for r in ctrl if r["compiles"] is False]
        mres = [r for r in re_res if r["key"] != "control"]
        surv = [r for r in mres if r["compiles"]]
        print(f"Re-elaboration of ✱1–✱5 proof scripts: {len(ctrl)} controls ({len(bad)} fail), "
              f"{sum(r['taut'] is True for r in mres)} tautological mutants and "
              f"{sum(r['taut'] is not True for r in mres)} others; {len(surv)} still compile, "
              f"{sum(r['compiles'] is None for r in re_res)} without a verdict ({t_re:.0f} s)")
        prim = {s["decl"] for s in stmts if s["isF"] and not has_script(s)}
        ptaut = [m for m in muts if m["decl"] in prim and m["taut"] is True]
        print(f"  not re-elaborated: {len(prim)} primitive propositions (Thm's constructors, no proof "
              f"script), {len(ptaut)} tautological mutants ({sum(m['op'].split()[0] != 'swap' for m in ptaut)} not "
              f"renamings); checked against the proof term only")
        problems += [f"re-elaboration control fails: {d}" for d in bad]
        problems += [f"no verdict on {r['decl']}:{r['key']}, re-elaborated: {r['noVerdict']}" for r in re_res
                     if r["compiles"] is None]
        known = {e["id"] for e in expected["scriptSurvivors"]}
        for r in surv:
            key = f"{r['decl']}:{r['key']}"
            found["scriptSurvivors"].add(key)
            print(f"  {'accepted' if key in known else 'NEW'} survivor: {key}")
            if key not in known:
                problems.append(f"script survivor {key}")
        t2 = time.time()
        hyps = [r for r in recs if r["part"] == "hypAll"]
        h_res = run_hyps(hyps, args.jobs)
        t_h = time.time() - t2
        ran = [r for r in h_res if r["compiles"] is not None]
        skipped = [r for r in h_res if r["compiles"] is None]
        comp = [r for r in ran if r["compiles"]]
        harness = [r for r in ran if r.get("harness")]
        print(f"Hypotheses replaced by True and recompiled: {len(ran)} "
              f"({sum(r['why'] == 'tactic' for r in ran)} in tactic proofs, "
              f"{sum(r['why'] != 'tactic' for r in ran)} sampled term proofs); {len(comp)} still compile; "
              f"{len(skipped)} not editable in the source ({t_h:.0f} s)")
        for why, n in Counter(r["skipped"] for r in skipped).items():
            print(f"  not editable: {n} ({why})")
        problems += [f"harness: error before {r['decl']} in {r['file']}" for r in harness]
        problems += [f"no verdict: {r['noVerdict']} on {r['file']}" for r in ran if r["noVerdict"]]
        known = {e["id"] for e in expected["droppableHypotheses"]}
        for r in comp:
            key = f"{r['decl']}:{r['binder']}"
            found["droppableHypotheses"].add(key)
            print(f"  {'accepted' if key in known else 'NEW'}: {r['module'].replace('.', '/')}.lean:{r['line']} "
                  f"{key} ({r['kind']}) compiles without it")
            if key not in known:
                problems.append(f"droppable hypothesis {key}")
        (WORK / "summary-full.json").write_text(json.dumps(
            {"reelab": re_res, "hyps": h_res}, indent=1, ensure_ascii=False))
    # entries no longer found: in --full every category is measured in full
    for cat in CATEGORIES if args.full else ():
        for e in expected[cat]:
            if e["id"] not in found[cat]:
                problems.append(f"stale entry of expected.json ({cat}): {e['id']}")
    jobs = f" with --jobs {args.jobs}" if args.full else ""  # --quick recompiles nothing, and has no use for them
    print(f"wall time: {time.time() - t0:.0f} s{jobs} (lake build {t_build:.0f} s, Lean meta-program {t_meta:.0f} s)")
    if problems:
        print("FAILED:\n  " + "\n  ".join(problems))
        sys.exit(1)
    print("statement mutation: no unexpected finding")


if __name__ == "__main__":
    main()

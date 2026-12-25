#!/usr/bin/env python3
"""The statements of PM written a second time by another AI model, compared with ours (docs/VERIFICATION.md, "The statements,
written twice"; Checks/SecondStatement/README.md says who wrote what, and from which text).

    python3 scripts/second_statement.py --check    # run Lean on every row of data/second_statement.tsv, and compare the page
    python3 scripts/second_statement.py --check --chapters "33 35"     # only these chapters
    python3 scripts/second_statement.py --page     # no Lean: does the page's table agree with the data file?
    python3 scripts/second_statement.py --write    # no Lean: write the page's table from the data file

data/second_statement.tsv has a row for each proposition: its number, how the two statements stand to each other (`verdict`), what
joins them if they are not one formula (`by`), the Lean theorem compared, and, for one that was found to say less than the page and
was widened or has a wider theorem beside it, in what (`widened`). The file is refused if a chapter of the ledgers from ✱30 to ✱73, or a
proposition of one, has no row, or if a verdict and what it rests on do not go together. Checks/SecondStatement/Check.lean compares the row's two statements again, and has Lean's kernel
check a proof of the one from the other where the row says that it follows. Then it changes one sign in the other model's statement,
and the same comparison has to fail; and so it has to for five statements of ours with a planted fault: in a letter, a type, a premise,
a printed hypothesis, and a letter of a numbered theorem that has a wider one beside it. A search that does not come to an end shows
nothing: it is reported as undecided, and fails the check. The exit code is 0 only if every row is as the file says and every altered statement failed.
The library has to be built first (`lake build`). The compiled files are written under .lake/second_statement.
"""
import argparse
import collections
import json
import os
import pathlib
import re
import resource
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "second_statement.tsv"
PAGE = ROOT / "docs" / "VERIFICATION.md"
SRC = ROOT / "Checks" / "SecondStatement"
OUT = ROOT / ".lake" / "second_statement"
BEGIN, END = "<!-- second-statement:begin -->", "<!-- second-statement:end -->"
NUMBER = re.compile(r"✱(\d+)·(\d+)")
# the verdicts, and what the page calls them
VERDICTS = ["same", "equivalent", "ours wider", "check", "check, term", "different"]
# what may join the two statements under each verdict; Check.lean tests that it does
REASONS = {"same": {""}, "check": {""}, "check, term": {"", "brackets"}, "different": {""},
           "equivalent": {"brackets", "scope", "similarity", "relative product", "premise", "types"},
           "ours wider": {"no axiom of reducibility", "brackets; no axiom of reducibility", "two letters where the print has one"}}
# The rows below were gone through one by one; the table has to say of each just what stands here, and of no other.
# what our numbered statement left out, where it said less than the page: 8 widened, and 12 with a wider theorem beside them
WIDENED = {
    "✱33·28": "the types of the other terms", "✱33·29": "the types of the other terms",
    "✱35·93": "the types of the other terms", "✱35·931": "the types of the other terms",
    "✱35·94": "the types of the other terms", "✱35·941": "the types of the other terms",
    "✱37·71": "the premise on κ", "✱37·711": "the premise on κ", "✱37·712": "the premise on κ", "✱37·713": "the premise on κ",
    "✱38·31": "the condition on ♀",
    "✱50·76": "the types of the other terms", "✱50·761": "the types of the other terms",
    "✱54·44": "the condition on φ", "✱54·441": "the condition on φ", "✱54·442": "the condition on φ",
    "✱54·443": "the condition on φ", "✱54·45": "the condition on φ", "✱54·451": "the condition on φ",
    "✱54·452": "the condition on φ"}
# what the theorem of ByHand.lean is about, where the two were joined by hand
BY_HAND = {"✱42·22": "relative product", "✱71·2": "types", **dict.fromkeys(
    ["✱32·4", "✱33·17", "✱34·63", "✱37·3", "✱37·301", "✱55·58", "✱55·581", "✱55·582", "✱55·583", "✱55·61", "✱71·6", "✱72·504",
     "✱73·43"], "scope")}
FIRST, LAST = 30, 73  # the chapters compared: a row for every proposition that their ledgers have
# statements of ours with one fault each, and one as it is, by which they are judged (Check.lean)
FAULTS = {("37_2", "right"): "passed", ("37_2", "letter"): "refused", ("35_41", "type"): "refused",
          ("43_1", "premise"): "refused", ("71_31", "hypothesis"): "refused", ("50_76", "numbered"): "refused"}
HEADS = ["Same formula after definitions and proved conditions are supplied", "Equivalent", "Ours says more",
         "Same as a second theorem of ours", "The same but for a condition", "Different"]


def owed():
    """The numbers that must have a row: the assertions in the ledgers of the chapters compared, and of any later chapter that
    the other model's files have."""
    theirs = set(re.findall(r"^def b(\d+)_\d+ : Prop", "\n".join(p.read_text(encoding="utf-8")
                                                               for p in (SRC / "Theirs").glob("*.lean")), re.M))
    out = []
    for p in sorted((ROOT / "data").glob("star*_ledger.json")):
        m = re.fullmatch(r"star(\d+)_ledger", p.stem)
        if m and (FIRST <= int(m[1]) <= LAST or m[1] in theirs):
            out += [x["id"].replace("*", "✱").replace(".", "·") for x in json.loads(p.read_text(encoding="utf-8"))
                    if x["category"] == "assertion"]
    return out


def wrong(r):
    """What does not go together in a row, or None."""
    n = r["number"][1:].replace("·", "_")
    if r["by"] not in REASONS[r["verdict"]]:
        return f"{r['by']!r} is no reason for {r['verdict']!r}"
    if not (r["theorem"].startswith(f"check_star{n}_") if r["verdict"].startswith("check") else r["theorem"] == f"q{n}"):
        return f"{r['theorem']} is not a theorem for {r['verdict']!r}"
    if r["widened"] != WIDENED.get(r["number"], ""):
        return f"in what ours said less than the page is {WIDENED.get(r['number'], 'nothing')!r} here, not {r['widened']!r}"
    if r["by"] != BY_HAND.get(r["number"], "") and (r["number"] in BY_HAND or r["by"] in BY_HAND.values()):
        return f"joined by hand by {BY_HAND.get(r['number'], 'nothing')!r}, not {r['by']!r}"


def rows():
    lines = DATA.read_text(encoding="utf-8").splitlines()
    if lines[0].split("\t") != ["number", "verdict", "by", "theorem", "widened"]:
        raise SystemExit("data/second_statement.tsv: not the five columns expected")
    out = [dict(zip(("number", "verdict", "by", "theorem", "widened"), l.split("\t"), strict=True)) for l in lines[1:]]
    for r in out:
        if not NUMBER.fullmatch(r["number"]) or r["verdict"] not in VERDICTS:
            raise SystemExit(f"data/second_statement.tsv: {r}")
    if len({r["number"] for r in out}) != len(out):
        raise SystemExit("data/second_statement.tsv: a number twice")
    for r in out:
        if wrong(r):
            raise SystemExit(f"data/second_statement.tsv: {r['number']}: {wrong(r)}")
    have, want = {r["number"] for r in out}, set(owed())
    if have != want:
        raise SystemExit(f"data/second_statement.tsv: no row for {sorted(want - have)[:9]}, a row too many for {sorted(have - want)[:9]}")
    return out


def chapter(r):
    return NUMBER.fullmatch(r["number"])[1]


def spans(numbers):
    """30, 31, 32, 34 as "✱30 to ✱32, ✱34"."""
    runs = []
    for n in sorted(map(int, numbers)):
        if runs and n == runs[-1][1] + 1:
            runs[-1][1] = n
        else:
            runs.append([n, n])
    return ", ".join(f"✱{a}" if a == b else f"✱{a} to ✱{b}" for a, b in runs)


def table(data):
    """The page's table, a line for each chapter, and the sentence before it."""
    by = collections.OrderedDict()
    for r in data:
        by.setdefault(chapter(r), []).append(r)
    count = lambda rs, v: sum(r["verdict"] == v for r in rs)
    wide = [r for r in data if r["widened"]]
    beside = sum(r["verdict"].startswith("check") for r in wide)
    lines = [f"The table covers {spans(by)}: {len(data):,} propositions. {len(wide)} of our numbered statements said less than the "
             f"page: {len(wide) - beside} have been widened, and {beside} have a wider theorem beside them.", "",
             "| Chapter | Propositions | " + " | ".join(HEADS) + " | Widened, or a wider one beside it |",
             "|---|" + "---|" * (len(HEADS) + 2)]
    for c, rs in [*by.items(), (None, data)]:
        name = f"✱{c}" if c else "All"
        lines.append(f"| {name} | {len(rs):,} | " + " | ".join(f"{count(rs, v):,}" for v in VERDICTS) +
                     f" | {sum(bool(r['widened']) for r in rs)} |")
    return "\n".join(lines)


def region(text):
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        raise SystemExit(f"docs/VERIFICATION.md: {BEGIN} and {END} are not there once each")
    i, j = text.index(BEGIN) + len(BEGIN), text.index(END)
    return i, j


def page(write):
    text = PAGE.read_text(encoding="utf-8")
    i, j = region(text)
    new = f"\n{table(rows())}\n"
    if write:
        PAGE.write_text(text[:i] + new + text[j:], encoding="utf-8")
        return []
    return [] if text[i:j] == new else ["docs/VERIFICATION.md's table is not that of data/second_statement.tsv: run --write"]


def run(chapters):
    """Lean's verdict on the rows of the chapters: a list of what is wrong."""
    t = time.time()
    base = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    names = ["Compare"] + sorted("Theirs/" + p.stem for p in (SRC / "Theirs").glob("*.lean")) + ["ByHand"]
    (OUT / "SecondStatement" / "Theirs").mkdir(parents=True, exist_ok=True)

    def compiled(name, out=(), **more):
        p = subprocess.run(["lake", "env", "env", f"LEAN_PATH={base}:{OUT}", "lean", *out, f"Checks/SecondStatement/{name}.lean"],
                           cwd=ROOT, env={**env, **more}, capture_output=True, text=True)
        return p.returncode, p.stdout + p.stderr
    for n in names:
        rc, text = compiled(n, ["-o", str(OUT / "SecondStatement" / f"{n}.olean")])
        if rc:
            return [f"Checks/SecondStatement/{n}.lean does not compile:\n{text[:2000]}"]
    data = [r for r in rows() if chapter(r) in chapters]
    bad, open_, seen, faults, altered, theorems = [], [], {}, {}, 0, 0
    # a few chapters to a process
    for i in range(0, len(chapters), 5):
        rc, text = compiled("Check", SECOND_CHAPTERS=" ".join(chapters[i:i + 5]))
        for l in text.splitlines():
            f = l.split("\t")
            if f[0] == "ROW":
                seen["✱" + f[1].replace("_", "·")] = f[2]
                altered += f[3] == "altered"
            elif f[0] == "FAULT":
                faults[f[1], f[2]] = f[3]
            elif f[0] == "THEOREMS":
                theorems += int(f[1])
            elif "UNDECIDED" in l:
                open_.append(l)
            else:
                bad.append(l)
        if rc and not bad and not open_:
            bad.append(f"Checks/SecondStatement/Check.lean: exit code {rc}")
        u = resource.getrusage(resource.RUSAGE_CHILDREN)
        print(f"{spans(chapters[i:i + 5])}: {time.time() - t:.0f} s so far, {u.ru_utime + u.ru_stime:.0f} s of processor time",
              flush=True)
    bad += [f"no result, a search did not come to an end: {l}" for l in open_]
    bad += [f"{r['number']}: not reached" for r in data if seen.get(r["number"]) != r["verdict"]] if not bad else []
    want = {k: v for k, v in FAULTS.items() if k[0].split("_")[0] in chapters}
    bad += [f"{n}, ours with a fault ({what}): {faults.get((n, what))}, not {v}" for (n, what), v in want.items()
            if faults.get((n, what)) != v]
    print(f"{len(seen)} of {len(data)} propositions are as data/second_statement.tsv says; one altered statement for each of "
          f"{altered}, all told apart; {sum(v == 'refused' for v in faults.values())} statements of ours with a fault, all refused; "
          f"{theorems} theorems checked by the kernel, no axiom")
    print(", ".join(f"{v} {n}" for v, n in collections.Counter(seen.values()).most_common()))
    return bad


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group(required=True)
    for m in ("check", "page", "write"):
        mode.add_argument(f"--{m}", action="store_true")
    ap.add_argument("--chapters", help="with --check: these only, as \"33 35\"")
    a = ap.parse_args()
    every = list(dict.fromkeys(chapter(r) for r in rows()))
    bad = page(a.write)
    if a.check:
        some = a.chapters.split() if a.chapters else every
        if not set(some) <= set(every):
            raise SystemExit("the chapters are " + " ".join(every))
        bad += run(some)
    for b in bad:
        print(b)
    print("failed" if bad else "passed")
    return bool(bad)


if __name__ == "__main__":
    sys.exit(main())

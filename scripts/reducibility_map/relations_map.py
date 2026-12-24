#!/usr/bin/env python3
"""The map of which propositions of ✱30 to ✱38 need the axiom of reducibility (docs/REDUCIBILITY_MAP_RELATIONS.md).

    python3 scripts/reducibility_map/relations_map.py --update   # run Lean, write the data file and the page's tables
    python3 scripts/reducibility_map/relations_map.py --check    # run Lean again and compare with the data file
    python3 scripts/reducibility_map/relations_map.py --check --parts 33.1,34.2     # the same for the numbers that begin so
    python3 scripts/reducibility_map/relations_map.py --page     # no Lean: does the page agree with the data file?
    python3 scripts/reducibility_map/relations_map.py --tables   # no Lean: write the page's tables from the data file

Map.lean finds the labels, as it does for ✱12 to ✱25 (reducibility_map.py), here for each of the page's three readings. A label N or S
is a theorem that Lean's kernel accepted, with no axiom, in that run. Where the searches find neither a proof nor a structure within
their limits, and there is no result by hand, the data say O: no result recorded. The searches count their steps and do not look at
the clock, so that a run finds the same labels again. A chapter is run in parts, one process for each first digit after the point;
-j parts at a time. A process can need 5 GB of memory.

The key "with" of a row names the labels N of the three readings that become S where statements about classes are granted besides as
functions of individuals (PM/WithoutRed/Contexts.lean): "contexts" in both extensions, "statements" in the wider alone. Of every other N the
same run had Lean check that it is one in the extended systems too.
"""
import argparse
import collections
import json
import pathlib
import re
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from reducibility_map import chapter, dump, mark, number, rows_of, run_chapter  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[2]
DATA = ROOT / "data" / "reducibility_map_relations.json"
PAGE = ROOT / "docs" / "REDUCIBILITY_MAP_RELATIONS.md"
CHAPTERS = ["30", "31", "32", "33", "34", "35", "36", "37", "38"]
WHOLE = ["30", "31", "36", "38"]  # short enough for one process each
LONG = ["37.7", "36", "35.4", "37.2", "37.3", "35.9", "34.5", "37.4", "35.8", "34.2", "34.3"]  # begun first
ANY, PRED = "any function", "a predicative function"
# the data's keys: P for a predicative function, L for any, and what is granted: nothing, or what the page's reading 1, 2 or 3 grants
CASES = [("P0", PRED, "nothing"), ("P1", PRED, "1, matrices"), ("P2", PRED, "2, first-order functions of individuals"),
         ("P3", PRED, "3, what the argument presupposes"), ("L0", ANY, "nothing"), ("L1", ANY, "1, matrices"),
         ("L3", ANY, "3, what the argument presupposes")]
SIDES = {"functions": " (f)", "individuals": " (x)", "variables": " (e)", "orders": " (o)"}  # the bound that a refutation keeps to
# what fails on the third reading: for individuals, as the page's table has it, and where a class or a function stands for one
FAIL = ["✱37·351·354", "✱37·71·711·712·713", "✱38·1·101·11·12·13·131·21·24"]
ELSEWHERE = ["✱33·13", "✱38·2·22·23", "✱38·3"]
# counted under (x) and under (e), and refuted by (f) as well (not_37_31_functions to not_37_713_functions)
BY_MATRICES_TOO = [("individuals", ["✱37·31·311"]), ("variables", ["✱37·71·711·712·713"])]
# where statements about classes are granted besides: F!{x̂(xRy)} as a function of y and F!{ŷ(xRy)} as a function of x, or all formulas of `St`
EXTENSIONS = ["contexts", "statements"]
READINGS = [("P1", "1, matrices"), ("P2", "2, first-order functions of individuals"), ("P3", "3, what the argument presupposes")]

def order(row):
    head, tail = row["name"][1:].split("_")
    return head, tail


def measure(jobs, only=None):
    """The rows as Lean finds them now, in all parts or in some. A part is run whole: a proof can use what was proved before it there."""
    parts = WHOLE + [f"{c}.{d}" for c in CHAPTERS if c not in WHOLE for d in range(1, 10)]
    if only:
        if not set(only) <= set(parts):
            raise SystemExit("the parts are " + ", ".join(parts))
        parts = list(only)
    parts.sort(key=lambda p: LONG.index(p) if p in LONG else len(LONG))
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        rows = [row for part in pool.map(lambda c: run_chapter(c, tmp), parts) for row in part]
    return sorted(rows, key=order)


def merged(found):
    """The rows found, and the committed ones for the propositions that were not looked at."""
    names = {r["name"] for r in found}
    return sorted(found + [r for r in json.loads(DATA.read_text(encoding="utf-8")) if r["name"] not in names], key=order)


def listed(rows):
    """The propositions, chapter by chapter: ✱33·18·181."""
    groups = collections.OrderedDict()
    for r in rows:
        head, tail = order(r)
        groups.setdefault(head, []).append(tail)
    return ", ".join(f"✱{head}·" + "·".join(tails) for head, tails in groups.items())


def count(rows, key, v):
    return sum(r[key]["v"] == v for r in rows)


def check_order(rows):
    """What holds with less comprehension holds with more, and what holds of any function holds of a predicative one. The proofs on the
    first reading use the restricted matrices only, and these the other two readings grant as well."""
    for r in rows:
        for less, more in (("L0", "L1"), ("L1", "L3"), ("P0", "P1"), ("P1", "P2"), ("P1", "P3"), ("L0", "P0"), ("L1", "P1"), ("L3", "P3")):
            if r[less]["v"] == "S" and r[more]["v"] != "S":
                raise SystemExit(f"{number(r)}: {less} is S and {more} is {r[more]['v']}")
            if r[more]["v"] == "N" and r[less]["v"] != "N":
                raise SystemExit(f"{number(r)}: {more} is N and {less} is {r[less]['v']}")
        for key, change in r.get("with", {}).items():
            if r[key]["v"] != "N" or change not in EXTENSIONS:
                raise SystemExit(f"{number(r)}: {key} is {r[key]['v']}, and 'with' says {change}")


def extended(row, key, extension):
    """The label N or S where statements about classes are granted besides."""
    change = row.get("with", {}).get(key)
    return "S" if change in ("contexts", extension) else row[key]["v"]


def extensions(rows):
    out = ["| Reading | N | S | N, with F!{x̂(xRy)} and F!{ŷ(xRy)} | S | N, with all such statements | S |", "|---|---|---|---|---|---|---|"]
    out += rows_of([name, *(count(rows, key, v) for v in "NS"), *(sum(extended(r, key, e) == v for r in rows) for e in EXTENSIONS for v in "NS")]
                   for key, name in READINGS)
    return "\n".join(out)


def counts(rows):
    out = ["| Letters stand for | Granted as predicative | N | S | – |", "|---|---|---|---|---|"]
    out += rows_of([letters, grant, *(count(rows, key, v) for v in "NSO")] for key, letters, grant in CASES)
    out += ["", "By chapter, for predicative letters, on each of the three readings:", "",
            "| Chapter | Proofs that use the axioms | 1: N | 1: S | 1: – | 2: N | 2: S | 2: – | 3: N | 3: S | 3: – |",
            "|---|---|---|---|---|---|---|---|---|---|---|"]
    out += rows_of([name, len(group), *(count(group, key, v) for key in ("P1", "P2", "P3") for v in "NSO")]
                   for name, group in [(f"✱{c}", [r for r in rows if chapter(r) == c]) for c in CHAPTERS] + [("all", rows)])
    return "\n".join(out)


def unrecorded(rows):
    out = ["| Letters stand for | Granted as predicative | No result recorded |", "|---|---|---|"]
    out += rows_of([letters, grant, listed([r for r in rows if r[key]["v"] == "O"])] for key, letters, grant in CASES
                   if count(rows, key, "O"))
    return "\n".join(out)


def why(row, key):
    """The label, with the bound of an N where matrices or more are granted. An S has (i) for a proof at individuals only, but on the
    third reading, where all are, it has (p) if the proof uses apparent variables for functions as well, and (l) if it is for letters of the
    kind of PM/WithoutRed/Renaming.lean. (k): it fails there for another kind of argument. (c) and (s): an N that becomes S if statements about
    classes are granted, (s) in the wider extension alone."""
    cell = row[key]
    how = cell.get("how", "")
    label = {"O": "–", "N": "N" + ("" if key in ("P0", "L0") else SIDES.get(how, "")),
             "S": "S" + (" (p)" if how.startswith("functions") else "") + (" (l)" if how.endswith("letters") else "")
             if key in ("P3", "L3") else mark(cell)}[cell["v"]]
    label += {None: "", "contexts": " (c)", "statements": " (s)"}[row.get("with", {}).get(key)]
    return label + (" (k)" if key == "P3" and "K" in row else "")


def table(rows):
    out = ["| Proposition | 1, matrices | 2, first-order for individuals | 3, presupposed | Any function, 1 | Any function, 3 | "
           "Predicative, nothing granted | Any function, nothing granted |", "|---|---|---|---|---|---|---|---|"]
    return "\n".join(out + rows_of([number(r), *(why(r, k) for k in ("P1", "P2", "P3", "L1", "L3", "P0", "L0"))] for r in rows))


def named(groups):
    return {f"{head}·{tail}" for head, *tails in (group.split("·") for group in groups) for tail in tails}


def sentences(rows):
    """What the page's own prose says with a number in it."""
    sides = collections.Counter(r["P1"].get("how") for r in rows if r["P1"]["v"] == "N")
    fail = [r for r in rows if r["P3"]["v"] == "N"]
    if {number(r) for r in fail} != named(FAIL) or {number(r) for r in rows if "K" in r} != named(ELSEWHERE):
        raise SystemExit("the page has another list of what fails on the third reading")
    if any(count(rows, key, "O") for key, _ in READINGS):
        raise SystemExit("the page says that there is a result for every proposition on each of the three readings")
    if any(r["P1"]["v"] != "N" or r["P2"]["v"] != "N" for r in fail):
        raise SystemExit("the page says that what fails on the third reading fails on the first and on the second")
    too = {how: named(groups) for how, groups in BY_MATRICES_TOO}
    if any(not names <= {number(r) for r in rows if r["P1"].get("how") == how} for how, names in too.items()):
        raise SystemExit("the page says that what fails by (f) as well is counted under (x) or under (e)")
    second = {number(r) for r in rows if r["P2"]["v"] == "S" and r["P1"]["v"] == "N"}
    if second != {number(r) for r in rows if r["P1"].get("how") == "individuals" and r["P1"]["v"] == "N"} - too["individuals"]:
        raise SystemExit("the page says that what fails by (x) alone is a theorem on the second reading")
    # these three fail where F!(φ!ẑ, x) is granted as a function of x and less as functions of functions
    assigned = named(["✱38·22·23·3"])
    if {number(r) for r in rows if r["P3"].get("how", "").endswith("letters")} != assigned:
        raise SystemExit("the page says which proofs on the third reading put other letters for letters")
    nso = {k: [count(rows, k, v) for v in "NSO"] for k in ("P1", "P2", "P3")}
    matrices = sides["functions"] + sum(map(len, too.values()))
    third = [r for r in rows if r["P3"]["v"] == "S"]
    wide = [r for r in third if r["P3"].get("how", "").startswith("functions")]
    general = [r for r in rows if r["P1"]["v"] == "S" and "individuals" not in r["P1"].get("how", "")]
    kept = [r for r in rows if r["L1"]["v"] == "N" and r["L3"]["v"] == "S"]
    cells = {k: "| {} | {} |".format(*nso[k]) for k in nso}
    narrow, broad = ([r for r in rows if r.get("with", {}).get("P1") == e] for e in EXTENSIONS)
    regained = [r for r in rows if "P3" in r.get("with", {})]
    if {number(r) for r in regained} != named(["✱37·71·711·712·713"]) or any("P2" in r.get("with", {}) for r in rows):
        raise SystemExit("the page says what becomes a theorem on the second and on the third reading where statements about classes are granted")
    if not {number(r) for r in narrow + broad} <= second:
        raise SystemExit("the page says that the extensions of the first system make theorems of propositions that are theorems of the second")
    return [f"proves {len(third)} of the {len(rows)} propositions whose proofs in this library use the axioms",
            f"{cells['P1']} | **2. ", f"{cells['P2']} | **3. ", f"{cells['P3']} ",
            f"[The other {len(fail)}](#the-{len(fail)}-that-fail-on-the-third-reading) are not",
            f"## The {len(fail)} that fail on the third reading",
            *(f"| {group} |" for group in FAIL + ELSEWHERE),
            f"All {len(fail)} fail on the first and on the second as well",
            f"{len(general)} of the {len(third)} are proved for every type",
            f"**All {nso['P1'][1]} proofs recorded here on the first reading hold on the second.** They",
            f"There {len(second)} propositions more are theorems",
            f"{len(wide)} of the {len(third)} proofs use apparent variables for functions as well as for individuals",
            f"The other {len(third) - len(wide)} use none but those for individuals",
            f"{sides['functions']} of them by (f), {sides['individuals']} by (x) and {sides['variables']} by (e)",
            f"The other {len(second)} marked (x) are theorems there",
            f"In this way {matrices} of the {nso['P1'][0]} fail, and {matrices} of the {nso['P2'][0]}",
            f"in it the {nso['P2'][0]} and the {nso['P2'][1]} are the same",
            f"In it the {len(fail)} fail as well",
            f"and the {len(third) - len(wide)} proofs hold; of the other {len(wide) - len(assigned)} marked (p)",
            f"The seven are {listed(narrow)}, and the wider adds {listed(broad)}.",
            f"{len(narrow)} of the {nso['P1'][0]} become theorems in the narrower extension, and {len(narrow) + len(broad)} in the wider",
            f"{len(second) - len(narrow) - len(broad)} of the {len(second)} propositions that the second proves and the first does not still fail in it",
            f"{len(kept)} propositions that fail with matrices alone are then theorems for every function",
            f"{sum('W' in r for r in rows)} of the {count(rows, 'L3', 'N')} fail also where one of the letters is x = a",
            f"<summary>The {len(rows)} propositions, with their labels in the seven cases</summary>"]


def page(text, rows):
    check_order(rows)
    for name, body in (("counts", counts(rows)), ("extensions", extensions(rows)), ("unrecorded", unrecorded(rows)), ("propositions", table(rows))):
        pattern = re.compile(rf"(<!-- begin {name} -->\n).*?(<!-- end {name} -->)", re.S)
        text, n = pattern.subn(lambda m: m.group(1) + body + "\n" + m.group(2), text)
        if n != 1:
            raise SystemExit(f"{PAGE.name}: region {name} not found once")
    prose = " ".join(text.split())
    for sentence in sentences(rows):
        if sentence not in prose:
            raise SystemExit(f"{PAGE.name} does not say: {sentence}")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    for flag in ("--update", "--check", "--page", "--tables"):
        mode.add_argument(flag, action="store_true")
    parser.add_argument("-j", type=int, default=2, help="parts at a time, each with up to 5 GB of memory (default: 2)")
    parser.add_argument("--parts", help="with --check or --update: these parts only, as 33.1,34.2,36")
    args = parser.parse_args()
    only = args.parts.split(",") if args.parts else None
    if args.update:
        rows = measure(args.j, only)
        if only:
            rows = merged(rows)
        DATA.write_text(dump(rows), encoding="utf-8")
        PAGE.write_text(page(PAGE.read_text(encoding="utf-8"), rows), encoding="utf-8")
        return 0
    found = measure(args.j, only) if args.check else None
    rows = json.loads(DATA.read_text(encoding="utf-8"))
    if args.check and only:
        found = merged(found)
    if args.tables:
        PAGE.write_text(page(PAGE.read_text(encoding="utf-8"), rows), encoding="utf-8")
        return 0
    if args.check and dump(found) != DATA.read_text(encoding="utf-8"):
        print(f"{DATA.name} differs from what Lean finds now: run --update. Rows found now and not in the file:", file=sys.stderr)
        print("\n".join(json.dumps(r, ensure_ascii=False, sort_keys=True) for r in found if r not in rows), file=sys.stderr)
        return 1
    if page(PAGE.read_text(encoding="utf-8"), rows) != PAGE.read_text(encoding="utf-8"):
        print(f"{PAGE.name} differs from {DATA.name}: run --update", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""How many propositions of ✱30 to ✱81 are theorems without the axiom of reducibility, at the lowest types, and what gives the others.

    python3 scripts/reducibility_map/to_star81_count.py [--check]

✱30 to ✱56 are counted by lowest_types_count.py. For ✱60 to ✱62, ✱70 to ✱74, ✱80 and ✱81 this counts, from the repository's files and without Lean:

- the numbered assertions, from data/star*_ledger.json;
- those whose theorem in PM/Star60.lean to PM/Star81.lean does not have the premise `[Reducibility S]`;
- of the others the theorems (`pred_…` and the commands `granted` under PM/WithoutRed/);
- and the lists of PM/WithoutRed/TwoSteps/ToStar81.lean, by what gives them. For ✱60 to ✱73 they must be the refuted ones (`fails_…`); the 28 of ✱73 on "sm" are refuted on the reading of p. 57 only.

It fails if a number is in none or in two of these groups. With --check it also fails if docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md does not have the figures. It reads names; that each is a theorem, and says what it should, is checked by Lean."""
import json
import re
import sys

from lowest_types_count import ROOT, assertions, chapter, failing, figures, without_axiom
import lowest_types_count as first

CHAPTERS = [60, 61, 62, 70, 71, 72, 73, 74, 80, 81]
PAGE = ROOT / "docs" / "REDUCIBILITY_AT_THE_LOWEST_TYPES.md"
CORRECTED = (*first.CORRECTED, "55.281", "55.35", "56.121", "56.261", "72.23", "73.511", "74.511", "81.23")  # with another letter or sign than the print of 1910: docs/FIDELITY.md
WORDS = {8: "eight", 9: "nine", 10: "ten", 11: "eleven", 12: "twelve", 13: "thirteen", 14: "fourteen"}
BY_LETTERS = 13  # of ✱40 to ✱43, theorems if only letters may stand as arguments in a matrix: counted when the chapters were gone through, and in no list of the repository
IMPLIED = {"IdentGiven", "Identity", "UnitIdentity", "ExclusiveSums", "SumsGiven", "SimCF", "SimLF", "SimGiven"}  # had from HU, or from SimF


def sources():
    return (path.read_text(encoding="utf-8") for path in sorted((ROOT / "PM/WithoutRed").glob("*.lean")))


def theorems():
    found = set()
    for source in sources():
        found |= {f"{a}.{b}" for a, b in re.findall(r"^theorem pred_(\d+)_(\d+)\b", source, re.M)}
        for command in re.findall(r"^granted((?: q\d+_\d+)+)", source, re.M):
            found |= {n[1:].replace("_", ".") for n in command.split()}
    return {n for n in found if chapter(n) in CHAPTERS}


def refuted():
    return {f"{a}.{b}" for source in sources() for a, b in re.findall(r"^theorem fails_(6[0-2]|7[0-3])_(\d+)\b", source, re.M)}


def groups():
    """{number: what gives it}"""
    source = (ROOT / "PM/WithoutRed/TwoSteps/ToStar81.lean").read_text(encoding="utf-8")
    found = {}
    for name, more, items in re.findall(r'^group (\w+) "(?:[^"\\]|\\.)*" from((?: \w+)*) :((?:\s+\w+_\d+_\d+(?:_[xyc])?)+)', source, re.M):
        how = "SimF alone" if name == "The28" else " and ".join(["HU"] + [p for p in more.split() if p not in IMPLIED | {"HU"}])
        for a, b in re.findall(r"\b[a-zA-Z_]+_(\d+)_(\d+)", items):
            if found.setdefault(f"{a}.{b}", how) != how:
                raise SystemExit(f"✱{a}·{b} is in two groups")
    return found


def later():
    first.CHAPTERS = CHAPTERS
    numbers = assertions()
    if len(set(numbers)) != len(numbers):
        raise SystemExit("a number twice in the ledgers")
    free = set(without_axiom(numbers))
    yes, given = theorems() - free, groups()
    if {n for n in given if chapter(n) < 74} != refuted():
        raise SystemExit(f"ToStar81.lean and the refutations differ: {sorted({n for n in given if chapter(n) < 74} ^ refuted())}")
    parts = [free, yes, set(given)]
    if sum(map(len, parts)) != len(numbers) or set().union(*parts) != set(numbers):
        raise SystemExit(f"a number in no group, or in two: {sorted(set(numbers) ^ set().union(*parts))[:20]}")
    return numbers, parts, given


def numbered(numbers):
    """41.32, 41.33 and 42.1 as ✱41·32·33, ✱42·1"""
    chapters = {}
    for n in numbers:
        a, b = n.split(".")
        chapters.setdefault(a, []).append(b)
    return ", ".join("✱" + "·".join([a, *bs]) for a, bs in chapters.items())


def double():
    """The numbers about any double function, proved for x, y and an individual: those with the endings _x, _y and _c in the lists."""
    found = {}
    for name in ("Strength", "ToStar81"):
        for a, b, end in re.findall(r"_(\d+)_(\d+)_([xyc])\b", (ROOT / f"PM/WithoutRed/TwoSteps/{name}.lean").read_text(encoding="utf-8")):
            found.setdefault(f"{a}.{b}", set()).add(end)
    if any(ends != set("xyc") for ends in found.values()):
        raise SystemExit("a double function not taken in all three cases")
    return list(found)


def check(f, rows, by_use):
    """The figures and lists that the page must have."""
    page = " ".join(PAGE.read_text(encoding="utf-8").split())
    wanted = [f"| {name} | " + " | ".join(f"{x:,}" for x in row) + " |" for name, row in rows.items()]
    total, _, others, fail, orders = rows["all"]
    early = {how: [n for n, h in f["fails"].items() if h in hows] for how, hows in (("one", ("identity", "sum")), ("both", ("both",)))}
    one = by_use["HU"]
    split = [len(early["one"]), sum(chapter(n) < 74 for n in one), sum(chapter(n) > 73 for n in one)]
    wanted += [f"| the first sum only | {sum(split)}: {split[0]} of ✱30 to ✱56, {split[1]} of ✱60 to ✱73, {split[2]} of ✱74 to ✱81 |"]
    for words, numbers in (("both sums", early["both"]), ("the first sum and x̂(xRα)", by_use["HU and ColsF"]), ("the first sum and sm", by_use["HU and SimF"]), ("sm only, written out", by_use["SimF alone"])):
        wanted.append(f"| {words} | {len(numbers)}: {numbered(numbers)} |")
    wanted += [f"Of the {total:,} assertions counted below, {fail} are then not theorems on p. 57, and {orders} on p. 56", f"among the {others:,}", f"{f['uses']['identity']} of the {f['all'][3]}",
               f"the other {fail - len(by_use['HU and SimF']) - len(by_use['SimF alone'])}"]
    failing = [n for n in CORRECTED if n in f["fails"] or any(n in ns for ns in by_use.values())]
    star = lambda ns: ["✱" + n.replace(".", "·") for n in ns]
    *head, last = star(failing)
    wanted.append(f"- {WORDS[len(CORRECTED)].capitalize()} are [corrected](FIDELITY.md) in a sign or a letter: {', '.join(star(n for n in CORRECTED if n not in failing))} and, of the {fail}, {', '.join(head)} and {last}.")
    special = double()
    wanted.append(f"**For {WORDS[len(special)]} of the {fail} we take a special case.** The {WORDS[sum(chapter(n) == 38 for n in special)]} of ✱38, and {', '.join(star(n for n in special if chapter(n) != 38)[:-1])} and {star(special)[-1]}, are")
    rows30 = json.loads((ROOT / "data/reducibility_map_relations.json").read_text(encoding="utf-8"))
    wanted.append(f"of the {len(rows30)} propositions of ✱30 to ✱38 whose first proofs here use the axiom {sum(r['P1']['v'] == 'S' for r in rows30)} are theorems, "
                  f"and of the {f['rows']['✱40 to ✱43'][0]} of ✱40 to ✱43 only {BY_LETTERS}")
    missing = [t for t in wanted if t not in page]
    if missing:
        raise SystemExit(f"{PAGE.name} does not have: {missing}")
    print(f"{PAGE.name} has these figures")


def main():
    f = {**figures(), "fails": failing()}
    numbers, parts, given = later()
    by_use = {how: [n for n in numbers if given.get(n) == how] for how in dict.fromkeys(given.values())}
    alone = set(by_use["SimF alone"])
    row = lambda inside: [sum(chapter(n) in inside for n in s) for s in [numbers, *parts, set(given) - alone]]
    rows = {"✱30 to ✱56": [*f["all"], f["all"][3]], "✱60 to ✱73": row(range(60, 74)), "✱74 to ✱81": row(range(74, 82))}
    rows["all"] = [sum(column) for column in zip(*rows.values())]
    print("chapters: assertions | proof never uses the axiom | other theorems | not theorems on p. 57 | on p. 56")
    for name, r in rows.items():
        print(f"{name}: " + " | ".join(map(str, r)))
    print(f"✱30 to ✱56, our proofs: HU {f['uses']['identity'] + f['uses']['sum']}, HU and HB {f['uses']['both']}")
    for how, ns in by_use.items():
        print(f"{how}: {len(ns)} ({sum(chapter(n) < 74 for n in ns)} to ✱73)" + ("" if len(ns) > 28 else ": " + numbered(ns)))
    if "--check" in sys.argv[1:]:
        check(f, rows, by_use)


if __name__ == "__main__":
    main()

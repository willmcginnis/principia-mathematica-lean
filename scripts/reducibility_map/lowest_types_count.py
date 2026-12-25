#!/usr/bin/env python3
"""How many propositions of ✱30 to ✱56 are theorems without the axiom of reducibility, at the lowest types.

    python3 scripts/reducibility_map/lowest_types_count.py

Counts, from the repository's files and without Lean, for docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md (to_star81_count.py goes on to ✱81 and holds the page to the figures):

- the numbered assertions of the chapters, from data/star*_ledger.json;
- those whose theorem in PM/Star30.lean to PM/Star56.lean does not have the premise `[Reducibility S]`: their proofs never use the axiom;
- of the others, those that are theorems of the system for the Introduction's account: for ✱30 to ✱38 from data/reducibility_map_relations.json
  (column P3), for ✱40 to ✱56 from the names `pred_…` of the Lean files under PM/WithoutRed/;
- and those that are not: for ✱30 to ✱38 from the same column, for all chapters from the lists of PM/WithoutRed/TwoSteps/Strength.lean, by what
  our proof of each uses: identity between individuals, the first sum, or both sums;
- those whose statement corrects the print, compared with the four that docs/NAMING.md names.

It fails if a number is in none or in two of these groups, or if the two sources for ✱30 to ✱38 differ.
It reads names; that each name is a theorem, and says what it should, is checked by Lean."""
import json, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
CHAPTERS = [*range(30, 39), *range(40, 44), *range(50, 57)]
CORRECTED = ("34.12", "35.89", "40.18", "43.491")  # with another letter or sign than the print: docs/FIDELITY.md, docs/NAMING.md
GROUPS = (("✱30 to ✱38", range(30, 39)), ("✱40 to ✱43", range(40, 44)), ("✱50 to ✱56", range(50, 57)))


def chapter(number):
    return int(number.split(".")[0])


def assertions():
    """The numbered assertions, as "40.13"."""
    return [row["id"][1:] for c in CHAPTERS for row in json.loads((ROOT / f"data/star{c}_ledger.json").read_text(encoding="utf-8"))
            if row["category"] == "assertion"]


def without_axiom(numbers):
    """Those whose theorem does not have the premise that the system has the axiom."""
    found = []
    for c in CHAPTERS:
        source = (ROOT / f"PM/Star{c}.lean").read_text(encoding="utf-8")
        for n in (n for n in numbers if chapter(n) == c):
            m = re.search(rf"^theorem q{n.replace('.', '_')}\b(.*?):=", source, re.M | re.S)
            if m is None:
                raise SystemExit(f"no theorem for ✱{n}")
            if "Reducibility S" not in m.group(1):
                found.append(n)
    return found


def provable():
    rows = json.loads((ROOT / "data/reducibility_map_relations.json").read_text(encoding="utf-8"))
    verdict = {r["name"][1:].replace("_", "."): r["P3"]["v"] for r in rows}
    yes = {n for n, v in verdict.items() if v == "S"}
    for path in sorted((ROOT / "PM/WithoutRed").glob("*.lean")):
        source = path.read_text(encoding="utf-8")
        yes |= {f"{a}.{b}" for a, b in re.findall(r"^theorem pred_(4[0-3]|5[0-6])_(\d+)\b", source, re.M)}
        for command in re.findall(r"^granted((?: q\d+_\d+)+)", source, re.M):
            yes |= {n for n in (q[1:].replace("_", ".") for q in command.split()) if chapter(n) < 60}
    return yes, set(verdict) - yes


def failing():
    """{number: what our proof of it uses}, from the lists of Strength.lean."""
    source = (ROOT / "PM/WithoutRed/TwoSteps/Strength.lean").read_text(encoding="utf-8")
    lists = " ".join(re.findall(r'^chapter \w+ "[^"]*" :((?:\s+\w+_\d+_\d+(?:_[xyc])?)+)', source, re.M))
    return {f"{a}.{b}": how for how, a, b in re.findall(r"\b(identity|sum|both)_(\d+)_(\d+)", lists)}


def figures():
    numbers = assertions()
    if len(set(numbers)) != len(numbers):
        raise SystemExit("a number twice in the ledgers")
    free = set(without_axiom(numbers))
    yes, no = provable()
    fails = failing()
    if {n for n in fails if chapter(n) < 40} != no:
        raise SystemExit("the map of ✱30 to ✱38 and Strength.lean differ")
    for name, a, b in (("fails and is a theorem", set(fails), yes), ("fails and never uses the axiom", set(fails), free), ("is counted twice", yes, free)):
        if a & b:
            raise SystemExit(f"{name}: {sorted(a & b)}")
    if free | yes | set(fails) != set(numbers):
        raise SystemExit(f"in no group, or no assertion: {sorted((free | yes | set(fails)) ^ set(numbers))}")
    row = lambda inside: [sum(1 for n in s if chapter(n) in inside) for s in (numbers, free, yes, fails)]
    naming = (ROOT / "docs/NAMING.md").read_text(encoding="utf-8")
    m = re.search(r"\(((?:✱[\d·]+(?:, | and ))+✱[\d·]+)\s+among\s+others, not\s+exported yet\)", naming)
    if m is None or tuple(n[1:].replace("·", ".") for n in re.findall(r"✱[\d·]+", m.group(1))) != CORRECTED:
        raise SystemExit("docs/NAMING.md lists other corrected statements")
    return {"corrected": {n: n in fails for n in CORRECTED}, "rows": {name: row(inside) for name, inside in GROUPS}, "all": row(CHAPTERS), "free": sorted(free, key=numbers.index),
            "uses": {how: sum(1 for h in fails.values() if h == how) for how in ("identity", "sum", "both")}}


def main():
    f = figures()
    print("chapters: assertions | proof never uses the axiom | other theorems | not theorems")
    for name, r in [*f["rows"].items(), ("all", f["all"])]:
        print(f"{name}: " + " | ".join(map(str, r)))
    print("never use the axiom: " + ", ".join("✱" + n.replace(".", "·") for n in f["free"]))
    print("our proofs of the last group use: " + ", ".join(f"{k} {v}" for k, v in f["uses"].items()))
    print("counted as corrected: " + ", ".join("✱" + n.replace(".", "·") + (" (not a theorem)" if bad else "") for n, bad in f["corrected"].items()))


if __name__ == "__main__":
    main()

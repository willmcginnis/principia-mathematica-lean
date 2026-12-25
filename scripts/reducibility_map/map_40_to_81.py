#!/usr/bin/env python3
"""The map of which propositions of ✱40 to ✱81 need the axiom of reducibility (docs/REDUCIBILITY_MAP_40_TO_81.md).

    python3 scripts/reducibility_map/map_40_to_81.py --update        # run Lean, write the data file and the page's lists
    python3 scripts/reducibility_map/map_40_to_81.py --check         # run Lean again and compare with the data file
    python3 scripts/reducibility_map/map_40_to_81.py --page          # no Lean: does the page have the figures of the data file?
    python3 scripts/reducibility_map/map_40_to_81.py --show 72.93    # no Lean: what is recorded of one proposition

There is no search: each verdict is a theorem written in PM/WithoutRed/, and Map40to81.lean finds it by its name. It checks that the theorem
uses no axiom of Lean and that it speaks of the library's own statement, with individuals for its kinds and a letter for a predicative
function for each class or relation. A theorem with a premiss other than the bound on the system is refused. Of a theorem that says what a
proposition gives back, Map40to81.lean checks that it starts from the library's statement, and writes down, by tags, what else it supposes and what follows.
This script reads on which condition a theorem holds, and so for which readings of "predicative" it counts:

P1, P2, P3   the first, the second and the third reading of docs/REDUCIBILITY_MAP_RELATIONS.md. "v" is S, a theorem of each system that grants what
             the reading does; N, not a theorem of the reading's system; or A, not a theorem on p. 57's clause with functions of one and
             two arguments, and turning on that number (28 of ✱73). "by" is the theorem in Lean, and "bound", for N and A, what it asks of a system.
             The key is missing where nothing is proved.
identity     S if it is a theorem of each system that grants what the third reading does, and that identity between individuals agrees with a
             predicative relation. Missing where that is not shown.
I            does identity as a relation (✱50·01) occur in the statement when the library's definitions are written out?
from         theorems by which it follows from something granted besides
back         theorems by which it gives something back: "gives" says what, "not X" that X is excluded, and "if" what is supposed besides, but for a condition
             of which a theorem (PM/WithoutRed/SomeLetters.lean) says that some letter meets it. Both are tags, by the names of definitions; the theorem
             has the exact words
letter       "predicative" where the library's theorem is for any function φ and the verdict for a letter for a predicative one
"""
import argparse
import collections
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import lowest_types_count

ROOT = pathlib.Path(__file__).resolve().parents[2]
DATA = ROOT / "data" / "reducibility_map_40_to_81.json"
PAGE = ROOT / "docs" / "REDUCIBILITY_MAP_40_TO_81.md"
LEAN = "scripts/reducibility_map/Map40to81.lean"
CHAPTERS = [*range(40, 44), *range(50, 57), *range(60, 63), *range(70, 75), 80, 81]
GROUPS = (("✱40 to ✱43", "sums, products, images", range(40, 44)), ("✱50 to ✱56", "identity as a relation, 1, 2, couples", range(50, 57)),
          ("✱60 to ✱62", "classes of parts, the relation ∈", range(60, 63)), ("✱70 to ✱72", "one-many and one-one relations", range(70, 73)),
          ("✱73", "similar classes", (73,)), ("✱74", "limited relations", (74,)), ("✱80, ✱81", "selections", (80, 81)))
# for which readings the condition of a theorem counts: a proof if the reading grants what is asked, a refutation if its system keeps within the bound
PROOF = {"": (1, 2, 3), "Low false S": (1, 2, 3), "ForIndividuals S": (2, 3), "Presupposes Apparent.individuals S": (3,), "Presupposes Apparent.presupposed S": (3,)}
REFUTATION = {"FirstOrderOnly r": (1, 2, 3), "IndividualsOnly r": (1, 2, 3), "FirstOrderOnly Reading.second": (2, 3), "IndividualsOnly Reading.second": (2, 3),
              "UpToOne": (3,), "OnPage57": (3,), "MatricesOnly": (1, 2), "MatrixIndividuals": (1,)}
# the bounds that the system of p. 56 keeps too (`individualsOnly_within`, `firstOrderOnly_within`, `upToOne_within`), and with it the rule for a third argument (`third_in_orders`)
WITH_ORDERS = {"FirstOrderOnly r", "IndividualsOnly r", "FirstOrderOnly Reading.second", "IndividualsOnly Reading.second", "UpToOne"}
# what a proposition may give back: that identity is given; and that it is if some class of one individual is
GIVES_IDENTITY, GIVES_UNIT = {"Identity", "IdGiven", "IdentGiven"}, {"UnitIdentity"}
IDENTITY = {"PM.WithoutRed.Identity", "PM.WithoutRed.IdentGiven", "PM.WithoutRed.UnitIdentity"}
BEGIN, END = "<!-- lists: written by scripts/reducibility_map/map_40_to_81.py -->", "<!-- end of the lists -->"


def number(row):
    return "✱" + row["name"][1:].replace("_", "·")


def chapter(row):
    return int(row["name"][1:].split("_")[0])


def key(row):
    head, tail = row["name"][1:].split("_")
    return int(head), tail


def expected():
    """The numbered propositions of the chapters, from the ledgers."""
    return {"q" + row["id"][1:].replace(".", "_") for c in CHAPTERS
            for row in json.loads((ROOT / f"data/star{c}_ledger.json").read_text(encoding="utf-8")) if row["category"] == "assertion"}


def measure(jobs):
    """The rows as Lean finds them now."""
    def run(cs, out):
        proc = subprocess.run(["lake", "env", "lean", LEAN], cwd=ROOT, env={**os.environ, "RED_MAP_CHAPTERS": ",".join(map(str, cs)), "RED_MAP_OUT": str(out)},
                              capture_output=True, text=True)
        if proc.returncode or not out.exists():
            raise SystemExit(proc.stdout + proc.stderr)
        return [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines() if line]
    parts = [CHAPTERS[i::jobs] for i in range(jobs)]
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        found = [r for rs in pool.map(lambda a: run(a[1], pathlib.Path(tmp) / f"{a[0]}.jsonl"), enumerate(parts)) for r in rs]
    names = [r["name"] for r in found]
    if sorted(names) != sorted(expected()):
        raise SystemExit(f"not the propositions of the ledgers: {sorted(expected() ^ set(names))}")
    return sorted(map(verdicts, found), key=key)


def verdicts(r):
    """A row of the data from what Lean found."""
    row = {"name": r["name"]}
    for v in r["verdicts"]:
        cond = v["if"].replace("WithoutRed.", "").removesuffix(" (Sf V)")
        table = PROOF if v["v"] == "S" else REFUTATION
        if cond not in table:
            raise SystemExit(f"{v['by']}: a condition that this script does not know: {cond}")
        for n in table[cond]:
            new = {"v": "A" if cond == "OnPage57" else v["v"], "by": v["by"]}
            if v["v"] == "N":
                new["bound"] = cond
            if row.setdefault(f"P{n}", new)["v"] != new["v"]:
                raise SystemExit(f"{r['name']}: two verdicts on reading {n}")
    if "P3" not in row:
        raise SystemExit(f"{r['name']}: no verdict on the third reading")
    if row["P3"]["v"] == "S" or any(f["from"] in IDENTITY for f in r["from"]):
        if any(v["identity"] for v in r["verdicts"]):
            raise SystemExit(f"{r['name']}: it follows from identity, and does not")
        row["identity"] = "S"
    row["I"] = r["I"]
    back = [{k: v for k, v in b.items() if v} for b in r["back"]]
    row.update({k: v for k, v in (("from", [f["by"] for f in r["from"]]), ("back", back)) if v})
    gives_identity(row)
    if r["predicative"]:
        row["letter"] = "predicative"
    return dict(sorted(row.items()))


def gives_identity(row):
    """Does it give identity between individuals back? "outright", "if" some class of one individual is given, or ""."""
    back = row.get("back", ())
    if any(b["gives"] in GIVES_IDENTITY and "if" not in b for b in back):
        return "outright"
    if any(b["gives"] in GIVES_UNIT and "if" not in b for b in back):
        return "if"
    if any(b["gives"] in GIVES_IDENTITY for b in back):
        raise SystemExit(f"{row['name']}: it gives identity back only on {[b.get('if') for b in back]}, and no theorem says that a class of one individual is enough")
    return ""


def more_figures(rows):
    """The figures of the page that are not in its table, by what they count."""
    no = [r for r in rows if r["P3"]["v"] == "N"]
    of = lambda *cs: [r for r in no if chapter(r) in cs]
    gives = lambda r, what: any(b["gives"] == what and "if" not in b for b in r.get("back", ()))
    early, late = of(*range(40, 44)), of(*range(60, 74))
    wide = lambda r: r["P3"]["bound"].startswith("FirstOrderOnly")
    return {
        "identity": sum(bool(gives_identity(r)) for r in no), "outright": sum(gives_identity(r) == "outright" for r in no),
        "if a unit class": [r for r in no if gives_identity(r) == "if"],
        "from identity": sum(r.get("identity") == "S" for r in no),
        "sums": sum(gives(r, "SumsGiven") for r in no), "exclusive": sum(gives(r, "ExclusiveSums") for r in no),
        "fail, ✱60 to ✱73": len(late),
        "with classes, ✱40 to ✱43, not": sum(not wide(r) for r in early), "with classes, ✱60 to ✱73": sum(map(wide, late)),
        "with orders": sum(r["P3"]["bound"] in WITH_ORDERS for r in no),
        "first reading": sum(r.get("P1", {}).get("v") == "S" for r in rows if chapter(r) in range(40, 44)),
        "predicative": sum(r.get("letter") == "predicative" for r in rows if chapter(r) in range(51, 56)),
    }


def figures(rows):
    """{group: (propositions, theorems, not, turning on "sm", theorems that speak of identity as a relation, theorems if identity is given)}"""
    def count(rs):
        v = collections.Counter(r["P3"]["v"] for r in rs)
        return len(rs), v["S"], v["N"], v["A"], sum(r["I"] for r in rs if r["P3"]["v"] == "S"), sum(r.get("identity") == "S" for r in rs)
    return {**{name: count([r for r in rows if chapter(r) in inside]) for name, _, inside in GROUPS}, "all": count(rows)}


def compact(rows):
    """✱40·1·11·13, as the other pages write a list of numbers."""
    out = collections.defaultdict(list)
    for r in rows:
        out[chapter(r)].append(r["name"].split("_")[1])
    return {c: f"✱{c}·" + "·".join(ns) for c, ns in out.items()}


def spelled(n):
    return ("no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten")[n] if n < 11 else str(n)


def wrapped(text, width=148):
    lines, line = [], ""
    for part in re.findall(r"[^·]+·?", text):
        if len(line) + len(part) > width:
            lines, line = [*lines, line], ""
        line += part
    return "\n".join([*lines, line])


def lists(rows):
    no = compact([r for r in rows if r["P3"]["v"] == "N"])
    parts = [", ".join(f"**✱{c}** {len(t.split('·')) - 1}: {t}" for c, t in no.items() if c == n) for n in no]
    turn = compact([r for r in rows if r["P3"]["v"] == "A"])[73]
    return "\n".join([BEGIN, "", *(f"{wrapped(p)}\\" for p in parts[:-1]), wrapped(parts[-1]), "", f"Turning on \"sm\": {wrapped(turn, 130)}", "", END])


def table(rows):
    f = figures(rows)
    line = lambda name, what, c: f"| {name} | {what} | {c[0]:,} | {c[1]} | {c[2]}{f' and {c[3]}' if c[3] else ''} | {c[4]} | {c[5]} |"
    return [line(name, what, f[name]) for name, what, _ in GROUPS] + [line("all", "", f["all"])]


def with_lists(text, rows):
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        raise SystemExit("the page has no place for the lists")
    return text[:text.index(BEGIN)] + lists(rows) + text[text.index(END) + len(END):]


def check_page(rows):
    text = PAGE.read_text(encoding="utf-8")
    if with_lists(text, rows) != text:
        raise SystemExit("the lists of the page are not those of the data: run --update")
    missing = [line for line in table(rows) if line not in text]
    if missing:
        raise SystemExit("the page has another table; the data give\n" + "\n".join(missing))
    n, yes, no, turn, speak, granted = figures(rows)["all"]
    f = more_figures(rows)
    unit = compact(f["if a unit class"])
    early = [r for r in rows if chapter(r) in range(40, 44)]
    second = compact([r for r in early if r["name"][1:].replace("_", ".") in {n for n, how in lowest_types_count.failing().items() if how == "both"}])
    listed = lambda c: (", ".join(list(c.values())[:-1]) + " and " + list(c.values())[-1])
    phrases = (
        f"{n:,} propositions", f"**{yes} are theorems", f"{no} are not**", f"The other {turn}, all of ✱73", f"{speak} of the {yes}", f"{granted} of the {n:,}",
        f"identity for {f['identity']} of the {no}, {f['outright']} outright and {len(f['if a unit class'])} [on a condition]", f"Most of the {no - f['identity']} without such a recorded converse want",
        f"proved of {f['outright']} of the {f['identity']} directly. The other {len(f['if a unit class'])} give it back if some class of one individual is given",
        f"without that condition: {listed(unit)}. All but", f"{f['from identity']} of the {no} are shown to be theorems if identity is granted",
        f"{f['sums']} propositions of ✱74 give back", f"and {f['exclusive']} that each class of mutually", f"Each of the {f['sums'] + f['exclusive']} follows",
        f"✱40 to ✱43, but for {spelled(f['with classes, ✱40 to ✱43, not'])}, and "
        f"{f['with classes, ✱60 to ✱73']} of the {f['fail, ✱60 to ✱73']} in ✱60 to ✱73", f"and so the {f['with orders']} are not theorems then either",
        f"of the {len(early)} propositions of ✱40 to ✱43 only {f['first reading']} are theorems", f"the same {yes} are theorems, the same {no} are not, and the {turn} are theorems",
        f"All the {no} follow from these two", f"what the {len(f['if a unit class'])} give back is", f"Our proofs use the second for {listed(second)} only", f"In {f['predicative']} propositions of ✱51 to ✱55")
    for phrase in phrases:
        if phrase not in " ".join(text.split()):
            raise SystemExit(f"the page does not say: {phrase}")
    figure = {f"{n:,}", *map(str, (yes, no, turn, speak, granted, f["identity"], f["outright"], len(f["if a unit class"]), f["from identity"], no - f["identity"], f["sums"] + f["exclusive"],
                                   f["fail, ✱60 to ✱73"], len(early), 471))}  # 471: ✱30 to ✱38
    for said in re.findall(r"\b(?:the|the same|the other|all the) (\d[\d,]*\d)\b(?! \()", " ".join(text[:text.index(BEGIN)].split()), re.I):
        if said not in figure:
            raise SystemExit(f"the page has a figure that is none of the data: {said}")

    said = " ".join(text.split())
    for again in re.findall(r"\bthe (\d+) (?=also hold|are theorems|are `the28)|\bone of the (\d+)\b|\bclasses: the (\d+)\b", said, re.I):
        if set(again) - {"", str(turn)}:
            raise SystemExit(f"the page has another number for the {turn} that turn on \"sm\": {again}")


def dump(rows):
    return "[\n" + ",\n".join(json.dumps(r, ensure_ascii=False) for r in rows) + "\n]\n"


def main():
    p = argparse.ArgumentParser(description="The map of ✱40 to ✱81")
    for flag in ("--update", "--check", "--page"):
        p.add_argument(flag, action="store_true")
    p.add_argument("--show", metavar="NUMBER")
    p.add_argument("-j", type=int, default=2, help="processes of Lean at a time")
    a = p.parse_args()
    if not (a.update or a.check or a.page or a.show):
        p.error("one of --update, --check, --page, --show")
    if a.update:
        rows = measure(a.j)
        DATA.write_text(dump(rows), encoding="utf-8")
        if PAGE.exists():
            PAGE.write_text(with_lists(PAGE.read_text(encoding="utf-8"), rows), encoding="utf-8")
        print("\n".join(table(rows)))
        return
    rows = json.loads(DATA.read_text(encoding="utf-8"))
    if {r["name"] for r in rows} != expected():
        raise SystemExit("the data file does not have the propositions of the ledgers")
    if a.show:
        name = "q" + a.show.lstrip("✱*").replace("·", "_").replace(".", "_")
        for r in rows:
            if r["name"] == name:
                print(json.dumps(r, ensure_ascii=False, indent=1))
                return
        raise SystemExit(f"no proposition {a.show} in ✱40 to ✱81")
    if a.check and dump(measure(a.j)) != DATA.read_text(encoding="utf-8"):
        raise SystemExit("Lean finds other verdicts than the data file has: run --update and read the difference")
    check_page(rows)
    print("\n".join(table(rows)))


if __name__ == "__main__":
    main()

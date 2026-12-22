#!/usr/bin/env python3
"""The map of which propositions of ✱12 to ✱25 need the axiom of reducibility (docs/REDUCIBILITY_MAP.md).

    python3 scripts/reducibility_map/reducibility_map.py --update   # run Lean, write the data file and the page's tables
    python3 scripts/reducibility_map/reducibility_map.py --check    # run Lean again and compare with the data file
    python3 scripts/reducibility_map/reducibility_map.py --page     # no Lean: does the page agree with the data file?
    python3 scripts/reducibility_map/reducibility_map.py --tables   # no Lean: write the page's tables from the data file

Map.lean finds the labels; every label is one or two theorems that Lean's kernel accepted, with no axiom, in that run. Where
the searches find neither a proof nor a structure the data say O, open, and the page is refused: it has no such label. A run takes about 20 minutes with six chapters at a time (-j), one process each.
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

ROOT = pathlib.Path(__file__).resolve().parents[2]
DATA = ROOT / "data" / "reducibility_map.json"
PAGE = ROOT / "docs" / "REDUCIBILITY_MAP.md"
CHAPTERS = ["12", "13", "14", "20", "21", "22", "23", "24", "25"]


def run_chapter(chapter, tmp):
    out = pathlib.Path(tmp) / f"{chapter}.jsonl"
    env = dict(os.environ, RED_MAP_CHAPTERS=chapter, RED_MAP_OUT=str(out))
    proc = subprocess.run(["lake", "env", "lean", "scripts/reducibility_map/Map.lean"], cwd=ROOT, env=env,
                          capture_output=True, text=True)
    lines = out.read_text(encoding="utf-8").splitlines() if out.exists() else []
    if proc.returncode or "error" in proc.stdout or not lines or lines[-1] != "done":
        raise SystemExit(f"chapter {chapter}: Lean exit code {proc.returncode}\n{proc.stdout[-3000:]}{proc.stderr[-1000:]}")
    return [json.loads(line) for line in lines[:-1]]


def measure(jobs):
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        rows = [row for part in pool.map(lambda c: run_chapter(c, tmp), CHAPTERS) for row in part]
    return rows


def dump(rows):
    return "[\n" + ",\n".join(json.dumps(r, ensure_ascii=False, sort_keys=True) for r in rows) + "\n]\n"


def number(row):
    chapter, rest = row["name"][1:].split("_")
    return f"✱{chapter}·{rest}"


def chapter(row):
    return row["name"][1:].split("_")[0]


def listed(rows):
    return ", ".join(number(r) for r in rows)


def rows_of(cells):
    return ["| " + " | ".join(str(c) for c in line) + " |" for line in cells]


def counts(rows):
    """The tables of counts, and what limits the proofs for predicative letters. N needed, S spared, M depends on the
    comprehension."""
    out = ["With comprehension, for letters of any order:", "",
           "| Chapter | Proofs that use the axioms | N | S | M |", "|---|---|---|---|---|"]
    groups = [(f"✱{c}", [r for r in rows if chapter(r) == c]) for c in CHAPTERS] + [("all", rows)]
    if any(r[key]["v"] == "O" for r in rows for key in ("L1", "L0", "P1", "P0")):
        raise SystemExit("an open row: the page has no label for it")
    out += rows_of([name, len(group), *(sum(r["L1"]["v"] == v for r in group) for v in "NSM")] for name, group in groups)
    out += ["", "All four cases:", "", "| Letters | Comprehension | N | S | M |", "|---|---|---|---|---|"]
    settings = (("L1", "any order", "granted"), ("L0", "any order", "none"), ("P1", "predicative", "granted"),
                ("P0", "predicative", "none"))
    out += rows_of([letters, how, *(sum(r[key]["v"] == v for r in rows) for v in "NSM")] for key, letters, how in settings)
    single = [r for r in rows if "individuals" in r["P1"].get("how", "")]
    if any(r["P1"]["v"] != "S" for r in rows):
        raise SystemExit("the page says that for predicative letters, with comprehension, every proposition is a theorem")
    out += ["", f"The proofs for predicative letters with comprehension are for individuals only at {listed(single)}."]
    need = [r for r in rows if r["L1"]["v"] == "N"]
    kinds = {("S", "N"): ("each is a theorem at every one", "each fails at one"),
             ("N", "N"): ("each fails where a letter is x = a", "the same"),
             ("N", "first"): ("each fails where a letter is x = a", "each holds there if x = a has a predicative equivalent as a function of the arguments of its g!, in their order")}
    found = collections.OrderedDict((k, []) for k in kinds)
    for r in need:
        w = r["W"]
        found[(w["v"], r["D"]["v"] if "D" in r else w.get("reading", "N"))].append(r)
    out += ["", f"The {len(need)} marked N in the first table, when written formulas stand for the letters:", "",
            "| Propositions | Chapters | First reading | Second reading |", "|---|---|---|---|"]
    out += rows_of([len(group), ", ".join(f"✱{c}" for c in CHAPTERS if any(chapter(r) == c for r in group)), *kinds[k]]
                   for k, group in found.items())
    return "\n".join(out)


def mark(cell):
    """A label, with (i) for a proof at individuals only."""
    return cell["v"] + (" (i)" if "individuals" in cell.get("how", "") else "")


def written(row):
    """What happens at written formulas: the row's own label, or the first reading's and, where it differs, the second's."""
    at = lambda cell: f" ({cell['at']})" if "at" in cell else ""
    if "W" not in row:
        return mark(row["L1"]) + at(row["L1"])
    first = mark(row["W"]) + at(row["W"])
    if "D" in row:
        return first + "; second reading " + mark(row["D"]) + at(row["D"])
    return first + ("; first reading only" if "reading" in row["W"] else "")


def table(rows):
    """One row for each proposition."""
    out = ["| Proposition | Any order | Written | Equivalent to the axiom | Any order, no comprehension | "
           "Predicative, no comprehension |", "|---|---|---|---|---|---|"]
    equivalent = {"yes": "yes", "individuals": "yes (i)", "": ""}
    return "\n".join(out + rows_of([number(r), mark(r["L1"]), written(r), "yes" if chapter(r) == "12" else equivalent[r.get("E", "")],
                                    mark(r["L0"]), mark(r["P0"])] for r in rows))


def sentences(rows):
    """What the page's own prose says with a number in it."""
    need = [r for r in rows if r["L1"]["v"] == "N"]
    identity = sum(chapter(r) in ("13", "14") for r in need)
    classes = sum(int(chapter(r)) >= 20 for r in need)
    words = {8: "Eight", 28: "Twenty-eight"}
    count = lambda key, v: sum(r[key]["v"] == v for r in rows)
    return [f"All {identity} propositions of ✱13 and ✱14 marked N", f"On the second reading the same {identity} fail",
            f"the {classes} propositions of ✱20 to ✱25 marked N", f"The {len(rows)} propositions whose library proofs",
            f"{count('L1', 'S')} of the {len(rows)} are theorems for letters of any order",
            f"{words.get(count('L1', 'M'))} propositions carry the axiom over", f"{words.get(count('L0', 'S'))} propositions have another",
            f"for letters of any order: {listed([r for r in rows if r['L0']['v'] == 'S'])}.",
            f"Of the {len(rows)} propositions {count('L0', 'S')} are then still theorems for letters of any order, and "
            f"{count('P0', 'S')} for predicative letters"]


def page(text, rows):
    for name, body in (("counts", counts(rows)), ("propositions", table(rows))):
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
    parser.add_argument("-j", type=int, default=4, help="chapters at a time")
    args = parser.parse_args()
    if args.update:
        rows = measure(args.j)
        DATA.write_text(dump(rows), encoding="utf-8")
        PAGE.write_text(page(PAGE.read_text(encoding="utf-8"), rows), encoding="utf-8")
        return 0
    rows = json.loads(DATA.read_text(encoding="utf-8"))
    if args.tables:
        PAGE.write_text(page(PAGE.read_text(encoding="utf-8"), rows), encoding="utf-8")
        return 0
    if args.check and dump(measure(args.j)) != DATA.read_text(encoding="utf-8"):
        print(f"{DATA.name} differs from what Lean finds now: run --update", file=sys.stderr)
        return 1
    if page(PAGE.read_text(encoding="utf-8"), rows) != PAGE.read_text(encoding="utf-8"):
        print(f"{PAGE.name} differs from {DATA.name}: run --update", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

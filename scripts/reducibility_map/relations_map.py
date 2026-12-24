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

C1 and C2 are the labels for a predicative function on the first and the second reading where classes and relations of individuals, defined
without apparent variables, may stand for arguments (PM/WithoutRed/Classes.lean).

The key "with" of a row names the labels N of the three readings that become S where statements about classes are granted besides as
functions of individuals only (PM/WithoutRed/Contexts.lean): "contexts" in both extensions, "statements" in the wider alone. Of every other
label the same run had Lean check that it is one in the extended systems too.

A label is about every system that grants so much, or no more. Map.lean reads what it asks of a system off its theorem, and here this is compared
with the page's table of what is granted (`check_granted`); the run prints how often each condition occurs.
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
# the data's keys: P for a predicative function, L for any, and what is granted: nothing, or what the page's reading 1, 2 or 3 grants; C for a
# predicative function where classes and relations may stand for arguments
CASES = [("P0", PRED, "nothing"), ("P1", PRED, "1, matrices"), ("C1", PRED, "1, with classes and relations as arguments"),
         ("P2", PRED, "2, first-order functions of individuals"), ("C2", PRED, "2, with classes and relations as arguments"),
         ("P3", PRED, "3, what the argument presupposes"), ("L0", ANY, "nothing"), ("L1", ANY, "1, matrices"),
         ("L3", ANY, "3, what the argument presupposes")]
COLUMNS = ("P1", "C1", "P2", "C2", "P3")
SIDES = {"functions": " (f)", "individuals": " (x)", "variables": " (e)", "orders": " (o)"}  # the bound that a refutation keeps to
# what fails on the third reading: for individuals, as the page's table has it, and where a class or a function stands for one
FAIL = ["✱37·351·354", "✱37·71·711·712·713", "✱38·1·101·11·12·13·131·21·24"]
ELSEWHERE = ["✱33·13", "✱38·2·22·23", "✱38·3"]
# counted under (x) and under (e), and refuted by (f) as well (not_37_31_functions to not_37_713_functions)
BY_MATRICES_TOO = [("individuals", ["✱37·31·311"]), ("variables", ["✱37·351·354", "✱37·71·711·712·713"])]
# where statements about classes are granted besides as functions of individuals: F!{x̂(xRy)} as a function of y and F!{ŷ(xRy)} as a function of
# x, or all formulas of `St`
EXTENSIONS = ["contexts", "statements"]
# the page's table of what is granted: the row for each column of the data, by the words with which it begins
GRANTED = {"P1": "**1**, matrices", "L1": "**1**, matrices", "P2": "**2**, for individuals", "C1": "**1**, if classes", "C2": "**2**, if classes",
           "P3": "**3**, ", "L3": "**3**, ", "K": "**3**, "}
# what a system meets besides, by theorems of PM/WithoutRed/, if it meets the condition named (`ForClasses.statements` and the like)
MEETS = {"LetteredLow": ["Low false"], "ForIndividuals": ["Low false"], "ForClasses": ["Low false", "ForStatements", "ForContexts"],
         "Presupposes .individuals": ["Low false"], "Presupposes .presupposed": ["Low false", "Presupposes .individuals"],
         "Lettered": ["Low false", "Presupposes .individuals", "Presupposes .presupposed"],
         "IndividualsOnly .first": ["FirstOrderOnly .first"], "IndividualsOnly .second": ["FirstOrderOnly .second"]}
# the conditions that the table names for these propositions only
ONLY = {"LetteredLow": ["✱38·2"], "Lettered": ["✱38·22·23·3"], "MatrixPairs": ["✱34·351·361·73·84·841", "✱35·48·481", "✱37·321·322·323"],
        "IndividualClasses": ["✱37·5·352", "✱38·1·101·11·12·13·131·21·22·23·24·3"], "UpToTwo": ["✱38·3"]}
# the marks of the page's last table that say on what condition a label rests
MARKED = {"functions": ["MatricesOnly"], "individuals": ["MatrixIndividuals", "MatrixPairs"], "orders": ["UpToTwo"],
          "variables": ["IndividualsOnly .first", "FirstOrderOnly .first", "IndividualsOnly .second", "FirstOrderOnly .second"]}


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
        rows = sorted((row for part in pool.map(lambda c: run_chapter(c, tmp), parts) for row in part), key=order)
    for (key, v, asks), names in sorted(check_granted(rows, PAGE.read_text(encoding="utf-8"), whole=not only).items()):
        print(f"{key} {v}, {asks}: {len(names)}")
    return rows


def granted(text):
    """What the page's table of what is granted names in each row, for a proof (S) and for a refutation (N)."""
    lines = text[text.index("| Granted | "):].split("\n\n", 1)[0].splitlines()[2:]
    cells = [line.strip("| ").split(" | ") for line in lines]
    if any(len(c) != 3 for c in cells):
        raise SystemExit("the page's table of what is granted has another form")
    names = re.compile(r"`([A-Z]\w*(?: (?:false|\.\w+))?)`")  # `Low false`, `IndividualsOnly .first`; the names of theorems begin with small letters
    return [(first, {"S": set(names.findall(proof)), "N": set(names.findall(refutation))}) for first, proof, refutation in cells]


def check_granted(rows, text, whole=True):
    """Is each label a theorem about all the systems that the page's table names for its column? What the theorem asks of a system stands in the
    row under "asks", and is taken out of it. Returned are the propositions by column, label and condition."""
    table, found = granted(text), collections.defaultdict(set)
    for r in rows:
        p, asks = number(r), r.pop("asks")
        if set(asks) != {k for k in r if isinstance(r[k], dict) and r[k].get("v", "O") != "O"} - {"W"}:
            raise SystemExit(f"{p}: a label without its theorem")
        for key, cond in asks.items():
            v, how = r[key]["v"], r[key].get("how", "")
            if key in ("P0", "L0"):  # a system that grants nothing is within each bound but the one that asks for matrices
                fits = cond == "nothing" or v == "N" and cond != "UpToTwo"
            else:
                named_there = next(names for first, names in table if first.startswith(GRANTED[key]))[v]
                fits = v == "S" and cond == "nothing" or any(cond == n or cond in MEETS.get(n, []) for n in named_there)
            if v == "S":
                fits = fits and how.endswith("letters") == (cond in ("LetteredLow", "Lettered"))
                fits = fits and (how.startswith("functions") == (cond in ("Presupposes .presupposed", "Lettered")))
            elif how in MARKED:
                fits = fits and cond in MARKED[how]
            elif key == "C1":  # the narrowest bound is for what fails on the first reading alone
                fits = fits and (cond == "MatrixClasses") == (r.get("C2", {}).get("v") == "S")
            if not fits or p not in named(ONLY.get(cond, [p])):
                raise SystemExit(f"{p}: the label {v} in column {key} is for systems with {cond}, and the page does not say so")
            found[key, v, cond].add(p)
    for cond, groups in ONLY.items():
        if whole and set().union(*(names for (_, _, c), names in found.items() if c == cond)) != named(groups):
            raise SystemExit(f"the page names other propositions for {cond}")
    return found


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
        for less, more in (("L0", "L1"), ("L1", "L3"), ("P0", "P1"), ("P1", "P2"), ("P1", "P3"), ("L0", "P0"), ("L1", "P1"), ("L3", "P3"),
                           ("P1", "C1"), ("P2", "C2"), ("C1", "C2")):
            if r[less]["v"] == "S" and r[more]["v"] != "S":
                raise SystemExit(f"{number(r)}: {less} is S and {more} is {r[more]['v']}")
            if r[more]["v"] == "N" and r[less]["v"] != "N":
                raise SystemExit(f"{number(r)}: {more} is N and {less} is {r[less]['v']}")
        for key, change in r.get("with", {}).items():
            if r[key]["v"] != "N" or change not in EXTENSIONS:
                raise SystemExit(f"{number(r)}: {key} is {r[key]['v']}, and 'with' says {change}")


def counts(rows):
    out = ["| Letters stand for | Granted as predicative | N | S | – |", "|---|---|---|---|---|"]
    out += rows_of([letters, grant, *(count(rows, key, v) for v in "NSO")] for key, letters, grant in CASES)
    out += ["", "By chapter, for predicative letters, on each of the three readings, and on the first two also with classes and relations as arguments:", "",
            "| Chapter | Proofs that use the axioms | 1: N | 1: S | 1, with classes: N | S | 2: N | 2: S | 2, with classes: N | S | 3: N | 3: S |",
            "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    out += rows_of([name, len(group), *(count(group, key, v) for key in COLUMNS for v in "NS")]
                   for name, group in [(f"✱{c}", [r for r in rows if chapter(r) == c]) for c in CHAPTERS] + [("all", rows)])
    return "\n".join(out)


def unrecorded(rows):
    out = ["| Letters stand for | Granted as predicative | No result recorded |", "|---|---|---|"]
    out += rows_of([letters, grant, listed([r for r in rows if r[key]["v"] == "O"])] for key, letters, grant in CASES
                   if count(rows, key, "O"))
    return "\n".join(out)


def why(row, key):
    """The label, with the bound of an N where matrices or more are granted. An S has (i) for a proof at individuals only, but on the
    third reading, where all are, it has (p) if the proof uses apparent variables for functions as well. (l): it is for letters of the kind of
    PM/WithoutRed/Renaming.lean. (k): it fails there for another kind of argument. Where classes and relations may stand for arguments all is for
    individuals and has no mark but (l)."""
    cell = row[key]
    how = cell.get("how", "")
    plain = "S" + (" (p)" if how.startswith("functions") else "") if key in ("P3", "L3") else "S" if key in ("C1", "C2") else mark(cell)
    label = {"O": "–", "N": "N" + ("" if key in ("P0", "L0") else SIDES.get(how, "")), "S": plain + (" (l)" if how.endswith("letters") else "")}[cell["v"]]
    return label + (" (k)" if key == "P3" and "K" in row else "")


def table(rows):
    out = ["| Proposition | 1, matrices | 1, with classes | 2, first-order for individuals | 2, with classes | 3, presupposed | Any function, 1 | "
           "Any function, 3 | Predicative, nothing granted | Any function, nothing granted |", "|---|---|---|---|---|---|---|---|---|---|"]
    return "\n".join(out + rows_of([number(r), *(why(r, k) for k in (*COLUMNS, "L1", "L3", "P0", "L0"))] for r in rows))


def named(groups):
    return {f"{head}·{tail}" for head, *tails in (group.split("·") for group in groups) for tail in tails}


def sentences(rows):
    """What the page's own prose says with a number in it."""
    is_, not_ = (lambda key: {number(r) for r in rows if r[key]["v"] == "S"}), (lambda key: {number(r) for r in rows if r[key]["v"] == "N"})
    sides = collections.Counter(r["P1"].get("how") for r in rows if r["P1"]["v"] == "N")
    fail = not_("P3")
    if fail != named(FAIL) or {number(r) for r in rows if "K" in r} != named(ELSEWHERE):
        raise SystemExit("the page has another list of what fails on the third reading")
    if any(count(rows, key, "O") for key in COLUMNS):
        raise SystemExit("the page says that there is a result for every proposition on each of the three readings, by either count")
    if not fail <= not_("P1") & not_("P2") or fail & is_("C1") != named(["✱37·712·713"]) or fail & is_("C2") != named(["✱37·712·713"]):
        raise SystemExit("the page says which of what fails on the third reading fails on the first and on the second")
    if not {"✱33·13"} <= not_("C1") & not_("C2") & is_("P3"):
        raise SystemExit("the page says that ✱33·13 is a theorem on the third reading alone")
    too = {how: named(groups) for how, groups in BY_MATRICES_TOO}
    if any(not names <= {number(r) for r in rows if r["P1"].get("how") == how} for how, names in too.items()):
        raise SystemExit("the page says that what fails by (f) as well is counted under (x) or under (e)")
    second = is_("P2") - is_("P1")
    if second != {number(r) for r in rows if r["P1"].get("how") == "individuals" and r["P1"]["v"] == "N"} - too["individuals"]:
        raise SystemExit("the page says that what fails by (x) alone is a theorem on the second reading")
    # these three fail where F!(φ!ẑ, x) is granted as a function of x and less as functions of functions
    assigned = named(["✱38·22·23·3"])
    letters = lambda key: {number(r) for r in rows if r[key]["v"] == "S" and r[key].get("how", "").endswith("letters")}
    if letters("P3") != assigned or not letters("P1") == letters("C1") == letters("L1") == {"✱38·2"} or letters("P2") | letters("C2") | letters("L3"):
        raise SystemExit("the page says which proofs put other letters for letters")
    if {number(r) for r in rows if chapter(r) == "38"} & is_("P1") != {"✱38·2"}:
        raise SystemExit("the page says what holds of ✱38 with matrices")
    nso = {k: [count(rows, k, v) for v in "NS"] for k in COLUMNS}
    matrices = sides["functions"] + sum(map(len, too.values()))
    third = [r for r in rows if r["P3"]["v"] == "S"]
    wide = [r for r in third if r["P3"].get("how", "").startswith("functions")]
    general = [r for r in rows if r["P1"]["v"] == "S" and "individuals" not in r["P1"].get("how", "")]
    kept = [r for r in rows if r["L1"]["v"] == "N" and r["L3"]["v"] == "S"]
    cells = {k: "| {} | {} | {} | {} |".format(*nso[k], *nso[c]) for k, c in (("P1", "C1"), ("P2", "C2"))}
    # what becomes a theorem if classes and relations may stand for arguments, and if statements about classes are granted for functions of individuals
    gained = {k: is_(c) - is_(k) for k, c in (("P1", "C1"), ("P2", "C2"))}
    changes = {(k, e): {number(r) for r in rows if r.get("with", {}).get(k) == e} for k in ("P1", "P2", "P3") for e in EXTENSIONS}
    of_individuals = changes["P1", "contexts"] | changes["P1", "statements"]
    if changes["P3", "contexts"] != named(["✱37·71·711·712·713"]) or any(changes[k, e] for k, e in (("P3", "statements"), ("P2", "contexts"), ("P2", "statements"))):
        raise SystemExit("the page says what becomes a theorem on the second and on the third reading where statements about classes are granted")
    if gained["P1"] - gained["P2"] != of_individuals or not of_individuals <= second:
        raise SystemExit("the page says what becomes a theorem on the first reading and not on the second where classes and relations may be arguments")
    of = lambda names: listed([r for r in rows if number(r) in names])
    found = {(v, how): sum(r["C2"] == {"v": v, "how": how} and r["P2"]["v"] == "N" for r in rows) for v in "NS" for how in ("found", "by hand")}
    return [f"In this library {len(rows)} propositions of these numbers are proved with the axioms",
            f"{cells['P1']} | **2. ", f"{cells['P2']} | **3. ", f"| {nso['P3'][0]} | {nso['P3'][1]} | no second count ",
            f"**On the third reading, that of the Introduction, all but {len(fail)} are theorems.** "
            f"[The {len(fail)}](#the-{len(fail)}-that-fail-on-the-third-reading) are six",
            f"In these systems {len(gained['P1'])} of the {nso['P1'][0]} are theorems, and {len(gained['P2'])} of the {nso['P2'][0]}.",
            f"## The {len(fail)} that fail on the third reading",
            *(f"| {group} |" for group in FAIL + ELSEWHERE),
            f"all {len(fail)} fail as well, if arguments are letters. If classes and relations may be arguments there, ✱37·712 and ✱37·713 are theorems "
            f"and the other {len(fail) - 2} are not",
            f"{len(general)} of the {len(third)} are proved for every type",
            f"**All {nso['P1'][1]} theorems of the first reading are theorems of the second.**",
            f"On the second reading {len(second)} propositions more are theorems",
            f"{len(wide)} of the {len(third)} proofs use apparent variables for functions as well as for individuals",
            f"None of the {len(third)} proofs uses such a variable. And the {len(fail)}, and",
            f"The other {len(third) - len(wide)} use none but those for individuals",
            f"{sides['functions']} of them by (f), {sides['individuals']} by (x) and {sides['variables']} by (e)",
            f"The {sides['functions']}, the {sides['variables']} and ✱37·31·311 fail on the second reading too: the {nso['P2'][0]} of the table at the top.",
            f"The other {len(second)} marked (x) are theorems there. The {sides['variables']} are the {len(fail)} of the third reading, and",
            f"In this way {matrices} of the {nso['P1'][0]} fail, and {matrices} of the {nso['P2'][0]}",
            f"in it the {nso['P2'][0]} and the {nso['P2'][1]} are the same",
            f"In it the {len(fail)} fail as well",
            f"and the {len(third) - len(wide)} proofs hold; of the other {len(wide) - len(assigned)} marked (p)",
            f"On the second reading {len(gained['P2'])} of the {nso['P2'][0]}: {of(gained['P2'])}. On the first these {len(gained['P2'])} and {len(of_individuals)} more, "
            f"which are theorems on the second by either count: {of(of_individuals)}.",
            f"The {len(gained['P1'])} hold in both.", f"The {nso['C2'][0]} fail also if",
            f"four of the {len(fail)} would be theorems", "The other ten would still fail.",
            f"For two of the {len(gained['P1'])} propositions that the second count makes theorems",
            f"which of the other {len(gained['P1']) - 2} are then theorems",
            f"those {len(of_individuals)} are theorems on the first reading, and on the second none of the {nso['P2'][0]} is.",
            f"seven of the {len(of_individuals)} are: {of(changes['P1', 'contexts'])}.",
            f"and finds {found['S', 'found']} of the {len(gained['P2'])}. {found['N', 'found']} of the {nso['C2'][0]} refutations come from `FiniteValues`",
            f"The other {found['S', 'by hand']} proofs and {found['N', 'by hand']} refutations are by hand.",
            f"the proofs of the {len(of_individuals)} propositions that become theorems on the first reading alone",
            f"{len(kept)} propositions that fail with matrices alone are then theorems for every function",
            f"{sum('W' in r for r in rows)} of the {count(rows, 'L3', 'N')} fail also where one of the letters is x = a",
            f"<summary>The {len(rows)} propositions, with their labels in the nine cases</summary>"]


def page(text, rows):
    check_order(rows)
    for name, body in (("counts", counts(rows)), ("unrecorded", unrecorded(rows)), ("propositions", table(rows))):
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

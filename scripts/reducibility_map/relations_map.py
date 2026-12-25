#!/usr/bin/env python3
"""The map of which propositions of ✱30 to ✱38 need the axiom of reducibility (docs/REDUCIBILITY_MAP_RELATIONS.md).

    python3 scripts/reducibility_map/relations_map.py --update   # run Lean, write the data file and the page's tables
    python3 scripts/reducibility_map/relations_map.py --check    # run Lean again and compare with the data file
    python3 scripts/reducibility_map/relations_map.py --check --parts 33.1,34.2     # the same for the numbers that begin so
    python3 scripts/reducibility_map/relations_map.py --page     # no Lean: does the page agree with the data file?
    python3 scripts/reducibility_map/relations_map.py --tables   # no Lean: write the page's tables from the data file
    python3 scripts/reducibility_map/relations_map.py --items    # no Lean: record that a reader has compared the items with their definitions

Map.lean finds the labels, as it does for ✱12 to ✱25 (reducibility_map.py), here for each of the page's three readings. A label N or S
is a theorem that Lean's kernel accepted, with no axiom, in that run. Where the searches find neither a proof nor a structure within
their limits, and there is no result by hand, the data say O: no result recorded. The searches count their steps and do not look at
the clock, so that a run finds the same labels again. A chapter is run in parts, one process for each first digit after the point;
-j parts at a time. A process can need 5 GB of memory.

C1 and C2 are the labels for a predicative function on the first and the second reading by the page's second count (`withClasses`,
PM/WithoutRed/Classes.lean).

The key "with" of a row names the labels N of the three readings that become S where statements about classes are granted besides as
functions of individuals only (PM/WithoutRed/Contexts.lean): "contexts" in both extensions, "statements" in the wider alone. Of every other
label the same run had Lean check that it is one in the extended systems too.

A label is about every system that meets a condition. Map.lean reads the condition off its theorem (`asks`), and here it is compared with the
second part of the page, where each condition is one numbered item with its Lean name, and one table says by these numbers which conditions the
labels of a column rest on (`check_granted`). The run prints how often each condition occurs. The first part of the page names none of them.

Without Lean the table has to have one entry for each label, and each list of propositions in it has to be the list of those whose label it is
for (`check_entries`). Whether the words of an item say what its definition says, no program can tell. A reader compares them, and
tests/expected_conditions.txt has a digest of the words and one of the definitions as they were then (`compared`).
"""
import argparse
import collections
import hashlib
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
# where statements about classes are granted besides as functions of individuals: F!{x̂(xRy)} as a function of y and F!{ŷ(xRy)} as a function of
# x, or all formulas of `St`
EXTENSIONS = ["contexts", "statements"]
# the second part of the page, and its table of the conditions on which the labels rest: the row for each column of the data
SECOND = "## Exactly what is granted"
BOUNDS = "| Column of the table | S: the proof asks for | N: the refutation allows |"
ROWS = {"1, matrices": "P1", "1, with classes": "C1", "2, first-order for individuals": "P2", "2, with classes": "C2", "3, presupposed": "P3",
        "3, presupposed, where (k) says that it fails": "K", "Any function, 1": "L1", "Any function, 3": "L3", "Nothing granted": "0"}
# what is a theorem by the second count on the second reading alone, in the words of that table
SECOND_ALONE = re.compile(r"the (\d+) that are theorems in the column 2, with classes")
# the columns in which the table of the propositions marks the bound of a refutation
MARKED = ("P1", "P2", "P3", "L1", "L3")
# the bounds that a system with nothing granted meets: each but `UpToTwo`, which asks for matrices. The test has this in Lean
BARE = {"MatricesOnly", "MatrixIndividuals", "MatrixPairs", "IndividualsOnly .first", "IndividualsOnly .second", "FirstOrderOnly .first",
        "FirstOrderOnly .second", "ClassesOnly", "IndividualClasses", "MatrixClasses", "WrittenOnly"}
# the words of each item and the definitions in Lean, as a reader last compared them
COMPARED = ROOT / "tests" / "expected_conditions.txt"
HEADING = (f"# {PAGE.name}, the items of its second part: a digest of the words of each, and one of the definitions in Lean that it names, with those that\n"
           "# these use. Written by scripts/reducibility_map/relations_map.py --items, when the words have been compared with the definitions by reading.")
# what a system meets besides if it meets the condition named, by theorems of PM/WithoutRed/ (`ForClasses.statements`, `Presupposes.low` and the like)
MEETS = {"LetteredLow": ["Low false"], "ForIndividuals": ["Low false"], "ForClasses": ["Low false", "ForStatements", "ForContexts"],
         "Presupposes .individuals": ["Low false", "ForIndividuals"], "Presupposes .presupposed": ["Low false", "ForIndividuals", "Presupposes .individuals"],
         "Lettered": ["Low false", "ForIndividuals", "Presupposes .individuals", "Presupposes .presupposed"]}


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


def items(text):
    """The numbered items of the page's second part: the name in Lean with which an item begins, or its words. Each number and each name stands once,
    and the first part of the page has none of the names."""
    if text.count(f"\n{SECOND}\n") != 1:
        raise SystemExit(f"the page has no second part, {SECOND}")
    first, second = text.split(f"\n{SECOND}\n")
    found = re.findall(r"^- \*\*(\d+)\. (.+?)\*\*", second, re.M)
    if [int(n) for n, _ in found] != list(range(1, len(found) + 1)):
        raise SystemExit("the items of the page's second part are not numbered 1, 2, 3")
    names = {int(n): title.split("`")[1] if title.startswith("`") else title.rstrip(".") for n, title in found}
    if len(set(names.values())) != len(names):
        raise SystemExit("two items of the page's second part have the same name")
    for name in names.values():
        if f"`{name}`" in first:
            raise SystemExit(f"the first part of the page names a condition, {name}, which belongs to the second")
    for n in re.findall(r"\bitems? (\d+)", text):
        if int(n) not in names:
            raise SystemExit(f"the page has no item {n}")
    return names


def numbered(names):
    """What the page's own prose says with the number of an item in it."""
    n = {name: number for number, name in names.items()}
    return [f"are its items {n['The first reading']}, {n['The second reading']} and {n['The third reading']}, and the second count is item {n['The second count']}.",
            f"(f), (x) and (e): the refutation allows what item {n['MatricesOnly']} names, or {n['MatrixIndividuals']} or {n['MatrixPairs']}, "
            f"or one of {n['IndividualsOnly .first']} to {n['FirstOrderOnly .second']}. In the columns",
            f"an N without a mark allows what {n['WrittenOnly']} names.",
            f"(p) and (l): the proof asks for what item {n['Presupposes .presupposed']} names, and for what {n['Relettered']} names.",
            f"and two that PM does not print (item {n['Double']}).", f"ask something of the supply of letters** for individuals (item {n['Relettered']})",
            f"neither is a theorem on the first two readings (item {n['Named']}).", f"no label would change (item {n['Other collections']})."]


def words(text):
    """The items of the page's second part by their numbers, each with all that stands from it to the next item or heading."""
    parts = re.split(r"^(?=- \*\*\d+\. |### )", text.split(f"\n{SECOND}\n")[1], flags=re.M)
    return {int(part[4:].split(".")[0]): " ".join(part.split()) for part in parts if part.startswith("- **")}


def definitions():
    """The definitions of PM/Quant.lean, PM/Star38.lean and PM/WithoutRed/ by their names there, without comments."""
    found = {}
    for path in (ROOT / "PM" / "Quant.lean", ROOT / "PM" / "Star38.lean", *sorted((ROOT / "PM" / "WithoutRed").glob("*.lean"))):
        source, spaces = re.sub(r"/-.*?-/|--[^\n]*", " ", path.read_text(encoding="utf-8"), flags=re.S), []
        for block in re.split(r"\n(?=\S)", source):  # a command begins at the left edge, and its other lines do not
            if m := re.match(r"(namespace|section|mutual|end)\b *(\S*)", block):
                spaces = spaces[:-1] if m[1] == "end" else [*spaces, m[2] if m[1] == "namespace" else ""]
            elif m := re.match(r"(?:(?:private|protected|@\[[^\]]*\])\s+)*(?:inductive|structure|def|abbrev) (\S+)", block):
                name = ".".join([*filter(None, spaces), m[1]])
                found[re.sub(r"^PM\.(WithoutRed\.)?", "", name)] = " ".join(block.split())
    return found


def compared(text, defs=None):
    """For each item a digest of its words, and one of the definitions that it names, with those that these use."""
    names, defs, lines = items(text), defs or definitions(), []
    digest = lambda what: hashlib.sha256(what.encode()).hexdigest()[:16]
    for n, said in words(text).items():
        used, new = {}, [part for name in re.findall(r"`([^`]+)`", said) for part in name.split()]
        while new:
            if (name := new.pop()) in defs and name not in used:
                used[name] = defs[name]
                new += re.findall(r"[^\s()\[\]{}⟨⟩,:;|]+", defs[name])
        lines.append(f"{n} {names[n]}: {digest(said)} {digest(chr(10).join(used[name] for name in sorted(used)))}")
    return lines


def check_compared(text, defs=None):
    """Are the words of the items, and the definitions, those that a reader last compared?"""
    now, was = compared(text, defs), [line for line in COMPARED.read_text(encoding="utf-8").splitlines() if not line.startswith("#")]
    if now != was:
        raise SystemExit("compare the words of these items of the page with their definitions in Lean again, and then run --items: "
                         + ", ".join(sorted({line.split(":")[0] for line in {*now} ^ {*was}})))


def bounds(text):
    """The page's table of the conditions on which the labels rest. For each column of the data, for a proof (S) and for a refutation (N), its entries:
    for which propositions or marks, the conditions, and the mark that the table of the propositions gives. "9; ✱38·2: 14" is two entries."""
    names, table = items(text), {}
    if text.count(BOUNDS) != 1:
        raise SystemExit("the page's table of the conditions has another form")
    lines = text[text.index(BOUNDS):].split("\n\n", 1)[0].splitlines()[2:]
    cells = [[c.strip() for c in line.strip()[1:-1].split("|")] for line in lines]
    if any(len(c) != 3 for c in cells) or [c[0] for c in cells] != list(ROWS):
        raise SystemExit("the page's table of the conditions has other rows")

    def entry(part, v):  # a refutation is under one condition, and proofs may be under several
        found = re.fullmatch(rf"(?:(?P<who>.+): )?(?P<numbers>\d+{'(?: and \\d+)*' if v == 'S' else ''})(?: \((?P<mark>\w)\))?", part)
        if not found or any(int(n) not in names for n in re.findall(r"\d+", found["numbers"])):
            raise SystemExit(f"the page's table of the conditions has an entry of another form: {part}")
        return found["who"], frozenset(names[int(n)] for n in re.findall(r"\d+", found["numbers"])), found["mark"] or ""

    for first, proof, refutation in cells:
        key = ROWS[first]
        if key == "0":  # a system that grants nothing is within each bound but the one that asks for matrices
            between = re.fullmatch(r"no comprehension; or one of (\d+) to (\d+) and (\d+), which such a system meets", refutation)
            if proof != "nothing" or not between:
                raise SystemExit("the page says something else of the columns with nothing granted")
            a, b, c = map(int, between.groups())
            if {names.get(n) for n in (*range(a, b + 1), c)} != BARE:
                raise SystemExit("the page names other conditions than those that a system with nothing granted meets")
            table[key] = {"S": [(None, frozenset(["nothing"]), "")], "N": [(None, frozenset(["nothing", *BARE]), "")]}
        else:
            table[key] = {v: [entry(part.strip(), v) for part in cell.split(";") if part.strip()] for v, cell in (("S", proof), ("N", refutation))}
    return table


def entry_for(table, r, key):
    """The one entry of the page's table for the label of the row r in the column key: that with its proposition; else that with its mark, for a proof (l)
    before (p); else that with neither. If there is none, or two, the table does not say which condition is meant."""
    p, v, how = number(r), r[key]["v"], r[key].get("how", "")
    entries, second = table["0" if key in ("P0", "L0") else key][v], r.get("C2", {}).get("v") == "S"
    mark = SIDES.get(how, "").strip(" ()") if v == "N" and key in MARKED else ""
    chosen = [e for e in entries if e[0] and (p in named(e[0].split(", ")) if e[0].startswith("✱") else SECOND_ALONE.fullmatch(e[0]) and second)]
    for m, holds in (("(l)", how.endswith("letters")), ("(p)", how.startswith("functions"))):
        if v == "S" and holds:
            chosen = chosen or [e for e in entries if e[0] == m]
    chosen = chosen or [e for e in entries if e[0] is None and e[2] == mark]
    if len(chosen) != 1 or chosen[0][2] != mark:
        raise SystemExit(f"{p}: the page's table has {len(chosen)} entries for the label {v} in column {key}, or one with another mark")
    return chosen[0]


def check_entries(table, rows):
    """Is there one entry for each label, does an entry list just the propositions that it is for, and is it for one at least?"""
    found = collections.defaultdict(set)
    for r in rows:
        for key in r:
            if key != "W" and isinstance(r[key], dict) and r[key].get("v", "O") != "O":
                found["0" if key in ("P0", "L0") else key, r[key]["v"], entry_for(table, r, key)].add(number(r))
    for key, sides in table.items():
        for v, entries in sides.items():
            for e in entries:
                if not found[key, v, e] or e[0] and e[0].startswith("✱") and named(e[0].split(", ")) != found[key, v, e]:
                    raise SystemExit(f"the page's table has an entry in column {key}, {v}, that is not for the propositions it names: "
                                     f"{e[0] or 'no proposition'}, {' and '.join(sorted(e[1]))}")


def unused(table, found):
    """the conditions that the page's table names for a column, and that no theorem of a label there asks for"""
    asked = {(key, v, name) for (key, v, name), props in found.items() if props}
    return sorted({(key, v, name) for key, row in table.items() if key != "0" for v, entries in row.items() for _, names, _ in entries for name in names} - asked)


def check_granted(rows, text, whole=False):
    """Is each label a theorem about all the systems that meet the conditions which the page's table names for its column? What the theorem asks of a
    system stands in the row under "asks", and is taken out of it. If the rows are the whole map, does the table name nothing that no theorem asks for?
    Returned are the propositions by column, label and condition."""
    table, found = bounds(text), collections.defaultdict(set)
    for r in rows:
        p, asks = number(r), r.pop("asks")
        if set(asks) != {k for k in r if isinstance(r[k], dict) and r[k].get("v", "O") != "O"} - {"W"}:
            raise SystemExit(f"{p}: a label without its theorem")
        for key, cond in asks.items():
            v, how = r[key]["v"], r[key].get("how", "")
            who, names, _ = entry_for(table, r, key)
            fits = cond in names
            if v == "S":  # with a proposition or a mark the theorem asks for just what the table says, and else it may ask for less
                fits = fits or not who and (cond == "nothing" or any(cond in MEETS.get(n, []) for n in names))
                # the marks (l) and (p) of the table of the propositions
                fits = fits and how.endswith("letters") == (cond in ("LetteredLow", "Lettered"))
                fits = fits and how.startswith("functions") == (cond in ("Presupposes .presupposed", "Lettered"))
            if not fits:
                raise SystemExit(f"{p}: the label {v} in column {key} is for systems with {cond}, and the page does not say so")
            found[key, v, cond].add(p)
    if whole and unused(table, found):
        raise SystemExit(f"the page's table names conditions that no theorem asks for: {unused(table, found)}")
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
    return "\n".join(out + rows_of([letters, grant, *(count(rows, key, v) for v in "NSO")] for key, letters, grant in CASES))


def chapters(rows):
    out = ["| Chapter | Proofs that use the axioms | 1: N | 1: S | 1, with classes: N | S | 2: N | 2: S | 2, with classes: N | S | 3: N | 3: S |",
           "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    return "\n".join(out + rows_of([name, len(group), *(count(group, key, v) for key in COLUMNS for v in "NS")]
                                    for name, group in [(f"✱{c}", [r for r in rows if chapter(r) == c]) for c in CHAPTERS] + [("all", rows)]))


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
    """What the page's own prose says with a number or a list of propositions in it."""
    is_, not_ = (lambda key: {number(r) for r in rows if r[key]["v"] == "S"}), (lambda key: {number(r) for r in rows if r[key]["v"] == "N"})
    of = lambda names: listed([r for r in rows if number(r) in names])
    fail = not_("P3")
    if fail != named(FAIL) or {number(r) for r in rows if "K" in r} != named(ELSEWHERE):
        raise SystemExit("the page has another list of what fails on the third reading")
    if any(count(rows, key, "O") for key in COLUMNS):
        raise SystemExit("the page says that all are decided, on each of the three readings, by either count")
    if not fail <= not_("P1") & not_("P2") or fail & is_("C1") != named(["✱37·712·713"]) or fail & is_("C2") != named(["✱37·712·713"]):
        raise SystemExit("the page says which of what fails on the third reading fails on the first and on the second")
    # ✱33·12·13 and ✱31·13; the associative law; ✱33·123; the five of ✱37 from which PM has the six
    says = {"NNNNS": ["✱31·13", "✱33·12·13", "✱37·11"], "NNSSS": ["✱34·21", "✱37·35·353·65·66"], "SSSSS": ["✱33·123", "✱38·2"]}
    for labels, groups in says.items():
        if any("".join(r[key]["v"] for key in COLUMNS) != labels for r in rows if number(r) in named(groups)):
            raise SystemExit(f"the page says that the labels of {', '.join(groups)} are {labels}")
    letters = lambda key: {number(r) for r in rows if r[key]["v"] == "S" and r[key].get("how", "").endswith("letters")}
    if letters("P3") != named(["✱38·22·23·3"]) or not letters("P1") == letters("C1") == letters("L1") == {"✱38·2"} or letters("P2") | letters("C2") | letters("L3"):
        raise SystemExit("the page says which proofs ask something of the letters")
    nso = {k: [count(rows, k, v) for v in "NS"] for k in COLUMNS}
    general = [r for r in rows if r["P1"]["v"] == "S" and "individuals" not in r["P1"].get("how", "")]
    # what the second count makes a theorem, and what statements about classes do as functions of individuals
    gained = {k: is_(c) - is_(k) for k, c in (("P1", "C1"), ("P2", "C2"))}
    changes = {(k, e): {number(r) for r in rows if r.get("with", {}).get(k) == e} for k in ("P1", "P2", "P3") for e in EXTENSIONS}
    of_individuals = changes["P1", "contexts"] | changes["P1", "statements"]
    if changes["P3", "contexts"] != named(["✱37·71·711·712·713"]) or any(changes[k, e] for k, e in (("P3", "statements"), ("P2", "contexts"), ("P2", "statements"))):
        raise SystemExit("the page says what becomes a theorem on the second and on the third reading where statements about classes are granted")
    if gained["P1"] - gained["P2"] != of_individuals or not of_individuals <= is_("P2"):
        raise SystemExit("the page says what becomes a theorem by the second count on the first reading and not on the second")
    cells = {k: "| {} | {} | {} | {} |".format(*nso[k], *nso[c]) for k, c in (("P1", "C1"), ("P2", "C2"))}
    more, both = gained["P1"], gained["P2"]
    return [f"In this library {len(rows)} propositions of these numbers are proved with the axioms",
            f"(p. 172) {cells['P1']} | **2.** ", f"(p. 174) {cells['P2']} | **3.** ", f"| {nso['P3'][0]} | {nso['P3'][1]} | none | |",
            f"{len(fail)} of the {len(rows)} propositions are lost without them on the Introduction's account, {nso['P1'][0]} on that of ✱12, "
            f"and {nso['P2'][0]} on our reconstruction.",
            f"**On the third reading all but {len(fail)} are theorems.** [The {len(fail)}](#the-{len(fail)}-that-fail-on-the-third-reading) are six",
            f"## The {len(fail)} that fail on the third reading",
            *(f"| {group} |" for group in FAIL + ELSEWHERE),
            f"all {len(fail)} fail as well, by the first count. By the second, ✱37·712 and ✱37·713 are theorems and the other {len(fail) - 2} are not",
            f"Then {len(more)} of the {nso['P1'][0]} are theorems, and {len(both)} of the {nso['P2'][0]}.",
            f"**On the second reading the {len(both)} are** {of(both)}.",
            f"**On the first the {len(more)} are** these {len(both)} and {len(of_individuals)} more, which are theorems on the second by either count: {of(of_individuals)}.",
            f"For the other {len(more) - 2} of the {len(more)} this has not been asked",
            f"{len(general)} of the {nso['P3'][1]} are proved for arguments of any type",
            f"The {len(general)} propositions with S and no (i) in the first column",
            "that of ✱38·2 on the first reading and those of ✱38·22·23·3 on the third",
            f"<summary>The {len(rows)} propositions, with their labels in the nine cases</summary>",
            f"the {len(is_('C2') & not_('C1'))} that are theorems in the column 2, with classes",
            f"The other {len(fail - changes['P3', 'contexts'])} of the {len(fail)} still fail",
            f"seven of the {nso['P1'][0]} become theorems: {of(changes['P1', 'contexts'])} |",
            f"the {len(of_individuals)} named [above](#why-there-are-two-counts) become theorems"]


def page(text, rows):
    check_order(rows)
    for name, body in (("propositions", table(rows)), ("chapters", chapters(rows)), ("counts", counts(rows)), ("unrecorded", unrecorded(rows))):
        pattern = re.compile(rf"(<!-- begin {name} -->\n).*?(<!-- end {name} -->)", re.S)
        text, n = pattern.subn(lambda m: m.group(1) + body + "\n" + m.group(2), text)
        if n != 1:
            raise SystemExit(f"{PAGE.name}: region {name} not found once")
    check_entries(bounds(text), rows)
    check_compared(text)
    prose = " ".join(text.split())
    for sentence in [*numbered(items(text)), *sentences(rows)]:
        if sentence not in prose:
            raise SystemExit(f"{PAGE.name} does not say: {sentence}")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    for flag in ("--update", "--check", "--page", "--tables", "--items"):
        mode.add_argument(flag, action="store_true")
    parser.add_argument("-j", type=int, default=2, help="parts at a time, each with up to 5 GB of memory (default: 2)")
    parser.add_argument("--parts", help="with --check or --update: these parts only, as 33.1,34.2,36")
    args = parser.parse_args()
    only = args.parts.split(",") if args.parts else None
    if args.items:
        COMPARED.write_text("\n".join([HEADING, *compared(PAGE.read_text(encoding="utf-8"))]) + "\n", encoding="utf-8")
        return 0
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

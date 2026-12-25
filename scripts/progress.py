#!/usr/bin/env python3
"""Progress of the formalization: the record in data/progress.json, its history in data/progress_history.json,
and the generated tables of docs/PROGRESS.md. Reads only this repository's files.
Done counts come from the committed files at a git revision (default HEAD: its PM/*.lean files and
data/*_ledger.json), never the working tree; totals come from PM's own numbered items, in lists read from
the same commit (and, for every point of the history, from the commit the record measures):
  Vol I   data/vol1_items.json (assertions, Df, Pp, rules in words, per range; scripts/vol1_items.py);
  Vol II  data/vol2_labels.json, the distinct ✱-labels printed in bold in Project Gutenberg eBook #78255's
          HTML: an upper bound, definitions included;
  Vol III not counted (the Distributed Proofreaders text is not yet published).
Stated and proved use the rules of docs/FORMALIZATION_COMPARISON.md, apart from the premises listed under Units in
docs/PROGRESS.md; the third count is not that table's F:
  stated   an assertion with a theorem named for its PM number (t<c>_<d> for ✱2–✱5, q<c>_<d> from ✱9 on);
  proved   stated, in files with no sorry / axiom / native_decide, and not merely a primitive rule restated
           (the build and #print axioms are checked separately: AxiomCheck.lean, AllAxioms.lean);
  followed stated and proved, with a per-proposition ledger row that records what PM gives for the proof and what
           the Lean proof uses (pm-lines or pm-lines+extra; replay_ledger.json's FAITHFUL / REPAIRED); ranges
           without a ledger count 0 and are flagged.

The history: one point per dated release of CHANGELOG.md (a heading "## YYYY-MM-DD" or "## X.Y.Z — YYYY-MM-DD",
indented by at most three spaces, as Markdown allows), measured with this script at a commit that is stored
in data/progress_history.json and kept (docs/HISTORY.md, and RULES below). A release with no stored commit
is given one from git: the last commit of the first-parent line whose CHANGELOG.md has that release as its
newest entry and whose commit date is on or before the release's date (a daily snapshot, so that a point
chosen this way never counts work committed after the release's day), or, for a release older than the
first commit with a CHANGELOG.md, the last commit of the line whose commit date is on or before the
release's date. The newest release's commit moves to the last such commit at each run while it is the
newest and CHANGELOG.md has nothing under "Unreleased", if that commit descends from the one stored; every
other stored commit is kept, also where its
release's heading has since been corrected to a date before it, and the run stops (`HistoryError`) if one
is no longer an ancestor of the commit measured. A stored heading that CHANGELOG.md no longer has stops the
run until data/progress_history.json's "renamed" table says what became of it (its heading now, or null if
it was removed); no correction is inferred from the headings' places. Dates are UTC days, as git records
these commits. A release no
commit qualifies for is recorded as not measurable, with the reason. A point that this script cannot
measure at its commit, because the commit lacks a file, or a record of one of its files lacks a field,
that the measurement reads (`Absent`, raised where the file or field is read), is recorded as not
measurable, with the reason; any other error, a failed `git` command included, stops the run, and no
number is ever entered by hand.

Besides the counts, the record gives ✱9 by its own method (PM/Found9/), which the tables do not count:
its numbered propositions from data/star9f_ledger.json and what each reading derives, read from the
summary table of docs/STAR9_READINGS.md.

Usage: python3 scripts/progress.py [--ref REV] [--update] [--check] [--vol2-html PATH] [--version]
  prints the tables;
  --update   writes data/progress.json and data/progress_history.json for REV (default HEAD), and the
             generated regions of docs/PROGRESS.md (<!-- progress:… -->, <!-- progress-units:… -->,
             <!-- progress-parts:… -->); the stored commits and the "renamed" table are read from
             data/progress_history.json as committed at REV; all three output texts are computed before
             any output is opened for writing, so a failure while computing them leaves all three files
             untouched;
  --check    writes nothing; exit 1 if data/progress.json, data/progress_history.json or those regions differ
             from what git gives at the commit data/progress.json names, if that commit is not in HEAD's
             history, if a file the record is measured from (INPUTS) changed between that commit and HEAD,
             if CHANGELOG.md's dated releases, in order, are not those of that commit (a release added: then
             run --update; one removed or moved), if CHANGELOG.md has a heading that looks like a release but
             is not in the form above, if the history cannot be continued (a stored commit no longer an
             ancestor, a stored heading CHANGELOG.md no longer has that the "renamed" table does not
             account for), or if a release that a committed version of the history measured is no longer
             measured, or is no longer in the history and the "renamed" table does not say what became of it;
  --vol2-html PATH (pg78255-images.html) rewrites data/vol2_labels.json from it and stops: commit it, then
             run --update, which reads the list from the commit.
Exit codes: 0 ok · 1 --check found a difference · 2 usage, a file that cannot be read, or (--update) a
history that cannot be continued without the maintainer, with what to do."""
import json, logging, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_axiomcheck import declared   # (full name, is theorem) of a Lean file's public declarations

VERSION = "1.7.0"
RELEASED = "2026-12-25"

R = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_GIT = R
LEAN_REF = "HEAD"
IDS = "data/vol1_items.json"
VOL2_LABELS = "data/vol2_labels.json"
FOLLOWS = ("pm-lines", "pm-lines+extra")
# assertions about significance that the typed syntax builds in, so that no theorem states them (PM/Star20.lean,
# PM/Star21.lean); markdown() fails if they are not exactly what ✱20–✱24 leave unproved
BUILT_IN = {"*20.631", "*20.632", "*21.631", "*21.632"}
UNSOUND = re.compile(r"\bsorry\b|^axiom\s|native_decide", re.M)
# display ranges for Vol I, built from data/vol1_items.json's ranges
VOL1_RANGES = [("✱1–✱5", ("1", "2-5")), ("✱9–✱14", ("9", "10", "11-14")),
               ("✱20–✱56", ("20-56",)), ("✱60–✱97", ("60-97",))]


SUBJECT = {2: "immediate consequences of the primitive propositions", 3: "the logical product of two propositions",
           4: "equivalence and formal rules", 5: "miscellaneous propositions", 9: "extension of the theory of deduction from lower "
           "to higher types of propositions", 10: "theory of propositions containing one apparent variable",
           11: "theory of two apparent variables", 13: "identity", 14: "descriptions", 20: "general theory of classes",
           21: "general theory of relations", 22: "calculus of classes", 23: "calculus of relations",
           24: "the universal class, the null-class, and the existence of classes",
           25: "the universal relation, the null relation, and the existence of relations",
           30: "descriptive functions", 31: "converses of relations",
           32: "referents and relata of a given term", 33: "domains, converse domains and fields",
           34: "the relative product of two relations",
           35: "relations with limited domains and converse domains", 36: "relations with limited fields",
           37: "plural descriptive functions",
           38: "relations and classes derived from a double descriptive function",
           40: "products and sums of classes of classes",
           41: "the product and sum of a class of relations",
           42: "miscellaneous propositions on products and sums",
           43: "the relations of a relative product to its factors",
           50: "identity and diversity as relations",
           51: "unit classes",
           52: "the cardinal number 1",
           53: "miscellaneous propositions involving unit classes",
           54: "cardinal couples",
           55: "ordinal couples",
           56: "the ordinal number 2ᵣ", 60: "sub-classes", 61: "sub-relations",
           62: "the relation of membership of a class",
           70: "relations whose classes of referents and of relata belong to given classes",
           71: "one-many, many-one and one-one relations",
           72: "miscellaneous propositions concerning one-many, many-one and one-one relations",
           73: "similarity of classes",
           74: "one-many and many-one relations with limited fields",
           80: "elementary properties of selections",
           81: "selections from many-one relations",
           82: "selections from relative products",
           83: "selections from classes of classes",
           84: "classes of mutually exclusive classes",
           85: "miscellaneous propositions on selections",
           88: "conditions for the existence of selections",
           90: "the ancestral relation",
           91: "powers of a relation",
           92: "powers of one-many and many-one relations",
           93: "inductive analysis of the field of a relation",
           94: "powers of relative products",
           95: "the equi-factor relation",
           96: "the posterity of a term",
           97: "analysis of the field of a relation into families"}

# Chapters that the tables count by ✱10's method but that are also formalized by their own method, which the
# tables do not count: the directory, the ledger and the page that reports the results by that method. Shown
# for a commit only when the ledger is there.
OWN_METHOD = {9: {"dir": "PM/Found9/", "ledger": "data/star9f_ledger.json", "page": "docs/STAR9_READINGS.md"}}


# Dates as git records the commits, in UTC (every commit of the repository is recorded at +0000; TZ=UTC with
# format-local makes the rule hold for any commit). LC_ALL=C keeps git's output in one language; no message of
# git's is read or recorded.
UTC_DAY = "--date=format-local:%Y-%m-%d"
GIT_ENV = {**os.environ, "TZ": "UTC", "LC_ALL": "C"}


def git(*a):
    return subprocess.run(["git", "-C", LEAN_GIT, *a], check=True, capture_output=True, encoding="utf-8",
                          env=GIT_ENV).stdout


class Absent(Exception):
    """What the measurement reads is not in the commit measured: a file, or a field of a record in one of its
    files. Raised only where that file or field is read, so that it means exactly that; the message is the
    reason a release is recorded as not measurable."""


class Record(dict):
    """A JSON object read from a committed file: a field it lacks is `Absent`, naming the file (`get` and
    `in` behave as for any dict)."""

    def __init__(self, path, fields):
        super().__init__(fields)
        self.path = path

    def __missing__(self, key):
        raise Absent(f"a record of {self.path} has no field {key!r}, which the measurement reads")


class Files(dict):
    """The text of the commit's files, by path: a file the commit lacks is `Absent`."""

    def __missing__(self, path):
        raise Absent(f"the commit has no file {path}, which the measurement reads")


# Every path read with LG, so that check() can confirm INPUTS covers what the measurement reads.
READ = set()


def LG(path):
    """The file at LEAN_REF. `Absent` if the commit has no such file; any other failure of git stops the run."""
    READ.add(path)
    try:
        return git("show", f"{LEAN_REF}:{path}")
    except subprocess.CalledProcessError:
        if path not in git("ls-tree", "--name-only", LEAN_REF, "--", path).splitlines():
            raise Absent(f"the commit has no file {path}, which the measurement reads") from None
        raise


def rows(path):
    """A committed JSON file at LEAN_REF, its objects as Records."""
    return json.loads(LG(path), object_hook=lambda fields: Record(path, fields))


def bar(p, w=20):
    n = round(p * w / 100)
    return "█" * n + "░" * (w - n)


def pct(a, b):
    return round(100 * a / b, 1) if b else None


def vol2_labels_from_html(path):
    """Distinct ✱N·M labels in bold (<b>✱N·M.</b>, also combined ones such as ✱106·4·41·411 and misprinted
    separators such as ✱102*74), with the page of their first bold occurrence."""
    t = open(path, encoding="utf-8").read()
    labels, page = {}, None
    for m in re.finditer(r'id="Page_(\d+)"|<b>(.*?)</b>', t, re.S):
        if m.group(1):
            page = int(m.group(1)); continue
        s = re.sub(r"</?a[^>]*>", "", m.group(2)).strip()
        mm = re.fullmatch(r"\*(\d+)((?:\s*[·.*\-]\s*\*?\d+)+)\s*\.?", s)
        if not mm: continue
        c = int(mm.group(1))
        for d in re.findall(r"\d+", mm.group(2)):
            labels.setdefault((c, d), page)
    return labels


def write_vol2_labels(labels):
    out = [{"chapter": c, "number": d, "page": p} for (c, d), p in labels.items()]
    with open(os.path.join(R, VOL2_LABELS), "w", encoding="utf-8") as f:
        f.write("[\n" + ",\n".join(json.dumps(r) for r in out) + "\n]\n")


def item_lists():
    """PM's numbered items at LEAN_REF, the totals: data/vol1_items.json, and data/vol2_labels.json in order
    of first bold occurrence ((chapter, number) -> page). Read from the commit, never the working tree, so
    that the figures and the commit they name go together."""
    return rows(IDS), {(r["chapter"], r["number"]): r["page"] for r in rows(VOL2_LABELS)}


def compute(lists=None):
    """The counts at LEAN_REF, out of the item lists `lists` (item_lists() at LEAN_REF if not given; the
    history passes the record commit's)."""
    ids, lab = lists if lists is not None else item_lists()
    cat = {x["id"]: x["cat"] for x in ids}
    rng = {x["id"]: x["range"] for x in ids}
    pages = {x["id"]: x["page"] for x in ids}
    ch = lambda i: int(i[1:].split(".")[0])
    files = [f for f in git("ls-tree", "-r", "--name-only", LEAN_REF, "PM/").split() if f.endswith(".lean")]
    src = Files({f: LG(f) for f in files})
    stated, proved, followed = set(), set(), set()

    # ✱2–✱5: Replay.lean / Replay2.lean, ledgers replay_ledger.json (tags) and replay2_ledger.json (fidelity)
    r1 = {x["id"]: x for x in rows("data/replay_ledger.json")}
    r2 = {x["id"]: x for x in rows("data/replay2_ledger.json")}
    for f in ("PM/Replay.lean", "PM/Replay2.lean"):
        clean = not UNSOUND.search(src[f])
        for c, d in re.findall(r"^theorem t(\d+)_(\d+)\b", src[f], re.M):
            i = f"*{c}.{d}"
            if cat.get(i) != "assertion": continue
            stated.add(i)
            if clean: proved.add(i)
            if clean and (r2[i]["fidelity"] in FOLLOWS if i in r2 else r1[i]["tag"] in ("FAITHFUL", "REPAIRED")):
                followed.add(i)

    # ✱9–✱10: Star10.lean; no per-proposition ledger. A proof that is one primitive rule of the embedding
    # (QThm.inst/gen/distrib/mp, or q10_1/q10_12 applied to variables) restates a primitive: stated, not proved.
    s10 = src["PM/Star10.lean"]
    restated, by_star10 = [], set()
    alld = list(re.finditer(r"^theorem\s+(q\d+_\w+)", s10, re.M))
    for k, m in enumerate(alld):
        mm = re.fullmatch(r"q(\d+)_(\d+)", m.group(1))
        if not mm: continue
        i = f"*{mm.group(1)}.{mm.group(2)}"
        if cat.get(i) != "assertion": continue
        body = s10[m.end():alld[k + 1].start() if k + 1 < len(alld) else len(s10)].split(":=", 1)[1]
        body = re.split(r"\n/--|\n/-!", body)[0].strip()
        stated.add(i)
        by_star10.add(i)
        if re.fullmatch(r"(QThm\.(inst|gen|distrib|mp)|q10_1|q10_12)( [\wφψχ]+)*", body):
            restated.append(i)
        elif not UNSOUND.search(s10):
            proved.add(i)

    # ✱11 onward, all volumes: q<c>_<d> (variant q<c>_<d>_neg counts once) in any PM file, ledgers star<c>_ledger.json
    ledgers = [f for f in git("ls-tree", "-r", "--name-only", LEAN_REF, "data/").split()
               if re.fullmatch(r"data/star\d+_ledger\.json", f)]
    led = {x["id"]: x for f in ledgers for x in rows(f)}
    data_files = set(git("ls-tree", "-r", "--name-only", LEAN_REF, "data/").split())
    later = {}   # chapter >= 11 not in Vol I's list: Vol II/III
    for f, s in src.items():
        if f == "PM/Star10.lean": continue
        clean = not UNSOUND.search(s)
        for c, d in re.findall(r"^theorem\s+q(\d+)_(\d+)(?:_neg)?\b(?!_)", s, re.M):
            if int(c) < 11: continue
            i = f"*{c}.{d}"
            if int(c) > 97:
                later.setdefault(i, clean); continue
            if cat.get(i) != "assertion": continue
            stated.add(i)
            if clean: proved.add(i)
            if clean and i in led and led[i]["fidelity"] in FOLLOWS: followed.add(i)
    ledgered_ranges = {rng[i] for i in led if i in rng} | {"2-5"}

    def cell(ranges):
        A = [i for i, c in cat.items() if c == "assertion" and rng[i] in ranges]
        o = {"assertions": len(A),
             "Df": sum(cat[i] == "Df" and rng[i] in ranges for i in cat),
             "Pp": sum(cat[i] == "Pp" and rng[i] in ranges for i in cat),
             "rules_in_words": sum(cat[i] == "rule/prose" and rng[i] in ranges for i in cat),
             "stated": len(stated & set(A)), "proved": len(proved & set(A)), "followed": len(followed & set(A)),
             "followed_not_recorded_ranges": [r for r in ranges if r not in ledgered_ranges
                                              and any(rng[i] == r for i in stated)]}
        o["items"] = o["assertions"] + o["Df"] + o["Pp"] + o["rules_in_words"]
        o["proved_pct"] = pct(o["proved"], o["assertions"])
        return o

    by_range = {name: cell(rs) for name, rs in VOL1_RANGES}
    vol1 = cell(tuple(r for _, rs in VOL1_RANGES for r in rs))
    vol1["chapters"] = [min(ch(i) for i in cat), max(ch(i) for i in cat)]
    assert vol1["items"] == len(ids), (vol1["items"], len(ids))
    # chapters with at least one stated item
    by_chapter = []
    for c in sorted({ch(i) for i in stated}):
        A = {i for i in cat if ch(i) == c and cat[i] == "assertion"}
        pg = [pages[i] for i in cat if ch(i) == c and pages[i]]
        own = OWN_METHOD.get(c)
        by_chapter.append({"chapter": c, "pages": [min(pg), max(pg)], "assertions": len(A),
                           "stated": len(stated & A), "proved": len(proved & A), "followed": len(followed & A),
                           "ledger": 2 <= c <= 5 or any(i in led for i in A),
                           # counted here by ✱10's method (PM/Star10.lean), which keeps no per-proposition ledger
                           "star10_method": bool(by_star10 & A),
                           # the chapter by its own method, not counted here: where it is and where it is reported
                           "own_method": own if own and own["ledger"] in data_files else None})

    v2 = {k: p for k, p in lab.items() if 100 <= k[0] <= 234}
    v2_ids = {f"*{c}.{d}" for c, d in v2}
    # Vol II's assertions are not yet counted (only its numbered labels, definitions included), so its total
    # of assertions is unknown (None) and so is its proved share: the labels are not a denominator for it
    vol2 = {"labels_upper_bound": len(v2), "assertions": None,
            "chapters": [min(c for c, _ in v2), max(c for c, _ in v2)],
            "labels_outside_100_234": sorted(f"*{c}.{d}" for c, d in lab if not 100 <= c <= 234),
            "stated": len([i for i in later if i in v2_ids]), "proved": len([i for i in later if i in v2_ids and later[i]]),
            "followed": len([i for i in later if i in v2_ids and later[i] and i in led and led[i]["fidelity"] in FOLLOWS])}
    vol2["proved_pct"] = pct(vol2["proved"], vol2["assertions"]) if vol2["assertions"] is not None else None
    v3_ids = [i for i in later if ch(i) > vol2["chapters"][1]]
    vol3 = {"total": None, "stated": len(v3_ids), "proved": len([i for i in v3_ids if later[i]]),
            "followed": len([i for i in v3_ids if later[i] and i in led and led[i]["fidelity"] in FOLLOWS])}

    # milestones
    def chap(lo, hi=None):
        hi = hi or lo
        A = [i for i, c in cat.items() if c == "assertion" and lo <= ch(i) <= hi]
        P = [i for i in A if i in proved]
        pg = [pages[i] for i, c in cat.items() if lo <= ch(i) <= hi and pages[i]]
        return A, P, [min(pg), max(pg)]

    def status(assertions, done):
        # a primitive rule restated and an assertion built into the syntax are never counted as proved, so
        # they do not keep a milestone open
        left = set(assertions) - set(done) - set(restated) - BUILT_IN
        return "not started" if not done else ("in progress" if left else "done")

    ms = []
    star12 = [i for i in cat if ch(i) == 12]
    pp12 = [i for i in star12 if cat[i] == "Pp"]
    a12, _, pg12 = chap(12)
    ok12 = not a12 and all(led.get(i, {}).get("category") == "primitive" for i in pp12)
    ms.append({"key": "types", "what": "Types and reducibility (✱12)", "pages": pg12, "volume": "I",
               "status": "done" if ok12 else "not started",
               "detail": f"✱12 has no assertions; its primitive propositions {' and '.join(lbl(i) for i in pp12)} are "
               "rules of the system" if ok12 else None, "pp": pp12})
    A, P, pg = chap(14)
    # proved only as a schema (one theorem per instance), as a section heading of the Lean file says
    schema = sorted(i for i in P if any(f"/-! ## {lbl(i)} as a schema -/" in s for s in src.values()))
    ms.append({"key": "descriptions", "what": "Descriptions (✱14)", "pages": pg, "volume": "I",
               "status": status(A, P), "proved": len(P), "total": len(A),
               "not_proved": sorted(set(A) - set(P), key=lambda i: [int(x) for x in i[1:].split(".")]),
               "as_schema": schema})
    A, P, pg = chap(20, 24)
    ms.append({"key": "classes", "what": "Classes (✱20–✱24)", "pages": pg, "volume": "I",
               "status": status(A, P), "proved": len(P), "total": len(A),
               "proved_by_chapter": {f"*{c}": len(chap(c)[1]) for c in range(20, 25)},
               "total_by_chapter": {f"*{c}": len(chap(c)[0]) for c in range(20, 25)},
               "not_proved_started": sorted((i for i in set(A) - set(P) if len(chap(ch(i))[1])),
                                            key=lambda i: [int(x) for x in i[1:].split(".")])})
    A54, P54, _ = chap(54)
    ms.append({"key": "54.43", "what": "✱54·43, from which PM says 1 + 1 = 2 will follow", "pages": [pages["*54.43"]] * 2, "volume": "I",
               "status": "done" if "*54.43" in proved else ("in progress" if P54 else "not started"),
               "chapter_54_proved": len(P54), "chapter_54_total": len(A54)})
    _, _, pg97 = chap(97)
    all1 = chap(1, 97)[:2]
    ms.append({"key": "end1", "what": "End of Vol I (✱97)", "pages": [pg97[1]] * 2, "volume": "I",
               "status": status(*all1), "proved": vol1["proved"], "total": vol1["assertions"]})
    i110 = "*110.643"
    ms.append({"key": "110.643", "what": "✱110·643, 1 + 1 = 2", "pages": [v2[(110, "643")]] * 2, "volume": "II",
               "status": "done" if i110 in later and later[i110] else
               ("in progress" if any(ch(i) == 110 for i in later) else "not started")})
    last = max((k for k in v2 if k[0] == vol2["chapters"][1]), key=lambda k: v2[k])
    ms.append({"key": "end2", "what": f"End of Vol II (✱{vol2['chapters'][1]})", "pages": [v2[last]] * 2,
               "volume": "II", "status": "in progress" if vol2["proved"] else "not started"})
    ms.append({"key": "end3", "what": "End of Vol III", "pages": None, "volume": "III",
               "status": "in progress" if vol3["proved"] else "not started"})

    # the wider unit of RedCheck.lean and StyleCheck.lean (their `isPMProp`): the public declarations named
    # PM.q<s> with s starting with a digit, and every PM.QL.<s>; each sorted into the units of docs/PROGRESS.md
    unit = {"lifted": 0, "assertions": 0, "proved": 0, "restated": 0, "Pp": 0, "rules_in_words": 0, "other": []}
    unproved = []
    for f, s in src.items():
        for name, _ in declared(s):
            parts = name.split(".")
            if parts[:2] == ["PM", "QL"] and len(parts) == 3:
                unit["lifted"] += 1; continue
            if not (len(parts) == 2 and parts[0] == "PM" and re.match(r"q[0-9]", parts[1])): continue
            mm = re.fullmatch(r"q(\d+)_(\d+)", parts[1])
            c = cat.get(f"*{mm.group(1)}.{mm.group(2)}") if mm else None
            i = f"*{mm.group(1)}.{mm.group(2)}" if mm else None
            if c == "assertion":
                unit["assertions"] += 1
                if i in proved: unit["proved"] += 1
                elif i in restated: unit["restated"] += 1
                else: unproved.append(lbl(i))
            elif c == "Pp": unit["Pp"] += 1
            elif c == "rule/prose": unit["rules_in_words"] += 1
            else: unit["other"].append(name)
    if unproved:
        log.error(f"{LEAN_REF} states {len(unproved)} assertions that it does not prove ({', '.join(unproved[:3])}, ...), "
                  "and cannot be measured. If it was chosen for a release, a newer release's heading in CHANGELOG.md "
                  "is not committed yet: commit that heading, then run python3 scripts/progress.py --update")
        sys.exit(2)
    unit["helpers"] = len(unit.pop("other"))
    unit["total"] = unit["lifted"] + unit["assertions"] + unit["Pp"] + unit["rules_in_words"] + unit["helpers"]
    assert unit["assertions"] == unit["proved"] + unit["restated"], unit
    unit["proved_2_5"] = len([i for i in proved if 2 <= ch(i) <= 5])
    assert unit["proved"] + unit["proved_2_5"] == vol1["proved"], (unit, vol1["proved"])

    full = git("rev-parse", f"{LEAN_REF}^{{commit}}").strip()
    for c in by_chapter:
        c["subject"] = SUBJECT.get(c["chapter"], "")
    return {"lean_ref": LEAN_REF, "lean_commit": full[:7], "commit": full,
            "check_unit": unit,
            "vol1": vol1, "vol1_by_range": by_range, "vol2": vol2, "vol3": vol3,
            "restated_primitives": sorted(restated, key=lambda i: [int(x) for x in i[1:].split(".")]), "ledgers": sorted(ledgers + ["data/replay_ledger.json",
                                                                                   "data/replay2_ledger.json"]),
            "milestones": ms, "vol1_by_chapter": by_chapter}


def fmt_pages(m):
    p = m["pages"]
    if not p: return "not yet counted"
    return f"Vol {m['volume']}, p. {p[0]}" if p[0] == p[1] else f"Vol {m['volume']}, pp. {p[0]}–{p[1]}"


def n(x):
    return f"{x:,}"


def lbl(i):
    return i.replace("*", "✱").replace(".", "·")


def show_pct(p):
    return "0%" if p == 0 else f"{p}%"


def share_cell(p):
    """The proved-share cell of a table: the bar and the share, or a dash where the share is unknown."""
    return "—" if p is None else f"`{bar(p)}` {show_pct(p)}"


def vol2_labels_text(v2):
    """What Vol II's count is: labels, not assertions, whose total is not known (the wording of the volumes
    chart, scripts/charts.py)."""
    return (f"{n(v2['labels_upper_bound'])} distinct numbered labels, definitions included; the assertion "
            "total is unknown")


def markdown_units(d):
    """The paragraph of docs/PROGRESS.md's Units on the wider unit of RedCheck.lean and StyleCheck.lean."""
    u = d["check_unit"]
    return (f"The checks use a wider unit. `RedCheck.lean` and `StyleCheck.lean` treat **{n(u['total'])} declarations "
            f"as \"PM propositions\"**: {u['lifted']} lifted copies, {u['assertions']} numbered assertions from ✱9 on "
            f"({u['proved']} proved and the {u['restated']} primitive-rule restatements), {u['Pp']} primitive "
            f"propositions, {u['rules_in_words']} rules stated in words, and {u['helpers']} helpers or variants. The "
            f"{d['vol1']['proved']} proved assertions of the tables are those {u['proved']} plus the {u['proved_2_5']} "
            "✱2–✱5 theorems of `PM/Replay.lean` and `PM/Replay2.lean`. These figures are for the commit named with "
            f"the tables below, `{d['lean_commit']}`, and are generated with them.\n")


def chapters_list(cs):
    return " and ".join(f"✱{c}" for c in cs) if len(cs) <= 2 else ", ".join(f"✱{c}" for c in cs[:-1]) + f" and ✱{cs[-1]}"


def star10_note(d):
    """Footnote a's sentence on the chapters counted by ✱10's method and those also formalized by their own
    method, from the record's flags (`star10_method`, `own_method`); empty if there are none."""
    s10 = [c["chapter"] for c in d["vol1_by_chapter"] if c["star10_method"]]
    out = ""
    if s10:
        out += (f"{chapters_list(s10)} {'are' if len(s10) > 1 else 'is'} counted here by ✱10's method, which keeps no "
                "per-proposition ledger (\"ns\" in the [formalization table](FORMALIZATION_COMPARISON.md)), so "
                f"{'they add' if len(s10) > 1 else 'it adds'} 0 here. ")
    for c in d["vol1_by_chapter"]:
        o = c["own_method"]
        if o:
            out += (f"✱{c['chapter']} by its own method (`{o['dir']}`, ledger `{o['ledger']}`) is not counted here; "
                    f"its results are in [{o['page'].split('/')[-1]}]({o['page'].split('/')[-1]}). ")
    return out


def markdown(d):
    v1, v2, v3 = d["vol1"], d["vol2"], d["vol3"]
    sym = {"done": "✅ done", "in progress": "🟡 in progress", "not started": "⬜ not started"}
    L = []
    L.append(f"Generated by `scripts/progress.py` from the files at commit `{d['lean_commit']}`; no dates are "
             "estimated. The unit is one of PM's numbered assertions, and "
             "**stated / proved** mean the same as S / P in the "
             "[formalization table](FORMALIZATION_COMPARISON.md), but for the premises named under "
             "[Units](#units). **Proof compared with PM** is defined there too. It is not that table's F, for "
             "which the record must say that the proof follows PM's own. The counts come from the Lean files' theorem "
             "names and the ledgers; that the proofs check comes from building them. The bar shows the share "
             "proved. Footnotes ᵃ–ᵉ are below the tables.")
    L.append("")
    L.append("| | Stated | Proved | Proof compared with PM | Total in PM | Proved share |")
    L.append("|---|---|---|---|---|---|")
    L.append(f"| **Vol I** (✱{v1['chapters'][0]}–✱{v1['chapters'][1]}) | {n(v1['stated'])} | {n(v1['proved'])} | "
             f"{n(v1['followed'])}ᵃ | {n(v1['assertions'])} assertionsᵇ | {share_cell(v1['proved_pct'])} |")
    L.append(f"| **Vol II** (✱{v2['chapters'][0]}–✱{v2['chapters'][1]}) | {n(v2['stated'])} | {n(v2['proved'])} | "
             f"{n(v2['followed'])} | {vol2_labels_text(v2)}ᶜ | {share_cell(v2['proved_pct'])} |")
    L.append(f"| **Vol III** | {n(v3['stated'])} | {n(v3['proved'])} | {n(v3['followed'])} | not yet countedᵈ | — |")
    L.append("")
    L.append("Vol I by range:")
    L.append("")
    L.append("| Range | Stated | Proved | Proof compared with PM | Assertions | Also numbered (Df / Pp / rules in words) | Proved share |")
    L.append("|---|---|---|---|---|---|---|")
    for name, c in d["vol1_by_range"].items():
        fn = "ᵃ" if c["followed_not_recorded_ranges"] else ""
        bp = share_cell(c["proved_pct"])   # None where the range has no assertions
        L.append(f"| {name} | {n(c['stated'])} | {n(c['proved'])} | {n(c['followed'])}{fn} | {n(c['assertions'])} | "
                 f"{c['Df']} / {c['Pp']} / {c['rules_in_words']} | {bp} |")
    L.append("")
    L.append("Vol I by chapter (chapters with at least one statement):")
    L.append("")
    L.append("| Chapter | Subject | Pages (1910) | Stated | Proved | Proof compared with PM | Assertions |")
    L.append("|---|---|---|---|---|---|---|")
    for c in d["vol1_by_chapter"]:
        L.append(f"| ✱{c['chapter']} | {SUBJECT.get(c['chapter'], '')} | {c['pages'][0]}–{c['pages'][1]} | "
                 f"{c['stated']} | {c['proved']} | {c['followed'] if c['ledger'] else 'nsᵃ'} | {c['assertions']} |")
    L.append("")
    L.append("Milestonesᵉ:")
    L.append("")
    L.append("| Milestone | Page in the print (Vol I 1910, Vol II 1912) | Status |")
    L.append("|---|---|---|")
    for m in d["milestones"]:
        s = sym[m["status"]]
        if m["key"] == "types": s += f": {m['detail']}"
        elif m["key"] in ("descriptions", "classes", "end1") and m["status"] != "not started":
            s += f": {n(m['proved'])} of {n(m['total'])} assertions proved"
            if m["key"] == "descriptions" and m["not_proved"]:
                s += f" (not {', '.join(lbl(x) for x in m['not_proved'])})"
            if m["key"] == "descriptions" and m.get("as_schema"):
                # the reason is the one docs/PROGRESS.md and PM/Star14.lean give; fail rather than print a stale one
                why = {"*14.3": "its printed form has p, q as apparent variables, which needs a type of "
                       "propositions the 1910 encoding does not have"}
                assert set(m["as_schema"]) <= set(why), m["as_schema"]
                s += "; " + "; ".join(f"{lbl(i)} as a schema (one theorem per instance), not as printed: {why[i]}"
                                      for i in m["as_schema"])
            if m["key"] == "classes":
                started = [c for c in m["proved_by_chapter"] if m["proved_by_chapter"][c]]
                rest = [c for c in m["proved_by_chapter"] if not m["proved_by_chapter"][c]]
                s += " (" + ", ".join(f"{lbl(c)} {m['proved_by_chapter'][c]} of {m['total_by_chapter'][c]}"
                                      for c in started)
                runs = []   # the chapters not started, in runs of consecutive numbers
                for c in rest:
                    if runs and int(c[1:]) == int(runs[-1][-1][1:]) + 1: runs[-1].append(c)
                    else: runs.append([c])
                if rest: s += "; " + ", ".join(f"{lbl(r[0])}–{lbl(r[-1])}" if len(r) > 1 else lbl(r[0])
                                               for r in runs) + " not started"
                s += ")"
                # the reasons are the ones PM/Star20.lean and PM/Star21.lean give; fail rather than print stale ones
                why = {tuple(sorted(BUILT_IN)): "about significance, built into the syntax, "
                       "so not counted as proved"}
                assert set(m["not_proved_started"]) == {i for k in why for i in k}, m["not_proved_started"]
                s += ". Not counted: " + "; ".join(f"{', '.join(lbl(i) for i in k)} ({w})" for k, w in why.items())
        L.append(f"| {m['what']} | {fmt_pages(m)} | {s} |")
    L.append("")
    L.append("ᵃ Counted only where this repository keeps a per-proposition ledger. " + star10_note(d)
             + f"{len(d['restated_primitives'])} stated items "
             f"({', '.join(lbl(x) for x in d['restated_primitives'])}) are primitive rules "
             "of the system, so they are not counted as proved.")
    L.append(f"ᵇ Counted from the Gutenberg #78050 text with a few corrections (`data/vol1_items.json`), as in the formalization table: "
             f"{n(v1['items'])} numbered items, of which {n(v1['assertions'])} are assertions, {v1['Df']} definitions, "
             f"{v1['Pp']} primitive propositions and {v1['rules_in_words']} rules stated in words, through ✱14. "
             "Only assertions are counted as done or total.")
    L.append(f"ᶜ The distinct ✱{v2['chapters'][0]}–✱{v2['chapters'][1]} labels printed in bold in the Gutenberg "
             "#78255 transcription (`data/vol2_labels.json`), definitions included (a label repeated in a quotation "
             "counts once), not checked item by item: an upper bound on Vol II's numbered items, not a count of its "
             "assertions, so no proved share is given. It will be replaced when a per-item list of Vol II is built.")
    L.append("ᵈ The Distributed Proofreaders text of Vol III is not yet published, so its items have not been "
             "counted here.")
    L.append("ᵉ Pages are those of the first and last numbered item concerned, from the same lists as the totals. "
             "A milestone is done when every assertion in it is proved, or is one this embedding cannot count as "
             "proved (a primitive rule restated, or a statement about significance built into the syntax); in "
             "progress when some are proved; and not started when none are; a single proposition is in progress "
             "when its chapter has proved assertions.")
    # a blank line between footnotes, so that each renders as its own paragraph
    out = []
    for x in L:
        if x and x[0] in "ᵇᶜᵈᵉ": out.append("")
        out.append(x)
    return "\n".join(out) + "\n"




# ---------------------------------------------------------------- the part table (docs/PROGRESS.md)

# Vol I by part, the grouping of the chapters formalized so far. Every chapter with a statement must be in a
# part: a new chapter fails the run until it is placed here, rather than being left out of the table.
PARTS = [("Propositional logic", (1, 2, 3, 4, 5), "range"),
         ("Apparent variables", (9, 10, 11), "chapters"),
         ("Types and reducibility", (12,), "chapters"),
         ("Identity, descriptions", (13, 14), "chapters"),
         ("Classes, relations", (20, 21), "chapters"),
         ("Calculus of classes, of relations", (22, 23), "chapters"),
         ("Universal class, null-class, existence of classes", (24,), "chapters"),
         ("Universal relation, null relation, existence of relations", (25,), "chapters"),
         ("Descriptive functions, converses of relations", (30, 31), "chapters"),
         ("Referents and relata, domains and fields of relations", (32, 33), "chapters"),
         ("Relative product of two relations", (34,), "chapters"),
         ("Relations with limited domains, converse domains and fields", (35, 36), "chapters"),
         ("Plural descriptive functions", (37,), "chapters"),
         ("Relations and classes derived from a double descriptive function", (38,), "chapters"),
         ("Products and sums of classes of classes", (40,), "chapters"),
         ("Products and sums of classes of relations, miscellaneous propositions", (41, 42), "chapters"),
         ("Relations of a relative product to its factors", (43,), "chapters"),
         ("Identity and diversity as relations", (50,), "chapters"),
         ("Unit classes and the cardinal number 1", (51, 52), "chapters"),
         ("Miscellaneous propositions involving unit classes", (53,), "chapters"),
         ("Cardinal couples", (54,), "chapters"),
         ("Ordinal couples", (55,), "chapters"),
         ("The ordinal number 2ᵣ", (56,), "chapters"),
         ("Sub-classes", (60,), "chapters"),
         ("Sub-relations", (61,), "chapters"),
         ("The relation of membership of a class", (62,), "chapters"),
         ("Relations with referents and relata in given classes", (70,), "chapters"),
         ("One-many, many-one and one-one relations", (71,), "chapters"),
         ("Miscellaneous propositions on one-many, many-one and one-one relations", (72,), "chapters"),
         ("Similarity of classes", (73,), "chapters"),
         ("One-many and many-one relations with limited fields", (74,), "chapters"),
         ("Elementary properties of selections", (80,), "chapters"),
         ("Selections from many-one relations", (81,), "chapters"),
         ("Selections from relative products", (82,), "chapters"),
         ("Selections from classes of classes", (83,), "chapters"),
         ("Classes of mutually exclusive classes", (84,), "chapters"),
         ("Miscellaneous propositions on selections", (85,), "chapters"),
         ("Conditions for the existence of selections", (88,), "chapters"),
         ("The ancestral relation", (90,), "chapters"),
         ("Powers of a relation", (91,), "chapters"),
         ("Powers of one-many and many-one relations", (92,), "chapters"),
         ("Inductive analysis of the field of a relation", (93,), "chapters"),
         ("Powers of relative products", (94,), "chapters"),
         ("The equi-factor relation", (95,), "chapters"),
         ("The posterity of a term", (96,), "chapters"),
         ("Analysis of the field of a relation into families", (97,), "chapters")]
WORDS = {1: "one", 2: "two", 3: "three", 4: "four", 5: "five"}


def markdown_parts(d, ids):
    """The table of Vol I by part, with its notes: generated, at the commit of the other tables, out of the
    item list `ids` that the tables were measured with."""
    by_ch = {c["chapter"]: c for c in d["vol1_by_chapter"]}
    placed = {c for _, cs, _ in PARTS for c in cs}
    unplaced = sorted(set(by_ch) - placed)
    if unplaced:
        raise SystemExit(f"progress.py: chapters with a statement but no part in PARTS: {unplaced}; add them")
    ms = {m["key"]: m for m in d["milestones"]}
    schema = set(ms["descriptions"].get("as_schema", []))
    L = [f"Generated by `scripts/progress.py` from the files at commit `{d['lean_commit']}`, with the tables "
         "below. Numbered assertions proved, by part of Vol I; where a part has several chapters, one figure "
         "per chapter.", "",
         "| Part of Vol I | Chapters | Numbered assertions proved |", "|---|---|---|"]
    for name, chs, how in PARTS:
        cells = []
        if how == "range":
            A = [x for x in ids if x["cat"] == "assertion" and int(x["id"][1:].split(".")[0]) in chs]
            proved = sum(by_ch[c]["proved"] for c in chs if c in by_ch)
            cells.append(f"{proved} of {len(A)}")
            label = f"✱{chs[0]}–✱{chs[-1]}"
        else:
            for c in chs:
                if c in by_ch:
                    x = by_ch[c]
                    cell = f"{x['proved']} of {x['assertions']}"
                    if any(i.startswith(f"*{c}.") for i in schema):
                        cell += " (" + ", ".join(lbl(i) for i in sorted(schema) if i.startswith(f"*{c}.")) \
                                + " as a schema)"
                    cells.append(cell)
                elif c == 12 and ms["types"]["status"] == "done":
                    cells.append("no assertions: " + ", ".join(lbl(i) for i in ms["types"]["pp"]) + " are rules")
                else:
                    cells.append("not started")
            label = ", ".join(f"✱{c}" for c in chs)
        L.append(f"| {name} | {label} | {'; '.join(cells)} |")
    v1 = d["vol1"]
    L.append(f"| **Vol I** | ✱{v1['chapters'][0]}–✱{v1['chapters'][1]} | **{n(v1['proved'])} of "
             f"{n(v1['assertions'])} ({v1['proved_pct']}%)** |")
    L.append("")
    v2, v3 = d["vol2"], d["vol3"]
    if v2["stated"] == 0 and v3["stated"] == 0:
        L.append("Vols II and III are not started.")
    else:
        L.append(f"Vol II: {v2['stated']} stated, {v2['proved']} proved; Vol III: {v3['stated']} stated, "
                 f"{v3['proved']} proved.")
    r10 = [i for i in d["restated_primitives"] if i.startswith("*10.")]
    if r10:
        L.append(f"The {WORDS.get(len(r10), str(len(r10)))} ✱10 assertions not counted "
                 f"({', '.join(lbl(i) for i in r10)}) are primitive rules here.")
    for c in d["vol1_by_chapter"]:
        if c["star10_method"] and c["own_method"]:
            page = c["own_method"]["page"].split("/")[-1]
            L.append(f"✱{c['chapter']} is counted by ✱10's method; ✱{c['chapter']} by its own method "
                     f"(`{c['own_method']['dir']}`) is not counted here ([{page}]({page})).")
    return "\n".join(L) + "\n"


# ---------------------------------------------------------------- the checks, counted from files

def checks():
    """What the standing checks cover at LEAN_REF, counted from the files they read and the lists they are
    compared with. tests/test_progress_record.py ties each count to the check's own output for the working
    tree, so that a count defined here cannot drift from what the check does."""
    expected = {}
    for line in LG("tests/expected_axiom_users.txt").splitlines():
        line = line.split("#")[0].split()
        if line:
            expected[line[0]] = line[1:]
    printed = re.findall(r"^#print axioms (\S+)", LG("AxiomCheck.lean"), re.M)
    with_axiom = [x for x in printed if x in expected]
    number = lambda f: int(re.fullmatch(r"data/star(\d+)_ledger\.json", f).group(1))
    ledgers = sorted((f for f in git("ls-tree", "-r", "--name-only", LEAN_REF, "data/").split()
                      if re.fullmatch(r"data/star(\d+)_ledger\.json", f) and number(f) >= 11), key=number)
    per_ledger = {f: len(json.loads(LG(f))) for f in ledgers}
    # the chapters of the first and the last of those ledgers, for the check's label
    first, last = number(ledgers[0]), number(ledgers[-1])
    chapters = f"✱{first}–✱{last}" if first != last else f"✱{first}"
    # the ✱9 ledger (✱9 by its own method): LedgerCheck checks every row except those it reports as not
    # stated (method "not stated") and as open (method "open")
    star9 = OWN_METHOD[9]["ledger"]
    led9 = json.loads(LG(star9))
    skipped = {k: sum(r.get("method") == k for r in led9) for k in ("not stated", "open")}
    return [
        {"id": "axiomcheck", "file": "AxiomCheck.lean", "what": "theorems and models whose axioms it prints",
         "total": len(printed), "count": len(printed) - len(with_axiom), "count_means": "use no axiom",
         "with_axiom": sorted(with_axiom),
         "source": "the #print axioms lines of AxiomCheck.lean; tests/expected_axiom_users.txt"},
        {"id": "allaxioms", "file": "AllAxioms.lean", "what": "axiom users outside the separately counted declarations in the structure files",
         "count": len(expected), "count_means": "declarations, each listed with its axioms in "
         "tests/expected_axiom_users.txt",
         "source": "tests/expected_axiom_users.txt, which tests/test_axiom_users.py compares with AllAxioms.lean"},
        {"id": "ledgercheck", "file": "Checks/LedgerCheck.lean",
         "what": f"rows of the {chapters} ledgers checked against their proofs",
         "count": sum(per_ledger.values()),
         "count_means": f"rows, every row of the {len(ledgers)} files {ledgers[0]} to {ledgers[-1]}",
         "rows_by_ledger": per_ledger, "source": "the rows of data/star<N>_ledger.json for N from 11"},
        {"id": "ledgercheck9", "file": "Checks/LedgerCheck.lean",
         "what": "rows of the ✱9 ledger (✱9 by its own method) checked against their proofs",
         "total": len(led9), "count": len(led9) - sum(skipped.values()), "not_stated": skipped["not stated"],
         "open": skipped["open"],
         "count_means": f"rows checked, every row of {star9} but the {skipped['not stated']} not stated (on "
                        "types and significance)" + (f" and the {skipped['open']} open" if skipped["open"] else ""),
         "source": f"the rows of {star9}, by their method"},
    ]


# ---------------------------------------------------------------- the record and its history

RECORD = os.path.join(R, "data", "progress.json")
HISTORY = os.path.join(R, "data", "progress_history.json")
PROGRESS_MD = os.path.join(R, "docs", "PROGRESS.md")
CHANGELOG = os.path.join(R, "CHANGELOG.md")
# A release heading, with the up to three spaces of indentation that a Markdown heading may have.
RELEASE = re.compile(r"^ {0,3}## (?:(\d+\.\d+\.\d+) — )?(\d{4}-\d{2}-\d{2})[ \t]*$", re.M)
# A second-level heading that names a date or a version (indented as RELEASE allows): a release heading, if
# it is in RELEASE's form.
RELEASE_LIKE = re.compile(r"^ {0,3}##[ \t]+.*(?:\d{4}-\d{2}-\d{2}|\d+\.\d+\.\d+)", re.M)
# A release as its heading names it, without the "## " (the keys of the history's "renamed" table).
RELEASE_NAME = re.compile(r"(?:(\d+\.\d+\.\d+) — )?(\d{4}-\d{2}-\d{2})")


def releases(text):
    """The dated releases of a CHANGELOG.md, newest first: (version or None, date)."""
    out = [(v or None, day) for v, day in RELEASE.findall(text)]
    if len(set(out)) != len(out):
        raise SystemExit(f"progress.py: CHANGELOG.md repeats a release heading: {out}")
    return out


def has_unreleased(text):
    """Whether a CHANGELOG.md has an entry under "## Unreleased", above its newest release: work for the next one."""
    m = re.search(r"^## Unreleased[^\n]*\n(.*?)(?=^ {0,3}## |\Z)", text, re.M | re.S)
    return bool(m and m[1].strip())


def release_name(rel):
    """A release as its heading names it: "X.Y.Z — YYYY-MM-DD", or the date alone."""
    return f"{rel[0]} — {rel[1]}" if rel[0] else rel[1]


def unrecognised_headings(text):
    """The second-level headings of a CHANGELOG.md (indented by at most three spaces) that name a date or a
    version but are not release headings in the form RELEASE reads ("## YYYY-MM-DD", "## X.Y.Z — YYYY-MM-DD",
    with an em dash): such a heading would otherwise be left out of the releases without a word."""
    return [text[m.start():].split("\n", 1)[0] for m in RELEASE_LIKE.finditer(text)
            if not RELEASE.match(text, m.start())]


def star9_own_method():
    """✱9 by its own method at LEAN_REF, which the tables do not count: its numbered propositions, from the
    ledger, and how many each reading derives along PM's lines and which it does not, and how many it
    derives without an exchange rule by any route, read from the summary table of docs/STAR9_READINGS.md (written by scripts/star9_readings.py from Checks/Star9Readings.lean,
    its counts pinned by tests/test_star9_readings.py), with how many of those derived PM gives a printed
    demonstration for and how many only a hint (the ledger's `pm_text`). None where the commit has no
    ledger. A summary table older than the row of what each reading derives by any route (one with the
    row "not derived", before the separate derivation of ✱9·31) gives that row from its row of results
    whose proofs use the rule: those derived along PM's lines, less the numbered ✱9 propositions there."""
    o = OWN_METHOD[9]
    if o["ledger"] not in git("ls-tree", "-r", "--name-only", LEAN_REF, "data/").split():
        return None
    led9 = [r for r in json.loads(LG(o["ledger"])) if r["id"].startswith("*9.") and r["category"] == "assertion"]
    numbered = [r["id"] for r in led9]
    # what PM prints for each: a demonstration ("dem") or only a hint ("hint"), the ledger's `pm_text`
    printed = {r["id"]: r.get("pm_text") for r in led9}
    tables, cur = [], []   # the page's tables, each a list of rows of cells
    for line in LG(o["page"]).splitlines() + [""]:
        if line.startswith("|"):
            cur.append([c.strip() for c in line.strip().strip("|").split("|")])
        elif cur:
            tables.append(cur)
            cur = []
    summary = [t for t in tables if any(r[0].startswith("numbered ✱9 propositions") for r in t)]
    pick = lambda prefix: [r[1:] for r in summary[0] if r[0].startswith(prefix)] if len(summary) == 1 else []
    heads, derived, not_derived = pick(""), pick("numbered ✱9 propositions"), pick("not derived")
    # the numbered propositions derived without an exchange rule, by any route (PM's lines or another)
    any_route = [r[1:] for r in summary[0] if "derived without an exchange rule, by any route" in r[0]] \
        if len(summary) == 1 else []
    # a table older than that row: those derived less the numbered propositions whose proofs use the rule
    if not any_route and len(derived) == 1 and any(row[0] == "not derived" for row in summary[0]):
        uses = pick("results whose proofs use the rule")
        if len(uses) == 1:
            free_counts = []
            for count, cell in zip(derived[0], uses[0], strict=True):
                proved, total = map(int, count.split(" of "))
                rule_users = set(re.findall(r"✱9·\d+", cell.partition(";")[0]))
                free_counts.append(f"{proved - len(rule_users)} of {total}")
            any_route = [free_counts]
    if not (heads and len(derived) == 1 and len(not_derived) == 1 and len(any_route) == 1):
        raise SystemExit(f"progress.py: {o['page']} has no one summary table with the rows 'numbered ✱9 "
                         "propositions', 'not derived' and '… derived without an exchange rule, by any route'")
    readings = []
    for head, got, missing, free in zip(heads[0], derived[0], not_derived[0], any_route[0]):
        m = re.fullmatch(r"(\d+) of (\d+)", got)
        f = re.fullmatch(r"(\d+) of (\d+)", free)
        ids = [] if missing == "none" else [x.replace("✱", "*").replace("·", ".") for x in missing.split(", ")]
        if not m or int(m.group(2)) != len(numbered) or int(m.group(1)) != len(numbered) - len(ids):
            raise SystemExit(f"progress.py: {o['page']}: reading {head!r} derives {got!r}, not derived {missing!r}, "
                             f"but the ledger has {len(numbered)} numbered ✱9 propositions")
        if not f or int(f.group(2)) != len(numbered):
            raise SystemExit(f"progress.py: {o['page']}: reading {head!r} derives {free!r} without an exchange "
                             f"rule, but the ledger has {len(numbered)} numbered ✱9 propositions")
        letter, name = head.split(", ", 1)
        got_ids = [i for i in numbered if i not in ids]
        by_print = {k: sum(printed[i] == k for i in got_ids) for k in ("dem", "hint")}
        if sum(by_print.values()) != len(got_ids):
            raise SystemExit(f"progress.py: {o['ledger']}: a numbered ✱9 proposition derived under reading "
                             f"{letter} has a pm_text that is neither 'dem' nor 'hint'")
        readings.append({"reading": letter, "name": name, "derived": int(m.group(1)), "not_derived": ids,
                         "derived_dem": by_print["dem"], "derived_hint": by_print["hint"],
                         "derived_without_rule": int(f.group(1)), "as_printed": name == "as printed"})
    if [r["as_printed"] for r in readings].count(True) != 1:
        raise SystemExit(f"progress.py: {o['page']}: expected one reading 'as printed', got {heads[0]}")
    by_number = sorted(numbered, key=lambda i: float(i[1:]))
    return {**o, "numbered": len(numbered), "first": by_number[0], "last": by_number[-1], "readings": readings}


def record(d):
    """data/progress.json: everything the tables and charts show, for one commit."""
    out = {"meta": {"what": "Progress of the formalization at one commit, measured by scripts/progress.py from "
                            "the files committed there (docs/PROGRESS.md). Every number is computed; none is "
                            "entered by hand.",
                    "commit": d["commit"],
                    "commit_date": git("log", "-1", "--format=%cd", UTC_DAY, d["commit"]).strip(),
                    "measured_by": f"scripts/progress.py {VERSION}",
                    "totals_from": ["data/vol1_items.json", "data/vol2_labels.json"]}}
    for k, v in d.items():
        if k not in ("lean_ref", "lean_commit", "commit"):
            out[k] = v
    out["checks"] = checks()
    out["star9_own_method"] = star9_own_method()
    return out


def measure(ref, lists=None):
    """The Vol I counts at a commit, out of the item lists `lists` (for the history, those of the commit the
    record measures), or the reason they cannot be measured there: a file, or a field of a record, that the
    measurement reads and the commit lacks (`Absent`). Any other error, a failed git command included, is not
    a fact about the commit's files: it stops the run."""
    global LEAN_REF
    saved = LEAN_REF
    LEAN_REF = ref
    try:
        d = compute(lists)
    except Absent as e:
        return {"measured": False, "reason": str(e)}
    finally:
        LEAN_REF = saved
    keep = ("assertions", "stated", "proved", "followed")
    return {"measured": True, "vol1": {k: d["vol1"][k] for k in keep},
            "by_range": {name: {k: c[k] for k in keep} for name, c in d["vol1_by_range"].items()}}


# How the history chooses the commit of a release; data/progress_history.json states them, and docs/HISTORY.md
# shows them with the table.
RULES = {
    "newest entry": "a daily snapshot: the last commit of the first-parent line whose CHANGELOG.md has this "
                    "release as its newest entry and whose commit date, as git records it, in UTC, is on or "
                    "before the release's date, so that no work committed after the release's day is counted "
                    "for it when it is chosen. It is chosen when the release is first measured, then stored in "
                    "data/progress_history.json and kept, also if the release's heading is later corrected to "
                    "a date before that commit's; only the newest release's commit moves, at each "
                    "update, to the last such commit that descends from it, until a newer release heading, "
                    "or an entry under \"Unreleased\", appears. If no commit qualifies, the release is not measurable",
    "commit date": "for a release older than the first commit with a CHANGELOG.md, which no commit has as its "
                   "newest entry: the last commit of the first-parent line whose commit date, as git records "
                   "it, in UTC, is on or before the release's date, stored and kept in the same way",
}
HISTORY_FILE = "data/progress_history.json"


class HistoryError(Exception):
    """The history cannot be continued from git and the stored history alone: a stored commit that is no longer
    an ancestor of the commit measured (a history rewrite), or a release heading stored that CHANGELOG.md no
    longer has and that the "renamed" table does not account for. The message says what the maintainer must
    do; --update stops with it, --check reports it."""


def changelog_at(c):
    """CHANGELOG.md at commit c, or None if the commit has none; any other failure of git stops the run."""
    if "CHANGELOG.md" not in git("ls-tree", "--name-only", c, "--", "CHANGELOG.md").splitlines():
        return None
    return git("show", f"{c}:CHANGELOG.md")


def short(ref):
    return git("rev-parse", f"{ref}^{{commit}}").strip()[:7]


def is_commit(c):
    """Whether `c` is the full hash of a commit the repository has."""
    if not (isinstance(c, str) and re.fullmatch(r"[0-9a-f]{40}", c)):
        return False
    return subprocess.run(["git", "-C", LEAN_GIT, "cat-file", "-e", f"{c}^{{commit}}"], capture_output=True,
                          env=GIT_ENV).returncode == 0


def ancestor(a, b):
    """Whether commit `a` is `b` or an ancestor of it, by any parent (merge commits included); any failure of
    git other than its answer "no" stops the run."""
    r = subprocess.run(["git", "-C", LEAN_GIT, "merge-base", "--is-ancestor", a, b], capture_output=True,
                       text=True, env=GIT_ENV)
    if r.returncode not in (0, 1):
        raise subprocess.CalledProcessError(r.returncode, r.args, r.stdout, r.stderr)
    return r.returncode == 0


def stored_history(ref):
    """data/progress_history.json as committed at `ref`: its points, oldest first, as ((version, date), point),
    and its "renamed" table; None where `ref` has no such file. Read from the commit, like the item lists, so
    that --update and --check continue the same stored history."""
    if HISTORY_FILE not in git("ls-tree", "--name-only", ref, "--", HISTORY_FILE).splitlines():
        return None
    try:
        h = json.loads(git("show", f"{ref}:{HISTORY_FILE}"))
        points = [((p["version"], p["date"]), p) for p in h["points"]]
        renamed = h.get("renamed", {})
        if not isinstance(renamed, dict):
            raise TypeError('its "renamed" is not an object')
    except (ValueError, KeyError, TypeError, AttributeError) as e:
        raise HistoryError(f"{HISTORY_FILE} as committed at {short(ref)} cannot be read: {e}") from None
    return points, renamed


def follow(name, renamed, names):
    """Where the release heading named `name` (release_name's form) stands among the headings `names`:
    ("release", its name there) if it is one of them or the "renamed" table takes it to one (following a
    chain of corrections), ("removed", None) if the table says it was removed, ("unaccounted", None)
    otherwise."""
    seen = set()
    while name not in names:
        if name in seen or name not in renamed:
            return "unaccounted", None
        seen.add(name)
        name = renamed[name]
        if name is None:
            return "removed", None
    return "release", name


# What to do when one heading would name two releases: the history's "renamed" table maps headings to
# headings, so it cannot say that a heading named one release before a correction and another after it.
REUSED = ("if another release now has that heading (a heading given to a different release in the same "
          "correction), make the two corrections in two separate commits instead (docs/MAINTAINING.md)")


def carry_over(stored, renamed, now, ref):
    """The stored points under the release headings of `now` ({name now: stored point}), and the "renamed"
    table as stored: a stored heading that `now` has keeps its point, and one that `now` no longer has goes
    where the table takes it (its heading now, or nowhere if the table marks the release removed). Nothing is
    inferred from the headings' places. HistoryError for a stored heading that the table does not account for,
    for a table that names a heading wrongly or takes one that `now` still has, and for two releases that come
    to one heading."""
    names = [release_name(r) for r in now]
    renamed = dict(renamed)
    for old, new in renamed.items():
        for x in (old, new):
            if x is not None and not (isinstance(x, str) and RELEASE_NAME.fullmatch(x)):
                raise HistoryError(f'{HISTORY_FILE}\'s "renamed" table has {x!r}, which is not a release '
                                   'heading without its "## " ("X.Y.Z — YYYY-MM-DD" or "YYYY-MM-DD") or null')
        if old in names:
            raise HistoryError(f'{HISTORY_FILE}\'s "renamed" table takes {old!r} to {new!r}, but CHANGELOG.md '
                               f"at {short(ref)} still has the heading {old!r}: if it is still that release's "
                               "heading, remove the entry, commit, and run python3 scripts/progress.py --update "
                               f"again; {REUSED}")
    kept, vanished = {}, []
    for key, p in stored:
        name = release_name(key)
        status, target = follow(name, renamed, names)
        if status == "removed":
            continue
        if status == "unaccounted":
            vanished.append(name)
            continue
        if target in kept:
            raise HistoryError(f"two releases of the history stored at {short(ref)} come to the heading "
                               f"{target!r}: correct {HISTORY_FILE}'s \"renamed\" table, commit, and run "
                               f"python3 scripts/progress.py --update again; {REUSED}")
        kept[target] = p
    if vanished:
        listed = ", ".join(repr(v) for v in vanished)
        raise HistoryError(f"the release heading{'s' if len(vanished) > 1 else ''} {listed} of the history "
                           f"stored at {short(ref)} {'are' if len(vanished) > 1 else 'is'} no longer in "
                           f"CHANGELOG.md: say what became of each in {HISTORY_FILE}'s \"renamed\" table, its "
                           "heading now or null if the release was removed (for example \"renamed\": "
                           f"{{\"{vanished[0]}\": \"<its heading now>\"}}), commit that, and run python3 "
                           "scripts/progress.py --update again; no heading is matched by its place")
    for name, p in kept.items():
        c = p.get("commit")
        if c is None:
            continue
        if not (is_commit(c) and ancestor(c, ref)):
            raise HistoryError(f"the release {name} is stored as measured at {str(c)[:7]}, which is not "
                               f"{short(ref)} or an ancestor of it (the history was rewritten?): if that is meant, "
                               f"set the release's \"commit\" to null in {HISTORY_FILE}, commit that, and run "
                               "python3 scripts/progress.py --update again, which chooses its commit from git "
                               "again")
        if p.get("rule") not in RULES:
            raise HistoryError(f"the release {name} is stored with the rule {p.get('rule')!r}, which is not one of "
                               f"{sorted(RULES)}")
    return kept, renamed


def history(ref, lists=None):
    """data/progress_history.json for the releases in ref's CHANGELOG.md (RULES), each point measured out of the
    item lists `lists` (the record commit's): the commits stored in the history committed at `ref` are kept
    (carry_over), the newest release's moving to the last commit that qualifies and descends from it; a
    release with no stored commit is given one from git."""
    line = [x.split("\t") for x in git("log", "--first-parent", "--reverse", "--format=%H\t%cd",
                                         UTC_DAY, ref).splitlines()]
    changelog = git("show", f"{ref}:CHANGELOG.md")
    now, next_begun = releases(changelog), has_unreleased(changelog)
    names = [release_name(r) for r in now]
    prev = stored_history(ref)
    kept, renamed = carry_over(*prev, now, ref) if prev is not None else ({}, {})
    # heads: place on the line -> the release (its name now) of the newest heading of its CHANGELOG.md
    heads, first_changelog = {}, None
    for k, (c, _) in enumerate(line):
        text = changelog_at(c)
        if text is None:
            continue
        if first_changelog is None:
            first_changelog = k
        rel = releases(text)
        if rel:
            status, target = follow(release_name(rel[0]), renamed, names)
            if status == "release":
                heads[k] = target
    points = []
    for version, day in reversed(now):
        name = release_name((version, day))
        pt = {"date": day, "version": version}
        made = [k for k, r in heads.items() if r == name]
        in_time = [k for k in made if line[k][1] <= day]
        stored = kept.get(name, {}).get("commit")
        reason = None
        if stored:
            commit, rule = stored, kept[name]["rule"]
            if (version, day) == now[0] and in_time and not next_begun:
                last = line[max(in_time)][0]
                if last != commit and ancestor(commit, last):
                    commit, rule = last, "newest entry"
        elif in_time:
            commit, rule = line[max(in_time)][0], "newest entry"
        elif not made and first_changelog is not None and day < line[first_changelog][1]:
            before = [k for k in range(first_changelog) if line[k][1] <= day]
            commit, rule = (line[before[-1]][0] if before else None), "commit date"
            reason = "no commit of the first-parent line is dated on or before the release's date"
        else:
            commit, rule = None, "newest entry"
            reason = ("every commit of the first-parent line whose CHANGELOG.md has this release as its newest "
                      "entry is dated after the release's date" if made else
                      "no commit of the first-parent line has this release as the newest entry of its "
                      "CHANGELOG.md")
        pt["rule"] = rule
        if commit is None:
            pt.update({"commit": None, "commit_date": None, "measured": False, "reason": reason})
        else:
            pt.update({"commit": commit, "commit_date": git("log", "-1", "--format=%cd", UTC_DAY, commit).strip()})
            pt.update(measure(commit, lists))
        points.append(pt)
    return {"meta": {"what": "Vol I's progress at each dated release of CHANGELOG.md, measured from git by "
                             "scripts/progress.py at a commit stored here and kept (docs/HISTORY.md). No number "
                             "is entered by hand.",
                     "through_commit": git("rev-parse", f"{ref}^{{commit}}").strip(),
                     "measured_by": f"scripts/progress.py {VERSION}, with the totals of data/vol1_items.json at "
                                    "the commit the history runs through",
                     "rules": RULES,
                     "renamed": "release headings corrected after they were stored: the heading as stored, and "
                                "its heading now (null: the release was removed), entered by the maintainer. "
                                "scripts/progress.py infers none: a heading stored that CHANGELOG.md no longer "
                                "has stops it until it is stated here"},
            "renamed": renamed,
            "points": points}


def dumps(obj):
    return json.dumps(obj, ensure_ascii=False, indent=1) + "\n"


# ---------------------------------------------------------------- the regions of docs/PROGRESS.md

REGION = ("<!-- progress:start -->\n", "<!-- progress:end -->")
REGION_UNITS = ("<!-- progress-units:start -->\n", "<!-- progress-units:end -->")
REGION_PARTS = ("<!-- progress-parts:start -->\n", "<!-- progress-parts:end -->")


def region(t, r):
    """The text between the markers r = (start, end) of docs/PROGRESS.md."""
    a, b = r
    assert t.count(a) == 1 and t.count(b) == 1, f"markers missing: {a.strip()}"
    return t.split(a)[1].split(b)[0]


def replace_region(t, r, body):
    region(t, r)
    a, b = r
    return t.split(a)[0] + a + body + b + t.split(b)[1]


def progress_md(t, d, ids):
    """docs/PROGRESS.md's text `t` with its generated regions for the measurement `d`, made out of the item
    list `ids`."""
    for r, body in ((REGION, markdown(d)), (REGION_UNITS, markdown_units(d)),
                    (REGION_PARTS, markdown_parts(d, ids))):
        t = replace_region(t, r, body)
    return t


# The files the record is measured from, as git pathspecs: the Lean files compute() parses, the ledgers, the
# files checks() counts from, the page star9_own_method() reads, and the item lists (all read from the
# commit). check() fails if any of them changed between the record's commit and HEAD, and also if the
# measurement read a file (LG) that these do not cover. CHANGELOG.md is not among them: the history is
# measured through the record's commit by design, and a release added, removed or reordered after it fails
# check() on its own.
INPUTS = [":(glob)PM/**/*.lean", ":(glob)data/*_ledger.json", "AxiomCheck.lean", "tests/expected_axiom_users.txt",
          "docs/STAR9_READINGS.md", "data/vol1_items.json", "data/vol2_labels.json"]


def changed_inputs(commit):
    """The input files (INPUTS) that differ between `commit` and HEAD."""
    return git("diff", "--name-only", commit, "HEAD", "--", *INPUTS).split()


def uncovered_reads(commit):
    """The files the measurement read with LG that INPUTS does not cover: a fault of this script."""
    empty = git("hash-object", "-t", "tree", "/dev/null").strip()
    covered = set(git("diff", "--name-only", empty, commit, "--", *INPUTS).split())
    return sorted(READ - covered)


def committed_measurements():
    """(commit, (version, date)) for each release measured in a committed version of data/progress_history.json
    reachable from HEAD. Every commit reachable from HEAD that changed the file is read (--full-history:
    without it, git leaves out a side branch's commits where a merge kept the other parent's file)."""
    out = []
    for c in git("log", "--full-history", "--format=%H", "HEAD", "--", HISTORY_FILE).split():
        if HISTORY_FILE not in git("ls-tree", "--name-only", c, "--", HISTORY_FILE).splitlines():
            continue   # a commit that deleted the file
        for p in json.loads(git("show", f"{c}:{HISTORY_FILE}"))["points"]:
            if p["measured"]:
                out.append((c, (p["version"], p["date"])))
    return out


def lost_measurements(points, renamed=None):
    """The releases measured in a committed version of data/progress_history.json reachable from HEAD that
    are still releases of `points`, under the same heading or the one the "renamed" table `renamed` takes it
    to, and that `points` does not measure: the set of measured releases may grow, never shrink. Keys are the
    releases of `points`; values, the first such commit found."""
    names = {release_name((p["version"], p["date"])): (p["version"], p["date"]) for p in points}
    now = {(p["version"], p["date"]) for p in points if p["measured"]}
    lost = {}
    for c, key in committed_measurements():
        status, target = follow(release_name(key), renamed or {}, names)
        if status == "release" and names[target] not in now:
            lost.setdefault(names[target], c)
    return lost


def unaccounted_releases(points, renamed=None):
    """The releases measured in a committed version of data/progress_history.json reachable from HEAD that are
    not releases of `points` and that the "renamed" table `renamed` neither takes to one of them nor marks as
    removed: a measurement that went with its heading, unstated. Keys are those releases; values, the first
    such commit found."""
    names = {release_name((p["version"], p["date"])) for p in points}
    gone = {}
    for c, key in committed_measurements():
        if follow(release_name(key), renamed or {}, names)[0] == "unaccounted":
            gone.setdefault(key, c)
    return gone


def changelog_problems(commit):
    """CHANGELOG.md, as the working tree has it, against the releases of the history through `commit` (those
    of its CHANGELOG.md), in both directions and in order; and every heading that looks like a release read
    as one."""
    problems = []
    changelog = open(CHANGELOG, encoding="utf-8").read()
    for line in unrecognised_headings(changelog):
        problems.append(f"CHANGELOG.md has the heading {line!r}, which names a date or a version but is not a "
                        "release heading of the form '## YYYY-MM-DD' or '## X.Y.Z — YYYY-MM-DD' (with an em "
                        "dash), so it is not read as a release: correct it")
    have, now = releases(git("show", f"{commit}:CHANGELOG.md")), releases(changelog)
    for rel in now:
        if rel not in have:
            problems.append(f"CHANGELOG.md has the release {release_name(rel)}, which the history through "
                            f"{commit[:7]} does not: commit it, then run python3 scripts/progress.py --update")
    for rel in have:
        if rel not in now:
            problems.append(f"the history through {commit[:7]} has the release {release_name(rel)}, which "
                            "CHANGELOG.md no longer has: commit the change, then run python3 scripts/progress.py "
                            "--update")
    if [r for r in now if r in have] != [r for r in have if r in now]:
        problems.append(f"CHANGELOG.md gives its releases in another order than the history through "
                        f"{commit[:7]}: commit the change, then run python3 scripts/progress.py --update")
    return problems


def check():
    """Every file this script writes is what git gives at the commit the record names; returns the problems."""
    global LEAN_REF
    problems = []
    try:
        rec = json.load(open(RECORD, encoding="utf-8"))
        commit = rec["meta"]["commit"]
    except (OSError, ValueError, KeyError) as e:
        return [f"data/progress.json cannot be read: {e}"]
    if subprocess.run(["git", "-C", LEAN_GIT, "merge-base", "--is-ancestor", commit, "HEAD"],
                      capture_output=True).returncode:
        return [f"data/progress.json measures {commit[:7]}, which is not HEAD or an ancestor of HEAD: run "
                "python3 scripts/progress.py --update"]
    changed = changed_inputs(commit)
    if changed:
        # nothing else is compared: the record is of an earlier state of its inputs
        return [f"data/progress.json measures {commit[:7]}, but files it is measured from changed after it: "
                f"{', '.join(changed)}; run python3 scripts/progress.py --update and commit the result"]
    LEAN_REF = commit
    READ.clear()
    lists = item_lists()
    d = compute(lists)
    if dumps(record(d)) != open(RECORD, encoding="utf-8").read():
        problems.append(f"data/progress.json differs from what progress.py measures at {commit[:7]}")
    stray = uncovered_reads(commit)
    if stray:
        problems.append(f"progress.py read {', '.join(stray)}, which its INPUTS do not cover: add them to INPUTS")
    try:
        on_disk = open(HISTORY, encoding="utf-8").read()
    except OSError:
        on_disk = None
    try:
        regenerated = history(commit, lists)
    except HistoryError as e:
        problems.append(f"data/progress_history.json cannot be continued through {commit[:7]}: {e}")
        regenerated = None
    if regenerated is not None and dumps(regenerated) != on_disk:
        problems.append(f"data/progress_history.json differs from what git gives through {commit[:7]}")
    try:
        disk = json.loads(on_disk) if on_disk else {"points": []}
        renamed = disk.get("renamed", {})
        lost = lost_measurements(disk["points"], renamed)
        gone = unaccounted_releases(disk["points"], renamed)
    except (ValueError, KeyError, TypeError, AttributeError) as e:
        problems.append(f"data/progress_history.json cannot be read: {e}")
        lost, gone = {}, {}
    for (version, day), c in sorted(lost.items(), key=lambda x: x[0][1]):
        problems.append(f"data/progress_history.json no longer measures the release "
                        f"{release_name((version, day))}, "
                        f"which it measured at {c[:7]}: a measurement that worked must keep working")
    for (version, day), c in sorted(gone.items(), key=lambda x: x[0][1]):
        problems.append(f"data/progress_history.json no longer has the release {release_name((version, day))}, "
                        f"which it measured at {c[:7]}, and its \"renamed\" table does not say what became of it: "
                        "give its heading now there, or null if the release was removed")
    t = open(PROGRESS_MD, encoding="utf-8").read()
    if progress_md(t, d, lists[0]) != t:
        problems.append(f"a generated region of docs/PROGRESS.md differs from progress.py's at {commit[:7]}")
    # CHANGELOG.md's dated releases, in order, must be those the history was measured for, in both
    # directions; and no heading that looks like a release may be left out of them unread
    problems += changelog_problems(commit)
    return problems


if __name__ == "__main__":
    logging.basicConfig(level=logging.INFO, stream=sys.stderr, datefmt="%Y-%m-%dT%H:%M:%S%z",
                        format="%(asctime)s %(levelname)s progress.py: %(message)s")
    log = logging.getLogger("progress")
    import argparse
    ap = argparse.ArgumentParser(description="Progress of the formalization (docs/PROGRESS.md, docs/HISTORY.md).")
    ap.add_argument("--ref", metavar="REV", help="the commit to measure (default HEAD)")
    ap.add_argument("--update", action="store_true", help="write the record, its history and docs/PROGRESS.md")
    ap.add_argument("--check", action="store_true", help="write nothing; exit 1 on any difference")
    ap.add_argument("--vol2-html", metavar="PATH", help="rewrite data/vol2_labels.json from this HTML, and stop")
    ap.add_argument("--version", action="version", version=f"progress.py {VERSION} (released {RELEASED})")
    opts = ap.parse_args()
    if opts.check and (opts.update or opts.ref or opts.vol2_html):
        ap.error("--check takes no other option: it measures the commit data/progress.json names")
    if opts.vol2_html and (opts.update or opts.ref):
        ap.error("--vol2-html takes no other option: the record reads data/vol2_labels.json from the commit, so "
                 "commit the rewritten file, then run --update")
    if opts.check:
        problems = check()
        for problem in problems:
            log.error(problem)
        if problems:
            sys.exit(1)
        log.info("data/progress.json, data/progress_history.json and docs/PROGRESS.md match what git gives")
        sys.exit(0)
    if opts.vol2_html:
        write_vol2_labels(vol2_labels_from_html(opts.vol2_html))
        log.info(f"wrote {VOL2_LABELS}; commit it, then run python3 scripts/progress.py --update")
        sys.exit(0)
    if opts.ref:
        LEAN_REF = opts.ref
    try:
        lists = item_lists()
        d = compute(lists)
    except Absent as e:
        log.error(f"{LEAN_REF} cannot be measured: {e}")
        sys.exit(2)
    md, mu = markdown(d), markdown_units(d)
    if opts.update:
        bad = unrecognised_headings(git("show", f"{LEAN_REF}:CHANGELOG.md"))
        if bad:
            log.error(f"CHANGELOG.md at {LEAN_REF} has headings that name a date or a version but are not release "
                      f"headings of the form '## YYYY-MM-DD' or '## X.Y.Z — YYYY-MM-DD': {bad}; correct them")
            sys.exit(2)
        # the history first: if it cannot be continued, nothing is written
        try:
            h = history(LEAN_REF, lists)
        except HistoryError as e:
            log.error(f"the history cannot be continued at {LEAN_REF}: {e}")
            sys.exit(2)
        # the history reads its stored commits and its "renamed" table from the commit measured; an entry of the
        # table that is only in the working tree would be overwritten unread
        try:
            unread = {k: v for k, v in json.load(open(HISTORY, encoding="utf-8")).get("renamed", {}).items()
                      if k not in h["renamed"] or h["renamed"][k] != v}
        except (OSError, ValueError, AttributeError):
            unread = {}
        if unread:
            log.error(f"data/progress_history.json has \"renamed\" entries that are not committed at {LEAN_REF}: "
                      f"{unread}; commit them, then run python3 scripts/progress.py --update again")
            sys.exit(2)
        # every text before any file is opened for writing, which truncates it: an error in computing one
        # (a page that the record cannot read at the commit measured) leaves the three files as they were
        record_text = dumps(record(d))
        t = open(PROGRESS_MD, encoding="utf-8").read()
        progress_text = progress_md(t, d, lists[0])
        history_text = dumps(h)
        open(PROGRESS_MD, "w", encoding="utf-8").write(progress_text)
        open(RECORD, "w", encoding="utf-8").write(record_text)
        open(HISTORY, "w", encoding="utf-8").write(history_text)
        measured = sum(p["measured"] for p in h["points"])
        log.info(f"wrote data/progress.json, data/progress_history.json ({measured} of {len(h['points'])} "
                 f"releases measured) and docs/PROGRESS.md, at {d['lean_commit']}")
    print(mu)
    print(md)

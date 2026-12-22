#!/usr/bin/env python3
"""Render the progress charts in docs/charts/ and the generated regions that show them, from data/.

Reads data/progress.json and data/progress_history.json (written by scripts/progress.py from git) and
data/roadmap.json (the roadmap, by hand). Every region it writes is delimited by a pair of fixed markers:

    <!-- generated:NAME:start -->
    ...anything here is replaced...
    <!-- generated:NAME:end -->

`render.py` with no arguments rewrites every such region of README.md, docs/PROGRESS.md and
docs/HISTORY.md, and draws every chart of docs/charts/ twice, NAME-light.svg and NAME-dark.svg, shown
through a <picture> element. `render.py --check` renders to memory and exits 1, printing what differs,
if any file on disk is not what the data gives; tests/run_all.sh runs it, so a hand edit inside a
generated region, or a data file nobody re-rendered, fails the build instead of going unnoticed.

Prose outside the markers is hand-written and never touched. README.md's region `roadmap` is written by
scripts/roadmap_chart.py; this script leaves it alone, and fails on any other name it does not know.
Markers are matched as fixed strings, so a line either is a marker or is not, and a malformed one stops
the run instead of silently not matching. Standard library only.

Usage: python3 scripts/render.py [--check] [--version]
Exit codes: 0 rendered, or no difference (--check) · 1 a difference (--check) · 2 a usage, data or
marker error: nothing was written.
"""

from __future__ import annotations

import argparse
import difflib
import json
import logging
import sys
from html import escape
from pathlib import Path

import charts

VERSION = "1.4.0"
RELEASED = "2026-12-04"

REPO = Path(__file__).resolve().parent.parent
DATA = REPO / "data"
CHARTS_DIR = REPO / "docs" / "charts"

START_PREFIX = "<!-- generated:"
START_SUFFIX = ":start -->"
END_SUFFIX = ":end -->"

# Regions of these files that another script writes, and which script.
FOREIGN = {"README.md": {"roadmap": "scripts/roadmap_chart.py"}}

log = logging.getLogger("render")


class DataError(Exception):
    """A data or marker problem that must stop the run."""


def load(name: str) -> dict:
    path = DATA / f"{name}.json"
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise DataError(f"missing data file: {path}") from exc
    except json.JSONDecodeError as exc:
        raise DataError(f"{path}: invalid JSON: {exc}") from exc


def inputs() -> tuple[dict, dict, dict]:
    return load("progress"), load("progress_history"), load("roadmap")


def num(n: int) -> str:
    return f"{n:,}"


def cell(value: object) -> str:
    text = " ".join(str(value).split()) if value is not None else ""
    return text.replace("|", "\\|") if text else "—"


def table(headers: list[str], rows: list[list[object]]) -> list[str]:
    out = ["| " + " | ".join(headers) + " |", "|" + "|".join("---" for _ in headers) + "|"]
    for row in rows:
        if len(row) != len(headers):
            raise DataError(f"row has {len(row)} cells, want {len(headers)}: {row!r}")
        out.append("| " + " | ".join(cell(v) for v in row) + " |")
    return out


def stamp(sources: list[str]) -> list[str]:
    names = ", ".join(f"`data/{s}.json`" for s in sources)
    return ["", f"<sub>Generated from {names} by `scripts/render.py`.</sub>"]


def elsewhere_milestones(roadmap: dict) -> str | None:
    """A sentence on the milestones tracked on another board, linked there, or None."""
    te = roadmap.get("tracked_elsewhere") or {}
    ms = te.get("milestones") or []
    if not ms:
        return None
    links = " and ".join(f"[{e['milestone']['name']}]({te['base']}{e['anchor']})" for e in ms)
    return (f"Tracked elsewhere: {links}, the milestones of "
            + " and ".join(f"[{g['group']['name'].lower()}]({te['base']}{g['anchor']})" for g in te["groups"])
            + f", on the board of {te['board']}.")


def page(path: str, depth: int, anchor: str = "") -> str:
    """A link to a repository file, given by its path from the root, from a file `depth` directories down."""
    target = path[len("docs/"):] if depth == 1 and path.startswith("docs/") else "../" * depth + path
    return f"[{path}]({target}{'#' + anchor if anchor else ''})"


# --------------------------------------------------------------------------
# blocks: each takes the depth of its file and returns its lines
# --------------------------------------------------------------------------


def block_readme_milestones(depth: int) -> list[str]:
    """How many of the roadmap's milestones are met, and which are not yet. README.md changes exactly when
    a milestone is met, set or renamed, or its short description changes."""
    _, _, roadmap = inputs()
    leaves = charts.roadmap_leaves(roadmap)
    ms = roadmap["milestones"]
    met = [m for m in ms if charts.milestone_state(m, leaves) == "done"]
    open_ = [m for m in ms if m not in met]
    out = [f"**{len(met)} of the {len(ms)} milestones** of the roadmap are met."]
    if met:
        out += ["", "Met:", ""] + [f"- **{m['name']}**: {m['short']}" for m in met]
    if open_:
        out += ["", "Not met yet:", ""] + [f"- **{m['name']}**: {m['short']}" for m in open_]
    out += ["", (f"A milestone is met when every task that reaches it is done; what each needs: "
                 f"{page('docs/ROADMAP.md', depth, 'how-the-plan-is-organized')}.")]
    other = elsewhere_milestones(roadmap)
    if other:
        out += ["", other]
    return out + stamp(["roadmap"])


def star9_sentence(progress: dict, depth: int) -> str:
    """The sentence on ✱9 by its own method, which the tables do not count, from the record's
    `star9_own_method` (the ledger's numbered propositions and what PM prints for each, and
    docs/STAR9_READINGS.md's summary table)."""
    o = progress.get("star9_own_method")
    if not o:
        raise DataError("data/progress.json has no star9_own_method: run python3 scripts/progress.py --update")
    n = o["numbered"]
    printed = next(r for r in o["readings"] if r["as_printed"])
    repaired = [r for r in o["readings"] if not r["as_printed"]]
    lbl = charts.lbl
    if "first" not in o or "last" not in o or "derived_dem" not in printed:
        raise DataError("data/progress.json's star9_own_method lacks first, last or derived_dem: run python3 "
                        "scripts/progress.py --update")
    a, got = printed["reading"], printed["derived"]
    # reading A's convention for two quantifiers of the same kind, which ✱9 does not define (R2 in
    # docs/REPAIRS.md): stated, since A is not the definitions as printed alone
    if "derived_without_rule" not in printed:
        raise DataError("data/progress.json's star9_own_method lacks derived_without_rule: run python3 "
                        "scripts/progress.py --update")
    out = (f"**✱9 by its own method** (`{o['dir']}`, not counted in the progress figures): under reading {a}, "
           "which uses the printed definitions and takes the left quantifier first where ✱9 gives no order, "
           f"this repository derives {f'all {n}' if got == n else f'{got} of the {n}'} numbered assertions "
           f"({lbl(o['first'])}–{lbl(o['last'])}) along PM's lines. Of those, {printed['derived_dem']} follow "
           f"printed demonstrations and {printed['derived_hint']} reconstruct hints.")
    missing = [lbl(i) for i in printed["not_derived"]]
    # the reading has no rule, so what it derives by any route beyond PM's lines is by another route
    other = printed["derived_without_rule"] - got
    names_missing = ", ".join(missing[:-1]) + f" and {missing[-1]}" if len(missing) > 1 else "".join(missing)
    if missing and other == len(missing):
        out += (f" {names_missing} {'are' if len(missing) > 1 else 'is'} not derived along PM's lines under {a}; "
                f"{'they are' if len(missing) > 1 else 'it is'} derived there by another route, without an "
                "exchange rule.")
    elif missing and other == 0:
        out += (f" A derivation of {names_missing} under {a} remains open." if len(missing) == 1 else
                f" Derivations of {names_missing} under {a} remain open.")
    elif missing:
        raise DataError(f"data/progress.json: reading {a} derives {other} of {names_missing} by another route; "
                        "the sentence does not say which")
    letters = [r["reading"] for r in repaired]
    names = ", ".join(letters[:-1]) + f" and {letters[-1]}" if len(letters) > 1 else letters[0]
    if all(r["derived"] == n for r in repaired):
        out += (f" Readings {names} each derive all {n} along PM's lines." if len(repaired) > 1 else
                f" Reading {names} derives all {n} along PM's lines.")
    else:
        out += " Of the other readings, " + "; ".join(
            f"{r['reading']} derives {r['derived']} of the {n}" for r in repaired) + "."
    return out + f" What each reading derives, how, and with what qualifications: {page(o['page'], depth)}."


def block_star9_own_method(depth: int) -> list[str]:
    progress, _, _ = inputs()
    return [star9_sentence(progress, depth)] + stamp(["progress"])


def block_companions(depth: int) -> list[str]:
    """The companion repositories: those listed in data/roadmap.json ("companions"), each address given there
    once; the board of the work tracked elsewhere is the repository of tracked_elsewhere's base."""
    _, _, roadmap = inputs()
    te = roadmap.get("tracked_elsewhere") or {}
    items = []
    for c in roadmap.get("companions") or []:
        if c.get("board") and not te.get("base", "").startswith(c["url"] + "/"):
            raise DataError(f"companion {c['name']}: the board of tracked_elsewhere ({te.get('base')}) is not in "
                            f"{c['url']}")
        items.append(f"[**{c['name']}**]({c['url']}), {c['what']}")
    if not items:
        raise DataError("data/roadmap.json has no companions")
    return [f"Companion repositories: {'; and '.join(items)}."] + stamp(["roadmap"])


def block_checks_table(depth: int) -> list[str]:
    progress, _, _ = inputs()
    rows = []
    for c in progress["checks"]:
        rows.append([f"`{c['file']}`", c["what"], num(c["count"]) + " " + c["count_means"],
                     num(c["total"]) if "total" in c else None, c["source"]])
    out = [f"At commit `{progress['meta']['commit'][:7]}`, counted from the files the checks read:", ""]
    return out + table(["Check", "What it counts", "Count", "Of", "Counted from"], rows) + stamp(["progress"])


def block_milestones_table(depth: int) -> list[str]:
    _, _, roadmap = inputs()
    leaves = charts.roadmap_leaves(roadmap)
    rows = []
    for m in roadmap["milestones"]:
        states = [leaves[r]["status"] for r in m["reached_by"]]
        rows.append([m["name"], charts.milestone_state(m, leaves), len(states), states.count("done"),
                     states.count("in progress"), states.count("not started")])
    out = table(["Milestone", "State", "Tasks that reach it", "done", "in progress", "not started"], rows)
    out += ["", f"What each milestone needs, and its tasks: {page('docs/ROADMAP.md', depth, 'how-the-plan-is-organized')}."]
    other = elsewhere_milestones(roadmap)
    if other:
        out += ["", other]
    return out + stamp(["roadmap"])


def block_history_table(depth: int) -> list[str]:
    _, history, _ = inputs()
    ranges = None
    rows = []
    for pt in reversed(history["points"]):
        release = f"{pt['version']} ({pt['date']})" if pt["version"] else pt["date"]
        commit = f"`{pt['commit'][:7]}`, {pt['commit_date']}" if pt["commit"] else None
        if pt["measured"]:
            v = pt["vol1"]
            ranges = ranges or list(pt["by_range"])
            rows.append([release, commit, pt["rule"],
                         f"{num(v['stated'])} / {num(v['proved'])} / {num(v['followed'])}",
                         "; ".join(num(pt["by_range"][r]["proved"]) for r in ranges)])
        else:
            rows.append([release, commit, pt["rule"], f"not measurable: {pt['reason']}", None])
    ranges = ranges or []
    out = table(["Release", "Commit, and its date (UTC)", "Commit chosen by",
                 "Vol I: stated / proved / proofs compared with PM's", "Proved by range (" + "; ".join(ranges) + ")"], rows)
    measured = sum(pt["measured"] for pt in history["points"])
    # the commit the history runs through and how many releases are measured: a table, not running prose
    out += [""] + table(["History through commit", "Releases measured"],
                        [[f"`{history['meta']['through_commit'][:7]}`", f"{measured} of {len(history['points'])}"]])
    out += ["", "The commit of each release is chosen by one of these rules, as `scripts/progress.py` states them "
                "in `data/progress_history.json`:", ""]
    out += [f"- **{name}**: {text}." for name, text in history["meta"]["rules"].items()]
    return out + stamp(["progress_history"])


def chart_block(name: str):
    """The <picture> pair for one chart; README.md gets the alternative text without routine figures."""
    def block(depth: int) -> list[str]:
        alt_docs, alt_readme, _ = charts.chart_specs(*inputs())[name]
        alt = alt_readme if depth == 0 else alt_docs
        if alt is None:
            raise DataError(f"the chart {name!r} has no alternative text for README.md")
        prefix = "charts/" if depth == 1 else "../" * depth + "docs/charts/"
        return ["<picture>",
                f'  <source media="(prefers-color-scheme: dark)" srcset="{prefix}{name}-dark.svg">',
                f'  <img alt="{escape(alt, quote=True)}" src="{prefix}{name}-light.svg" width="880">',
                "</picture>"]
    return block


BLOCKS = {
    "readme-milestones": block_readme_milestones,
    "checks-table": block_checks_table,
    "milestones-table": block_milestones_table,
    "history-table": block_history_table,
    "chart-volumes": chart_block("volumes"),
    "chart-chapters": chart_block("chapters"),
    "chart-checks": chart_block("checks"),
    "chart-history": chart_block("history"),
    "chart-milestones": chart_block("milestones"),
    "star9-own-method": block_star9_own_method,
    "readme-companions": block_companions,
}

# Every file with regions of this script, and exactly the blocks it must carry, in order. A marker removed,
# renamed, moved to another page or repeated fails the run, so a page cannot silently stop being checked.
TARGETS = {
    "README.md": ("readme-companions", "star9-own-method", "readme-milestones", "chart-volumes"),
    "docs/PROGRESS.md": ("chart-volumes", "chart-chapters", "star9-own-method", "chart-checks", "checks-table",
                         "chart-milestones", "milestones-table"),
    "docs/HISTORY.md": ("chart-history", "history-table"),
}


# --------------------------------------------------------------------------
# markers
# --------------------------------------------------------------------------


def marker_name(line: str, suffix: str) -> str | None:
    text = line.strip()
    if not text.startswith(START_PREFIX) or not text.endswith(suffix):
        return None
    name = text[len(START_PREFIX):-len(suffix)]
    if not name or any(ch.isspace() for ch in name):
        raise DataError(f"malformed generated marker: {text!r}")
    return name


def render_file(rel: str) -> str:
    path = REPO / rel
    if not path.exists():
        raise DataError(f"missing target file: {rel}")
    lines = path.read_text(encoding="utf-8").split("\n")
    depth = len(Path(rel).parts) - 1
    foreign = FOREIGN.get(rel, {})
    out: list[str] = []
    seen: list[str] = []
    index = 0
    while index < len(lines):
        line = lines[index]
        name = marker_name(line, START_SUFFIX)
        if name is None:
            stray = marker_name(line, END_SUFFIX)
            if stray is not None and stray not in foreign:
                raise DataError(f"{rel}: end marker for {stray!r} with no start marker")
            out.append(line)
            index += 1
            continue
        if name in foreign:
            out.append(line)
            index += 1
            continue
        if name not in BLOCKS:
            raise DataError(f"{rel}: unknown generated block {name!r}; known: {', '.join(sorted(BLOCKS))}")
        if name in seen:
            raise DataError(f"{rel}: generated block {name!r} appears twice")
        seen.append(name)
        out.append(line)
        index += 1
        while index < len(lines) and marker_name(lines[index], END_SUFFIX) != name:
            index += 1
        if index == len(lines):
            raise DataError(f"{rel}: generated block {name!r} is never closed")
        out.extend(BLOCKS[name](depth))
        out.append(lines[index])
        index += 1
    if tuple(seen) != TARGETS[rel]:
        raise DataError(f"{rel}: generated blocks {seen} differ from the expected {list(TARGETS[rel])}")
    return "\n".join(out)


def render_charts() -> dict[str, str]:
    out = {}
    for name, (_, _, draw) in charts.chart_specs(*inputs()).items():
        for theme, colours in charts.THEMES.items():
            out[f"docs/charts/{name}-{theme}.svg"] = draw(colours)
    return out


def main(argv: list[str]) -> int:
    logging.basicConfig(level=logging.INFO, stream=sys.stderr, datefmt="%Y-%m-%dT%H:%M:%S%z",
                        format="%(asctime)s %(levelname)s render.py: %(message)s")
    parser = argparse.ArgumentParser(description="Render the progress charts and their regions from data/.")
    parser.add_argument("--check", action="store_true", help="write nothing; exit 1 if a file differs")
    parser.add_argument("--version", action="version", version=f"render.py {VERSION} (released {RELEASED})")
    args = parser.parse_args(argv)
    try:
        rendered = {rel: render_file(rel) for rel in TARGETS}
        drawn = render_charts()
    except (DataError, charts.ChartError) as exc:
        log.error(str(exc))
        return 2
    unused = sorted(set(BLOCKS) - {b for blocks in TARGETS.values() for b in blocks})
    if unused:
        log.error("blocks defined but in no file, so a typo in a marker would go unnoticed: " + ", ".join(unused))
        return 2
    strays = sorted(f"docs/charts/{p.name}" for p in CHARTS_DIR.glob("*.svg")
                    if f"docs/charts/{p.name}" not in drawn) if CHARTS_DIR.is_dir() else []
    if strays:
        log.error("chart files drawn from nothing in the data; remove them: " + ", ".join(strays))
        return 2
    if args.check:
        drifted = []
        for rel, content in drawn.items():
            path = REPO / rel
            if not path.exists() or path.read_text(encoding="utf-8") != content:
                drifted.append(rel)
                print(f"--- {rel}: missing or not as drawn from the data")
        for rel, content in rendered.items():
            current = (REPO / rel).read_text(encoding="utf-8")
            if current != content:
                drifted.append(rel)
                for line in difflib.unified_diff(current.split("\n"), content.split("\n"),
                                                 fromfile=f"{rel} (on disk)", tofile=f"{rel} (from data)",
                                                 lineterm="", n=1):
                    print(line)
        if drifted:
            log.error(f"--check: {len(drifted)} file(s) differ from the data: {', '.join(drifted)}; "
                      "run python3 scripts/render.py and commit the result")
            return 1
        log.info(f"--check: {len(TARGETS)} page(s) and {len(drawn)} chart(s) match the data")
        return 0
    CHARTS_DIR.mkdir(exist_ok=True)
    changed = []
    for rel, content in {**drawn, **rendered}.items():
        path = REPO / rel
        if not path.exists() or path.read_text(encoding="utf-8") != content:
            path.write_text(content, encoding="utf-8")
            changed.append(rel)
    log.info(f"rewrote {len(changed)} file(s): {', '.join(changed)}" if changed else
             f"{len(TARGETS)} page(s) and {len(drawn)} chart(s) already match the data")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

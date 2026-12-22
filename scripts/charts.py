"""The progress charts of docs/charts/, drawn as SVG text from data/progress.json,
data/progress_history.json and data/roadmap.json; the colours of every chart in the repository.

Each chart is drawn twice, once for GitHub's light theme and once for its dark theme
(NAME-light.svg, NAME-dark.svg); the Markdown pages show the pair through a <picture> element whose
dark source is chosen by prefers-color-scheme. scripts/render.py writes and checks these files, and
scripts/roadmap_chart.py takes its colours from THEMES below, so that the roadmap's charts and these
share one palette.

The values of the palette and of the type are those of the companion tracker's chart module
(willmcginnis/macos-on-x86-amd64-vm, scripts/charts.py at commit b5ec20f): width 880, the font, the
surfaces, the inks, the four state colours and the five other categorical colours. The band, card and
line colours of the roadmap's boxes are added here, from GitHub's own page colours.

Each colour has one meaning in this repository:

    done         green    a task, milestone or check done; an assertion proved, its proof compared with PM's in a ledger
    in progress  blue     a task or milestone under way; an assertion stated, not proved
    not started  gray     a task or milestone not started; an assertion not stated
    superseded   pale     (kept for the shared palette; not used yet)
    aqua                  an assertion proved, with no such comparison in a ledger
    violet, orange,       the roadmap's groups 1 to 4 (roadmap charts only)
    yellow, magenta

Besides colour: every chart has a legend; a state also has a shape (filled disc = done, half disc =
in progress, ring = not started); a mark drawn as an outline is a listed exception, not a state;
bars print their counts where they fit and keep a fixed order; and every figure in a chart is also
in a table on the page that shows it. The alternative text is generated from the same data.

Standard library only. Text widths are estimated generously (a little wider than
scripts/check_svg.py's independent estimate), so labels have room to spare.
"""

from __future__ import annotations

import datetime
import xml.dom.minidom
from html import escape

VERSION = "1.2.1"
RELEASED = "2026-12-03"

WIDTH = 880
FONT = "system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"

THEMES = {
    "light": {
        "surface": "#ffffff", "ink": "#1f2328", "ink2": "#59636e",
        "grid": "#e7e7e7", "axis": "#c2c2c2",
        "band": "#f6f8fa", "card": "#ffffff", "line": "#d1d9e0",
        "done": "#008a17", "in progress": "#257de0", "not started": "#9c9c9c",
        "superseded": "#c4c4c4",
        "aqua": "#00b894", "violet": "#6a4ce2", "orange": "#f47230", "yellow": "#f2a600",
        "magenta": "#ee7fac",
    },
    "dark": {
        "surface": "#0d1117", "ink": "#f0f6fc", "ink2": "#9198a1",
        "grid": "#262c36", "axis": "#474747",
        "band": "#151b23", "card": "#0d1117", "line": "#3d444d",
        "done": "#0aac23", "in progress": "#338ced", "not started": "#8b949e",
        "superseded": "#484f58",
        "aqua": "#00a888", "violet": "#9887ef", "orange": "#e76624", "yellow": "#d28e05",
        "magenta": "#e24d8b",
    },
}

STATES = ("done", "in progress", "not started")
GROUP_COLOURS = ("violet", "orange", "yellow", "magenta")
LABEL_INKS = ("#ffffff", "#0b0b0b")
WIDE = set("✱⟷⊢≡—→")

# The four parts an assertion falls into, in bar order, with the colour of each.
COVERAGE = (
    ("followed", "done", "proved, the proof compared with PM's"),
    ("proved_only", "aqua", "proved, with no such comparison in a ledger"),
    ("stated_only", "in progress", "stated, not proved"),
    ("not_stated", "not started", "not stated"),
)


class ChartError(Exception):
    """A data shape the charts cannot draw."""


# --------------------------------------------------------------------------
# primitives
# --------------------------------------------------------------------------


def luminance(hex_colour: str) -> float:
    """WCAG relative luminance of a #rrggbb colour."""
    channels = [int(hex_colour[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    linear = [c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4 for c in channels]
    return 0.2126 * linear[0] + 0.7152 * linear[1] + 0.0722 * linear[2]


def contrast(a: str, b: str) -> float:
    high, low = sorted((luminance(a), luminance(b)), reverse=True)
    return (high + 0.05) / (low + 0.05)


def tint(colour: str, surface: str, share: float) -> str:
    """`share` of a colour over the surface, as a solid colour (no opacity, which some renderers drop)."""
    a = [int(colour[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(surface[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(share * x + (1 - share) * y):02x}" for x, y in zip(a, b))


def ink_on(fill: str) -> str:
    """White or near-black, whichever reads better on a fill."""
    return max(LABEL_INKS, key=lambda ink: contrast(ink, fill))


def text_width(text: str, size: float, bold: bool = False) -> float:
    """A deliberately generous estimate of rendered text width."""
    em = 0.70 if bold else 0.64
    return sum(1.05 if c in WIDE else em for c in text) * size


def wrap(text: str, size: float, width: float, bold: bool = False) -> list[str]:
    """Word-wrap text to a width; a single long word keeps its own line."""
    lines: list[str] = []
    line = ""
    for word in text.split():
        candidate = f"{line} {word}".strip()
        if line and text_width(candidate, size, bold) > width:
            lines.append(line)
            line = word
        else:
            line = candidate
    if line:
        lines.append(line)
    return lines


def num(n: int) -> str:
    return f"{n:,}"


def pct(p: float) -> str:
    """A share as the tables of docs/PROGRESS.md print it."""
    return "0%" if p == 0 else f"{p}%"


def label(x: float, y: float, text: str, fill: str, size: float = 12,
          anchor: str = "start", bold: bool = False) -> str:
    weight = ' font-weight="700"' if bold else ""
    return (f'<text x="{x:.1f}" y="{y:.1f}" fill="{fill}" font-size="{size}"{weight} '
            f'text-anchor="{anchor}">{escape(text)}</text>')


def rect(x: float, y: float, w: float, h: float, fill: str, radius: float = 0,
         opacity: float = 1.0) -> str:
    extra = f' fill-opacity="{opacity}"' if opacity < 1 else ""
    return (f'<rect x="{x:.1f}" y="{y:.1f}" width="{max(w, 0):.1f}" '
            f'height="{h:.1f}" rx="{radius}" fill="{fill}"{extra}/>')


def outline(x: float, y: float, w: float, h: float, colour: str, surface: str,
            radius: float = 3) -> str:
    """A mark drawn as an outline: a listed exception, never a state."""
    return (f'<rect x="{x + 0.75:.1f}" y="{y + 0.75:.1f}" width="{max(w - 1.5, 0):.1f}" '
            f'height="{h - 1.5:.1f}" rx="{radius}" fill="{surface}" stroke="{colour}" '
            f'stroke-width="1.5"/>')


def glyph(cx: float, cy: float, state: str, theme: dict, r: float = 4.5) -> str:
    """The shape that carries a state besides its colour."""
    colour, surface = theme[state], theme["surface"]
    if state == "done":
        return f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r}" fill="{colour}"/>'
    ring = (f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r - 0.75}" fill="{surface}" '
            f'stroke="{colour}" stroke-width="1.5"/>')
    if state == "in progress":
        return ring + (f'<path d="M{cx:.1f},{cy - r:.1f} A{r},{r} 0 0 1 {cx:.1f},{cy + r:.1f} Z" '
                       f'fill="{colour}"/>')
    if state == "not started":
        return ring
    raise ChartError(f"no shape for the state {state!r}")


def legend(x: float, y: float, entries: list[tuple[str, str, str]], theme: dict,
           right: float = WIDTH - 16) -> tuple[list[str], float]:
    """Legend entries (kind, colour key, text), wrapping onto new rows; kind is 'swatch',
    'glyph' (colour key is a state) or 'outline'. Returns the parts and the last row's y."""
    parts: list[str] = []
    x0 = x
    for kind, key, text in entries:
        w = 16 + text_width(text, 12) + 18
        if x + w > right and x > x0:
            x, y = x0, y + 20
        if kind == "glyph":
            parts.append(glyph(x + 5, y - 4, key, theme))
        elif kind == "outline":
            parts.append(outline(x, y - 9, 10, 10, theme[key], theme["surface"], radius=2))
        else:
            parts.append(rect(x, y - 9, 10, 10, theme[key], radius=2))
        parts.append(label(x + 16, y, text, theme["ink2"]))
        x += w
    return parts, y


def document(title: str, description: str, height: float, body: list[str], theme: dict) -> str:
    height = round(height)
    head = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height:.0f}" '
            f'viewBox="0 0 {WIDTH} {height:.0f}" role="img" font-family="{FONT}">')
    svg = "\n".join([head, f"<title>{escape(title)}</title>", f"<desc>{escape(description)}</desc>",
                     rect(0, 0, WIDTH, height, theme["surface"]), *body, "</svg>", ""])
    layout_errors = check_layout(svg)
    if layout_errors:
        raise ChartError(f"{title}: " + "; ".join(layout_errors))
    return svg


def check_layout(svg: str) -> list[str]:
    """Every text inside the image and no two texts overlapping, by this module's generous width estimate;
    scripts/check_svg.py checks the written files again with its own."""
    doc = xml.dom.minidom.parseString(svg.encode("utf-8"))
    root = doc.documentElement
    W, H = float(root.getAttribute("width")), float(root.getAttribute("height"))
    boxes, errs = [], []
    for t in doc.getElementsByTagName("text"):
        s = "".join(n.data for n in t.childNodes if n.nodeType == n.TEXT_NODE)
        x, y, size = float(t.getAttribute("x")), float(t.getAttribute("y")), float(t.getAttribute("font-size"))
        w = text_width(s, size, t.getAttribute("font-weight") == "700")
        anchor = t.getAttribute("text-anchor") or "start"
        x0 = x if anchor == "start" else (x - w / 2 if anchor == "middle" else x - w)
        box = (x0, y - 0.8 * size, x0 + w, y + 0.24 * size, s)
        if box[0] < 0 or box[1] < 0 or box[2] > W or box[3] > H:
            errs.append(f"text outside the image: {s!r}")
        boxes.append(box)
    boxes.sort()
    for i, a in enumerate(boxes):
        for b in boxes[i + 1:]:
            if b[0] >= a[2]:
                break
            if a[1] < b[3] and b[1] < a[3]:
                errs.append(f"overlap: {a[4]!r} / {b[4]!r}")
    return errs


def heading(title: str, subtitle: str, theme: dict) -> tuple[list[str], float]:
    """The title and a wrapped subtitle; returns the parts and the y below them."""
    parts = [label(16, 26, title, theme["ink"], size=15, bold=True)]
    y = 46.0
    for line in wrap(subtitle, 12, WIDTH - 32):
        parts.append(label(16, y, line, theme["ink2"]))
        y += 16
    return parts, y


def segmented_bar(x: float, y: float, width: float, height: float, total: int,
                  parts: list[tuple[str, int, bool]], theme: dict) -> list[str]:
    """A bar of `width` for `total`, split into (colour key, count, outlined) parts in order, with 2 px
    gaps; a count is printed inside its part where it fits. An empty total draws a track only."""
    marks = [rect(x, y, width, height, theme["grid"], radius=3)]
    if total <= 0:
        return marks
    if sum(n for _, n, _ in parts) > total:
        raise ChartError(f"parts {parts} exceed the total {total}")
    shown = [p for p in parts if p[1]]
    cursor = x
    for key, count, hollow in shown:
        w = max((width - 2 * (len(shown) - 1)) * count / total, 1.5)
        if hollow:
            marks.append(outline(cursor, y, w, height, theme[key], theme["surface"]))
            ink = theme["ink"]
        else:
            marks.append(rect(cursor, y, w, height, theme[key], radius=3))
            ink = ink_on(theme[key])
        text = num(count)
        if text_width(text, 11, True) + 8 <= w:
            marks.append(label(cursor + 4, y + height / 2 + 4, text, ink, size=11, bold=True))
        cursor += w + 2
    return marks


def coverage_parts(cell: dict, total: int) -> list[tuple[str, int, bool]]:
    """followed / proved only / stated only / not stated, for a cell of stated, proved, followed."""
    followed, proved, stated = cell["followed"], cell["proved"], cell["stated"]
    if not followed <= proved <= stated <= total:
        raise ChartError(f"counts out of order: followed {followed}, proved {proved}, stated "
                         f"{stated}, total {total}")
    counts = {"followed": followed, "proved_only": proved - followed,
              "stated_only": stated - proved, "not_stated": total - stated}
    return [(colour, counts[key], False) for key, colour, _ in COVERAGE]


def coverage_legend(theme: dict, y: float) -> tuple[list[str], float]:
    return legend(16, y, [("swatch", colour, text) for _, colour, text in COVERAGE], theme)


def lbl(i: str) -> str:
    return i.replace("*", "✱").replace(".", "·")


# --------------------------------------------------------------------------
# the charts
# --------------------------------------------------------------------------


def vol2_labels_text(v2: dict) -> str:
    """What Vol II's count is: labels, not assertions, whose total is not known."""
    return (f"{num(v2['labels_upper_bound'])} distinct numbered labels, definitions included; the assertion "
            "total is unknown")


def volumes_chart(p: dict, theme: dict) -> str:
    """One bar for Vol I and for each of its ranges: its assertions by how far each has got. Vol II has no
    count of its assertions, only of its numbered labels, so it has no bar and no share of the legend."""
    commit = p["meta"]["commit"][:7]
    v1, v2 = p["vol1"], p["vol2"]
    body, y = heading("How much of Principia Mathematica is formalized",
                      f"Numbered assertions of Vol I and of each of its ranges, at commit {commit}; Vol II's "
                      "assertions are not yet counted, so it is given as its numbered labels and its counts. "
                      "From data/progress.json; the same counts are in the tables of docs/PROGRESS.md.", theme)
    parts, y = coverage_legend(theme, y + 12)
    body.extend(parts)
    y += 14
    label_w, bar_x = 170, 186
    bar_w = WIDTH - bar_x - 222   # room for "3,231 of 3,231 proved (100.0%)"
    rows = [(f"Vol I (✱{v1['chapters'][0]}–✱{v1['chapters'][1]})", v1, v1["assertions"], True)]
    rows += [(name, c, c["assertions"], False) for name, c in p["vol1_by_range"].items()]
    for name, cell, total, bold in rows:
        indent = 16 if bold else 30
        body.append(label(indent, y + 15, name, theme["ink"], bold=bold))
        body.extend(segmented_bar(bar_x, y + 2, bar_w, 20, total, coverage_parts(cell, total), theme))
        share = cell["proved_pct"]
        body.append(label(bar_x + bar_w + 10, y + 16,
                          f"{num(cell['proved'])} of {num(total)} proved ({pct(share)})",
                          theme["ink2"], size=11))
        y += 30
    y += 6
    name2 = f"Vol II (✱{v2['chapters'][0]}–✱{v2['chapters'][1]})"
    body.append(label(16, y + 15, name2, theme["ink"], bold=True))
    body.append(label(bar_x, y + 11, vol2_labels_text(v2), theme["ink2"], size=11))
    body.append(label(bar_x, y + 25, f"{num(v2['stated'])} stated, {num(v2['proved'])} proved, "
                      f"{num(v2['followed'])} proofs compared with PM's", theme["ink2"], size=11))
    y += 36
    body.append(label(16, y + 15, "Vol III", theme["ink"], bold=True))
    body.append(label(bar_x, y + 15, "not yet counted: its proofread text is not yet published",
                      theme["ink2"], size=11))
    y += 30
    description = (f"At commit {commit}. Vol I: {num(v1['proved'])} of {num(v1['assertions'])} "
                   f"numbered assertions proved ({v1['proved_pct']}%), {num(v1['followed'])} of the proofs "
                   f"compared with PM's, {num(v1['stated'])} stated. By range: "
                   + "; ".join(f"{name} {num(c['proved'])} of {num(c['assertions'])} proved"
                               for name, c in p["vol1_by_range"].items())
                   + f". Vol II: {vol2_labels_text(v2)}; {num(v2['stated'])} stated, {num(v2['proved'])} "
                   "proved. Vol III: not yet counted.")
    return document("How much of Principia Mathematica is formalized", description, y + 4, body, theme)


def chapter_note(c: dict) -> str:
    """The label of a chapter's bar, from the record's flags: how many are proved, and how many of the proofs
    a ledger compares with PM's; for a chapter counted by ✱10's method, which keeps no ledger, that method, and where the
    chapter by its own method is reported if it has one."""
    note = f"{c['proved']} of {c['assertions']} proved"
    if c["star10_method"]:
        note += " by ✱10's method; "
        own = c["own_method"]
        note += (f"✱{c['chapter']}'s own method: {own['page']}" if own else "no per-proposition ledger")
    elif c["ledger"]:
        note += f"; {c['followed']} compared with PM's"
    else:
        note += "; no ledger"
    return note


def chapters_subtitle(p: dict) -> str:
    """The chart's note on the chapters counted by ✱10's method, from the record's flags."""
    s10 = [c for c in p["vol1_by_chapter"] if c["star10_method"]]
    if not s10:
        return ""
    names = " and ".join(f"✱{c['chapter']}" for c in s10)
    out = (f" {names} {'are' if len(s10) > 1 else 'is'} counted here by ✱10's method, which keeps no "
           "per-proposition ledger, so none of their proofs is counted as compared with PM's.")
    for c in s10:
        own = c["own_method"]
        if own:
            out += (f" ✱{c['chapter']} by its own method ({own['dir']}, ledger {own['ledger']}) is reported in "
                    f"{own['page']}.")
    return out


def chapters_chart(p: dict, theme: dict) -> str:
    """One bar per chapter of Vol I with a statement: its assertions by how far each has got."""
    commit = p["meta"]["commit"][:7]
    body, y = heading("Vol I, chapter by chapter",
                      f"The numbered assertions of each chapter with at least one statement, at commit "
                      f"{commit}." + chapters_subtitle(p) + " From data/progress.json; the same counts are in "
                      "the chapter table of docs/PROGRESS.md.", theme)
    parts, y = coverage_legend(theme, y + 12)
    body.extend(parts)
    y += 14
    notes = {c["chapter"]: chapter_note(c) for c in p["vol1_by_chapter"]}
    # a label longer than its column breaks after "; "
    split = {k: [x + (";" if j < len(v.split("; ")) - 1 else "") for j, x in enumerate(v.split("; "))]
             if text_width(v, 11) > 262 else [v] for k, v in notes.items()}
    note_w = max(text_width(x, 11) for v in split.values() for x in v) + 10
    bar_x = 70
    bar_w = WIDTH - bar_x - 16 - max(note_w, 262)
    lines = []
    for c in p["vol1_by_chapter"]:
        total = c["assertions"]
        rows = split[c["chapter"]]
        h = 28 + 14 * (len(rows) - 1)
        mid = y + (h - 28) / 2
        body.append(label(16, mid + 15, f"✱{c['chapter']}", theme["ink"], bold=True))
        body.extend(segmented_bar(bar_x, mid + 2, bar_w, 20, total, coverage_parts(c, total), theme))
        for j, row in enumerate(rows):
            body.append(label(bar_x + bar_w + 10, mid + 16 - 7 * (len(rows) - 1) + 14 * j, row, theme["ink2"],
                              size=11))
        lines.append(f"✱{c['chapter']}: {notes[c['chapter']]}")
        y += h
    description = (f"At commit {commit}, chapters of Vol I with at least one statement: "
                   + "; ".join(lines) + ".")
    return document("Vol I, chapter by chapter", description, y + 6, body, theme)


def checks_chart(p: dict, theme: dict) -> str:
    """The standing checks, each with what it counts, from the files at the commit."""
    commit = p["meta"]["commit"][:7]
    checks = {c["id"]: c for c in p["checks"]}
    body, y = heading("What the standing checks cover",
                      f"At commit {commit}, counted from the files the checks read and the lists they "
                      "are compared with (tests/README.md says which test ties each count to the "
                      "check's own output). From data/progress.json.", theme)
    ax = checks["axiomcheck"]
    entries = [("swatch", "done", "uses no axiom"),
               ("outline", "ink2", "uses one of Lean's axioms, listed in tests/expected_axiom_users.txt")]
    parts, y = legend(16, y + 12, entries, theme)
    body.extend(parts)
    y += 16
    bar_x, bar_w = 16, WIDTH - 32
    body.append(label(16, y + 12, f"{ax['file']}: {ax['what']}", theme["ink"], bold=True))
    body.extend(segmented_bar(bar_x, y + 20, bar_w, 22, ax["total"],
                              [("done", ax["count"], False), ("ink2", ax["total"] - ax["count"], True)],
                              theme))
    body.append(label(16, y + 62, f"{num(ax['count'])} of {num(ax['total'])} {ax['count_means']}",
                      theme["ink2"], size=11))
    y += 82
    for key in ("allaxioms", "ledgercheck", "ledgercheck9"):
        c = checks[key]
        body.append(label(16, y + 12, f"{c['file']}: {c['what']}", theme["ink"], bold=True))
        for k, line in enumerate(wrap(f"{num(c['count'])} {c['count_means']}", 11, WIDTH - 32)):
            body.append(label(16, y + 30 + 14 * k, line, theme["ink2"], size=11))
        y += 44 + 14 * k
    description = (f"At commit {commit}. {ax['file']}: {num(ax['count'])} of {num(ax['total'])} "
                   f"{ax['what']} {ax['count_means']}. "
                   + " ".join(f"{checks[k]['file']}: {num(checks[k]['count'])} {checks[k]['what']}."
                              for k in ("allaxioms", "ledgercheck", "ledgercheck9")))
    return document("What the standing checks cover", description, y + 2, body, theme)


def history_chart(h: dict, theme: dict) -> str:
    """Vol I assertions proved, and proofs compared with PM's, at each release, as stacked steps by date."""
    points = h["points"]
    measured = [pt for pt in points if pt["measured"]]
    if not measured:
        raise ChartError("no release point is measured, so there is nothing to plot")
    total = measured[-1]["vol1"]["assertions"]
    body, y = heading("Vol I over time: assertions proved at each release",
                      f"Measured from git at each dated release of CHANGELOG.md (docs/HISTORY.md says how "
                      f"each commit is chosen), out of the {num(total)} numbered assertions of Vol I. "
                      "From data/progress_history.json; the same counts are in the table of "
                      "docs/HISTORY.md.", theme)
    entries = [("swatch", "done", "proved, the proof compared with PM's"),
               ("swatch", "aqua", "proved, with no such comparison in a ledger"),
               ("glyph", "not started", "release not measurable")]
    parts, y = legend(16, y + 12, entries, theme)
    body.extend(parts)
    top, bottom, left, right = y + 26, y + 236, 64, WIDTH - 150
    dates = [datetime.date.fromisoformat(pt["date"]) for pt in points]
    start, end = dates[0], dates[-1]
    span = max((end - start).days, 1)
    peak = max(pt["vol1"]["proved"] for pt in measured)
    step = 100 if peak <= 1000 else 500
    ymax = max(step, -(-peak // step) * step)

    def px(day: datetime.date) -> float:
        return left + (right - left) * (day - start).days / span

    def py(count: float) -> float:
        return bottom - (bottom - top) * count / ymax

    for tick in range(0, ymax + 1, step if ymax // step <= 8 else step * 2):
        body.append(f'<line x1="{left}" x2="{right}" y1="{py(tick):.1f}" y2="{py(tick):.1f}" '
                    f'stroke="{theme["grid"] if tick else theme["axis"]}" stroke-width="1"/>')
        body.append(label(left - 8, py(tick) + 4, num(tick), theme["ink2"], size=11, anchor="end"))
    # a label for the first and the last release date, and for others at least 56 px from their neighbours
    ticks: list[datetime.date] = []
    for day in sorted(set(dates)):
        if not ticks or px(day) - px(ticks[-1]) >= 56:
            ticks.append(day)
    while len(ticks) > 1 and px(end) - px(ticks[-1]) < 56 and ticks[-1] != end:
        ticks.pop()
    if ticks[-1] != end:
        if len(ticks) > 1 and px(end) - px(ticks[-1]) < 56:
            ticks.pop()
        ticks.append(end)
    for day in ticks:
        body.append(label(px(day), bottom + 18, f"{day:%b} {day.day}", theme["ink2"], size=11, anchor="middle"))
    # stacked steps: a value holds from its release until the next measured release
    for key, colour in (("proved", "aqua"), ("followed", "done")):
        pts: list[tuple[float, float]] = []
        for k, pt in enumerate(measured):
            nxt = datetime.date.fromisoformat(measured[k + 1]["date"]) if k + 1 < len(measured) else end
            x0, x1 = px(datetime.date.fromisoformat(pt["date"])), px(nxt)
            v = py(pt["vol1"][key])
            pts += [(x0, v), (x1 if x1 > x0 else x0 + 4, v)]
        first = px(datetime.date.fromisoformat(measured[0]["date"]))
        area = " ".join(f"{a:.1f},{b:.1f}" for a, b in pts)
        area += f" {pts[-1][0]:.1f},{bottom} {first:.1f},{bottom}"
        body.append(f'<polygon points="{area}" fill="{theme[colour]}"/>')
    for pt, day in zip(points, dates):
        if not pt["measured"]:
            body.append(glyph(px(day), bottom - 8, "not started", theme))
    last = measured[-1]["vol1"]
    lx = right + 10
    body.append(label(lx, py(last["proved"]) + 4, f"{num(last['proved'])} proved", theme["ink"],
                      size=12, bold=True))
    body.append(label(lx, py(last["followed"]) + 18, f"{num(last['followed'])} proofs", theme["ink2"],
                      size=11))
    body.append(label(lx, py(last["followed"]) + 32, "compared with PM's", theme["ink2"], size=11))
    height = bottom + 34
    description = ("Vol I numbered assertions proved, and proofs compared with PM's, at each release: "
                   + "; ".join((f"{pt['version']} ({pt['date']})" if pt["version"] else pt["date"]) + ": "
                               + (f"{num(pt['vol1']['proved'])} proved, "
                                  f"{num(pt['vol1']['followed'])} compared"
                                  if pt["measured"] else "not measurable")
                               for pt in points) + ".")
    return document("Vol I over time", description, height, body, theme)


def milestone_state(milestone: dict, leaves: dict) -> str:
    """Met when every task that reaches it is done; under way when any is done or under way."""
    states = [leaves[r]["status"] for r in milestone["reached_by"]]
    if states and all(s == "done" for s in states):
        return "done"
    if any(s in ("done", "in progress") for s in states):
        return "in progress"
    return "not started"


def roadmap_leaves(roadmap: dict) -> dict:
    return {lf["id"]: lf for g in roadmap["groups"] for sg in g["subgroups"] for lf in sg["leaves"]}


def milestones_chart(roadmap: dict, theme: dict) -> str:
    """One tile per milestone of the roadmap, in the data's order, with the tasks that reach it."""
    leaves = roadmap_leaves(roadmap)
    ms = roadmap["milestones"]
    met = sum(milestone_state(m, leaves) == "done" for m in ms)
    te = roadmap.get("tracked_elsewhere") or {}
    other = te.get("milestones") or []
    count = {1: "One", 2: "Two", 3: "Three", 4: "Four"}.get(len(other), str(len(other)))
    note = (f" {count} more, " + "; ".join(e["milestone"]["name"] for e in other)
            + f", are tracked on the board of {te['board']}.") if other else ""
    body, y = heading(f"Roadmap milestones: {met} of the {len(ms)} are met",
                      "A milestone is met when every task that reaches it is done, under way when one of "
                      "them is done or under way. From data/roadmap.json; each milestone's condition and "
                      "tasks are in docs/ROADMAP.md." + note, theme)
    entries = [("glyph", s, f"milestone {s}") for s in STATES]
    entries += [("swatch", "done", "task done"), ("swatch", "in progress", "task in progress"),
                ("swatch", "not started", "task not started")]
    parts, y = legend(16, y + 12, entries, theme)
    body.extend(parts)
    y += 16
    cols = 2
    gap = 12
    tile_w = (WIDTH - 32 - gap * (cols - 1)) / cols
    lines = []
    for row in range(0, len(ms), cols):
        group = ms[row:row + cols]
        names = [wrap(m["name"], 13, tile_w - 44, bold=True) for m in group]
        texts = [wrap(m["short"], 11, tile_w - 28) for m in group]
        tile_h = 74 + 17 * (max(len(t) for t in names) - 1) + 14 * max(len(t) for t in texts)
        for k, (m, name, short) in enumerate(zip(group, names, texts)):
            x = 16 + k * (tile_w + gap)
            state = milestone_state(m, leaves)
            body.append(rect(x, y, tile_w, tile_h, tint(theme[state], theme["surface"], 0.12), radius=6))
            body.append(rect(x, y, 4, tile_h, theme[state], radius=2))
            body.append(glyph(x + 18, y + 18, state, theme))
            for j, line in enumerate(name):
                body.append(label(x + 30, y + 22 + 17 * j, line, theme["ink"], size=13, bold=True))
            yy = y + 40 + 17 * (len(name) - 1)
            for line in short:
                body.append(label(x + 14, yy, line, theme["ink2"], size=11))
                yy += 14
            counts = {s: sum(leaves[r]["status"] == s for r in m["reached_by"]) for s in STATES}
            n = len(m["reached_by"])
            body.extend(segmented_bar(x + 14, yy, tile_w - 28, 14, n,
                                      [(s, counts[s], False) for s in STATES], theme))
            body.append(label(x + 14, yy + 30, f"{counts['done']} of {n} tasks done, "
                              f"{counts['in progress']} in progress", theme["ink2"], size=11))
            lines.append(f"{m['name']}: {state}; {counts['done']} of {n} tasks done, "
                         f"{counts['in progress']} in progress, {counts['not started']} not started")
        y += tile_h + gap
    description = f"{met} of {len(ms)} roadmap milestones met. " + "; ".join(lines) + "."
    return document("Roadmap milestones", description, y + 4, body, theme)


# --------------------------------------------------------------------------
# entry point for render.py
# --------------------------------------------------------------------------


def chart_specs(progress: dict, history: dict, roadmap: dict) -> dict:
    """name -> (alternative text for the docs pages, alternative text for README.md, draw(theme)).

    README.md shows a chart's alternative text inline, so its version carries no figure that a routine
    update changes; the docs pages, which take routine updates, carry the figures."""
    v1 = progress["vol1"]
    leaves = roadmap_leaves(roadmap)
    ms = roadmap["milestones"]
    met = sum(milestone_state(m, leaves) == "done" for m in ms)
    commit = progress["meta"]["commit"][:7]
    measured = [pt for pt in history["points"] if pt["measured"]]
    parts = ("proved with the proof compared with PM's, proved with no such comparison in a ledger, stated only "
             "and not stated")
    volumes_short = (f"Bar chart: for Vol I and each of its ranges, the numbered assertions {parts}. Vol II, "
                     "whose assertion total is unknown, is given as its count of numbered labels, definitions "
                     "included. The counts are in the tables of docs/PROGRESS.md.")
    return {
        "volumes": (
            (f"Bar chart at commit {commit}: Vol I has {num(v1['proved'])} of {num(v1['assertions'])} "
             f"numbered assertions proved, {num(v1['followed'])} of the proofs compared with PM's; one bar for "
             f"each range of Vol I. Vol II: {vol2_labels_text(progress['vol2'])}. The counts are in the "
             "tables below."),
            volumes_short,
            lambda theme: volumes_chart(progress, theme)),
        "chapters": (
            (f"Bar chart at commit {commit}: for each chapter of Vol I with a statement, its numbered "
             f"assertions {parts}. The counts are in the chapter table below."),
            None,
            lambda theme: chapters_chart(progress, theme)),
        "checks": (
            ("Chart of what the standing checks cover at commit "
             f"{commit}; the counts are in the table beside it."),
            None,
            lambda theme: checks_chart(progress, theme)),
        "history": (
            (f"Stacked step chart: Vol I numbered assertions proved, and proofs compared with PM's, at each "
             f"of the {len(history['points'])} dated releases ({len(measured)} measured). The counts are "
             "in the table below."),
            None,
            lambda theme: history_chart(history, theme)),
        "milestones": (
            (f"Tile chart: the {len(ms)} roadmap milestones, {met} met, each with the tasks that reach "
             "it by status. The same is in the table below."),
            (f"Tile chart: the {len(ms)} roadmap milestones, {met} met, each with the tasks that reach "
             "it by status. Each milestone's condition is in docs/ROADMAP.md."),
            lambda theme: milestones_chart(roadmap, theme)),
    }


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--version"]:
        print(f"charts.py {VERSION} (released {RELEASED})")
        sys.exit(0)
    print("charts.py is a module of scripts/render.py; run render.py. --version prints the version.",
          file=sys.stderr)
    sys.exit(2)

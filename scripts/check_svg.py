#!/usr/bin/env python3
"""Check written SVG charts independently of the code that drew them.

    python3 check_svg.py FILE.svg ...

Every chart is a pair, NAME-light.svg and NAME-dark.svg, one for each of GitHub's themes. For each file:
well-formed XML; its name ends in -light.svg or -dark.svg, and the other file of the pair exists; no media
query (a file is drawn for one theme, and a <picture> element chooses between them); a background that is
light in the light file and dark in the dark one; no scripts, foreign objects, images or external
references; every <text> inside the image; and no two <text> elements overlapping, using a uniform,
generous width estimate (0.62 em per character, 0.68 em in bold; 1.0 em for wide symbols) that is
deliberately different from the drawing code's. For each pair, whichever of its two files is named (the
light one, the dark one or both): the same size, the same texts at the same places, and the same element
tree, each element inside the same parent, in the same order, with the same attributes and text, once
every colour (#rrggbb or #rgb, in an attribute or a style sheet) is replaced by one placeholder: so the two
files differ only in their colours, and a mark (a bar, an arrow, a box, a marker's shape) cannot be added,
removed, moved, resized or taken out of its parent in one theme alone. The pair's result is given with the
light file if it is named, with the dark one otherwise.

Exit codes: 0 every file passes · 1 a file fails · 2 usage.
"""

import os
import re
import sys
import xml.dom.minidom

VERSION = "2.2.0"
RELEASED = "2026-11-30"

WIDE = set("✱⟷⊢≡—→")
THEMES = ("light", "dark")
COLOUR = re.compile(r"#(?:[0-9a-fA-F]{6}|[0-9a-fA-F]{3})\b")


def width(s, size, bold):
    em = 0.68 if bold else 0.62
    return sum(1.0 if c in WIDE else em for c in s) * size


def luminance(colour):
    channels = [int(colour[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    linear = [c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4 for c in channels]
    return 0.2126 * linear[0] + 0.7152 * linear[1] + 0.0722 * linear[2]


def background(doc, raw, W, H):
    """The fill of the first rectangle covering the whole image, from its attribute or its class."""
    for r in doc.getElementsByTagName("rect"):
        if (float(r.getAttribute("x") or 0), float(r.getAttribute("y") or 0)) != (0, 0):
            continue
        if (float(r.getAttribute("width") or 0), float(r.getAttribute("height") or 0)) != (W, H):
            continue
        fill = r.getAttribute("fill")
        if not fill and r.getAttribute("class"):
            m = re.search(r"\.%s\{fill:(#[0-9a-fA-F]{6})" % re.escape(r.getAttribute("class")), raw)
            fill = m.group(1) if m else ""
        return fill if re.fullmatch(r"#[0-9a-fA-F]{6}", fill or "") else None
    return None


def texts(doc):
    out = []
    for t in doc.getElementsByTagName("text"):
        s = "".join(n.data for n in t.childNodes if n.nodeType == n.TEXT_NODE)
        out.append((s, t.getAttribute("x"), t.getAttribute("y"), t.getAttribute("font-size"),
                    t.getAttribute("font-weight"), t.getAttribute("text-anchor")))
    return out


def tree(node):
    """An element and everything inside it, as (tag, attributes, text, children), with each colour replaced by
    one placeholder: what the two files of a pair must have in common. The children are the element's own,
    so an element moved out of its parent, or into another, is a difference."""
    attrs = tuple(sorted((k, COLOUR.sub("#colour", v)) for k, v in node.attributes.items()))
    text = "".join(n.data for n in node.childNodes if n.nodeType in (n.TEXT_NODE, n.CDATA_SECTION_NODE))
    children = tuple(tree(child) for child in node.childNodes if child.nodeType == child.ELEMENT_NODE)
    return (node.tagName, attrs, COLOUR.sub("#colour", text.strip()), children)


def shapes(doc):
    """The document's element tree (tree() of its root element)."""
    return tree(doc.documentElement)


def check(path):
    """(errors, number of texts, size, texts, shapes) for one file."""
    with open(path, encoding="utf-8") as f:
        raw = f.read()
    try:
        doc = xml.dom.minidom.parseString(raw.encode("utf-8"))
    except Exception as e:  # noqa: BLE001 - report any parse failure
        return [f"not well-formed XML: {e}"], 0, None, [], []
    errs = []
    root = doc.documentElement
    name = os.path.basename(path)
    theme = next((t for t in THEMES if name.endswith(f"-{t}.svg")), None)
    if theme is None:
        errs.append("the name does not end in -light.svg or -dark.svg")
    else:
        other = path[:-len(f"-{theme}.svg")] + f"-{'dark' if theme == 'light' else 'light'}.svg"
        if not os.path.exists(other):
            errs.append(f"the other file of the pair is missing: {os.path.basename(other)}")
    if "@media" in raw or "prefers-color-scheme" in raw:
        errs.append("a media query: each file is drawn for one theme")
    for bad in ("script", "foreignObject", "image"):
        if doc.getElementsByTagName(bad):
            errs.append(f"contains <{bad}>")
    if "href=\"http" in raw or "url(http" in raw:
        errs.append("external reference")
    W, H = float(root.getAttribute("width")), float(root.getAttribute("height"))
    bg = background(doc, raw, W, H)
    if bg is None:
        errs.append("no background rectangle covering the image")
    elif theme == "light" and luminance(bg) < 0.8:
        errs.append(f"background {bg} is not light")
    elif theme == "dark" and luminance(bg) > 0.05:
        errs.append(f"background {bg} is not dark")
    boxes = []
    for s, x, y, size, weight, anchor in texts(doc):
        x, y, size = float(x), float(y), float(size)
        w = width(s, size, weight in ("bold", "700"))
        anchor = anchor or "start"
        x0 = x if anchor == "start" else (x - w / 2 if anchor == "middle" else x - w)
        b = (x0, y - 0.78 * size, x0 + w, y + 0.22 * size, s)
        if b[0] < 0 or b[1] < 0 or b[2] > W or b[3] > H:
            errs.append(f"text outside the image: {s!r}")
        boxes.append(b)
    boxes.sort()
    for i, a in enumerate(boxes):
        for b in boxes[i + 1:]:
            if b[0] >= a[2]:
                break
            if a[1] < b[3] and b[1] < a[3]:
                errs.append(f"overlap: {a[4]!r} / {b[4]!r}")
    return errs, len(boxes), (W, H), texts(doc), shapes(doc)


def first_difference(a, b, where=None):
    """The first place at which two element trees differ, described, or None: an element whose tag,
    attributes or text differ, or whose children differ in number, read depth first."""
    where = where or a[0]
    if a[:3] != b[:3]:
        return (f"{where}: <{a[0]}> {dict(a[1])} {a[2]!r} in the light file, <{b[0]}> {dict(b[1])} {b[2]!r} in "
                "the dark one")
    for k, (x, y) in enumerate(zip(a[3], b[3])):
        diff = first_difference(x, y, f"{where} > {x[0]}[{k + 1}]")
        if diff:
            return diff
    if len(a[3]) != len(b[3]):
        return f"{where}: {len(a[3])} child elements in the light file, {len(b[3])} in the dark one"
    return None


def pair_of(path):
    """(light file, dark file) of the pair a file's name puts it in, or None for a name of neither theme."""
    for theme, other in (("light", "dark"), ("dark", "light")):
        if path.endswith(f"-{theme}.svg"):
            partner = path[:-len(f"-{theme}.svg")] + f"-{other}.svg"
            return (path, partner) if theme == "light" else (partner, path)
    return None


def main():
    args = sys.argv[1:]
    if args == ["--version"]:
        print(f"check_svg.py {VERSION} (released {RELEASED})")
        return 0
    if not args:
        print(__doc__, file=sys.stderr)
        return 2
    bad = 0
    results = {path: check(path) for path in args}
    # each pair once, its result given with the light file if it is named and with the dark one otherwise
    reporter = {}
    for path in args:
        pair = pair_of(path)
        if pair and (pair not in reporter or path == pair[0]):
            reporter[pair] = path
    compared = set()
    for (light, dark), path in reporter.items():
        if not (os.path.exists(light) and os.path.exists(dark)):
            continue   # check() reports the missing file
        _, _, size, txt, shp = results.get(light) or check(light)
        _, _, dsize, dtxt, dshp = results.get(dark) or check(dark)
        errs = results[path][0]
        if dsize != size:
            errs.append(f"the dark file is {dsize}, the light one {size}")
        if dtxt != txt:
            errs.append("the dark file's texts differ from the light file's (wording or place)")
        if shp and dshp:
            diff = first_difference(shp, dshp)
            if diff:
                errs.append(f"the two files differ in more than colour, first at {diff}")
        compared.add(path)
    for path, (errs, n, size, txt, shp) in results.items():
        if errs:
            bad += 1
            print(f"FAIL {path}")
            for e in errs:
                print(f"  {e}")
        else:
            print(f"ok   {path}: {size[0]:.0f}x{size[1]:.0f}, {n} texts, well-formed, one theme of a pair, "
                  "no overlaps" + (", differs from its pair only in colour" if path in compared else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())

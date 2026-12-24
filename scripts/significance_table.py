#!/usr/bin/env python3
"""Write the tables of docs/SIGNIFICANCE_63_65.md from the Lean files, and compare the rows with the print.

The rows are read from the source of PM/Types/Star63To65.lean (`table63`, `table64`, `table65`) and
PM/Types/Star63To65Notes.lean (`definitions`, `occurrences`). That the kinds and the grounds in them are right is proved
there (`table_kinds`, `table_true`, `definition_kinds`, `occurrence_kinds`); this program only renders them.

What Lean cannot check is that a row is the proposition PM prints. So each is compared here with the ebook's text in
data/vol1.jsonl, sign by sign: the Lean notation and the ebook's LaTeX are brought to one form, in which the signs, the
brackets and the main connective are kept, and nothing else. Where the ebook differs from the page image of the 1910
print, SLIPS has both, and the row has to agree with the print. The page numbers are compared with
data/vol1_items.json, which has them from the print where the ebook's page mark stands before the wrong proposition.

PM's own remarks on significance are in data/significance_remarks.json, with their pages. By hand.

Usage (from the repository root):
  python3 scripts/significance_table.py          write the tables
  python3 scripts/significance_table.py --check  exit 1 if a row differs from the print or the page is not up to date
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ROWS = ROOT / "PM" / "Types" / "Star63To65.lean"
NOTES = ROOT / "PM" / "Types" / "Star63To65Notes.lean"
VOL1 = ROOT / "data" / "vol1.jsonl"
ITEMS = ROOT / "data" / "vol1_items.json"
REMARKS = ROOT / "data" / "significance_remarks.json"
PAGE = ROOT / "docs" / "SIGNIFICANCE_63_65.md"
# number: the ebook's formula, and that of the page image. In ·12, ·16 and ·21 of ✱64 the parser of vol1.jsonl
# lost the closing bracket, which the ebook has.
SLIPS = {
    "64·12": ("α↑β∈tʻ(t₀ʻα↑t₀ʻβ", "α↑β∈tʻ(t₀ʻα↑t₀ʻβ)"),
    "64·16": ("R⪽t₀ʻα↑t₀ʻβ.≡.R∈tʻ(t₀ʻα↑t₀ʻβ", "R⪽t₀ʻα↑t₀ʻβ.≡.R∈tʻ(t₀ʻα↑t₀ʻβ)"),
    "64·21": ("xRy.⊃.R∈tʻ(tʻx↑tʻy", "xRy.⊃.R∈tʻ(tʻx↑tʻy)"),
    "64·23": ("tʻR=tʻs̆ʻtʻR", "tʻR=tʻṡʻtʻR"),
    "64·32": (".tʻα=ʻβ", ".tʻα=tʻβ"),
    "64·5": ("=tʻ(ʻα↑β)", "=tʻ(α↑β)"),
    "65·15": ("R₍α,γ₎", "R₍α,y₎"),
}
GENERAL = ["63·104", "63·107", "63·108", "63·109", "63·12", "63·13"]
SUP = dict(zip("0123", "⁰¹²³"))
SUB = dict(zip("0123", "₀₁₂₃"))
GREEK = {"alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "kappa": "κ", "lambda": "λ", "mu": "μ", "iota": "ι",
         "phi": "φ"}
SIGNS = [("vdash", ""), ("supset", "⊃"), ("subset", "⊂"), ("equiv", "≡"), ("in", "∈"), ("cup", "∪"), ("cap", "∩"),
         ("exists", "∃"), ("uparrow", "↑"), ("downarrow", "↓"), ("upharpoonleft", "↿"), ("upharpoonright", "↾")]


def from_tex(t):
    """The ebook's LaTeX in the common form."""
    t = re.sub(r"\\begin\{align\}|\\end\{align\}|&|\\\\", "", t)
    t = re.sub(r"\[\\text\{(Proof as|\*).*?\]\s*$", "", t, flags=re.S)
    t = re.sub(r"\\quad.*$", "", t) if "Df" in t else t
    t = re.sub(r"\\text\{(\w+)\}", r"\1", t)
    t = re.sub(r"t_\{(\d+)\}", lambda m: "t" + "".join(SUB[c] for c in m[1]), t)
    t = re.sub(r"t\^\{(\d+)\}", lambda m: "t" + "".join(SUP[c] for c in m[1]), t)
    for a, b in ((r"\dot{\exists}", "∃̇"), (r"\dot{\cap}", "∩̇"), (r"\dot{s}", "ṡ"), (r"\breve{s}", "s̆"),
                 (r"\unicode{x2abd}", "⪽"), (r"\overrightarrow{R}", "R⃗")):
        t = t.replace(a, b)
    t = re.sub(r"\\([A-Za-z]+)", lambda m: GREEK.get(m[1], "\\" + m[1]), t)
    for a, b in SIGNS:
        t = re.sub(r"\\" + a + r"(?![a-z])", b, t)
    t = t.replace(r"\{", "(").replace(r"\}", ")")
    t = re.sub(r"_\{\((.*?)\)\}", r"₍\1₎", t)
    t = re.sub(r"_\{(\w)\}", r"₍\1₎", t)
    return re.sub(r"^[.:]+", "", re.sub(r"\s+", "", t).replace("-", "−"))


def split(t, sep=","):
    """t split at the separators that stand outside all brackets"""
    out, depth, cur = [], 0, ""
    for c in t:
        depth += (c in "([⟨₍⸨") - (c in ")]⟩₎⸩")
        if c == sep and depth == 0:
            out.append(cur)
            cur = ""
        else:
            cur += c
    return [x.strip() for x in out + [cur] if x.strip()]


def from_sign(t):
    """A formula or sign in the notation of PM/Types/Star63To65.lean, in the common form"""
    t = re.sub(r"∀ₛ (\w), ∀ₛ (\w), ", r"(\1,\2).", t)
    t = re.sub(r"∀ₛ (\w), ", r"(\1).", t).replace(" ∧ₛ ", ".").replace("lam", "λ")
    t = re.sub(r"[\sₛ⟪⟫]", "", t).replace("(refR)⸨x⸤y⸩", "R⃗(x₍y₎)")
    t = re.sub(r"⸤(\w)⸩", r"₍\1₎)", t).replace("₎ᵣ", "₎").replace("⸩ᵣ", ")")
    return t.replace("⸨", "(").replace("⸩", ")")


def from_body(t):
    m = re.fullmatch(r"\.(one|imp|iffs)\s+(.*)", t, flags=re.S)
    if m[1] == "iffs":
        return ".≡.".join(from_sign(x) for x in split(m[2][1:-1]))
    if m[1] == "one":
        return from_sign(m[2][1:-1])
    depth = 0
    for i, c in enumerate(m[2]):
        depth += (c == "(") - (c == ")")
        if depth == 0:
            return from_sign(m[2][1:i]) + ".⊃." + from_sign(m[2][i + 1:].strip()[1:-1])


def pattern(t):
    return re.sub(r"\.cls", "Cls", re.sub(r"\.rel", "Rel", t))


def cond(t):
    """[x ∶ τ, α ∶ .cls τ] as pairs"""
    return [tuple(pattern(y.strip().replace("lam", "λ")) for y in x.split("∶")) for x in split(t.strip()[1:-1])]


def rows():
    text = ROWS.read_text(encoding="utf-8")
    out = []
    for name in ("table63", "table64", "table65"):
        block = re.search(r"def " + name + r" : List Row := \[\n(.*?)\]\n(?:/--|end)", text, flags=re.S)[1]
        for m in re.finditer(r"\{ (number := .*?) \}(?:,\n|$)", block, flags=re.S):
            f = {}
            for x in split(re.sub(r"\s+", " ", m[1])):
                k, v = x.split(" := ", 1)
                f[k] = v
            f["number"] = f["number"].strip('"')
            f["page"] = int(f["page"])
            for k in ("shown", "hidden"):
                f[k] = cond(f.get(k, "[]"))
            if "sides" in f:
                f["sides"] = [cond(x) for x in split(f["sides"].removeprefix("some ")[1:-1])]
            f["ground"] = f.get("ground", ".shape")[1:]
            out.append(f)
    return out


def definitions():
    text = NOTES.read_text(encoding="utf-8")
    block = re.search(r"def definitions : List Defn := \[\n(.*?)\]\n", text, flags=re.S)[1]
    out = []
    for m in re.finditer(r"⟨(.*?)⟩(?:,\n|$)", block, flags=re.S):
        n, page, sign, value, letters = split(re.sub(r"\s+", " ", m[1]))
        out.append({"number": n.strip('"'), "page": int(page), "sign": sign, "value": pattern(value),
                    "letters": cond(letters)})
    return out


def occurrences():
    """✱65 with its ambiguous symbol taken apart: for each number the kinds that the symbol has, each with the
    occurrences that have it, as they stand in the formula"""
    text = NOTES.read_text(encoding="utf-8")
    block = re.search(r"def occurrences : List Apart :=\n  let o .*?\n  \[(.*?)\]\n/--", text, flags=re.S)[1]
    out = {}
    for m in split(re.sub(r"\s+", " ", block)):
        number, form, _, symbol, _, letter = split(m[1:-1])
        letter = letter.removeprefix("no ")
        stands = {20 + int(i): show(from_sign(letter + rest)) for i, rest in
                  re.findall(r"\(o (\d)\)((?:⸨[^⸩]*⸩|₍[^₎]*₎)?ᵣ?)", form)}
        groups = {}
        for x in split(symbol[1:-1]):
            i, p = split(x[1:-1])
            groups.setdefault(pattern(p), []).append(stands[int(i)])
        out[number.strip('"')] = (letter, groups)
    return out


def printed():
    """number: (page, formula in the common form, whether it is a definition). The formulas are the ebook's, with SLIPS
    corrected, and the pages those of the item list."""
    pages = {x["id"]: x["page"] for x in json.loads(ITEMS.read_text(encoding="utf-8"))}
    out, slips = {}, dict(SLIPS)
    for line in VOL1.read_text(encoding="utf-8").splitlines():
        d = json.loads(line)
        if d["chapter"] in (63, 64, 65):
            n, t = d["id"].strip("*").replace(".", "·"), from_tex(d["statement"])
            if n in slips:
                a, b = slips.pop(n)
                assert t.count(a) == 1, f"✱{n}: the ebook no longer has {a}"
                t = t.replace(a, b)
            out[n] = (pages[d["id"]], t, "Df" in d["statement"])
    assert not slips
    return out


def errors(table, defs):
    """What differs from the print"""
    out, book = [], printed()
    seen = [r["number"] for r in table] + GENERAL
    if sorted(seen) != sorted(n for n, (_, _, df) in book.items() if not df):
        out.append("the rows are not the propositions of ✱63 to ✱65 without the six")
    if [d["number"] for d in defs] != [n for n in sorted(book, key=key) if book[n][2]]:
        out.append("the definitions are not those of ✱63 to ✱65")
    for r in table:
        if (r["page"], from_body(r["body"])) != book[r["number"]][:2]:
            out.append(f"✱{r['number']}: {r['page']}, {from_body(r['body'])}; the print has {book[r['number']]}")
    for d in defs:
        page, t, _ = book[d["number"]]
        t = t.split("=", 1)[1]
        s = from_sign(re.sub(r"Sign\.limDom (\(\S+\)) R", r"\1↿R", re.sub(r"Sign\.limBoth (\(\S+\)) R (\(\S+\))",
                                                                         r"\1↿R↾\2", d["sign"])))
        if (d["page"], s) != (page, t):
            out.append(f"✱{d['number']}: {d['page']}, {s}; the print has {page}, {t}")
    return out


def key(n):
    return (n.split("·")[0], n.split("·")[1])


def show(t):
    """The common form for the reader: PM's dots and spaces, ' for the inverted comma"""
    t = re.sub(r"\.([⊃≡])\.", r" . \1 . ", t)
    t = re.sub(r"(?<! )\.(?! )", " . ", t).replace(" .  . ", " . ")
    t = re.sub(r"\^\{(\d)\}", lambda m: SUP[m[1]], t)
    t = re.sub(r"([∈=⊂∪↑↓⪽↿↾]|∩̇?)", r" \1 ", t).replace(",", ", ").replace("ʻ", "'")
    t = re.sub(r"₍(\w), (\w)₎", r"<sub>(\1, \2)</sub>", t)
    t = re.sub(r"₍(\w)₎", r"<sub>\1</sub>", t)
    return re.sub(r" +", " ", t).strip()


def kinds(c):
    return ", ".join(f"{a}: {b}" for a, b in c)


def read_when(r, apart):
    """The kinds of the letters at which the row can be read. In ✱65 the ambiguous symbol comes first with the kinds that
    its occurrences may have, where these are more than one. A small Greek letter is a class (p. 5); where the signs do
    not say so, the condition is given for a class too."""
    k = kinds(r["shown"]) + (f"; [{kinds(r['hidden'])}]" if r["hidden"] else "")
    letter, groups = apart.get(r["number"], ("", {}))
    if len(groups) > 1:
        rest = kinds([x for x in r["shown"] if x[0] != letter])
        each = ", and ".join(f"{p} in {' and '.join(v)}" for p, v in groups.items())
        return f"{rest}; {letter}: {each}. With one {letter} throughout, {letter}: {dict(r['shown'])[letter]}"
    for a, b in r["shown"]:
        if a in "αβγδκλμ" and b in "τσυ":
            new = next(u for u in "υστ" if u not in k)
            put = [(x, re.sub(b, f"(Cls {new})", y)) for x, y in r["shown"]]
            return f"{k}. If {a} is a class, {kinds([(x, re.sub(r'^[(](.*)[)]$', r'\1', y)) for x, y in put])}"
    return k


GROUND = {"shape": "shape", "law": "law", "thing": "≡ ∃!V"}
ORDINAL = ["first", "second", "third", "fourth", "fifth", "sixth", "seventh"]


def sides(r):
    """What the sides ask for, where it is not what the whole asks for"""
    if "sides" not in r:
        return ""
    whole = dict(r["shown"] + r["hidden"])
    imp = r["body"].startswith(".imp")
    names = ["hypothesis", "conclusion"] if imp else ORDINAL
    groups = {}
    for name, c in zip(names, r["sides"]):
        t = canon(c)
        if t != canon([(a, whole[a]) for a, _ in c]):
            groups.setdefault(kinds(t), []).append(name)
    return "; ".join(f"{' and '.join([', '.join(v[:-1]), v[-1]] if len(v) > 1 else v)}: {k}" for k, v in groups.items())


def canon(c):
    """the same condition with the unknowns named τ, σ, υ in the order in which they come"""
    names = {}
    return [(a, re.sub(r"[τσυ]", lambda m: names.setdefault(m[0], "τσυ"[len(names)]), b)) for a, b in c]


def tables(table, defs, remarks):
    said = {}
    for x in remarks:
        for n in x["on"]:
            said.setdefault(n, []).append(f"{x['quote']} ({x['page']})")
    out, apart = {}, occurrences()
    for ch in ("63", "64", "65"):
        lines = ["| No. | p. | As printed | It can be read just when | Sides that ask for something else | True | PM on this |",
                 "|---|---|---|---|---|---|---|"]
        for r in table:
            if r["number"].startswith(ch):
                lines.append(f"| ✱{r['number']} | {r['page']} | {show(from_body(r['body']))} | {read_when(r, apart)} | {sides(r)} | "
                             f"{GROUND[r['ground']]} | {'; '.join(said.get(r['number'], []))} |")
        out[ch] = "\n".join(lines)
    book = printed()
    lines = ["| No. | p. | As printed | Kind of the thing defined | Kinds of the letters | PM on this |",
             "|---|---|---|---|---|---|"]
    for d in defs:
        lines.append(f"| ✱{d['number']} | {d['page']} | {show(book[d['number']][1])} | {d['value']} | {kinds(d['letters'])} | "
                     f"{'; '.join(said.get(d['number'], []))} |")
    out["df"] = "\n".join(lines)
    return out


def render():
    table, defs = rows(), definitions()
    remarks = json.loads(REMARKS.read_text(encoding="utf-8"))
    text = PAGE.read_text(encoding="utf-8")
    for name, t in tables(table, defs, remarks).items():
        a, b = f"<!-- BEGIN GENERATED {name} by scripts/significance_table.py -->", f"<!-- END GENERATED {name} -->"
        i, j = text.index(a) + len(a), text.index(b)
        text = text[:i] + "\n\n" + t + "\n\n" + text[j:]
    return text, errors(table, defs)


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        sys.exit(__doc__)
    text, bad = render()
    for x in bad:
        print(x)
    if sys.argv[1:]:
        if text != PAGE.read_text(encoding="utf-8"):
            bad.append("page")
            print("docs/SIGNIFICANCE_63_65.md is not up to date: run python3 scripts/significance_table.py")
        else:
            print("docs/SIGNIFICANCE_63_65.md is up to date")
    else:
        PAGE.write_text(text, encoding="utf-8")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()

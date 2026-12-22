#!/usr/bin/env python3
"""List of PM Vol I's numbered items, by range and category, from data/vol1.jsonl: writes data/vol1_items.json,
the denominator of docs/PROGRESS.md and docs/FORMALIZATION_COMPARISON.md.
Categories: Df, Pp, rule/prose (stated in words, neither Df nor Pp; ✱1–✱14 only), assertion.

Usage: python3 scripts/vol1_items.py"""
import collections, json, pathlib

root = pathlib.Path(__file__).resolve().parent.parent


def rng(c):
    if c == 1: return "1"
    if 2 <= c <= 5: return "2-5"
    if c == 9: return "9"
    if c == 10: return "10"
    if 11 <= c <= 14: return "11-14"
    if 20 <= c <= 56: return "20-56"
    return "60-97"


# items whose category does not follow from their row of vol1.jsonl: PM marks ✱1·11 and ✱11·07 Pp, derives ✱3·03, a
# rule stated in words, and heads ✱9·131 "Definition"
CATEGORY = {"*1.11": "Pp", "*3.03": "rule/prose", "*9.131": "Df", "*11.07": "Pp"}
# items that vol1.jsonl has no row for, each placed after the item it follows; every page read on the 1910 scan
# - scripts/parse_vol1.py does not read the label: ✱24·51 (p. 239; its label in the transcription is `*24*51`), and
#   ✱40·81 (p. 330) and ✱71·341 (p. 455), whose labels are not in bold. The Dem.s of ✱24·51 and ✱40·81 are in
#   vol1.jsonl's rows for the items before them
# - the label is that of another item: ✱93·12 (p. 610) and ✱93·2 (p. 611) are labelled `*92·12` and `*92·2` in the
#   transcription, where the print has the right numbers; ✱96·31 (p. 644) is labelled ✱95·31 in the print itself, between
#   ✱96·303 and ✱96·311, and the Dem. of ✱96·32 cites it (✱96·301·31 there is
#   ✱96·301 and ✱96·31)
MISSING = {"*24.5": {"id": "*24.51", "range": "20-56", "chapter": 24, "page": 239, "cat": "assertion"},
           "*40.8": {"id": "*40.81", "range": "20-56", "chapter": 40, "page": 330, "cat": "assertion"},
           "*71.34": {"id": "*71.341", "range": "60-97", "chapter": 71, "page": 455, "cat": "assertion"},
           "*93.118": {"id": "*93.12", "range": "60-97", "chapter": 93, "page": 610, "cat": "assertion"},
           "*93.132": {"id": "*93.2", "range": "60-97", "chapter": 93, "page": 611, "cat": "assertion"},
           "*96.303": {"id": "*96.31", "range": "60-97", "chapter": 96, "page": 644, "cat": "assertion"}}
# a row of vol1.jsonl for a number that PM does not have: the statement in it is that of ✱93·2 (above)
NOT_IN_PM = {"*92.2"}
# rows out of place, and the item each follows in PM: the parser kept the statement of ✱93·12 for ✱92·12 and that of
# ✱96·31 for ✱95·31, and of ✱52·46 and ✱72·32 it finds only the quotation in the chapter's summary (their labels on
# p. 366 and p. 468 have no asterisk and `*72*32`)
PLACE = {"*52.46": "*52.45", "*72.32": "*72.312", "*92.12": "*92.113", "*95.31": "*95.305"}
# pages that vol1.jsonl has wrong; every page here was read on the 1910 scan
PAGE = {
    # the four items out of place
    "*52.46": 366, "*72.32": 468, "*92.12": 602, "*95.31": 630,
    # the transcription's mark for the new page stands before the last item of the old one
    "*11.71": 166, "*21.112": 213, "*34.5": 274, "*37.12": 296, "*37.352": 302, "*63.05": 421, "*63.152": 422,
    "*63.32": 424, "*65.16": 435, "*71.331": 454, "*83.12": 532, "*83.52": 534, "*88.371": 565, "*91.52": 595,
    "*91.546": 596, "*92.312": 605, "*96.342": 645, "*97.32": 660, "*97.53": 665,
    # the transcription has no mark for p. 374 or for p. 487
    **dict.fromkeys(("*53.601", "*53.602", "*53.603", "*53.604", "*53.61", "*53.611", "*53.612", "*53.613", "*53.614",
                     "*53.615"), 374),
    **dict.fromkeys(("*73.8", "*73.801", "*73.802", "*73.81", "*73.811"), 487)}

out, held = [], {}
for line in open(root / "data/vol1.jsonl", encoding="utf-8"):
    r = json.loads(line)
    s, i = r["statement"], r["id"]
    if i in NOT_IN_PM: continue
    if i in CATEGORY: cat = CATEGORY[i]
    elif r["is_def"] or "\\text{Df" in s: cat = "Df"
    elif r["is_pp"] or "\\text{Pp" in s: cat = "Pp"
    elif "vdash" not in s and r["chapter"] <= 14: cat = "rule/prose"
    else: cat = "assertion"
    o = {"id": i, "range": rng(r["chapter"]), "chapter": r["chapter"], "page": PAGE.get(i, r["page"]), "cat": cat}
    if i in PLACE: held[PLACE[i]] = o
    else: out.append(o)
    if i in MISSING:
        out.append(MISSING[i])
for after, o in held.items():
    out.insert(next(k for k, x in enumerate(out) if x["id"] == after) + 1, o)

with open(root / "data/vol1_items.json", "w", encoding="utf-8") as f:
    f.write("[\n" + ",\n".join(json.dumps(o, ensure_ascii=False) for o in out) + "\n]\n")
C = collections.defaultdict(collections.Counter)
for o in out: C[o["range"]][o["cat"]] += 1
for k in ["1", "2-5", "9", "10", "11-14", "20-56", "60-97"]:
    print(k, dict(C[k]), sum(C[k].values()))
print("items", len(out), dict(collections.Counter(o["cat"] for o in out)))

"""The roadmap's charts and generated text equal what data/roadmap.json gives, and the charts pass check_svg.py.

The roadmap is written once, as data, and drawn and listed from it by scripts/roadmap_chart.py: the SVG
charts in docs/roadmap/ (each a light and a dark file), the overview of README.md, and the tables,
milestones, charts and lists of docs/ROADMAP.md (the text between `<!-- generated:… -->` markers), with the counts its notes cite read
from docs/PROGRESS.md, docs/PM_CLAIMS.md and data/star9f_ledger.json. A hand edit of any of them, or a
change to the data or to those counts without regenerating, would let the files drift apart.

Here `roadmap_chart.py --check` regenerates everything in memory and fails if a committed file differs, or
if docs/roadmap/ holds a chart the data does not give; and scripts/check_svg.py checks every committed chart
on its own terms (well-formed XML, one theme of a light and dark pair with no media query, a background that
suits the theme, the two files of a pair differing only in colour, no scripts or external references, no
text outside the image, no two texts overlapping, with width estimates independent of the drawing code's).

Dependencies are also stated in words in docs/ROADMAP.md ("the second stage gates pm.mm beyond ✱5", "are
helped by the finite core"). `roadmap_chart.prose_deps_errors` reads every sentence of the page's hand-written
prose: each one that uses a gate word (needs, gates, waits for, requires, ...) or a soft word (helps,
benefits) must end with a `<!-- deps: ... -->` comment naming its dependencies as task ids; each `gates`
pair must be a hard dependency in the data, each `helps` pair a soft one, each `not` pair no hard one; and
gate wording may carry only gates clauses, soft wording only helps clauses. The mutation tests below change
the page's own wording and annotations and check that the check fails, so that prose cannot say "gated by"
where the graph has "helped by", or the reverse, or name an edge the graph does not have.

Every row of docs/PM_CLAIMS.md belongs to exactly one task, through the task's `claims`, and a task with
claims is done exactly when every claim it covers is checked (`roadmap_chart.claims_errors`). The tests
below check that the data meets both rules, and that a claim left out, given to two tasks, unknown, open in
a done task, or checked throughout a task that is not done, makes the check fail.
"""
import copy
import json
import os
import pathlib
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run

sys.path.insert(0, str(ROOT / "scripts"))
import roadmap_chart  # noqa: E402

CHARTS = ROOT / "docs" / "roadmap"
PAGE = ROOT / "docs" / "ROADMAP.md"


def mutated(old, new):
    """docs/ROADMAP.md with its one occurrence of `old` replaced by `new`."""
    text = PAGE.read_text(encoding="utf-8")
    assert text.count(old) == 1, f"expected one occurrence of {old!r}"
    return text.replace(old, new)


class Roadmap(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        _, cls.leaves, _ = roadmap_chart.load()

    def errors(self, text):
        return roadmap_chart.prose_deps_errors(text, self.leaves)

    def assertFails(self, text, fragment):
        errs = self.errors(text)
        self.assertTrue(any(fragment in e for e in errs), f"expected an error with {fragment!r}, got {errs}")

    def test_generated_files_are_up_to_date(self):
        code, out = run([sys.executable, "scripts/roadmap_chart.py", "--check"], timeout=300)
        self.assertEqual(code, 0, out)
        self.assertIn("up to date", out)

    def test_charts_pass_the_independent_check(self):
        svgs = sorted(str(p.relative_to(ROOT)) for p in CHARTS.glob("*.svg"))
        self.assertTrue(svgs, "no charts in docs/roadmap/")
        code, out = run([sys.executable, "scripts/check_svg.py", *svgs], timeout=300)
        self.assertEqual(code, 0, out)
        self.assertEqual(out.count("ok   "), len(svgs), out)
        names = sorted({p.name.rsplit("-", 1)[0] for p in CHARTS.glob("*.svg")})
        self.assertEqual(sorted(p.name for p in CHARTS.glob("*.svg")),
                         sorted(f"{n}-{t}.svg" for n in names for t in ("light", "dark")))
        for p in CHARTS.glob("*.svg"):
            self.assertNotIn("@media", p.read_text(encoding="utf-8"), p.name)

    def test_check_svg_fails_on_a_planted_fault(self):
        """check_svg.py itself: a media query, a missing partner, a light background in a dark file, texts
        that differ between the two files of a pair, and a mark that differs in one file of a pair only (a
        box's width, an arrow removed, an arrowhead's shape moved out of its <marker>, which leaves the same
        elements in the same order, and a text "A" moved from before its child <tspan>B</tspan> to after it,
        which leaves the same text and the same child) each fail it; the unchanged pairs pass, and so does a
        pair with that text and child in the same order in both files. Named alone, the dark file of a
        pair is compared with its light file the same: a pair with a box wider in its dark file fails, the
        unchanged pair passes."""
        import tempfile
        light = (CHARTS / "overview-light.svg").read_text(encoding="utf-8")
        dark = (CHARTS / "overview-dark.svg").read_text(encoding="utf-8")
        deps_light = (CHARTS / "deps-light.svg").read_text(encoding="utf-8")
        deps_dark = (CHARTS / "deps-dark.svg").read_text(encoding="utf-8")
        bg_dark = re.search(r"\.bg\{fill:(#[0-9a-f]{6})\}", dark).group(1)
        bg_light = re.search(r"\.bg\{fill:(#[0-9a-f]{6})\}", light).group(1)
        card = re.search(r'<rect x="[\d.]+" y="[\d.]+" width="([\d.]+)" height="[\d.]+" rx="6" class="card"/>', dark)
        wider = dark[:card.start(1)] + f"{float(card.group(1)) + 6:.1f}" + dark[card.end(1):]
        arrow = re.search(r'<path d="[^"]*" class="edge" marker-end="url\(#ah\)"/>\n', deps_dark)
        no_arrow = deps_dark[:arrow.start()] + deps_dark[arrow.end():]
        # the arrowhead's <path/> after its </marker>: the same elements, attributes and order, another parent
        head = re.search(r'(<marker id="ah"[^>]*>)(<path [^>]*/>)(</marker>)', deps_dark)
        unnested = deps_dark[:head.start()] + head.group(1) + head.group(3) + head.group(2) + deps_dark[head.end():]

        # a text with a child element, added to both files: "AB" in each, or "AB" in one and "BA" in the other,
        # where the text direct in <text> and the child are the same and only their order differs
        def with_text(svg, inner):
            return svg.replace("</svg>", f'<text x="2" y="3" font-size="2">{inner}</text>\n</svg>', 1)
        ab, ba = "A<tspan>B</tspan>", "<tspan>B</tspan>A"
        faults = {
            "a media query": (light.replace("</style>", "@media (prefers-color-scheme: dark) {}\n</style>"), dark),
            "a light background in the dark file": (light, dark.replace(f".bg{{fill:{bg_dark}}}", f".bg{{fill:{bg_light}}}")),
            "texts differing in a pair": (light, dark.replace(">Roadmap<", ">Road map<", 1)),
            "a missing partner": (light, None),
            "a box wider in one file of a pair": (light, wider),
            "an arrow removed in one file of a pair": (deps_light, no_arrow),
            "a marker's shape out of its marker in one file of a pair": (deps_light, unnested),
            "a text after its child element in one file of a pair": (with_text(light, ab), with_text(dark, ba)),
        }
        for what, (lt, dk) in {**faults, "the overview as drawn": (light, dark),
                               "the dependency view as drawn": (deps_light, deps_dark),
                               "a text before its child element in both files": (with_text(light, ab),
                                                                                 with_text(dark, ab))}.items():
            with self.subTest(what), tempfile.TemporaryDirectory() as d:
                (pathlib.Path(d) / "x-light.svg").write_text(lt, encoding="utf-8")
                if dk is not None:
                    (pathlib.Path(d) / "x-dark.svg").write_text(dk, encoding="utf-8")
                files = [str(p) for p in sorted(pathlib.Path(d).glob("*.svg"))]
                code, out = run([sys.executable, "scripts/check_svg.py", *files])
                self.assertEqual(code, 1 if what in faults else 0, f"{what}: {out}")
                if what.startswith(("a box", "an arrow", "a marker", "a text after")):
                    self.assertIn("differ in more than colour", out)
        for what, dk, expect in [("a box wider in the dark file", wider, 1), ("the pair as drawn", dark, 0)]:
            with self.subTest(f"the dark file alone: {what}"), tempfile.TemporaryDirectory() as d:
                (pathlib.Path(d) / "x-light.svg").write_text(light, encoding="utf-8")
                (pathlib.Path(d) / "x-dark.svg").write_text(dk, encoding="utf-8")
                code, out = run([sys.executable, "scripts/check_svg.py", str(pathlib.Path(d) / "x-dark.svg")])
                self.assertEqual(code, expect, f"{what}: {out}")
                self.assertIn("differ in more than colour" if expect else "differs from its pair only in colour",
                              out)

    def test_dependencies_stated_in_the_prose_match_the_data(self):
        text = PAGE.read_text(encoding="utf-8")
        self.assertEqual(self.errors(text), [])
        notes = [n for _, n in roadmap_chart.prose_sentences(text) if n is not None]
        self.assertGreater(sum("gates" in n for n in notes), 10, "too few gates annotations; is the parser reading the page?")
        self.assertTrue(any("helps" in n for n in notes), "no helps annotation on the page")

    def test_every_dependency_item_states_its_gates(self):
        text = PAGE.read_text(encoding="utf-8")
        section = text.split("### Waits for a dependency", 1)[1].split("\n### ", 1)[0]
        items = re.split(r"\n(?=- \*\*)", section)[1:]
        self.assertTrue(items, "no items under 'Waits for a dependency'")
        for item in items:
            self.assertRegex(item, r"<!-- deps: gates ", f"item without a gates annotation: {item[:60]!r}")

    # Mutations of the page: each must make the check fail.

    def test_helped_by_changed_to_gated_by_fails(self):
        self.assertFails(mutated("are helped by the finite core", "are gated by the finite core"),
                         "a helps clause, but no soft word")

    def test_helped_by_changed_to_gated_by_with_its_annotation_fails(self):
        # The finding that started this test: the core (adq-2) was said to gate ✱8 and Appendix A (e2-8a),
        # where the data makes it a soft dependency only.
        text = mutated("are helped by the finite core", "are gated by the finite core")
        text = text.replace("v1-9-14 > e2-c; helps adq-2 > e2-8a", "v1-9-14 > e2-c; adq-2 > e2-8a")
        self.assertFails(text, "says adq-2 gates e2-8a, but adq-2 is not a hard dependency of e2-8a")

    def test_gates_changed_to_helps_fails(self):
        self.assertFails(mutated("first-order core) gates pm.mm", "first-order core) helps pm.mm"),
                         "but the annotation has no helps clause")

    def test_does_not_gate_changed_to_gates_fails(self):
        self.assertFails(mutated("but does not gate it", "but gates it"), "but the annotation has no gates clause")

    def test_an_annotation_naming_an_edge_the_data_does_not_have_fails(self):
        self.assertFails(mutated("gates v1-rep > v1-both", "gates v1-both > v1-rep"),
                         "says v1-both gates v1-rep, but v1-both is not a hard dependency of v1-rep")
        self.assertFails(mutated("gates v1-rep > v1-both", "gates v1-rep > v1-nonesuch"),
                         "names an unknown task")
        self.assertFails(mutated("helps adq-2 > e2-8a; not", "helps v1-9eq > e2-8a; not"),
                         "says v1-9eq helps e2-8a, but v1-9eq is not a soft dependency of e2-8a")

    # PM's claims: every row of docs/PM_CLAIMS.md belongs to exactly one task.

    def claims_fail(self, leaves, fragment):
        errs = roadmap_chart.claims_errors(leaves, roadmap_chart.claim_rows())
        self.assertTrue(any(fragment in e for e in errs), f"expected an error with {fragment!r}, got {errs}")

    def test_every_claim_is_covered_by_exactly_one_task(self):
        rows = roadmap_chart.claim_rows()
        self.assertGreater(len(rows), 70, "too few rows; is the parser reading PM_CLAIMS.md?")
        owners = {c: [lid for lid, lf in self.leaves.items() if c in lf.get("claims", [])] for c in rows}
        self.assertEqual({c: o for c, o in owners.items() if len(o) != 1}, {})
        self.assertEqual(roadmap_chart.claims_errors(self.leaves, rows), [])
        for lid, lf in self.leaves.items():
            if lf.get("claims"):
                checked = all(roadmap_chart.CHECKED.fullmatch(rows[c]) for c in lf["claims"])
                self.assertEqual(lf["status"] == "done", checked, lid)

    def test_a_claim_covered_by_no_task_fails(self):
        leaves = copy.deepcopy(self.leaves)
        leaves["cl-E"]["claims"].remove("E3")
        self.claims_fail(leaves, "claims covered by no task: E3")

    def test_a_claim_covered_by_two_tasks_fails(self):
        leaves = copy.deepcopy(self.leaves)
        leaves["v1-ord"]["claims"].append("B4")
        self.claims_fail(leaves, "claim B4 is covered by more than one task")

    def test_an_unknown_claim_fails(self):
        leaves = copy.deepcopy(self.leaves)
        leaves["cl-E"]["claims"].append("E99")
        self.claims_fail(leaves, "claim E99 is not a row of PM_CLAIMS.md")

    def test_a_done_task_with_an_open_claim_fails(self):
        leaves = copy.deepcopy(self.leaves)
        leaves["cl-E"]["claims"].remove("E7")
        leaves["cl-done"]["claims"].append("E7")
        self.claims_fail(leaves, "cl-done: done, but claims E7 are not checked")

    def test_a_task_whose_claims_are_all_checked_must_be_done(self):
        leaves = copy.deepcopy(self.leaves)
        leaves["v1-ext"]["status"] = "in progress"
        self.claims_fail(leaves, "v1-ext: every claim it covers is checked")

    # Work tracked on another board ("tracked_elsewhere"): kept as it was, linked from one address.

    def test_tracked_elsewhere_is_kept_as_it_moved(self):
        """The group and the two milestones that moved are, field for field, those of the commit they were
        copied from (e17bcd9), so no state was changed in moving them; they are not tasks or milestones here."""
        import json
        import subprocess
        old = json.loads(subprocess.run(["git", "show", "e17bcd9:data/roadmap.json"], cwd=ROOT, capture_output=True,
                                        text=True, check=True).stdout)
        now = json.loads((ROOT / "data" / "roadmap.json").read_text(encoding="utf-8"))
        te = now["tracked_elsewhere"]
        self.assertEqual([e["group"] for e in te["groups"]], [g for g in old["groups"] if g["id"] == "under"])
        self.assertEqual([e["milestone"] for e in te["milestones"]],
                         [m for m in old["milestones"] if m["id"] in ("ms-kernel", "ms-fragment-zf")])
        self.assertEqual([m["id"] for m in now["milestones"]], ["ms-vol1", "ms-vol2", "ms-vol3", "ms-ed1"])
        self.assertNotIn("under", [g["id"] for g in now["groups"]])
        moved = [lf for e in te["groups"] for sg in e["group"]["subgroups"] for lf in sg["leaves"]]
        self.assertEqual(sorted(lf["status"] for lf in moved), ["done"] * 2 + ["not started"] * 21)

    def test_the_board_address_is_given_once(self):
        text = (ROOT / "data" / "roadmap.json").read_text(encoding="utf-8")
        te = roadmap_chart.elsewhere(roadmap_chart.load()[0])
        self.assertEqual(text.count("proof-checking-across-foundations/blob/"), 1)
        for anchor in [e["anchor"] for e in te["groups"]] + [e["other_tasks_anchor"] for e in te["groups"]] + \
                [e["anchor"] for e in te["milestones"]]:
            self.assertEqual(text.count(f'"{anchor}"'), 1, anchor)

    def test_every_moved_task_is_linked_to_its_place(self):
        d, leaves, _ = roadmap_chart.load()
        te = roadmap_chart.elsewhere(d)
        page = PAGE.read_text(encoding="utf-8")
        section = page.split("### Tracked elsewhere", 1)[1].split("\n## ", 1)[0]
        for e in te["groups"]:
            for sg in e["group"]["subgroups"]:
                for lf in sg["leaves"]:
                    anchors = [m["anchor"] for m in te["milestones"] if lf["id"] in m["milestone"]["reached_by"]]
                    row = next(l for l in section.splitlines() if l.startswith(f"| {lf['name']} |"))
                    for a in anchors or [e["other_tasks_anchor"]]:
                        self.assertIn(te["base"] + a, row, lf["id"])
            readme = (ROOT / "README.md").read_text(encoding="utf-8")
            self.assertIn(te["base"] + e["anchor"], readme)
        for lid in roadmap_chart.MOVED:
            self.assertNotIn(lid, [x for g in d["groups"] for sg in g["subgroups"] for x in
                                   [lf["id"] for lf in sg["leaves"]]])

    def test_tracked_elsewhere_gives_status_and_what_is_built_here(self):
        """The section on the work tracked elsewhere gives each moved task's status as it was kept (a column
        of the table, and the counts), and says what this repository builds of it (`kept_here`)."""
        d, _, _ = roadmap_chart.load()
        te = roadmap_chart.elsewhere(d)
        section = PAGE.read_text(encoding="utf-8").split("### Tracked elsewhere", 1)[1].split("\n## ", 1)[0]
        # only what stays true whether or not metamath/pm.mm is there; the export's status is pinned by
        # test_metamath_export_sentence_follows_the_tree, which follows the tree
        self.assertIn("Their status, as kept when they moved: 2 done, 21 not started.", section)
        for e in te["groups"]:
            self.assertIn(e["kept_here"], section)
            for lf in [lf for sg in e["group"]["subgroups"] for lf in sg["leaves"]]:
                row = next(l for l in section.splitlines() if l.startswith(f"| {lf['name']} |"))
                self.assertEqual(row.split(" | ")[1], lf["status"], lf["id"])

    def test_metamath_export_sentence_follows_the_tree(self):
        """The sentence that this repository has no Metamath export (`kept_here`, and docs/ROADMAP.md, which
        is generated from it) is there exactly when metamath/pm.mm is not: the test passes with no pm.mm and
        the sentence, or with pm.mm and no such sentence. metamath/pm.mm is in the repository, so the sentence
        must be absent, and it cannot come back unnoticed. This is the one test of the export's current
        status; the other tests of the section pin only what stays true whether or not the export is there."""
        claim = "this repository has no Metamath export"
        sentence = ("As of 2026-11-29 this repository has no Metamath export; one is being built on an "
                    "unmerged branch (directly from the Lean derivations of ✱1–✱5; the rows below that build "
                    "pm.mm from a finite core are the plan as it stood when the work moved), and checking it "
                    "with Metamath verifiers is tracked on the other board.")
        te = roadmap_chart.elsewhere(roadmap_chart.load()[0])
        in_data = [e["anchor"] for e in te["groups"] if claim in e.get("kept_here", "")]
        page = PAGE.read_text(encoding="utf-8")
        in_page = claim in page
        if (ROOT / "metamath" / "pm.mm").exists():
            self.assertFalse(in_data or in_page,
                             "metamath/pm.mm is in the repository, but data/roadmap.json "
                             f"(tracked_elsewhere, kept_here) or docs/ROADMAP.md still says \"{claim}\": "
                             "the sentence must be updated, and docs/ROADMAP.md regenerated")
        else:
            self.assertTrue(in_data and in_page,
                            "metamath/pm.mm is not in the repository, so data/roadmap.json "
                            f"(tracked_elsewhere, kept_here) and docs/ROADMAP.md must say \"{claim}\"")
            section = page.split("### Tracked elsewhere", 1)[1].split("\n## ", 1)[0]
            self.assertIn(sentence, section)

    def test_no_field_that_nothing_reads(self):
        """The groups of this plan carry no "tagline", which nothing drew or listed (the moved group keeps its
        own, as it moved)."""
        d = roadmap_chart.load()[0]
        self.assertEqual([g["id"] for g in d["groups"] if "tagline" in g], [])

    def test_companions_are_given_once(self):
        """README.md's line on the companion repositories is generated from data/roadmap.json ("companions"),
        the board's repository is the one tracked_elsewhere's address is on, and every link of README.md to
        a companion's repository uses the address the data gives."""
        d = json.loads((ROOT / "data" / "roadmap.json").read_text(encoding="utf-8"))
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        line = readme.split("<!-- generated:readme-companions:start -->\n", 1)[1].split("\n", 1)[0]
        boards = [c for c in d["companions"] if c.get("board")]
        self.assertEqual(len(boards), 1)
        self.assertTrue(d["tracked_elsewhere"]["base"].startswith(boards[0]["url"] + "/blob/"))
        for c in d["companions"]:
            self.assertIn(f"[**{c['name']}**]({c['url']})", line)
            name = c["url"].rstrip("/").rsplit("/", 1)[1]
            for url in re.findall(r"https://github\.com/[\w.-]+/" + re.escape(name) + r"(?=[)/#])", readme):
                self.assertEqual(url, c["url"])

    def test_a_task_here_cannot_need_a_task_tracked_elsewhere(self):
        d, leaves, _ = roadmap_chart.load()
        here = copy.deepcopy(roadmap_chart.here(leaves))
        moved = {k: v for k, v in leaves.items() if k in roadmap_chart.MOVED}
        here["x-ml-1"]["hard_deps"] = ["sm-2"]
        with self.assertRaises(SystemExit) as cm:
            roadmap_chart.validate(d, here, moved)
        self.assertIn("x-ml-1: hard_deps sm-2 is tracked elsewhere", str(cm.exception))

    def test_a_dependency_sentence_without_an_annotation_fails(self):
        self.assertFails(mutated("<!-- deps: gates v1-rep > v1-both -->", ""), "has no deps annotation")
        self.assertFails("A needs B, and C is helped by D.\n", "has no deps annotation")


if __name__ == "__main__":
    unittest.main()

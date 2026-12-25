"""CITATION.cff gives the newest version of the record and its date, as CHANGELOG.md's newest versioned release.

The record carries a version from 1.0.0 on (CHANGELOG.md states the rule: major when a claim is withdrawn,
minor for new results, patch for wording). CITATION.cff copies the newest one; a release that bumps one file
and not the other fails here. Versions only increase up the page, the dated releases are in order, every
release above the oldest versioned one carries a version, and every heading that names a date or a version
is a release heading of the form that this test and scripts/progress.py read ("## YYYY-MM-DD" or
"## X.Y.Z — YYYY-MM-DD", with an em dash), so that no release is left out unread. A heading may be indented
by up to three spaces, as in Markdown, and is read the same. Each check is a function (`citation_errors`,
`order_errors`), run on the files as they are and, with a defect planted, on a copy: the negative tests
exercise the same check as the positive ones.
"""
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

# a release heading, indented by up to three spaces as a Markdown heading may be
RELEASE = re.compile(r"^ {0,3}## (?:(\d+)\.(\d+)\.(\d+) — )?(\d{4}-\d{2}-\d{2})[ \t]*$", re.M)
# a second-level heading that names a date or a version, indented the same way
RELEASE_LIKE = re.compile(r"^ {0,3}##[ \t]+.*(?:\d{4}-\d{2}-\d{2}|\d+\.\d+\.\d+)", re.M)


def releases(text):
    return [(tuple(int(x) for x in m[:3]) if m[0] else None, m[3]) for m in RELEASE.findall(text)]


def citation_errors(changelog, cff):
    """Why CITATION.cff does not give CHANGELOG.md's newest versioned release and its date ([] if it does)."""
    versioned = [(v, d) for v, d in releases(changelog) if v]
    if not versioned:
        return ["CHANGELOG.md has no versioned release"]
    version, day = versioned[0]
    errs = []
    if not re.search(r'(?m)^version: "%s"$' % re.escape(".".join(map(str, version))), cff):
        errs.append(f"CITATION.cff's version is not {'.'.join(map(str, version))}")
    if not re.search(r'(?m)^date-released: "%s"$' % re.escape(day), cff):
        errs.append(f"CITATION.cff's date-released is not {day}")
    return errs


def fields(cff):
    """The top-level fields of CITATION.cff, name -> its lines: a name at the left margin, up to the next one. A
    field that a join of two texts has put at the end of another's line is not one. No YAML library is needed."""
    out, name = {}, None
    for line in cff.splitlines():
        m = re.match(r"([A-Za-z][A-Za-z-]*):(?= |$)", line)
        if m:
            name = m[1]
            out[name] = []
        if name and not line.startswith("#"):
            out[name].append(line)
    return out


def field_errors(cff):
    """Why CITATION.cff has not its title, authors, version and date as fields of their own ([] if it has)."""
    f = fields(cff)
    errs = [f"CITATION.cff has no field {k}" for k in ("cff-version", "title", "abstract", "authors", "version", "date-released") if k not in f]
    if not re.search(r"(?m)^\s+- family-names: \S", "\n".join(f.get("authors", []))):
        errs.append("CITATION.cff's authors have no family name")
    errs += [f"CITATION.cff's {k} holds the name of another field: {line.strip()!r}" for k, lines in f.items() for line in lines[1:]
             if re.search(r"(?:^|\s)(?:authors|title|version|date-released|abstract|license|keywords|repository-code):(?:\s|$)", line)]
    return errs


def order_errors(changelog):
    """Why CHANGELOG.md's release headings are not in order ([] if they are)."""
    errs = [f"a heading names a date or a version but is not a release heading of the form read: "
            f"{changelog[m.start():].split(chr(10), 1)[0]!r}"
            for m in RELEASE_LIKE.finditer(changelog) if not RELEASE.match(changelog, m.start())]
    rel = releases(changelog)
    dates = [d for _, d in rel]
    if dates != sorted(dates, reverse=True):
        errs.append("dated releases are not newest first")
    versions = [v for v, _ in rel if v]
    if versions != sorted(set(versions), reverse=True):
        errs.append("versions do not decrease down the page")
    # every release from the top down to the oldest versioned one carries a version
    last = max((k for k, (v, _) in enumerate(rel) if v), default=None)
    if last is not None and not all(v for v, _ in rel[:last + 1]):
        errs.append("a dated-only release above a versioned one")
    return errs


def planted(changelog, heading_lines):
    """CHANGELOG.md with release headings (each with one item) put above its newest release, found by the
    release matcher however it is indented."""
    first = RELEASE.search(changelog).start()
    return changelog[:first] + "".join(f"{h}\n\n- planted\n\n" for h in heading_lines) + changelog[first:]


class RecordVersion(unittest.TestCase):
    def setUp(self):
        self.changelog = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
        self.cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")

    def test_the_rule_is_stated(self):
        text = " ".join(self.changelog.split())
        for phrase in ("**major** when a claim is withdrawn", "**minor** for new results",
                       "**patch** for wording that changes no figure and no claim"):
            self.assertIn(phrase, text)

    def test_citation_gives_the_newest_version(self):
        self.assertEqual(citation_errors(self.changelog, self.cff), [])

    def test_citation_has_its_fields(self):
        """title, authors, version and date-released are fields of their own; with authors at the end of the abstract's
        last line, as a join of two texts once left it, the check fails."""
        self.assertEqual(field_errors(self.cff), [])
        joined = self.cff.replace("\nauthors:", " authors:", 1)
        self.assertNotEqual(joined, self.cff)
        self.assertTrue(field_errors(joined))
        self.assertTrue(field_errors(self.cff.replace('\nversion: "', '\nversoin: "', 1)))

    def test_citation_is_yaml(self):
        """A YAML library, where there is one, reads the same fields."""
        try:
            import yaml
        except ImportError:
            self.skipTest("no YAML library here; test_citation_has_its_fields reads the file without one")
        data = yaml.safe_load(self.cff)
        self.assertEqual(set(data), set(fields(self.cff)))
        self.assertTrue(data["title"] and data["abstract"])
        self.assertTrue(data["authors"][0]["family-names"])
        self.assertEqual(citation_errors(self.changelog, f'version: "{data["version"]}"\ndate-released: "{data["date-released"]}"\n'), [])

    def test_a_mismatch_fails(self):
        """The same check fails on a CITATION.cff whose version or date differs, and on a newer versioned
        release that CITATION.cff was not updated for, its heading at the margin or indented by one to three
        spaces (a Markdown heading all the same)."""
        self.assertTrue(citation_errors(self.changelog, self.cff.replace('version: "', 'version: "9', 1)))
        self.assertTrue(citation_errors(self.changelog, self.cff.replace('date-released: "', 'date-released: "1', 1)))
        for indent in ("", " ", "   "):
            with self.subTest(indent=len(indent)):
                self.assertTrue(citation_errors(planted(self.changelog, [f"{indent}## 99.0.0 — 2099-01-01"]),
                                                self.cff))

    def test_versions_and_dates_in_order(self):
        self.assertEqual(order_errors(self.changelog), [])

    def test_a_disorder_fails(self):
        """The same check fails on each defect planted above the newest release: a dated-only release between
        two versioned ones (which a check of the releases above the newest versioned one alone would pass), a
        heading with a hyphen where the em dash goes (also indented by a space), a date out of order, and a
        version that does not increase."""
        newest = [(v, d) for v, d in releases(self.changelog) if v][0][0]
        up = ".".join(map(str, (newest[0], newest[1] + 1, 0)))
        for what, headings, fragment in [
            ("dated-only between versioned", [f"## {up} — 2099-01-02", "## 2099-01-01"], "dated-only release"),
            ("a hyphen for the em dash", [f"## {up} - 2099-01-01"], "not a release heading"),
            ("an indented hyphen for the em dash", [f" ## {up} - 2099-01-01"], "not a release heading"),
            ("a date out of order", ["## 1900-01-01"], "not newest first"),
            ("a version that does not increase", ["## 0.0.1 — 2099-01-01"], "do not decrease"),
        ]:
            with self.subTest(what):
                errs = order_errors(planted(self.changelog, headings))
                self.assertTrue(any(fragment in e for e in errs), errs)


if __name__ == "__main__":
    unittest.main()

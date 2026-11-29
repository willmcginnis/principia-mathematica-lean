"""CITATION.cff gives the newest version of the record and its date, as CHANGELOG.md's newest versioned release.

The record carries a version from 1.0.0 on (CHANGELOG.md states the rule: major when a claim is withdrawn,
minor for new results, patch for wording). CITATION.cff copies the newest one; a release that bumps one file
and not the other fails here. Versions only increase down the page, and the dated releases are in order.
"""
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

RELEASE = re.compile(r"^## (?:(\d+)\.(\d+)\.(\d+) — )?(\d{4}-\d{2}-\d{2})[ \t]*$", re.M)


def releases(text):
    return [(tuple(int(x) for x in m[:3]) if m[0] else None, m[3]) for m in RELEASE.findall(text)]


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
        versioned = [(v, d) for v, d in releases(self.changelog) if v]
        self.assertTrue(versioned, "CHANGELOG.md has no versioned release")
        version, day = versioned[0]
        self.assertRegex(self.cff, r'(?m)^version: "%s"$' % re.escape(".".join(map(str, version))))
        self.assertRegex(self.cff, r'(?m)^date-released: "%s"$' % re.escape(day))

    def test_versions_and_dates_in_order(self):
        rel = releases(self.changelog)
        dates = [d for _, d in rel]
        self.assertEqual(dates, sorted(dates, reverse=True), "dated releases are not newest first")
        versions = [v for v, _ in rel if v]
        self.assertEqual(versions, sorted(set(versions), reverse=True), "versions do not decrease down the page")
        first = next((k for k, (v, _) in enumerate(rel) if v), None)
        self.assertTrue(all(v for v, _ in rel[:first + 1]), "a dated-only release above a versioned one")

    def test_a_mismatch_fails(self):
        bumped = self.cff.replace('version: "', 'version: "9', 1)
        with self.assertRaises(AssertionError):
            self.assertRegex(bumped, r'(?m)^version: "%s"$' % re.escape(
                ".".join(map(str, [v for v, _ in releases(self.changelog) if v][0]))))


if __name__ == "__main__":
    unittest.main()

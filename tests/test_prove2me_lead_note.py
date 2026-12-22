"""The line that opens every Prove2Me description (scripts/prove2me/metadata.py, `lead_note`). It said
"**DRAFT** … it may still change, and every change is dated in the project's change log", which can be
read as saying an entry's statement may change, and promised a dated entry for every change to a
description, though a moderator of the platform may also edit one. On Prove2Me every statement and proof
is immutable. The line must say that the entry's Lean statement is fixed on the platform, promise a dated
entry only for the revisions the project makes, link the change log config.json names, and be quoted as
written in docs/EXPORT_LOG.md. Needs no Lean toolchain.
"""
import importlib.util
import os
import re
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT

sys.path.insert(0, str(ROOT / "scripts" / "prove2me"))  # metadata.py imports export.py from its directory
spec = importlib.util.spec_from_file_location("metadata", ROOT / "scripts" / "prove2me" / "metadata.py")
metadata = importlib.util.module_from_spec(spec)
spec.loader.exec_module(metadata)

LOG = ROOT / "docs" / "EXPORT_LOG.md"


class LeadNote(unittest.TestCase):
    def setUp(self):
        self.cfg = metadata.load_config()
        self.line = metadata.lead_note(self.cfg)

    def test_not_a_draft(self):
        self.assertNotIn("DRAFT", self.line.upper())
        self.assertNotIn("may still change", self.line)

    def test_statement_fixed(self):
        self.assertIn("The Lean statement of this entry is fixed on Prove2Me", self.line)

    def test_dates_only_the_projects_revisions(self):
        self.assertIn("every revision the project makes is dated", self.line)
        self.assertNotIn("every change is dated", self.line)

    def test_links_the_change_log(self):
        self.assertTrue(self.cfg["log_url"].endswith("/docs/EXPORT_LOG.md"), self.cfg["log_url"])
        self.assertIn(f"[change log]({self.cfg['log_url']})", self.line)

    def test_export_log_quotes_it(self):
        text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", self.line)  # the link as its text, as the log quotes it
        self.assertIn(f'"{text}"', LOG.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()

"""scripts/reducibility_map/to_star81_count.py: docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md has its figures and lists; the lists of PM/WithoutRed/TwoSteps/ToStar81.lean have the refuted propositions of ✱60 to ✱73, and every number is in one group."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run

SCRIPT = os.path.join(ROOT, "scripts", "reducibility_map", "to_star81_count.py")


class ToStar81Count(unittest.TestCase):
    def test_groups(self):
        code, out = run([sys.executable, SCRIPT, "--check"])
        self.assertEqual(code, 0, out)
        self.assertIn("all: 1649 | 10 | 1200 | 439 | 411", out)


if __name__ == "__main__":
    unittest.main()

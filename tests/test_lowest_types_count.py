"""scripts/reducibility_map/lowest_types_count.py counts ✱30 to ✱56 from the ledgers, the map of ✱30 to ✱38 and the Lean files; and it refuses a number counted twice or not at all."""
import importlib.util
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run

SCRIPT = os.path.join(ROOT, "scripts", "reducibility_map", "lowest_types_count.py")


def load():
    spec = importlib.util.spec_from_file_location("lowest_types_count", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class LowestTypesCount(unittest.TestCase):
    def test_counts(self):
        code, out = run([sys.executable, SCRIPT])
        self.assertEqual(code, 0, out)
        self.assertIn("all: 981 | 10 | 677 | 294", out)

    def test_refuses(self):
        for change in (lambda fails: fails.pop("40.13"), lambda fails: fails.update({"34.1": "sum"}), lambda fails: fails.update({"40.1": "sum", "30.1": "sum"})):
            module = load()
            real = module.failing

            def changed(change=change, real=real):
                fails = real()
                change(fails)
                return fails
            module.failing = changed
            with self.assertRaises(SystemExit):
                module.figures()


if __name__ == "__main__":
    unittest.main()

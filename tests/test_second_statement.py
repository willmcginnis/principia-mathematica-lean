"""The table of data/second_statement.tsv, the page's figures and the other model's files agree (scripts/second_statement.py).

The comparison itself is made in Lean, by `scripts/second_statement.py --check`, a step of scripts/release_check.sh. Here, without
Lean: docs/VERIFICATION.md has the table that the data give, every row names statements that exist on both sides, no numbered
proposition of a chapter compared is left out, a table with a false verdict is refused, and no file of the library imports the
comparison.
"""
import os
import pathlib
import re
import sys
import tempfile
import unittest
import unittest.mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, ledger, run

sys.path.insert(0, str(ROOT / "scripts"))
import second_statement as second


class SecondStatement(unittest.TestCase):
    def test_page_is_written_from_the_data(self):
        code, out = run([sys.executable, "scripts/second_statement.py", "--page"])
        self.assertEqual(code, 0, out)

    def test_every_row_has_both_statements(self):
        theirs = "\n".join(p.read_text(encoding="utf-8") for p in (second.SRC / "Theirs").glob("*.lean"))
        names = set(re.findall(r"^def b(\d+_\d+) : Prop", theirs, re.M))
        listed = {l.split("\t")[0] for l in (ROOT / "data" / "statements.tsv").read_text(encoding="utf-8").splitlines()}
        for r in second.rows():
            with self.subTest(r["number"]):
                self.assertTrue(r["number"][1:].replace("·", "_") in names, "no statement of the other model")
                self.assertTrue("PM." + r["theorem"] in listed, r["theorem"] + " is not in data/statements.tsv")

    def test_no_proposition_is_left_out(self):
        rows = second.rows()
        self.assertEqual({r["number"] for r in rows}, set(second.owed()))
        # the ledgers of these chapters, counted without the script
        want = {x["id"].replace("*", "✱").replace(".", "·") for n in range(second.FIRST, second.LAST + 1)
                if (ROOT / "data" / f"star{n}_ledger.json").exists() for x in ledger(f"star{n}") if x["category"] == "assertion"}
        self.assertLessEqual(want, {r["number"] for r in rows})
        self.assertEqual(len(want), 1470)

    def test_a_false_table_is_refused(self):
        """Verdicts that say too much, a row or a chapter gone, a theorem of another number: `rows` stops at each."""
        text = second.DATA.read_text(encoding="utf-8")

        def changed(number, **new):
            out = []
            for l in text.splitlines():
                f = l.split("\t")
                if f[0] == number:
                    f = [new.get(k, v) for k, v in zip(("number", "verdict", "by", "theorem", "widened"), f)]
                out.append("\t".join(f))
            self.assertNotEqual("\n".join(out) + "\n", text, number)
            return "\n".join(out) + "\n"
        faults = {
            "same, though the brackets differ": changed("✱33·24", verdict="same"),
            "same, though the scope differs": changed("✱34·63", verdict="same"),
            "same, by the second theorem (✱37·71)": changed("✱37·71", verdict="same"),
            "same, by the second theorem (✱38·31)": changed("✱38·31", verdict="same"),
            "same, by the second theorem (✱50·76)": changed("✱50·76", verdict="same"),
            "ours wider, by types": changed("✱71·2", verdict="ours wider"),
            "a theorem of another number": changed("✱71·2", theorem="q30_1"),
            "a reason that is none": changed("✱30·1", by="the moon is made of cheese"),
            "scope, by relative product": changed("✱34·63", by="relative product"),
            "a relative product, by scope": changed("✱42·22", by="scope"),
            "joined by hand, by brackets": changed("✱34·63", by="brackets"),
            "brackets, though joined by hand is claimed": changed("✱33·24", by="scope"),
            "said to be widened, and was not": changed("✱54·43", widened="the condition on φ"),
            "widened, and not said to be": changed("✱54·44", widened=""),
            "widened in something else": changed("✱38·31", widened="the premise on κ"),
            "a check theorem of another number": changed("✱35·93", theorem="check_star35_931_two_types"),
            "a chapter gone": "".join(l for l in text.splitlines(True) if not l.startswith("✱40·")),
            "a row gone": "".join(l for l in text.splitlines(True) if not l.startswith("✱33·5\t")),
        }
        with tempfile.TemporaryDirectory() as d:
            with unittest.mock.patch.object(second, "DATA", pathlib.Path(d) / "table.tsv"):
                second.DATA.write_text(text, encoding="utf-8")
                self.assertEqual(len(second.rows()), 1470)
                for what, fault in faults.items():
                    second.DATA.write_text(fault, encoding="utf-8")
                    with self.subTest(what), self.assertRaises(SystemExit):
                        second.rows()

    def test_the_library_does_not_import_it(self):
        for p in [ROOT / "PM.lean", *(ROOT / "PM").rglob("*.lean")]:
            self.assertNotIn("SecondStatement", p.read_text(encoding="utf-8"), p)


if __name__ == "__main__":
    unittest.main()

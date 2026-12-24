"""docs/SIGNIFICANCE_63_65.md is written from the Lean files, and their rows are the propositions PM prints."""
import copy
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import significance_table as st  # noqa: E402


class SignificanceTable(unittest.TestCase):
    def test_page_up_to_date(self):
        text, bad = st.render()
        self.assertEqual(bad, [])
        self.assertEqual(text, st.PAGE.read_text(encoding="utf-8"),
                         "run python3 scripts/significance_table.py")

    def test_counts(self):
        rows = st.rows()
        self.assertEqual((len(rows), len(rows) + len(st.GENERAL), len(st.definitions())), (109, 115, 27))
        grounds = [r["ground"] for r in rows]
        self.assertEqual([grounds.count(g) for g in ("shape", "law", "thing")], [93, 13, 3])

    def test_a_changed_sign_is_found(self):
        rows, defs = st.rows(), st.definitions()
        for number, old, new in (("63·5", "t²ʻx", "tʻx"), ("63·5", "α ∈ₛ", "α ⊂ₛ"), ("64·5", "(α ↑ₛ β)", "α ↑ₛ β"),
                                 ("65·15", "R₍α, y₎", "R₍α, γ₎")):
            with self.subTest(number=number, new=new):
                r = copy.deepcopy(rows)
                row = next(x for x in r if x["number"] == number)
                self.assertIn(old, row["body"])
                row["body"] = row["body"].replace(old, new, 1)
                self.assertEqual(len(st.errors(r, defs)), 1)
        self.assertEqual(len(st.errors(rows[1:], defs)), 1)

    def test_remarks_name_rows(self):
        import json
        known = {r["number"] for r in st.rows()} | {d["number"] for d in st.definitions()}
        for x in json.loads(st.REMARKS.read_text(encoding="utf-8")):
            self.assertLessEqual(set(x["on"]), known)


if __name__ == "__main__":
    unittest.main()

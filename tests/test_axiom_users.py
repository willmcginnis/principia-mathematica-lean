"""The declarations that use an axiom are exactly those of tests/expected_axiom_users.txt, each with its
known axioms, and the docs give their number.

Guards against a new axiom user going unnoticed (e.g. a PM derivation picking up `propext` or
`Classical.choice` through a library lemma): AllAxioms.lean's report must equal
tests/expected_axiom_users.txt, and every declaration AxiomCheck.lean prints as depending on axioms
must be one of them, with the same axioms. The declarations in the files that
tests/structure_files.txt lists are counted apart, by a rule that a result about derivations does not pass; the
rule is tried here on two of each kind. When the ✱9 foundation added eight `injEq` lemmas, the count
cited in README.md, CONTRIBUTING.md and docs/ stayed at 25: each place that gives it is read here and
compared with the list, and the number of those counted apart with the report. A release review later found README.md still giving 8 `injEq` lemmas for the
syntax of ✱9's method after there were 14, so that number is read and compared too. Runs `lake env lean`,
so the project must be built.
"""
import os
import re
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run


# Where the docs give the number of axiom users, and of compiler-generated `injEq` lemmas among them.
COUNT_CITED = [
    ("README.md", r"use Lean's standard axioms, and (\d+) other declarations"),
    ("CONTRIBUTING.md", r"still (\d+) declarations using an axiom"),
    ("docs/VERIFICATION.md", r"and lists the (\d+) other declarations that do"),
    ("docs/VERIFICATION.md", r"\*\*(\d+) other declarations:\*\*"),
    ("docs/TYPES_DESIGN.md", r"and exactly (\d+) other declarations:"),
]
# ... and of the declarations in the files of tests/structure_files.txt, which the report counts apart.
APART_CITED = [
    ("README.md", r"An exhaustive check finds that ([\d,]+) declarations in the files listed in"),
    ("docs/VERIFICATION.md", r"it counts the ([\d,]+) declarations in the files listed in"),
    ("docs/VERIFICATION.md", r"\*\*([\d,]+) declarations\*\* in the files listed in"),
    ("docs/ROADMAP.md", r"and so do ([\d,]+) in the files listed in"),
    ("docs/TYPES_DESIGN.md", r"\. ([\d,]+) declarations in the files listed in `tests/structure_files.txt` use an axiom"),
]
INJEQ_CITED = [
    ("docs/VERIFICATION.md", r"(\d+) `injEq` lemmas"),
    ("docs/TYPES_DESIGN.md", r"`injEq` lemmas of [^|]*\((\d+)\)"),
]
# ... and of those, the lemmas for the syntax of ✱9's method (`PM.F9.…`).
NINE_SYNTAX_CITED = [
    ("README.md", r"\((\d+) of them for the syntax of ✱9's method\)"),
    ("docs/VERIFICATION.md", r"(\d+) of them are for the syntax of ✱9's method"),
]


def expected():
    out = {}
    for line in (ROOT / "tests/expected_axiom_users.txt").read_text(encoding="utf-8").splitlines():
        line = line.split("#")[0].split()
        if line:
            out[line[0]] = sorted(line[1:])
    return out


class AxiomUsers(unittest.TestCase):
    def test_axiom_users_as_expected(self):
        code, out = run(["lake", "env", "lean", "AllAxioms.lean"])
        self.assertEqual(code, 0, out)
        m = re.search(r"; (\d+) use an axiom: \[(.*)\]\s*$", out, re.S)
        self.assertIsNotNone(m, f"unexpected AllAxioms output:\n{out}")
        found = {name: sorted(axs.replace(",", " ").split())
                 for name, axs in re.findall(r"\(([^\s,()]+),\s*\[([^\]]*)\]\)", m.group(2))}
        self.assertEqual(int(m.group(1)), len(found), "could not parse every entry of the report")
        self.assertEqual(found, expected())
        apart = re.search(r"; (\d+) declarations in the files listed in", out)
        self.assertIsNotNone(apart, f"unexpected AllAxioms output:\n{out}")
        for f, pat in APART_CITED:
            with self.subTest(file=f, pattern=pat):
                cited = re.findall(pat, " ".join((ROOT / f).read_text(encoding="utf-8").split()))
                self.assertEqual([int(x.replace(",", "")) for x in cited], [int(apart.group(1))])

    def test_rule_for_structure_files(self):
        """The rule of tests/structure_files.txt (Checks/StructureFiles.lean) sets apart a lemma about structures in
        a listed file, and neither a result in one nor a lemma of another file: with the axiom user
        `PM.QModel.classical` and a result that names `PM.QThm` it says no. A statement by way of `FollowsFrom`, a definition
        that comes to `PM.QThm`, counts as one that names it. A statement is planted for each proof system of the rule's list, and
        for the predicates that come to one of them; each predicate of the library whose rules make a proof system is one of these."""
        src = """import PM
import Checks.StructureFiles
open Lean Elab Command
private def hidden (V : PM.Ty → Type) (S : PM.Sys V) (p : PM.QF V) : Prop := PM.QThm S p
def Elsewhere.said (V : PM.Ty → Type) (S : PM.Sys V) (p : PM.QF V) : Prop := PM.QThm S p
theorem by_private (V S p) (h : hidden V S p) : hidden V S p := h
theorem by_other (V S p) (h : Elsewhere.said V S p) : Elsewhere.said V S p := h
theorem in_thm {f} (h : PM.Thm f) : PM.Thm f := h
theorem in_qthm {V} {S : PM.Sys V} {p} (h : PM.QThm S p) : PM.QThm S p := h
theorem in_qproof {r Γ} {p : PM.QExpr Γ} (h : Nonempty (PM.QProof r p)) : Nonempty (PM.QProof r p) := h
theorem in_thm9 {V} {S : PM.Sys V} {R p} (h : PM.F9.Thm9 S R p) : PM.F9.Thm9 S R p := h
theorem in_nodummy {V} {S : PM.Sys V} {R p} (h : PM.F9.Thm9NoDummy S R p) : PM.F9.Thm9NoDummy S R p := h
theorem in_cthm {I V} {S : PM.CSys (I := I) V} {p} (h : PM.CThm S p) : PM.CThm S p := h
theorem in_bthm {V E A} {p : PM.AppendixB.BF V} (h : PM.AppendixB.BThm E A p) : PM.AppendixB.BThm E A p := h
theorem in_with {V} {S : PM.Sys V} {Ax p} (h : PM.QThmWith S Ax p) : PM.QThmWith S Ax p := h
theorem in_provable {S : {V : PM.AppendixB.Vars} → PM.AppendixB.BF V → Prop} {p} (h : PM.AppendixB.Provable S p) : PM.AppendixB.Provable S p := h
run_cmd do
  let env ← getEnv
  let files ← StructureFiles.listed
  let outside := StructureFiles.derivationsOutside env
  for c in StructureFiles.derivations do
    unless env.contains c do throwError "{c} is not there"
  for c in [`in_thm, `in_qthm, `in_qproof, `in_thm9, `in_nodummy, `in_cthm, `in_bthm, `in_with, `in_provable] do
    let some i := env.find? c | throwError "{c}"
    logInfo m!"system {c}: {StructureFiles.speaksOfDerivation env i} {outside.contains c}"
  for c in [`PM.WithoutRed.Sem.two, `PM.WithoutRed.pred_50_17, `PM.WithoutRed.fails_50_1, `PM.QModel.classical] do
    unless env.contains c do throwError "{c} is not there"
    logInfo m!"{c}: {StructureFiles.aboutStructures env files c}"
  for c in [`by_private, `by_other, `Nat.add_comm] do
    let some i := env.find? c | throwError "{c}"
    logInfo m!"planted {c}: {StructureFiles.speaksOfDerivation env i}"
  let some i := env.find? `PM.WithoutRed.FollowsFrom.mp | throwError "FollowsFrom.mp is not there"
  logInfo m!"by a definition: {StructureFiles.speaksOfDerivation env i} {i.type.getUsedConstants.contains `PM.QThm}"
"""
        with tempfile.TemporaryDirectory() as d:
            f = os.path.join(d, "Rule.lean")
            with open(f, "w", encoding="utf-8") as h:
                h.write(src)
            code, out = run(["lake", "env", "lean", f])
        self.assertEqual(code, 0, out)
        self.assertEqual(re.findall(r"(PM\.\S+): (true|false)", out),
                         [("PM.WithoutRed.Sem.two", "true"), ("PM.WithoutRed.pred_50_17", "false"),
                          ("PM.WithoutRed.fails_50_1", "false"), ("PM.QModel.classical", "false")])
        self.assertIn("by a definition: true false", out)
        # every proof system, in a statement of its own; named outside PM, as here, it is among those that AllAxioms.lean adds
        self.assertEqual(re.findall(r"system in_(\w+): (\w+) (\w+)", out),
                         [(s, "true", "true") for s in ("thm", "qthm", "qproof", "thm9", "nodummy", "cthm", "bthm", "with", "provable")])
        # a private definition, and one outside the namespace PM, are looked through too
        self.assertEqual(re.findall(r"planted (\S+): (true|false)", out), [("by_private", "true"), ("by_other", "true"), ("Nat.add_comm", "false")])

    def test_every_proof_system_is_in_the_rule(self):
        """An inductive type of PM/ whose name says that it is a proof, or what is derived, is in the rule's list, or is `QThmWith`,
        whose first rule is `PM.QThm`, or an object of the meta programs."""
        found = set()
        for p in (ROOT / "PM").rglob("*.lean"):
            for m in re.finditer(r"^(?:private |protected )?inductive\s+(\S+)", p.read_text(encoding="utf-8"), re.M):
                if re.search(r"Thm|Proof$|Provable|Deriv", m[1]):
                    found.add(m[1])
        rule = (ROOT / "Checks/StructureFiles.lean").read_text(encoding="utf-8")
        listed = re.search(r"def derivations : List Name := \[(.*?)\]", rule).group(1).replace("`", "").split(", ")
        # `Proof` (PM/WithoutRed/Tableau.lean) is what a search has found, data of a program that makes a Lean term
        self.assertEqual(found, {x.split(".")[-1] for x in listed} | {"QThmWith", "Proof"})

    def test_axiomcheck_within_expected(self):
        code, out = run(["lake", "env", "lean", "AxiomCheck.lean"])
        self.assertEqual(code, 0, out)
        free = len(re.findall(r"does not depend on any axioms", out))
        deps = {name: sorted(axs.replace(",", " ").split())
                for name, axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)}
        self.assertGreater(free, 0, out)
        exp = expected()
        for name, axs in deps.items():
            self.assertEqual(exp.get(name), axs, f"AxiomCheck: {name} depends on {axs}")

    def test_docs_cite_the_count(self):
        exp = expected()
        injeq = sum(1 for n in exp if n.endswith(".injEq"))
        nine = sum(1 for n in exp if n.startswith("PM.F9.") and n.endswith(".injEq"))
        for cited, n in [(COUNT_CITED, len(exp)), (INJEQ_CITED, injeq), (NINE_SYNTAX_CITED, nine)]:
            for f, pat in cited:
                with self.subTest(file=f, pattern=pat):
                    text = " ".join((ROOT / f).read_text(encoding="utf-8").split())
                    m = re.findall(pat, text)
                    self.assertTrue(m, f"{f}: the sentence matching {pat!r} was not found")
                    self.assertEqual([int(x) for x in m], [n] * len(m))


if __name__ == "__main__":
    unittest.main()

"""The String-free twin of ✱1–✱5 is what scripts/gen_generic.py writes from the released files, and its
bridge catches a twin statement that differs from its source (docs/GENERIC_TWIN.md).

The twin (PM/Generic/) is a second copy of ✱1–✱5's statements and proofs, so it could drift from the
released files without any proof failing. Two things tie it to them. The generator: `--check` fails when a
committed file is not, byte for byte, what it would write from the released files, or when PM/Generic/
holds a file it does not write; it stops (exit 2) on anything in a source it has no rule for, rather than
guessing. And Lean: PM/GenericInstances.lean, built by `lake build`, derives each of the 193 released
✱1–✱5 propositions (✱1·2–✱1·6 and the replay theorems) from its twin at `N := String`, with the
released declaration's own type, which checks only if the twin's statement is the released one
translated. Here, on scratch copies: a line added by hand to each file the generator writes, a file added
to PM/Generic/ and one deleted must each fail `--check`; a changed proof in a released file must reach its
twin; a source in a shape the generator has no rule for must stop it; and a twin statement changed
together with its proof, so that the twin still builds, must fail the bridge's build at that card, while
the unchanged copy builds. The bridge must have one check theorem for each of the 193 rows of
data/export_names.lock that name `Thm`'s constructors or a replay theorem, and none other (the lock's
three results about the system have no twin), each proved from the twin's declaration of the same name;
and the twin's code must name no `String` and hold no string literal (the kernel census checks the same
of its closure).
"""
import importlib.util
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run

spec = importlib.util.spec_from_file_location("gen_generic", ROOT / "scripts" / "gen_generic.py")
gen = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gen)

WRITTEN = sorted(gen.outputs())
SOURCES = [f"PM/{s}.lean" for s in gen.SOURCES]


def tracked():
    """The repository's files, tracked or not ignored."""
    out = subprocess.run(["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=ROOT,
                         capture_output=True, text=True, check=True).stdout.split("\0")
    return [f for f in out if f and (ROOT / f).is_file()]


def copy_files(dest, paths):
    for f in paths:
        (dest / f).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / f, dest / f)


def generator(root, *args):
    """Run the scratch copy's generator; (exit code, output)."""
    r = subprocess.run([sys.executable, str(root / "scripts" / "gen_generic.py"), *args], cwd=root,
                       capture_output=True, text=True, timeout=300)
    return r.returncode, r.stdout + r.stderr


class Generator(unittest.TestCase):
    """The generator's `--check` and its refusals, on copies of the files it reads and writes."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)
        copy_files(self.root, ["scripts/gen_generic.py"] + SOURCES + WRITTEN)

    def tearDown(self):
        self.tmp.cleanup()

    def test_committed_files_are_up_to_date(self):
        code, out = run([sys.executable, "scripts/gen_generic.py", "--check"])
        self.assertEqual(code, 0, out)
        self.assertEqual(len(WRITTEN), 7)
        code, out = generator(self.root, "--check")
        self.assertEqual(code, 0, out)

    def test_a_hand_edit_of_each_written_file_fails_the_check(self):
        for p in WRITTEN:
            f = self.root / p
            before = f.read_bytes()
            with self.subTest(file=p):
                f.write_bytes(before + b"-- edited by hand\n")
                code, out = generator(self.root, "--check")
                self.assertEqual(code, 1, out)
                self.assertIn(f"out of date: {p}", out)
            f.write_bytes(before)
        code, out = generator(self.root, "--check")
        self.assertEqual(code, 0, out)

    def test_a_file_added_or_deleted_fails_the_check(self):
        extra = self.root / "PM" / "Generic" / "Extra.lean"
        extra.write_text("-- not written by the generator\n", encoding="utf-8")
        code, out = generator(self.root, "--check")
        self.assertEqual(code, 1, out)
        self.assertIn("not written by the generator: PM/Generic/Extra.lean", out)
        extra.unlink()
        (self.root / "PM" / "Generic" / "Derived.lean").unlink()
        code, out = generator(self.root, "--check")
        self.assertEqual(code, 1, out)
        self.assertIn("out of date: PM/Generic/Derived.lean", out)

    def test_a_change_to_a_released_proof_reaches_its_twin(self):
        src = self.root / "PM" / "Replay.lean"
        old = "theorem t4_66 (p : F) (q : F) : Thm (s4_66 p q) :=\n  (t4_64 p (.neg q))\n"
        new = "theorem t4_66 (p : F) (q : F) : Thm (s4_66 p q) :=\n  t4_64 p (.neg q)\n"
        text = src.read_text(encoding="utf-8")
        self.assertEqual(text.count(old), 1)
        src.write_text(text.replace(old, new), encoding="utf-8")
        code, out = generator(self.root, "--check")
        self.assertEqual(code, 1, out)
        self.assertIn("out of date: PM/Generic/Replay.lean", out)
        self.assertEqual(generator(self.root)[0], 0)
        twin = (self.root / "PM" / "Generic" / "Replay.lean").read_text(encoding="utf-8")
        self.assertIn("theorem t4_66 (p : F N) (q : F N) : Thm (s4_66 p q) :=\n  t4_64 p (.neg q)\n", twin)

    def test_a_source_it_has_no_rule_for_stops_it(self):
        plants = [
            # a declaration added to what the twin keeps of PM/Basic.lean
            ("PM/Basic.lean", "\ninductive Thm : F → Prop where",
             "\ndef F.self (p : F) : F := p\n\ninductive Thm : F → Prop where", "PM/Basic.lean declares"),
            # `F` in a context it has no rule for
            ("PM/Replay.lean", "theorem t2_01 (p : F) :", "theorem t2_01 (p : Option F) :", "a context the generator"),
            # `nth`'s default changed
            ("PM/Derived.lean", '  | [], _ => .var ""\n', '  | [], _ => .var "x"\n', "expected exactly one occurrence"),
            # a string literal, and `String`, in what the twin keeps
            ("PM/Replay2.lean", "theorem t2_65 (p : F) (q : F) : Thm (s2_65 p q) := t2_64 (.neg p) q",
             'theorem t2_65 (p : F) (q : F) : Thm (s2_65 p q) := t2_64 (.neg p) q\nexample : Nat := "".length',
             "a string literal"),
            ("PM/Replay2.lean", "theorem t2_65 (p : F) (q : F) : Thm (s2_65 p q) := t2_64 (.neg p) q",
             "theorem t2_65 (p : F) (q : F) : Thm (s2_65 p q) := t2_64 (.neg p) q\nexample : Type := String",
             "`String` in what the twin keeps"),
        ]
        for path, old, new, said in plants:
            f = self.root / path
            before = f.read_text(encoding="utf-8")
            with self.subTest(file=path, said=said):
                self.assertEqual(before.count(old), 1, old)
                f.write_text(before.replace(old, new), encoding="utf-8")
                code, out = generator(self.root, "--check")
                self.assertEqual(code, 2, out)
                self.assertIn(said, out)
            f.write_text(before, encoding="utf-8")
        code, out = generator(self.root, "--check")
        self.assertEqual(code, 0, out)


class Contents(unittest.TestCase):
    def test_the_twin_names_no_string(self):
        for p in WRITTEN:
            if not p.startswith("PM/Generic/") and p != "PM/Generic.lean":
                continue
            text = (ROOT / p).read_text(encoding="utf-8")
            code = gen.code_only(text)
            with self.subTest(file=p):
                self.assertNotRegex(code, r"\bString\b")
                self.assertEqual([s for k, s in gen.split(text) if k == "string"], [])
                self.assertNotRegex(code, r"\bimport PM\.(?!Generic\b)")
        # the control: the same reading finds the string literal and `String` of the released `nth`
        released = (ROOT / "PM" / "Derived.lean").read_text(encoding="utf-8")
        self.assertIn('""', [s for k, s in gen.split(released) if k == "string"])
        self.assertRegex(gen.code_only((ROOT / "PM" / "Basic.lean").read_text(encoding="utf-8")), r"\bString\b")

    def test_one_check_theorem_per_released_card(self):
        released = set()
        for line in (ROOT / "data" / "export_names.lock").read_text(encoding="utf-8").splitlines():
            cols = line.split("\t")
            if len(cols) > 1 and re.fullmatch(r"PM\.(?:Thm\.\w+|t\d+_\w+)", cols[1]):
                released.add(cols[1])
        self.assertEqual(len(released), 193)
        bridge = (ROOT / gen.BRIDGE).read_text(encoding="utf-8")
        checks = re.findall(r"^theorem check_instance_(\S+) : type_of% @PM\.(\S+) :=\n"
                            r"  fun [\w ]+ => thm_of_twin _ \(PM\.Generic\.(\S+) [^\n]*\)\n", bridge, re.M)
        self.assertEqual(len(checks), len(re.findall(r"^theorem check_instance_", bridge, re.M)))
        for name, of, twin in checks:
            with self.subTest(check=name):
                self.assertEqual(of, name.replace("Thm_", "Thm.", 1))
                self.assertEqual(twin, of)
        self.assertEqual({f"PM.{of}" for _, of, _ in checks}, released)


class Bridge(unittest.TestCase):
    """Lean catches a twin statement that differs from its source, though the twin still builds."""

    def test_a_planted_difference_fails_the_bridge(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            copy_files(root, tracked())
            shutil.copytree(ROOT / ".lake" / "build", root / ".lake" / "build")

            def build(*targets):
                r = subprocess.run(["lake", "build", *targets], cwd=root, capture_output=True, text=True,
                                   timeout=1800)
                return r.returncode, r.stdout + r.stderr

            # the control: the copy, unchanged, builds the bridge
            code, out = build("PM.Generic", "PM.GenericInstances")
            self.assertEqual(code, 0, out)
            # ✱4·66 (used by no other proof) stated in the twin as p ⊃ p and proved by ✱2·08
            stmts, replay = root / "PM/Generic/Statements.lean", root / "PM/Generic/Replay.lean"
            s_old = "def s4_66 (p : F N) (q : F N) : F N := (F.iff (F.imp (.neg p) (.neg q)) (.or p (.neg q)))\n"
            t_old = "theorem t4_66 (p : F N) (q : F N) : Thm (s4_66 p q) :=\n  (t4_64 p (.neg q))\n"
            for f, old, new in [(stmts, s_old, "def s4_66 (p : F N) (q : F N) : F N := (F.imp p p)\n"),
                                (replay, t_old, "theorem t4_66 (p : F N) (q : F N) : Thm (s4_66 p q) :=\n  (t2_08 p)\n")]:
                text = f.read_text(encoding="utf-8")
                self.assertEqual(text.count(old), 1, old)
                f.write_text(text.replace(old, new), encoding="utf-8")
            code, out = build("PM.Generic")
            self.assertEqual(code, 0, f"the planted twin should still build:\n{out[-3000:]}")
            code, out = build("PM.GenericInstances")
            self.assertNotEqual(code, 0, out[-3000:])
            self.assertIn("t4_66 (ofF p) (ofF q)", out)
            errors = re.findall(r"error: [^\n]*GenericInstances\.lean:(\d+)", out)
            lines = (root / gen.BRIDGE).read_text(encoding="utf-8").splitlines()
            at = {i + 1 for i, l in enumerate(lines) if l.startswith("theorem check_instance_t4_66 ")}
            self.assertTrue(errors, out[-3000:])
            self.assertTrue({int(n) for n in errors} <= {a + d for a in at for d in (0, 1)}, (errors, at))
            code, out = generator(root, "--check")
            self.assertEqual(code, 1, out)


if __name__ == "__main__":
    unittest.main()

"""Shared helpers for the regression tests: the repository root, the docs, the counts script."""
import json
import pathlib
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"

# The ledgers with a per-proposition row for ✱11–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88, ✱90–✱97, and the chapters fidelity_counts.py reads.
STAR_LEDGERS = ["star11", "star12", "star13", "star14", "star20", "star21", "star22", "star23", "star24", "star25",
                "star30", "star31", "star32", "star33", "star34", "star35", "star36", "star37", "star38", "star40",
                "star41", "star42", "star43", "star50", "star51", "star52", "star53", "star54", "star55", "star56", "star60", "star61", "star62", "star70", "star71", "star72", "star73", "star74", "star80", "star81", "star82", "star83", "star84", "star85", "star88", "star90", "star91", "star92", "star93", "star94", "star95", "star96", "star97"]
COUNTED = ["star11", "star13", "star14", "star20", "star21", "star22", "star23", "star24", "star25", "star30",
           "star31", "star32", "star33", "star34", "star35", "star36", "star37", "star38", "star40",
           "star41", "star42", "star43", "star50", "star51", "star52", "star53", "star54", "star55", "star56", "star60", "star61", "star62", "star70", "star71", "star72", "star73", "star74", "star80", "star81", "star82", "star83", "star84", "star85", "star88", "star90", "star91", "star92", "star93", "star94", "star95", "star96", "star97"]


def ledger(name):
    return json.loads((DATA / f"{name}_ledger.json").read_text(encoding="utf-8"))


def docs_text():
    """README.md and every Markdown file under docs/, concatenated: claims may move between them."""
    files = [ROOT / "README.md"] + sorted((ROOT / "docs").rglob("*.md"))
    return "\n".join(f.read_text(encoding="utf-8") for f in files if f.exists())


def find_script(name):
    """A script of the repository by file name, wherever it lives (data/, scripts/, ...)."""
    hits = [p for p in ROOT.rglob(name) if ".lake" not in p.parts and "tests" not in p.parts]
    if len(hits) != 1:
        raise FileNotFoundError(f"expected one {name} in the repository, found {hits}")
    return hits[0]


def small_library(root, files):
    """A Lake project in `root` with this toolchain, the libraries PM and Checks, and `files`, {path: text}. A test
    plants its faults there, so that no change to the repository's own Lean files can break the test."""
    for path, text in {"lean-toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8"),
                       "lakefile.toml": 'name = "PM"\ndefaultTargets = ["PM", "Checks"]\n\n[[lean_lib]]\nname = "PM"\n\n'
                                        '[[lean_lib]]\nname = "Checks"\nroots = ["Checks.Canon"]\n', **files}.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text, encoding="utf-8")


def run(cmd, timeout=1800):
    """Run a command at the repository root; return (exit code, stdout + stderr)."""
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr

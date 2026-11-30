"""pm.mm (docs/PM_MM.md): the committed databases (pm.mm and pm-unfolded.mm), index and table are what
scripts/pm_mm/pm_mm.py writes from the Lean derivations, byte for byte; each $p of each database with its
$e, and each ax- and df- statement, is its Lean declaration's, token for token (Lean checks it in both
directions), and every $f is wff and a variable; pm-unfolded.mm is pm.mm unfolded
and assumes only ~, v and *1.1-*1.6; the index names the commit the sources were taken from; the counts
docs/PM_MM.md gives are the index's; the CI workflow runs the verifiers, required.

TestPmMmVerifiers runs three Metamath verifiers, each named by an environment variable:
PM_MM_METAMATH (metamath.exe), PM_MM_CHECKMM (checkmm) and PM_MM_MMVERIFY (mmverify.py, run with this
Python). scripts/pm_mm/fetch_verifiers.sh DIR fetches and builds them at the commits it pins and prints
the three settings. Each verifier must accept both databases and reject a copy of each with one step of a
proof altered, must accept a proof of a falsehood from pm.mm with one false definitional rule added and
reject the same proof without the rule, and must accept both databases written from the theorems of
TEST_DECLS and reject a copy of each with one step altered; metamath.exe must also find, for every theorem,
the axioms the index lists. Each verdict is read as that tool reports it (`verdict`): a run that does not
start or does not complete is no verdict. checkmm prints nothing when it accepts, so its accept is its exit
code alone, and every test that requires one also requires a rejection in the same test (of a copy with one
step of a proof altered, or, in the false-rule test, of the same proof without the rule): a program that
verifies nothing fails every test of the verifier it stands in for. A verifier that is
not named is skipped, unless PM_MM_REQUIRE_VERIFIERS=1 (as in CI): then a missing verifier, or one that
does not identify itself as that verifier, fails the class's setup.

The tests read pm_mm.py's INFO lines, so they run it at that level whatever PM_MM_LOG_LEVEL is set to.
"""
import contextlib
import hashlib
import io
import json
import os
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # for `common`, however the tests are run
from common import ROOT, run

sys.path.insert(0, str(ROOT / "scripts" / "pm_mm"))
import pm_mm  # noqa: E402

pm_mm.LOG_LEVEL = pm_mm.LEVELS["info"]      # in this process; run_pm_mm sets it for a separate run
# The three verifiers, each named by an environment variable (scripts/pm_mm/fetch_verifiers.sh prints them),
# and the file of each that the script writes into its directory.
VERIFIERS = {"PM_MM_METAMATH": "metamath.exe", "PM_MM_CHECKMM": "checkmm", "PM_MM_MMVERIFY": "mmverify.py"}
VERIFIER_FILES = {"PM_MM_METAMATH": "metamath", "PM_MM_CHECKMM": "checkmm", "PM_MM_MMVERIFY": "mmverify.py"}
# Set (to anything but "" or "0"), a verifier that is not named, or not that verifier, fails; CI sets it.
REQUIRE = os.environ.get("PM_MM_REQUIRE_VERIFIERS", "") not in ("", "0")
FETCH_SCRIPT = ROOT / "scripts" / "pm_mm" / "fetch_verifiers.sh"
WORKFLOW = ROOT / ".github" / "workflows" / "check.yml"
METAMATH_DONE = pm_mm.METAMATH_DONE
METAMATH_DONE_LINE = METAMATH_DONE + " in 0.02 s."      # as the pinned metamath.exe prints it (src/mmcmds.c)
OUTPUTS = ["metamath/pm.mm", "metamath/pm-unfolded.mm", "data/pm_mm_index.json", "docs/PM_MM_INDEX.md"]


def index():
    return json.loads((ROOT / "data" / "pm_mm_index.json").read_text(encoding="utf-8"))


def db_text():
    """pm.mm's text, its bytes decoded as they are (no newline conversion)."""
    return (ROOT / "metamath" / "pm.mm").read_bytes().decode("utf-8")


def unfolded_text():
    return (ROOT / "metamath" / "pm-unfolded.mm").read_bytes().decode("utf-8")


def run_pm_mm(args):
    """(exit code, stdout + stderr) of pm_mm.py run at INFO level."""
    p = subprocess.run([sys.executable, "scripts/pm_mm/pm_mm.py"] + args, cwd=ROOT, capture_output=True,
                       text=True, timeout=1800, env=dict(os.environ, PM_MM_LOG_LEVEL="info"))
    return p.returncode, p.stdout + p.stderr


def tool(argv, stdin=None):
    """(exit code, stdout + stderr) of a verifier; stdin is closed unless text is given. A program that
    does not start (missing, not executable) or does not finish gives the exit code None."""
    try:
        p = subprocess.run([str(a) for a in argv], capture_output=True, text=True, timeout=600,
                           **({"input": stdin} if stdin is not None else {"stdin": subprocess.DEVNULL}))
    except (OSError, subprocess.SubprocessError) as e:
        return None, f"did not run: {e}"
    return p.returncode, p.stdout + p.stderr


def identifies_itself(var):
    """None if the program `var` names says it is that verifier, else why not."""
    path = os.environ.get(var)
    if not path:
        return f"{var} is not set"
    argv, expect = {"PM_MM_METAMATH": ([path], "Metamath - Version"),     # its banner, then `exit`
                    "PM_MM_CHECKMM": ([path], "Syntax: checkmm <filename>"),  # its usage line
                    "PM_MM_MMVERIFY": ([sys.executable, path, "-h"], "usage: mmverify.py")}[var]
    _, out = tool(argv, stdin="exit\n" if var == "PM_MM_METAMATH" else None)
    return None if expect in out else f"{var}={path} does not print {expect!r}: {out[-300:]!r}"


def verdict(var, path, exe=None):
    """('accept' | 'reject' | 'unclear', output) of the verifier `var` names (or `exe`) on the database
    `path`, read as that verifier reports it (measured at the commits scripts/pm_mm/fetch_verifiers.sh pins):
    metamath.exe by its exit code and its output (it exits 0 either way: an accept is exit 0, its closing
    line as a line of its own and no line starting with `?`, pm_mm.metamath_completed; a rejection exit 0
    and an `?Error` line), checkmm by its exit code (0, or 255 on an error; it prints nothing on an accept,
    so a test that requires its accept also requires a rejection), mmverify.py by its exit code (0, or 1 on
    an MMError) and, for an accept, its line 'No errors were found.' as a line of its own and no MMError
    (pm_mm.mmverify_accepted). Anything else (a run that does not start or does not finish, a crash, another
    exit code, no closing line) is 'unclear', which no test accepts."""
    exe = exe or os.environ[var]
    if var == "PM_MM_METAMATH":
        code, out = tool([exe, f'read "{path}"', "verify proof *", "quit"])
        if pm_mm.metamath_completed(code, out):
            return "accept", out
        return ("reject" if code == 0 and re.search(r"(?m)^\?Error", out) else "unclear"), out
    if var == "PM_MM_CHECKMM":
        code, out = tool([exe, path])
        return {0: "accept", 255: "reject"}.get(code, "unclear"), out
    code, out = tool([sys.executable, exe, "-v", "1", path])
    if pm_mm.mmverify_accepted(code, out):
        return "accept", out
    return ("reject" if code == 1 and "MMError" in out else "unclear"), out


def fetch_pins():
    """The pins of scripts/pm_mm/fetch_verifiers.sh: {'METAMATH_EXE': {'REPO': ..., 'COMMIT': ...}, ...}."""
    pins = {}
    for m in re.finditer(r"(?m)^([A-Z_]+)_(REPO|COMMIT|SHA256)=(\S+)$", FETCH_SCRIPT.read_text(encoding="utf-8")):
        pins.setdefault(m.group(1), {})[m.group(2)] = m.group(3)
    return pins


# pm.mm with one false definitional rule added proves -. ( p \/ -. p ) from t2_11 (p \/ -. p); without the
# rule the same proof cites a label that does not exist and must be rejected.
FALSE_RULE = "cv-bad $a |- [ ( p \\/ -. p ) =Df -. ( p \\/ -. p ) ] $.\n"
FALSE_PROOF = "bad $p |- -. ( p \\/ -. p ) $= w.p w.p wn wo w.p w.p wn wo wn w.p t2_11 w.p cv-bad cv-mp $.\n"

_built = []


def built_test_export():
    """pm.mm, its index, pm-unfolded.mm and the exporter's JSON, written by pm_mm.build from the theorems of
    TEST_DECLS (the exporter's own file with them added, run once and kept)."""
    if not _built:
        code, out = run(["lake", "build"] + pm_mm.MODULES)
        if code != 0:
            raise RuntimeError(f"lake build failed:\n{out[-3000:]}")
        lean = (ROOT / "scripts" / "pm_mm" / "ExportDerivations.lean").read_text(encoding="utf-8")
        cut = lean.index("open PMMM in\n#eval")
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "T.lean").write_text(lean[:cut] + TEST_DECLS + "\n" + lean[cut:], encoding="utf-8")
            (d / "roots.txt").write_text("\n".join(f"PM.PMMMTest.{n}" for n in TEST_ROOTS) + "\n", encoding="utf-8")
            env = dict(os.environ, PM_MM_ROOTS=str(d / "roots.txt"), PM_MM_OUT=str(d / "out.json"))
            p = subprocess.run(["lake", "env", "lean", str(d / "T.lean")], cwd=ROOT, capture_output=True,
                               text=True, env=env)
            if p.returncode != 0:
                raise RuntimeError(f"the exporter failed on TEST_DECLS:\n{p.stdout[-3000:]}{p.stderr[-2000:]}")
            export = json.loads((d / "out.json").read_text(encoding="utf-8"))
        sources = json.loads((ROOT / "data" / "pm_mm_sources.json").read_text(encoding="utf-8"))
        unfolded = []
        text, ix, _ = pm_mm.build(export, sources, "test", unfolded=unfolded)
        _built.append((text, ix, unfolded[0], export))
    return _built[0]


def first_plantable(text, label=None):
    """A copy of the database `text` with one step altered (pm_mm.plant on `label`, or on the first theorem
    it can alter), and that theorem's label."""
    if label:
        return pm_mm.plant(text, label)[0], label
    toks = pm_mm.mm_tokens(text)
    for label in [toks[i - 1] for i, x in enumerate(toks) if x == "$p"]:
        try:
            return pm_mm.plant(text, label)[0], label
        except pm_mm.ExportError:
            continue
    raise AssertionError("no theorem of the database can be altered by pm_mm.plant")


# ---------------------------------------------------------------------------------------------- the workflow
def parse_workflow(text):
    """The workflow file as nested dicts, lists and strings: a strict reader of the YAML subset the file uses
    (block mappings and sequences, `|` blocks, plain and double-quoted scalars, comments). Anything else
    raises ValueError, so that a change of form fails the test instead of being misread (the test
    environment has no YAML library)."""
    lines = text.split("\n")
    pos = 0

    def indent(line):
        return len(line) - len(line.lstrip(" "))

    def skip():
        nonlocal pos
        while pos < len(lines) and (not lines[pos].strip() or lines[pos].lstrip().startswith("#")):
            pos += 1

    def where():
        return f"line {pos + 1}"

    def scalar(s):
        if " #" in s and not s.startswith('"'):
            s = s[:s.index(" #")].rstrip()
        if s.startswith('"'):
            end = s.find('"', 1)
            rest = s[end + 1:] if end > 0 else ""
            if end < 0 or "\\" in s[:end] or not re.fullmatch(r"(\s+#.*)?", rest):
                raise ValueError(f"{where()}: a double-quoted scalar this reader does not take: {s!r}")
            return s[1:end]
        if not s or s[0] in "'[]{}&*!|>%@`#," or s.startswith(("- ", "? ")) or ": " in s:
            raise ValueError(f"{where()}: a scalar this reader does not take: {s!r}")
        return s

    def literal(parent):
        """The `|` block after a key at indentation `parent` (clip: one final newline)."""
        nonlocal pos
        body = []
        while pos < len(lines) and (not lines[pos].strip() or indent(lines[pos]) > parent):
            body.append(lines[pos])
            pos += 1
        while body and not body[-1].strip():
            body.pop()
        if not body:
            raise ValueError(f"{where()}: an empty | block")
        ind = indent(body[0])
        if any(line.strip() and indent(line) < ind for line in body):
            raise ValueError(f"{where()}: a | block less indented than its first line")
        return "\n".join(line[ind:] for line in body) + "\n"

    def node(parent):
        """The value of a key at indentation `parent` whose line ends after the colon: a block, or null."""
        skip()
        if pos >= len(lines) or indent(lines[pos]) <= parent:
            return None
        ind = indent(lines[pos])
        return sequence(ind) if lines[pos][ind:].startswith("- ") else mapping(ind)

    def entry(out, body, ind):
        nonlocal pos
        key, sep, rest = body.partition(":")
        if not sep or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_-]*", key) or (rest and not rest.startswith(" ")):
            raise ValueError(f"{where()}: not a key: {body!r}")
        if key in out:
            raise ValueError(f"{where()}: {key} twice")
        pos += 1
        rest = rest.strip()
        if rest == "|":
            out[key] = literal(ind)
        elif rest == "" or rest.startswith("#"):
            out[key] = node(ind)
        else:
            out[key] = scalar(rest)

    def mapping(ind):
        out = {}
        while True:
            skip()
            if pos >= len(lines) or indent(lines[pos]) < ind:
                return out
            if indent(lines[pos]) > ind or lines[pos][ind:].startswith("- "):
                raise ValueError(f"{where()}: unexpected indentation or sequence item")
            entry(out, lines[pos][ind:], ind)

    def sequence(ind):
        nonlocal pos
        out = []
        while True:
            skip()
            if pos >= len(lines) or indent(lines[pos]) < ind:
                return out
            if indent(lines[pos]) > ind or not lines[pos][ind:].startswith("- "):
                raise ValueError(f"{where()}: not a sequence item")
            # the item is a mapping whose first key is on the dash's line, at indentation ind + 2
            lines[pos] = " " * (ind + 2) + lines[pos][ind + 2:]
            out.append(mapping(ind + 2))

    top = mapping(0)
    skip()
    if pos != len(lines):
        raise ValueError(f"{where()}: not read")
    return top


def workflow_problems(text):
    """What is wrong with the workflow for the verifier tests: [] if the step that runs the checks sets
    PM_MM_REQUIRE_VERIFIERS to "1" and exports the three verifier variables, each to the file the fetch
    step's script writes into its directory, before it runs tests/run_all.sh; the fetch step comes first
    and its directory is the one the verifier cache restores, keyed on the script; neither the step nor the
    job has an `if:` (which could skip it) or a `continue-on-error:` (which could leave a failure green)."""
    try:
        wf = parse_workflow(text)
        job = wf["jobs"]["check"]
        steps = job["steps"]
    except (ValueError, KeyError, TypeError) as e:
        return [f"the workflow cannot be read: {e}"]
    problems = [f"the job has {k}:" for k in ("if", "continue-on-error") if k in job]
    fetch = [i for i, s in enumerate(steps) if str(s.get("run", "")).startswith("bash scripts/pm_mm/fetch_verifiers.sh")]
    checks = [i for i, s in enumerate(steps) if s.get("name") == "Run all checks"]
    if len(fetch) != 1 or len(checks) != 1:
        return problems + [f"{len(fetch)} fetch steps and {len(checks)} steps named 'Run all checks' (one of "
                           "each needed)"]
    problems += [f"the step 'Run all checks' has {k}:" for k in ("if", "continue-on-error") if k in steps[checks[0]]]
    if fetch[0] > checks[0]:
        problems.append("the verifiers are fetched after the checks run")
    argv = shlex.split(steps[fetch[0]]["run"])
    if len(argv) != 3:
        return problems + [f"the fetch step runs {argv}, not the script with one directory"]
    vdir = argv[2]
    caches = [s for s in steps if (s.get("with") or {}).get("path") == vdir.replace("$HOME", "~", 1)]
    if len(caches) != 1 or "hashFiles('scripts/pm_mm/fetch_verifiers.sh')" not in caches[0]["with"].get("key", ""):
        problems.append(f"no cache step restores {vdir} keyed on the fetch script")
    step = steps[checks[0]]
    env = dict(step.get("env") or {})
    run_lines = [line.strip() for line in str(step.get("run", "")).split("\n")]
    commands = [line for line in run_lines if line and not line.startswith("#")]
    if not commands or commands[-1] != "bash tests/run_all.sh":
        problems.append(f"the step's last command is not `bash tests/run_all.sh`: {commands[-1:] or 'none'}")
    for line in commands[:-1]:
        words = shlex.split(line)
        if len(words) == 2 and words[0] == "export" and "=" in words[1]:
            name, _, value = words[1].partition("=")
            env[name] = value
        else:
            problems.append(f"a command before run_all.sh that is not an export: {line!r}")
    if env.get("PM_MM_REQUIRE_VERIFIERS") != "1":
        problems.append(f"PM_MM_REQUIRE_VERIFIERS is {env.get('PM_MM_REQUIRE_VERIFIERS')!r}, not \"1\"")
    for var, file in VERIFIER_FILES.items():
        if env.get(var) != f"{vdir}/{file}":
            problems.append(f"{var} is {env.get(var)!r}, not {vdir}/{file}")
    return problems


def fake_program(d, name, output, code, python=False):
    """A stand-in for a verifier in the directory d: prints `output` and exits with `code` (a Python file
    if `python`, as mmverify.py is run)."""
    out = d / f"{name}.out"
    out.write_text(output, encoding="utf-8")
    p = d / name
    if python:
        p.write_text(f"import sys\nsys.stdout.write(open({str(out)!r}).read())\nsys.exit({code})\n", encoding="utf-8")
    else:
        p.write_text(f"#!/bin/sh\ncat '{out}'\nexit {code}\n", encoding="utf-8")
        p.chmod(0o755)
    return p


class TestPmMm(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        """The tests that run Lean read the .olean files of the exporter's modules: build them first."""
        code, out = run(["lake", "build"] + pm_mm.MODULES)
        if code != 0:
            raise RuntimeError(f"lake build failed:\n{out[-3000:]}")

    def test_up_to_date(self):
        """The committed outputs are, byte for byte, what the exporter produces now (this runs lake build and
        Lean), after Lean has checked the statements of both databases in both directions."""
        code, out = run_pm_mm(["--check"])
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn("Lean accepts all", out)
        self.assertIn("statements of pm-unfolded.mm as the statements of their Lean theorems", out)
        self.assertEqual(out.count("token for token, the statement Lean reads from its declaration"), 2, out[-3000:])
        for f in OUTPUTS:
            self.assertIn(f"{f}: up to date", out)

    def test_stale_outputs_fail_check(self):
        """--check fails when pm-unfolded.mm is not what the exporter writes (one statement tampered) and
        when PM_MM_INDEX.md differs only in its line endings (it compares bytes), and in the same run still
        finds pm.mm up to date."""
        text = unfolded_text()
        old = "t2_02 $p |- ( -. q \\/ ( -. p \\/ q ) ) $="
        self.assertIn(old, text)
        saved = pm_mm.OUT_UNFOLDED, pm_mm.OUT_DOC
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "pm-unfolded.mm"
            p.write_bytes(text.replace(old, "t2_02 $p |- ( -. q \\/ ( -. q \\/ p ) ) $=").encode("utf-8"))
            md = pathlib.Path(d) / "PM_MM_INDEX.md"
            md.write_bytes((ROOT / "docs" / "PM_MM_INDEX.md").read_bytes().replace(b"\n", b"\r\n"))
            err = io.StringIO()
            try:
                pm_mm.OUT_UNFOLDED, pm_mm.OUT_DOC = p, md
                with contextlib.redirect_stderr(err):
                    code = pm_mm.main(["--check", "--no-lean-statements"])
            finally:
                pm_mm.OUT_UNFOLDED, pm_mm.OUT_DOC = saved
        self.assertEqual(code, 1, err.getvalue()[-2000:])
        self.assertIn(f"{p} differs from what the exporter produces", err.getvalue())
        self.assertIn(f"{md} differs from what the exporter produces", err.getvalue())
        self.assertIn("metamath/pm.mm: up to date", err.getvalue())

    def test_unfolded_is_pm_mm_unfolded(self):
        """pm-unfolded.mm assumes only wn, wo, *1.1 and *1.2-*1.6 (unfolded), has no defined sign and no
        judgment, and has pm.mm's theorems in pm.mm's order, each statement and $e pm.mm's unfolded; the
        index's account of both databases is what the files contain."""
        u, t = unfolded_text(), db_text()
        toks = pm_mm.mm_tokens(u)
        self.assertEqual([toks[i - 1] for i, x in enumerate(toks) if x == "$a"], pm_mm.UNFOLDED_BASE)
        for bad in ["->", "/\\", "<->", "[", "]", "=Df", "wi", "wa", "wb", "wdf"]:
            self.assertNotIn(bad, toks)
        self.assertFalse([x for x in toks if x.startswith(("cv-", "df-"))])
        def labels(text):
            ts = pm_mm.mm_tokens(text)
            return [ts[i - 1] for i, x in enumerate(ts) if x == "$p"]
        self.assertEqual(labels(u), labels(t))
        self.assertEqual(len(labels(u)), len(index()["theorems"]))
        pu, pt = pm_mm.parse_mm_db(u), pm_mm.parse_mm_db(t)
        unf = lambda toks: pm_mm.mm(pm_mm.prim(pm_mm.read_mm_formula(toks))).split()   # noqa: E731
        for lab in labels(t):
            hyps, concl = pt[lab]
            self.assertEqual(pu[lab], ([unf(h) for h in hyps], unf(concl)), lab)
        for ax in pm_mm.UNFOLDED_BASE[2:]:
            hyps, concl = pm_mm.AXIOMS[ax]
            self.assertEqual(pu[ax], ([pm_mm.mm(pm_mm.prim(h)).split() for h in hyps],
                                      pm_mm.mm(pm_mm.prim(concl)).split()), ax)
        dbs = {d["file"]: d for d in index()["databases"]}
        for rel, text in [("metamath/pm.mm", t), ("metamath/pm-unfolded.mm", u)]:
            self.assertEqual(dbs[rel], pm_mm.database_entry(rel, text), rel)
            self.assertEqual(dbs[rel]["sha256"], hashlib.sha256((ROOT / rel).read_bytes()).hexdigest(), rel)

    def test_unfolding_guards_fire(self):
        """The unfolding keeps a theorem's own hypothesis through a definitional step, and stops the run on
        a definitional step it cannot drop: a df- step outside a cv-mp, and a cv-mp between formulas that
        differ after unfolding."""
        b = pm_mm.Builder(["p", "q", "r", "s"])
        h = pm_mm.Node("x.1")
        fitted, k = b.fit(h, pm_mm.imp(pm_mm.P, pm_mm.Q), pm_mm.disj(pm_mm.neg(pm_mm.P), pm_mm.Q), "x")
        self.assertEqual(k, 1)
        self.assertIs(pm_mm.Unfolder(set()).tr(fitted, "x"), h)
        with self.assertRaises(pm_mm.ExporterBug) as cm:
            pm_mm.Unfolder(set()).tr(b.df_step(pm_mm.imp(pm_mm.P, pm_mm.Q)), "x")
        self.assertIn("df-imp", str(cm.exception))
        bad = b.apply("cv-mp", {"p": pm_mm.P, "q": pm_mm.Q}, [h, pm_mm.Node("x.2")])[0]
        with self.assertRaises(pm_mm.ExporterBug) as cm:
            pm_mm.Unfolder(set()).tr(bad, "x")
        self.assertIn("differ after unfolding", str(cm.exception))

    def test_source_commit(self):
        """The commit the index names is an ancestor of HEAD, and the files the export reads, taken from that
        commit (not from the working tree), have the index's source digest; the working tree's bytes of those
        files name the same commit and give the same digest. A source file that is not in it, or one whose
        bytes differ from its blob only in their line endings, gives no commit, with the reason."""
        sc = index()["source_commit"]
        self.assertTrue(sc["commit"], sc.get("none_because"))
        self.assertEqual(run(["git", "-C", str(ROOT), "merge-base", "--is-ancestor", sc["commit"], "HEAD"])[0], 0)
        h = hashlib.sha256()
        for f in pm_mm.source_files():
            rel = f.relative_to(ROOT).as_posix()
            blob = subprocess.run(["git", "-C", str(ROOT), "cat-file", "blob", f"{sc['commit']}:{rel}"],
                                  capture_output=True, check=True).stdout
            h.update(rel.encode() + b"\0" + blob + b"\0")
        self.assertEqual(h.hexdigest(), index()["source_digest"])
        files = pm_mm.source_bytes()
        self.assertEqual(pm_mm.source_commit(files), (sc["commit"], None))
        self.assertEqual(pm_mm.source_digest(files), index()["source_digest"])
        rel = "data/pm_mm_roots.txt"
        crlf = dict(files, **{rel: files[rel].replace(b"\n", b"\r\n")})
        self.assertNotEqual(crlf[rel], files[rel])
        commit, why = pm_mm.source_commit(crlf)
        self.assertIsNone(commit)
        self.assertIn(f"{rel} is not byte for byte its blob", why)
        self.assertNotEqual(pm_mm.source_digest(crlf), index()["source_digest"])
        saved = pm_mm.source_files
        with tempfile.NamedTemporaryFile(dir=ROOT / ".lake", suffix=".txt") as extra:
            try:
                pm_mm.source_files = lambda: saved() + [pathlib.Path(extra.name)]
                commit, why = pm_mm.source_commit()
            finally:
                pm_mm.source_files = saved
        self.assertIsNone(commit)
        self.assertIn("is not in commit", why)

    def test_line_endings_pinned(self):
        """.gitattributes checks out every file the export reads and its four outputs as text with LF line
        endings, whatever core.autocrlf says, so that a checkout has the bytes the digest, the source commit
        and the recorded sha256 are of."""
        def not_lf(paths):
            out = subprocess.run(["git", "-C", str(ROOT), "check-attr", "text", "eol", "--"] + paths,
                                 capture_output=True, text=True, check=True).stdout
            got = {}
            for line in out.splitlines():
                path, attr, value = line.rsplit(": ", 2)
                got.setdefault(path, {})[attr] = value
            return [p for p in paths if got.get(p) != {"text": "set", "eol": "lf"}]
        paths = [f.relative_to(ROOT).as_posix() for f in pm_mm.source_files()] + OUTPUTS
        self.assertEqual(not_lf(paths), [])

    def test_wrong_statement_is_caught(self):
        """The statement check is not vacuous: a statement changed in the database fails it."""
        text = db_text()
        old = "t2_02 $p |- ( q -> ( p -> q ) ) $="
        self.assertIn(old, text)
        bad = text.replace(old, "t2_02 $p |- ( q -> ( q -> p ) ) $=")
        with self.assertRaises(pm_mm.ExportError) as cm:
            pm_mm.check_statements(bad, index())
        self.assertIn("t2_02", str(cm.exception))

    def test_statement_check_catches_hypotheses_and_base(self):
        """An $e dropped, a definition with its sides reversed or changed, and a changed primitive
        proposition each fail the statement check."""
        text, ix = db_text(), index()
        hyp = "    syl.2 $e |- ( b -> c ) $.\n"
        self.assertIn(hyp, text)
        with self.assertRaises(pm_mm.ExportError) as cm:
            pm_mm.statements_lean(text.replace(hyp, ""), ix)
        self.assertIn("syl", str(cm.exception))
        df_and = "df-and $a |- [ ( p /\\ q ) =Df -. ( -. p \\/ -. q ) ] $."
        self.assertIn(df_and, text)
        for bad, label in [
                (df_and.replace("( p /\\ q ) =Df -. ( -. p \\/ -. q )", "-. ( -. p \\/ -. q ) =Df ( p /\\ q )"), "df-and"),
                (df_and.replace("-. ( -. p \\/ -. q )", "-. ( -. p \\/ q )"), "df-and"),
                ("df-and $a |- [ ( p /\\ q ) =Df -. ( -. p \\/ -. q ) ] $.", None)]:
            if label is None:   # a primitive proposition changed instead
                altered = text.replace("ax-add $a |- ( q -> ( p \\/ q ) ) $.", "ax-add $a |- ( q -> ( q \\/ p ) ) $.")
                self.assertNotEqual(altered, text)
                label = "ax-add"
            else:
                altered = text.replace(df_and, bad)
            with self.assertRaises(pm_mm.ExportError) as cm:
                pm_mm.check_statements(altered, ix)
            self.assertIn(label, str(cm.exception))

    def test_statement_check_rejects_another_rule(self):
        """The two rules a review found the earlier check certified, each in place of PM's: ax-add with an
        extra hypothesis |- p (its constructor ignores it), and ax-mp inferring p from p and p -> p (Lean
        inferred the constructor's formula arguments). Each fails both directions of the check, and the
        check as the exporter runs it."""
        text, ix = db_text(), index()
        add = "ax-add $a |- ( q -> ( p \\/ q ) ) $."
        mp = "  ax-mp.2 $e |- ( p -> q ) $.\n  ax-mp $a |- q $."
        self.assertIn(add, text)
        self.assertIn(mp, text)
        extra = text.replace(add, "${\n  ax-add.1 $e |- p $.\n  " + add + "\n$}")
        other = text.replace(mp, "  ax-mp.2 $e |- ( p -> p ) $.\n  ax-mp $a |- p $.")
        for altered, label in [(extra, "ax-add"), (other, "ax-mp")]:
            r = pm_mm.statement_check(altered, ix)
            self.assertEqual(r["lean"], [label], r["output"][-2000:])
            self.assertEqual(sorted(r["statement"]), [label], r["statement"])
        with self.assertRaises(pm_mm.ExportError) as cm:
            pm_mm.check_statements(extra, ix)
        self.assertIn("ax-add", str(cm.exception))

    def test_statement_check_is_exact(self):
        """Lean's acceptance of an example is up to unfolding; the other direction is token for token. In one
        run on pm.mm: t2_02 written with -> unfolded, df-iff's right side written so that it is equal by rfl
        but not the definition's body, and syl with its variable a named h0 in the database and the index
        (no clash with the hypotheses' names: Lean accepts the example) each pass Lean's examples and fail
        the comparison; every other statement passes both. Likewise pm-unfolded.mm with t2_02 written with
        -> kept."""
        text, ix = db_text(), index()
        t202 = "t2_02 $p |- ( q -> ( p -> q ) ) $="
        dfiff = "df-iff $a |- [ ( p <-> q ) =Df ( ( p -> q ) /\\ ( q -> p ) ) ] $."
        syl = re.search(r"(?ms)^  \$\{\n    syl\.1 .*?  \$\}\n", text).group(0)
        head, rest = syl.split("$=", 1)
        for s in [t202, dfiff]:
            self.assertIn(s, text)
        altered = (text.replace(t202, "t2_02 $p |- ( -. q \\/ ( -. p \\/ q ) ) $=")
                   .replace(dfiff, "df-iff $a |- [ ( p <-> q ) =Df ( ( p -> q ) /\\ ( -. q \\/ p ) ) ] $.")
                   .replace(syl, head.replace(" a ", " h0 ") + "$=" + rest))
        ix2 = json.loads(json.dumps(ix))
        for e in ix2["theorems"]:
            if e["label"] == "syl":
                self.assertIn(["F", "a"], e["lean_binders"])
                e["lean_binders"] = [["F", "h0"] if b == ["F", "a"] else b for b in e["lean_binders"]]
        src, _, _ = pm_mm.statements_lean(altered, ix2)
        line = next(x for x in src.splitlines() if "@PM.syl " in x)
        self.assertIn("(«h0» : PM.F)", line)
        self.assertIn("(«$e0» : PM.Thm (PM.F.imp «h0» «b»))", line)
        r = pm_mm.statement_check(altered, ix2)
        self.assertEqual(r["lean"], [], r["output"][-2000:])
        self.assertEqual(sorted(r["statement"]), ["df-iff", "syl", "t2_02"], r["statement"])
        u = unfolded_text()
        old = "t2_02 $p |- ( -. q \\/ ( -. p \\/ q ) ) $="
        self.assertIn(old, u)
        r = pm_mm.statement_check(u.replace(old, "t2_02 $p |- ( -. q \\/ ( p -> q ) ) $="), ix,
                                  pm_mm.BASE_LEAN_UNFOLDED, prim=True)
        self.assertEqual(r["lean"], [], r["output"][-2000:])
        self.assertEqual(sorted(r["statement"]), ["t2_02"], r["statement"])

    def test_other_keywords_rejected(self):
        """A $d statement (which a comparison of formulas would not see) or any keyword the databases do not
        use is an error, in a database read for the statement check and in one the exporter writes."""
        text = db_text()
        self.assertTrue(pm_mm.parse_mm_db(text))
        i = text.index("  t5_63 $p")
        with_d = text[:i] + "  ${ $d p q $.\n" + text[i:].rstrip("\n") + "\n  $}\n"
        for bad, word in [(with_d, "$d"), (text + "$[ other.mm $]\n", "$[")]:
            with self.assertRaises(pm_mm.ExportError) as cm:
                pm_mm.parse_mm_db(bad)
            self.assertIn(word, str(cm.exception))
            with self.assertRaises(pm_mm.ExportError):
                pm_mm.check_statements(bad, index())
            with self.assertRaises(pm_mm.ExporterBug) as cm:
                pm_mm.database_entry("metamath/pm.mm", bad)
            self.assertIn(word, str(cm.exception))

    def test_f_typecode_checked(self):
        """Every $f must be wff and a variable: `w.p $f |- p $.` (which would make each use of p need a proof
        of it, where Lean's constructor takes any formula, and which neither direction of the comparison
        sees) is refused, in both databases; the databases as written pass."""
        for text in [db_text(), unfolded_text()]:
            self.assertTrue(pm_mm.parse_mm_db(text))     # the control
            self.assertEqual(text.count("w.p $f wff p $."), 1)
            for bad in ["w.p $f |- p $.", "w.p $f wff p q $.", "w.p $f wff ( $."]:
                with self.assertRaises(pm_mm.ExportError) as cm:
                    pm_mm.parse_mm_db(text.replace("w.p $f wff p $.", bad))
                self.assertIn("w.p: $f", str(cm.exception))
        with self.assertRaises(pm_mm.ExportError):
            pm_mm.check_statements(db_text().replace("w.p $f wff p $.", "w.p $f |- p $."), index())

    def test_citations_read_from_written_proof(self):
        """The citation check reads each proof as written: for every theorem of both databases, the labels
        its compressed proof's letters refer to are the index's `cites` (pm-unfolded.mm: without df- and
        cv-), and the check passes on the committed texts. With t2_73 replaced by pm2_73 (the same statement
        and proof, earlier in the file) in t2_74's label list of pm.mm, a proof that still verifies, it fails."""
        text, u, ix = db_text(), unfolded_text(), index()
        rule_lean = {lab: f"PM.Thm.{r}" for r, (lab, _) in pm_mm.RULES.items()}
        terms = {e["label"]: {"name": e["lean"], "inlined": e["inlined"], "uses_via_inlined": [],
                              "uses": [rule_lean.get(c) or f"PM.{c}" for c in e["cites"]
                                       if not c.startswith(("df-", "cv-"))]} for e in ix["theorems"]}
        wt, wu = pm_mm.written_citations(text), pm_mm.written_citations(u)
        for e in ix["theorems"]:
            self.assertEqual(wt[e["label"]], set(e["cites"]), e["label"])
            self.assertEqual(wu[e["label"]], {c for c in e["cites"] if not c.startswith(("df-", "cv-"))}, e["label"])
        pm_mm.check_written_citations(text, terms, "pm.mm")
        pm_mm.check_written_citations(u, terms, "pm-unfolded.mm")
        m = re.search(r"(?m)^\s*t2_74 \$p [^$]*\$=\s+\(([^)]*)\)", text)
        self.assertIsNotNone(m)
        self.assertEqual(len(re.findall(r"(?<!\S)t2_73(?!\S)", m.group(1))), 1)
        self.assertNotIn("pm2_73", m.group(1).split())
        self.assertLess(text.index("pm2_73 $p"), text.index("t2_74 $p"))
        bad = text[:m.start(1)] + re.sub(r"(?<!\S)t2_73(?!\S)", "pm2_73", m.group(1)) + text[m.end(1):]
        self.assertIn("pm2_73", pm_mm.written_citations(bad)["t2_74"])
        with self.assertRaises(pm_mm.ExporterBug) as cm:
            pm_mm.check_written_citations(bad, terms, "pm.mm")
        self.assertIn("pm2_73", str(cm.exception))
        # the build runs it on what it writes: a writer that cites another rule than the tree's (each ax- label
        # in a proof's list swapped for one the list lacks) stops the build, which passes unpatched
        _, _, _, export = built_test_export()
        sources = json.loads((ROOT / "data" / "pm_mm_sources.json").read_text(encoding="utf-8"))
        saved, rules = pm_mm.theorem_block, ["ax-mp", "ax-taut", "ax-add", "ax-perm", "ax-assoc", "ax-sum"]

        def swapped(head, lab, hyps, concl, hyp_labels, plist, letters):
            other = next(r for r in rules if r not in plist)
            return saved(head, lab, hyps, concl, hyp_labels,
                         [other if x.startswith("ax-") else x for x in plist], letters)
        pm_mm.build(export, sources, "test")
        try:
            pm_mm.theorem_block = swapped
            with self.assertRaises(pm_mm.ExporterBug) as cm:
                pm_mm.build(export, sources, "test")
        finally:
            pm_mm.theorem_block = saved
        self.assertIn("pm.mm, as written", str(cm.exception))

    def test_guards_fire(self):
        """The checks of the exporter's own output can fail: an ax- step instantiated with a judgment, and
        a proof citing other rules or theorems than the Lean term names, each stop the run; a rule node with
        more derivations than its rule's hypotheses is not exported (none is dropped)."""
        b = pm_mm.Builder(["p", "q", "r", "s"])
        ok = b.apply("ax-add", {"p": pm_mm.P, "q": pm_mm.Q}, [])[0]
        pm_mm.judgment_free(ok, b.frames)
        bad = b.apply("ax-add", {"p": pm_mm.dfj(pm_mm.P, pm_mm.P), "q": pm_mm.Q}, [])[0]
        with self.assertRaises(pm_mm.ExporterBug):
            pm_mm.judgment_free(bad, b.frames)
        self.assertFalse(issubclass(pm_mm.ExporterBug, pm_mm.ExportError))   # build's per-theorem except misses it
        t = {"name": "PM.x", "uses": ["PM.Thm.add", "PM.syl"], "uses_via_inlined": [], "inlined": []}
        self.assertEqual(pm_mm.term_match(t, {"ax-add", "syl", "df-imp", "cv-mp"}), "equal")
        for cited in [{"ax-perm", "syl"}, {"ax-add"}, {"ax-add", "syl", "kI"}]:
            with self.assertRaises(pm_mm.ExporterBug):
                pm_mm.term_match(t, cited)
        thm = {"label": "x", "lean": "PM.x", "hyps": [pm_mm.P], "concl": pm_mm.Q}
        node = {"rule": "add", "f": [{"v": "p"}, {"v": "q"}], "d": []}
        b.proof(node, thm, {"df_steps": 0, "casts": 0, "uses": set()})
        with self.assertRaises(pm_mm.ExportError) as cm:
            b.proof(dict(node, d=[{"hyp": 0}]), thm, {"df_steps": 0, "casts": 0, "uses": set()})
        self.assertIn("ax-add with 1 derivations, 0 needed", str(cm.exception))

    def test_cli_modes_do_what_they_say(self):
        """--from-json F --check fails even where the outputs are exactly what --from-json F writes (F's
        sources are not known); --no-lean-statements without --check, and --keep-json with --check, are
        refused, before Lean runs; with a subcommand, the build's options (and --check, but for sources) are
        refused before the subcommand runs (`plant --out F --from-json missing --check` once wrote F and
        returned 0); none of these writes a file."""
        _, _, _, export = built_test_export()
        sources = json.loads((ROOT / "data" / "pm_mm_sources.json").read_text(encoding="utf-8"))
        names = ["OUT_MM", "OUT_UNFOLDED", "OUT_INDEX", "OUT_DOC"]
        saved = {n: getattr(pm_mm, n) for n in names}
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            j = d / "export.json"
            j.write_text(json.dumps(export), encoding="utf-8")
            digest, commit = pm_mm.from_json_provenance(j)
            unfolded = []
            text, ix, md = pm_mm.build(export, sources, digest, commit, unfolded)
            files = list(zip([d / "pm.mm", d / "pm-unfolded.mm", d / "index.json", d / "index.md"],
                             [text, unfolded[0], json.dumps(ix, indent=1, ensure_ascii=False) + "\n", md]))
            for p, t in files:
                p.write_bytes(t.encode("utf-8"))
            before = {p: p.read_bytes() for p, _ in files}
            err = io.StringIO()
            try:
                for n, (p, _) in zip(names, files):
                    setattr(pm_mm, n, p)
                with contextlib.redirect_stderr(err):
                    self.assertEqual(pm_mm.write_or_check(files, True), 0)     # the control: up to date
                    codes = [pm_mm.main(["--from-json", str(j), "--check", "--no-lean-statements"]),
                             pm_mm.main(["--from-json", str(j), "--check"]),
                             pm_mm.main(["--from-json", str(j), "--no-lean-statements"]),
                             pm_mm.main(["--no-lean-statements"]),
                             pm_mm.main(["--check", "--no-lean-statements", "--keep-json", str(d / "kept.json")])]
                    out = d / "planted.mm"
                    sub = [pm_mm.main(["plant", "--out", str(out), "--from-json", str(d / "missing"), "--check"]),
                           pm_mm.main(["plant", "--out", str(out), "--no-lean-statements"]),
                           pm_mm.main(["plant", "--out", str(out), "--keep-json", str(d / "kept.json")]),
                           pm_mm.main(["audit", "--metamath", str(d / "missing"), "--check"]),
                           pm_mm.main(["sources", "--html", str(d / "missing.html"), "--from-json", str(j)])]
            finally:
                for n, p in saved.items():
                    setattr(pm_mm, n, p)
            self.assertEqual(codes, [1, 1, 2, 2, 2], err.getvalue()[-2000:])
            self.assertEqual(sub, [2, 2, 2, 2, 2], err.getvalue()[-2000:])
            log = err.getvalue()
            self.assertEqual(log.count("--check with --from-json: the sources of the export F are not known"), 2)
            self.assertEqual(log.count("--no-lean-statements is taken only with --check"), 2)
            self.assertEqual(log.count("--keep-json is refused with --check"), 1)
            for msg in ["plant does not take --from-json, --check", "plant does not take --no-lean-statements",
                        "plant does not take --keep-json", "audit does not take --check",
                        "sources does not take --from-json"]:
                self.assertIn(msg, log)
            self.assertNotIn("lake build", log)
            self.assertNotIn("metamath.exe did not run", log)
            self.assertEqual({p: p.read_bytes() for p, _ in files}, before)
            self.assertEqual(sorted(x.name for x in d.iterdir()),
                             sorted(["export.json"] + [p.name for p, _ in files]))

    def test_source_changed_during_run_stops_it(self):
        """The files the export reads are read again after the build and the export: if their bytes differ
        from those the digest and the source commit were taken from, the run stops (exit 2) and writes
        nothing. Shown with the Lean step replaced by the test export and a second reading of the subject
        list with a line added; the control, the same run with the same bytes, gets past the check."""
        _, _, _, export = built_test_export()
        real = pm_mm.source_bytes()
        rel = "data/pm_mm_roots.txt"
        names = ["OUT_MM", "OUT_UNFOLDED", "OUT_INDEX", "OUT_DOC", "source_bytes", "run_lean"]
        saved = {n: getattr(pm_mm, n) for n in names}
        codes, logs = [], []
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            for changed in [False, True]:
                calls = []

                def reread():
                    calls.append(1)
                    return dict(real, **{rel: real[rel] + b"PM.extra\n"}) if changed and len(calls) > 1 else real
                err = io.StringIO()
                try:
                    for n, f in zip(names[:4], ["pm.mm", "pm-unfolded.mm", "index.json", "index.md"]):
                        setattr(pm_mm, n, d / f)
                    pm_mm.source_bytes = reread
                    pm_mm.run_lean = lambda out: out.write_text(json.dumps(export), encoding="utf-8")
                    with contextlib.redirect_stderr(err):
                        codes.append(pm_mm.main(["--check", "--no-lean-statements"]))
                finally:
                    for n, v in saved.items():
                        setattr(pm_mm, n, v)
                logs.append(err.getvalue())
            self.assertEqual(list(d.iterdir()), [])
        self.assertEqual(codes, [1, 2], logs)     # the control: past the check, the outputs differ (none exist)
        self.assertNotIn("changed while it ran", logs[0])
        self.assertIn("differs from what the exporter produces", logs[0])
        self.assertIn(f"a file the export reads changed while it ran ({rel})", logs[1])

    def test_subject_accounted_for(self):
        """Every root is exported or listed as not exported, with a reason; nothing else is listed."""
        ix = index()
        roots = [l.strip() for l in (ROOT / "data" / "pm_mm_roots.txt").read_text(encoding="utf-8").splitlines()
                 if l.strip() and not l.startswith("#")]
        exported = {e["lean"] for e in ix["theorems"]}
        missing = {n["lean"]: n["reason"] for n in ix["not_exported"]}
        for r in roots:
            self.assertTrue((r in exported) != (r in missing), r)
            if r in missing:
                self.assertTrue(missing[r].strip(), r)
        self.assertEqual(ix["subject"]["count"], len(roots))
        self.assertEqual(ix["subject"]["exported"], len([r for r in roots if r in exported]))
        for e in ix["theorems"]:
            self.assertEqual(e["label"], e["lean"][len("PM."):])
            self.assertEqual(e["pm"] is None, not re.fullmatch(r"PM\.(t|pm)\d+_\d+", e["lean"]), e["lean"])

    def test_base_traced_to_pm(self):
        """Each $a from PM names its number and page, as data/vol1.jsonl has them; each other $a says why
        it is there; the database's comments say the same."""
        vol1 = pm_mm.load_vol1()
        sources = json.loads((ROOT / "data" / "pm_mm_sources.json").read_text(encoding="utf-8"))["quotes"]
        names = json.loads((ROOT / "data" / "naming" / "pm_names.json").read_text(encoding="utf-8"))["names"]
        text = db_text()
        for e in index()["base"]:
            if e["from_pm"]:
                self.assertEqual(vol1[e["pm"]]["page"], e["page"], e["label"])
                quoted = sources[e["pm"]]["text"] if e["pm"] in sources else vol1[e["pm"]]["statement"]
                self.assertEqual(e["transcription"], quoted, e["label"])
                self.assertIn(pm_mm.ascii_text(quoted), text, e["label"])
                self.assertEqual(e["pm_name"], next((n["name"] for n in names if n["number"] == e["pm"]), None))
                name = f" ({e['pm_name']})" if e["pm_name"] else ""
                self.assertIn(f"{e['label']}: PM {e['pm']}{name}, Vol. I (1910) p. {e['page']}.", text)
                self.assertTrue(e["label"].startswith(("ax-", "df-")), e["label"])
            else:
                self.assertTrue(e["why"].strip(), e["label"])
                self.assertTrue(e["label"].startswith(("cv-", "w")), e["label"])
        self.assertIn("$( ---- Not from PM's text: constants, variables, formula building, the syntax of judgments. $)",
                      text)
        self.assertIn("$( ---- Not from PM's text: Metamath scaffolding (the use of definitions). $)", text)

    def test_docs_counts(self):
        """docs/PM_MM.md's counts are the index's."""
        ix = index()
        doc = (ROOT / "docs" / "PM_MM.md").read_text(encoding="utf-8")
        s = ix["subject"]
        self.assertIn(f"**{s['exported']} of the {s['count']}**", doc)
        self.assertIn(f"{len(ix['theorems'])} theorems", doc)
        numbered = [e for e in ix["theorems"] if e["pm"]]
        self.assertIn(f"{len(numbered)}\nof them PM propositions", doc)
        self.assertIn(f"{len(ix['theorems']) - len(numbered)} derived rules", doc)
        for n in s["not_exported"]:
            self.assertIn(f"`{n['lean']}`", doc)
        dbs = {d["file"]: d for d in ix["databases"]}
        d, u = dbs["metamath/pm.mm"], dbs["metamath/pm-unfolded.mm"]
        c = d["assumed_by_class"]
        self.assertIn(f"{d['assumed']} assumed statements", doc)
        self.assertIn(f"{len(c['from_pm'])} from PM", doc)
        self.assertIn(f"{len(c['formula_building'])} formula-building", doc)
        self.assertIn(f"{len(c['scaffolding_not_from_pm'])} scaffolding statements not from PM", doc)
        for lab in c["formula_building"] + c["scaffolding_not_from_pm"]:
            self.assertIn(f"`{lab}`", doc)
        self.assertIn(f"assumes only {u['assumed']}", doc)
        self.assertEqual(u["assumed"], len(pm_mm.UNFOLDED_BASE))

    def test_compressed_numbers(self):
        """Metamath's compressed-proof numbering (spec, appendix B)."""
        for n, s in {1: "A", 20: "T", 21: "UA", 40: "UT", 41: "VA", 120: "YT", 121: "UUA", 620: "YYT"}.items():
            self.assertEqual(pm_mm.encode_num(n), s, n)

    def test_plant_alters_one_step(self):
        text = db_text()
        bad, what = pm_mm.plant(text, "t2_02")
        self.assertNotEqual(bad, text)
        diff = [(a, b) for a, b in zip(text, bad) if a != b]
        self.assertEqual(diff, [("A", "B")], what)

    def test_exporter_paths(self):
        """The exporter on theorems written for this test: a cast and two inlined theorems are exported
        (and unfolded for pm-unfolded.mm); a `sorry`, an axiom, a cast that unfolding cannot justify, and a
        theorem citing one of them are listed as not exported, each with its reason. (The repository has no
        cast and inlines nothing.) TestPmMmVerifiers has the verifiers check the two databases written."""
        _, ix, unfolded, _ = built_test_export()
        got = {e["lean"]: e for e in ix["theorems"]}
        why = {n["lean"]: n["reason"] for n in ix["not_exported"]}
        self.assertEqual(got["PM.PMMMTest.castOk"]["casts"], 1)
        self.assertIn("PM.Pf.intro", got["PM.PMMMTest.castOk"]["inlined"])
        self.assertIn("PM.Pf.dist", got["PM.PMMMTest.distOk"]["inlined"])
        self.assertIn("cannot read", why["PM.PMMMTest.withSorry"])
        self.assertIn("cannot read", why["PM.PMMMTest.usesAx"])
        self.assertIn("differ after unfolding", why["PM.PMMMTest.badCast"])
        self.assertIn("not (yet) exported", why["PM.PMMMTest.citesBad"])
        self.assertIn("castOk $p", unfolded)

    def test_verifier_pins_named(self):
        """docs/PM_MM.md names each verifier's repository and the commit scripts/pm_mm/fetch_verifiers.sh
        pins (the pins are read from the script, so a new pin fails this until the page names it); each
        file fetched by URL has its sha256 pinned; the script prints each verifier's setting as the file
        test_workflow_requires_the_verifiers expects in its directory."""
        pins = fetch_pins()
        self.assertEqual(sorted(pins), ["CHECKMM", "METAMATH_EXE", "MMVERIFY"])
        doc = (ROOT / "docs" / "PM_MM.md").read_text(encoding="utf-8")
        for name, pin in pins.items():
            self.assertRegex(pin["COMMIT"], r"\A[0-9a-f]{40}\Z", name)
            self.assertIn(pin["REPO"].removeprefix("https://"), doc, name)
            self.assertIn(f"`{pin['COMMIT']}`", doc, name)
            if name != "METAMATH_EXE":      # fetched by git at the commit; the others by URL
                self.assertRegex(pin.get("SHA256", ""), r"\A[0-9a-f]{64}\Z", name)
        script = FETCH_SCRIPT.read_text(encoding="utf-8")
        printed = re.search(r"(?m)^printf '(PM_MM_[^']*)' (.*)$", script)
        self.assertIsNotNone(printed)
        self.assertEqual(printed.group(1), "".join(f"{v}=%s\\n" for v in VERIFIER_FILES))
        self.assertEqual(printed.group(2).split(), [f'"$dir/{f}"' for f in VERIFIER_FILES.values()])

    def test_fetch_reuses_only_a_full_record(self):
        """fetch_verifiers.sh's `built_ok`, run on its own: a record of the two binaries, as the script writes
        it, passes (the control); the same record with only its first line, with a line twice, or with a
        binary changed after it was written fails, so that `sha256sum --check` never checks one binary
        alone."""
        func = re.search(r"(?ms)^built_ok\(\) \{\n.*?^\}\n", FETCH_SCRIPT.read_text(encoding="utf-8"))
        self.assertIsNotNone(func)
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            for name in ["metamath", "checkmm"]:
                (d / name).write_bytes(name.encode())
            full = subprocess.run(["sha256sum", "metamath", "checkmm"], cwd=d, capture_output=True, text=True,
                                  check=True).stdout

            def ok(record):
                (d / "built.sha256").write_text(record, encoding="utf-8")
                return subprocess.run(["bash", "-c", func.group(0) + 'dir=$1; built_ok', "-", str(d)]).returncode
            first = full.splitlines(keepends=True)[0]
            self.assertEqual(ok(full), 0)
            self.assertNotEqual(ok(first), 0)
            self.assertNotEqual(ok(full + first), 0)
            (d / "checkmm").write_bytes(b"another binary")
            self.assertNotEqual(ok(full), 0)

    def test_workflow_requires_the_verifiers(self):
        """The CI workflow, read as YAML (parse_workflow): the step that runs tests/run_all.sh sets
        PM_MM_REQUIRE_VERIFIERS to "1" and exports the three verifier variables, each to its file in the
        directory the fetch step builds into, which comes first and which the cache restores keyed on the
        script, and neither the step nor the job has an `if:` or a `continue-on-error:`. With the flag "0",
        with the exports commented out, or with an `if:` or a `continue-on-error:` on the step or the job, the
        check fails; with a comment after the flag's quoted value it passes."""
        ci = WORKFLOW.read_text(encoding="utf-8")
        self.assertEqual(workflow_problems(ci), [])
        flag = 'PM_MM_REQUIRE_VERIFIERS: "1"'
        self.assertEqual(ci.count(flag), 1)
        off = ci.replace(flag, 'PM_MM_REQUIRE_VERIFIERS: "0"')
        self.assertIn("PM_MM_REQUIRE_VERIFIERS is '0', not \"1\"", workflow_problems(off))
        commented = ci
        for v in VERIFIER_FILES:
            line = re.search(rf"(?m)^( *)(export {v}=.*)$", commented)
            self.assertIsNotNone(line, v)
            commented = commented.replace(line.group(0), f"{line.group(1)}# {line.group(2)}")
        problems = workflow_problems(commented)
        for v in VERIFIER_FILES:
            self.assertIn(f"{v} is None, not", " ".join(problems))
        self.assertTrue(workflow_problems(ci.replace("bash tests/run_all.sh", "true")))
        step, job = "      - name: Run all checks\n", "    runs-on: ubuntu-latest\n"
        self.assertEqual((ci.count(step), ci.count(job)), (1, 1))
        for key, value in [("if", "github.event_name == 'push'"), ("continue-on-error", "true")]:
            self.assertIn(f"the step 'Run all checks' has {key}:",
                          workflow_problems(ci.replace(step, f"{step}        {key}: {value}\n")))
            self.assertIn(f"the job has {key}:", workflow_problems(ci.replace(job, f"{job}    {key}: {value}\n")))
        self.assertEqual(workflow_problems(ci.replace(flag, flag + "  # a verifier not named fails")), [])

    def test_audit_reads_exit_code_and_closing_line(self):
        """`pm_mm.py audit` agrees with a stand-in for metamath.exe that prints the index's axioms and the
        closing line and exits 0 (the control), and fails, without a traceback, when the same output comes
        with exit 1, without the closing line, with the closing line only inside another line (an echoed
        file name), or with a line starting with ?, and when the program does not start."""
        ix = index()
        tables = ""
        for e in ix["theorems"]:
            ax = sorted(e["axioms"]["pm_primitive"] + e["axioms"]["pm_definitions"] + e["axioms"]["scaffolding"])
            tables += (f'Statement "{e["label"]}" assumes the following axioms ($a statements):\n  {" ".join(ax)}\n'
                       if ax else f'Statement "{e["label"]}" assumes no axioms.\n')
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            cases = [(fake_program(d, "good", tables + METAMATH_DONE_LINE + "\n", 0), 0),
                     (fake_program(d, "exit1", tables + METAMATH_DONE_LINE + "\n", 1), 1),
                     (fake_program(d, "nodone", tables, 0), 1),
                     (fake_program(d, "echoed", f'Reading source file "/x/{METAMATH_DONE_LINE}mm"...\n' + tables, 0), 1),
                     (fake_program(d, "error", tables + "?Error on line 1\n" + METAMATH_DONE_LINE + "\n", 0), 1),
                     (d / "missing", 1)]
            for exe, want in cases:
                err = io.StringIO()
                with contextlib.redirect_stderr(err):
                    got = pm_mm.audit(str(ROOT / "metamath" / "pm.mm"), str(exe), None, ix)
                self.assertEqual(got, want, f"{exe.name}: {err.getvalue()[-1000:]}")
                if want:
                    self.assertIn("ERROR", err.getvalue())

    def test_verdict_needs_a_completed_run(self):
        """A verdict is read only from a run that started and completed: a program that is missing, prints a
        verifier's success line and exits 1, exits 0 with no output, or exits 0 with the success line only
        inside another line (an echoed file name) is 'unclear' for metamath.exe and mmverify.py, and so is
        mmverify.py's exit 0 with its success line beside an MMError line; the controls, each tool's success
        output with exit 0, are accepts. checkmm, which prints nothing when it accepts, reads exit 0 as an
        accept, and so a program that always exits 0 fails `assert_accepts`, which also requires a rejection."""
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            db = ROOT / "metamath" / "pm.mm"
            for var in VERIFIERS:
                self.assertEqual(verdict(var, db, exe=d / "missing")[0], "unclear", var)
            for name, out, code, want in [
                    ("done", "MM> verify proof *\n" + METAMATH_DONE_LINE + "\n", 0, "accept"),
                    ("done-exit1", METAMATH_DONE_LINE + "\n", 1, "unclear"), ("silent", "", 0, "unclear"),
                    ("echoed", f'Reading source file "/x/{METAMATH_DONE_LINE}mm"... 10 bytes\n', 0, "unclear")]:
                self.assertEqual(verdict("PM_MM_METAMATH", db, exe=fake_program(d, name, out, code))[0], want, name)
            for name, out, code, want in [
                    ("py-ok", 'Reading source file "x.mm"...\nNo errors were found.\n', 0, "accept"),
                    ("py-exit1", "No errors were found.\n", 1, "unclear"), ("py-silent", "", 0, "unclear"),
                    ("py-mixed", "MMError: Proof stack entry does not match\nNo errors were found.\n", 0, "unclear"),
                    ("py-echoed", 'Reading source file "No errors were found.mm"...\n', 0, "unclear")]:
                exe = fake_program(d, name, out, code, python=True)
                self.assertEqual(verdict("PM_MM_MMVERIFY", db, exe=exe)[0], want, name)
            always = fake_program(d, "always", "", 0)
            self.assertEqual(verdict("PM_MM_CHECKMM", db, exe=always)[0], "accept")
            with self.assertRaises(AssertionError):
                TestPmMmVerifiers("test_checkmm_databases").assert_accepts("PM_MM_CHECKMM", db, db_text(),
                                                                            "t2_02", exe=always)


class TestPmMmVerifiers(unittest.TestCase):
    """The databases checked by the Metamath verifiers named in the environment (module docstring)."""

    @classmethod
    def setUpClass(cls):
        if REQUIRE:
            bad = [why for why in map(identifies_itself, VERIFIERS) if why]
            if bad:
                raise AssertionError("PM_MM_REQUIRE_VERIFIERS is set, so every verifier must be named and "
                                     "identify itself: " + "; ".join(bad))

    def need(self, var):
        if not os.environ.get(var):
            self.skipTest(f"{var} is not set ({VERIFIERS[var]})")

    def assert_verdict(self, var, path, want, label=None, exe=None):
        got, out = verdict(var, path, exe)
        self.assertEqual(got, want, f"{VERIFIERS[var]} on {path}: {out[-2000:]}")
        if label and var == "PM_MM_METAMATH":
            self.assertRegex(out, rf'(?s)\?Error.*?label\s+"{label}"')     # rejected at the altered proof
        elif label and var == "PM_MM_CHECKMM":
            self.assertIn(f"theorem {label} ", out)

    def assert_accepts(self, var, path, text, label=None, exe=None):
        """The verifier accepts the database at `path` (whose text is `text`) and, in the same test, rejects a
        copy of it with one step of a proof altered (first_plantable: `label`'s proof, or the first it can
        alter), at that theorem: an accept that a program verifying nothing could also give (checkmm's is
        its exit code alone) never stands alone."""
        self.assert_verdict(var, path, "accept", exe=exe)
        planted, label = first_plantable(text, label)
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / f"planted-{pathlib.Path(path).name}"
            p.write_bytes(planted.encode("utf-8"))
            self.assert_verdict(var, p, "reject", label, exe=exe)

    def check_databases(self, var):
        """Both databases are accepted; a copy of each with one step of t2_02's proof altered is rejected."""
        self.need(var)
        for name, text in [("pm.mm", db_text()), ("pm-unfolded.mm", unfolded_text())]:
            self.assert_accepts(var, ROOT / "metamath" / name, text, "t2_02")

    def check_false_rule(self, var):
        """Why pm-unfolded.mm matters: pm.mm with one false definitional rule added proves -. ( p \\/ -. p ),
        and the verifier accepts it; the same proof without the rule is rejected (the control: what is
        accepted is the rule's doing). pm-unfolded.mm has no definitional rule to add one beside."""
        self.need(var)
        text = db_text()
        self.assertIn("t2_11 $p |- ( p \\/ -. p ) $=", text)
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "false-rule.mm"
            p.write_text(text + FALSE_RULE + FALSE_PROOF, encoding="utf-8")
            self.assert_verdict(var, p, "accept")
            p = pathlib.Path(d) / "no-rule.mm"
            p.write_text(text + FALSE_PROOF, encoding="utf-8")
            self.assert_verdict(var, p, "reject", "bad")

    def check_test_theorems(self, var):
        """Both databases written from the theorems of TEST_DECLS (a cast, two inlined theorems) verify, and a
        copy of each with one step altered is rejected."""
        self.need(var)
        text, _, unfolded, _ = built_test_export()
        with tempfile.TemporaryDirectory() as d:
            for name, t in [("t.mm", text), ("t-unfolded.mm", unfolded)]:
                (pathlib.Path(d) / name).write_text(t, encoding="utf-8")
                self.assert_accepts(var, pathlib.Path(d) / name, t)

    def test_metamath_databases(self):
        self.check_databases("PM_MM_METAMATH")

    def test_checkmm_databases(self):
        self.check_databases("PM_MM_CHECKMM")

    def test_mmverify_databases(self):
        self.check_databases("PM_MM_MMVERIFY")

    def test_metamath_false_rule(self):
        self.check_false_rule("PM_MM_METAMATH")

    def test_checkmm_false_rule(self):
        self.check_false_rule("PM_MM_CHECKMM")

    def test_mmverify_false_rule(self):
        self.check_false_rule("PM_MM_MMVERIFY")

    def test_metamath_test_theorems(self):
        self.check_test_theorems("PM_MM_METAMATH")

    def test_checkmm_test_theorems(self):
        self.check_test_theorems("PM_MM_CHECKMM")

    def test_mmverify_test_theorems(self):
        self.check_test_theorems("PM_MM_MMVERIFY")

    def test_metamath_axioms_agree_with_index(self):
        """For every theorem of pm.mm, metamath.exe's `show trace_back ... /axioms` finds the ax-, df- and
        cv- statements the index lists (pm_mm.py audit, which also requires exit 0 and the closing line)."""
        self.need("PM_MM_METAMATH")
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code = pm_mm.audit(str(ROOT / "metamath" / "pm.mm"), os.environ["PM_MM_METAMATH"], None, index())
        self.assertEqual(code, 0, err.getvalue()[-2000:])
        n = len(index()["theorems"])
        self.assertIn(f"metamath.exe trace_back: {n} of {n} theorems agree with the index", err.getvalue())


TEST_ROOTS = ["castOk", "distOk", "withSorry", "usesAx", "badCast", "citesBad"]
TEST_DECLS = """
namespace PM.PMMMTest
open PM F
theorem castOk (a b : F) (d : Pf [a] b) : Thm (imp a b) := Pf.intro (Γ := []) d
theorem distOk (g a b : F) : Thm (imp (imp g (imp a b)) (imp (imp g a) (imp g b))) := Pf.dist [g] a b
theorem withSorry (p : F) : Thm p := sorry
axiom badAx (p : F) : Thm p
theorem usesAx (p : F) : Thm (neg p) := badAx (neg p)
axiom badEq (p : F) : p = neg p
theorem badCast (p : F) (h : Thm p) : Thm (neg p) := Eq.mp (congrArg Thm (badEq p)) h
theorem citesBad (p : F) : Thm (neg (neg p)) := usesAx (neg p)
end PM.PMMMTest
"""


if __name__ == "__main__":
    unittest.main()

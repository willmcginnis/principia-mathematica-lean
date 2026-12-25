#!/usr/bin/env python3
"""Generate the String-free twin of ✱1–✱5 and its bridge (docs/GENERIC_TWIN.md).

The twin is the released development of ✱1–✱5 (PM/Basic.lean, PM/Statements.lean, PM/Replay.lean,
PM/Derived.lean, PM/Replay2.lean) with the type of variable names made a parameter: formulas are
`PM.Generic.F N` for any `N : Type`, where the released `PM.F` names its variables by strings. It is
written to PM/Generic/ (the five files and the entry file PM/Generic.lean), by these edits only:

- `F` is declared without injectivity lemmas (`set_option genInjectivity false`), which no proof uses
  and which Lean proves with `propext`;
- every bare `F` used as a type becomes `F N` (`(F N)` as an argument, as in `List (F N)`), with
  `variable {N : Type}` after the file's `open` line (in PM/Basic.lean, which has none, after `F`);
  `String` in `F.var`'s type becomes `N`;
- the namespace `PM` becomes `PM.Generic`, and `import PM.X` becomes `import PM.Generic.X`;
- dropped: `F`'s `deriving` clause, the semantics of PM/Basic.lean (`F.eval`, `sound`,
  `not_thm_of_countermodel`, `F.vars`, `assignments`, `F.isTaut`), the 193 truth-table checks of
  PM/Statements.lean (`check_s…_tautology`, which evaluate formulas over strings), and the two tactic
  macros of PM/Derived.lean (`intro_`, `split_iff`, which name the released `PM.Pf`);
- `Pf.nth`, `Pf.hyN` and `Pf.hy` take the formula returned out of range as an explicit first argument
  `d`, where the released `nth` returns `.var ""`; the three calls in `Pf.orE_schema` pass `c`.

Anything else in those files that the generator does not expect (a context of `F` it has no rule for,
a declaration added to the semantics, a changed `nth`) stops it with exit 2, rather than being copied
or edited by a guess.

It also writes PM/GenericInstances.lean, the bridge, which PM.lean imports, so that every `lake build`
checks it (outside PM/Generic/, which imports nothing released and names no String; and not a root in
lakefile.toml, a file the Metamath export reads and records in metamath/pm.mm): the translations `ofF : PM.F → F String` and `toF : F String → PM.F`, proved
inverse (`toF_ofF`, `ofF_toF`); `thm_toF` and `thm_ofF`, which carry theorems both ways; and one check
theorem for each of the 193 released ✱1–✱5 propositions (the five primitive propositions, `Thm`'s
constructors, and the 188 theorems of PM/Replay.lean and PM/Replay2.lean), `check_instance_<name>`, whose
type is the released declaration's own (`type_of%`) and whose proof is the twin's declaration at
`N := String`. The lock's other three released rows (`PM.sound`, `PM.complete`,
`PM.star1_4_variant_not_a_theorem`) are about the semantics, which the twin leaves out, and have none.

Usage (from anywhere; paths are found from this file):
  python3 scripts/gen_generic.py            write the seven files
  python3 scripts/gen_generic.py --check    write nothing; exit 1 if a committed file differs from what
                                            would be written, or PM/Generic/ holds a file not written
  python3 scripts/gen_generic.py --version
Exit codes: 0 ok · 1 --check found a difference · 2 usage, or a source not in the shape expected.
"""
import logging
import pathlib
import re
import sys

VERSION = "1.0.0"
RELEASED = "2026-12-25"

ROOT = pathlib.Path(__file__).resolve().parent.parent
log = logging.getLogger("gen_generic")

# the released files, in the order of their imports, and their twins
SOURCES = ["Basic", "Statements", "Replay", "Derived", "Replay2"]
TWIN_DIR = "PM/Generic"
ENTRY = "PM/Generic.lean"
BRIDGE = "PM/GenericInstances.lean"


class Shape(Exception):
    """A source is not in the shape the generator expects."""


def split(text):
    """The text as segments (kind, string), kind `code`, `comment` (`--` to the end of the line, or
    `/- … -/`, which nest) or `string` (a string literal). Joined, the segments are the text."""
    segs, start, i, n = [], 0, 0, len(text)

    def code_until(j):
        if start < j:
            segs.append(("code", text[start:j]))

    while i < n:
        if text.startswith("/-", i):
            code_until(i)
            j, depth = i, 0
            while j < n:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
                if depth == 0:
                    break
            if depth:
                raise Shape("an unclosed block comment")
            segs.append(("comment", text[i:j]))
            i = start = j
        elif text.startswith("--", i):
            code_until(i)
            j = text.find("\n", i)
            j = n if j < 0 else j
            segs.append(("comment", text[i:j]))
            i = start = j
        elif text[i] == '"':
            code_until(i)
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            if j >= n:
                raise Shape("an unclosed string literal")
            segs.append(("string", text[i:j + 1]))
            i = start = j + 1
        else:
            i += 1
    code_until(n)
    assert "".join(s for _, s in segs) == text
    return segs


BARE_F = re.compile(r"(?<![\w.'])F(?![\w.'])")
PREV = re.compile(r"(\S+)\s*$")


def retype_code(code, where):
    """One segment of code with each bare `F` used as a type given the parameter `N`."""
    out, last = [], 0
    for m in BARE_F.finditer(code):
        prev = PREV.search(code[:m.start()])
        prev = prev.group(1) if prev else ""
        if prev.endswith((":", "→")):
            new = "F N"
        elif prev.endswith("List"):
            new = "(F N)"
        elif prev.endswith("open"):
            new = "F"           # `open F`: the namespace
        else:
            raise Shape(f"{where}: `F` after {prev!r}, a context the generator has no rule for")
        out += [code[last:m.start()], new]
        last = m.end()
    out.append(code[last:])
    return "".join(out)


def retype(text, where):
    return "".join(retype_code(s, where) if k == "code" else s for k, s in split(text))


def code_only(text):
    """The code of a Lean text, each comment and string literal replaced by a space."""
    return "".join(s if k == "code" else " " for k, s in split(text))


def string_free(text, where):
    """Stop unless the code of a Lean text names no `String` and holds no string literal."""
    literals = [s for k, s in split(text) if k == "string"]
    if literals:
        raise Shape(f"{where}: a string literal in what the twin keeps: {literals[0]}")
    if re.search(r"(?<![\w.'])String(?![\w'])", code_only(text)):
        raise Shape(f"{where}: `String` in what the twin keeps")


def declared(text):
    """The names a Lean text declares at the start of a line (theorems, defs, inductives, macros)."""
    names = re.findall(r"^(?:@\[[^\]]*\]\s*)?(?:theorem|def|inductive|abbrev)\s+([\w.']+)", code_only(text), re.M)
    names += [f"macro {m}" for m in re.findall(r'^macro "(\w+)"', text, re.M)]
    return names


def replace_once(text, old, new, where):
    if text.count(old) != 1:
        raise Shape(f"{where}: expected exactly one occurrence of\n{old}\nfound {text.count(old)}")
    return text.replace(old, new)


def rename_module(text, src):
    """Imports, namespace and `variable`, common to every twin file."""
    imports = re.findall(r"^import (\S+)$", text, re.M)
    for m in imports:
        if m not in {f"PM.{s}" for s in SOURCES}:
            raise Shape(f"PM/{src}.lean imports {m}, which has no twin")
    text = re.sub(r"^import PM\.(\w+)$", r"import PM.Generic.\1", text, flags=re.M)
    ends = re.findall(r"^end PM$", text, re.M)
    if text.count("\nnamespace PM\n") != 1 or len(ends) != 1:
        raise Shape(f"PM/{src}.lean: expected one `namespace PM` … `end PM`")
    text = text.replace("\nnamespace PM\n", "\nnamespace PM.Generic\n")
    text = re.sub(r"^end PM$", "end PM.Generic", text, flags=re.M)
    if src != "Basic":
        m = re.search(r"^namespace PM\.Generic\nopen [^\n]*\n", text, re.M)
        if not m:
            raise Shape(f"PM/{src}.lean: expected an `open` line right after `namespace PM`")
        text = text[:m.end()] + "variable {N : Type}\n" + text[m.end():]
    return text


def header(src, note=""):
    return (f"-- Generated by scripts/gen_generic.py from PM/{src}.lean; do not edit.\n"
            f"-- The twin of PM/{src}.lean over formulas `F N`, for any type `N` of variable names{note}"
            f" (docs/GENERIC_TWIN.md).\n")


# --- PM/Basic.lean -------------------------------------------------------------------------------------

BASIC_KEPT = ["F", "F.imp", "F.and", "F.iff", "Thm"]
BASIC_DROPPED = ["F.eval", "sound", "not_thm_of_countermodel", "F.vars", "assignments", "F.isTaut"]
SEMANTICS = "/-- Two-valued semantics, for soundness and counter-models. -/\n"
F_RELEASED = """inductive F where
  | var : String → F
  | neg : F → F
  | or  : F → F → F
  deriving DecidableEq, Repr, Inhabited
"""
F_TWIN = """-- no injectivity lemmas (`F.var.injEq` …): no proof uses them, and Lean proves them with `propext`
set_option genInjectivity false in
inductive F (N : Type) where
  | var : N → F N
  | neg : F N → F N
  | or  : F N → F N → F N

variable {N : Type}
"""


def basic(text):
    if text.count(SEMANTICS) != 1:
        raise Shape("PM/Basic.lean: the semantics no longer start where expected")
    kept, dropped = text.split(SEMANTICS)
    if declared(kept) != BASIC_KEPT or declared(SEMANTICS + dropped) != BASIC_DROPPED:
        raise Shape(f"PM/Basic.lean declares {declared(kept)} then {declared(dropped)}; the generator keeps "
                    f"{BASIC_KEPT} and drops {BASIC_DROPPED}: decide what the twin takes of the change")
    kept = replace_once(kept, F_RELEASED, "@@INDUCTIVE@@", "PM/Basic.lean")
    if "String" in code_only(kept):
        raise Shape("PM/Basic.lean: `String` outside `F.var` in what the twin keeps")
    kept = retype(kept, "PM/Basic.lean").replace("@@INDUCTIVE@@", F_TWIN)
    return header("Basic", "; the semantics are left out") + rename_module(kept + "end PM\n", "Basic")


# --- PM/Statements.lean ----------------------------------------------------------------------------------

CHECK_LINE = re.compile(r"^theorem check_s\w+_tautology : .* := by decide\n", re.M)


def statements(text):
    lines = text.splitlines(keepends=True)
    if not lines[0].startswith("-- Generated by scripts/gen_lean.py"):
        raise Shape("PM/Statements.lean: not the file gen_lean.py writes")
    checks = CHECK_LINE.findall(text)
    text = CHECK_LINE.sub("", "".join(lines[1:]))
    if any(not n.startswith("s") for n in declared(text)):
        raise Shape(f"PM/Statements.lean: declarations other than `s…` and the checks: "
                    f"{[n for n in declared(text) if not n.startswith('s')]}")
    if len(checks) != len(declared(text)):
        raise Shape(f"PM/Statements.lean: {len(declared(text))} statements, {len(checks)} truth-table checks")
    return header("Statements", "; the truth-table checks are left out") + rename_module(retype(text, "PM/Statements.lean"), "Statements")


# --- PM/Derived.lean ------------------------------------------------------------------------------------

NTH_RELEASED = """/-- The `n`-th hypothesis of a context (0-based, oldest first). -/
def nth : List F → Nat → F
  | [], _ => .var ""
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth l n

theorem hyN : ∀ (Γ : List F) (n : Nat), n < Γ.length → Pf Γ (nth Γ n)
  | [], n, h => absurd h (Nat.not_lt_zero n)
  | g :: Γ, 0, _ => self_ctx Γ g
  | _ :: Γ, n + 1, h => kI (hyN Γ n (Nat.lt_of_succ_lt_succ h))

/-- Use the `n`-th hypothesis (0-based, oldest first): `hy n rfl`. The bound is an explicit argument,
    checked by evaluation. -/
theorem hy {Γ : List F} (n : Nat) (h : Nat.ble (n + 1) Γ.length = true) : Pf Γ (nth Γ n) :=
  hyN Γ n (Nat.le_of_ble_eq_true h)
"""
NTH_TWIN = """/-- The `n`-th hypothesis of a context (0-based, oldest first); `d` out of range, which a proof never
    reaches (the released `nth` returns `.var ""`, a string). -/
def nth (d : F N) : List (F N) → Nat → F N
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth d l n

theorem hyN (d : F N) : ∀ (Γ : List (F N)) (n : Nat), n < Γ.length → Pf Γ (nth d Γ n)
  | [], n, h => absurd h (Nat.not_lt_zero n)
  | g :: Γ, 0, _ => self_ctx Γ g
  | _ :: Γ, n + 1, h => kI (hyN d Γ n (Nat.lt_of_succ_lt_succ h))

/-- Use the `n`-th hypothesis (0-based, oldest first): `hy d n rfl`, with any formula `d`. The bound is
    an explicit argument, checked by evaluation. -/
theorem hy (d : F N) {Γ : List (F N)} (n : Nat) (h : Nat.ble (n + 1) Γ.length = true) : Pf Γ (nth d Γ n) :=
  hyN d Γ n (Nat.le_of_ble_eq_true h)
"""
MACROS = """/-- `intro_`: deduction theorem, `⊢ Γ ⊃ (h ⊃ φ)` from `Γ, h ⊢ φ`. -/
macro "intro_" : tactic => `(tactic| apply PM.Pf.intro)
/-- `split_iff`: prove `a ≡ b` as `a ⊢ b` and `b ⊢ a`. -/
macro "split_iff" : tactic => `(tactic| (apply PM.Pf.iffI <;> apply PM.Pf.intro))

"""
HY_CALL = re.compile(r"\bhy (\d+) rfl\b")


def derived(text):
    text = replace_once(text, NTH_RELEASED, "@@NTH@@", "PM/Derived.lean")
    text = replace_once(text, MACROS, "", "PM/Derived.lean")
    schema = re.search(r"^theorem orE_schema .*?(?=^\S)", text, re.M | re.S)
    calls = HY_CALL.findall(text)
    if not schema or len(calls) != 3 or len(HY_CALL.findall(schema.group(0))) != 3:
        raise Shape(f"PM/Derived.lean: expected the three calls of `hy` in `orE_schema`, found {calls}")
    if "(a b c : F)" not in schema.group(0):
        raise Shape("PM/Derived.lean: `orE_schema` no longer binds `c`, the formula its calls of `hy` pass")
    text = HY_CALL.sub(r"hy c \1 rfl", text)
    text = retype(text, "PM/Derived.lean").replace("@@NTH@@", NTH_TWIN)
    note = "; `Pf.nth` takes its out-of-range value as an argument, and the tactic macros are left out"
    return header("Derived", note) + rename_module(text, "Derived")


def replay(src):
    def go(text):
        return header(src) + rename_module(retype(text, f"PM/{src}.lean"), src)
    return go


TRANSFORM = {"Basic": basic, "Statements": statements, "Replay": replay("Replay"), "Derived": derived,
             "Replay2": replay("Replay2")}


# --- the entry file and the bridge -----------------------------------------------------------------------

def entry():
    return ("-- Generated by scripts/gen_generic.py; do not edit.\n"
            "-- The String-free twin of ✱1–✱5: the released files with the type of variable names a parameter\n"
            "-- (docs/GENERIC_TWIN.md). Imports only, no declarations.\n"
            + "".join(f"import PM.Generic.{s}\n" for s in SOURCES))


THM_SIG = re.compile(r"^theorem (t\d+_\w+) ((?:\(\w+ : F\) )*): Thm \((s\d+_\w+)((?: \w+)*)\) :=", re.M)
AXIOMS = [("taut", "✱1·2", "p"), ("add", "✱1·3", "p q"), ("perm", "✱1·4", "p q"), ("assoc", "✱1·5", "p q r"),
          ("sum", "✱1·6", "p q r")]

BRIDGE_HEAD = """-- Generated by scripts/gen_generic.py from PM/Basic.lean, PM/Replay.lean and PM/Replay2.lean; do not edit.
import PM.Replay2
import PM.Generic
/-!
  The bridge between ✱1–✱5 as released, over `PM.F` (variables named by strings), and its String-free
  twin over `PM.Generic.F N` (PM/Generic/, docs/GENERIC_TWIN.md), checked by Lean at every build:

  * `ofF : PM.F → F String` and `toF : F String → PM.F` translate formulas, constructor for
    constructor; `toF_ofF` and `ofF_toF` prove them inverse.
  * `thm_toF` carries a theorem of the twin at `String` to a released theorem, and `thm_ofF` the
    converse; `thm_iff` joins them.
  * One check theorem for each of the 193 released ✱1–✱5 propositions, ✱1·2–✱1·6 and the 188
    theorems of the replay files (the lock's other three rows, `PM.sound`, `PM.complete` and
    `PM.star1_4_variant_not_a_theorem`, are about the semantics, which the twin leaves out):
    `check_instance_<name>` has as its type the released declaration's own type (`type_of%`), and as
    its proof the twin's declaration of the same name at `N := String`, carried over by
    `thm_of_twin`. Each checks because the twin's statement at `ofF` of the arguments is, by
    unfolding, `ofF` of the released statement; a twin statement that differed from its source would
    not check.

  The released proofs are not used here. What this file does not show: that the released theorems are
  instances of the twin's in the literal sense (`PM.F` is its own type, not `F String`), or anything
  about the twin at another name type than `String`, which the twin's own proofs show.
-/
namespace PM.Generic

/-- A released formula as a formula of the twin over `String`. -/
def ofF : PM.F → F String
  | .var s => .var s
  | .neg p => .neg (ofF p)
  | .or p q => .or (ofF p) (ofF q)

/-- A formula of the twin over `String` as a released formula. -/
def toF : F String → PM.F
  | .var s => .var s
  | .neg p => .neg (toF p)
  | .or p q => .or (toF p) (toF q)

theorem toF_ofF : ∀ p : PM.F, toF (ofF p) = p
  | .var _ => rfl
  | .neg p => congrArg PM.F.neg (toF_ofF p)
  | .or p q => congr (congrArg PM.F.or (toF_ofF p)) (toF_ofF q)

theorem ofF_toF : ∀ p : F String, ofF (toF p) = p
  | .var _ => rfl
  | .neg p => congrArg F.neg (ofF_toF p)
  | .or p q => congr (congrArg F.or (ofF_toF p)) (ofF_toF q)

/-- A theorem of the twin at `String` is a released theorem. -/
theorem thm_toF {q : F String} (h : Thm q) : PM.Thm (toF q) := by
  induction h with
  | mp _ _ ih1 ih2 => exact PM.Thm.mp ih1 ih2
  | taut p => exact PM.Thm.taut (toF p)
  | add p q => exact PM.Thm.add (toF p) (toF q)
  | perm p q => exact PM.Thm.perm (toF p) (toF q)
  | assoc p q r => exact PM.Thm.assoc (toF p) (toF q) (toF r)
  | sum p q r => exact PM.Thm.sum (toF p) (toF q) (toF r)

/-- A released theorem is a theorem of the twin at `String`. -/
theorem thm_ofF {p : PM.F} (h : PM.Thm p) : Thm (ofF p) := by
  induction h with
  | mp _ _ ih1 ih2 => exact Thm.mp ih1 ih2
  | taut p => exact Thm.taut (ofF p)
  | add p q => exact Thm.add (ofF p) (ofF q)
  | perm p q => exact Thm.perm (ofF p) (ofF q)
  | assoc p q r => exact Thm.assoc (ofF p) (ofF q) (ofF r)
  | sum p q r => exact Thm.sum (ofF p) (ofF q) (ofF r)

/-- The two systems prove the same formulas, through the translation. -/
theorem thm_iff (p : PM.F) : PM.Thm p ↔ Thm (ofF p) :=
  ⟨thm_ofF, fun h => toF_ofF p ▸ thm_toF h⟩

/-- What each check theorem below applies: a released formula is a released theorem if its
    translation is a theorem of the twin. -/
theorem thm_of_twin (p : PM.F) (h : Thm (ofF p)) : PM.Thm p := toF_ofF p ▸ thm_toF h

/-! ## Each released ✱1–✱5 proposition, from its twin -/
"""


def bridge(replay_texts):
    out = [BRIDGE_HEAD]
    out.append("\n-- the primitive propositions ✱1·2–✱1·6: `Thm`'s constructors\n")
    for c, _, vs in AXIOMS:
        out.append(f"theorem check_instance_Thm_{c} : type_of% @PM.Thm.{c} :=\n"
                   f"  fun {vs} => thm_of_twin _ (PM.Generic.Thm.{c} {' '.join(f'(ofF {v})' for v in vs.split())})\n")
    n = 0
    for src, text in replay_texts:
        out.append(f"\n-- PM/{src}.lean\n")
        sigs = THM_SIG.findall(text)
        if len(sigs) != len(re.findall(r"^theorem ", text, re.M)):
            raise Shape(f"PM/{src}.lean: a theorem whose signature is not `theorem t… (p : F) … : Thm (s… p …)`")
        for name, params, stmt, args in sigs:
            vs = re.findall(r"\((\w+) : F\)", params)
            if stmt != "s" + name[1:] or args.split() != vs:
                raise Shape(f"PM/{src}.lean: {name} does not state {('s' + name[1:])} of its own variables in order")
            out.append(f"theorem check_instance_{name} : type_of% @PM.{name} :=\n"
                       f"  fun {' '.join(vs)} => thm_of_twin _ (PM.Generic.{name} {' '.join(f'(ofF {v})' for v in vs)})\n")
            n += 1
    out.append("\nend PM.Generic\n")
    return "".join(out), n


# --- driver ---------------------------------------------------------------------------------------------

def outputs():
    """{path: text} of every file the generator writes."""
    files, texts = {}, {}
    for s in SOURCES:
        texts[s] = (ROOT / "PM" / f"{s}.lean").read_text(encoding="utf-8")
        files[f"{TWIN_DIR}/{s}.lean"] = TRANSFORM[s](texts[s])
        string_free(files[f"{TWIN_DIR}/{s}.lean"], f"PM/{s}.lean")
    files[ENTRY] = entry()
    files[BRIDGE], n = bridge([("Replay", texts["Replay"]), ("Replay2", texts["Replay2"])])
    log.info("twin of %d files; bridge with %d check theorems (%d primitive propositions, %d theorems)",
             len(SOURCES), n + len(AXIOMS), len(AXIOMS), n)
    return files


def main(argv):
    logging.basicConfig(level=logging.INFO, stream=sys.stderr, datefmt="%Y-%m-%dT%H:%M:%S%z",
                        format="%(asctime)s %(levelname)s gen_generic.py: %(message)s")
    if argv == ["--version"]:
        print(f"gen_generic.py {VERSION} (released {RELEASED})")
        return 0
    if argv not in ([], ["--check"]):
        print(__doc__, file=sys.stderr)
        return 2
    try:
        files = outputs()
    except Shape as e:
        log.error("%s", e)
        return 2
    if argv == ["--check"]:
        stale = [p for p, t in files.items()
                 if not (ROOT / p).is_file() or (ROOT / p).read_text(encoding="utf-8") != t]
        extra = [str(p.relative_to(ROOT)) for p in sorted((ROOT / TWIN_DIR).glob("**/*.lean"))
                 if str(p.relative_to(ROOT)) not in files] if (ROOT / TWIN_DIR).is_dir() else []
        for p in stale:
            log.error("out of date: %s", p)
        for p in extra:
            log.error("not written by the generator: %s", p)
        if stale or extra:
            log.error("run python3 scripts/gen_generic.py to regenerate")
            return 1
        log.info("up to date: %d files", len(files))
        return 0
    (ROOT / TWIN_DIR).mkdir(parents=True, exist_ok=True)
    for p, t in files.items():
        (ROOT / p).write_text(t, encoding="utf-8")
    log.info("wrote %d files", len(files))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

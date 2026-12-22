#!/usr/bin/env python3
"""The declarations of the built library, checked again by Lean's kernel (docs/VERIFICATION.md, "The kernel
replay"; a step of tests/run_all.sh).

    lake build && python3 scripts/kernel_replay.py [MODULE ...]

Lean can be told to add a declaration without its kernel checking it. A theorem of `False` whose proof is `True.intro`
then builds, and `#print axioms` reports no axiom for it. `leanchecker`, a program that comes with Lean, reads the
compiled modules, gives each module's declarations to the kernel again and stops at the first one the kernel rejects,
which it names. Declarations marked `unsafe` or `partial` are passed over.

The modules are found from the source files: the roots of the libraries of lakefile.toml, and every file in the
folder of a root (with arguments: those modules, and the files in their folders). One that `lake build` does not
build fails, whether or not a compiled copy of it is left from an earlier build: the import lines are followed from
the roots of the libraries that `lake build` builds, and a file they do not reach is named. So is a module that
`leanchecker` did not replay.

The reverse, a compiled module whose source file is gone, as after a branch is changed or from the cache of the
GitHub check, would be replayed with the rest. Its files in .lake/build are deleted first, and it is named.

One thread: more take several times the memory for little time (docs/VERIFICATION.md). This is the kernel that built
the library run once more, not a second opinion: scripts/external_checkers.py runs two other kernels.

Exit codes: 0 every module replayed · 1 a declaration rejected, a module not built or not replayed, or the modules
could not be read."""
import json
import os
import pathlib
import re
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent


class Unreadable(Exception):
    """The modules, or what they import, could not be read."""


def roots(root=ROOT, built=False):
    """The root modules of the libraries of lakefile.toml in `root`: a library's `roots`, or its name. With `built`,
    of the libraries among its `defaultTargets`, which are those a plain `lake build` builds."""
    with open(root / "lakefile.toml", "rb") as f:
        config = tomllib.load(f)
    libs = config.get("lean_lib", [])
    if built:
        libs = [lib for lib in libs if lib["name"] in config.get("defaultTargets", [])]
    return [m for lib in libs for m in lib.get("roots", [lib["name"]])]


def source(module, root=ROOT):
    return root.joinpath(*module.split(".")).with_suffix(".lean")


def source_modules(names):
    """The modules that have a source file: each of `names`, and those under it, as `leanchecker` reads a name."""
    out = set()
    for name in names:
        f = source(name)
        out |= {".".join(g.relative_to(ROOT).with_suffix("").parts) for g in [f, *f.with_suffix("").rglob("*.lean")]
                if g.is_file()}
    return out


def imports(modules, root=ROOT):
    """What each of `modules` imports, as Lean reads the import lines of its source file: {module: names}."""
    modules = sorted(modules)
    try:
        p = subprocess.run(["lake", "env", "lean", "--deps-json", "--stdin"], cwd=root, capture_output=True,
                           encoding="utf-8", input="".join(f"{source(m, root).relative_to(root)}\n" for m in modules))
    except FileNotFoundError:
        raise Unreadable("the program `lake` was not found: install Lean's toolchain with elan "
                         "(docs/VERIFICATION.md)") from None
    try:
        read = json.loads(p.stdout)["imports"]
    except (ValueError, KeyError):
        read = []
    if p.returncode != 0 or len(read) != len(modules):
        raise Unreadable(f"`lean --deps-json` failed:\n{(p.stdout + p.stderr)[:2000]}")
    if errors := [e for r in read for e in r["errors"]]:
        raise Unreadable("the import lines could not be read:\n" + "\n".join(errors)[:2000])
    return {m: [i["module"] for i in r["result"]["imports"]] for m, r in zip(modules, read)}


def reached(names):
    """The modules with a source file here that `names` are or import, directly or through others."""
    seen, new = set(), {m for m in names if source(m).is_file()}
    while new:
        seen |= new
        new = {i for found in imports(new).values() for i in found if i not in seen and source(i).is_file()}
    return seen


def delete_outputs_without_source(names):
    """Delete the build outputs of the modules `names`, and those under them, that have no source file: each file by
    its own name, and no folder. Returns {module: number of files}."""
    lib, ir = ROOT / ".lake" / "build" / "lib" / "lean", ROOT / ".lake" / "build" / "ir"
    gone = {}
    for name in names:
        base = lib.joinpath(*name.split("."))
        for f in [base.with_suffix(".olean"), *base.rglob("*.olean")]:
            # Trap.olean, or Trap.private.olean, is of the module Trap
            module = (*f.relative_to(lib).parts[:-1], f.name.split(".")[0])
            if f.is_file() and not source(".".join(module)).is_file():
                gone[".".join(module)] = module
    counts = {}
    for name, (*folder, last) in sorted(gone.items()):
        outputs = [f for top in (lib, ir) if top.joinpath(*folder).is_dir() for f in top.joinpath(*folder).iterdir()
                   if f.is_file() and f.name.split(".")[0] == last]
        for f in outputs:
            f.unlink()
        counts[name] = len(outputs)
    return counts


def replay(names):
    """Replay the modules `names`, and those under them; the exit code."""
    every = roots()
    for name, count in delete_outputs_without_source([m for m in every if source(m).is_file()]).items():
        print(f"kernel replay: {name} has no source file: its {count} files in .lake/build deleted")
    expected = source_modules(names or every)
    if not expected:
        print(f"kernel_replay.py: no source file for {' '.join(names) or 'any library'}: nothing to replay")
        return 1
    if missing := sorted(m for m in names or every if not source(m).is_file()):
        print(f"kernel replay: FAILED: no source file for {', '.join(missing)}")
        return 1
    built = reached(roots(built=True))
    if unbuilt := sorted(expected - built):
        print("kernel replay: FAILED: not built by `lake build`, since no library it builds has them as a root or "
              f"imports them: {', '.join(unbuilt)}")
        return 1
    if not names:
        expected |= built
    p = subprocess.run(["lake", "env", "leanchecker", "-v", *(names or every)], cwd=ROOT, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env={**os.environ, "LEAN_NUM_THREADS": "1"})
    if p.returncode != 0:
        said = [line for line in p.stdout.splitlines() if not line.startswith("replaying ")]
        print("\n".join(said) + f"\nkernel replay: FAILED (leanchecker's exit code {p.returncode})")
        return 1
    if missing := sorted(expected - set(re.findall(r"^replaying (\S+)$", p.stdout, re.M))):
        print(f"kernel replay: FAILED: not replayed: {', '.join(missing)}")
        return 1
    print(f"kernel replay: {len(expected)} modules, their declarations accepted again by Lean's kernel")
    return 0


def main():
    try:
        return replay(sys.argv[1:])
    except Unreadable as e:
        print(f"kernel replay: FAILED: {e}")
        return 1


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")  # names and formulas print the same in every locale
    sys.exit(main())

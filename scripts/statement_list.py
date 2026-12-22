#!/usr/bin/env python3
"""The list of every theorem's name and statement, data/statements.tsv, and the check that a released statement
changes or goes only when CHANGELOG.md says so (docs/VERIFICATION.md, "The list of statements").

    lake build && python3 scripts/statement_list.py    write data/statements.tsv
    python3 scripts/statement_list.py --check          compare, and write nothing (a step of tests/run_all.sh)

Checks/StatementList.lean prints the statements, from the built library. The list has a line for each declaration it
prints, sorted by name: name, kind, digest (the first 16 hexadecimal digits of the SHA-256 of the kind and the canonical
text), and the signature as Lean prints it. The digest is what is compared between releases; the signature is for the
reader.

--check fails if
- the list is not what this script writes now;
- the list that the last release was recorded with is not what this script writes now, though nothing it is made from
  (SOURCES below) has changed since: it was out of date, and changes to what it lacks would not be seen; or
- a line of the last recorded release's list is gone, or has another kind or digest, and CHANGELOG.md does not name it
  above that release's heading. Each recorded release is compared with the one before it in the same way, so that the
  release's own record commit is checked too.

A release's list is the one at its record commit: the first commit whose data/progress_history.json has the release
(scripts/progress.py --update writes it). The first list compared is the one at the commit that added the list.

A definition that is gone from the list must be named even if every theorem's line is the same. A statement can name a
constructor or a projection of a structure and not the structure: if the structure goes, and definitions take those two
names, the theorem's line stays as it was.

The names stand in an item of their own, in backquotes, in full, separated by commas:

    - Changed or removed statements: `PM.q24_141`, `PM.F9.rep_russell_iff`.

`PM.F9.*` names everything under `PM.F9`. A name anywhere else does not count, nor does an item in an HTML comment or a
fenced code block.

Exit codes: 0 ok, or the list written · 1 --check found a difference · 2 the statements, an earlier list or
CHANGELOG.md's entries could not be read, so nothing was compared."""
import argparse
import hashlib
import itertools
import json
import pathlib
import re
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import kernel_replay  # the roots of lakefile.toml's libraries, and the import lines of a file
import progress  # the release headings of CHANGELOG.md, and the versions of data/progress_history.json

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIST = "data/statements.tsv"
HEADER = "name\tkind\tdigest\tstatement"
ENTRY = re.compile(r"^ {0,3}(?:[-*+] +)?\**Changed or removed statements:\**", re.M)
NAMES = re.compile(r"[ \t]*`[^`\s*]+(?:\.\*)?`(?:,[ \t]*\n?[ \t]*`[^`\s*]+(?:\.\*)?`)*\.?[ \t]*$", re.M)
# what CHANGELOG.md does not show as text: an HTML comment, or a fenced code block; one left open goes on to the end
HIDDEN = re.compile(r"<!--.*?(?:-->|\Z)|^ {0,3}(`{3,}|~{3,}).*?(?:^ {0,3}\1[`~]*[ \t]*$|\Z)", re.M | re.S)
SOURCES = ("*.lean", "lean-toolchain", "lakefile.toml", "scripts/statement_list.py")  # what the list is made from
AGAIN = "drop its record commit, commit the list, and record again (docs/MAINTAINING.md)"
SHOWN = 20  # differences shown with both statements; beyond this, names only


class Unreadable(Exception):
    """The statements, or CHANGELOG.md's entries, could not be read."""


class NoBaseline(Exception):
    """The earlier lists are not all there, or there is none."""


def check_imports():
    """Stop if Checks/StatementList.lean does not import exactly the roots of lakefile.toml's libraries: the
    theorems of a library it leaves out would not be listed."""
    lister = "Checks.StatementList"
    has = set(kernel_replay.imports([lister], ROOT)[lister]) - {"Init", "Lean"}
    roots = set(kernel_replay.roots(ROOT))
    if has != roots:
        said = [f"{verb} {', '.join(sorted(names))}" for verb, names in (("add", roots - has), ("remove", has - roots))
                if names]
        raise Unreadable("Checks/StatementList.lean must import the roots of lakefile.toml's libraries, whose theorems "
                         f"it lists, and no others: {'; '.join(said)}")


def statements():
    """What Checks/StatementList.lean prints, as {name: (kind, digest, signature)}."""
    check_imports()
    p = subprocess.run(["lake", "env", "lean", "Checks/StatementList.lean"], cwd=ROOT, capture_output=True,
                       encoding="utf-8")
    lines = [l for l in p.stdout.split("\n") if l.startswith("{")]
    if p.returncode != 0:
        other = [l for l in p.stdout.split("\n") if not l.startswith("{")]
        raise Unreadable("Checks/StatementList.lean failed (is the library built? run `lake build`):\n"
                         + "\n".join(other + p.stderr.splitlines())[:4000])
    try:
        *printed, end = map(json.loads, lines)
        if end != {"declarations": len(printed)}:
            raise ValueError(f"{len(printed)} declarations, and then {str(end)[:200]}")
        rows = {r["name"]: (r["kind"], hashlib.sha256(f"{r['kind']} {r['canon']}".encode()).hexdigest()[:16], r["text"])
                for r in printed}
    except (ValueError, KeyError, TypeError) as e:
        raise Unreadable(f"Checks/StatementList.lean's output is not complete: {e!r}") from None
    if len(rows) != len(printed) or not any(kind == "theorem" for kind, _, _ in rows.values()):
        raise Unreadable("Checks/StatementList.lean printed a declaration twice, or no theorem")
    return rows


def dumps(rows):
    return "\n".join([HEADER] + ["\t".join((n, *rows[n])) for n in sorted(rows)]) + "\n"


def loads(text, where):
    """The rows of a list. One that is not in the form `dumps` writes is an error, not a shorter list."""
    head, *lines = text.removesuffix("\n").split("\n")
    fields = [line.split("\t") for line in lines]
    rows = {f[0]: tuple(f[1:]) for f in fields}
    if head != HEADER or not rows or len(rows) != len(lines) or any(len(f) != 4 for f in fields):
        raise Unreadable(f"{where} is not a list of statements with one line for each declaration")
    return rows


def named(text):
    """Whether a name is given as changed or removed in `text`, CHANGELOG.md from its top down to a heading."""
    text = HIDDEN.sub(lambda m: "\n" * m[0].count("\n"), text)  # the line numbers stay
    names = []
    for entry in ENTRY.finditer(text):
        if not (found := NAMES.match(text, entry.end())):
            raise Unreadable(f"CHANGELOG.md, line {text.count(chr(10), 0, entry.start()) + 1}: after \"Changed or removed "
                             "statements:\" only names in backquotes may follow, separated by commas, with a full stop at "
                             "the end or none")
        names += re.findall(r"`(.*?)`", found[0])
    full, under = set(names), tuple(n[:-1] for n in names if n.endswith(".*"))
    return lambda name: name in full or name.startswith(under)


def record_commits(headings):
    """The commit that first recorded each release: {its heading: commit}. A later update of
    data/progress_history.json keeps the release, so every committed version in the history of HEAD is read."""
    _, renamed = progress.stored_history("HEAD") or ((), {})
    recorded = {}
    for version in progress.git("log", "--full-history", "--topo-order", "--reverse", "--format=%H", "HEAD", "--",
                                progress.HISTORY_FILE).split():
        for release, _ in (progress.stored_history(version) or ((), {}))[0]:
            heading = progress.release_name(release)
            status, now = progress.follow(heading, renamed, headings)
            if status == "unaccounted":
                raise NoBaseline(f"{progress.HISTORY_FILE} records the release {heading}, and CHANGELOG.md has no such "
                                 "heading (docs/MAINTAINING.md says how to record a heading that was corrected)")
            if now:
                recorded.setdefault(now, []).append(version)
    for heading, (first, *later) in recorded.items():
        after = set(progress.git("rev-list", "--ancestry-path", f"{first}..HEAD").split())
        for c in later:
            if c not in after:
                raise NoBaseline(f"{heading} is recorded by {first[:7]} and, on another branch, by {c[:7]}: which "
                                 "statements it released is not known. Make the branch that is not published yet again "
                                 "from main, without its commit of that record")
    return {heading: versions[0] for heading, versions in recorded.items()}


def earlier_lists(changelog):
    """The lists to compare, oldest first: the one at the commit that added the list, and the one at the record commit
    of each release since. For each: what to call it, its rows, the last release recorded by then, or None, and its
    commit."""
    if progress.git("rev-parse", "--is-shallow-repository").strip() != "false":
        raise NoBaseline("this is a shallow clone, without the commits to compare with: run `git fetch --unshallow`")
    headings = {progress.release_name((m[1], m[2])): m.start() for m in progress.RELEASE.finditer(changelog)}
    first = record_commits(headings)
    releases = [h for h in reversed(headings) if h in first]
    since = list(itertools.dropwhile(lambda h: not progress.git("ls-tree", "--name-only", first[h], "--", LIST), releases))
    added = progress.git("log", "--full-history", "-m", "--topo-order", "--reverse", "--diff-filter=A", "--format=%H",
                         first[since[0]] if since else "HEAD", "--", LIST).split()
    if not added:
        raise NoBaseline(f"no commit has {LIST} yet: commit it first")
    before = [h for h in releases if progress.ancestor(first[h], added[0])]
    lists = []
    for what, h, c in [("the first list", before[-1] if before else None, added[0])] + [(h, h, first[h]) for h in since]:
        try:
            old = loads(progress.git("show", f"{c}:{LIST}"), "it")
        except (Unreadable, subprocess.CalledProcessError) as e:
            said = (getattr(e, "stderr", "") or str(e)).strip()
            raise NoBaseline(f"{LIST} cannot be read at {c[:7]} ({what}): {said}"
                             + (f"\nIf that release is not pushed yet, {AGAIN}" if what == h else "")) from None
        lists.append((f"{what} ({c[:7]})", old, h, c))
    return lists, headings


def show(name, old, new):
    if new is None:
        gone = "gone" if old[0] == "theorem" else "gone, or no longer used by any statement"
        return f"{name}: {gone}\n    was: {old[2]}"
    alike = " (the same signature: what it is defined as changed)" if new[2] == old[2] else ""
    return (f"{name}: {'statement' if new[0] == 'theorem' else 'definition'} changed\n    was: {old[2]}\n"
            f"    now: {new[2]}{alike}")


def check(rows):
    """The problems found, as messages, and what was compared."""
    problems = []
    path = ROOT / LIST
    text = path.read_bytes() if path.is_file() else b""
    if text != dumps(rows).encode():
        try:
            listed = loads(text.decode("utf-8", "replace"), LIST)
        except Unreadable:
            listed = {}
        diff = sorted(n for n in rows.keys() | listed.keys() if rows.get(n) != listed.get(n))
        shown = ", ".join(diff[:SHOWN] + ["..."] * (len(diff) > SHOWN))
        problems.append(f"{LIST} is not up to date: run `lake build && python3 scripts/statement_list.py`"
                        + (f" ({len(diff)} lines differ: {shown})" if diff else ""))
    changelog = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    lists, headings = earlier_lists(changelog)
    pairs = list(zip(lists, lists[1:] + [("the library as built", rows, None, None)]))
    _, old, release, commit = lists[-1]
    of_a_release = len(lists) > 1
    if of_a_release and old != rows and not progress.git("diff", "--name-only", commit, "--", *SOURCES):
        problems.append(f"nothing the list is made from has changed since {release} was recorded ({commit[:7]}), but the "
                        "list recorded with it is not that of the library as built. Unless `lake build` has still to be "
                        f"run, that list was out of date when the release was recorded: {AGAIN}")
        pairs.pop()
    for (since, old, release, _), (then, new, _, _) in pairs:
        is_named = named(changelog[:headings[release]] if release else changelog)
        found = [n for n in sorted(old) if (n not in new or old[n][:2] != new[n][:2]) and not is_named(n)]
        if found:
            problems.append("\n".join([
                f"changed between {since} and {then}, and not named in CHANGELOG.md:",
                *(found if len(found) > SHOWN else [show(n, old[n], new.get(n)) for n in found]),
                "If the change is meant, add this item to CHANGELOG.md"
                + (f", above the heading of {release}" if release else "")
                + " (docs/VERIFICATION.md, \"The list of statements\"):",
                "- Changed or removed statements: " + ", ".join(f"`{n}`" for n in found) + ".",
                *(["If that release is not pushed yet, drop its record commit and record again instead."]
                  if new is rows and of_a_release else [])]))
    return problems, f"compared with {lists[-1][0]}"


def main():
    ap = argparse.ArgumentParser(description="The list of statements, data/statements.tsv.")
    ap.add_argument("--check", action="store_true", help="compare, and write nothing")
    args = ap.parse_args()
    try:
        rows = statements()
        theorems = sum(kind == "theorem" for kind, _, _ in rows.values())
        size = f"{theorems} theorems, and {len(rows) - theorems} definitions that their statements use"
        if not args.check:
            (ROOT / LIST).write_bytes(dumps(rows).encode())
            print(f"{LIST}: {size}")
            return 0
        problems, compared = check(rows)
    except (Unreadable, kernel_replay.Unreadable, NoBaseline, progress.HistoryError) as e:
        print(f"statement_list.py: FAILED: {e}", file=sys.stderr)
        return 2
    except (FileNotFoundError, subprocess.CalledProcessError) as e:
        said = (getattr(e, "stderr", "") or str(e)).strip()
        print(f"statement_list.py: FAILED: the earlier lists are read from git, and that failed: {said}", file=sys.stderr)
        return 2
    print(f"statements: {size}; {compared}")
    for p in problems:
        print(p)
    if not problems:
        print("statement list ok: no released statement changed or gone without its entry in CHANGELOG.md")
    return 1 if problems else 0


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8")  # names and formulas print the same in every locale
    sys.exit(main())

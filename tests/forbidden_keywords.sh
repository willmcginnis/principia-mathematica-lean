#!/usr/bin/env bash
# The search for sorry, native_decide, axiom, unsafe, implemented_by and extern, and for skipKernelTC and
# addDeclWithoutChecking, an option and a function of Lean's that add a declaration the kernel does not check,
# in every Lean file under DIR (default: the repository root), outside .lake. Prints the lines found and exits
# 1, or prints "none". A declaration can also be left unchecked without either name in a Lean file, as by an
# option in lakefile.toml: scripts/kernel_replay.py gives the built modules to the kernel again.
#
#   tests/forbidden_keywords.sh [DIR]
#
# Exits 2 if a search itself fails, as on a file that cannot be read. With -a, grep prints the lines it finds in a file
# that is not all text too; without it, it may print none and still succeed.
#
# One exception, by its path and its exact line: scripts/prove2me/extract_commands.lean, a Lean program
# run with `lean --run` and never imported, may declare `unsafe def main`, since Lean requires unsafe
# code to enable initializers before it re-elaborates a file. The same line in any other file, and any
# other line of that file, is found like any other.
set -uo pipefail
cd "${1:-$(dirname "$0")/..}" || exit 2

found=$(grep -arnE --include='*.lean' --exclude-dir=.lake \
    '\b(sorry|native_decide|implemented_by|extern|skipKernelTC|addDeclWithoutChecking)\b|^\s*((private|protected|noncomputable|partial)\s+)*(unsafe\s|axiom\s+[^[:space:]]+\s*[:({[])' .)
[ $? -le 1 ] || { echo "$found"; echo "the search for forbidden keywords failed" >&2; exit 2; }
hits=$(grep -avE '^\./scripts/prove2me/extract_commands\.lean:[0-9]+:unsafe def main \(args : List String\) : IO UInt32 := do$' <<<"$found")
[ $? -le 1 ] || { echo "$found"; echo "the search for forbidden keywords failed" >&2; exit 2; }
if [ -n "$hits" ]; then
  echo "$hits"
  exit 1
fi
echo "none"

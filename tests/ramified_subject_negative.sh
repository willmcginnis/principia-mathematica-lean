#!/usr/bin/env bash
# Negative tests of scripts/pm_mm/RamifiedSubject.lean. With the subject's roots file and one root added,
# each case must make the check fail, with the message that names it:
#   - PM.q12_1_of_var, which applies comprehension (and has binders k : Nat and an admissibility proof);
#   - PM.q13_11, a root after ✱13·101 whose proof applies ✱12·1 through it;
#   - PM.q12_1_var, whose binder k : Nat is not a shape of the export.
# Exits nonzero if a case is not caught.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
failed=0

case_() {
  local name=$1 extra=$2 expected=$3
  local tmp out rc
  tmp=$(mktemp -d)
  { cat "$root/data/pm_mm_ramified_roots.txt"; echo "$extra"; } > "$tmp/roots.txt"
  out=$(cd "$root" && PM_MM_RAMIFIED_ROOTS="$tmp/roots.txt" lake env lean scripts/pm_mm/RamifiedSubject.lean 2>&1)
  rc=$?
  if [ "$rc" -ne 0 ] && grep -qF -- "$expected" <<<"$out"; then
    echo "ok: $name fails the check ($expected)"
  else
    echo "NOT CAUGHT: $name (exit $rc)"
    echo "$out" | head -n 20
    failed=1
  fi
  rm -f "$tmp/roots.txt"
  rmdir "$tmp"
}

case_ "a root that applies comprehension (PM.q12_1_of_var)" PM.q12_1_of_var \
  "comprehension in the closure: 1"
case_ "a root after ✱13·101 that applies ✱12·1 (PM.q13_11)" PM.q13_11 \
  "roots applying reducibility"
case_ "a root with a binder k : Nat (PM.q12_1_var)" PM.q12_1_var \
  "PM.q12_1_var: other: Nat"
exit "$failed"

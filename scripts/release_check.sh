#!/usr/bin/env bash
# The long checks, run by hand from the repository's root, not on every push; from release 5.0.0 on, a
# release is pushed only after they have passed on the commit pushed (docs/VERIFICATION.md, "The long
# checks"). First two steps that the rest needs: nanoda's pin must be upstream's head, or the script stops
# at once, since it could not pass; and Mathlib's build and Lean are fetched, without which two of the
# Python tests are skipped. Then every standing check (tests/run_all.sh), then
#   - the external checkers con-leche and nanoda on the export of the proofs, with their negative
#     controls (scripts/external_checkers.py, docs/VERIFICATION.md, "External checkers"), here also
#     requiring nanoda's pin to be upstream's head still; tests/run_all.sh runs them too, so the standing
#     checks are run without them (SKIP_EXTERNAL=1) and they run once, here;
#   - the full statement mutation (scripts/mutation/mutate.py --full, docs/STATEMENT_MUTATION.md): all
#     statements of ✱1–✱5 and, from ✱9 on, the theorems whose names are `q`, `QL.t` or `F9.f` and a number and
#     nothing else, which include generated lifts and helpers; the proof scripts re-elaborated, hypotheses recompiled. With
#     ✱73, 4056 s with 4 jobs (measured on the code of eadb13e, a
#     machine doing other work; docs/STATEMENT_MUTATION.md, "Results"). A direct comparison stops after a
#     fixed number of steps, a mutant left undecided fails the run, and the meta-program may use 8000 MB.
#     MUTATION_JOBS=N in the environment sets the number of jobs (about 1.2 GB each); without it, one
#     for each processor;
#   - our statements compared with those that another AI model wrote (scripts/second_statement.py,
#     docs/VERIFICATION.md, "The statements, written twice");
#   - the Mathlib counterparts compiled against the pinned Mathlib (Checks/MathlibCounterparts/, a Lake
#     project of its own; `lake exe cache get` downloads Mathlib's build, a few GB, the first time);
#   - each counterpart's file, line and source header in checkouts of the pins,
#     COUNTERPART_SOURCES/<repository>-<commit> (scripts/export_names.py --verify-counterparts).
#
# It needs four settings, and stops at once if one is missing:
#   PM_MM_METAMATH, PM_MM_CHECKMM, PM_MM_MMVERIFY   the Metamath verifiers of tests/test_pm_mm.py, as
#                                                   scripts/pm_mm/fetch_verifiers.sh DIR prints them
#   COUNTERPART_SOURCES                             the directory of the checkouts above
#
#   scripts/release_check.sh                    everything
#   SKIP_STANDING=1 scripts/release_check.sh    a partial run, without tests/run_all.sh, and without the
#                                               counterparts' sources if COUNTERPART_SOURCES is not set
#
# Exit 0 only if every check ran and passed; 1 if one failed or a setting is missing; 3 if everything that
# ran passed but something was left out: the last line names it.
set -uo pipefail
cd "$(dirname "$0")/.."

failed=() omitted=()
step() { echo; echo "== $1"; }
fail() { echo "FAILED: $1"; failed+=("$1"); }
omit() { echo "LEFT OUT: $1"; omitted+=("$1"); }
list() { local s; printf -v s '%s; ' "$@"; echo "${s%; }"; }

standing=yes
[ "${SKIP_STANDING:-0}" = 0 ] || standing=
if [ -n "$standing" ]; then
  missing=()
  for v in PM_MM_METAMATH PM_MM_CHECKMM PM_MM_MMVERIFY COUNTERPART_SOURCES; do
    [ -n "${!v:-}" ] || missing+=("$v")
  done
  if [ ${#missing[@]} -gt 0 ]; then
    echo "failed: not set: ${missing[*]} (docs/VERIFICATION.md, \"The long checks\"); nothing was run"
    exit 1
  fi
fi

step "nanoda's pin is upstream's head (docs/VERIFICATION.md)"
python3 scripts/external_checkers.py --pin-only || {
  echo "failed: nanoda's pin is not upstream's head, or the head could not be read; nothing else was run"
  exit 1
}

step "Mathlib at the pinned commit, with its Lean (Checks/MathlibCounterparts/)"
mathlib=yes
(cd Checks/MathlibCounterparts && lake exe cache get) \
  || { mathlib=; fail "lake exe cache get (Checks/MathlibCounterparts)"; }

if [ -n "$standing" ]; then
  step "standing checks (tests/run_all.sh)"
  log=$(mktemp) || exit 1
  SKIP_SLOW=0 SKIP_EXTERNAL=1 PM_MM_REQUIRE_VERIFIERS=1 bash tests/run_all.sh 2>&1 | tee "$log"
  [ "${PIPESTATUS[0]}" -eq 0 ] || fail "tests/run_all.sh"
  # the external checkers, left out there, are the next step
  while IFS= read -r line; do omitted+=("${line#LEFT OUT: }"); done \
    < <(grep '^LEFT OUT: ' "$log" | grep -v '^LEFT OUT: the external checkers ')
  rm -f "$log"
else
  omit "the standing checks, tests/run_all.sh (SKIP_STANDING)"
fi

step "external checkers: con-leche and nanoda, nanoda's pin current (docs/VERIFICATION.md)"
python3 scripts/external_checkers.py --nanoda-upstream require || fail "external checkers"

step "statement mutation, full (docs/STATEMENT_MUTATION.md)"
python3 scripts/mutation/mutate.py --full ${MUTATION_JOBS:+--jobs "$MUTATION_JOBS"} || fail "statement mutation --full"

step "the statements, written twice (docs/VERIFICATION.md)"
python3 scripts/second_statement.py --check || fail "scripts/second_statement.py --check"

step "Mathlib counterparts against the pinned Mathlib (Checks/MathlibCounterparts/)"
python3 scripts/export_names.py --check >/dev/null || fail "Checks/MathlibCounterparts/MathlibCounterparts.lean is not up to date"
if [ -n "$mathlib" ]; then
  out=$(cd Checks/MathlibCounterparts && lake env lean MathlibCounterparts.lean 2>&1)
  rc=$?
  echo "$out" | cut -c1-200 | head -n 20
  [ "$rc" -eq 0 ] || fail "Checks/MathlibCounterparts/MathlibCounterparts.lean"
  grep -qE 'Mathlib counterparts: 14 checked by Lean against Mathlib 0df444a' <<<"$out" \
    || fail "Checks/MathlibCounterparts/MathlibCounterparts.lean: expected 14 counterparts checked"
else
  omit "the Mathlib counterparts (Mathlib could not be fetched)"
fi

step "counterpart sources"
if [ -n "${COUNTERPART_SOURCES:-}" ]; then
  python3 scripts/export_names.py --check --verify-counterparts "$COUNTERPART_SOURCES" || fail "counterpart sources"
else
  omit "the counterparts' sources (COUNTERPART_SOURCES is not set)"
fi

echo
if [ ${#failed[@]} -gt 0 ]; then
  printf 'failed: %s\n' "${failed[@]}"
  [ ${#omitted[@]} -eq 0 ] || echo "left out: $(list "${omitted[@]}")"
  exit 1
elif [ ${#omitted[@]} -gt 0 ]; then
  echo "not a complete release check: what ran passed, but this was left out: $(list "${omitted[@]}")"
  exit 3
else
  echo "all release checks passed"
fi

#!/usr/bin/env bash
# The standing checks of the repository, from its root: the build (with the pinned statements of
# Checks/PinnedStatements.lean), a search for sorry / native_decide / added axioms, every declaration of the
# library checked again by Lean's kernel (scripts/kernel_replay.py), the list of statements (a statement changed
# or gone must be named in CHANGELOG.md: scripts/statement_list.py --check), the root checks
# (RedCheck, StyleCheck, ClauseSearch), the citation and ledger check (Checks/LedgerCheck.lean) with its
# negative tests (tests/ledger_negative.sh: a fabricated claim and a removed use must fail it), ✱9's
# readings (Checks/Star9Readings.lean), the reader of the Lean proofs of ✱9–✱13·101 for metamath/pm-ramified.mm
# (scripts/pm_mm/RamifiedSubject.lean, with its negative tests, tests/ramified_subject_negative.sh, and
# scripts/pm_mm/ExportRamified.lean), the export names (scripts/export_names.py --check), the String-free
# twin of ✱1–✱5 against the files it is generated from (scripts/gen_generic.py --check), the Lean
# core counterparts of ✱1–✱5 (Checks/Counterparts.lean), the quick tier of the statement mutation
# (scripts/mutation/mutate.py --quick), the proofs re-checked by the external checkers con-leche and
# nanoda (scripts/external_checkers.py; the first run fetches and builds them, about 3 min), and the
# Python tests in tests/ (which also run AllAxioms.lean, AxiomCheck.lean, fidelity_counts.py, the
# kernel census ratchet, scripts/kernel_census/census.py --ratchet, and scripts/pm_mm/pm_ramified.py
# --check), and before them the progress record (scripts/progress.py --check: data/progress.json,
# data/progress_history.json and the tables of docs/PROGRESS.md are what git gives), its charts
# (scripts/render.py --check) and the roadmap's charts and generated text (scripts/roadmap_chart.py
# --check). Exits nonzero if any of them fails.
# Not here: scripts/kernel_census/census.py --check and mutate.py --full; the long checks are in
# scripts/release_check.sh, run by hand.
# What a run leaves out (a step skipped by a setting below, 0 meaning not skipped, or a Python test that
# skipped itself) is named at the end on lines beginning "LEFT OUT: ", which scripts/release_check.sh reads.
#
#   tests/run_all.sh                  everything (ClauseSearch takes about a minute, the external
#                                     checkers about 3 min once built)
#   SKIP_SLOW=1 tests/run_all.sh      without ClauseSearch
#   SKIP_EXTERNAL=1 tests/run_all.sh  without the external checkers
#   PM_MM_METAMATH=… PM_MM_CHECKMM=… PM_MM_MMVERIFY=… PM_MM_REQUIRE_VERIFIERS=1 tests/run_all.sh
#                                     with the Metamath verifiers of tests/test_pm_mm.py, test_pm_ramified.py
#                                     and test_pm_ramified_compr.py, required (as in CI;
#                                     scripts/pm_mm/fetch_verifiers.sh DIR prints the three settings)
set -uo pipefail
cd "$(dirname "$0")/.."

failed=() omitted=()
step() { echo; echo "== $1"; }
fail() { echo "FAILED: $1"; failed+=("$1"); }

# Run a Lean file; fail if lean fails or if the output lacks each of the given patterns.
lean_check() {
  local file=$1; shift
  step "$file"
  local out
  if ! out=$(lake env lean "$file" 2>&1); then echo "$out"; fail "$file"; return; fi
  echo "$out" | cut -c1-200 | head -n 20
  for pat in "$@"; do
    grep -qE -- "$pat" <<<"$out" || fail "$file: expected output matching '$pat'"
  done
}

step "lake build"
lake build 2>&1 | tail -n 3
[ "${PIPESTATUS[0]}" -eq 0 ] || fail "lake build"

step "no sorry, native_decide, axiom, unsafe, implemented_by, extern, skipKernelTC or addDeclWithoutChecking"
# One exception, by its path and exact line: `unsafe def main` in scripts/prove2me/extract_commands.lean
# (tests/forbidden_keywords.sh says why; tests/test_forbidden_keywords.py checks it is that narrow).
bash tests/forbidden_keywords.sh . || fail "forbidden keyword"

step "kernel replay (scripts/kernel_replay.py; docs/VERIFICATION.md)"
python3 scripts/kernel_replay.py || fail "kernel replay"

step "list of statements (scripts/statement_list.py --check; docs/VERIFICATION.md)"
python3 scripts/statement_list.py --check || fail "statement_list.py --check"

lean_check RedCheck.lean 'signature disagrees with their proof: 0 ' 'flagged as using reducibility without asking: true'
lean_check StyleCheck.lean 'no parameter S : Sys: 0 ' 'failing in Sys.full of some style: 0 '
if [ "${SKIP_SLOW:-0}" = 0 ]; then
  lean_check ClauseSearch.lean 'disagreements: 0"'
else
  omitted+=("ClauseSearch.lean (SKIP_SLOW)")
fi
lean_check Checks/LedgerCheck.lean '; 0 citations not used by the proof' \
  'ledgers: [0-9]+ rows checked against their proofs; 0 propositions used but not listed' \
  'ledgers: [0-9]+ claimed uses not used by the proof' \
  '✱9 ledger: [0-9]+ rows checked .*; 0 propositions used but not listed' \
  '✱9 ledger: [0-9]+ claimed uses not used by the proof'

step "LedgerCheck negative tests (a fabricated claim and a removed use must fail it)"
bash tests/ledger_negative.sh || fail "LedgerCheck negative tests"

lean_check Checks/Star9Readings.lean '"kind": "simul", "reading": "C"'

lean_check scripts/pm_mm/RamifiedSubject.lean 'comprehension in the closure: 0' \
  'binder shapes outside the expected set: 0' 'ramified subject: all checks passed'

step "RamifiedSubject negative tests (three planted roots must fail it)"
bash tests/ramified_subject_negative.sh || fail "RamifiedSubject negative tests"

lean_check scripts/pm_mm/ExportRamified.lean 'declarations at their types read, 0 not read'

step "export names (docs/NAMING.md)"
python3 scripts/export_names.py --check || fail "export names"

step "String-free twin of ✱1–✱5 (scripts/gen_generic.py --check; docs/GENERIC_TWIN.md)"
python3 scripts/gen_generic.py --check || fail "gen_generic.py --check"

lean_check Checks/Counterparts.lean 'counterparts: 54 checked by Lean'

step "statement mutation, quick tier (docs/STATEMENT_MUTATION.md)"
python3 scripts/mutation/mutate.py --quick || fail "statement mutation --quick"

if [ "${SKIP_EXTERNAL:-0}" = 0 ]; then
  step "external checkers: con-leche and nanoda (docs/VERIFICATION.md)"
  python3 scripts/external_checkers.py || fail "external checkers"
else
  omitted+=("the external checkers (SKIP_EXTERNAL)")
fi

step "progress record and its history (scripts/progress.py --check; docs/HISTORY.md)"
python3 scripts/progress.py --check || fail "progress.py --check"

step "progress charts and their regions (scripts/render.py --check)"
python3 scripts/render.py --check || fail "render.py --check"

step "roadmap charts and generated text (scripts/roadmap_chart.py --check)"
python3 scripts/roadmap_chart.py --check || fail "roadmap_chart.py --check"

step "Python tests"
# tests/test_pm_mm.py runs the Metamath verifiers named by PM_MM_METAMATH, PM_MM_CHECKMM and PM_MM_MMVERIFY
# (scripts/pm_mm/fetch_verifiers.sh DIR builds them and prints the settings); with PM_MM_REQUIRE_VERIFIERS=1
# a verifier not named fails instead of being skipped.
named=() unnamed=()
for v in PM_MM_METAMATH PM_MM_CHECKMM PM_MM_MMVERIFY; do
  if [ -n "${!v:-}" ]; then named+=("$v"); else unnamed+=("$v"); fi
done
if [ "${PM_MM_REQUIRE_VERIFIERS:-0}" != 0 ]; then
  echo "Metamath verifier tests: required (PM_MM_REQUIRE_VERIFIERS); named: ${named[*]:-none}; not named, so failing: ${unnamed[*]:-none}"
elif [ ${#named[@]} -eq 0 ]; then
  echo "Metamath verifier tests: skipped (none of PM_MM_METAMATH, PM_MM_CHECKMM, PM_MM_MMVERIFY is set)"
else
  echo "Metamath verifier tests: running for ${named[*]}; skipped for ${unnamed[*]:-none}"
fi
log=$(mktemp) || exit 1
python3 -m unittest discover -s tests -v 2>&1 | tee "$log"
[ "${PIPESTATUS[0]}" -eq 0 ] || fail "Python tests"
# unittest's last line: OK (skipped=2), or FAILED (failures=1, skipped=2)
summary=$(grep -E '^(OK|FAILED)( \(|$)' "$log" | tail -n 1)
rm -f "$log"
if [ -z "$summary" ]; then
  fail "the Python tests' last line, which says how many skipped themselves, is not in the log"
elif [[ $summary =~ skipped=([0-9]+) ]]; then
  omitted+=("Python tests that skipped themselves: ${BASH_REMATCH[1]}, each with its reason above")
fi

echo
[ ${#omitted[@]} -eq 0 ] || printf 'LEFT OUT: %s\n' "${omitted[@]}"
if [ ${#failed[@]} -gt 0 ]; then
  printf 'failed: %s\n' "${failed[@]}"
  exit 1
elif [ ${#omitted[@]} -gt 0 ]; then
  echo "all checks that ran passed; what was left out is named above"
else
  echo "all checks passed"
fi

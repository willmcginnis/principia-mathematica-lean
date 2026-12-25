# Verification: what the checks show

The proofs are checked by Lean's kernel when the project is built. This page covers what the extra check
files report, which Lean axioms are used and by what, and which theorem uses which of PM's rules. Figures are
for release 16.1.0, except where another measurement is named.

## Commands and expected results

Requires the Lean toolchain named in `lean-toolchain` (install it with
[elan](https://github.com/leanprover/elan)); the proofs need nothing else. The external checkers, a step
of `tests/run_all.sh`, also need git, network access on their first run and Rust's `cargo`
([below](#external-checkers)).

| Command | Expected result |
|---|---|
| `lake build` | builds every file under `PM/`, `Checks/PinnedStatements.lean` (the pinned statements), `Checks/Canon.lean` and `Checks/StructureFiles.lean`, with no errors (528 jobs); the other check files are run by the commands below |
| `lake env lean AxiomCheck.lean` | 17215 declarations: every public `theorem` declaration written in a file under `PM/` (check theorems included), except those written in the files that `tests/structure_files.txt` lists; the results that the commands listed in `scripts/gen_axiomcheck.py` make, in those files too; and the public `def` and `abbrev` declarations written in the source whose full names contain "model", ignoring case; 17208 report "does not depend on any axioms", the other 7 are the three propositional metatheorems and the four declarations of the classical collapse model (below) |
| `lake env lean AllAxioms.lean` | every declaration under `PM` (34304, with the check theorems of Checks/PinnedStatements.lean) and the 2243 private declarations of the PM modules; it counts the 1,174 declarations in the files listed in `tests/structure_files.txt` that use one of Lean's axioms ([below](#leans-axioms)), and lists the 40 other declarations that do |
| `lake env lean RedCheck.lean` | which declarations use ✱12·1 / ✱12·11 or comprehension, from the proofs, compared with the signatures: 0 disagreements among the 3123 PM propositions. It must flag its own test `RedCheckTest.red_with_explicit_evidence`, and fails if it does not |
| `lake env lean StyleCheck.lean` | every PM proposition instantiated under every style and named system: 3123 of 3123 pass in `Sys.full` of all four styles |
| `lake env lean ClauseSearch.lean` | p. 56's second clause compared with the lowest-order rule on 2,784,780 cases: no disagreement (about 1 min) |
| `python3 scripts/kernel_replay.py` | the declarations of every module of the libraries `PM` and `Checks`, except `unsafe` and `partial` ones, given to Lean's kernel again and accepted, and no file under `PM/` left out of the build ([below](#the-kernel-replay)); a step of `run_all.sh` |
| `python3 scripts/statement_list.py --check` | no theorem or definition listed for the last recorded release changed, or gone from the list, without an entry in CHANGELOG.md, and `data/statements.tsv` up to date ([below](#the-list-of-statements)); a step of `run_all.sh` |
| `python3 scripts/reducibility_map/reducibility_map.py --check` | run by hand, about 20 minutes with six chapters at a time (`-j 6`): Lean finds every label of [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md) again, as a theorem that uses no axiom, and the page's tables are those of `data/reducibility_map.json`; exit code 0. `tests/test_reducibility_map.py`, a step of `run_all.sh`, compares the page with the data and finds ✱12 and part of ✱20 again |
| `python3 scripts/reducibility_map/relations_map.py --check` | run by hand, between one and three hours with two parts at a time (`-j 2`; a process can need 5 GB of memory; `--parts 33.1,34.2` checks the propositions whose numbers begin so): the same for [REDUCIBILITY_MAP_RELATIONS.md](REDUCIBILITY_MAP_RELATIONS.md) and `data/reducibility_map_relations.json`; and what the theorem of each label asks of a system must be what the second part of that page says for the column. `tests/test_reducibility_map_relations.py`, a step of `run_all.sh`, compares the page with the data and finds a part of ✱31 again |
| `python3 scripts/reducibility_map/map_40_to_81.py --check` | under two minutes: Lean finds the theorems behind [REDUCIBILITY_MAP_40_TO_81.md](REDUCIBILITY_MAP_40_TO_81.md) by their names, compares the statement of each with the library's own, made there again by another program, and refuses one that uses an axiom or has a premiss other than the bound on the system; of a theorem that says what a proposition gives back it checks that it starts from the library's statement, and records, by tags, what else it supposes, unless a theorem (`PM/WithoutRed/SomeLetters.lean`) says that there is such a letter, and what follows. What it finds is `data/reducibility_map_40_to_81.json`, and the page has the table, the lists and the figures that follow from it. What the page says on paper, or of the words of PM, it does not check. `tests/test_reducibility_map_40_to_81.py`, a step of `run_all.sh`, runs it |
| `python3 data/fidelity_counts.py` | the three fidelity counts per chapter ([FIDELITY.md](FIDELITY.md)); any other line it prints is an inconsistency in a ledger |
| `lake env lean Checks/LedgerCheck.lean` | citations against proof terms: every proposition a `PM/Chain.lean` docstring cites is used by its proof (15 declarations), every PM proposition the proof of a ledger row of ✱11–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 uses is listed in the row (2858 rows), and, conversely, every proposition the row claims as used (`cited_used`, `extra_used`, `glue`) is used by the proof, through helpers (a definition counts where a declaration realizing it is referenced, a primitive proposition where its constructor is applied); the same both ways for the ledger of ✱9's own method, `data/star9f_ledger.json` (36 rows with a proof, for the working reading C and, for ✱9·31, also L and the cross-check B; 7 more, on types and significance, are not stated); 0 disagreements, and nothing left unresolved in `tests/ledger_unlisted_uses.txt` or `tests/ledger_unused_claims.txt`. `tests/ledger_negative.sh` (a step of run_all.sh) checks that a fabricated claim, a fabricated definition and a removed use each make it fail. LedgerCheck does not read the ledgers of ✱2–✱5: `tests/test_prove2me_explanations.py` compares them with the names that the Lean source of those proofs and of the derived rules has |
| `lake env lean Checks/Star9Readings.lean` | ✱9 under its four readings (A as printed; C as printed + ✱8·13, the working reading; L, our formalization of Landini's ✱9+, a cross-check; B, the cross-check): for each ✱9 proposition the readings under which it is derived, read from the Lean statements, the one-variable cases of ✱1·2–✱1·6 left by each search, and the coverage with drinkers under A, C and L, and where C's proofs use ✱8·13 and L's use Switch (occurrences of `Thm9.exch` and `Thm9.switch` in the proof terms, ✱8·13's by the kinds of the quantifiers it exchanges; each combination of p. 142 searched again without and with the rule, and with drinkers, the drinkers counted); `scripts/star9_readings.py` writes them to [STAR9_READINGS.md](STAR9_READINGS.md), and `tests/test_star9_readings.py` pins them |
| `python3 scripts/mutation/mutate.py --quick` | the quick tier of the statement mutation ([STATEMENT_MUTATION.md](STATEMENT_MUTATION.md)), a step of `run_all.sh` and a check an export must pass before upload; runs `lake build` first: no unused hypothesis in the theorems written in the source (the 663 check theorems included), the seven planted cases flagged; no proof term of 13 sampled ✱1–✱5 statements accepts any of their 469 one-change mutants; 31 s in release 11.0.0, on a machine doing other work |
| `python3 scripts/mutation/mutate.py --full` | run by hand, with `scripts/release_check.sh` ([below](#the-long-checks)): the same for all 198 ✱1–✱5 statements and the 3,147 theorems that it takes from ✱9–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97, generated lifts and helpers among them, 37,009 mutants in all ([STATEMENT_MUTATION.md](STATEMENT_MUTATION.md#results)), copies of proofs recompiled (1,233 in the last run), each with one hypothesis replaced by `True` or one class argument removed, and the proof scripts re-elaborated against every tautological mutant of the ✱1–✱5 statements proved in the replay files (all but ✱1·2–✱1·6, `Thm`'s constructors, which have no script). No mutant survives, none is left undecided, and `scripts/mutation/expected.json` lists no finding. The kernel compares each proof's type with each mutant on normal forms, or, for 33 statements of ✱9, directly; a direct comparison stops after 20,000,000 steps, and a mutant left undecided fails the run ([STATEMENT_MUTATION.md](STATEMENT_MUTATION.md#how-a-mutant-is-compared)). The run fails too if the statements and mutants of a module are not those that this file lists, by their numbers and a digest; if whether a ✱1–✱5 mutant is a tautology is not known; and if Lean gives no verdict on a recompiled file. The last run, on the Lean code and scripts of `eadb13e`, before ✱74 and the chapters after it, took 4056 s with 4 jobs on a machine doing other work |
| `python3 scripts/kernel_census/census.py --ratchet` | the features of Lean's kernel that the PM derivations and their closure use equal `tests/expected_kernel_features.txt`, the non-internal `PM` and private PM-module axiom users in (a), (f), (b) and the checks, apart from those counted separately under the rule of `Checks/StructureFiles.lean`, equal `tests/expected_axiom_users.txt`, and the declarations of those closures used at a universe level above `Type` equal `tests/expected_levels.txt` ([KERNEL_CENSUS.md](KERNEL_CENSUS.md)); about seven minutes of processor time, run by `tests/test_kernel_census.py` |
| `python3 scripts/kernel_census/census.py --check` | the full kernel census (the static walk of every declaration and its closure; the kernel's re-check of each theorem, definition and opaque constant, with its unfoldings recorded, inductive types, constructors, recursors and `partial` or `unsafe` definitions excepted; the check theorems included) agrees with the tables of [KERNEL_CENSUS.md](KERNEL_CENSUS.md); about 25 minutes of processor time, not part of `run_all.sh` |
| `python3 scripts/external_checkers.py` | the proofs re-checked by two kernels independent of Lean's, con-leche and nanoda, on an export of `PM` and `Checks.PinnedStatements`, with a scan of the export, the checkers' counts reconciled with it, a check that no declaration of the repository has an implementation attribute, and ten negative controls ([below](#external-checkers)); a step of `run_all.sh`; the first run fetches and builds the tools (about 3 min more), later runs take about 3 min |
| `tests/run_all.sh` | the regression tests of [tests/](../tests/README.md), the checks of the Metamath files ([PM_MM.md](PM_MM.md), [PM_RAMIFIED.md](PM_RAMIFIED.md)) among them, and all of the above but `mutate.py --full` and `census.py --check` (`SKIP_SLOW=1` leaves out ClauseSearch, `SKIP_EXTERNAL=1` the external checkers); ends with "all checks passed", or, if something was left out, a Python test that skipped itself included, says so and names it |
| `scripts/release_check.sh` | run by hand ([below](#the-long-checks)): `tests/run_all.sh`, then the long checks; ends with "all release checks passed" only if every one of them ran and passed |

`AxiomCheck.lean` is generated by `scripts/gen_axiomcheck.py` ([scripts/README.md](../scripts/README.md)).
It covers every public `theorem` declaration written in a file under `PM/`, found by globbing, with its namespace (the ✱2–✱5
theorems, `complete`, ✱9–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88, ✱90–✱97, ✱9's own foundation in `PM/Found9/`, the rule, style and model modules), except for
source declarations in the files that `tests/structure_files.txt` lists. The results generated by the commands listed in
`scripts/gen_axiomcheck.py` are included even there. It covers besides
the public `def` and `abbrev` declarations written in the source whose full names contain "model", ignoring
case (`finModel`, `twoModel`, `tagModel`, `QModel.collapse`, `QModel.classical` and others), not every
definition of a model: `ordStruct`, `Cohen.den`, `Cohen.eval` and `Cohen.generic`, for example, are not
listed. AllAxioms checks non-internal names under `PM`, private declarations of PM modules, and other non-internal
names in those modules whose statements speak of derivations.
`tests/test_axiomcheck_coverage.py` checks that it is up to date, and `tests/test_regeneration.py` that it
and every other generated file are their generator's output, byte for byte. The "3123 PM propositions" of
RedCheck and StyleCheck are the theorems of ✱9–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 by ✱10's method whose names begin with `q` and a PM
number (`q34_1`, and variants such as `q12_1_var`; not helpers such as `qandMid`) and the 188 lifted copies of
✱2–✱5 (`PM.QL.t…`; ✱9's own method, `PM.F9.f…`, is not among them), a different unit from the assertions
counted in [PROGRESS.md](PROGRESS.md); that page defines both and, for the commit it names, sorts that commit's
PM propositions into its units.

The repository contains no `sorry`, no `native_decide`, no `axiom` declaration, and no `unsafe`,
`implemented_by` or `extern`, with one exception outside the library: the export tool
`scripts/prove2me/extract_commands.lean`, which no Lean file imports, declares `unsafe def main`, because
Lean requires unsafe code to enable initializers before it re-elaborates a file. `tests/run_all.sh`
allows exactly that line. Nor does a Lean file name `skipKernelTC` or `addDeclWithoutChecking`, an option
and a function of Lean's that add a declaration the kernel does not check; the same search refuses both.

### The long checks

Some checks take longer, or need tools that the proofs do not. We run them on our own machines, not on every
push. `scripts/release_check.sh` first checks nanoda's pin and fetches Mathlib, then runs the standing checks
(`tests/run_all.sh`), and then the checks in the table below. Releases 1.0.0 to 4.0.0 were pushed without a
passing run of it. From 5.0.0 on, a release is pushed only after the script has passed on the commit pushed.
The results of the external checkers and of the full statement mutation recorded on this page name the code
they were obtained on.

A complete run needs the three Metamath verifiers of `tests/test_pm_mm.py`, `tests/test_pm_ramified.py` and
`tests/test_pm_ramified_compr.py`, and the sources of Lean and Mathlib at the commits to which
data/naming/counterparts.json pins the counterparts. With `D` a directory outside the repository:

```
bash scripts/pm_mm/fetch_verifiers.sh "$D/verifiers"
export PM_MM_METAMATH="$D/verifiers/metamath" PM_MM_CHECKMM="$D/verifiers/checkmm"
export PM_MM_MMVERIFY="$D/verifiers/mmverify.py" COUNTERPART_SOURCES="$D/src"
for pin in leanprover/lean4@819816b2e0a3bf405af45ae5c7af2491d8f5bee6 \
           leanprover-community/mathlib4@0df444a360eaa60ab8c11dca51a86af692955474; do
  repo=${pin%@*} commit=${pin#*@}
  dir="$COUNTERPART_SOURCES/${repo#*/}-$commit"
  git init -q "$dir" && git -C "$dir" fetch -q --depth 1 "https://github.com/$repo" "$commit" &&
    git -C "$dir" checkout -q FETCH_HEAD
done
scripts/release_check.sh
```

The script stops at once if one of the four settings exported above is missing. It exits with 0 only if
every check ran and passed. `SKIP_STANDING=1` asks for a partial run, without the standing checks. A run
that passed but left something out, a Python test that skipped itself included, names it in its last line
and exits with 3.

| Check | Expected result |
|---|---|
| `python3 scripts/external_checkers.py --nanoda-upstream require` | as in `run_all.sh` ([below](#external-checkers)), and nanoda's pin must be the head of its repository: `scripts/release_check.sh` checks that before anything else, and stops at once if it is not; the standing checks run without this step (`SKIP_EXTERNAL=1`), so it runs once |
| `python3 scripts/mutation/mutate.py --full` | as above, with its time; "statement mutation: no unexpected finding". `mutate.py --compare-methods` (not part of the release check) runs both comparisons side by side and must report no disagreement; where the direct one is stopped there is nothing to compare ([STATEMENT_MUTATION.md](STATEMENT_MUTATION.md#how-a-mutant-is-compared)) |
| `lake exe cache get`, then `lake env lean MathlibCounterparts.lean`, in `Checks/MathlibCounterparts/` | the 14 Mathlib counterparts of ✱1–✱5 (data/naming/counterparts.json) compiled against Mathlib `0df444a` with its Lean v4.33.1: each states PM's formula exactly, by the criterion of [NAMING.md](NAMING.md#counterparts), and its `classical` flag matches the axioms its proof uses; prints "Mathlib counterparts: 14 checked by Lean against Mathlib 0df444a". A Lake project of its own, so the repository's `lake build` needs no Mathlib; the first `lake exe cache get`, which `scripts/release_check.sh` runs before the standing checks because two of the Python tests need it, downloads Mathlib's build, a few GB |
| `python3 scripts/second_statement.py --check` | the statements of ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62 and ✱70–✱73 compared with those that another AI model wrote ([below](#the-statements-written-twice)): 1,470 propositions as `data/second_statement.tsv` says, 1,468 altered statements told apart; prints "passed" |
| with `COUNTERPART_SOURCES=DIR`: `python3 scripts/export_names.py --check --verify-counterparts DIR` | each counterpart's file and line, and a Mathlib one's header and `variable` line, in checkouts of the pins at `DIR/<repository>-<commit>` |

An export also runs its own checks before upload, with the platform's Lean
([scripts/prove2me/README.md](../scripts/prove2me/README.md)); the quick tier of the statement mutation is
the first of them.

## The kernel replay

Lean can accept a declaration without checking its proof, as it does with the option `debug.skipKernelTC`. A
theorem of `False` whose proof is `True.intro` then builds, and `#print axioms` reports no axiom for it. This check
gives the declarations of the built libraries, `PM` and `Checks`, to Lean's kernel again:

```
lake build && python3 scripts/kernel_replay.py
```

It is a step of `tests/run_all.sh`. With that theorem in `PM/Trap.lean` it exits 1 and prints:

```
leanchecker found a problem in PM.Trap
uncaught exception: while replaying declaration 'PM.planted_source':
(kernel) declaration type mismatch, 'PM.planted_source' has type
…
kernel replay: FAILED (leanchecker's exit code 1)
```

It also fails, with the file's name, on a Lean file under `PM/` that nothing imports, so that `lake build` does not
build it. It does not catch:

- a fault of the kernel itself, since it is the kernel that built the library, run once more. The two kernels of the
  [external checkers](#external-checkers) are the second opinion;
- a proof by `sorry` or by an added axiom, which the kernel accepts: the axiom checks below and the search for
  forbidden keywords are for those;
- a declaration marked `unsafe` or `partial`, and anything the library imports from Lean;
- a source file changed since the last `lake build`;
- anything in the files `lake build` leaves out by design: the root check files, `Checks/` other than
  `PinnedStatements.lean` and `Canon.lean`, and `scripts/`.

<details>
<summary>How the replay finds the modules, and what it costs</summary>

The script runs `leanchecker`, a program that comes with Lean, on the compiled modules of the libraries of
`lakefile.toml`. `leanchecker` compares constructors and recursors with those the kernel makes from the inductive type,
and passes over a theorem that an imported module has under the same name with the same statement.

The script follows the import lines from the roots of the libraries that `lake build` builds, so a compiled copy left
from an earlier build does not hide a file that nothing imports. A compiled module whose source file is gone, left by
another branch or restored by the cache of the GitHub check, is not replayed: its files in `.lake/build` are deleted
first, and it is named. `tests/test_kernel_replay.py` plants wrong proofs, a file that nothing imports, a library that
`lake build` leaves out and a compiled module without its source.

It runs with one thread, since more take several times the memory (measured on the code of release 3.0.0, on a
machine with 8 cores at a load average of about 8):

| Threads | Wall time | Peak memory |
|---|---|---|
| 1 | 35 s | 0.88 GiB |
| 4 | 28 s | 4.57 GiB |

</details>

## The list of statements

A theorem that was weakened by accident still has a proof, so the checks of the proofs pass. This check fails
when a released statement changes, or a released theorem goes, and CHANGELOG.md does not say so. It uses
[data/statements.tsv](../data/statements.tsv), which has one line for every theorem written in the source of the built
libraries, `PM` and `Checks`, and for every definition a statement uses, directly or through others: its name, its
kind, a digest and its signature. The digest is a short fingerprint of what Lean reads as the statement.

**After adding, changing or removing a theorem or a definition, and after a merge**, run this, and commit the list if it
changed:

```
lake build && python3 scripts/statement_list.py
```

`tests/run_all.sh` runs the script with `--check`. It fails if the list is not up to date, or on a change like this:

```
changed between X.Y.Z — YYYY-MM-DD (its record commit) and the library as built, and not named in CHANGELOG.md:
PM.q24_141: statement changed
    was: … PM.QThm S ((PM.QF.clsSubset PM.QF.clsUniv α).iff (PM.QF.clsEq PM.QF.clsUniv α))
    now: … PM.QThm S ((PM.QF.clsSubset PM.QF.clsUniv α).imp (PM.QF.clsEq PM.QF.clsUniv α))
```

**If the change is meant**, name each declaration in CHANGELOG.md, in an item of its own under the heading of the
release being prepared (`## Unreleased` until that has a number). The failing check prints the item to copy:

```
- Changed or removed statements: `PM.q24_141`, `PM.F9.rep_russell_iff`.
```

A name elsewhere in CHANGELOG.md does not count, and neither does an item in an HTML comment or a fenced code block.
`PM.F9.*` covers every name under `PM.F9`; review the whole diff of the list before using it.

**What is compared.** The library as built is compared with the list of the last recorded release, and each recorded
release with the one before it. A release's list is the one at its record commit, the commit that first stored the
release in [data/progress_history.json](../data/progress_history.json). Every theorem and definition of the older list
that changed, or is no longer listed, must be named above the older release's heading; so must a definition that is
still there but that no statement uses any more. A theorem that is new since the last recorded release needs no entry:
it may still be corrected or removed until its own release is recorded.

**The list must be up to date when a release is recorded.** A theorem it lacks then is not protected. The check fails
if the list was out of date and no Lean file, `lean-toolchain`, `lakefile.toml` or `scripts/statement_list.py` has
changed since, and says to drop the record commit, commit the list, and record again
([MAINTAINING.md](MAINTAINING.md#a-routine-update)).

It does not catch:

- a statement that was wrong when it was first released. The pinned statements, the ledgers and
  [FIDELITY.md](FIDELITY.md) are about what the statements say;
- whether a change that CHANGELOG.md names is right. An entry covers every change to that name in its release;
- a change to a theorem added after the last recorded release, even if both are on main before the next is recorded;
- a change to a theorem that the list lacked when its release was recorded, once one of the files just named has
  changed since;
- a change to a definition of Lean's own library, which comes with a change of `lean-toolchain`;
- a theorem in a file `lake build` does not build, or one Lean makes by itself, such as an `injEq` lemma.

<details>
<summary>How releases are compared, and what a digest records</summary>

The commit that `data/progress_history.json` names for a release ([HISTORY.md](HISTORY.md)) is not the record commit,
and is not used here: it says where the release is measured, and can be an earlier commit, or none. Recording a release
again changes nothing, and neither does the way a branch landed. Until a recorded release has the list, the comparison
is with the list at the commit that added it.

The script exits 2, and says why, if it cannot compare: without git, in a shallow clone (the GitHub check fetches the
full history), if the list at a record commit is missing or has two lines for one name, if two branches each recorded
the same release, or if an entry of CHANGELOG.md is not in the form above. It does so too if
[Checks/StatementList.lean](../Checks/StatementList.lean) does not import every library root of `lakefile.toml`.

The digest is of the elaborated type, in the canonical text of [Checks/Canon.lean](../Checks/Canon.lean); for a
definition or an opaque constant with its value, for an inductive type with its constructors, and for a structure with
the names of its fields in order. It leaves out proofs, comments, docstrings, the letters of bound variables and the
order of declarations. It includes which arguments are implicit, and it does not recognize that two different
expressions are equal by definition. Renaming a bound variable does not change the digest; the list must be written
again if the signature it shows changed, and no entry is needed.

A changed definition changes its own line, not those of the theorems whose statements name it. Some have no line of
their own: the statement definitions of `PM/Statements.lean` and the helper definitions Lean makes are written out in
what uses them, and a constructor, recursor or projection is compared on the line of its inductive type. A theorem that
is renamed is reported as gone, and so is a private one whose file is renamed, since a private name contains its
module's. A new version of Lean, or a change to what the digest records, can change very many digests at once; `PM.*`
and `_private.*` then name them all.

`tests/test_statement_list.py` plants changes in a small library of its own, and tries branches, merges, rebases and
missing history on scratch git repositories. The check took 20 s and 0.95 GiB, measured as the replay was above.

</details>

## The statements, written twice

A computer can check that a proof is right. It cannot check that the statement proved is the one that Whitehead and Russell
printed. So we had the statements written a second time, by another AI model, not of the maker of the one that wrote ours. It
put PM's numbered propositions into Lean, the language in which the computer checks our proofs. It worked from the Project
Gutenberg text of the 1910 edition, and from a list of 107 slips in that text, which is ours and was made from images of the
pages. The computer then compared the two statements of each proposition.

**How far the second writing stands on its own.** The other model was told not to open our files of the chapters that it was
writing, and the records of its sessions show that it was shown nothing of them but our definitions of ✱38. It had to learn
how this library writes PM's signs. The files that say so state some propositions again, for classes and relations: 102 of the
468 in ✱30 to ✱37. So we had a program go through all that it was given to read. A proposition counts as exposed if its
number, or a line of our statement of it, stands there, or if our list of slips names it, and so do all of ✱38 and the nine
that use a condition on φ taken from us. That makes 115 of the 1,470, and 68 of the 633 in ✱30 to ✱43. The other 1,355 are not
exposed in this sense, but share our signs and conventions. (That the table below has the same number once more is chance.)
[Checks/SecondStatement/](../Checks/SecondStatement/README.md#what-it-saw-of-our-work) has a table by chapters.

<!-- second-statement:begin -->
The table covers ✱30 to ✱38, ✱40 to ✱43, ✱50 to ✱56, ✱60 to ✱62, ✱70 to ✱73: 1,470 propositions. 20 of our numbered statements said less than the page: 8 have been widened, and 12 have a wider theorem beside them.

| Chapter | Propositions | Same formula after definitions and proved conditions are supplied | Equivalent | Ours says more | Same as a second theorem of ours | The same but for a condition | Different | Widened, or a wider one beside it |
|---|---|---|---|---|---|---|---|---|
| ✱30 | 31 | 22 | 0 | 9 | 0 | 0 | 0 | 0 |
| ✱31 | 25 | 23 | 2 | 0 | 0 | 0 | 0 | 0 |
| ✱32 | 38 | 37 | 1 | 0 | 0 | 0 | 0 | 0 |
| ✱33 | 69 | 63 | 5 | 0 | 0 | 1 | 0 | 2 |
| ✱34 | 53 | 52 | 1 | 0 | 0 | 0 | 0 | 0 |
| ✱35 | 97 | 88 | 5 | 0 | 0 | 4 | 0 | 4 |
| ✱36 | 23 | 23 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱37 | 132 | 123 | 4 | 1 | 4 | 0 | 0 | 4 |
| ✱38 | 13 | 12 | 0 | 0 | 1 | 0 | 0 | 1 |
| ✱40 | 63 | 62 | 0 | 0 | 0 | 0 | 1 | 0 |
| ✱41 | 43 | 43 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱42 | 9 | 8 | 1 | 0 | 0 | 0 | 0 | 0 |
| ✱43 | 37 | 37 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱50 | 51 | 49 | 0 | 0 | 2 | 0 | 0 | 2 |
| ✱51 | 51 | 51 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱52 | 35 | 35 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱53 | 53 | 53 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱54 | 32 | 32 | 0 | 0 | 0 | 0 | 0 | 7 |
| ✱55 | 79 | 74 | 5 | 0 | 0 | 0 | 0 | 0 |
| ✱56 | 47 | 47 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱60 | 47 | 47 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱61 | 44 | 44 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱62 | 28 | 28 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱70 | 43 | 43 | 0 | 0 | 0 | 0 | 0 | 0 |
| ✱71 | 139 | 136 | 2 | 1 | 0 | 0 | 0 | 0 |
| ✱72 | 114 | 112 | 1 | 1 | 0 | 0 | 0 | 0 |
| ✱73 | 74 | 11 | 63 | 0 | 0 | 0 | 0 | 0 |
| All | 1,470 | 1,355 | 90 | 12 | 7 | 5 | 1 | 20 |
<!-- second-statement:end -->

✱74, ✱80 to ✱85, ✱88 and ✱90 to ✱97 are not in the table.

What the columns mean:

- **Same formula after definitions and proved conditions are supplied**: one formula, once the definitions of the signs are
  written out, and once a condition that one side states and the other leaves out is supplied where it is a theorem (below).
  It is not always the printed one. At ✱34·12, ✱35·89, ✱40·18, ✱43·491, ✱55·281, ✱55·35, ✱56·121 and ✱56·261, for example,
  both depart from the 1910 print, where it has a slip. [FIDELITY.md](FIDELITY.md#what-the-proofs-found-in-the-text) says what
  is printed.
- **Equivalent**: written differently, and proved to say the same. Mostly it is a question of how far a phrase such as "the
  domain of R" reaches in the formula, which PM does not always print.
- **Ours says more**: the other statement follows from ours, and ours needs less. Ten of the twelve are proved without the
  axiom of reducibility, and in ✱71·532 and ✱72·184 it has two letters where the print has one twice.
- **Same as a second theorem of ours**, and **the same but for a condition**: our numbered theorem covers fewer types than the
  page allows, or asks more of a letter than it needs to. Beside it stands a second theorem without that limit, and that one
  is compared. In five of the twelve ours has a condition that the other statement lacks: that there is something of a certain
  type.
- **Different**: ✱40·69. Ours has the sign that is printed (p. 329). The other statement follows a slip of the Gutenberg text.
- **Widened, or a wider one beside it**: here the comparison found our numbered statement to say less than the page. Nothing
  that we had proved was false. ✱33·29 now allows the three types the print leaves open, reading the first two Λ as null
  relations. Seven of ✱54, from ✱54·44 to ✱54·452, keep conditions that the page does not print, on x and y and on φ. The one
  on φ is now weaker than it was. Where x and y are terms, these conditions can be proved. The other twelve still say less
  than the page, and have a wider theorem beside them.

**In ✱30 to ✱37 the two are compared only where both speak.** Ours are stated there for terms, of any type, and for classes of
terms and relations between them. The other model's hold for relations between classes as well, and so on upwards. PM uses
these chapters in that way later, and the library proves the higher cases as later chapters need them, not all of them
([PROGRESS.md](PROGRESS.md)). This limit is not counted in the table. In these chapters the other model also states conditions
that are theorems for terms. In 142 of the propositions counted as the same it asks that some predicative function give a
class, a relation or a term. PM has that by the axiom of reducibility. In six others, ✱30·13, ✱30·141, ✱30·142, ✱30·19, ✱30·33
and ✱37·63, it asks that a function of a term have equivalent values for identical terms, which is ✱13·12. Ours leaves both
out.

**What agreement shows.** Agreement shows that, at the types compared and with the stated allowances, two readings give the
same proposition or provably equivalent ones. The comparison can expose a misreading peculiar to one reader. It cannot
establish fidelity to the printed page. Both readers used the library’s signs and conventions, and sometimes shared its
corrections or premises.

One such premise is the condition on φ in ✱54·44 to ✱54·452. The other model took it from us, and we then changed ours to
match. The other model worked from the Gutenberg text, not from the printed page. Our statements were read from images of the
pages, as the header of each chapter's Lean file says. Both readers are AI models, and neither is a person.

**To run it again:** `python3 scripts/second_statement.py --check`, after `lake build`. It takes about ten minutes. The other
model's statements are in [Checks/SecondStatement/](../Checks/SecondStatement/README.md), with what was changed in them, and
`data/second_statement.tsv` says of each proposition how the two compare. The script makes the comparison again, and where one
statement gives the other it has Lean check a proof of that. It also tests itself. It alters one statement of the other model
for each of 1,468 propositions, by one sign, such as "and" to "or", or by denying the whole, and the comparison must then
fail. It must fail too for five statements of ours in which a fault is planted: two wrong letters, two types made one, a
premise left out, and a printed hypothesis left out. Where a search does not come to an end, that shows nothing, and the check
fails.

## External checkers

Lean's own kernel checks every proof when the project is built. `scripts/external_checkers.py` exports
the proofs and has them checked again by two kernels written independently of it, so that a proof
accepted only because of a bug in Lean's kernel would have to get past both as well. It is a step of
`tests/run_all.sh` and of `scripts/release_check.sh`, and exits nonzero unless every part below passes.

### The tools and their versions

All three are fetched from their repositories at pinned commits and built by the script, in
`.lake/external-checkers/` (not tracked).

| Tool | Repository, pinned commit | What it is |
|---|---|---|
| lean4export | `leanprover/lean4export` at `076e8e5` (tag v4.34.0; export format 3.1.0) | Lean's exporter: reads the `.olean` files the build wrote and writes every declaration as JSON lines. Built with this repository's toolchain (Lean v4.34.1), which the script writes over the tag's `lean-toolchain` |
| con-leche | `leanprover/con-leche` at `c26f793` (2026-10-14), built with its own toolchain, Lean v4.35.0-rc3 | a kernel written in Lean, with its own term representation, run with `--verified`: the mode with the extra comparisons its consistency proof relies on |
| nanoda | `ammkrn/nanoda_lib` at `7aa17cf` (crate version 0.4.33), built with `cargo build --release --locked` (measured with rustc 1.99.0) | a kernel written in Rust |

Ruling 69 asks for pinned versions, with nanoda kept current. `--nanoda-upstream require`, which the release
check passes, fails unless the pin is the head of nanoda's repository (or if that repository cannot be
reached); the standing checks only report it.

### What is exported

`lean4export PM Checks.PinnedStatements`, run under `lake env` after `lake build PM
Checks.PinnedStatements`: every constant of the environment that importing those two modules gives, with
these exclusions, all the pinned exporter's (DOCUMENTED by its source, `Main.lean` and `Export.lean` at
`076e8e5`):

- names Lean marks internal are not exported for their own sake, only where an exported declaration uses
  them;
- declarations marked `unsafe` or `partial` are never exported (the exporter's `--export-unsafe`, not
  used, would include them). Under `PM/` and `Checks/` there were 44 at `8dbf6e2`, all the compiler's
  `…._unsafe_rec` copies of recursive definitions, whose logical definitions are exported (MEASURED, below);
- the export is logical: it carries each declaration's type and value, not the compiler's attributes. An
  `@[implemented_by]` or `@[extern]` attribute, which has compiled code replace a definition's own, is
  not in it, so neither the checkers nor the scan see one. Such code matters to a proof only through
  `Lean.ofReduceBool`, `Lean.ofReduceNat` or the auxiliary axiom of `native_decide`, which the scan
  catches; still, the script checks separately, on the environment the build wrote, that no declaration
  of a module under `PM` or `Checks` carries either attribute (below).

That is the whole library under `PM/`, the pinned statements and their check theorems, and everything they
import from Lean's own library, which is checked too. Counted two ways (MEASURED by the scan, at
`8dbf6e2`): 167,603 declaration records, one per declaration, an inductive declaration with its
constructors and recursors as one; or 175,577 constants, an inductive declaration's types, constructors
and recursors each counted. By first name component, records and constants: `PM` 2,946 and 3,225; `Lean`
54,360 and 59,127; `Std` 40,781 and 42,340; private names (`_private`) 33,478 and 34,065, ... (a record
counts under its type's name, a constant under its own, so a private constructor of a public structure
counts under `_private`). Not exported: `Checks/Canon.lean`, the root check files (`RedCheck.lean`, ...),
and the meta-programs under `scripts/`. The export is deterministic: its SHA-256 at `8dbf6e2` is
`0ad60837b4b3fb7a029582399ac41c5a29f25a6d15e5aeefab69bba4893094df` (766,638,582 bytes), the same as at
`6b95af9`, whose `PM/`, `Checks/`, lakefile and toolchain are the same, and as an export of `6b95af9` made
earlier in another environment.

### The axiom policy, and the scan

Lean's core library declares seven axioms, so every export contains them, used or not: the three standard
ones (`propext`, `Quot.sound`, `Classical.choice`), `sorryAx`, and `Lean.trustCompiler`,
`Lean.ofReduceBool`, `Lean.ofReduceNat`, through which a proof can rest on compiled code.

- con-leche accepts only the three standard axioms; it skips the declaration of `sorryAx` but rejects a
  use of it, and replaces the other three by definitions of the same type (DOCUMENTED, its README).
- nanoda cannot be run with unpermitted axioms as a hard error on such an export: it then stops on the
  declaration of `sorryAx`. With the hard error off, an axiom not permitted is skipped and is an error
  only where a declaration uses it; but `Lean.trustCompiler` must then be permitted, because the bodies of
  two opaque core constants, `Lean.reduceBool` and `Lean.reduceNat`, name it, and without it nanoda
  panics (MEASURED; upstream issue ammkrn/nanoda_lib#53). An opaque body never unfolds, so admitting it
  there admits no proof that rests on compiled code. nanoda is therefore run with `propext`,
  `Quot.sound`, `Classical.choice` and `Lean.trustCompiler` permitted and the hard error off.
- So that this configuration hides nothing, the script scans the export itself, and fails unless: the
  only axioms declared are those seven; no declaration's type, value or recursor rules name `sorryAx`,
  `Lean.ofReduceBool` or `Lean.ofReduceNat`, directly or through an expression; and only
  `Lean.reduceBool` and `Lean.reduceNat` name `Lean.trustCompiler`. Since every declaration of the export
  is scanned, one that reaches such an axiom through another constant is caught at that constant.
- Every rule compares names as the export structures them: a sequence of components, each a string or a
  number, read whole from the JSON (escapes decoded), never a printed or dotted form. A Lean name may
  have a component with a dot in it, written `«Lean.reduceBool»`: one component, a different name from
  core's `Lean.reduceBool`, of two, though both print alike. A scan comparing printed names passed both
  `axiom «Classical.choice» : False` and an opaque `«Lean.reduceBool»` whose body names
  `Lean.trustCompiler` (MEASURED); nanoda, which takes its permitted axioms as printed names, admits
  the first. Both are negative controls below.
- Each checker's count must agree with the export's: con-leche's, one per declaration record, the
  export's records; nanoda's, which counts an inductive declaration's types, constructors and recursors
  separately and leaves out the axioms it skips, the export's constants less the axioms declared and not
  permitted to it. At `8dbf6e2`: con-leche 167,603 = 167,603 records; nanoda 175,574 = 175,577 constants −
  3 (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`). A checker that stops early, or skips more than
  it says, fails the step even with exit code 0.
- `scripts/implementation_attributes.lean`, run on the built environment of `PM` and
  `Checks.PinnedStatements`, found at `8dbf6e2` no `@[implemented_by]` or `@[extern]` attribute on any of
  the 3,444 declarations of modules under `PM` or `Checks` (internal names included), and listed their 44
  `unsafe` or `partial` ones, which the export leaves out; a declaration with either attribute fails the step.

### Negative controls

Each rule is seeded with a fault (ruling 59), every run: a small module is compiled, the closure of its one
theorem exported, and each checker named must reject it: con-leche and nanoda with the exit code and message
they give for an axiom they do not admit, naming the planted one, and the scan for the reason planted.
con-leche and nanoda may accept a control they are not required to reject; but if either gives no verdict,
because it was killed or stopped on an error of its own, the control fails.

| Control | Must reject it | What happens (MEASURED, 2026-10-15, with nanoda at `e0d76f5`; the same at `7aa17cf`) |
|---|---|---|
| `theorem bad_sorry : False := sorry` | con-leche, nanoda, the scan | con-leche: "use of the sorryAx axiom"; nanoda panics on the skipped `sorryAx`; the scan: `sorryAx` named |
| a stray `axiom stray_axiom : False`, used | con-leche, nanoda, the scan | con-leche: "non-standard axiom"; nanoda panics on it; the scan: an axiom not among the seven |
| `theorem … : 2 + 2 = 4 := by native_decide` | the scan | in Lean v4.34 `native_decide` declares an auxiliary axiom; all three reject it as a stray axiom |
| a use of `Lean.ofReduceBool` | the scan | con-leche accepts it (it replaces the axiom by a definition); nanoda panics on the skipped axiom |
| a use of `Lean.ofReduceNat` | the scan | the same |
| a use of `Lean.trustCompiler` | the scan | con-leche and nanoda accept it; the scan rejects it |
| `axiom «Classical.choice» : False`, one component, used | con-leche, the scan | con-leche: "non-standard axiom"; nanoda accepts it (4 declarations checked); the scan: an axiom not among the seven, `«Classical.choice»` |
| `opaque «Lean.reduceBool» : True := Lean.trustCompiler`, one component, used | the scan | con-leche and nanoda accept it; the scan: `Lean.trustCompiler` named by `«Lean.reduceBool»` |
| `@[implemented_by runtime] def logical : Bool := true` | the attribute check | found on `logical` |
| `@[extern "pm_external"] def external : Bool := true` | the attribute check | found on `external` |

nanoda's rejections are panics (exit 101), not error reports. The last two are valid logical definitions,
which every checker accepts; they are not exported, but read by `scripts/implementation_attributes.lean`
from the compiled module, as the repository's declarations are. `tests/test_external_checkers.py` checks the
scan's rules on small hand-written exports, one fault per rule, without running a checker: among them the
two lookalike names, a definition named `«Lean.ofReduceBool»` that must pass, numeric and string components,
and a component written with JSON escapes, so that a scan flattening names again fails it. It runs `main()`
with each checker's output replaced, and requires a count that disagrees, or a crash of either checker, on
the proofs or on a control, to fail the step; and it checks that both scripts run the step.

### Figures

MEASURED on the PM code of `8dbf6e2`, with the script as committed with this section, which pinned nanoda at
`e0d76f5` (crate version 0.4.23), 4 threads for each checker, the commands niced, on a machine with 8 cores: the run started at a load
average of 1.36 (other work on the machine) and ended at 3.15, with a peak of about 4.5 while the checkers
ran. The tools were built by an earlier run; their builds are those of the first run of the script
(load 0.08 at its start). Peak memory is the maximum resident set of the step's process tree.

| Step | Result | Wall time | Peak memory |
|---|---|---|---|
| build lean4export, con-leche, nanoda (first run only) | built | 8 s, 2 min 47 s, 18 s | 0.97 GiB, 0.94 GiB, 0.31 GiB |
| export | 167,603 declaration records, sha256 above | 44 s | 1.77 GiB |
| con-leche `--verified` | accepted 167,603 declarations | 49 s | 0.74 GiB |
| nanoda | 175,574 declarations, no typechecker error | 37 s | 0.93 GiB |
| the scan | the seven axioms declared; `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` named by none; `Lean.trustCompiler` only by `Lean.reduceBool` and `Lean.reduceNat`; both counts agree | 31 s | 0.28 GiB |
| the implementation attributes | none on the 3,444 declarations under `PM` and `Checks`; 44 `unsafe` or `partial` | 11 s | 3.01 GiB (two environments loaded, Lean's own and the repository's) |
| the ten negative controls | each rejected as required | 13 s | 1.44 GiB |
| the whole run, tools built | passes | 3 min 9 s (load 1.36 at the start, 3.15 at the end) | 3.01 GiB |

The earlier code of the script, without the count reconciliation, the attribute check and the last four
controls, took 2 min 34 s from a load of 0.05; its first run, the tools built in it, 5 min 56 s.

### What these checks show, and what they do not

The run above shows that two kernels other than Lean's, one written in Lean and one in Rust, accept every
declaration of the export of `8dbf6e2`, that commit's PM proofs and pinned statements among them, under
the axiom policy above; and that no declaration of that export rests on `sorryAx` or on compiled code.
With nanoda at `7aa17cf`, every part of the step also passed on release 3.0.0 (`11fd166`): con-leche
accepted its 168,558 declaration records, and nanoda checked 176,549 declarations, as the export's counts
require. The figures here for our own runs of the two checkers stop at release 3.0.0; from release 5.0.0 on
the step has to pass before a release is pushed ([the long checks](#the-long-checks)).

The companion project [proof-checking-across-foundations](https://github.com/willmcginnis/proof-checking-across-foundations) has a
checker of its own. It accepts one file with 2,231 of the 2,282 theorems whose names begin with `PM.` in release 3.0.0, all 744
numbered propositions that release proves among them ([its
report](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#2231-theorems-of-the-principia-formalization-in-one-file)).

It has also given the whole export of release 3.0.0, 168,558 declaration records, to three checkers by others, each with a theorem about
what it accepts: con-leche, con-ron, which is written in Rust, and con-agua, in x86-64 assembly. Each accepted the export, and each rejected
a copy in which one theorem has the proof of another ([its
report](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/verification.md)). By their own accounts con-ron's
and con-agua's theorems go back to con-leche's, so these are three programs and not three separate proofs of soundness; and the proof of
con-ron's theorem, in the version that was run, uses one axiom besides Lean's three. Con-ron's authors have since
removed it; the companion project did not build a version without it. These runs do not establish the hypotheses of the checkers' theorems.

On release 14.0.0 of this library its result is this ([its report](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#release-1400-of-the-principia-formalization) has the
details), after one for [release 11.0.0](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#files-with-leans-own-axioms),
one for [release 12.0.0](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#release-1200-of-the-principia-formalization)
and one for [release 13.0.0](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#release-1300-of-the-principia-formalization):

**With ten times the usual work budget `proved-core verify` says yes, with structure eta, to one file with 8,482 of the 8,531 theorems
of release 14.0.0, all 2,214 numbered propositions that this release proves among them; and yes by con-leche's rules alone to one with
8,465, again with all 2,214.**

*Structure eta* says that a value of a structure is the structure's constructor at its fields. It is one rule more than those of
con-leche's published proof fragment, to which the project has added it; con-leche's own checker, a larger program, has such a rule. The
rule is proved sound within the stated universe bound; con-leche's authors have not endorsed that proof. For the
propositions the rules of the fragment are enough, as the second file shows. Left out of both files are 43 theorems that rest on nested
inductive types or opaque constants, which the program does not read, and six that are or use one of two generated helpers, which it
declined: `check_table_kinds63._proof_1_1` and `check_table_kinds64._proof_1_1`. In that release each of these two was one computation
over a whole table. The checks that they belong to, `check_table_kinds63` and `check_table_kinds64`, are now made in small pieces
(PM/Types/Star63To65.lean). No result for the split checks is reported here.

The theorems are theorem records of our own modules, generated lemmas and self-checks included. Both answers hold at the bound 4, a
bound on universe levels. To read them rightly:

- The files use Lean's three standard axioms and the quotient constants. No derivation of PM in this library
  depends on an axiom of Lean ([below](#leans-axioms)).
- What a yes gives, by a theorem proved in Lean, is a model of the file in set theory, at the universe levels that the model
  covers. It is not a derivation in PM's system.
- That theorem is about the bytes of the file. Trusted are, among other things, that the program was given these bytes; that
  the compiled program computes the function which the theorem is about; that the project's description of the export format
  is right; and that no projection is written out at a needlessly high universe level, since the bound, and the levels that
  the model covers, are counted on what is written out. But for this choice of a level, the part of the program that reads
  the file is not among the things trusted. [Its page has the whole
  list](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#a-yes-is-about-the-bytes-of-the-file).
- A yes does not say that Lean's own kernel would accept the file. Con-leche and nanoda did accept both, and each declaration
  record of the larger is the same, field for field, as in the release's export, once the numbers by which records refer to each
  other are looked up.

Lean's own kernel has checked a proof that two lists of declarations, for ✱2 and ✱54 of release 11.0.0, each with all that the chapter
uses, pass con-leche's rules, and so have a model in set theory at a limited range of universe levels. The proof assumes no verdict of the
compiled checker ([its report](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#two-chapters-with-a-proof-that-leans-own-kernel-checked)).
Trusted are that kernel, with its three axioms and its universes; that these rules are Lean's; and the programs that made the two lists of
declarations from our export. Presented as those programs wrote them, 4 of the 401 declarations for ✱2 and 5 of the 1,236 for ✱54 are
refused by Lean's kernel, which accepts the export's own records of them. The lists match our 67 and 32 propositions by name only. Again a model is no derivation in PM's system. The 32
of ✱54 assume the axiom of reducibility, as they do here, and no other chapter is covered.

The same project has derived the 28 numbered propositions of ✱9 once more, from checked certificates ([its
page](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/derivation-certificates/star9/README.md)). It calls
this alpha work, which neither uses the checker described above nor says anything of it. The propositions are taken as release 2.0.0
(`757ca2d`) states them, under one of our four readings: A, the definitions as printed with no rule added
([STAR9_READINGS.md](STAR9_READINGS.md)). A certificate is a list of steps in a small first-order copy of the rules that ✱9 uses,
✱1·2–✱1·6, ✱9·1, ✱9·11, ✱9·12 and ✱9·13. Lean proves that if a library of propositional
certificates and that of the ✱9 certificates each pass their check, then every proposition that the ✱9 library certifies is derivable in the copy; and Lean
has checked that both pass. A second theorem carries each derivation over to `Thm9`, our system for ✱9, and gives the proposition in the very form
in which this repository declares it. Lean reports no axiom for any of this. Trusted are Lean's kernel, and two things that a reader has
to look at: that `757ca2d` is the code meant, and that `Reading.printed` is reading A. A derivation in the copy gives a theorem here, and
nothing is claimed the other way. Nor is anything claimed about the other readings, about ✱10, or about whether `Thm9` is faithful to PM,
and the certificates are not PM's own proofs. No check of this page runs any of it.

The checks of this page do not show:

- that the statements say what PM says: that is the business of the pinned statements, the ledgers and
  [FIDELITY.md](FIDELITY.md). Con-leche and nanoda check the export they are given;
- that the export is faithful to the proofs: lean4export runs on Lean's own runtime and reads the
  `.olean` files Lean's elaborator wrote. A fault there is shared by con-leche and nanoda;
- that con-leche is consistent. Its repository proves, in Lean, that every environment it accepts in
  `--verified` mode has a model in a set theory, ZF without infinity or choice together with an ω-chain of
  Grothendieck universes, so that it accepts no proof of `False` (DOCUMENTED, its README; we build the
  checker, not that proof, and have not checked it). That set theory is stronger than ZF. The companion
  board tracks subsequent soundness work and the choice of base
  ([ROADMAP.md](ROADMAP.md#tracked-elsewhere)), not this repository. con-leche's arithmetic on numerals
  uses Lean's runtime (DOCUMENTED);
- anything of the kind for nanoda, which has no such proof; it reports its rejections by panicking;
- anything about the declarations not exported (above), or about the compiler's attributes, which the
  export leaves out: the attribute check covers the repository's declarations only, not Lean core's,
  where such attributes are common (`Nat.add`'s `@[extern]`, for one); the checkers use the logical
  definitions.

## Lean's axioms

Every PM theorem (✱2–✱5, ✱9–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97, and ✱9 by its own method in `PM/Found9/`) and the completeness theorem
`complete` report "does not depend on any axioms" under `#print axioms`. PM's primitive propositions are not
Lean axioms: they are the rules of the embedded proof systems (`Thm`, `QThm`, and `Thm9` for ✱9's method).

The exhaustive check (`AllAxioms.lean`) finds two kinds of declarations that use Lean's standard axioms. None of either is
a PM derivation, an axiom-free consistency theorem or a counter-model.

**1,174 declarations** in the files listed in `tests/structure_files.txt`. They include lemmas about structures, which say what a
proposition of PM comes to in a structure and are proved in Lean's classical logic. A program (PM/WithoutRed/FromModels.lean)
uses such proofs as patterns for axiom-free derivations. Others are parts of programs and tactics. The count goes by file and by
statement, not by use: a declaration of these files whose statement speaks of a derivation in any of the library's proof systems
(`Thm`, `QThm`, `QProof`, `Thm9`, `Thm9NoDummy`, `CThm`, `BThm`), by name or by way of a definition, may use no axiom (`Checks/StructureFiles.lean`; `tests/test_axiom_users.py`).

**40 other declarations:**

- *Compiler-generated* (`propext` only): 29 `injEq` lemmas, and a `Repr` instance and its function (for
  printing formulas). Lean generated the `injEq` lemmas for constructors with arguments; 14 of them are
  for the syntax of ✱9's method, from four types: `PM.F9.EF` (5), `PM.F9.PF` (3), the printed
  expressions `PM.F9.PE` (5) of the prenex Switch, and the structure `PM.F9.Reading` (1). The finite
  expressions `PM.F9.EExpr` and `PM.F9.PExpr` (`PM/Found9/Expr.lean`) are declared without them. No
  theorem of `PM/Found9/` uses an axiom, `star9_iff_star10`, `thm9_sound`, `consistent9`, `exch_not_general`,
  `switch_not_general` and `switch_wide_unsound` included. The meta code of `PM/Found9/SearchTactic.lean` (namespace
  `Star9Search`, outside `PM`) proposes the parts of a merge to the proof search, and that of
  `PM/Found9/DrinkerTactic.lean` (namespace `Star9Drinker`) builds the proofs with drinkers, whose terms the
  kernel checks; neither is part of any proof.
- *Propositional metatheorems* (`propext`, `Quot.sound`): `PM.sound`, `PM.not_thm_of_countermodel` and
  `PM.star1_4_variant_not_a_theorem`; and the check theorem that pins the last one's statement,
  `PM.check_pinned_star1_4_variant` (Checks/PinnedStatements.lean), which is proved by it.
- *The general (classical) collapse model* (`propext`, `Classical.choice`, `Quot.sound`): `classicalAll`, its
  specification and `QModel.classical`, which give classical quantifiers over arbitrary function spaces, for
  any domain of individuals; and `consistent_collapse`, `consistent_collapse_of_style`, which evaluate in it.
  The same consistency statements are proved without axioms in the finite model.

`PM.qsound` proves soundness by induction for every `QModel` and every `Sys`. `qsound_base` proves soundness
by induction for every `QStruct` when comprehension and reducibility are disabled, and
`qsound_of_predicativeSound` for every system of one of the four styles in a `QStruct` in which that style's
system with comprehension and without reducibility is sound at its own variables. `Cohen.sound` proves
soundness by induction in the Cohen model, whose truth values are regular sets of forcing conditions, for
the systems without reducibility of every style that admits at a function type only formulas passing `Lvl`
at its order, as each of the four styles does (`adm1_lvl`, `adm2_lvl`). `Graded.sound` proves soundness
by induction, at each structure's own variables, in three variants of the Cohen model whose predicative
functions of low order take crisp or clopen values, for the systems without reducibility of a style whose
admitted formulas at the restricted types take values in the restricted class (`sound_crisp`,
`sound_clopen`, `sound_order1_matrix`, `sound_order1_lowestOrder_asArgument`). `qthmWith_sound` carries
soundness in a `QStruct` to a system with further primitive propositions that are true there
(`PM/Reducibility/Extension.lean`). All these proofs are axiom-free.
The axiom-free consistency proofs (`consistent`, `consistent_all`, `consistent_of_style`) and the eight
quantified counterexamples use finite coded models. E1 uses `twoModel` through
`liftThm`, and B11 uses `ordStruct` through `qsound_base` and the Cohen model through `Cohen.sound`. See
[SEMANTICS.md](SEMANTICS.md).

## Which theorem needs which rule

The proof system `QThm S` has PM's rules beyond ✱1–✱11 as opt-in modules
([ARCHITECTURE.md](ARCHITECTURE.md)). A theorem that uses a rule takes its class in its signature
(`[Reducibility S]`, `[Comprehension S]`; [PRINCIPLES.md](PRINCIPLES.md) §4), and `RedCheck.lean` checks it
from the proofs, including evidence passed in any other way (such as an explicit hypothesis
`h : S.red = true`). The table is from the signatures; RedCheck finds the same from the proofs, with 0
disagreements.

| Rule | Theorems that take it |
|---|---|
| none (hold in every system) | all 188 lifted ✱2–✱5 (`QL.t…`); all of ✱9–✱11; ✱13·1, ✱13·15, ✱13·17, ✱13·18, ✱13·19; ✱14·1, ✱14·101, ✱14·11, ✱14·111, ✱14·112, ✱14·113, ✱14·121, ✱14·18, ✱14·201, ✱14·21, `q14_21_neg`, ✱14·24, ✱14·271, ✱14·272, ✱14·28, ✱14·34; ✱20·1, ✱20·11, ✱20·111, ✱20·6, ✱20·61, ✱20·62, ✱20·63, ✱20·633, ✱20·64; ✱21·1, ✱21·11, ✱21·111, ✱21·6, ✱21·61, ✱21·62, ✱21·63, ✱21·633, ✱21·64; ✱22·1, ✱22·4, ✱22·42, ✱22·44, ✱22·441, ✱22·46; ✱23·1, ✱23·4, ✱23·42, ✱23·44, ✱23·441, ✱23·46; ✱24·5, ✱24·58; ✱25·5, ✱25·58; ✱30·1, ✱30·11, ✱30·15, ✱30·16, ✱30·17, ✱30·18, ✱30·2, ✱30·34, ✱30·5; ✱37·104 |
| `Reducibility` (✱12·1, ✱12·11) | `q12_1`, `q12_11`, `q12_1_var`, `q12_11_var`; ✱13·101, ✱13·11, ✱13·12, ✱13·13, ✱13·14, ✱13·16, ✱13·171, ✱13·172, ✱13·181, ✱13·182, ✱13·183, ✱13·191–✱13·196, ✱13·21, ✱13·22, ✱13·3; ✱14·12, ✱14·122, ✱14·123, ✱14·124, ✱14·13, ✱14·131, ✱14·14, ✱14·142, ✱14·144, ✱14·145, ✱14·15, ✱14·16, ✱14·17, ✱14·171, ✱14·2, ✱14·202–✱14·205, ✱14·22, ✱14·23, ✱14·241, ✱14·242, ✱14·25, ✱14·26, ✱14·27, ✱14·3, ✱14·31, ✱14·32, ✱14·33, ✱14·331, ✱14·332; ✱20·112–✱20·59, ✱20·7–✱20·81; ✱21·112–✱21·58, ✱21·7–✱21·71; the other 66 of ✱22's 72, the other 66 of ✱23's 72, the other 68 of ✱24's 70 and the other 68 of ✱25's 70, the other 22 of ✱30's 31, all 25 of ✱31, all 38 of ✱32, all 69 of ✱33, all 53 of ✱34, all 97 of ✱35, all 23 of ✱36, the other 131 of ✱37's 132, all 13 of ✱38, all 63 of ✱40, all 43 of ✱41, all 9 of ✱42, all 37 of ✱43, all 51 of ✱50, all 51 of ✱51, all 35 of ✱52, all 53 of ✱53, all 32 of ✱54, all 79 of ✱55, all 47 of ✱56, all 47 of ✱60, all 44 of ✱61, all 28 of ✱62, all 43 of ✱70, all 139 of ✱71, all 114 of ✱72, all 74 of ✱73, all 86 of ✱74, all 75 of ✱80, all 18 of ✱81, all 32 of ✱82, all 54 of ✱83, all 50 of ✱84, all 46 of ✱85, 42 of the 43 of ✱88 (✱88·3 is the definition), all 43 of ✱90, all 113 of ✱91, all 41 of ✱92, all 57 of ✱93, all 27 of ✱94, all 60 of ✱95, all 87 of ✱96 and all 51 of ✱97, and the variant `q23_45_iff`; `trap_empty`, `trap_unit` |
| `Comprehension` | `q12_1_of_var` (and the rule statements `comprehension1`, `comprehension2`); `trap_unit_compr` |

RedCheck counts 2748 PM propositions that use ✱12·1 or ✱12·11 and 1 that uses comprehension, the helper
`q12_1_of_var` (not a numbered PM proposition). Besides the rule itself (`comprehension1`, `comprehension2`, the class's field `Comprehension.compr`
and the constructors `QThm.compr1` and `QThm.compr2`), 4948 declarations that are not PM propositions also use
comprehension: metatheorems about the system and about ✱9's own method,
the trap, the styles of predicativity, the two-valued structures at their own variables
(`PM/Models/OwnVariables.lean`), the exotic terms of `PM/Exotic.lean`, ✱13·101 for functions built from
predicative functions of individuals (`PM/IdentLowest.lean`), the styles without ✱12·1
(`PM/StylesDiffer.lean`), the other forms of reducibility (`PM/Reducibility/`), raising in types (`PM/Types/Raise.lean`), counter-models
to propositions of ✱35, ✱37, ✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 without a premise that PM does not print, one to ✱56·24 without
individuals, the refutation of ✱43·491 as printed, and propositions of ✱12–✱25 and
✱30–✱38, of ✱40–✱81, of ✱73·88 for relations of higher orders, of some propositions asserted for all types, and of
mathematical induction, without ✱12·1 and ✱12·11 (`PM/WithoutRed/`).

These are facts about the proofs in this library. Which of the propositions of ✱12–✱25 are not theorems without ✱12·1
and ✱12·11, and which have another proof, is in [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md). For ✱30–✱38 the same is
asked in [REDUCIBILITY_MAP_RELATIONS.md](REDUCIBILITY_MAP_RELATIONS.md). For ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80 and
✱81 it is asked at the lowest types, on the Introduction's account of "predicative", in
[REDUCIBILITY_MAP_40_TO_81.md](REDUCIBILITY_MAP_40_TO_81.md). From what those of ✱30–✱81 follow that are not theorems is
in [REDUCIBILITY_AT_THE_LOWEST_TYPES.md](REDUCIBILITY_AT_THE_LOWEST_TYPES.md).
[SCHROEDER_BERNSTEIN.md](SCHROEDER_BERNSTEIN.md) treats ✱73·801·81·82·83·84·841·85·87·88 on three readings, and varies
the order of the correlators for ✱73·88. No map in this release classifies propositions after ✱81.

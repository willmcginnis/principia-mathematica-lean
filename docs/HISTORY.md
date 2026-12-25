# Progress over time

[← back to the README](../README.md) · current figures: [PROGRESS.md](PROGRESS.md)

How much of Vol I was formalized at each dated release of the [changelog](../CHANGELOG.md). Every figure
here is measured from git by `scripts/progress.py` and written to
[data/progress_history.json](../data/progress_history.json); none is entered by hand, and
`python3 scripts/progress.py --check` fails if the file differs from what git gives.

## How each point is measured

- **Which releases.** Every heading of CHANGELOG.md that names a date (`## 2026-10-14`, or
  `## 1.0.0 — 2026-11-30` once releases carry a version), as CHANGELOG.md reads at the commit that
  [data/progress.json](../data/progress.json) measures.
- **Which commit, for a release.** A daily snapshot, frozen once stored: the last commit of the
  first-parent line whose CHANGELOG.md has that release as its newest entry and whose commit date is on
  or before the release's date ("newest entry" below), as it was at the update that stored it. Each
  release's commit is stored in data/progress_history.json and kept at every later update. Only the
  current release's point moves: at each update, to the last such commit that descends from the one
  stored, until the next release heading, or an entry
  under "Unreleased", appears; then it is frozen. So a frozen point can be an earlier
  commit of its day than the last one, where commits were made under its heading after the update that
  stored it. The snapshot is of a day, not of the release's own work: work committed on the release's
  day, while the changelog has nothing for the next release, is counted for it, and the date keeps work committed after that day out of it, except that a stored commit is kept
  when its release's heading is later corrected to a date before the commit's. A change committed after the
  release's day counts for the next point even where the changelog lists it under this release, as the
  entry of 2026-11-28 does for changes committed on 2026-11-29 (UTC). Releases older than the first commit
  with a CHANGELOG.md were written into it afterwards and were never its newest entry; for those, the last
  commit of the first-parent line whose commit date is on or before the release's date ("commit date"
  below), stored in the same way. The dates are those of UTC, the time zone git records for every commit
  of this repository (`scripts/progress.py` reads them with `TZ=UTC`, so the rule holds for any commit).
  The rules, as the script records them, and each commit's date are with the table below.
- **What is kept.** A stored commit is kept while it is the commit the history runs through or an
  ancestor of it, by any parent: a branch landed by a merge commit keeps the commits its history stored,
  though they are not on main's first-parent line. If one is not (the history was rewritten),
  `scripts/progress.py` stops and names the release instead of choosing a commit again. A heading
  corrected later (its date, or a version added) keeps its release's commit once the history's
  `"renamed"` table says so; the maintainer writes the table, and `scripts/progress.py` infers no
  correction. A heading stored that CHANGELOG.md no longer has (corrected, deleted, or replaced in its
  place by another release's) stops `scripts/progress.py` until that table says what became of it, its
  heading now or null for a release removed: a release is never given a commit by its place. The table
  cannot give one heading to a different release; [MAINTAINING.md](MAINTAINING.md) says how such a
  correction is made, and lists the known limits of the history record.
- **What is measured there.** The counts of the tables of [PROGRESS.md](PROGRESS.md): numbered assertions
  of Vol I stated, proved, and proved with the proof compared with PM in a ledger, by the rules `scripts/progress.py`
  applies today, read from the Lean files and ledgers committed at that commit, out of the list of PM's numbered items
  (`data/vol1_items.json`) committed at the commit the history runs through, the one
  [data/progress.json](../data/progress.json) measures. So every point counts the same way, and when the counting rules
  change, the whole history is measured again.
- **What cannot be measured.** Where no commit qualifies for a release (the newest included, when its
  heading was first committed after its date), or today's script cannot read a commit's files (a file that
  did not exist yet, or a record of one without a field the script reads), the release is recorded as not
  measurable, with the reason. No figure is estimated for it.
- **Going forward.** A new dated release in CHANGELOG.md makes `progress.py --check` fail until
  `progress.py --update` has been run at a commit that has it ([MAINTAINING.md](MAINTAINING.md)), so the
  history cannot fall behind the changelog.

<!-- generated:chart-history:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="charts/history-dark.svg">
  <img alt="Stacked step chart: Vol I numbered assertions proved, and proofs compared with PM, at each of the 39 dated releases (37 measured). The counts are in the table below." src="charts/history-light.svg" width="880">
</picture>
<!-- generated:chart-history:end -->

<!-- generated:history-table:start -->
| Release | Commit, and its date (UTC) | Commit chosen by | Vol I: stated / proved / proofs compared with PM | Proved by range (✱1–✱5; ✱9–✱14; ✱20–✱56; ✱60–✱97) |
|---|---|---|---|---|
| 16.1.0 (2026-12-26) | `1f23801`, 2026-12-25 | newest entry | 3,094 / 3,090 / 3,040 | 188; 173; 1,364; 1,365 |
| 16.0.0 (2026-12-25) | `cd0063a`, 2026-12-25 | newest entry | 3,094 / 3,090 / 3,040 | 188; 173; 1,364; 1,365 |
| 15.0.0 (2026-12-25) | `e376fbf`, 2026-12-25 | newest entry | 2,218 / 2,214 / 2,164 | 188; 173; 1,364; 489 |
| 14.2.0 (2026-12-25) | `d552ce7`, 2026-12-25 | newest entry | 2,218 / 2,214 / 2,164 | 188; 173; 1,364; 489 |
| 14.1.0 (2026-12-25) | `5ed3c98`, 2026-12-25 | newest entry | 2,218 / 2,214 / 2,164 | 188; 173; 1,364; 489 |
| 14.0.0 (2026-12-25) | `7e2744a`, 2026-12-25 | newest entry | 2,218 / 2,214 / 2,164 | 188; 173; 1,364; 489 |
| 13.0.0 (2026-12-24) | `4faecdb`, 2026-12-24 | newest entry | 2,030 / 2,026 / 1,976 | 188; 173; 1,364; 301 |
| 12.0.0 (2026-12-24) | `303b7df`, 2026-12-24 | newest entry | 1,848 / 1,844 / 1,794 | 188; 173; 1,364; 119 |
| 11.0.0 (2026-12-24) | `076f8e9`, 2026-12-24 | newest entry | 1,729 / 1,725 / 1,675 | 188; 173; 1,364; 0 |
| 10.0.0 (2026-12-23) | `373b3c9`, 2026-12-23 | newest entry | 1,603 / 1,599 / 1,549 | 188; 173; 1,238; 0 |
| 9.0.0 (2026-12-23) | `5ec5e7a`, 2026-12-23 | newest entry | 1,518 / 1,514 / 1,464 | 188; 173; 1,153; 0 |
| 8.3.0 (2026-12-23) | `1344e24`, 2026-12-23 | newest entry | 1,381 / 1,377 / 1,327 | 188; 173; 1,016; 0 |
| 8.2.0 (2026-12-23) | `d0b49ad`, 2026-12-22 | newest entry | 1,381 / 1,377 / 1,327 | 188; 173; 1,016; 0 |
| 8.1.0 (2026-12-22) | `89a7850`, 2026-12-22 | newest entry | 1,229 / 1,225 / 1,175 | 188; 173; 864; 0 |
| 8.0.0 (2026-12-22) | `579d447`, 2026-12-22 | newest entry | 1,229 / 1,225 / 1,175 | 188; 173; 864; 0 |
| 7.0.0 (2026-12-22) | `4bfa1d6`, 2026-12-22 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 6.0.0 (2026-12-22) | `dca6f84`, 2026-12-22 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 5.0.0 (2026-12-22) | `30731ee`, 2026-12-22 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 4.0.0 (2026-12-22) | `873ca91`, 2026-12-22 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 3.0.0 (2026-12-04) | `8d72d53`, 2026-12-04 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2.5.0 (2026-12-04) | `25052b7`, 2026-12-04 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2.4.0 (2026-12-03) | `3e6219e`, 2026-12-03 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2.3.0 (2026-12-03) | `e7777de`, 2026-12-03 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2.2.0 (2026-12-03) | `b4a410b`, 2026-12-03 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2.1.0 (2026-12-03) | `c697290`, 2026-12-03 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2.0.0 (2026-12-03) | `1b523a1`, 2026-12-03 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 1.1.0 (2026-12-02) | `f014cfa`, 2026-12-02 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 1.0.0 (2026-11-30) | `f43a9fe`, 2026-11-30 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-11-28 | `63a1f8a`, 2026-11-28 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-18 | `d8ae7df`, 2026-10-18 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-17 | `9953b68`, 2026-10-17 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-16 | `d9c53bb`, 2026-10-16 | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-15 | `0ec7fd7`, 2026-10-15 | newest entry | 748 / 744 / 683 | 188; 173; 383; 0 |
| 2026-10-14 | `10fb7d0`, 2026-10-14 | newest entry | 748 / 744 / 683 | 188; 173; 383; 0 |
| 2026-10-13 | `672f6ab`, 2026-10-13 | newest entry | 464 / 460 / 399 | 188; 173; 99; 0 |
| 2026-10-12 | `6500a5a`, 2026-10-12 | newest entry | 464 / 460 / 399 | 188; 173; 99; 0 |
| 2026-10-11 | `ac3fcf7`, 2026-10-11 | commit date | 330 / 326 / 228 | 188; 133; 5; 0 |
| 2026-10-08 | `3d20959`, 2026-10-08 | commit date | not measurable: the commit has no file PM/Star10.lean, which the measurement reads | — |
| 2026-10-04 | `7f51c0d`, 2026-10-04 | commit date | not measurable: a record of data/replay2_ledger.json has no field 'fidelity', which the measurement reads | — |

| History through commit | Releases measured |
|---|---|
| `1f23801` | 37 of 39 |

The commit of each release is chosen by one of these rules, as `scripts/progress.py` states them in `data/progress_history.json`:

- **newest entry**: a daily snapshot: the last commit of the first-parent line whose CHANGELOG.md has this release as its newest entry and whose commit date, as git records it, in UTC, is on or before the release's date, so that no work committed after the release's day is counted for it when it is chosen. It is chosen when the release is first measured, then stored in data/progress_history.json and kept, also if the release's heading is later corrected to a date before that commit's; only the newest release's commit moves, at each update, to the last such commit that descends from it, until a newer release heading, or an entry under "Unreleased", appears. If no commit qualifies, the release is not measurable.
- **commit date**: for a release older than the first commit with a CHANGELOG.md, which no commit has as its newest entry: the last commit of the first-parent line whose commit date, as git records it, in UTC, is on or before the release's date, stored and kept in the same way.

<sub>Generated from `data/progress_history.json` by `scripts/render.py`.</sub>
<!-- generated:history-table:end -->

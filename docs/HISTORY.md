# Progress over time

[← back to the README](../README.md) · current figures: [PROGRESS.md](PROGRESS.md)

How much of Vol I was formalized at each dated release of the [changelog](../CHANGELOG.md). Every figure
here is measured from git by `scripts/progress.py` and written to
[data/progress_history.json](../data/progress_history.json); none is entered by hand, and
`python3 scripts/progress.py --check` fails if the file differs from what git gives.

## How each point is measured

- **Which releases.** Every heading of CHANGELOG.md that names a date (`## 2026-10-14`, or
  `## 1.0.0 — 2026-11-29` once releases carry a version), as CHANGELOG.md reads at the commit that
  [data/progress.json](../data/progress.json) measures.
- **Which commit, for a release.** The last commit of the first-parent line whose CHANGELOG.md has that
  release as its newest entry ("newest entry" below). Releases older than the first commit with a
  CHANGELOG.md were written into it afterwards and were never its newest entry; for those, the last
  commit of the first-parent line whose commit date, as git records it, is on or before the release's
  date ("commit date" below). The dates are those of UTC, the time zone git records for every commit of
  this repository (`scripts/progress.py` reads them with `TZ=UTC`, so the rule holds for any commit).
- **What is measured there.** The counts of the tables of [PROGRESS.md](PROGRESS.md): numbered assertions
  of Vol I stated, proved, and proved along PM's lines, by the rules `scripts/progress.py` applies today,
  read from the Lean files and ledgers committed at that commit, out of today's list of PM's numbered
  items (`data/vol1_items.json`). So every point counts the same way, and when the counting rules change,
  the whole history is measured again.
- **What cannot be measured.** Where today's script cannot read a commit's files (an older layout, or a
  file that did not exist yet), the release is recorded as not measurable, with the reason. No figure is
  estimated for it.
- **Going forward.** A new dated release in CHANGELOG.md makes `progress.py --check` fail until
  `progress.py --update` has been run at a commit that has it ([MAINTAINING.md](MAINTAINING.md)), so the
  history cannot fall behind the changelog.

<!-- generated:chart-history:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="charts/history-dark.svg">
  <img alt="Stacked step chart: Vol I numbered assertions proved, and proved along PM&#x27;s lines, at each of the 12 dated releases (10 measured). The counts are in the table below." src="charts/history-light.svg" width="880">
</picture>
<!-- generated:chart-history:end -->

<!-- generated:history-table:start -->
| Release | Commit | Commit chosen by | Vol I: stated / proved / along PM's lines | Proved by range (✱1–✱5; ✱9–✱14; ✱20–✱56; ✱60–✱97) |
|---|---|---|---|---|
| 1.0.0 (2026-11-29) | `388dd46` | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-11-28 | `e17bcd9` | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-18 | `d8ae7df` | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-17 | `7b0f0ff` | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-16 | `585323d` | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-15 | `5595a67` | newest entry | 748 / 744 / 694 | 188; 173; 383; 0 |
| 2026-10-14 | `1ea48ab` | newest entry | 748 / 744 / 683 | 188; 173; 383; 0 |
| 2026-10-13 | `04b48b4` | newest entry | 608 / 604 / 543 | 188; 173; 243; 0 |
| 2026-10-12 | `b00156d` | newest entry | 464 / 460 / 399 | 188; 173; 99; 0 |
| 2026-10-11 | `ac3fcf7` | commit date | 330 / 326 / 228 | 188; 133; 5; 0 |
| 2026-10-08 | `3d20959` | commit date | not measurable: the commit has no file PM/Star10.lean, which the measurement reads | — |
| 2026-10-04 | `7f51c0d` | commit date | not measurable: a record in the commit's files has no field 'fidelity', which the measurement reads | — |

10 of the 12 releases measured; the history runs through commit `388dd46`.

<sub>Generated from `data/progress_history.json` by `scripts/render.py`.</sub>
<!-- generated:history-table:end -->

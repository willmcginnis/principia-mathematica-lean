# Maintaining this record

[← back to the README](../README.md)

Notes for whoever updates the repository's pages. They say which files an update touches, so that the
README stays a front page and the pages under `docs/` carry the figures.

## A routine update

A routine update is new work in the Lean files or the ledgers, new results, new rows, a corrected wording:
anything that changes a figure without meeting a milestone. It touches:

- the Lean files, ledgers and data it is about, and the pages under `docs/` whose subject changed (and
  their counts, which the tests in `tests/` compare with the files);
- the list of statements, `data/statements.tsv`, by `lake build && python3 scripts/statement_list.py`, committed with
  the work if it changed; a theorem or definition that changed, or left the list, since the last release is
  also named in CHANGELOG.md ([VERIFICATION.md](VERIFICATION.md#the-list-of-statements) says how);
- the generated files, by running, after committing the work (so that the measurement names a commit),

  ```
  python3 scripts/progress.py --update   # data/progress.json, data/progress_history.json, docs/PROGRESS.md's tables
  python3 scripts/roadmap_chart.py       # docs/roadmap/, docs/ROADMAP.md and the README's roadmap region
  python3 scripts/render.py              # docs/charts/ and the regions that show them
  ```

  in that order (the roadmap's notes cite counts from docs/PROGRESS.md, and the charts are drawn from
  the record), and committing the result;
- [CHANGELOG.md](../CHANGELOG.md), and the version and date in [CITATION.cff](../CITATION.cff) when it
  starts a new release.

Documents state the current rule or fact: when, by whom and why it changed goes in the commit message;
CHANGELOG.md says what changed. No date stands in a heading or in running text outside CHANGELOG.md,
docs/HISTORY.md, docs/EXPORT_LOG.md, the decisions log (docs/TYPES_DESIGN.md §5) and docs/VERSIONING.md,
whose regime is an open question: a measurement identifies the code, version or conditions it covers, and
any date needed to scope it goes in a table cell. The same rule applies to prose generated from data/. The
frozen `tracked_elsewhere` copy retains its recorded wording. A date that identifies a source (a source's own
release or version date) may stay in the text, marked `<!-- source-date -->` on its line, one such date to a
line. A page or section that moves is moved outright, with the links to it changed in the same commit and
nothing left behind where it was. `tests/test_doc_hygiene.py` checks the dates.

It does **not** touch `README.md`, unless the count of proved assertions of Volume I in its opening changes.
Check before committing: `git diff --stat` should not list it, and `python3 scripts/progress.py --check`,
`python3 scripts/render.py --check` and `python3 scripts/roadmap_chart.py --check` must pass (all three are
steps of `tests/run_all.sh`, and the last is also run by `tests/test_roadmap.py`). `render.py --check` fails if
a region of README.md that it writes (the sentence on ✱9 by its own method, the chart and its alternative text,
the milestones, the companions) differs from what it renders from the data, and `tests/test_progress_record.py`
fails if the README's paragraph on where the figures are differs from the wording it pins, or if the count in
the README's opening is not the record's. The README's other hand-written text is not checked for figures.

**A new dated release in CHANGELOG.md** makes `progress.py --check` fail until `progress.py --update` has
been run at a commit that contains it, so the history ([docs/HISTORY.md](HISTORY.md)) cannot fall behind
the changelog; so does a release heading removed, reordered or corrected (its date or version) after that
commit, and a heading that names a date or a version but is not of the form `## YYYY-MM-DD` or
`## X.Y.Z — YYYY-MM-DD` (with an em dash), which would otherwise not be read as a release. A heading may be
indented by up to three spaces, as a Markdown heading may, and is read the same. Write the release's
heading, commit, run the three commands above, and commit again. The figures are always those of the commit
[data/progress.json](../data/progress.json) names, which must be HEAD or an ancestor of it: after a squash or
a rebase that drops that commit, run the commands again (and see below for a commit of the history that it
drops).

A release's point in the history is a daily snapshot, frozen once stored: the last commit of the
first-parent line whose CHANGELOG.md has the release as its newest entry and whose commit date (UTC) is on or
before the release's date. `progress.py --update` stores each release's commit in
data/progress_history.json and keeps it; only the newest release's commit moves, at each update, to the
last such commit that descends from it, until a newer release heading appears. Work committed after the
release's day counts for the next release, even if the changelog lists it under this one (except in a
stored commit that is kept when its release's heading is later corrected to an earlier date), and work
committed on its day while its heading is the newest counts for it, so date a release's heading on the UTC
day of its last commit and write the next heading before committing the next release's work; a release
whose every commit under its heading is dated later is recorded as not measurable. Releases older than the
first commit with a CHANGELOG.md are measured at the last commit dated on or before their date.
docs/HISTORY.md states these rules with its table.

`--update` reads the stored commits, and the `"renamed"` table below, from data/progress_history.json as
committed at the commit it measures, like the item lists, and `--check` reads them from the same commit; so
commit a change to them with the work, before running `--update`, which stops rather than overwrite an
entry of the table that is not committed. A stored commit is kept while it is the commit measured or an
ancestor of it, by any parent. If one is not, `--update` stops and names the release (and `--check`
fails): a squash or a rebase dropped it. If that was meant, set the release's `"commit"` to `null` in
data/progress_history.json, commit, and run the three commands again; the release's commit is then chosen
from git again, by the rules above. That is not enough in every case: see the known limits below.

A heading corrected later (its date, or a version added) keeps its release's commit once the history's
`"renamed"` table says so, as `"old heading": "heading now"` (each without its `## `); `progress.py` infers
no correction from the headings' places. A heading the history stores that CHANGELOG.md no longer has
(corrected, deleted, or replaced in its place by another release's) stops `--update` and fails `--check`
until that table says what became of it: its heading now, or `null` if the release was removed. Write the
entries, commit them with the work, and run the three commands. A heading added for a release the history
does not have is measured from git, as a new release is.

The table maps headings to headings, so it cannot give one heading to a different release in the same
correction: correcting `## 2026-01-03` and `## 2026-01-02` to `## 2026-01-04` and `## 2026-01-03` at once
stops `--update`. Make the two corrections in two separate commits, each with its entry, `--update` and
record commit: first the one whose new heading no release has (`"2026-01-03": "2026-01-04"`), then the
other (`"2026-01-02": "2026-01-03"`), removing the first entry, whose old heading is now the other release's.
Each release then keeps its commit, with the known limit (d) below.

`progress.py --check` also fails if a file the record is measured from (the Lean files, the ledgers,
`AxiomCheck.lean`, `tests/expected_axiom_users.txt`, `docs/STAR9_READINGS.md`, `data/vol1_items.json`,
`data/vol2_labels.json`: `INPUTS` in `scripts/progress.py`) changed between that commit and HEAD, and if a
release that a committed version of the history (on any branch merged into HEAD) measured is no longer
measured, under its heading or the one the `"renamed"` table takes it to, or is no longer in the history and
the table does not say what became of it.
The item lists `data/vol1_items.json` and `data/vol2_labels.json` are read from the commit measured, like
the Lean files, so commit a correction to them before running `--update`.

**Every update is two commits: the work, then the record.** The record names the commit it measures, and a
commit cannot contain its own hash, so the record can never name the commit that contains it. The work
commit holds the Lean files, ledgers, pages and changelog; the record commit holds only what the three
commands write, and names the work commit. The same holds when publishing a squashed history: squash the
work into one commit, then run the three commands and commit their output as a second, so that the
published branch ends with the work and its record, the record naming the work (a squash that drops a
commit the history stores stops `--update`: see limit (c) below before making one).

The first record commit of a release also fixes its statements: from then on `scripts/statement_list.py --check`
compares with the list at that commit. So run `lake build && python3 scripts/statement_list.py --check` before
recording. If the list was out of date, or to correct a statement of a release that is recorded but not pushed, drop the
record commit, commit the corrected work with its list, and record again; a second record commit on top does not help.
If a release was pushed with a list that was out of date, compare the two lists by hand and make a new release, recorded
with the right one: the check does not see a change to a theorem that the earlier list lacks. A new release does not
help if the pushed list is missing or cannot be read (two lines for one name, say): the check goes on stopping there
until the script is changed to pass over that release.

A branch lands on main only by fast-forward or by a merge commit, never by GitHub's "Squash and merge"
or "Rebase and merge": those rewrite or drop the work commit the record names, so that it is no longer an
ancestor of HEAD, and `progress.py --check` then fails on main (as `--update` does on the commits of the
history they drop). Either way of landing keeps every release's measurement, the newest included: each
commit the branch's history stored is still an ancestor of HEAD, through the merge commit's second parent
for a merge, so it is kept even when the merge is dated after the newest release's day and no commit of
main's first-parent line qualifies for it. After a fast-forward, the newest release's commit may still
move to a later commit of its day on the branch. `tests/test_progress_record.py` checks both in a scratch
repository (`test_landing_keeps_a_stored_commit`).

A work commit that changes a file the record is measured from fails `progress.py --check`, and one that
changes what a script writes fails that script's `--check` (`progress.py`, `roadmap_chart.py` or
`render.py`), by design; when bisecting, skip those commits or test with `lake build`.

### Known limits of the history record

- **(a)** For a release other than the newest, a stored commit edited by hand to another commit that also
  qualifies for the same release (one of the same day, under the same heading) is not detected. The stored
  commits of those releases are trusted once written; review of each change to data/progress_history.json is
  the guard. (If a later qualifying commit on the first-parent line descends from the newest release's stored
  commit, `progress.py --update` advances to the last such commit; the independent check in
  `tests/test_progress_record.py` reports an error if the stored commit could still advance by this rule.)
- **(b)** A correction of a release's date, made in a commit dated on a later UTC day than the new date, can
  leave `progress.py` and the independent check in `tests/test_progress_record.py` disagreeing about that
  release's commit. Make a date correction on or before the corrected date's UTC day, or expect to adjust
  the stored row by hand.
- **(c)** After a squash that drops a stored commit, setting it to `null` is not enough when a committed
  version of the history that HEAD reaches says the release was measured and no commit of the new line
  qualifies for it: `--check` then reports that measurement lost, at every later update. Restore the
  original ancestry instead, and land by a merge commit or a fast-forward.
- **(d)** After one release gives its heading to another by the two corrections above, the independent check
  in `tests/test_progress_record.py` fails if the stored commit for the release that gave up the heading was
  made under that heading: the check now reads the heading as belonging to the other release.
  `test_a_heading_given_to_another_release_takes_two_commits` shows this for an older release whose stored
  commit still bears the reused heading. For the newest release, the heading reuse causes no such failure if
  `--update` has advanced its stored commit to one made under the corrected heading; that requires a
  qualifying first-parent commit under the corrected heading that descends from the stored commit and is dated
  on or before the corrected release date in UTC. No way is supported yet of recording the failing case so
  that the independent check passes.

## A major milestone

The README changes only at a major milestone:

- **a milestone of the roadmap is met, set, renamed or redescribed** (`data/roadmap.json`). The
  README's generated block shows how many milestones are met and which are not yet, with their short
  descriptions; it changes exactly when one of those shown fields changes, and `render.py --check` fails
  until it is re-rendered, which is the signal. A task changing status, or a milestone moving from *not
  started* to *in progress*, leaves the README as it is;
- **a change to what the proofs establish or to their limits**: the README's section of that name,
  including the number of declarations that use an axiom (`tests/test_axiom_users.py` compares it with
  `tests/expected_axiom_users.txt`), and the foundations described under *What this is*;
- **a change to the chapter coverage summarized in the README** (its opening and *What is formalized*), as when a chapter is
  added, with the count of proved
  assertions in its opening;
- **a claim withdrawn** from the README's text (a major version, below).

Edit the README's hand-written text at the same time only where the milestone makes it untrue: update it when
its account of chapter coverage or of the limits of the proofs changes. Routine changes to counts belong on the
progress page.

The charts are files of their own, so a chart the README shows changes at every update without
`README.md` itself changing. The alternative text the README gives a chart carries no routine figure;
the milestones one carries only the number met.

## Versions

[CHANGELOG.md](../CHANGELOG.md) states the rule for the version of the record. The newest version and its
date are copied into [CITATION.cff](../CITATION.cff), and `tests/test_record_version.py` checks the copy.
The export names have their own versions ([VERSIONING.md](VERSIONING.md)).

## Which page takes what

What each page under `docs/` takes, and how often it changes, is in [docs/README.md](README.md).
[README.md](../README.md) takes what the project is, which chapters are formalized, how far it is in one chart, the milestones,
what the proofs establish and how to build, and changes at a major milestone; [CHANGELOG.md](../CHANGELOG.md)
takes what changed, release by release.

# Documentation

| Page | What it covers | Changes |
|---|---|---|
| [PRINCIPLES.md](PRINCIPLES.md) | the project's standing design principles | rarely |
| [ROADMAP.md](ROADMAP.md) | the plan: three groups of tasks (a fourth, checking underneath, is planned on another repository's board, linked from the page), each with its status, size, dependencies, the prior work found for it or a note that it has not yet been searched, and the reason for its place in the order; the statements about incompleteness and consistency, with their hypotheses; scope. Its tables and the charts in [roadmap/](roadmap/) are generated from [data/roadmap.json](../data/roadmap.json) | when the plan or a task's status changes |
| [PM_CLAIMS.md](PM_CLAIMS.md) | PM's claims about its own system (Introduction, ✱1–✱21), each with its page and its status: checked in Lean, partly checked, assumed, in progress, not attempted, or shown not to hold as stated | when a claim is checked or added |
| [PROGRESS.md](PROGRESS.md) | coverage by volume, range, part and chapter; what the standing checks cover; milestones; the units counted (generated tables and charts) | at every routine update |
| [HISTORY.md](HISTORY.md) | the figures of PROGRESS.md at each dated release of the changelog, measured from git, and how each point is measured (generated) | at every record update (the commit the history runs through; the newest release's row while commits dated on its day are added) and a row at each new release |
| [MAINTAINING.md](MAINTAINING.md) | what a routine update touches (not the README), what counts as a major milestone, the record's versions | rarely |
| [FIDELITY.md](FIDELITY.md) | how closely the proofs follow PM: labels, glue, the three counts, findings in the text | when a ledgered chapter is added or a count changes |
| [VERIFICATION.md](VERIFICATION.md) | the check files and their expected output; Lean's axioms; which theorem uses which rule | when a check or its expected output changes |
| [PM_MM.md](PM_MM.md) | `metamath/pm.mm`, ✱1–✱5 in Metamath, exported from the Lean derivations, and `metamath/pm-unfolded.mm`, the same theorems with every definition unfolded: what the verifiers show, how PM is rendered, what is assumed about the definitions, how a proof is exported, what is trusted, how it is checked | when the export or its checks change |
| [PM_MM_INDEX.md](PM_MM_INDEX.md) | the index of the export: each database's sha256 and assumed statements, the statements from PM's text and those not from it, each theorem with its PM number where it has one, Lean declaration, axioms, scaffolding and definitional steps, and what is not exported (generated) | at each export (generated) |
| [KERNEL_CENSUS.md](KERNEL_CENSUS.md) | what of Lean's kernel the repository relies on, per feature, with how each figure is measured and what it implies for a restricted checker | when the census is run again |
| [STATEMENT_MUTATION.md](STATEMENT_MUTATION.md) | unused hypotheses, and one-change mutants of each statement against its proof term and proof script; results, survivors by category, the two tiers and where each runs | when the mutation runs are repeated |
| [SEMANTICS.md](SEMANTICS.md) | what soundness and consistency show and do not show; what is not formalized | rarely |
| [ARCHITECTURE.md](ARCHITECTURE.md) | the files, chapter by chapter | when files are added or moved |
| [FORMALIZATION_COMPARISON.md](FORMALIZATION_COMPARISON.md) | a survey of the formalizations of PM, each measured row with its own date (CC0) | when a row is measured again or a statement on the page is corrected |
| [STAR9_DESIGN.md](STAR9_DESIGN.md) | design note for ✱9–✱11: ✱10's alternative method | rarely |
| [REPAIRS.md](REPAIRS.md) | the register of repairs: where the working formalization reads PM other than as printed, what PM printed, why, what depends on it, and the evidence (Russell's ✱8·13 of the second edition carried over to ✱9, the working repair; the left side's quantifier first; our formalization of Landini's ✱9+, a published variant; our alternative convention, a cross-check; the prenex Switch) | when a repair is registered or its evidence changes |
| [STAR9_READINGS.md](STAR9_READINGS.md) | ✱9 under its four readings (A as printed; C as printed + ✱8·13, the working reading; L, our formalization of Landini's ✱9+, a cross-check; B, the cross-check): what each derives, and where C uses ✱8·13 and L uses Switch (generated) | when the ✱9 proofs change (generated) |
| [STAR9_FOUNDATION.md](STAR9_FOUNDATION.md) | ✱9 by its own method (`PM/Found9/`), its agreement with ✱10 given a variable of every type, p. 142 for one and for any number of apparent variables, the system in which every bound variable occurs, open questions | when ✱9's method or its results change |
| [CLASSES_OF_CLASSES.md](CLASSES_OF_CLASSES.md) | design note for classes of classes and classes of relations (✱20·03–✱20·081, ✱21·03–✱21·083) | rarely |
| [NAMING.md](NAMING.md) | export names for formalization platforms: the rule `PM.star<N>_<M>[_<pmname>][_df\|_rule][_reading_<word>][_v<N>]`, the slots for definitions and rules, the reading words, Lean and Mathlib counterparts as metadata and the criterion for them, the checks | when the naming rule changes |
| [VERSIONING.md](VERSIONING.md) | how exported names, statements and proofs change: permanent names locked to their statements, `_vN` for a new statement, frozen reading meanings, deprecations kept forever, SemVer releases with a Merkle root, worked examples | when the versioning rule changes |
| [EXPORT_LOG.md](EXPORT_LOG.md) | the dated public log of exports and export-tooling fixes | at each export |
| [TYPES_DESIGN.md](TYPES_DESIGN.md) | design note for ✱12 onward: ramified types, decisions with their pages, acceptance tests, decisions log and open questions | when a design decision is taken |

Elsewhere: [data/README.md](../data/README.md) (ledgers and parsed text), [scripts/README.md](../scripts/README.md)
(regeneration), [tests/README.md](../tests/README.md) (regression tests), [CONTRIBUTING.md](../CONTRIBUTING.md), [CHANGELOG.md](../CHANGELOG.md).

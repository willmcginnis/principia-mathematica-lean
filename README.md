# Principia Mathematica in Lean 4

Whitehead & Russell's *Principia Mathematica* (first edition, 1910),
formalized in Lean 4 as a deep embedding.

Companion repository: the
[**Principia Mathematica text audit**](https://github.com/willmcginnis/principia-mathematica-text-audit),
which checks the digital texts of PM against scans of the printed books.

## What this is

PM's formulas are a data type inside Lean, and PM's primitive propositions are the rules
of an embedded proof system. Every PM theorem here is derived from those rules alone:
✱1·1–✱1·6, the primitive propositions of ✱10's alternative method, and from ✱12 on
the axiom of reducibility (✱12·1, ✱12·11); ✱9 by its own method, below, uses ✱9's primitive
propositions, and in two of its readings a registered rule that ✱9 does not have. Lean's own logic
checks the derivations; it is not used to prove PM's theorems directly.

PM gives two ways of founding the theory of apparent variables, ✱9's and ✱10's (p. 144).
The repository is built on ✱10's. Beside it, `PM/Found9/` builds ✱9's own method from
✱9's primitive propositions and proves ✱9·2–✱9·521 along PM's lines: its Dem. lines for the 12
of the 28 it demonstrates in full, our reconstructions of its hints for the other 16. ✱9's
definitions of disjunction, as printed, do not support one step of PM's proof of ✱9·31, which cites
only definitions; Landini found this flaw and published a repair (*History and Philosophy of Logic* 21,
2000). Our repair carries over to ✱9 Russell's rule ✱8·13 of the second edition (1925, Vol. I,
Appendix A, p. 636, page image), which Russell printed for the new ✱8 that replaces ✱9: "If all
occurrences of x are separated from all occurrences of y by a certain stroke, we can change the order
of x and y in the prefix ... and vice versa." The carry-over is ours (R1). So ✱9 is formalized
under four readings, each registered as a repair or kept as printed ([docs/REPAIRS.md](docs/REPAIRS.md)):
- A, as printed, kept and marked: 27 of the 28 numbered propositions, ✱9·31 open. ✱9 prints no
  definition for two quantifiers of the same kind, which ✱9·3 and ✱9·31 need; A takes the left
  side's first (R2), the order of PM's own last lines of ✱9·3 and ✱9·31 and of ✱8's rule. With
  Landini's ✱9·yy and ✱9·zz instead, the same 27 propositions are derived, without Switch;
- C, as printed + ✱8·13 (working, default): the printed definitions and Russell's ✱8·13 carried
  over to ✱9: all 28. ✱8·13 takes one step of PM's proofs, the step of ✱9·31;
- L, Landini's ✱9+ (a published variant, cross-check): the printed definitions with two for
  quantifiers of the same kind (✱9·yy, from PM's Introduction, 1910 p. 49, second edition p. 47;
  and ✱9·zz) and his rule Switch: all 28;
- B, an alternative convention of our own (cross-check): all 28. It is kept to show that the
  ambiguity at ✱9·31 is real, not as precedent.

Across the readings, 8 of the 28 ledger rows record a proposition that the proof uses and PM does
not cite there; under A, C and L it is 7 of the 28, under B 8 (counts of the proof terms'
dependencies; the split by reading is assigned in the generator, `EXTRA_READINGS` in
scripts/star9_readings.py, from the proof's branch structure, and Checks/LedgerCheck.lean checks the
rows' constants pooled across the readings, not the split: ✱9·3's ✱2·08 comes in only through B's
branch of `allImp`, by a general helper whose case for ✱9·3 is ∃-introduction alone).
Of the 48 lines of the proofs that cite a definition,
counted by the kind of proof (27 in PM's printed demonstrations, 20 in our reconstructions of hints,
1 in our proof of ✱10·01), the definitional part checks under every reading's definitions on 47, on
4 of them after the inference ✱9·1 or ✱9·13 cited on the same line and on 1 (✱9·25) as the instance
of ✱9·23 that it cites. Under the definitions as printed the remaining one, ✱9·31 from line (3) to
line (4), one of PM's printed lines, is not a definitional rewrite: the second of the two
misapplications of ✱9·03 that Landini identified, his 4→5, which ✱8·13 takes in C
([docs/STAR9_READINGS.md](docs/STAR9_READINGS.md)).

The theorem `star9_iff_star10` states that ✱9's method and ✱10's agree. Every ✱9 theorem is a ✱10
theorem, given a variable of every type. The converse holds given ✱1·2–✱1·6 for every ✱9
proposition, which is PM's claim on p. 142 and is not proved. For one apparent variable per letter,
the method of PM's ✱9·3–✱9·52 proves 50, 65, 63 and 67 of the 70 cases under A, C, L and B, 15 of C's
with ✱8·13 ([docs/STAR9_READINGS.md](docs/STAR9_READINGS.md)). In a structure with no individuals, ✱9's method
asserts an instance of ✱9·1 that is false there; ✱10's is sound in every structure. Details:
[docs/STAR9_FOUNDATION.md](docs/STAR9_FOUNDATION.md).

The proofs aim to follow PM's own: one Lean line per line of PM's *Dem.*, or, where PM gives
only a bracketed hint, a proof built from the hint; the exceptions are named in the docstrings
and ledgers (by ✱9's method, ✱9·3's Lean proof takes its line (4) from line (2), with no step for
line (3)). Ledgers record, for each proposition proved in ✱2–✱5, in ✱9 by its own method (with the four
✱10 results it proves) and in the formalized chapters from ✱11 through ✱25 (✱11–✱14, ✱20–✱25), anything
a proof needs that PM does not cite. ✱1, whose numbered items are primitive propositions and a
definition, has no ledger rows; ✱9–✱10 by ✱10's method have no ledger, and their docstrings name the
steps PM leaves tacit ([docs/FIDELITY.md](docs/FIDELITY.md)). Where a registered repair adds a rule
(✱8·13 carried over in reading C, Landini's Switch in L; [docs/REPAIRS.md](docs/REPAIRS.md)), the
proofs that use it are derived from PM's primitive propositions and that rule.

The types are PM's 1910 ramified types, with functions of one and two arguments.

The project's design principles are in [docs/PRINCIPLES.md](docs/PRINCIPLES.md). One of them:
where PM asserts something about its own system (that two methods are equivalent, that proofs
carry over "by merely repeating previous proofs"), the assertion is checked in Lean, not adopted;
[docs/PM_CLAIMS.md](docs/PM_CLAIMS.md) lists these claims and their status. One does not hold as stated: PM's
two definitions of "predicative" (p. 56 and p. 172) disagree on some functions PM writes, though with the
axiom of reducibility they derive the same theorems (row B4). What comes next is in the [roadmap](#roadmap) below and in [docs/ROADMAP.md](docs/ROADMAP.md).

## Status at a glance (2026-10-14, commit `07f82e0`)

| Part of Vol I | Chapters | Numbered assertions proved |
|---|---|---|
| Propositional logic | ✱1–✱5 | 188 of 188 |
| Apparent variables | ✱9, ✱10, ✱11 | 4 of 28 (✱9 in part); 46 of 48; 51 of 51 |
| Types and reducibility | ✱12 | no assertions: ✱12·1, ✱12·11 are rules |
| Identity, descriptions | ✱13, ✱14 | 25 of 25; 47 of 47 (✱14·3 as a schema) |
| Classes, relations | ✱20, ✱21 | 53 of 55; 46 of 48 |
| Calculus of classes, of relations | ✱22, ✱23 | 72 of 72; 72 of 72 |
| Universal class, null-class, existence of classes | ✱24 | 70 of 70 |
| Universal relation, null relation, existence of relations | ✱25 | 70 of 70 |
| **Vol I** | ✱1–✱97 | **744 of 3,231 (23.0%)** |

Vols II and III are not started.
Per-chapter tables, milestones and the units counted: [docs/PROGRESS.md](docs/PROGRESS.md).
The two ✱10 assertions not counted (✱10·1, ✱10·12) are primitive rules here.
✱9 is counted by ✱10's method; ✱9 by its own method (`PM/Found9/`) is not counted.

Not yet done:

- ✱14·3 as printed: it needs a type of propositions, so it is proved as a schema,
  one theorem per instance;
- apparent classes of classes and their identity, needed from ✱40 on
  ([docs/CLASSES_OF_CLASSES.md](docs/CLASSES_OF_CLASSES.md));
- ✱30 onward; functions of three or more arguments; the 1925 second edition.

## What the proofs establish

- No `sorry`, no `native_decide`, no added axioms.
- Every PM theorem, and the ✱1–✱5 completeness theorem, reports
  "does not depend on any axioms" under `#print axioms`.
- An exhaustive check finds 40 declarations that use Lean's standard axioms.
  None is a PM derivation: they are compiler-generated lemmas (14 of them
  for the syntax of ✱9's method), three propositional metatheorems, the
  check theorem that pins one of them, and a general classical model.
  Details: [docs/VERIFICATION.md](docs/VERIFICATION.md).

The limits matter as much
([docs/SEMANTICS.md](docs/SEMANTICS.md)):

- **No adequacy theorem.** The formula type also contains terms that match
  no finite PM formula. Soundness covers them, but no theorem shows that
  the embedding matches PM's formulas and derivations exactly.
- **Consistency is stated at a model's variables.** At some degenerate
  variable families every formula is derivable (`PM/Trap.lean`).
- **The models forget orders.** The order discipline is checked only
  syntactically, so it is not proved that comprehension without ✱12·1 is weaker.

## Roadmap

<!-- generated:roadmap:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/roadmap/overview-dark.svg">
  <img alt="Roadmap overview: four groups of work (PM itself; Checking underneath; Comparing across; Results about PM) and six milestones (Vol I checked; Vol II checked; Vol III checked; First edition audited; Lean's kernel fragment verified; The derivations' fragment of Lean grounded in ZF)" src="docs/roadmap/overview-light.svg">
</picture>

The work is split into four groups that run side by side. Each group is split into subgroups, and each subgroup into chapter-sized or stage-sized tasks. Every task starts with a search for prior work. The full plan, with every task and its status, the reason each task waits (a dependency or a choice), the prior work found for it and the tasks that moved, is in [docs/ROADMAP.md](docs/ROADMAP.md), with the [dependency view](docs/ROADMAP.md#dependency-view).
<!-- generated:roadmap:end -->

## Build and check

Install the Lean toolchain named in `lean-toolchain` with
[elan](https://github.com/leanprover/elan). The proofs need nothing else. `tests/run_all.sh` also runs the external
checkers, which need git, network access on their first run and Rust's `cargo`; `SKIP_EXTERNAL=1` leaves them
out, as CI does.

```
lake build                      # builds and checks every file
lake env lean AxiomCheck.lean   # 1715 of 1722 theorems and models use no axioms
lake env lean AllAxioms.lean    # every declaration; lists the 40 that use one
lake env lean RedCheck.lean     # which rules each theorem uses, vs its signature
lake env lean StyleCheck.lean   # every PM proposition, every style and system
python3 data/fidelity_counts.py # fidelity counts from the ledgers
tests/run_all.sh                # the standing checks and the regression tests (not census.py --check or mutate.py --full)
```

The expected output of each check is in [docs/VERIFICATION.md](docs/VERIFICATION.md).

## Where things are

| Path | Contents |
|---|---|
| `PM.lean`, `PM/Vol1.lean` | entry points |
| `PM/Basic.lean`, `PM/Replay*.lean` | ✱1–✱5 |
| `PM/Quant.lean`, `PM/Star10.lean`, `PM/Star11.lean` | ✱9–✱11 |
| `PM/Found9/` | ✱9 by its own method, and its agreement with ✱10 |
| `PM/Star12.lean` … `PM/Star25.lean`, `PM/Rules/`, `PM/Pred/` | ✱12–✱25, rules, styles of predicativity |
| `PM/Models/` | the models: soundness, consistency, counter-models |
| `*.lean` at the root, `Checks/` | the checks |
| `tests/` | regression tests and `run_all.sh` ([tests/README.md](tests/README.md)) |
| `data/` | fidelity ledgers, the parsed Vol I text ([data/README.md](data/README.md)) |
| `scripts/` | statement parser, generators, progress counter ([scripts/README.md](scripts/README.md)) |
| `docs/` | documentation ([index](docs/README.md)) |

A file-by-file guide is in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md),
and the design notes are
[docs/STAR9_DESIGN.md](docs/STAR9_DESIGN.md) and [docs/TYPES_DESIGN.md](docs/TYPES_DESIGN.md).

## Fidelity in brief

Each ledgered proof is labelled `pm-lines` (only PM's citations and the steps
PM leaves tacit) or `pm-lines+extra` (at least one more proposition, listed
with the reason). Of the 188 ✱2–✱5 proofs, 140 are `pm-lines` (or `FAITHFUL`) and 48 are `pm-lines+extra`
(or `REPAIRED`); PM gives a proof to follow for every one. Structural steps PM leaves unstated ("glue")
can be counted either way, so three counts are given for ✱11, ✱13, ✱14 and ✱20–✱25.
See [docs/FIDELITY.md](docs/FIDELITY.md).

Following PM line by line also found things in the text, among them a
transcription slip in ✱1·4 (the transcribed form is not a theorem) and a
dropped citation in ✱4·42, both confirmed against the print by the text audit.

Other formalizations of PM, measured on the same scale:
[docs/FORMALIZATION_COMPARISON.md](docs/FORMALIZATION_COMPARISON.md).

## Credits

- **Project Gutenberg**, whose eBook #78050 (Vol I) gives the page references
  and the statements from ✱12 on (earlier ones were also read against scans
  of the 1910 print). Its volunteers, and the **Distributed Proofreaders**
  volunteers who transcribed the volumes, made a very hard text usable.
- The [text audit](https://github.com/willmcginnis/principia-mathematica-text-audit)
  (same author), which checks that text against scans of the 1910 print.
- The other formalizations of PM, credited in
  [the comparison](docs/FORMALIZATION_COMPARISON.md); in particular Luc Pommeret's
  Lean edition, Landon D. C. Elkind's work, and Metamath's `pm*` theorems.

## Citation

See [CITATION.cff](CITATION.cff) (GitHub's "Cite this repository").
Cite this repository for the formalization, with the commit you used,
and the book for PM itself.

## License

Code, ledgers and documentation are licensed under either of

- the Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE)), or
- the MIT License ([LICENSE-MIT](LICENSE-MIT)),

at your option (SPDX: `MIT OR Apache-2.0`), with one exception:
[docs/FORMALIZATION_COMPARISON.md](docs/FORMALIZATION_COMPARISON.md) is dedicated to the public domain
under CC0 1.0 ([LICENSE-CC0](LICENSE-CC0)). LICENSE-CC0 covers that file only.
The files in `data/` derived from Project Gutenberg's ebooks reproduce
public-domain text; see [data/README.md](data/README.md).
*Principia Mathematica* (1910–1913) is in the public domain in the USA; terms in other countries may differ.
Copies of this work on formalization platforms are under the terms of those platforms; Prove2Me's public
contributions are Apache-2.0, the Apache side of the choice above.
Contributions: [CONTRIBUTING.md](CONTRIBUTING.md).

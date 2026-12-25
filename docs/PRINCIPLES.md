# Design principles

The standing principles of this project. Each was first stated in a design note or decision, linked below;
this page collects them. When a choice is not settled by them, it is put to the maintainer and recorded in
the decisions log ([TYPES_DESIGN.md](TYPES_DESIGN.md) §5).

## 1. Faithful to the 1910 print, with page citations

The text formalized is the first edition of *Principia Mathematica* (Vol. I, 1910), not the 1925 second
edition. The one rule taken from the second edition is a registered repair: ✱9 by its own method, in the
working reading, uses Russell's ✱8·13 ([REPAIRS.md](REPAIRS.md), R1). Every design choice that rests on PM
cites the page of the 1910 print that warrants it.

- Statements are read from the print, through the Gutenberg transcription checked against scans of the print
  by the companion text audit. Where the transcription and the print differ, the print is followed and the
  difference is reported (✱1·4, ✱4·42, ✱23·02; [FIDELITY.md](FIDELITY.md)), except where the transcription
  applies a correction that Whitehead and Russell published: there the corrected statement is proved, and
  the difference is reported (✱23·81, ✱25·37, ✱25·412, ✱35·89, ✱40·18). Some statements have a correction of our own,
  reported as such: ✱22·84 and ✱22·85 have ∪ for the print's ∨ between classes, and ✱34·12 has S⃗'z for the print's S⃗'x, since z
  does not occur in the printed expression after x̂ẑ. ✱43·491 has β for the print's α, as the second edition has.
  Λ and V are read as Λ̇ and V̇ where a relation is meant.
- Proofs aim to follow PM's own: the lines of a *Dem.*, or the propositions of a bracketed hint. Steps may be
  combined, split or taken another way. The ledgers, which compare citations, and the comments describe some of
  these differences, not all. What a proof needs beyond PM's citations is recorded, not silently supplied
  ([FIDELITY.md](FIDELITY.md)). The first ledger of ✱2–✱5 records less ([its limits](FIDELITY.md#the-standard)).
- Apparent slips in the print itself are reported, not corrected in silence ([FIDELITY.md](FIDELITY.md)).
- Pages are cited as `p. 194` or `pp. 194–195` ([CONTRIBUTING.md](../CONTRIBUTING.md)).

## 2. Explicit is better than implicit

Nothing a proof relies on is left for the reader to infer. Where a structural step recurs, it is folded into
a named lemma or a `calc` chain, so that it is stated once and visible wherever it is used, not hidden.

- Every PM proposition a proof uses is listed in its ledger row, for the chapters that have a ledger (✱2–✱5, ✱9
  by its own method, and ✱11 on; for ✱9–✱10 by ✱10's method the docstrings name steps that PM leaves tacit):
  PM's citations, the steps PM leaves tacit (named in each row and in the file headers), glue, and every other
  proposition, with the reason. The first ledger of ✱2–✱5 has no reasons ([its
  limits](FIDELITY.md#the-standard)). `Checks/LedgerCheck.lean` checks the rows of the other ledgers against the
  proof terms, and the converse: what a row claims as used, its proof uses ([FIDELITY.md](FIDELITY.md)). The
  ✱2–✱5 ledgers are not yet checked this way.
- Displayed chains are `calc` blocks, usually one step per printed line, joined by `Trans` instances proved once
  (`PM/Chain.lean`). Each layer of eliminating a class of classes is one named lemma
  ([CLASSES_OF_CLASSES.md](CLASSES_OF_CLASSES.md)).
- Where an option is explicit and another implicit, the explicit one is taken: classes of classes are built
  as printed, not by typical ambiguity (decision Q6), and a step that the tacit pattern of pp. 161–162 does
  not cover is listed in the row, not added to the pattern.

## 3. Open choices are built both ways, and both must pass

Where PM's text admits two readings and the maintainer has not chosen between them, both are built, and every
theorem is required to pass under each.

- "Predicative" has two definitions (p. 56 and p. 172), and a real function variable's order two readings
  (p. 55 and p. 54). They make four styles; every PM proposition is checked under all four
  (`StyleCheck.lean`), consistency is proved for each, and `styles_equiv` shows that with reducibility they
  derive the same theorems ([TYPES_DESIGN.md](TYPES_DESIGN.md), decisions 3 and 5; §5, Q1 and Q3). PM's
  Preface says that the later explanation of types is stricter (p. viii). The two definitions of "predicative" pick out
  different functions in our formalization ([PM_CLAIMS.md](PM_CLAIMS.md), B4).
- When the maintainer decides, the decision and its date go into the decisions log, and the options that
  were weighed stay recorded there.

## 4. Every rule a proof uses is visible

A reader can tell from a theorem which of PM's rules its proof uses, and nothing else is assumed.

- PM's primitive propositions are the rules of an embedded proof system, not Lean axioms. There is no `sorry`,
  no `native_decide` and no added axiom, and every PM theorem reports "does not depend on any axioms"; the
  full list of what the repository may not contain, and its one exception, is in
  [VERIFICATION.md](VERIFICATION.md).
- The rules beyond ✱1–✱11, the axiom of reducibility and comprehension, are opt-in: a theorem that uses one
  takes its class in its signature, and `RedCheck.lean` checks the signatures against the proofs.
  Comprehension, which no numbered PM proposition uses, is kept and "marked for what it is for"
  ([TYPES_DESIGN.md](TYPES_DESIGN.md), decision 13; §5, Q2).

## 5. Check PM's claims

When PM asserts something about its own system (that two methods are equivalent, that proofs carry over "by
merely repeating previous proofs", that one hierarchy "can, therefore, be derived" from another, that a
construction "covers all the cases"), we treat the assertion as a theorem to check in Lean, not an assumption
to adopt. [PM_CLAIMS.md](PM_CLAIMS.md) lists the claims found in the passages that its Scope paragraph names, with their
pages and status. Some remarks from later chapters are checked too, such as the two on ∃̇!J (pp. 351–352), and are in
[ARCHITECTURE.md](ARCHITECTURE.md).

- A claim that is built into the formalization rather than proved is marked **assumed**, with the reason
  (for example, PM's extension of the axiom of reducibility to functions of functions is built in: ✱12·1
  is a rule at every type).
- A claim the formalization cannot yet reach is marked **not attempted**, not quietly adopted.
- A claim shown to fail is marked **does not hold as stated**, with what holds instead.

## 6. Search prior work first

Before any task is started, and as the first step of every task, prior work is to be searched in depth: existing
formalizations (Lean, Rocq/Coq, Isabelle, HOL, Metamath, Mizar, Agda), papers, theses, talks and
repositories. Several independent search and deep-research tools are used and their findings compared. An
earlier search found a formalization of PM that had gone much further than expected.

- The purposes: to save work, to get ideas, to learn early whether a task is easy, hard or a dead end, and
  to have independent work to check ours against.
- Findings are recorded per task, in [ROADMAP.md](ROADMAP.md): what exists, how far it got, its license,
  whether it can be reused, and how well each finding is established (the evidence levels are defined in
  [How the plan is organized](ROADMAP.md#how-the-plan-is-organized)). "Not found" means not found by the
  searches so far.
- A task whose search is still to be made is marked *not yet searched* there, also when its work has begun
  or is done.
- Code is never copied from unlicensed repositories; ideas only.
- The searches are cheap and independent of each other, so they can run ahead of the work they inform.

## 7. The order is a plan, not a contract

Work moves when it fits better elsewhere or costs little, and the reason for its place is recorded.

- A task that is small, or independent of the rest, is done early rather than in its place in the plan.
- A task placed later than its dependencies require is marked *by choice*, with the reason, so that a
  choice is not mistaken for a dependency.

## 8. One source, many checkers

PM is formalized once, here, in Lean, and that development is the single source. Other foundations do not get
their own rewrite of PM: they receive the same derivations through an automatic export and check them, as one
carefully written program can be compiled by several independent compilers. Work below the Lean development
checks it; it does not replace it. Several checkers can all accept a wrongly translated statement, so the
translation itself is also checked (adequacy, in [ROADMAP.md](ROADMAP.md)).

# Principia Mathematica in Lean 4

This project formalizes Whitehead and Russell's *Principia Mathematica* (PM; first edition, 1910) in Lean 4,
a proof assistant. PM's formulas and rules of proof are represented inside Lean, which checks every
derivation made with them. This is called a deep embedding.

Of the 3,235 numbered assertions of Volume I, [2,214 are proved](docs/PROGRESS.md). They are those of Part I, ✱1–✱43,
with some exceptions, and those of ✱50–✱56, ✱60–✱62 and ✱70–✱73 in Part II. Volume I runs to ✱97. The latest chapters
are ✱72, with further propositions on one-many, many-one and one-one relations, and ✱73, on the similarity of classes.

**The Schröder-Bernstein theorem** is the last proposition of ✱73, ✱73·88 (`q73_88` in
[PM/Star73.lean](PM/Star73.lean)). In PM's words, "if α is similar to a part of β, and β is similar to a part of α, then
α is similar to β" (p. 478). That is: if the members of α can be paired off, one to one, with the members of a part of
β, and those of β with the members of a part of α, then those of α can be paired off with those of β. The proof here
follows PM's argument, which PM says "is due to Zermelo" (pp. 478 and 487). The chapter's *ledger*, a table with a row
for each proof, compares the citations. It and the comments describe some differences of steps. PM's formula is proved
as it is printed, with no added premise. The proof uses PM's axiom of reducibility, and no axiom of choice.

Many other statements have a premise that PM does not print, and a few correct a slip of the print. The chapters, some
of their results and the exceptions are under [What is formalized](#what-is-formalized).

<!-- generated:readme-companions:start -->
Companion repositories: [**Principia Mathematica text audit**](https://github.com/willmcginnis/principia-mathematica-text-audit), which checks the digital texts of PM against scans of the printed books; and [**Proof checking across foundations**](https://github.com/willmcginnis/proof-checking-across-foundations), the progress record of a companion project that is building a small checker for the fragment of Lean these derivations use, with the aim of proving it sound; its README says what exists so far.

<sub>Generated from `data/roadmap.json` by `scripts/render.py`.</sub>
<!-- generated:readme-companions:end -->

## What this is

PM's formulas are a data type inside Lean, and PM's primitive propositions are the rules
of an embedded proof system. Every PM theorem here is derived from those rules alone:
✱1·1–✱1·6, the primitive propositions of ✱10's alternative method, and from ✱12 on
the axiom of reducibility (✱12·1, ✱12·11); ✱9 by its own method, below, uses ✱9's primitive
propositions, and in two of its readings a registered rule that ✱9 does not have. Lean's own logic
checks the derivations; it is not used to prove PM's theorems directly.

PM gives two foundations for its theory of apparent variables, the variables bound by "for every" and "there
exists": ✱9's method and ✱10's (p. 144). The repository is built on ✱10's. Beside it, `PM/Found9/` builds
✱9's own method from ✱9's primitive propositions. In its proof of ✱9·31, PM goes from line (3) to line (4)
by definitions alone, and its definitions of disjunction, as printed, do not support that step. Landini
found this flaw and published a repair (in his book *Russell's Hidden Substitutional Theory*, 1998, and in
*History and Philosophy of Logic* 21, 2000). So ✱9 is formalized under four readings: as printed, and with
three different repairs ([docs/REPAIRS.md](docs/REPAIRS.md)). The working one carries Russell's rule ✱8·13
of the second edition (1925) over to ✱9, an idea of Landini's.

As formalized here, the two methods prove the same theorems, each translated into the terms of the other, given a
variable of every type: at least one for individuals, and at least one for each type of functions. This has to be
assumed, since the variables of each type form a type of Lean's, which may be empty. Where the variables are the values
of a model, it requires in particular that there be an individual, and PM says that "our assumptions contain the
assumption that there is something" (p. 20). More exactly, a formula of ✱10 is then a theorem exactly when its
translation into ✱9 is one, under each of the four readings (`star9_iff_star10_all`), and the four readings prove the
same propositions (`readings_agree`). Without a variable for individuals this can fail: in one such case (`emptyModel`)
✱9's method proves a formula whose translation ✱10's does not (`thm9_unsound_empty`).

The proof goes through a claim of PM's (p. 142): that ✱1–✱5 hold for propositions with any number of apparent
variables, "by mere repetition of the proofs". That ✱1·2–✱1·6 so hold, however it is proved, we call `Rep`, and
prove it under all four readings, given a variable of every type (`rep_all`). From there the proofs of ✱2–✱5 are
repeated, as PM says (`lift_all`). But our proof of `Rep` is no such repetition, and it uses quantifiers that bind
nothing.
Whether repetition is enough for ✱1·2–✱1·6 is open. The proof and its limits:
[docs/STAR9_FOUNDATION.md](docs/STAR9_FOUNDATION.md), §12.

<details>
<summary>How the four readings differ</summary>

- **A, as printed**: the printed definitions with no added rule, where ✱9·31 is derived only by another route than PM's.
- **C, the working reading**: the printed definitions with ✱8·13 carried over to ✱9, which takes
  the step of ✱9·31 that they do not support. The two restrictions put on the rule here are ours (R1).
- **L, our formalization of Landini's ✱9+**, his published repair: a cross-check. The same two restrictions
  are put on its rule, Switch (R3).
- **B, an alternative convention of our own**: a cross-check.

What each reading derives along PM's lines (its Dem. lines where PM
prints a demonstration, our reconstructions of its hints elsewhere), and how the lines of the proofs that
cite a definition check under each reading's definitions: [docs/STAR9_READINGS.md](docs/STAR9_READINGS.md).

This formalization allows quantifiers that bind nothing, and Landini's formation rules for ✱9+ do not. So what
is proved here of L is about our formalization, not about his calculus.

The prenex Switch is our earlier repair, kept for comparison: from one prenex form of an expression, with its
quantifiers in front, it infers any other. Given a variable of every type, `Rep` holds under a reading exactly
when this rule is admissible there (`rep_iff_prenexAdm`), and so the rule is admissible in all four
(`prenexAdm_all`).

<!-- generated:star9-own-method:start -->
**✱9 by its own method** (`PM/Found9/`, not counted in the progress figures): under reading A, which uses the printed definitions and takes the left quantifier first where ✱9 gives no order, this repository derives 27 of the 28 numbered assertions (✱9·2–✱9·521) along PM's lines. Of those, 11 follow printed demonstrations and 16 reconstruct hints. ✱9·31 is not derived along PM's lines under A; it is derived there by another route, without an exchange rule. Readings C, L and B each derive all 28 along PM's lines. What each reading derives, how, and with what qualifications: [docs/STAR9_READINGS.md](docs/STAR9_READINGS.md).

<sub>Generated from `data/progress.json` by `scripts/render.py`.</sub>
<!-- generated:star9-own-method:end -->

</details>

The proofs aim to follow PM's own: in the main one Lean line per line of PM's *Dem.*, or, where PM gives only a
bracketed hint, a proof built from the hint. (By ✱9's method, ✱9·3's Lean proof takes its line (4) from line (2), with
no step for line (3).) There is a ledger for ✱2–✱5, for ✱9 by its own method (with the four ✱10 results it proves) and
for each formalized chapter from ✱11 on. For each proposition it records what the proof needs that PM does not cite,
and which of PM's citations it does not use. The ledgers, and the docstrings, which are the comments at the Lean
theorems, describe some differences of steps. ✱1, whose numbered items are primitive propositions and a definition, has
no ledger rows; ✱9–✱10 by ✱10's method have no ledger, and their docstrings name steps that PM leaves tacit
([docs/FIDELITY.md](docs/FIDELITY.md)). Where a registered repair adds a rule (✱8·13 in the working reading of ✱9,
Switch in reading L; [docs/REPAIRS.md](docs/REPAIRS.md)), the proofs that use it are derived from PM's primitive
propositions and that rule.

The types are PM's 1910 ramified types, with functions of one and two arguments.

The project's design principles are in [docs/PRINCIPLES.md](docs/PRINCIPLES.md). One of them:
where PM asserts something about its own system (that two methods are equivalent, that proofs
carry over "by merely repeating previous proofs"), the project aims to check the assertion in Lean.
[docs/PM_CLAIMS.md](docs/PM_CLAIMS.md) lists these claims, and says which are checked, which are assumed and
which are still open. One example is from the Preface: the explanation of types in the Introduction "differs
slightly" from that in ✱12, which "is stricter" (p. viii). The two definitions of "predicative" (p. 56 and p. 172) do
differ on some functions PM writes, though with the axiom of reducibility they derive the same theorems (row B4).

Six pages are about the axioms of reducibility themselves:

- [docs/CLASSES_GIVE_REDUCIBILITY.md](docs/CLASSES_GIVE_REDUCIBILITY.md): PM remarks that the axiom can be proved if there
  are classes (p. 60). It can, if every function determines a class, if "x belongs to α" is of the lowest order for x, and if
  a rule of comprehension, which PM does not state, gives a predicative function equivalent to "x belongs to α". For some
  changes of these assumptions there are counter-examples.
- [docs/REDUCIBILITY_MAP.md](docs/REDUCIBILITY_MAP.md) for ✱12–✱25 and
  [docs/REDUCIBILITY_MAP_RELATIONS.md](docs/REDUCIBILITY_MAP_RELATIONS.md) for ✱30–✱38: of the propositions whose proofs
  here use the axioms, which ones we have shown to be theorems without them, and which we have shown not to be. In the
  axioms' place some functions that PM can be read to call predicative are granted, and the results depend on which. For
  ✱30–✱38 three readings of "predicative" are compared: a matrix, as PM has it in ✱12 and, by its Preface (p. viii), in the
  rest of the book; for individuals any first-order function, which is our reconstruction; and, as PM has it in the
  Introduction, a function whose apparent variables its arguments presuppose. In our systems for them, with individuals for
  PM's terms and a variable for a predicative function in place of each letter for a class or a relation, 336, 251 and 14 of
  the 471 propositions are not theorems. A second count for the first two readings grants more, above all statements about
  classes and relations of individuals. Its numbers are 297 and 230. The page says
  [exactly what is granted](docs/REDUCIBILITY_MAP_RELATIONS.md#exactly-what-is-granted).
- [docs/PM_RAMIFIED.md](docs/PM_RAMIFIED.md): 36 selected propositions of ✱13 and ✱14, on identity and descriptions. 22
  can still be proved when the axiom is replaced by what it says of the simplest formulas only. The other 14 cannot, if
  their letters stand for functions whose order is not stated. What the 14 have in common is ✱13·101: if x = y, then
  what holds of x holds of y. Three independent programs check the proofs, which are written out in two files.
- [docs/MATHEMATICAL_INDUCTION.md](docs/MATHEMATICAL_INDUCTION.md): in the second edition (1925) Russell argues that
  mathematical induction can do without the axiom, if the classes in its definition are of the fifth order. For relations
  between individuals no order is enough in two systems that have the types of the first edition and in which we grant,
  in the axiom's place, comprehension by orders, ✱13·101 for functions of every order, and extensionality within a type.
  The idea is not ours: by Bernard Linsky's account (2011) John Myhill proved in 1974 that no order is enough for the
  natural numbers. We have not read his paper, and claim no priority for our proof. Here nothing is shown about the
  natural numbers, or about Appendix B on another reading of its types.
- [docs/APPENDIX_B_INDUCTION.md](docs/APPENDIX_B_INDUCTION.md): three systems of ours use a grammar that, by Linsky's account,
  others find in Appendix B: a function of classes takes classes of every order. For relations of the first order between
  individuals the larger proves induction by R∗ₘ, that is by classes of order m, for every m from 2 up, granting ✱13·101 at
  every type. In the smaller, which grants it for individuals alone, no m suffices. The third adds induction to the
  smaller system, for m from 2 up. By Linsky's account Landini proved induction with a stronger principle in 1996.

Four pages are about types:

- [docs/TYPICAL_AMBIGUITY.md](docs/TYPICAL_AMBIGUITY.md): PM proves a proposition once, say of individuals, and then
  uses it at higher types. Take a finite proof from the rules of ✱1, ✱10 and ✱12 in our finite calculus, put any one
  type for that of individuals throughout, and change the other types to match. We prove that the result is again a
  proof. In the library's own system a formula that is a theorem whatever its variables range over is still one after
  such a change. If that system also has an axiom of comprehension, by which a formula of suitable order has a function
  equivalent to it, there is a further condition.
- [docs/SIGNIFICANCE.md](docs/SIGNIFICANCE.md): PM prints most of its formulas without types. For a few of PM's signs this
  pilot finds exactly which choices of types make the parts of a printed formula fit together.
- [docs/SIGNIFICANCE_63_65.md](docs/SIGNIFICANCE_63_65.md): the same for ✱63 to ✱65. For 109 of their 115 propositions, as we
  transcribed them, Lean checks which types of the letters are necessary and sufficient for the formula to be read. 106 of
  them are then theorems, under conditions on the values of the letters that the page states. The six outside the 109 have a
  general φ or f and are treated one by one.
- [docs/TYPE_INDICES.md](docs/TYPE_INDICES.md): PM writes t'x for the type of x, t₀'κ for the type of the members of κ
  and t₁'κ for the one next below, and numbers the types above and below these: t²'x is t't'x, and t₂'κ is t₁'t₁'κ. On
  p. 421 it states without proof the law tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, with suffixes counted as negative indices. Lean proves it for
  all indices: wherever both sides are significant, they stand for the same type, under conditions on the values of the
  letters that the page states. But one side may be significant where the other is not. So putting the one for the other
  can remove a condition on the type of κ, and the page says when it may be done. It also asks when a
  row before a letter, with ι, s or Cl among the signs, still gives everything of one type, as Cl't₁'κ does.

What comes next is in the [roadmap](#roadmap) below and in [docs/ROADMAP.md](docs/ROADMAP.md).

## What is formalized

### Part I: ✱1–✱43

Part I of Volume I, ✱1–✱43, is formalized, but for the exceptions listed under
[What is formalized of Part I](docs/PROGRESS.md#what-is-formalized-of-part-i). Four kinds of exception matter
most to a reader:

- PM means the propositions of ✱20–✱37 for classes and relations of every type, and here most of them are proved for classes
  of individuals or functions and for relations between individuals or functions, with the forms for classes of classes
  and the like that the later chapters use;
- some numbered assertions of ✱9–✱21 have no proof in the main system, which follows ✱10: four that restate its primitive
  rules, four about significance, which are built into its syntax, and ✱9·3 to ✱9·521, which are proved apart, by ✱9's own
  method;
- a few are not stated as the 1910 edition prints them, because we read the print there as a slip, in some places with
  Whitehead and Russell's own published correction;
- some have in Lean a premise that PM does not print, or prints only in part, since a letter in a Lean statement may also
  stand for functions that PM's notation does not form
  ([Conditions that PM does not print](docs/FIDELITY.md#conditions-that-pm-does-not-print)).

### Part II, Section A: ✱50–✱56

Section A of Part II, "Unit classes and couples" (✱50–✱56), is formalized too. All 348 of its numbered propositions are
proved. The section defines 0, 1, 2 and 2ᵣ. That 0, 1 and 2 are cardinal numbers, and that 2ᵣ is an ordinal number, is not
proved here: PM leaves both for later (pp. 363, 376 and 395).

- In 142 of the 348 the Lean statement has a premise that PM does not print
  ([Conditions that PM does not print](docs/FIDELITY.md#conditions-that-pm-does-not-print)).
- Seven proofs take one or two variables that the formula does not show.
- In four statements, ✱55·281, ✱55·35, ✱56·121 and ✱56·261, we correct a misprint of the 1910 edition that changes the
  formula. In two more, ✱55·262 and ✱55·28, only the dots at the beginning are misprinted.

What the chapters are about:

- **✱50 to ✱52:** identity and diversity as relations, unit classes, and 1 as the class of all unit classes.
- **✱53 and ✱54:** more on unit classes; and couples, with 0 as the class whose only member is the null class and 2 as the
  class of all classes of two members. By ✱54·43 two classes of one member each have no member in common if and only if their
  union has two members. PM says that 1 + 1 = 2 will follow from it "when arithmetical addition has been defined" (p. 379).
  That is ✱110·643, in Volume II, and is not proved here.
- **✱55:** ordinal couples. The couple x ↓ y is a relation. It holds of z and w exactly when z = x and w = y (✱55·13). To
  conclude that it holds of x and y themselves, ✱55·132 in Lean requires predicative functions that give x and y. Two couples
  are identical if and only if their first terms are identical and their second terms are (✱55·202), so a couple x ↓ y does
  what is asked of an ordered pair.
- **✱56:** 2ᵣ, the class of the couples x ↓ y with x ≠ y. A relation R is a member of 2ᵣ if and only if its field has two members
  and there are no x and y with both xRy and yRx (✱56·37). The field of R is the class of all things that have R to something or
  to which something has R.

### Part II, Section B: ✱60–✱62

Of Section B, "Sub-classes, sub-relations, and relative types", three chapters are formalized:

- **✱60:** the class Cl'α of all classes contained in α;
- **✱61:** the class Rl'P of all relations contained in P;
- **✱62:** ∈ as a relation, which a thing has to the classes that it is a member of.

All 119 of their numbered propositions are proved, 52 with a premise that PM does not print. No statement is corrected, but for the
dots after ⊢ in ✱61·55 and ✱61·56. The other chapters of the section, ✱63 to ✱65 on relative types, are not formalized, and none of their
propositions is counted. A [page on types](docs/SIGNIFICANCE_63_65.md) says at which types their formulas can be read.

### Part II, Section C: ✱70–✱73

Of Section C, "One-many, many-one, and one-one relations", four of the five chapters are formalized; ✱74 is not:

- **✱70:** the class α → β of relations. Let a predicative function give R, as PM proves of every relation (✱21·151). Then R
  belongs to α → β just when two things hold (✱70·11). For each y to which something has R, the class of the things that have
  R to y is in α. For each x that has R to something, the class of the things to which x has R is in β.
- **✱71:** one-many relations, for which α is 1 and β is the class of all classes, 1 → Cls; many-one relations, Cls → 1; and one-one
  relations, 1 → 1. If a predicative function gives R, then R is one-many if and only if xRz and yRz together imply x = y, for all
  x, y and z (✱71·17).
- **✱72:** further propositions on such relations, among them PM's "principle of abstraction" (✱72·66): a relation S is transitive
  and symmetrical if and only if it is R | R̆ for some many-one R. In Lean this R is a relation of things to classes of such things,
  the things being those of the type that S is about.
- **✱73:** similarity. A class α is similar to a class β, α sm β, if some one-one relation has α for its domain and β for its
  converse domain. PM says that two similar classes "have the same cardinal number of terms" (p. 476); cardinal numbers are not
  reached here. The last proposition, ✱73·88, is the Schröder-Bernstein theorem, given above.

Two results of ✱70 and ✱71: α → β is the same class whether or not the null class is among the members of α, or of β (✱70·2,
✱70·21). And a one-many relation, limited to a class β of arguments, is one-one if and only if it never gives two members of β the
same value (✱71·55). PM says that most of the relations used to establish correlations in arithmetic are got from a one-many
relation by such a limitation (p. 449).

All 370 numbered propositions of ✱70 to ✱73 are proved, 133 with a premise that PM does not print, or prints only in
part. In 132 the premise is on one or two letters, 144 letters in all, and in ✱72·14 it is on the sign ♀. In 123 of the
132, ✱71·17 among them, each letter with a premise can stand for a term, a function of a term, a class of terms or a
relation between terms. When it does, the premise is a theorem, and the proposition holds without it, ✱73·511 with the
authors' correction. In the other nine, of ✱72 and ✱73, the letter stands for a class of classes or of relations at
every type ([docs/FIDELITY.md](docs/FIDELITY.md#conditions-that-pm-does-not-print)).

Two statements are corrected: ✱72·23, by us, which has z for the print's γ, and ✱73·511, by the authors, which has α for
its β. In ✱70·3 and ✱72·132 only the dots after ⊢ are misprinted.

## Where it stands

<!-- generated:readme-milestones:start -->
**0 of the 4 milestones** of the roadmap are met.

Not met yet:

- **Vol I checked**: ✱1–✱97 derived or listed; Vol I's claims checked or marked
- **Vol II checked**: ✱100–✱234 the same
- **Vol III checked**: ✱250–✱375 the same, from the proofread text
- **First edition audited**: volumes, text, assumption census and comparisons complete

A milestone is met when every task that reaches it is done; what each needs: [docs/ROADMAP.md](docs/ROADMAP.md#how-the-plan-is-organized).

<sub>Generated from `data/roadmap.json` by `scripts/render.py`.</sub>
<!-- generated:readme-milestones:end -->

**The current figures are on [docs/PROGRESS.md](docs/PROGRESS.md)**: by volume, range, part and chapter
of PM, what the standing checks cover, and what is not yet done; how they grew, release by release, is on
[docs/HISTORY.md](docs/HISTORY.md). Those pages and the charts take each routine update; this page changes
only at a major milestone ([docs/MAINTAINING.md](docs/MAINTAINING.md)).

<!-- generated:chart-volumes:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/charts/volumes-dark.svg">
  <img alt="Bar chart: for Vol I and each of its ranges, the numbered assertions proved with the proof compared with PM, proved with no such comparison in a ledger, stated only and not stated. Vol II, whose assertion total is unknown, is given as its count of numbered labels, definitions included. The counts are in the tables of docs/PROGRESS.md." src="docs/charts/volumes-light.svg" width="880">
</picture>
<!-- generated:chart-volumes:end -->

## What the proofs establish

- No `sorry`, no `native_decide`, no added axioms.
- Every PM theorem, and the ✱1–✱5 completeness theorem, reports
  "does not depend on any axioms" under `#print axioms`.
- An exhaustive check finds 40 declarations that use Lean's standard axioms
  (release 15.0.0).
  None is a PM derivation: they are 29 compiler-generated lemmas (14 of them
  for the syntax of ✱9's method), an instance for printing formulas with its
  function, three propositional metatheorems, the check theorem that pins one
  of them, and a general classical model.
  Details: [docs/VERIFICATION.md](docs/VERIFICATION.md).

The limits matter as much
([docs/SEMANTICS.md](docs/SEMANTICS.md)):

- **No adequacy theorem.** The formula type also contains terms that match
  no finite PM formula. Soundness covers them, but no theorem shows that
  the embedding matches PM's formulas and derivations exactly.
- **Consistency is stated at a model's variables.** At some degenerate
  variable families every formula is derivable (`PM/Trap.lean`).
- **The models of the full system forget orders.** `ordStruct`, some of
  the structures `tableStruct` (`PM/Models/Tables.lean`), the Cohen
  model and three variants of it see orders. Of the four systems of each
  of the four styles in `PM/Pred/` (with or without comprehension, with
  or without ✱12·1 and ✱12·11), `ordStruct` validates only the base
  system, which has neither; in the base system ✱13·101 is not a theorem
  for a second-order function, as a schema uniform in the variable
  family and the displayed arguments. In each of those styles, a
  structure with two truth values that validates comprehension without
  ✱12·1 at its own variables validates ✱12·1. The Cohen model, whose
  truth values are the regular sets of forcing conditions, validates the
  systems without ✱12·1, with or without comprehension, in each of the
  four styles, and shows that ✱12·1 for a second-order function variable
  of individuals is not a theorem of them, as a schema uniform in the
  variable family and the function. Without ✱12·1 and ✱12·11, with
  comprehension, no two of the four styles prove the same formulas at
  every variable family: three variants of the Cohen model each
  validate, at their own variables, the systems of some styles and
  refute a schema, uniform in the variable family, that another style
  proves (`PM/StylesDiffer.lean`). These results are about the systems
  as encoded here, not about PM's own. In the encoded systems with
  comprehension and without ✱12·1 and ✱12·11, whether the matrix style
  with the p. 55 reading proves p. 171 (1)'s existential, as a schema
  uniform in the variable family, is open.

## Roadmap

<!-- generated:roadmap:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/roadmap/overview-dark.svg">
  <img alt="Roadmap overview: three groups of work (PM itself; Comparing across; Results about PM) and four milestones (Vol I checked; Vol II checked; Vol III checked; First edition audited); tracked elsewhere: Checking underneath" src="docs/roadmap/overview-light.svg">
</picture>

The work here is split into three groups that run side by side. Each group is split into subgroups, and each subgroup into chapter-sized or stage-sized tasks. Each task lists the prior work found for it, or says that it has not yet been searched. The full plan, with every task and its status, and the reason each task waits (a dependency or a choice), is in [docs/ROADMAP.md](docs/ROADMAP.md), with the [dependency view](docs/ROADMAP.md#dependency-view).

**Checking underneath.** The board of [proof-checking-across-foundations](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#checking-work-for-the-principia-formalization) lists our original plans for independent checks in Lean, Metamath, Rocq and ZFC, and for verifying the part of Lean's kernel that the derivations use. It keeps the tasks' original statuses and links them to its own work.
<!-- generated:roadmap:end -->

## Build and check

Install the Lean toolchain named in `lean-toolchain` with
[elan](https://github.com/leanprover/elan). The proofs need nothing else. `tests/run_all.sh` also runs the external
checkers, which need git, network access on their first run and Rust's `cargo`; `SKIP_EXTERNAL=1` leaves them
out, as CI does.

```
lake build                      # builds and checks every file under PM/, and the pinned statements
lake env lean AxiomCheck.lean   # which theorems, and some model definitions, use an axiom
lake env lean AllAxioms.lean    # every declaration; lists those that use one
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
| `PM/Star12.lean` and the later `PM/Star*.lean`, `PM/MixedRelations.lean`, `PM/Kind*.lean`, `PM/Rules/`, `PM/Pred/` | ✱12 on, relations with arguments of mixed kinds and propositions for arguments of any kind, rules, styles of predicativity |
| `PM/Reducibility/` | three claims of PM about the axiom of reducibility (Introduction, pp. 60–62) |
| `PM/WithoutRed/` | which propositions of ✱12–✱25 and ✱30–✱38 need the axiom of reducibility ([docs/REDUCIBILITY_MAP.md](docs/REDUCIBILITY_MAP.md), [docs/REDUCIBILITY_MAP_RELATIONS.md](docs/REDUCIBILITY_MAP_RELATIONS.md)); mathematical induction without it ([docs/MATHEMATICAL_INDUCTION.md](docs/MATHEMATICAL_INDUCTION.md), [docs/APPENDIX_B_INDUCTION.md](docs/APPENDIX_B_INDUCTION.md)) |
| `PM/Types/` | typical ambiguity as a theorem about proofs, a pilot on significance, at which types ✱63 to ✱65 can be read, and the arithmetic of type indices ([docs/TYPICAL_AMBIGUITY.md](docs/TYPICAL_AMBIGUITY.md), [docs/SIGNIFICANCE.md](docs/SIGNIFICANCE.md), [docs/SIGNIFICANCE_63_65.md](docs/SIGNIFICANCE_63_65.md), [docs/TYPE_INDICES.md](docs/TYPE_INDICES.md)) |
| `PM/Models/` | the models: soundness, consistency, counter-models |
| `*.lean` at the root, `Checks/` | the checks |
| `tests/` | regression tests and `run_all.sh` ([tests/README.md](tests/README.md)) |
| `data/` | fidelity ledgers, the parsed Vol I text, the progress record ([data/README.md](data/README.md)) |
| `scripts/` | statement parser, generators, progress counter and charts ([scripts/README.md](scripts/README.md)) |
| `docs/` | documentation ([index](docs/README.md)) |

A file-by-file guide is in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md),
and the design notes are
[docs/STAR9_DESIGN.md](docs/STAR9_DESIGN.md) and [docs/TYPES_DESIGN.md](docs/TYPES_DESIGN.md).

## Fidelity in brief

Apart from the two primitive propositions of ✱12, labelled `unchanged`, each ledgered proof is classed as `pm-lines`
(only the citations of PM's proof or hint, or of one for a like proposition that it is compared with, translated where
necessary, and the steps PM leaves tacit) or as `pm-lines+extra` (at least one more proposition, listed, with the
reason except in the first ledger of ✱2–✱5). The ledgers compare citations. The first ledger of ✱2–✱5, for the 103
proofs of `PM/Replay.lean`, lists the propositions that a proof adds, without a reason for each, and does not compare
the proofs step by step. Of the 188 ✱2–✱5 proofs, 140 are `pm-lines` (or `FAITHFUL`) and 48 are `pm-lines+extra` (or
`REPAIRED`); PM gives a demonstration or hint for every one. Structural steps PM leaves unstated ("glue") can be
counted either way, so three counts are given for ✱11 and for each formalized chapter from ✱13 on. See
[docs/FIDELITY.md](docs/FIDELITY.md).

Following PM's lines also found things in the text, among them a transcription slip in ✱1·4 (the
transcribed form is not a theorem) and a dropped citation in ✱4·42, both confirmed against the print
by the text audit.

Other formalizations of PM, measured on the same scale:
[docs/FORMALIZATION_COMPARISON.md](docs/FORMALIZATION_COMPARISON.md).

## Credits

- **Project Gutenberg**, whose eBook #78050 (Vol I) gives the page references
  and is the source of the statements from ✱12 on. (Those of ✱1–✱11, ✱24,
  ✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62 and ✱70–✱73 were also read against scans of the 1910 print, as were some single places
  elsewhere: [docs/FIDELITY.md](docs/FIDELITY.md).) Its volunteers, and the **Distributed Proofreaders** volunteers who transcribed
  the volumes, made a very hard text usable.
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

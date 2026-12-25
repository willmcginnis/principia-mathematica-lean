# Principia Mathematica in Lean 4

This project formalizes Whitehead and Russell's *Principia Mathematica* (PM; first edition, 1910) in Lean 4,
a proof assistant. PM's formulas and rules of proof are represented inside Lean, which checks every
derivation made with them. This is called a deep embedding.

The main system [proves 3,090](docs/PROGRESS.md) of the 3,235 numbered assertions of Volume I, subject to restrictions of
type, additional premises and corrections to the print. Of the 145 that are left, 115 are in ✱63 to ✱65 and 30 in Part I,
where all 28 of ✱9 are proved apart, by its own method. Every other chapter is represented: Part I, ✱1–✱43, with some
exceptions, and in Part II ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97.
The latest chapters are ✱74, on relations with limited fields; ✱80 to ✱88, on selections and the multiplicative axiom,
which PM does not assume and neither do we; and ✱90 to ✱97, on inductive relations, with mathematical induction without
numbers.

**The Schröder-Bernstein theorem** is the last proposition of ✱73, ✱73·88 (`q73_88` in
[PM/Star73.lean](PM/Star73.lean)). In PM's words, "if α is similar to a part of β, and β is similar to a part of α, then
α is similar to β" (p. 478). That is: if the members of α can be paired off, one to one, with the members of a part of
β, and those of β with the members of a part of α, then those of α can be paired off with those of β. The proof here
follows PM's argument, which PM says "is due to Zermelo" (pp. 478 and 487). The chapter's *ledger*, a table with a row
for each proof, compares the citations. It and the comments describe some differences of steps. PM's formula is proved
as it is printed, with no added premise. The proof uses PM's axiom of reducibility, and no axiom of choice. Without the
axiom ✱73·88 is not a theorem of our systems for classes of individuals, if all the relations that pair their members
off have to be predicative. It is one, with the pairing written out, if the given correlations are predicative and the
relation asserted may be of the second order ([docs/SCHROEDER_BERNSTEIN.md](docs/SCHROEDER_BERNSTEIN.md)).

Many other statements have a premise that PM does not print, and some correct the print.
[docs/FIDELITY.md](docs/FIDELITY.md#what-the-proofs-found-in-the-text) records 42 cases in the 1910 print, 23 of them false
statements, on the readings given there. We claim neither priority nor completeness for this list. The chapters, some of
their results, the exceptions and the 42 are under [What is formalized](#what-is-formalized).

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

Ten pages are about the axioms of reducibility themselves:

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
- [docs/REDUCIBILITY_MAP_40_TO_81.md](docs/REDUCIBILITY_MAP_40_TO_81.md): the same question for ✱40–✱81, at the lowest
  types and on the Introduction's readings; for ✱40–✱43 the data file has all three. Of the 1,168 propositions 743 are
  theorems without the axioms, and 397 are not. The other 28, all of ✱73, fail on our reading of p. 57 with functions of
  one and two arguments, and hold on that of p. 56. Of the 743, 467 mention identity as a relation, when PM's
  definitions are written out.
- [docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md](docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md): on the Introduction's account of
  "predicative", as we read it, in our formal system and at the lowest types, 439 of 1,649 numbered assertions of
  ✱30–✱81 (without ✱63–✱65) are not theorems without the axiom, on our reading of p. 57, and 411 on that of p. 56. The
  411 are all theorems if and only if two relative products are given, that is, agree with predicative functions; the 439,
  if and only if these and similarity are. For eleven assertions we take only x, y and a fixed individual as values of
  x ♀ y. Three of those that are theorems, ✱38·22, ✱38·23 and ✱38·3, are proved here under a condition on the supply and
  renaming of letters.
- [docs/SCHROEDER_BERNSTEIN.md](docs/SCHROEDER_BERNSTEIN.md): ✱73·88 without the axiom, for classes of individuals. If the given
  correlations and the one asserted are all predicative, it is a theorem of none of our systems for the three readings. For
  correlations of higher orders the answer depends on the order, and on how "correlates" is said: written out, or by PM's
  signs 1 → 1, D and ᗡ.
- [docs/REDUCIBILITY_AT_ALL_TYPES.md](docs/REDUCIBILITY_AT_ALL_TYPES.md): what some of PM's propositions say about the
  axioms if they are asserted for all types. Where "predicative" goes by order, as in the Introduction (p. 56), ✱34·1,
  on the relative product, is then equivalent to ✱12·11 for every binary function of bounded order. Where it means a
  matrix, as in ✱12, five propositions together (✱32·11, ✱33·11, ✱33·111, ✱34·1, ✱42·12) give what the axioms give for
  individuals, for formulas built from membership, relations applied and identity. Both assume that what PM calls
  predicative is a value of φ!, which PM does not state as a general rule; the first assumes it for every family of
  formulas within the bound of order, even for families that PM could not write. For classes, with predicative union
  in place of the relative product, the first result is in substance due to Marcel Crabbé.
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
- In four statements a misprint of the 1910 edition that changes the formula is corrected: ✱55·281 as the
  authors correct it, ✱55·35 and ✱56·261 as the second edition has them, and ✱56·121 by us. In two more, ✱55·262
  and ✱55·28, only the dots at the beginning are misprinted.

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

### Part II, Section C: ✱70–✱74

Of Section C, "One-many, many-one, and one-one relations", all five chapters are formalized:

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
- **✱74:** one-many and many-one relations with limited fields. R ↾ β is R with its arguments limited to the class β, and β ↿ R is R
  with its values limited to β. For example, if s'κ is the class of all members of the classes in κ, then R ↾ s'κ is one-many if and
  only if R ↾ β is, for each β in κ (✱74·81).

Two results of ✱70 and ✱71: α → β is the same class whether or not the null class is among the members of α, or of β (✱70·2,
✱70·21). And a one-many relation, limited to a class β of arguments, is one-one if and only if it never gives two members of β the
same value (✱71·55). PM says that most of the relations used to establish correlations in arithmetic are got from a one-many
relation by such a limitation (p. 449).

All 456 numbered propositions of ✱70 to ✱74 are proved, 163 with a premise that PM does not print, or prints only in part, ✱71·17 among
them. Where the letters stand for terms, functions of a term, classes of terms and relations between terms, each premise on a letter is
a theorem and can be left out. In 23 propositions of ✱72 to ✱74 a letter is never a class of terms, but a class of classes or of
relations at every type ([docs/FIDELITY.md](docs/FIDELITY.md#conditions-that-pm-does-not-print)). Three statements are corrected:
✱72·23, by us, which has z for the print's γ; ✱73·511, by the authors, which has α for its β; and ✱74·511, as in the second edition,
which has β ↿ P̆ for the print's P̆ ↾ β. The printed form of ✱74·511 is false where the types on the two sides are one, and without
meaning where they are not. In ✱70·3 and ✱72·132 only the dots after ⊢ are misprinted.

### Part II, Section D: ✱80–✱85 and ✱88

Of Section D, "Selections", all seven chapters are formalized:

- **✱80:** elementary properties of selections. A P-selection from a class κ is a one-many relation that is contained in P and has κ
  for its converse domain: it gives for each y in κ one x that has P to y. P_Δ'κ is the class of them. For P = ∈ and a class κ of
  classes, a selection gives for each class in κ one of its members. The only selection from the null class is the null relation
  (✱80·26);
- **✱81:** selections from many-one relations. If P ↾ κ is many-one, P_Δ'κ consists of one-one relations (✱81·1), and is similar to
  the class of their domains (✱81·21);
- **✱82:** selections from relative products. If Q ↾ λ is one-one and λ ⊂ ᗡ'Q, (P | Q)_Δ'λ is similar to P_Δ'Q''λ (✱82·45);
- **✱83:** selections from classes of classes, with ∈ for P. There is none if Λ is a member of κ (✱83·11), and ∈_Δ'ι'α is similar to α
  (✱83·41);
- **✱84:** classes of mutually exclusive classes. For such a class κ of classes, each selection from κ is one-one (✱84·3);
- **✱85:** miscellaneous propositions, with the one that PM calls the source of the associative law of multiplication (✱85·44), and the
  reduction of all selections to selections from classes of classes (✱85·53, ✱85·54);
- **✱88:** conditions for the existence of selections. PM defines the multiplicative axiom, Mult ax, and does not assume it. It proves that other
  statements are equivalent to it. The equivalences are proved here as schemata, with the types that each direction needs: from ✱88·33 on they are
  stated as two implications, in which the axiom, or the relation it is compared with, has different types. One of the statements is Zermelo's
  axiom: for every class α there is a selection from the class of its sub-classes that are not null (✱88·33). Here as in PM the axiom is a
  hypothesis in a formula, never a premise of a proof.

All 318 numbered propositions of Section D are proved, 155 with a premise on a letter that PM does not print. Where the letters stand
for terms, classes of terms and relations between terms, each premise is a theorem and can be left out. In 53 of them, in ✱80, ✱83 to
✱85 and ✱88, a letter is never a class of terms, but a class of classes at every type; and in three more, ✱83·27, ✱83·271 and ✱85·11,
it is a relation of things to classes. There the premise on it stays
([docs/FIDELITY.md](docs/FIDELITY.md#conditions-that-pm-does-not-print)). Seven statements are corrected. Five propositions, as we read
them, are false as printed: ✱82·23, ✱82·231, ✱82·41, ✱82·411 and ✱85·72. For each the negation of a case of the printed form is proved
(`check_star82_23_as_printed` and the four like it). The second edition corrects the first two, and prints the other three as the first
does; for these the correction is ours. ✱81·23 and ✱84·422 have no meaning as printed. The authors' errata correct ✱81·23. The second
edition corrects ✱84·422, as Boskovitz suggested (Linsky 2011, p. 25; see
[docs/FIDELITY.md](docs/FIDELITY.md#what-the-proofs-found-in-the-text)).

### Part II, Section E: ✱90–✱97

Of Section E, "Inductive relations", all eight chapters are formalized:

- **✱90:** the ancestral relation. For x in the field of R, x has R_✱ to y if y has every property that x has and that R hands on. Mathematical
  induction for R_✱ is ✱90·112, for a property φ that identical things have in common;
- **✱91:** powers of a relation. PM defines the class of R, R², R³ and so on without saying "and so on". R_po is the sum of these powers, and R_✱
  adds identity in the field of R (✱91·54);
- **✱92:** powers of one-many and many-one relations. If R is one-many, a power of R multiplied by the converse of a power is contained in the sum
  of a power and its converse, identity in the field of R being counted as a power (✱92·17);
- **✱93:** the generations of a relation. The first is the class of the terms with which it begins. Each power T, and identity in the
  field, has for its generation the terms of the field that T reaches and T with one step more does not. If the relation is one-many, these
  are what T reaches from the first generation (✱93·3). The terms of the field that belong to no generation are those that every power of
  the relation can reach (✱93·274, ✱93·275);
- **✱94:** powers of relative products. ✱94·53 and ✱94·54 compare what the powers of R | S leave over with what those of S | R leave;
- **✱95:** the relations R, P | R | Q, P² | R | Q² and so on. With ✱94 the chapter gives a second proof of the Schröder-Bernstein theorem, which PM
  calls "essentially the same as Bernstein's" (p. 618). The two formulas with which PM ends that proof (p. 636) are proved here;
- **✱96:** the posterity of a term. If each term has one successor at most, the posterity of x is a line, a circle, or a line that runs into a circle,
  and one term at most has two predecessors in it, where the two meet (✱96·47, ✱96·475);
- **✱97:** families in the field of a relation, a family being a term with its ancestors and its posterity. If the relation is one-one, two
  families are the same or have no common member (✱97·16), so that they divide the field.

All 472 of their numbered propositions are proved, and seven that PM asserts without a number. 137 of the 479 have a premise on a letter that PM does
not print; there too each premise is a theorem for relations between terms and classes of terms, and can be left out. The exceptions are eight forms
of induction, on any function φ, with the premise that identical things have equivalent φ. We count thirteen corrections of statements in ✱93 to ✱97.
Four further statements, ✱95·47, ✱95·471, ✱95·51 and ✱95·511, inherit the corrected hypothesis of ✱95·46. Eleven of the thirteen, as we read them,
are false as printed: ✱93·132, ✱95·37, ✱95·411, ✱95·42, ✱95·43, ✱95·431, ✱95·44, ✱95·45, ✱95·62, ✱97·402, and one after ✱96·492. For five of them the
negation of a case of the printed form is proved (`check_star93_132_as_printed` and the like). The other six, ✱95·42 to ✱95·45 and ✱95·62, are
refuted on the hypothesis that there is a relation such as that of n + 1 to n among the finite numbers, which PM does not assert
(`check_star95_42_to_45_as_printed`, `check_star95_62_as_printed`). The second edition corrects ten of the eleven, and strikes out the last, for
which the correction is ours ([docs/FIDELITY.md](docs/FIDELITY.md#what-the-proofs-found-in-the-text)).

### 42 cases in the print of 1910

We count 42 propositions of Volume I in the 1910 print. On the readings and hypotheses given in
[docs/FIDELITY.md](docs/FIDELITY.md#what-the-proofs-found-in-the-text), 23 statements are false, and 17 other demonstrations contain
a false line. At ✱34·6 a step fails, taken alone. At ✱34·12 the braces lack z, and the equality fails if it is read as constant in z.
Lean gives counterexamples under these readings and hypotheses. The authors' errata correct 12 of the 42 and the second edition 15
more; it strikes out one, changes ✱14·111 in the wrong place, and leaves 13 as they were. Linsky (2011, pp. 25 and 26) lists eleven
of the fifteen, and the one struck out, among the suggestions of Alfred Boskovitz's letter of 1923.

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
- An exhaustive check finds that 1,174 declarations in the files listed in
  [tests/structure_files.txt](tests/structure_files.txt) use Lean's standard axioms, and so
  do 40 others (release 16.1.0). None is a PM derivation. The 1,174 include lemmas about structures whose proofs a
  program uses as patterns for axiom-free derivations. The 40 are 29 compiler-generated lemmas (14 of them for
  the syntax of ✱9's method), an instance for printing formulas with its function, three
  propositional metatheorems, the check theorem that pins one of them, and a general classical
  model. Details: [docs/VERIFICATION.md](docs/VERIFICATION.md).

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
lake env lean AllAxioms.lean    # names under PM, and derivations under other names; counts those set apart, lists the other axiom users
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
| `PM/WithoutRed/` | which propositions of ✱12–✱25 and ✱30–✱38 need the axiom of reducibility ([docs/REDUCIBILITY_MAP.md](docs/REDUCIBILITY_MAP.md), [docs/REDUCIBILITY_MAP_RELATIONS.md](docs/REDUCIBILITY_MAP_RELATIONS.md)), and at the lowest types those of ✱40–✱81 ([docs/REDUCIBILITY_MAP_40_TO_81.md](docs/REDUCIBILITY_MAP_40_TO_81.md)) and what those of ✱30–✱81 come to ([docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md](docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md)); mathematical induction without it ([docs/MATHEMATICAL_INDUCTION.md](docs/MATHEMATICAL_INDUCTION.md), [docs/APPENDIX_B_INDUCTION.md](docs/APPENDIX_B_INDUCTION.md)); whether ✱73·88 needs it ([docs/SCHROEDER_BERNSTEIN.md](docs/SCHROEDER_BERNSTEIN.md)); what some propositions say of it if they are asserted for all types ([docs/REDUCIBILITY_AT_ALL_TYPES.md](docs/REDUCIBILITY_AT_ALL_TYPES.md)) |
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
  ✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97 were also read against scans of the 1910 print, as were some single places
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

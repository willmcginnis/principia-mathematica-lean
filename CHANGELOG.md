# Changelog

Coverage and semantic changes, newest first, from the git history. Commit hashes are given where a change is
one commit. Current counts are in [docs/PROGRESS.md](docs/PROGRESS.md), and the counts at each dated release
in [docs/HISTORY.md](docs/HISTORY.md).

Releases carry a version from 1.0.0 on; the entries before it are dated only. It is the version of this
record, not of the export names, which [docs/VERSIONING.md](docs/VERSIONING.md) numbers separately: **major**
when a claim is withdrawn, **minor** for new results (new figures, rows or pages), **patch** for wording that
changes no figure and no claim; a change to layout alone, with nothing withdrawn, is minor if it adds a page
and a patch otherwise. The latest version and its date are also in [CITATION.cff](CITATION.cff).

## 16.1.0 — 2026-12-26

Four new pages ask what *Principia* loses without the axiom of reducibility. Leave ✱12·1 and ✱12·11 out, and grant only that the functions
which we read as predicative are *given*, that is, that each agrees with a predicative function. Then the Schröder-Bernstein theorem, ✱73·88,
is not a theorem for the relations of which PM's (∃R) speaks. Of 1,168 propositions of ✱40 to ✱81, at the lowest types, 743 remain theorems
and 397 do not. The other 28 hold on our reading of p. 56 and fail on that of p. 57. Of 1,649 numbered assertions of ✱30 to ✱81, 439 are not
theorems at these types on our reading of p. 57, and 411 on that of p. 56. In any system granting at least the corresponding rule, the 411 are
all theorems if and only if two relative products are given; the 439, if and only if these and similarity are. Eleven of them we take in a
special case: for x ♀ y we take only x, y and a fixed individual as values. And if ✱34·1 is asserted at all compatible types, and predicative
means what p. 56 says, it gives back ✱12·11 for functions of any given order. There we grant a predicative function for every family of
formulas within the bound of order, even for families that PM could not write.

All this is about our reconstruction of PM's system. That what is predicative is a value of φ! is our rule; PM does not state it as a
general one. Functions have one or two arguments here. PM has the axiom, and none of this is an objection to it. No numbered proposition is
added, none changes, and nothing is withdrawn.

### The Schröder-Bernstein theorem without the axiom

- **✱73·88** ([docs/SCHROEDER_BERNSTEIN.md](docs/SCHROEDER_BERNSTEIN.md)). PM proves it with the axiom. Without it the answer depends on the
  orders of the correlating relations, and on how "R correlates α with β" is said. For predicative classes of individuals and predicative
  relations ✱73·88 is a theorem of none of our three systems. For given predicative correlations, one of the second order can be written
  down, with "correlates" written out. If the given ones are of the second order, there need be none of the second; from the third order on
  the given order suffices.
- **PM's signs of 1910.** Keep "R ∈ 1 → 1 . α = D‘R . β = ᗡ‘R" as it is defined, and let a relation of higher order stand for R. Then ✱73·88
  is a theorem for no order. This comes from ✱21·01 and not from the theorem, and that such a relation may stand there is our extension of
  the question.
- **Russell on similarity.** In a draft for the second edition he writes that two classes may have a correlative of the second order and none
  of the first, "or of the third but not the second order, and so on". For each n ≥ 1 our reconstruction has a structure in which two classes
  have a correlation of order n + 1 and none of order n or lower. Leon Chwistek proved a ✱73·88 without the axiom in 1924–25, in his own
  theory of types.

### Which propositions of ✱40 to ✱81 need the axiom, and what brings them back

- **The map** ([docs/REDUCIBILITY_MAP_40_TO_81.md](docs/REDUCIBILITY_MAP_40_TO_81.md)). It has ✱40 to ✱43, ✱50 to ✱56, ✱60 to ✱62, ✱70 to ✱74, ✱80
  and ✱81, with individuals for PM's terms and predicative letters. 743 of the 1,168 are theorems without ✱12·1 and ✱12·11, and 397 are not. The
  other 28, all of ✱73, fail on our reading of p. 57 with functions of one and two arguments, and hold on that of p. 56. 467 of the 743
  mention identity as a relation, when PM's definitions are written out. If identity between individuals is granted, at least 977 are theorems.
- **What brings them back** ([docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md](docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md)). Of the 1,649 numbered
  assertions of ✱30 to ✱81 that we formalize, 439 are not theorems without the axiom on our reading of p. 57, and 411 on that of p. 56. The 411
  are all theorems if and only if two relative products are given: P | Q through relations between individuals, and the same one type up. All
  439 are theorems exactly when both products and "sm" between classes of individuals are given; "sm" does not follow from the products.
  ✱73·88 follows from the first product alone. For eleven of the 439 we take only x, y and a fixed individual as values of x ♀ y; none of
  PM's examples on p. 311 is of this kind. Three of the 1,200 other theorems without the axiom, ✱38·22, ✱38·23 and ✱38·3, are proved here
  under a condition on the supply and renaming of letters. Of higher types this says nothing.
- **R∗ and the powers of a relation.** For a predicative relation R between individuals, R∗, Pot‘R, Potid‘R, R_po and R_ts, in PM's own signs,
  are given if two sums of relations are given (`PM/WithoutRed/TwoSteps/Signs.lean`). The two products imply these sums.

### If propositions are asserted for all types

- **By order** ([docs/REDUCIBILITY_AT_ALL_TYPES.md](docs/REDUCIBILITY_AT_ALL_TYPES.md)). If "predicative" goes by order (p. 56), ✱34·1, on the
  relative product, is equivalent to ✱12·11 for functions of any given order, and gives ✱12·1 too. We prove this granting
  a predicative function for every family of formulas within the bound of order.
- **By matrices.** If it means a matrix (✱12), ✱32·11, ✱33·11, ✱33·111, ✱34·1 and ✱42·12 together give the form of both axioms for individuals, for
  formulas built from membership, relations applied and identity. The five do not give reducibility for an
  arbitrary second-order function letter.
- **Whose idea it is.** For classes, with predicative union in place of the relative product, the first result is in substance due to Marcel
  Crabbé (1976 and 1978); M. Randall Holmes (2023) states it in terms close to ours. The proof by matrices uses the method of von Neumann, Bernays and Gödel.

### For those who run the checks

- **Declarations of listed files may now use Lean's axioms, and are counted apart.** 1,174 declarations in the files listed in
  `tests/structure_files.txt` do. They include lemmas about structures whose proofs a program uses as patterns for axiom-free derivations. A
  declaration whose statement speaks of a derivation gets no such leave (`Checks/StructureFiles.lean`), and the 40 others that use an axiom are
  those of before.
- **A checker with a proof of its own says yes to 8,482 of the 8,531 theorems of release 14.0.0**, with ten times the usual budget, at the bound
  4, and with structure eta added to con-leche's published proof fragment; without that rule, to 8,465. All 2,214 numbered propositions which that
  release proves are among both. This is a result of the companion project proof-checking-across-foundations; docs/VERIFICATION.md has its limits.
  It declined two generated helpers, `check_table_kinds63._proof_1_1` and `check_table_kinds64._proof_1_1`. The checks that they belong to, in
  PM/Types/Star63To65.lean, are now made in pieces.
- **New programs.** `scripts/reducibility_map/map_40_to_81.py --check` has Lean find the theorem behind each verdict of
  `data/reducibility_map_40_to_81.json` again, and compares its statement with the library's own. `lowest_types_count.py` and `to_star81_count.py`,
  beside it, make the counts of the page on ✱30 to ✱81 from the ledgers, the maps and the Lean files.

<details><summary>Figures measured again: build, axioms, kernel</summary>

With the figure of 16.0.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 528 build
jobs (255); 17215 names in AxiomCheck.lean (12240), 17208 of them with no axioms (12233), and the same 7 others; 34304 declarations
(22062) and 2243 private ones (242) in AllAxioms.lean, of which 1,174 in the listed files use an axiom (none), and the same 40
others. Declarations that are not PM propositions and use comprehension: 4948 (1601). The kernel census has 11520 derivation
theorems (6653), which with all that they use are 17132 declarations (11174); 83 of these use a constant at a universe level above
`Type` (74). All nine are from PM/WithoutRed/. Of the new names in AxiomCheck.lean, only `all_pieces` in PM/Types/Star63To65.lean is
from elsewhere. The counts of RedCheck.lean for PM propositions, of StyleCheck.lean, of the ledgers and of the statement mutation are unchanged, and so are the features of the kernel that the census lists.

</details>

## 16.0.0 — 2026-12-25

Every chapter of Volume I but ✱63 to ✱65 is now represented. 3,090 of the volume's 3,235 numbered assertions are proved in the main
system; the last release had 2,214. Of the 145 that are left, 115 are in ✱63 to ✱65 and the same 30 in Part I.
The proofs are subject to restrictions of type, to premises that PM does not print, and to corrections of the print. New are ✱74, ✱80 to
✱85, ✱88 and ✱90 to ✱97 (pp. 490–568 and 576–666): 876 numbered propositions, all proved, and seven that PM asserts without a number.

20 statements of earlier chapters said less than the page. Eight are widened, and twelve have a wider theorem beside them. One claim is
withdrawn, that three corrections of the 1910 print are our own.

### Withdrawn

- **That we correct ✱43·491, ✱55·35 and ✱56·261** (README.md, docs/PROGRESS.md, docs/PRINCIPLES.md, docs/FIDELITY.md,
  docs/ARCHITECTURE.md and the 11.0.0 entry below). The corrections are the second edition's. For ✱43·491 we had noted that it prints β, where the first has α, and
  still called the correction our own. Linsky (2011, p. 25) has that change among those that Alfred Boskovitz suggested. This
  withdrawal changes no Lean statement.

### Selections, the multiplicative axiom, and inductive relations

- **✱74** collects propositions on one-many and many-one relations with limited fields.
- **✱80 to ✱85, selections.** A selection from a class of classes picks one member from each. ✱85·44 is the source, as PM says, of
  the associative law of cardinal multiplication.
- **✱88, the multiplicative axiom.** An equivalent form of it is that there is a selection from every class of mutually exclusive
  classes that are not null (✱88·32). PM does not assume it, and neither do we. Where it is needed it stands as a hypothesis in the
  formula. PM proves other statements equivalent to it, among them Zermelo's axiom (✱88·33). The equivalences are proved here as
  schemata, with the types that each direction needs.
- **✱90 to ✱92, the ancestral relation and the powers of a relation.** Here is mathematical induction without numbers (✱90·112). It
  requires that identical things have equivalent φ.
- **✱93 to ✱95, generations.** They lead to a second proof of the Schröder-Bernstein theorem, which PM calls "essentially the same
  as Bernstein's" (p. 618). We prove the two formulas with which PM ends it (p. 636).
- **✱96 and ✱97** describe the descendants of a term under a many-one relation, and the families in the field of a relation, which
  divide it if the relation is one-one.
- **Premises that PM does not print.** 322 of the 883 new propositions have one; one of the 322 is without a number. Mostly it says
  that a class or a relation is given by a predicative function, which PM holds of all of them by the axiom of reducibility. Where
  the letters stand for terms, classes of terms and relations between terms, such a premise is a theorem. For each letter that has
  one an example shows that it cannot simply be left out here ([docs/FIDELITY.md](docs/FIDELITY.md#conditions-that-pm-does-not-print)).

### 42 cases in the print of 1910

- **What they are.** On the readings and hypotheses given in [docs/FIDELITY.md](docs/FIDELITY.md#what-the-proofs-found-in-the-text), 23
  statements of Volume I are false as printed, and 17 other demonstrations contain a false line. At ✱34·6 a step fails, taken alone.
  At ✱34·12 the braces lack z, and the equality fails if it is read as constant in z. Lean gives counterexamples under these
  readings and hypotheses (PM/AsPrinted.lean, PM/AsPrinted90.lean and the chapter files). We claim neither priority nor
  completeness for this list.
- **Who corrects them.** The authors' errata correct twelve. The second edition corrects fifteen more, strikes one out, and changes
  ✱14·111 in the wrong place. Thirteen stand in both editions, among them the statements ✱34·12, ✱82·41, ✱82·411 and ✱85·72. Linsky
  (2011, pp. 25 and 26) lists eleven of the fifteen, and the one struck out, among the suggestions that Alfred Boskovitz sent to
  Russell in 1923.
- **Some need infinitely many things.** Six of the false statements, ✱95·42 to ✱95·45 and ✱95·62, can fail only where there are
  infinitely many things of some type. PM does not assert that, so the refutation has a hypothesis: that there is a relation such as
  that of n + 1 to n. ✱74·511 is false where the types on the two sides are one, and without meaning where they are not.
- **✱14·111.** The note at the theorem now says that the print itself has "x = c" twice in the last line of the proof (p. 184), and that
  the line is false so. Before, it spoke of the transcription only.
- **Corrected for another reason** are four more of the new propositions. ✱81·23, ✱84·422 and ✱93·31 have no meaning as printed, and
  the hypothesis of ✱95·46 can never hold; ✱95·47, ✱95·471, ✱95·51 and ✱95·511 have the same hypothesis. The authors correct ✱81·23 in
  their errata, and the second edition has the other three. It corrects ✱84·422 as Boskovitz suggested (Linsky 2011, p. 25).

### Statements that said less than the page

- **How they were found.** We had the 1,470 numbered propositions of ✱30 to ✱38, ✱40 to ✱43, ✱50 to ✱56, ✱60 to ✱62 and ✱70 to ✱73 written
  a second time by another AI model, and compared the two in Lean. For 1,355 of them the two now have the same formula after definitions
  and proved conditions are supplied. [docs/VERIFICATION.md](docs/VERIFICATION.md#the-statements-written-twice) says what the other model
  had seen of our work, and what the comparison shows. ✱74 and the chapters after it are not in it.
- **What was wrong.** In 20 ours covered fewer types than the page allows, or had a premise stronger than is needed. None of
  these twenty previously proved statements was false.
- **Eight are now proved in a wider form, under their numbers.** ✱33·29 now allows the three types the print leaves open, reading the
  first two Λ as null relations. ✱54·44, ✱54·441, ✱54·442, ✱54·443, ✱54·45, ✱54·451 and ✱54·452 keep conditions that the page does not
  print, and the one on φ is now weaker: φ need only have equivalent values at identical pairs, at the pairs that they name.
  Counter-models show that each of these premises on φ is needed, one for each pair.
- **Twelve keep their form, and still say less than the page.** A second theorem beside each has the wider one: ✱33·28, ✱35·93, ✱35·931,
  ✱35·94, ✱35·941, ✱37·71, ✱37·711, ✱37·712, ✱37·713, ✱38·31, ✱50·76 and ✱50·761. In seven of them the wider theorem is given something of
  a further type, and the numbered one is not, so that neither has the other for a case. The other five follow from the wider form. They
  keep theirs because the map of what needs the axiom of reducibility (docs/REDUCIBILITY_MAP_RELATIONS.md) refers to them as they are.

### For those who run the checks

- **The comparison can be run again**: `python3 scripts/second_statement.py --check`, a new step of `scripts/release_check.sh`. The other
  model's statements are in Checks/SecondStatement/.
- **The mutation run is faster from ✱9 on**, where it tests by compiled code whether a changed formula is a tautology by its
  propositional form. That test sorts the changed formulas, and no verdict rests on it.
- **What the ledgers record** is said in the new chapters as in the others: they compare citations, and they and the comments describe
  some differences of steps. A new test, `tests/test_ledger_lines_in_helpers.py`, finds a row that calls a citation unused where a lemma
  of ours has its lines.
- In the history of releases (docs/HISTORY.md) the newest release keeps its commit once CHANGELOG.md has an entry for the next one, and
  `scripts/progress.py --check` reports a new dated heading absent from the measured commit (`scripts/progress.py` 1.7.0).
- `tests/test_premise_counts.py` counts the propositions with a premise that PM does not print from the Lean statements, and
  compares docs/PROGRESS.md with that. `tests/test_record_version.py` now also checks that CITATION.cff has its fields.
- Changed or removed statements: `PM.not_coupleGives_markTurned`, `PM.not_qthm_star54_441_without_ext_first_x`,
  `PM.not_qthm_star54_441_without_ext_first_y`, `PM.not_qthm_star54_441_without_ext_second`,
  `PM.not_qthm_star54_442_without_ext_first_x`, `PM.not_qthm_star54_442_without_ext_first_y`,
  `PM.not_qthm_star54_442_without_ext_second`, `PM.not_qthm_star54_443_without_ext_first_x`,
  `PM.not_qthm_star54_443_without_ext_first_y`, `PM.not_qthm_star54_443_without_ext_second`,
  `PM.not_qthm_star54_44_without_ext_first_x`, `PM.not_qthm_star54_44_without_ext_first_y`,
  `PM.not_qthm_star54_44_without_ext_second`, `PM.not_qthm_star54_451_without_ext_first_x`,
  `PM.not_qthm_star54_451_without_ext_first_y`, `PM.not_qthm_star54_451_without_ext_second`,
  `PM.not_qthm_star54_452_without_ext_first_x`, `PM.not_qthm_star54_452_without_ext_first_y`,
  `PM.not_qthm_star54_452_without_ext_second`, `PM.not_qthm_star54_45_without_ext_first_x`,
  `PM.not_qthm_star54_45_without_ext_first_y`, `PM.not_qthm_star54_45_without_ext_second`, `PM.q33_29`, `PM.q54_44`, `PM.q54_441`,
  `PM.q54_442`, `PM.q54_443`, `PM.q54_45`, `PM.q54_451`, `PM.q54_452`.

<details><summary>Figures measured again: build, axioms, kernel</summary>

With the figure of 15.0.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md, docs/KERNEL_CENSUS.md and
docs/STATEMENT_MUTATION.md have them. 255 build jobs (212); 12240 names in AxiomCheck.lean (9970), 12233 of them with no axioms
(9963), and the same 7 others; 22062 declarations (19677) and 242 private ones (191) in AllAxioms.lean, of which the same 40 use an
axiom. RedCheck.lean counts 3123 PM propositions (2240), 2748 of which use the axiom of reducibility (1866), and none disagrees with
its signature; StyleCheck.lean passes all 3123. Declarations that are not PM propositions and use comprehension: 1601 (1175), the
new ones all counter-models. The ledgers from ✱11 on have 2858 rows (1982). The statement mutation covers 37,009 changed formulas of
3,345 statements (26,284 of 2,469); those of the new chapters, and of ✱33, ✱34, ✱35, ✱38 and ✱54 with their changed files, were
tested apart. The kernel census has 6653 derivation theorems (4997), which with all that they use are 11174 declarations (9383). The
ratchet of the census is unchanged: the same features of the kernel, and the same 74 declarations at a universe level above `Type`.

</details>

## 15.0.0 — 2026-12-25

Withdrawn are claims about how closely our proofs of ✱2–✱5 follow PM's, and our claim that PM takes its two definitions of
"predicative" to agree. They stand first below.

What survives without reducibility depends on what counts as a predicative function. Without the axioms of reducibility, 135
of the 471 propositions of ✱30–✱38 examined here remain theorems in our system for ✱12, 457 in our system for the
Introduction, and 220 on our reconstruction. Of 36 selected propositions on identity and descriptions, 22 survive if, in the
axiom's place, only the simplest formulas are granted an equivalent predicative function (*comprehension at the lowest
order*). With their function letters of no stated order, each of the remaining 14 is then equivalent, as a general
statement, to ✱13·101: if x = y, what holds of x holds of y. Of nine on classes, six survive. No further numbered
proposition is added to the Lean library, and no statement of one changes.

### Withdrawn

- **What our public cards say of our proofs of ✱2–✱5.** Every explanation on our 188 cards on Prove2Me for the numbered
  propositions of ✱2–✱5 said that the derivation follows PM's demonstration (85) or replays it (103). The ledgers establish
  neither: they compare citations. 72 of the explanations also listed PM's citations by number and said that the derivation
  uses exactly these. 22 of these derivations differ from the numbers on their own cards. PM gives the names Simp, Syll and
  Transp to several propositions each. If such a name counts as one citation, four still differ: ✱2·36 omits Syll, ✱3·45
  omits Id, ✱4·63 omits ✱4·62 and ✱4·11, and ✱2·4 adds ✱2·05, tacitly. The cards for ✱2·53 and ✱3·24 each say of two
  propositions that PM does not cite them, though PM does. Eleven explanations also say that there is no PM proof to follow.
  PM prints a demonstration for every one (docs/FIDELITY.md lists the eleven); our transcription program had missed them.
  We also denied citations that PM prints: ✱3·27 in ✱4·7, ✱3·26 in ✱4·71, and both ✱3·26 and ✱3·27 in ✱5·16 and ✱5·75.
  Future exports will say what PM cites, which citations the derivation uses, what it adds and what PM leaves tacit. This
  release leaves the public cards unchanged ([docs/EXPORT_LOG.md](docs/EXPORT_LOG.md)).
- **What our own pages said of the same proofs.** We counted 177 proofs of ✱2–✱5 as following PM's
  (docs/FORMALIZATION_COMPARISON.md). The ledgers do not establish that. We said that all 48 proofs with an added
  proposition were written from PM's proof (docs/FIDELITY.md). 39 were written from PM's demonstration or hint; a search
  found the other nine. Of the 140 without one we said that they use only the propositions PM cites. Many of them also use
  steps that PM leaves tacit. And we said that the ledgers record every difference of steps, and give a reason for each
  added proposition (docs/FIDELITY.md, docs/PRINCIPLES.md, README.md). No ledger records every difference of
  steps, and the first ledger of ✱2–✱5 gives no reasons.
- **That PM takes its two definitions of "predicative" (pp. 56 and 172) to agree** (docs/PM_CLAIMS.md, row B4; README.md;
  docs/PRINCIPLES.md). We had said that PM takes them to agree and that they do not agree. PM's Preface says that the
  explanation of types in the Introduction "differs slightly" from that in ✱12, which "is stricter" (p. viii). In Lean the
  two definitions do differ, and the later is the stricter; with the axioms the two give the same theorems, as we had said.
  The row is now "partly checked"; it was "does not hold as stated".

### The map of ✱30 to ✱38: all 471 propositions decided, on three readings of "predicative"

[docs/REDUCIBILITY_MAP_RELATIONS.md](docs/REDUCIBILITY_MAP_RELATIONS.md) asks which of the 471 propositions of ✱30 to ✱38 whose
proofs here use the axioms of reducibility are theorems without them. All 471 are decided in our systems. The answer depends on what a
predicative function is. If it is a matrix, as PM has it in ✱12, 135 are theorems without either axiom. On PM's account in the
Introduction 457 are, and on a reading that we reconstruct from ✱12, 220. PM's Preface says that the explanation of types in ✱12 is the
one assumed in the rest of the book (p. viii). Even the law that x belongs to the domain of R just when x bears R to something (✱33·13)
is a theorem on the Introduction's account alone.

This is about our systems. In place of the axioms they grant that the formulas of a stated collection agree with predicative
functions. PM states no such rule, and which formulas belong to the collection is in part our choice. The propositions are taken with
individuals for PM's terms, and a variable for a predicative function in place of each letter for a class or a relation.

| What a predicative function is | First count: not theorems | Theorems | Second count: not theorems | Theorems | Before, by the first count: not theorems, theorems, no result |
|---|---|---|---|---|---|
| 1. a matrix (PM in ✱12, p. 172) | 336 | 135 | 297 | 174 | 244, 113, 114 |
| 2. for individuals a first-order function, and for other arguments a matrix (our reconstruction from pp. 171 and 174) | 251 | 220 | 230 | 241 | 202, 114, 155 |
| 3. a function whose apparent variables its arguments presuppose (PM in the Introduction, p. 57) | 14 | 457 | none | | 14, 454, 3 |

- **The second count** grants more, above all statements F!{x̂(xRy)} about classes and relations of individuals. If F! and R! are
  matrices, F!(R!(x̂, y)) is one in y by the definition on p. 169. An argument in our systems is always a letter, so that we cannot
  write this application. For the second count we grant the statement about the class instead. Then 39 of the 336 are theorems, and 21 of
  the 251; ✱33·51, x ∈ C‘R . ≡ . xFR, is one of the 21. The statement is not the function: if functions of individuals may be arguments
  and these statements are not granted, ✱37·712 and ✱37·713 are not theorems on the first two readings (`not_37_712_functions_only`,
  `not_37_713_functions_only`). For the other 37 of the 39 this has not been asked.
- **✱38.** Throughout ✱38, including ✱38·2, the operation is one on individuals, and must exist and preserve identity in each argument.
  With this condition ✱38·2 is a theorem on the first reading, by either count, for either supply of letters for individuals that the
  page describes (`matrices_38_2`). Release 13.0.0 withdrew the claim that it is not; the refutation at an operation without the
  condition stands (`not_38_2_individuals`). For such an operation ✱38·2 was still counted among the 244. ✱38·22, ✱38·23 and ✱38·3 are
  theorems on the third reading for predicative class letters and either supply of individual letters (`pred_38_22`, `pred_38_23`,
  `pred_38_3`). ✱38·1 fails on each reading, but for ∩ between predicative classes of individuals it is a theorem on the third
  (`inter_38_1`).
- **The page** has two parts: one for readers of PM, and one, "Exactly what is granted", with each condition on a system once, beside
  its definition in Lean.
- Each S or N has a theorem. The program compares its hypotheses with the table, including what four proofs of ✱38 ask of the letters for
  individuals. It stops if the words of a condition, or its definition in Lean, have changed since a reader last compared them.
- Still without a result are 204 cells of the other four columns, 352 before: for letters for any function, and where nothing is
  granted.
- **Lean.** 29 new modules in PM/WithoutRed/. None of the new theorems uses an axiom of Lean.
- **Statements that change.** Of the 86 changed statements under `Exchange`, 79 take the new Boolean parameter. `evens`, `evens_sub`,
  `holds_evens`, `no_context`, `no_evens`, `no_some_even` and `odd_of_even` use its old setting, `true`. Eighteen refutations by this
  structure have a weaker hypothesis, `FirstOrderOnly` in place of `IndividualsOnly`, and `eps_isImg` has `Low false` in place of
  `Presupposes .individuals`. So each of these nineteen says more than before. No name is gone, and none of them is an exported name.
- Changed or removed statements: `PM.WithoutRed.Exchange.*`, `PM.WithoutRed.eps_isImg`, `PM.WithoutRed.fails_37_351`,
  `PM.WithoutRed.fails_37_354`, `PM.WithoutRed.fails_38_1`, `PM.WithoutRed.fails_38_101`, `PM.WithoutRed.fails_38_11`,
  `PM.WithoutRed.fails_38_12`, `PM.WithoutRed.fails_38_13`, `PM.WithoutRed.fails_38_131`, `PM.WithoutRed.fails_38_21`,
  `PM.WithoutRed.fails_38_22_class`, `PM.WithoutRed.fails_38_22_first`, `PM.WithoutRed.fails_38_23_class`,
  `PM.WithoutRed.fails_38_23_first`, `PM.WithoutRed.fails_38_24`, `PM.WithoutRed.fails_38_2_class`,
  `PM.WithoutRed.fails_38_3_first`, `PM.WithoutRed.not_12_1_img`, `PM.WithoutRed.not_33_13_to_functions`.

### Identity, descriptions and classes: propositions of ✱13, ✱14 and ✱20

- **Identity and descriptions without the axiom of reducibility, one proposition at a time**
  ([docs/PM_RAMIFIED.md](docs/PM_RAMIFIED.md)). Of 36 selected propositions of ✱13 and ✱14, 22 can still be proved when
  *comprehension at the lowest order* replaces the axiom: a formula built from predicative functions of individuals, with
  no quantifier over functions, is formally equivalent to a predicative function. The other 14 cannot be proved so. What
  they have in common is ✱13·101, x = y . ⊃ . ψx ⊃ ψy: assumed of every function, each of them gives it, and it gives
  all 14. PM says that the axiom's use in the theory of identity "is embodied in the proof of ✱13·101" (p. 175).
  - This is about letters for functions of no stated order. Where the letters stand for formulas built from predicative
    functions of individuals by ∼, ∨ and quantifiers over individuals and over such functions of one individual, all 14
    can be proved, by an induction that is in words and that no program checks.
  - The file `metamath/pm-ramified-compr.mm` proves six of nine selected propositions of ✱20, on classes. ✱20·3, ✱20·5 and
    ✱20·12 each give ✱13·101 when assumed for every function. Even with ✱13·101 added, none follows (by an infinite structure,
    in words).
  - PM proves ✱14·17 and ✱14·171 by the axiom. They are among the 22.
  - `metamath/pm-ramified.mm` now proves all 45, with the axiom, and `metamath/pm-ramified-compr.mm` the 28, with
    comprehension in its place. Three independent programs check both files. The 17 are refuted by a structure of two
    individuals in which every assumption is true and each of them is false. A program expands the 45 proofs in the first
    file and 27 in the second from outlines written for these files; they do not follow PM's steps. The second file's
    proof of ✱13·15, which it had before, is written from Lean.

### The proofs of ✱2–✱5, and what others have checked

- **What the ledgers of ✱2–✱5 record.** The first ledger now has the used and unused citations of its 103 proofs in
  `PM/Replay.lean`, and both ledgers have PM's citations of propositions by name or number, without definitions and the
  rules ✱1·1, ✱1·11 and ✱3·03. In the present first ledger ten of the 103 proofs omit a citation, and six use none.
  docs/FIDELITY.md says what "use" means here, and four rows of the second ledger now list what their proofs use through a
  derived rule. A test compares both ledgers with the proofs, and the text of each explanation with one that was read
  against PM's text.
- **Four results of the companion project** proof-checking-across-foundations are in docs/VERIFICATION.md, with their limits.
  Its checker, with ten times its usual work budget, says yes to one file with 7,848 of the 7,908 theorems of our release
  13.0.0, among them all 2,026 numbered propositions that it proves. The 28 numbered propositions of ✱9 are derived again from
  checked certificates, under the definitions as printed. The export of release 3.0.0 is accepted by three checkers. And for ✱2
  and ✱54 of release 11.0.0 Lean's own kernel has checked a proof that lists of their declarations pass the rules of one of
  these checkers.
- **A link to the companion board replaces the old list of 23 tasks** in data/roadmap.json and docs/ROADMAP.md, and the two
  milestones are gone from the README and the charts. What this repository has done of those checks stays listed, and the prior
  work found for them is linked. `roadmap_chart.py` 4.0.0, `render.py` 1.5.0, `charts.py` 1.3.0.
- **The Metamath files of ✱1–✱5 are made again**, since comments of `PM/Replay.lean` changed. No theorem, axiom or proof in them
  does.

<details><summary>Figures measured again: build, axioms, kernel</summary>

With the figure of 14.2.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 212 build jobs
(183); 9970 names in AxiomCheck.lean (8562), 9963 of them with no axioms (8555), and the same 7 others; 19677 declarations (16216) and
191 private ones (185) in AllAxioms.lean, of which the same 40 use an axiom. Declarations that are not PM propositions and use
comprehension: 1175 (809). The kernel census has 4997 derivation theorems (4819), which with all that they use are 9383 declarations
(8872). The increase is all from the map of ✱30 to ✱38. The other counts of RedCheck.lean, and those of StyleCheck.lean and the ledgers,
are unchanged, and so are the 74 declarations, among the derivation theorems and what they use, that use a constant at a universe level
above `Type`.

</details>

## 14.2.0 — 2026-12-25

Two results that add no proved proposition to the count. The first is about Appendix B of the second edition (1925), where Russell argues
that mathematical induction can do without the axiom of reducibility. The second is about PM's count of types in ✱63. No released Lean
statement changes, and no released claim is withdrawn.

**Mathematical induction without the axiom of reducibility, in a grammar that some find in Appendix B.**

- **Three systems of ours in which a function of classes takes classes of every order**
  ([docs/APPENDIX_B_INDUCTION.md](docs/APPENDIX_B_INDUCTION.md)). By Bernard Linsky's account (2011) others find such a grammar in the second
  edition. None of the systems is put forward as Russell's, and none has ✱12·1. Lean has checked, for relations of the first order between
  individuals:
  - The larger system grants ✱13·101 at every type. In it R∗ₘ gives induction for the properties of every order, for every m from 2 up
    (`sysAll_ind`). ✱12·1 is not a theorem of it (`sysAll_not_red`).
  - In the smaller system, which grants ✱13·101 for individuals alone, no order is enough (`not_ind`).
  - The third adds induction by R∗ₘ to the smaller system, for every m from 2 up. Even then ✱13·101 for functions of classes does not
    follow, when the class put as argument is of higher order than the functions (`not_p13_101`).
- **What may be known already.** That induction can be proved in such a grammar is not new: by Linsky's account Gregory Landini proved it in
  1996, by a stronger principle. We have read neither Hazen (2004) nor Hazen and Davoren (2000), and do not know whether either paper
  contains our positive result for the larger system or our negative result for the smaller.
- **What is not answered.** Which rules Russell intended. If the index on the variable under the ^ on pp. 650 and 653 confines membership to
  one order, the grammar here does not render those definitions. Nothing is proved about the natural numbers.
- **The page also has** what each system does with what the second edition says of unions of classes, of Cantor's argument, of extensionality
  and of the implication (A), with the places.

**Type indices with ι, s and Cl (✱63, pp. 419 to 428).** PM counts the unit class ι'x one type up and the sum s'κ one type down (p. 420), and
gives t'x = t₀'ι'x and t'α = t₀'Cl'α = Cl't₀'α, with Cl'α for the class of the sub-classes of α (p. 405).
[docs/TYPE_INDICES.md](docs/TYPE_INDICES.md) now treats whole rows of these signs and t, t₀ and t₁, such as Cl't₁'κ
(`PM/Types/RowsOfSigns.lean`, `PM/Types/RowsCompared.lean`).

- **At which types a row can be read.** For the types ι counts as t, s as t₁ and Cl as t't₀, so that the count for rows of t, t₀ and t₁ gives
  the answer.
- **What a row before a letter stands for.** Strike out each s'ι and s'Cl (✱53·02, ✱60·5), beginning next to the letter. If nothing is left,
  the row stands for the letter itself. If t, t₀ or t₁ then comes first after any s and Cl, it stands for the type whose index is its sum.
  Both hold wherever the row can be read, for all admissible values of the letters, in every system with ✱12·1 and ✱12·11. Every other row
  stands neither for the letter nor for a row of t, t₀ and t₁: if the identity can be read somewhere, it is not a theorem at all the types
  at which it can be read, even if there is something of every type. General identities are meant, not agreement at one value of the letter.
- **Ten more propositions of ✱63 are cases**: ·101, ·31, ·32, ·34, ·61, ·65, ·66, ·661, ·67 and ·68. In four of them the two sides require
  different depths. In ✱63·67, Cl't₁'κ = t₀'κ, the left side can be read only if κ is a class of classes, the right side if κ is any class;
  in ✱63·68 each side asks for one more. PM's letter κ does not say so. Its proofs meet the requirement of the identity as a whole.
- **ι'α and t'α.** For a class α, ι'α = t'α is refuted for all admissible values, in every system with ✱12·1 and ✱12·11, if there is
  something of the type of the members of α.
- **∃! and E! before a row.** When such a formula can be read is settled for every sign x, with a ruling of ours on which signs count as
  descriptions. PM's E!(x ♀ y) of p. 311 is left out there; `PM/Star38.lean` has it.
- Claim B18 stays "partly checked". Of the 64 propositions of ✱63 in the table, 14 are now left out in place of 24; the six with a general
  φ or f are treated separately. No proposition of ✱63 is counted as proved by this. When two rows stand for the same, if neither is one
  of PM's types or the letter, is not settled.

<details><summary>Figures measured again: build, axioms, kernel</summary>

With the figure of 14.1.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 183 build jobs (168);
8562 names in AxiomCheck.lean (8075), 8555 of them with no axioms (8068), and the same 7 others; 16216 declarations (14660) and 185 private
ones (181) in AllAxioms.lean, of which the same 40 use an axiom. The kernel census has 4819 derivation theorems (4814), which with all that
they use are 8872 declarations (8867). The five more are about type indices; the files on Appendix B have a calculus of their own. The counts
of RedCheck.lean, StyleCheck.lean and the ledgers are unchanged, and so are the 74 declarations, among the
derivation theorems and what they use, that use a constant at a universe level above `Type`.

</details>

## 14.1.0 — 2026-12-25

Mathematical induction without the axiom of reducibility. In the second edition (1925) Russell argues that induction can do without the
axiom if R∗ is defined with classes of the fifth order. In two systems that lack the axiom no order is enough. No released Lean
statement changes, and no released claim is withdrawn.

- **No order of classes is enough for induction in the two systems** ([docs/MATHEMATICAL_INDUCTION.md](docs/MATHEMATICAL_INDUCTION.md)).
  They have the types of the first edition (1910), and neither ✱12·1 nor ✱12·11. In the axiom's place three things are granted:
  comprehension by orders, which PM does not state, ✱13·101 for functions of every order, and extensionality within a type. Lean has checked
  of both, for relations between individuals:
  - Russell's R∗₍₃₊ₘ₎ = R∗₃ for relations that are one-many or many-one (✱89·29) and R∗₍₅₊ₘ₎ = R∗₅ (✱89·33) are not theorems for any m above
    0, and ✱89·34, induction by R∗₅, is not one for the properties of any higher order. That is so whatever numbers stand for 3 and 5
    (`own_not_89`, `s55_not_89`). With ✱12·1 and ✱12·11 added all three are theorems (`p89_29_red`, `p89_33_red`, `p89_34_red`).
  - No single formula T(R, x, y) with just these three free variables, written out by ∼, ∨ and quantifiers of any order, has both of these
    as theorems when put for xR∗y: that what is reached from x, for x in the field of R, contains x and is closed under R; and induction
    for the properties of every order (`no_formula`).
- **What this depends on.** The systems differ on whether, once φ!ẑ has a value, some predicative function of x has the same values as
  F!(φ!ẑ, x), of which PM speaks on pp. 55, 56 and 172. With comprehension by orders for functions of one and of two arguments, to grant
  this of every F!(φ!ẑ, x), for φ of every order, is to have ✱12·1 for the function variables of x of every order
  (`red_of_predicative_grant`). In the widest system of [docs/REDUCIBILITY_MAP.md](docs/REDUCIBILITY_MAP.md), with the three grants added,
  ✱89·29, ✱89·33 and ✱89·34 are theorems for all orders, though neither axiom is assumed (`both_89`, `p89_34_low`).
- **Whose the idea is.** That no fixed order is enough is not our idea. By the account in Bernard Linsky's book of 2011 John Myhill proved
  it for the natural numbers in 1974. We have not read his paper. The proof here may be his, or may be known otherwise, and we claim no
  priority for it.
- **Not shown.** Nothing is settled about Appendix B on another reading of its types, about the natural numbers, which in PM are classes of
  classes, or about a system with the axiom of infinity.
- **✱89·16.** Line (3) of Russell's proof is not a theorem of any system here, with the axioms or without them (`not_89_16_3`). That the
  line is false is not our finding: by Linsky's account (p. 152) Gödel said so in 1944.

<details><summary>Figures measured again: build, axioms, comprehension, kernel</summary>

With the figure of 14.0.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 168 build jobs
(154); 8075 names in AxiomCheck.lean (7727), 8068 of them with no axioms (7720), and the same 7 others; 14660 declarations (13685) and 181
private ones (181) in AllAxioms.lean, of which the same 40 use an axiom; 809 declarations, besides the rule itself, that are not PM
propositions and use comprehension (740). The counts of PM propositions in RedCheck.lean and StyleCheck.lean, and those of the
ledgers, are unchanged. 74 declarations on which the derivation theorems of the kernel census depend use a universe level above `Type` (73).

</details>

## 14.0.0 — 2026-12-25

Two more chapters of Section C of Part II are new: ✱72, with further propositions on one-many, many-one and one-one relations, and
✱73, on the similarity of classes. With them 2,214 of the 3,235 numbered assertions of Volume I are proved. And the law for type
indices that PM states in ✱63 without a proof is now a theorem.

- **Similarity, and the Schröder-Bernstein theorem (✱73).** Two classes are similar if a one-one relation pairs off the members of the one
  with those of the other. ✱73·88 says, in PM's words: "if α is similar to a part of β, and β is similar to a part of α, then α is similar
  to β" (p. 478). PM says that the proof is due to Zermelo. The proof here follows PM's argument. It uses the axiom of reducibility, and
  no axiom of choice.
- **Type indices (p. 421).** PM has signs for the type of a thing and for the types above and below it, and numbers them. It says, without
  a proof, that these numbers can be added, those below counting as negative. That is now proved for all of them: wherever both sides are
  significant, which is PM's word for having a meaning, they stand for one and the same type. What may surprise is that one side can be
  significant where the other is not. PM writes t'x for the type of x, t₀'κ for the type of the members of a class κ, and t₁'κ for the
  type next below that. In t't₁'κ = t₀'κ (✱63·383) the left side is significant only if κ is a class of classes. For the right side any
  class κ will do. So a condition on κ can be lost when the one is put for the other. Throughout, a letter for a class or a relation has
  to stand for one that a predicative function gives, as PM proves of all of them. The law in PM's signs, and the exact conditions, are
  [below](#the-arithmetic-of-type-indices-vol-i-pp-421-and-426).

**One claim is withdrawn, which makes this a major release.** It is about our own documentation. The headers of 13 Lean files said that
where a proof departs from the one that it follows, its docstring says so. In each of the 13 files at least one docstring leaves out a
departure. The ledgers record the departures. No claim about PM, or about what is proved, is withdrawn, and no released Lean statement
changes. No proposition of ✱63 to ✱65 is counted as proved.

### Similarity of classes, and the Schröder-Bernstein theorem: ✱73 (Vol I, pp. 476–489)

All 74 numbered propositions and the two definitions.

- **The Schröder-Bernstein theorem** (✱73·88, `q73_88` in PM/Star73.lean). PM says on pp. 478 and 487 that the proof is due to Zermelo,
  and refers on p. 487 to his paper of 1908. The proof here follows PM's argument from ✱73·8 to ✱73·88, and the ledger records the changes
  of steps and citations. PM's formula is proved as it is printed, without an added premise.
- **Similarity.** α is similar to β if some one-one relation has α for its domain and β for its converse domain (✱73·01, ✱73·02, ✱73·1).
  PM says that similar classes "have the same cardinal number of terms" (p. 476). Cardinal numbers themselves come later in PM and are
  not reached here. If α is similar to β, β is similar to α (✱73·31), and if β is then similar to γ, α is similar to γ (✱73·32). A class
  that a predicative function gives, as PM proves of every class, is similar to itself (✱73·3).
- **Classes of different types.** α and β may be of two types, as PM says (p. 476). So a class that a predicative function gives is
  similar to the class of the unit classes of its members, which is of higher type (✱73·41).
- **✱73·511 is corrected** as the authors correct it in the list of errata to Volume I that is printed in Volume II: the 1910 print has β
  where α is meant.

### More on one-many, many-one and one-one relations: ✱72 (Vol I, pp. 462–475)

All 114 numbered propositions.

- **The "principle of abstraction"** (✱72·66). A relation S is transitive and symmetrical if and only if it is the relative product of
  some many-one relation R and its converse. That is, there is a many-one R such that x has S to y just when x and y have R to one and the
  same thing. Here that thing can be taken to be a class of things of the type that S is about (✱72·64). PM says that the principle
  "embodies a great part of the reasons for our definitions of the various kinds of numbers" (p. 463).
- **✱72·23 is corrected** by us: both editions have γ where the bound variable z is needed.
- **Two lines of PM's proofs need a hypothesis that is not printed on them:** line (4) of the proof of ✱72·57, and line (2) of that of
  ✱72·7. Read with only the hypotheses that are printed there, both are false. Lean refutes each by a counterexample
  (`check_star72_57_line_4`, `check_star72_7_line_2`). Under the hypothesis of the proposition both hold. The Lean proof of ✱72·7 has PM's
  lines, with the hypothesis added; that of ✱72·57 goes another way. Whether the omission is a slip or a short way of writing is for the
  reader to judge. All 85 printed proofs of the two chapters were then read again for other such lines, and none was found. That search,
  by an AI model and in part by a program, does not prove that there is none. Line (2) of the proof of ✱72·243 has a wrong letter, and
  does not hold even under the hypothesis.
- **Proofs that PM leaves out.** For 31 propositions PM prints neither proof nor hint. ✱72·72 joins two others. Each of the other 30 is an
  earlier one with a relation and its converse interchanged, or with "many-one" or "one-one" for "one-many", or both. It is proved from
  that one or in the same way.

### Both chapters

- **64 of the 188 have a premise that PM does not print, or prints only in part** (docs/FIDELITY.md, "Conditions that PM does not print"):
  23 of ✱72 and 41 of ✱73. ✱72·14 is about any sign ♀, and has the condition on ♀ of ✱38. The other 63 have a premise on one or two
  letters, 75 letters in all.
  - In 61 of the 63 the premise is that some predicative function gives a term, a class or a relation. PM proves this of every class and
    every relation (✱20·151, ✱21·151). In two, ✱72·242 and ✱72·243, it is that identical things have equivalent φ, and equivalent ψ.
  - In 54 of the 63 each letter with a premise can stand for a term, a function of a term, a class of terms or a relation between terms.
    When it does, the premise is a theorem, and the proposition holds without it, ✱73·511 with the authors' correction.
  - In the other nine the letter stands for a class of classes or of relations at every type. For these the premise is proved for the
    classes of classes of terms that `ClsExpr` builds, and the classes of relations between terms that `RelExpr` builds.
  - So of the 370 propositions of ✱70 to ✱73 there are 132 with a premise on a letter, on 144 letters: 123 of the first sort, and these
    nine.
  - For each letter with a premise, and for ♀, a counter-model shows that without the premises the proposition is not a theorem for all
    Lean functions.
- **No rule or primitive is added.** The proofs use PM's axiom of reducibility, and none of Lean's axioms. No proof of a numbered
  proposition takes a variable that the formula does not show; such a variable would assume that there is something of its type. Each
  proposition has a ledger row, which says what its proof uses and where it departs from PM's.
- **The text.** docs/FIDELITY.md has 14 slips of the 1910 print, four of them corrected by the authors, and the two lines above. It says
  what the second edition has at each, and where the Gutenberg transcription departs from the print in mathematical notation or wording.
  An AI model read the page images, and a person's check is still to come.

### The arithmetic of type indices (Vol I, pp. 421 and 426)

The new page [docs/TYPE_INDICES.md](docs/TYPE_INDICES.md) has the results. They are row B18 of docs/PM_CLAIMS.md, new and "partly checked".

- **The law** is tᵐ'tⁿ'κ = tᵐ⁺ⁿ'κ, "where we may count suffixes as negative indices" (p. 421). Here t²'x is t't'x, t₂'κ is t₁'t₁'κ, and so
  on. It is proved for all indices and suffixes, and for every row of one or more of t, t₀ and t₁. A formula *can be read*, as our pages
  say, if the types of its parts fit together. Wherever the identity can be read, it is a theorem in every system of this library with
  ✱12·1 and ✱12·11, for all admissible values of the letters. Values are admissible if every letter has one, even a letter that is not in
  the formula, and if for each class or relation the system proves that its value is identical with one given by a predicative function.
  That the identity is then true is immediate, since each side stands for the class of everything of one type. Orders are not treated.
- **Where the two sides can be read** is the content. tᵐ'tₙ'κ, with m not 0, asks that κ be a class to the depth n + 1: a class for n = 0,
  a class of classes for n = 1, and so on. The other side asks for less. If m > n it is tᵐ⁻ⁿ'κ, and asks nothing of κ. If m = n it is
  t₀'κ, and asks for a class; this is the case of ✱63·383. If m < n it is tₙ₋ₘ'κ, and asks for the depth n − m + 1. If the suffix stands
  first, as in tₘ'tⁿ'κ, both sides ask for the same depth.
- **One side for the other, at fixed types.** The side that asks for less may be put for the other in every formula that can be written
  with [the signs treated here](docs/SIGNIFICANCE.md#what-each-sign-asks-of-its-parts). The two formulas are then equivalent for all
  admissible values. The other way holds too, where the side that asks for more can be read.
- **From theorem to theorem.** Let a formula with the side that asks for less be a theorem at every choice of types at which it can be
  read. Then so is the formula with the side that asks for more. The other way gives a theorem only at the types at which the side that
  asks for more can be read. At others the formula can fail. For example, t't₁'κ ∼∈ 1, "the type of t₁'κ has not just one member", is a
  theorem if there is something of every type, as PM assumes, and t₀'κ ∼∈ 1 is not.
- **Higher indices.** For any indices it is proved when an identity, a membership or an inclusion between types of one thing or of two can
  be read, and that it is then true. The same is proved of chains of equivalences between such formulas about the same two letters, if all
  ask for one distance between them. PM has such propositions up to t² and t₂. After ✱63·44 it says of "the above propositions" that it
  will assume their analogues for higher indices "if occasion arises" (p. 426). The chains ✱63·5 to ✱63·57 come after this remark. For 20
  propositions of ✱63 between ·21 and ·57 Lean checks when one member can be read where another can. For the seven implications with
  products or about three things (✱63·17, ·182, ·2, ·23, ·38, ·384 and ·4) it checks the conclusions one at a time. The double indices of
  ✱64 follow the same arithmetic in each of their two places.
- **Not covered:** the other 24 propositions of ✱63 in the table of [docs/SIGNIFICANCE_63_65.md](docs/SIGNIFICANCE_63_65.md), which have ι,
  s, Cl, ∃!, −, ∪ or an apparent variable in them, and their analogues; the six of ✱63 with a general φ or f; the chains of ✱64, as
  chains, and the rest of ✱64 but ✱64·31 to ✱64·313; and all of ✱65.

### Claim withdrawn: that the docstrings of 13 files name every departure

- **What was wrong.** The headers of 13 files (✱40, ✱50 to ✱56, ✱60 to ✱62, ✱70 and ✱71) said that what a proof has in common with the one
  that it follows, and where it departs from it, is in its docstring. In each of these files at least one docstring leaves out a departure
  that the ledger has. For example, PM cites ✱10·29 for ✱54·44. The proof here does not need it, and its docstring does not say so.
- **What holds.** The ledgers record the departures, in a row for each proposition. The headers now say this, and that the docstrings have
  the principal changes. README.md, which named the docstrings and the ledgers together, now says what each of them has. The docstring of
  ✱30·5 now says that ✱14·11 is applied in the place of ✱30·2, and those of ✱34·35, ✱34·8 and ✱43·421 are corrected.

### Other changes, and what is not done

- **The check by changed statements** ([docs/STATEMENT_MUTATION.md](docs/STATEMENT_MUTATION.md)). The full run, on `eadb13e`, rejected all
  26,284 changed statements ("mutants") of the 2,469 statements that the check takes, 1,446 mutants of the 188 statements of ✱72 and ✱73
  among them, and left none undecided. After that commit only comments change in the Lean code. PM/Types/IndexArithmetic.lean has no
  statement that is changed for the mutants. The run finds none of 9,375 hypotheses unused in 7,964 theorems. It compiled 1,233 copies,
  each with one hypothesis replaced by `True` or one class argument removed, and none is accepted.
- **docs/VERIFICATION.md names a new result of the companion project** proof-checking-across-foundations: "With ten times the usual work
  budget `proved-core verify` says yes, at the bound 4, to one file with 7,190 of the 7,235 theorems of release 12.0.0. All 1,844 numbered
  propositions of volume I that this release proves, by its own count, are in it." The page says what a yes gives and what it does not.
- **Two examples have other proofs:** `PM.raise_54_43` and `PM.raise_needs_every_family` in PM/Types/Examples.lean. The companion project
  reports that `proved-core verify` declined both in release 12.0.0, and accepted a copy of it in which three lines of their proofs were
  changed. The same three lines are changed here. The statements are the same.
- **Not done.** ✱72 and ✱73 have no export names yet, and neither reducibility map covers them. ✱74, the last chapter of Section C, is not
  formalized, and neither are ✱63 to ✱65 with their types.

<details><summary>Figures measured again: build, axioms, ledger rows, kernel census</summary>

With the figure of 13.0.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 154
build jobs (150); 7727 names in AxiomCheck.lean (7125), 7720 of them with no axioms (7118), and the same 7 others; 13685
declarations under PM (12795) plus 181 private declarations (175) in AllAxioms.lean, of which the same 40 use an axiom; 2240
PM propositions in RedCheck.lean (2052), 1866 of which use reducibility (1678); 740 declarations, besides the rule itself,
that are not PM propositions and use comprehension (663); 1982 ledger rows of ✱11–✱62 and ✱70–✱73 checked (1794) and the same
36 of ✱9's own ledger; 573 check theorems (561); 4769 derivation theorems in the kernel census (4387), and 8753 declarations
in their closure (8183), 73 of them used at a universe level above `Type` (73), and four with a theorem unfolded when the
kernel checks them again (four).

</details>

## 13.0.0 — 2026-12-24

The first two chapters of Section C of Part II are new: ✱70, on relations whose classes of referents and of relata belong to given
classes, and ✱71, on one-many, many-one and one-one relations. With them 2,026 of the 3,235 numbered assertions of Volume I are proved.
One result of each:

- **✱71.** A one-many relation, limited to a class of arguments, is one-one if and only if it never gives two members of that class the
  same value (✱71·55). PM says that most of the relations used to establish correlations in arithmetic are got from a one-many
  relation by such a limitation (p. 449).
- **✱70.** Let a predicative function give R, as PM proves of every relation. For each y take the class of the x's such that xRy, and for
  each x the class of the y's such that xRy. R belongs to α → β just when every class of the first sort that is not empty is a member of
  α, and every class of the second sort that is not empty is a member of β (✱70·11). So the class α → β stays the same if the null class
  is added to α or to β, or taken from either (✱70·2, ✱70·21).

**The types of ✱63 to ✱65.** These chapters express types relative to other types: t'x is the type of x. For 109 of their 115
propositions, as we transcribed them, Lean now checks which types of the letters are necessary and sufficient for the formula to be
read. 106 of the 109 are theorems wherever they can be read, under conditions on the values of the letters that are given below. The
six outside the 109 have a general φ or f, and are treated one by one. None of the 115 is counted as proved.

**One claim is withdrawn, which makes this a major release.** We had said that none of ✱38 holds if matrices (functions without apparent
variables) are granted and the axioms of reducibility are not. Of ✱38·2, for individuals, this was shown only for an operation x ♀ y that
we exclude from the rest of ✱38. There we ask of x ♀ y that it exist, and be the same for identical x and for identical y. Take 0, 1, 2, …
as the letters for individuals, and let ♀ give a letter for each pair of letters. Let a system grant matrices and no more: every matrix
that it can write agrees, for every argument, with some predicative function. If this system proves that x ♀ y meets the condition, it
proves ✱38·2 for a predicative α.

### One-many, many-one and one-one relations: ✱70 and ✱71 (Vol I, pp. 439–461)

All 182 numbered propositions and the one definition.

- **✱70, the class α → β** (43 propositions). α and β are classes of classes. A relation R, given by a predicative function, belongs to
  α → β just when two things hold (✱70·11). For each y to which something has R, the class of the things that have R to y is a member of
  α. For each x that has R to something, the class of the things to which x has R is a member of β. None of these classes is empty, and so
  the null class makes no difference in α or in β.
- **✱71, one-many relations and the like** (139 propositions). One-many relations are 1 → Cls, where 1 is the class of unit classes and
  Cls the class of all classes; many-one relations are Cls → 1, and one-one relations 1 → 1. Let a predicative function give R. Then R
  is one-many if and only if xRz and yRz together imply x = y, for all x, y and z (✱71·17). It is so too if and only if "the R of y"
  exists for just those y to which something has R (✱71·163).
- **Proofs that PM leaves out.** For 60 propositions of ✱71 PM prints neither proof nor hint, and the proofs are ours. All but one are on
  many-one or one-one relations. PM says that these follow from the propositions on one-many relations when a relation and its converse
  are interchanged, or by combining results (p. 446), and they are proved in these ways. The other is ✱71·612, which is ✱71·61 with the
  converse of Q for Q.
- **✱71·25,** that the relative product of two one-many relations is one-many. The 1910 proof argues as if the two were many-one; for
  many-one relations, with ✱71·171 cited for ✱71·17, its lines prove ✱71·251. The authors correct this in the errata to Volume I that
  Volume II prints, and the corrected proof is followed. PM's second proof, from ✱70·6, is proved as well.
- **69 of the 182 have a premise that PM does not print,** on one letter each (docs/FIDELITY.md, "Conditions that PM does not print"): 21
  of ✱70 and 48 of ✱71, ✱71·17 and ✱71·163 among them. Where the relations are between individuals or functions, and not between classes
  or relations, each premise is a theorem, and none of the 182 needs one. The 182 are stated for all these kinds at once. For each of the
  69 a counter-model at one choice of kinds shows that, so stated and without its premise, it is not a theorem for all Lean functions.
  - In 63 the premise is that some predicative function gives a relation or a class. PM proves this of every relation and every class
    (✱21·151, ✱20·151). Some Lean functions of the required type are given by none.
  - In six it is that identical things have equivalent ψ, which PM proves for every ψ (✱13·12).
- **No formula is corrected,** but for the dots after ⊢ in ✱70·3. No proof takes a variable that the formula does not show. ✱71·532 is
  stated with two letters where PM prints y for both, so that PM's formula is a case of it.
- **Things of every kind.** R may relate individuals or functions, classes, or relations to things of the same or of another of these
  kinds, so that the chapters apply to relations such as ι and D. PM/KindSides.lean has the forms of earlier results that the two
  chapters need. No rule or primitive is added. The proofs use PM's axiom of reducibility, and none of Lean's axioms. Each proposition has
  a ledger row, which says what its proof uses and where it departs from PM's.
- **The text.** docs/FIDELITY.md has five slips of the 1910 print, one of them that of ✱71·25, and the places where the Gutenberg
  transcription differs from the print. An AI model read the page images, and a person's check is still to come.

### At which types ✱63 to ✱65 can be read (Vol I, pp. 419–436)

✱63 to ✱65 do not give a complete assignment of types to the letters of each formula. The new page
[docs/SIGNIFICANCE_63_65.md](docs/SIGNIFICANCE_63_65.md) extends the pilot on significance to them (row B17 of docs/PM_CLAIMS.md).

- **109 propositions, as transcribed.** Lean checks which kinds (types of terms, of classes and so on) of the real letters are necessary
  and sufficient for the formula to be read, and that they settle the kinds of its apparent letters. 106 are theorems wherever they can
  be read, in every proof system of this library with ✱12·1 and ✱12·11 and for all admissible values. Values are admissible if every
  letter, even one absent from the formula, has a value, and if the system proves the value of each letter for a class or a relation
  identical with one given by a predicative function. ✱63·18, ✱63·181 and ✱63·382 are each proved equivalent to ∃!V (✱24·52) at the type
  in question.
- **The six with a general φ or f.** Of ✱63·13, φx . φy . ⊃ . y ∈ t'x, PM says that a typically ambiguous φẑ "should receive the same
  typical determination for x and for y" (pp. 420 and 421). Lean now has a definition of this, ours, for every φ that can be written with
  the signs treated. If φx and φy are values of φẑ under one determination, y ∈ t'x can be read and is true. If they are values under two,
  it can be read just when the two give the argument one kind. PM's ✱63·107 infers φy from (x) . φx and f(φy). In our reading, if (x) . φx
  is a theorem and φy is a value under the same determination, φy is a theorem for the same admissible values. To keep only the kind of
  the argument is not enough: in z = a . ∃!2 the kind of z is settled by a, and still the step can fail if the type of 2 changes.
- **✱65** is about "typically ambiguous symbols" (p. 434). Each occurrence of such a symbol may have a type of its own. Provided
  occurrences of the same type have the same value, all eleven propositions are theorems wherever they can be read. In ✱65·15 the
  relations in the two identities may then differ in type.
- **In three proofs** (✱63·391, ✱64·62, ✱64·63) a proposition is cited for a part of it. The part can be read at all the types needed, and
  the whole cannot. PM says on p. 429 that only the last part of ✱64·231 requires homogeneous relations.
- **What it rests on.** The types are those that the library gives to PM's signs. We count no proposition of these chapters as formalized.
- **Released definitions change.** Ten more signs can be used in formulas without types: ↑, ↓, R''β, ∩̇, ṡ, Cl, Rl, ι, ⪽ and ∃̇!. This
  extends 21 definitions of the pilot, and one helper theorem, `PM.Signif.Pat.val_bind`. In that theorem and in `PM.Signif.Pat.bind` the
  old and the new variables may now be of different types. No proposition of PM is among them:
- Changed or removed statements: `PM.Signif.Form`, `PM.Signif.Form.eqs`, `PM.Signif.Form.within`, `PM.Signif.Meaning`,
  `PM.Signif.PReads`, `PM.Signif.PReads.den`, `PM.Signif.PReads.under`, `PM.Signif.Pat.bind`, `PM.Signif.Pat.val_bind`,
  `PM.Signif.Reads`, `PM.Signif.Reads.den`, `PM.Signif.Sign`, `PM.Signif.Sign.ctorIdx`, `PM.Signif.Sign.eqs`,
  `PM.Signif.Sign.pat`, `PM.Signif.Sign.within`, `PM.Signif.find`, `PM.Signif.firstKind`, `PM.Signif.gen`,
  `PM.Signif.instDecidableEqSign.decEq`, `PM.Signif.kd`, `PM.Signif.secondKind`.

### Claim withdrawn: that none of ✱38 holds with matrices

[docs/REDUCIBILITY_MAP_RELATIONS.md](docs/REDUCIBILITY_MAP_RELATIONS.md) takes the two axioms of reducibility away and asks what is still a
theorem. On its first reading of "predicative" only matrices are granted.

- **What was wrong.** The page said that none of ✱38 holds on this reading, because x♀ is defined by an identity. For ✱38·2,
  α ♀,, y = ♀y‘‘α, the refutation uses an x ♀ y for which x = x′ . ⊃ . x ♀ y = x′ ♀ y is not a theorem. PM proves ✱38·2 from a definition
  alone, and so our statement of it has no condition on ♀. Those of the other twelve propositions of ✱38 have one: x ♀ y exists, and is
  the same for identical x and for identical y.
- **What holds.** Take individuals, a predicative α, and the numbers 0, 1, 2, … as letters for individuals. If the system that grants a
  restricted collection of matrices and no more proves that x ♀ y meets this condition, ✱38·2 is a theorem of that system. The same holds
  of the system that grants all matrices, and there α may be any function. Lean has checked both. The proofs are not in this release.
- **What stands.** The refutation, and with it every label and count of the page. The page now says that they take ✱38·2 without the
  condition. The other twelve fail for a ♀ that meets it.
- **A limit of our systems, stated more plainly.** The argument of a function is always a letter in them. A matrix such as F!(R!(x̂, y)),
  as a function of y, cannot be written. PM's definition of a matrix (p. 169) would allow it. Two of the propositions listed as failing on
  the first two readings are ✱37·712 and ✱37·713. With individuals for terms, and predicative letters for R, β and κ, they are theorems on
  both if statements about classes and relations of individuals, defined without apparent variables, are granted. The page says how such
  statements are related to such matrices. The proofs are not in this release.

### Other changes, and what is not done

- **docs/VERIFICATION.md names a second result of the companion project** proof-checking-across-foundations. Its program
  `proved-core verify` says yes, at the bound 4, to one file with 6,532 of the 6,599 theorems of release 11.0.0 (generated lemmas and
  self-checks included), all 1,725 numbered propositions that release 11.0.0 proves, by its own count, among them. The page says what a
  yes gives and what it does not.
- **The ledgers of ✱40 to ✱62.** Some rows said that a relation "belongs to a class" where it belongs to a function: its value for each
  argument is that of the function. They now say so. Five rows of ✱51 name the right lemma for the reflexivity of identity. A new test
  compares each row's list of the citations used with phrases in its reason such as "is not used" and "takes the place of".
- **The page of ✱11·71.** The two Metamath exports of ✱9 to ✱13·101 gave p. 167. It is p. 166.
- **The check by changed statements** ([docs/STATEMENT_MUTATION.md](docs/STATEMENT_MUTATION.md)). The full run, on `cf35e1e`, rejected all
  24,838 changed statements ("mutants") of the 2,281 statements that the check takes, 1,373 mutants of 182 statements of ✱70 and ✱71 among
  them, and left none undecided. The files on ✱63 to ✱65 have no statement that is changed for the mutants. The run finds none of 8,554
  hypotheses unused in 7,362 theorems. It compiled 1,135 copies, each with one hypothesis replaced by `True` or one class argument
  removed, and none is accepted.
- **A wrong figure.** The pages said that the full runs of releases 11.0.0 and 12.0.0, of 2609 s and 2583 s, used 2 jobs. They used 8.
  `mutate.py --full` now prints the number with the time.
- **Not done.** ✱70 and ✱71 have no export names yet, and neither reducibility map covers ✱40 to ✱43, ✱50 to ✱56, ✱60 to ✱62, ✱70 or ✱71. The
  propositions of ✱63 to ✱65 are not formalized with their types.

<details><summary>Figures measured again: build, axioms, ledger rows, kernel census</summary>

With the figure of 12.0.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 150
build jobs (142); 7125 names in AxiomCheck.lean (6535), 7118 of them with no axioms (6528), and the same 7 others; 12795
declarations under PM (11656) plus 175 private declarations (169) in AllAxioms.lean, of which the same 40 use an axiom; 2052
PM propositions in RedCheck.lean (1870), 1678 of which use reducibility (1496); 663 declarations, besides the rule itself,
that are not PM propositions and use comprehension (594); 1794 ledger rows of ✱11–✱62, ✱70 and ✱71 checked (1612) and the same
36 of ✱9's own ledger; 561 check theorems (531); 4387 derivation theorems in the kernel census (4021), and 8183 declarations
in their closure (7600), 73 of them used at a universe level above `Type` (72). The one more is `PM.Signif.Form.below`, which Lean
generates. Four declarations of that closure have a theorem unfolded when the kernel checks them again (two).

</details>

## 12.0.0 — 2026-12-24

The first three chapters of Section B of Part II are new: the classes contained in a class (✱60), the relations contained in a
relation (✱61), and ∈ as a relation (✱62). With them 1,844 of the 3,235 numbered assertions of Volume I are proved. Two further
results are about types:

- **Typical ambiguity.** PM proves a proposition once, say of individuals, and then uses it at higher types. In our
  finite proofs from ✱1, ✱10 and ✱12, put any one type for that of individuals throughout, and change the other types to match.
  We prove that the result is again a proof. The argument is short, because the library states each of its rules for every type,
  as PM assumes of its primitive propositions (p. 172). In the library's own system a formula that is a theorem whatever its
  variables range over is still one after such a change. If that system also has an axiom of comprehension, by which a formula of suitable order
  has a function equivalent to it, there is a further condition.
- **Significance, a pilot.** For a small part of PM's signs it can now be proved when a formula printed without types can be
  read, that is, when the types of its parts fit together. The definition of this is ours.

Nothing of ✱63 to ✱65, on relative types, is counted as proved. Five of their propositions, one of them only in a special
case, are examples in the pilot.

One claim is withdrawn, which makes this a major release. We had said that the syntax of the library has ✱9·15 and ✱10·122 built in:
if there is a proposition φa, there is a function φx̂, "and vice versa". Whoever writes φa does have the function φx̂. But the "vice
versa" would give every function an argument, and here a type may have nothing in it. No released Lean statement changes.

### Sub-classes, sub-relations and membership: ✱60, ✱61 and ✱62 (Vol I, pp. 404–418)

All 119 numbered propositions and the nine definitions.

- **✱60, the classes contained in a class** (47 propositions). Cl'α is the class of all classes contained in α, and Cl ex'α the class
  of those that have members. A class has one member exactly when it is the only member of its Cl ex (✱60·38).
- **✱61, the relations contained in a relation** (44 propositions). PM omits the proofs as "exactly analogous to those in ✱60"
  (p. 412). Most of ours follow those of ✱60. ✱61·371 to ✱61·373, ✱61·38 and ✱61·391 use propositions of ✱56.
- **✱62, ∈ as a relation** (28 propositions). PM uses one sign for this relation and for the ∈ of ✱20, and says that no harm comes
  of it (p. 414). Lean has a sign for each, and ✱62·1 says that they are equivalent. `check_star62_new_meaning` proves seven further
  propositions with the new meaning of ∈. Three of them keep the premise that they have in the chapter, and four need none. ∈²,
  which PM calls "strictly meaningless" and allows (p. 416), is ∈ ❘ ∈ with the referent and the relatum of the second ∈ each one
  type above those of the first.
- **52 of the 119 have premises that PM does not print** (docs/FIDELITY.md, "Conditions that PM does not print"): 24 of ✱60, 22 of ✱61
  and six of ✱62. All are of one kind. For each of one, two or four letters, a predicative function must give that letter. PM
  proves that every class and every relation is given by some predicative function (✱20·151, ✱21·151). Some Lean functions of the
  required type are given by none. For each of the 63 letters a counter-model shows that without its premise the proposition is not
  a theorem for all Lean functions.
- **No formula is corrected,** but for the dots after ⊢ in ✱61·55 and ✱61·56. No proof takes a variable that the formula does not
  show.
- **Things of every kind.** The letters stand for individuals or functions, classes, or relations, and for classes and relations of
  these. PM/KindParts.lean and PM/KindReferents.lean have the forms of earlier results that the three chapters need. No rule or
  primitive is added. The proofs use PM's axiom of reducibility, and none of Lean's axioms. Each proposition has a ledger row.
- **The text.** docs/FIDELITY.md has five slips of the print, two of them in statements and there only in the dots, and the places
  where the Gutenberg transcription differs from the print. An AI model read the page images, and a person's check is still to come.

### Typical ambiguity (Vol I, pp. 68 and 172; Vol II, pp. xii–xiv)

PM says that "so long as the number of individuals is not asserted, but is merely assumed hypothetically, we may replace the type of
individuals by any other type, provided we make a corresponding change in all the other types occurring in the same context" (p. 68).
[docs/TYPICAL_AMBIGUITY.md](docs/TYPICAL_AMBIGUITY.md) has the theorems. They are row B16 of docs/PM_CLAIMS.md, new and "partly checked".

- **For finite proofs.** The library now has formulas and proofs from ✱1, ✱10, ✱12·1 and ✱12·11 as finite data. The raised proof has the
  lines of the old one in the same order, with the types changed and nothing else (`QProof.lines_raise`).
- **For the library's system.** The library takes the variables of each type from a type of Lean, and a choice of these is called a
  family of variables. Put any one type for the type of individuals in all the variables of a formula at once. If the formula is a
  theorem at every family, so is the new one. For ✱1 and ✱10, with or without ✱12·1 and ✱12·11, there is no further condition
  (`QThm.raise`). To have the formula at one family alone is not enough to have the new one there (`raise_needs_every_family`).
- **With an axiom of comprehension,** which PM does not state as such, there is a condition. All theorems of one system go to
  theorems of another exactly when the instances of comprehension, ✱12·1 and ✱12·11 in the first, with their types changed, are
  theorems of the second (`QThm.raise_iff`). This is so if the second system has all three, in any of the four styles, that is,
  readings of "predicative" (`QThm.raise_full`).
- **For classes and relations in the place of individuals.** What has a finite proof is also a theorem of classes, relations, classes
  of classes and so on, given by predicative functions, in a system with ✱12·1 and ✱12·11 (`QProof.at_kind`).
- **There is no rule for going down.** In every system with ✱12·1 and ✱12·11, ∃!2 is a theorem for predicative functions, given
  something they are functions of. For individuals it is not one at every family of variables, even given an individual
  (`two_has_no_way_back`).
- **One half of adequacy.** A finite proof gives a theorem of the library's system, if that system has ✱12·1 and ✱12·11 wherever the
  finite calculus is allowed them (`QProof.toQThm`). Not proved: that what the library proves at every family of variables has a
  finite proof.
- **Which primitive propositions.** The page compares both calculi with PM's alternative method (p. 144). ✱11·07 is proved in the
  library's system. ✱10·121 and ✱10·122, on significance, are neither rules nor theorems (see "Claim withdrawn", below). ✱9's own
  method is not treated.

### Significance, a pilot

PM prints most formulas without types, and says of some that each is "true whenever it is significant" (p. 419).
[docs/SIGNIFICANCE.md](docs/SIGNIFICANCE.md) treats this for a small part of PM's signs. It is row B17 of docs/PM_CLAIMS.md, new and "partly checked".

- **The definition is ours.** Each letter has a kind: term, class, relation and so on. Each occurrence of V, Λ, 1 or 2 has a number,
  and to each number belongs one kind. V and Λ are then classes of things of that kind, and 1 and 2 are classes of such classes. With
  these kinds a formula can be read or it cannot. This rests on a table of what each sign asks of its parts. The page says for each
  sign what we go by in PM.
- **✱63·5, ✱63·16, ✱64·231, ✱65·2, and ✱65·13 with 1.** For each the exact condition is proved, and that the proposition is a theorem
  wherever it can be read. So is the step that PM takes by ✱63·108 in the proof of ✱65·2 (p. 436). "Theorem" means here:
  a theorem of every system with ✱12·1 and ✱12·11, for all admissible values of all letters, unused ones included. The value of a
  letter for a class or a relation is admissible if the system proves it identical with one that a predicative function gives.
- **Two of PM's warnings are proved with examples.** ✱10·14 is not always significant when its hypothesis is (p. 146). And p and p ⊃ q
  can each be true whenever they are significant, while q is significant and false: in our example, in a model with one individual
  (Vol. II, p. 35).
- **A function finds the kinds** at which a formula can be read, or that there are none, and is proved right in both cases
  (`find_some`, `find_none`).
- **Not in it:** general functions φx, classes ẑ(φz), descriptions, Nc and orders.

### Claim withdrawn: that ✱9·15 and ✱10·122 are built into the syntax

✱9·15 is ✱10·122: "If, for some a, there is a proposition φa, then there is a function φx̂, and vice versa" (pp. 138 and 146).
docs/PM_CLAIMS.md (A12), docs/ARCHITECTURE.md, docs/PROGRESS.md and other pages said that the syntax of the library has this built
in.

- **Only the first half is.** A proposition φa is written by giving a function φx̂ an argument, so the function is there.
- **The "vice versa" is not.** It would give every function an argument, and in the library a type may have nothing in it. The
  theorems are as they were: where a proof needs a thing of some type, the Lean theorem takes one.
- **No count changes.** ✱9·15 is a primitive proposition and ✱10·122 is counted among the rules in words. Neither has been counted
  as proved, and docs/PROGRESS.md now lists them among the exceptions in Part I.
- **What stands.** ✱9·14, which is ✱10·121, is built in: a function takes arguments of one type, and φa is a formula for everything
  of that type and for nothing else. So is ✱10·221. ✱20·631, ✱20·632, ✱21·631 and ✱21·632 say the same as ✱10·121 and ✱10·122 of classes
  and relations. They are built in whole, since there always is a class to put for the letter, such as x̂(x = x), and likewise a relation.
- **Also corrected.** The pages put ✱9·131 and ✱9·6 to ✱9·63 down to Lean's typing. ✱9·131 is PM's definition by steps of "being of the
  same type". The types of the library take its place, and that the two agree is not proved. By ✱9·6, (x) . φx, (∃x) . φx and
  their negations are of the same type; here all propositions are of one Lean type. ✱9·61 to ✱9·63 say that functions such as
  φx̂ ∨ ψx̂ exist, and these can be written directly.

### Other changes, and what is not done

- **The check by changed statements** ([docs/STATEMENT_MUTATION.md](docs/STATEMENT_MUTATION.md)). The full run, on `86fe081`,
  rejected all 23,465 changed statements ("mutants") of the 2,099 statements that the check takes, 550 mutants of 119 statements of
  ✱60 to ✱62 among them, and left none undecided. The files on types have no statement that is changed for the mutants. The run finds
  none of 7,690 hypotheses unused in 6,755 theorems. It compiled 1,034 copies, each with one hypothesis replaced by `True` or one
  class argument removed, and none is accepted.
- **docs/VERIFICATION.md names a result of the companion project** proof-checking-across-foundations. Its checker accepts one file with
  2,231 of the 2,282 theorems whose names begin with `PM.` in release 3.0.0, all 744 numbered propositions that release proves among
  them.
- **docs/FORMALIZATION_COMPARISON.md** compares how types are treated in L. Pommeret's formalization and in ours, and lists the
  numbered rules of his ramified system.
- **Five short proofs** in `Arity.two`, `QModel.relabel` and `no_all2` now use pattern matching, to avoid relying on eta for
  structures. Two steps in the proof of `even_` take the only thing of the type `Unit` by cases. No statement changes.
- **Not done.** ✱60 to ✱62 have no export names yet, and neither reducibility map covers ✱40 to ✱43, ✱50 to ✱56 or ✱60 to ✱62. The next
  chapter is ✱63, the first on relative types.

<details><summary>Figures measured again: build, axioms, ledger rows, kernel census</summary>

With the figure of 11.0.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 142
build jobs (131); 6535 names in AxiomCheck.lean (6035), 6528 of them with no axioms (6028), and the same 7 others; 11656
declarations under PM (10264) plus 169 private declarations (137) in AllAxioms.lean, of which the same 40 use an axiom; 1870
PM propositions in RedCheck.lean (1751), 1496 of which use reducibility (1377); 594 declarations, besides the rule itself,
that are not PM propositions and use comprehension (524); 1612 ledger rows of ✱11–✱62 checked (1493) and the same 36 of
✱9's own ledger; 531 check theorems (482); 4021 derivation theorems in the kernel census (3771), and 7600 declarations in
their closure (7020), 72 of them used at a universe level above `Type` (64). The eight more are auxiliary declarations that Lean
generates, one of them for the older type `PM.Arg`.

</details>

## 11.0.0 — 2026-12-24

Section A of Part II, "Unit classes and couples" (✱50–✱56), is complete: ✱55 and ✱56 are new, and 1,725 of the 3,235 numbered
assertions of Volume I are proved. Two results are about the axioms of reducibility:

- PM's remark that the axiom can be proved if there are classes (p. 60) is checked, on assumptions that are stated below.
- A second map records proofs and counterexamples for the propositions of ✱30 to ✱38 without the axioms, on three readings of
  "predicative". In the axioms' place, functions that the reading calls predicative are granted, with some restrictions. For many
  of the propositions there is no result on the first two readings.

No released Lean statement changes, but we withdraw claims, so it is a major release: what the ledgers of ✱38 to ✱54 said of
how general some helper lemmas are and which of them the proofs use, and that sentences of ✱12 on pp. 171 and 174 agree with the
Introduction's definition of "predicative".

### Ordinal couples and the class 2ᵣ: ✱55 and ✱56 (Vol I, pp. 383–403)

All 126 numbered propositions and the 5 definitions. With them Section A has all its 348 propositions and 11 definitions. It
is not proved that 0, 1 and 2, as this section defines them, are cardinal numbers, nor that 2ᵣ is an ordinal number. PM leaves
both for later (pp. 363, 376 and 395).

- **✱55, ordinal couples** (79 propositions). The couple x ↓ y is a relation. It holds of z and w exactly when z = x and w = y
  (✱55·13). To conclude that it holds of x and y themselves, ✱55·132 in Lean requires predicative functions that give x and
  y. Two couples are identical if and only if their first terms are identical and their second terms are (✱55·202).
- **✱56, the class 2ᵣ** (47 propositions) of the couples x ↓ y with x ≠ y. R is a member of 2ᵣ if and only if the field of R has two
  members and there are no x and y with both xRy and yRx (✱56·37).
- **Four corrections change more than the opening dots.** ✱55·281 follows the authors' own correction. The other three are
  ours: ✱55·35 has Λ̇ for the printed Λ, ✱56·121 has ⊂ for ⪽, and ✱56·261 has Λ̇ for Λ. The second edition has all but ✱56·121 as
  we do.
- **55 of the 126 have a premise that PM does not print** (docs/FIDELITY.md, "Conditions that PM does not print"): 46 of ✱55 and nine
  of ✱56.
  - In 53 it is that some predicative function gives a letter, or each of two to five letters. PM proves that every class and
    every relation is given by some predicative function (✱20·151, ✱21·151). Some Lean functions of the required type are given by
    none.
  - ✱55·41 and ✱55·42 have a premise on φ instead. For a and b ranging over the values of the apparent variables, a = x and
    b = y imply φ(a, b) ≡ φ(x, y), and likewise at z and w.
  - For each letter, and for each premise on φ, a counter-model shows that without it the proposition is not a theorem for all
    Lean functions.
- **Two proofs take variables that the formula does not show,** those of ✱56·24 and ✱56·25. ✱56·24 asserts that 2̇, the class of
  all couples, and its complement have members. ✱56·25 distinguishes 2̇ from the empty and the universal class of relations.
  For relations between individuals, no system on the variables of a model without individuals proves that 2̇ has a member.
- **Things of every kind.** The letters stand for individuals or functions, classes, or relations. PM/KindPairs.lean and
  PM/KindPairClasses.lean have the forms of earlier results that the two chapters need. No rule or primitive is added. The
  proofs use PM's axiom of reducibility, and none of Lean's axioms. Each proposition has a ledger row.
- **The text.** docs/FIDELITY.md has notes on the two chapters: fourteen slips of the print, and where the Gutenberg
  transcription differs from the print. Seven slips occur in six statements. Three concern opening dots, including one in
  ✱55·281, which also has the wrong sign. An AI model read the page images, and a person's check is still to come.

### If there are classes, the axiom of reducibility can be proved (Vol I, pp. 60–61)

PM says so in passing, and it is checked here: [docs/CLASSES_GIVE_REDUCIBILITY.md](docs/CLASSES_GIVE_REDUCIBILITY.md). Row B12 of
docs/PM_CLAIMS.md goes from "not attempted" to "checked"; 39 of the 79 rows are checked now.

- **The remark is right.** Suppose that every function determines a class, that "x belongs to α" is of the lowest order for x
  whatever function determined α, and that each formula of that order without bound variables has an equivalent predicative
  function (the rule of comprehension). Then ✱12·1 is a theorem at every type, by PM's proof. With relations the same proof
  gives ✱12·11. The assumptions are compatible. Classes and relations as a third kind of object are our reconstruction:
  PM's own system has none.
- **The axiom is the smaller assumption,** as PM says too. ✱12·1 and ✱12·11 do not prove that there is a class of all
  individuals, as an object. About functions the two assumptions prove the same formulas, where the variables for classes
  have the range of those for predicative functions and the identity of classes with the same members is not assumed.
- **What the proof uses.** ✱12·1 is not a theorem if classes and relations count as one order higher, and membership with
  them; nor if a function determines a class or relation only at the orders at which comprehension admits it, and
  membership has the order of the class or relation; nor if comprehension does not apply to formulas with x ∈ α or xRy.
  Relations alone are enough for ✱12·1: for some R, φx is equivalent to xRx.
- **With the identity of classes with the same members** the comparison about functions is false in Lean, because one
  variable can serve there as a function and as a class. For formulas written out with separate variables the page argues
  that it holds. That argument is on paper and is not checked in Lean.
- **Earlier work.** G. Landini gave the deduction in symbols in 1998. The page lists what he, W. Goldfarb and others have
  said, and which works we have not read.
- **New files:** PM/Reducibility/ClassTypes.lean, PM/Reducibility/ExistenceOfClasses.lean and
  PM/Reducibility/ClassContrasts.lean. Their theorems use no axiom of Lean.
- **Four proofs** can now be followed by a checker without eta for unit-like types: those of `lvl_iff_order`,
  `lvlArg_iff_orderArg`, `trap_unit` and `trap_unit_compr`.

### Which propositions of ✱30 to ✱38 need the axioms of reducibility

A second map, [docs/REDUCIBILITY_MAP_RELATIONS.md](docs/REDUCIBILITY_MAP_RELATIONS.md), for the 471 numbered propositions of these chapters
whose proofs here use ✱12·1 or ✱12·11.

- **Three readings, and a formal system for each.** What a predicative function is can be read in PM in three ways, given in the
  table. For each there is a system with the logic of ✱1 to ✱11 and PM's definitions, without the axioms, in which every formula
  on a stated list agrees with some φ!. That is our addition. With the axioms the three systems have the same theorems.
- **Two restrictions of these systems.** The second and the third have no general rule by which F!(φ!ẑ, x), F and φ being assigned, is
  a predicative function of x (p. 55). In none of the three is a statement F!{x̂(xRy)} about a class granted in general as a
  predicative function of y, or F!{ŷ(xRy)} as one of x. By ✱20·01 these have an apparent function whatever F is, so that they are
  another thing than the assignment of p. 55.
- **The result,** with individuals for PM's terms, and a variable for a predicative function in place of each letter for a class
  or a relation:

  | Reading used to choose the formulas admitted to comprehension, subject to these restrictions | Not theorems | Theorems | No result recorded |
  |---|---|---|---|
  | 1. a matrix (p. 172) | 244 | 113 | 114 |
  | 2. for individuals, a first-order function, and for other arguments a matrix (our reconstruction from pp. 171 and 174) | 202 | 114 | 155 |
  | 3. a function whose apparent variables its arguments presuppose (Introduction, p. 57) | 14 | 454 | 3 |

  "No result recorded" means that the map records neither a Lean proof nor a Lean refutation for these arguments in this system.
- **The 14** are ✱37·351·354·71·711·712·713 and ✱38·1·101·11·12·13·131·21·24. Suppose that the third system granted F!{x̂(xRy)} as a
  predicative function of y for every F and R. Then F!{ŷ(xRy)} would be given as one of x, by way of the converse of R
  (`context_conv`), and ✱37·71·711·712·713 would be theorems of it: ✱37·71 and ✱37·712 by the first (`given_37_71`,
  `given_37_712`), ✱37·711 and ✱37·713 by the second (`given_37_711`, `given_37_713`). For the other ten this has not been asked.
- **✱33·13,** x ∈ D‘R . ≡ . (∃y) . xRy, is not a theorem of the first two systems. In the third it is one for predicative
  relations between individuals, and not for those of individuals to first-order predicates φ!ẑ. ✱38·2, ✱38·22, ✱38·23 and ✱38·3
  fail there too where a class or a function stands for an individual. Other propositions may.
- **This is no objection to PM,** which has both axioms. The page traces ✱37·351 through ✱20·3 to ✱12·1, and explains the implicit
  use of ✱21·3, and hence of ✱12·11, at ✱38·1.
- **Claim withdrawn: that three sentences of ✱12 agree with the Introduction's definition of "predicative",** by which a function is
  predicative if it is of the lowest order that its arguments allow (p. 56). docs/PM_CLAIMS.md (B4) said so of one on p. 171, and
  docs/TYPES_DESIGN.md of two on p. 174.
  - The sentence on p. 171 and the first on p. 174 may say only that predicative functions of individuals are among the first-order
    functions. The new map has both ways of reading them.
  - The other on p. 174 is about functions of two variables. It says "to a matrix", which is the definition of p. 172.
  - That the definitions of pp. 56 and 172 disagree, which B4 records, stands.
- **Lean.** Eleven new modules in PM/WithoutRed/, with three new structures (`Limit.struct`, `Exchange.struct`, `Tagged.struct`), and
  additions to six. None of the new theorems uses an axiom of Lean. The header of PM/WithoutRed/Periodic.lean now names the
  class contexts that `Fo` admits.
- **Programs and data.** scripts/reducibility_map/relations_map.py finds the labels, and Lean's kernel checks each proof and each refutation.
  data/reducibility_map_relations.json has them, and tests/test_reducibility_map_relations.py compares the page with the data. No
  label of the map of ✱12 to ✱25 changes.

### The check by changed statements

The check makes one change at a time in a statement and asks whether the original proof still fits
([docs/STATEMENT_MUTATION.md](docs/STATEMENT_MUTATION.md)).

- **The full run,** on `a6a6271`, reached a verdict on every changed statement ("mutant") of the 1,980 statements that the check
  takes. It rejected all 22,915 of them against the original proof terms. The 21,466 shared with 10.0.0 retained their verdicts.
- **Hypotheses.** The run finds none of 7,034 hypotheses unused in 6,232 theorems. It compiled 972 copies, each
  with one hypothesis replaced by `True` or one class argument removed, and none is accepted. The work on classes and the second map have hypotheses to test, but no statement that is
  changed for the mutants.
- During development the check did not finish on seven statements of ✱55. From ✱38 on it had compared by a method without a
  bound. It now uses the faster method there too, and stops the slower one after a fixed number of steps.
- A kernel error in a direct comparison formerly counted as a rejection. It now leaves the comparison undecided.
- The run fails if the statements and mutants of a module are not those listed for it, by their numbers and a digest. The
  side-by-side comparison of the two methods also fails if a statement has no mutant.
- When it searches a proof for one hypothesis, the program now looks only once at a part that occurs at many places, as many do
  in the proofs of the second map. The quick runs with and without this change gave the same results.
- Where a hypothesis of a helper in a `where` clause is replaced by `True`, the proof that calls the helper can fail too. The full
  run took this for a fault of its own. It now looks for an error in the helper's own proof, and fails if there is none.
- When the proof scripts of ✱1–✱5 are run on the mutants, only an error in the theorem counts as a rejection. A mutant that
  cannot be classified or written out, and a run that Lean gives up, fail the check.
- **docs/STATEMENT_MUTATION.md is corrected.** It says which theorems the check takes, generated lifts and helpers among them,
  as docs/VERIFICATION.md now does too; what a surviving mutant does and does not show; and that the test on the generated files
  compares them with the repository's data, not with the printed text.

### Other corrections, and what is not done

- **Corrected: the docstring of ✱14·15** (PM/Star14.lean). It said that line (2) is the lemma `qdescAt`. The proof has the steps of that
  lemma, written out.
- **Corrected: docs/FIDELITY.md on ✱53 and ✱54.** The lists of places where our proofs depart from PM's read as complete. They now
  say that they give the larger departures only.
- **Not done.** ✱55 and ✱56 have no export names yet, and neither map covers ✱40 to ✱43 or ✱50 to ✱56. The next
  chapter is ✱60.

### Claims withdrawn: what the ledgers of ✱38 to ✱54 say of the helper lemmas

The proofs, and the lists of the propositions that they use, are as they were.

- **How general a lemma is.** Descriptions left out a condition: that a predicative function gives a letter, that an
  expression is extensional, that a function preserves identity, that a relation belongs to a function, or that the lemma
  is only for values of the apparent variables. So they said more than the lemmas prove. We compared the description of
  every helper lemma of these ledgers with its Lean statement and revised 172 of 416, some of them only to use
  the same words everywhere. That changes 263 rows.
- **Which lemma a proof uses.** Five rows of ✱40 (✱40·36, ✱40·5, ✱40·51, ✱40·52 and ✱40·53) named as used an analogue that the
  proof does not use.
- **In which direction.** Ten rows of ✱41 and ✱51 to ✱54 described the inference by ✱10·23 in the wrong direction.
- **Rows changed.** Twelve more rows now name such a condition in the explanation that stands before the list of helper lemmas.
  With the five and the ten, that explanation changes in 27 rows, and 24 of these are among the 263. In all, 266 rows change.
- **The same in docstrings.** The docstrings of twelve lemmas and one definition for ✱40 to ✱54, two sentences of
  docs/ARCHITECTURE.md and one of docs/FIDELITY.md (on ✱54·26) spoke of the letters that predicative functions give, or of
  "every x". The Lean statements are about the values of the apparent variables. A letter that a predicative function gives is
  identical with such a value, and need not be one.
- **Each condition now has a standard phrase,** listed in data/README.md, "How a helper lemma is described". A test reads the
  Lean statement of every helper lemma named in the ledgers from ✱38 on, and asks for the phrase of each condition that it
  finds. It does not judge whether the phrase is said of the right letter, or the rest of a description. A second new test
  checks Lean docstrings for signs of truncation or placeholders.

<details><summary>Figures measured again: build, axioms, ledger rows, kernel census</summary>

With the figure of 10.0.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 131
build jobs (113); 6035 names in AxiomCheck.lean (4968), 6028 of them with no axioms (4961), and the same 7 others; 10264
declarations under PM (8093) plus 137 private declarations (84) in AllAxioms.lean, of which the same 40 use an axiom; 1751
PM propositions in RedCheck.lean (1625), 1377 of which use reducibility (1251); 524 declarations, besides the rule itself,
that are not PM propositions and use comprehension (306); 1493 ledger rows of ✱11–✱56 checked (1367) and the same 36 of
✱9's own ledger; 482 check theorems (468); 3771 derivation theorems in the kernel census (3259), and 7020 declarations in
their closure (6110), 64 of them used at a universe level above `Type` (53). When that closure is checked again, the kernel
unfolds a theorem, core's `Eq.symm`, in two proofs, `fi_written` and `fi_written2`. In 10.0.0 it unfolded no theorem there.

</details>

## 10.0.0 — 2026-12-23

Unit classes and cardinal couples: ✱53 and ✱54 (Vol I, pp. 368–382), all 85 numbered propositions, ✱54·43 among them, and the 2
definitions. 1,599 of the 3,235 numbered assertions of Volume I are proved. No released Lean statement changes. We withdraw the
claim that ✱54·43 is the step before 1 + 1 = 2, so it is a major release. The correction about extensionality completes the
withdrawal made in 9.0.0.

- **✱54·43:** if two classes have one member each, then they have no member in common if and only if their union has two members.
  This is not 1 + 1 = 2. PM says that 1 + 1 = 2 "will follow" from it, "when arithmetical addition has been defined" (p. 379).
  That is ✱110·643, in Volume II, and is not proved here. The proof of ✱54·43 uses the axiom of reducibility, and the Lean
  statement puts no further condition on the two classes.
- **Claim withdrawn: that ✱54·43 is "the step before 1+1=2".** The milestones in docs/PROGRESS.md, and docs/ROADMAP.md, called it
  that. PM's demonstration of ✱110·643 cites ✱54·3 and not ✱54·43 (Vol II, p. 86). The pages now give PM's own words.
- **What is proved.** Propositions on unit classes, among them the sums, products and images of unit classes and couples (✱53, 53
  propositions), and the class 0, whose only member is the null class, and the class 2 of all classes of two members (✱54,
  32). Members are things of any kind: individuals or functions, classes, or relations. The proofs use PM's axiom of
  reducibility, and none of Lean's axioms. Each proposition has a ledger row.
- **0 and 2 are not proved to be cardinal numbers.** PM leaves that "to a later stage" (p. 376).
- **43 of the 85 have a premise that PM does not print** (docs/FIDELITY.md, "Conditions that PM does not print"): 28 of ✱53 and
  fifteen of ✱54.
  - In all 43 it is that some predicative function gives a letter, or each of two or three letters. PM proves that every class
    and every relation is given by some predicative function (✱20·151, ✱21·151). Some Lean functions of the required type are
    given by none.
  - Seven, ✱54·44 to ✱54·443 and ✱54·45 to ✱54·452, have three premises on φ besides: that identical z have equivalent
    φ(z, x), that they have equivalent φ(z, y), and that for every z identical w have equivalent φ(z, w). PM proves this of
    every φ of its own. For some Lean functions φ it is not a theorem.
  - At the lowest types, where x, y, z and w are individuals or functions and R and S relate these, the premises are
    theorems and the propositions hold as printed. ✱53·24, ✱53·33, ✱53·34 and ✱53·35 are the exceptions: their κ and λ are
    classes of classes even then. For each letter, and for each premise on φ, a counter-model shows that without it the
    proposition is not a theorem for all Lean functions.
- **No variable is added.** None of the 85 is proved given a variable that its formula does not show.
- **Things of every kind.** PM/KindCouples.lean has the forms of earlier results that ✱53 and ✱54 need. No rule or primitive is
  added.
- **The text.** docs/FIDELITY.md has notes on the two chapters: where the Gutenberg transcription differs from the 1910 print,
  and five slips of the print, all in three demonstrations in ✱54. An AI model read the page images, and a person's check is
  still to come.
- **Corrected: the places that 9.0.0 missed.** 9.0.0 withdrew the claim that every expression of a class or a relation in PM's
  notation is proved to be extensional. The wider wording had stayed in docs/ARCHITECTURE.md, docs/CLASSES_OF_CLASSES.md,
  docs/FIDELITY.md, docs/SEMANTICS.md, docs/TYPES_DESIGN.md and docs/ROADMAP.md, in comments of PM/Star20.lean to
  PM/Star23.lean, PM/Star31.lean and PM/Star37.lean, and in the ledgers of ✱22, ✱23, ✱32 and ✱33. The extensionality proofs
  cover the expressions of classes of terms and of relations between terms that `ClsExpr` and `RelExpr` generate. The entry of
  2026-10-12 below ("PM's claim of p. 200 checked") has the wider wording and is left as it was.
- **Comments on the tactics `cls_expr` and `rel_expr`** (PM/Star24.lean, PM/Star25.lean). They now say what the tactics
  establish: that `ClsExpr` or `RelExpr` generates an expression, not that PM's notation forms it. A comment in
  PM/Star34.lean is changed in the same way.
- **Ledger wording.** In ✱41, ✱43 and ✱50–✱52 the descriptions of the helper lemmas `KRel.is` and `KIs.at` now name the
  conditions under which they apply.
- **The rule for README.md** (docs/MAINTAINING.md): it is also updated when the chapters it says are formalized change.
- **Not done.** ✱53 and ✱54 have no export names yet, and docs/REDUCIBILITY_MAP.md does not cover ✱30–✱54. The next
  chapter is ✱55.

<details><summary>Figures measured again: build, axioms, ledger rows, mutation</summary>

With the figure of 9.0.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 113
build jobs (110); 4968 names in AxiomCheck.lean (4643), 4961 of them with no axioms (4636), and the same 7 others; 8093
declarations (7759) and 84 private ones (78) in AllAxioms.lean, of which the same 40 use an axiom; 1625 PM propositions in
RedCheck.lean (1540), 1251 of which use reducibility (1166); 306 declarations, besides the rule itself, that are not PM
propositions and use comprehension (222), the 84 new ones being the counter-models of ✱53 and ✱54 to the statements without a
premise; 1367 ledger rows of ✱11–✱54 checked (1282) and the same 36 of ✱9's own ledger; 468 check theorems (463). The statement
mutation of ✱53 and ✱54, run alone, has 85 statements and 659 mutants, and no proof accepts one.

</details>

## 9.0.0 — 2026-12-23

Identity and diversity as relations, unit classes, and 1 as the class of all unit classes: ✱50–✱52 (Vol I, pp. 349–367), all
137 numbered propositions and the 4 definitions. They are the first chapters of Part II. 1,514 of the 3,235 numbered
assertions of Volume I are proved. No released Lean statement changes. One released claim is narrowed, so it is a major
release.

- **Claim narrowed: that every expression of a class or a relation in PM's notation is extensional** (pp. 200, 213).
  docs/PM_CLAIMS.md (D1, D3) and docs/ROADMAP.md said so without restriction. It is proved for expressions of classes of terms
  and of relations between terms, a term being an individual or a function (`clsExpr_ext`, `relExpr_ext`). The general result
  at higher types is open. The theorems are the same as before.
- **What is proved.** The relations I and J of identity and diversity (✱50, 51 propositions), the unit class ι'x and ῐ'α, "the
  only member of α" (✱51, 51), and 1 (✱52, 35). Here x and the members of α are things of any kind: individuals or functions,
  classes, or relations. The proofs use PM's axiom of reducibility, and none of Lean's axioms. Each proposition has a
  ledger row.
- **1 is not proved to be a cardinal number.** ✱52 is called "The cardinal number 1", but that 1 is one "cannot of course be
  proved until 'cardinal number' has been defined" (p. 363). What is proved is about 1 as the class of all unit classes.
- **44 of the 137 have a premise that PM does not print** (docs/FIDELITY.md, "Conditions that PM does not print"): twelve of ✱50,
  26 of ✱51 and six of ✱52. Each premise says something that PM proves of all its classes, relations and functions. A
  letter in a Lean statement may stand for any Lean function of the required type, and for some of those functions the
  premise is not a theorem. Eight of the 44 have a premise on each of two letters.
  - In 38 it is that some predicative function gives a letter: for a class α, that (∃φ) . α = ẑ(φ!z), and the like for a relation.
    PM proves this from the axiom of reducibility (✱20·151, ✱21·151).
  - In six, ✱51·234, ✱51·235, ✱51·238, ✱51·239, ✱52·601 and ✱52·602, it is that φ (in ✱52·602, ψ) has equivalent values for
    identical arguments.
  - Where x, y and z are individuals or functions, and the other letters classes of these or relations between these, the
    premises are theorems and the propositions hold as printed. ✱52·31 is the exception: its κ is a class of classes even
    then. For each letter a counter-model shows that, without its premise, the proposition is not a theorem for all Lean
    functions.
- **Five are proved given a variable that the formula does not show,** ✱50·35 given two: ✱50·13, ✱50·34, ✱50·35, ✱52·23 and ✱52·24.
  Each asserts that something exists, or follows from such a proposition, and in Lean a type may have nothing in it.
- **The scope of ι'x in ✱51·21,** x ∼∈ α − ι'x, is the whole proposition, by PM's convention for descriptions, and so x has a premise.
  With the narrower scope, inside the negation, it is proved without one (`check_star51_21_scope`).
- **Two remarks of PM's on J** (pp. 351–352) are checked. That there are two different things, ∃̇!J, is proved for classes, given a
  variable of their members' type, and for relations, given a variable of the type of each of their two arguments. For
  individuals a model with one individual shows that it is not a theorem.
- **Things of every kind.** PM/KindUnits.lean extends the files of 8.2.0 with the forms of earlier results that ✱50–✱52 need. No
  rule or primitive is added.
- **The text.** docs/FIDELITY.md has notes on the three chapters: where the Gutenberg transcription differs from the 1910
  print, and three slips of the print, in the proofs of ✱50·54 and ✱50·56 and in the number of ✱52·46. An AI model read the page
  images, and a person's check is still to come.
- **Not done.** ✱50–✱52 have no export names yet, and docs/REDUCIBILITY_MAP.md does not cover ✱30–✱52. The next chapter is ✱53.

<details><summary>Figures measured again: build, axioms, ledger rows, mutation</summary>

With the figure of 8.3.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 110
build jobs (106); 4643 names in AxiomCheck.lean (4240), 4636 of them with no axioms (4233), and the same 7 others; 7759
declarations (7337) and 78 private ones (69) in AllAxioms.lean, of which the same 40 use an axiom; 1540 PM propositions in
RedCheck.lean (1403), 1166 of which use reducibility (1029); 222 declarations, besides the rule itself, that are not PM
propositions and use comprehension (170), the 52 new ones being the counter-models of ✱50–✱52 to the statements without a
premise; 1282 ledger rows of ✱11–✱52 checked (1145) and the same 36 of ✱9's own ledger; 463 check theorems (450). The statement
mutation of ✱50–✱52, run alone, has 137 statements and 1,028 mutants, and no proof accepts one.

</details>

## 8.3.0 — 2026-12-23

No released Lean statement changes, and no released claim is withdrawn.

- **`metamath/pm-ramified-compr.mm` states in another form that a formula is of the lowest order**
  ([docs/PM_RAMIFIED.md](docs/PM_RAMIFIED.md), "A condition written as a formula"). `Lowest A` was a kind of statement of
  its own. Now it is a formula, and `|- Lowest A` asserts it, as `metamath/pm.mm` does with its judgments. mmj2, a
  verifier that also checks that a file's statements form a grammar, refused the file before and accepts it now. One
  statement is added, `wlow`, which builds `Lowest p`. Eight rules and two theorems have `|- Lowest`, in a hypothesis or in
  the conclusion, where they had `Lowest`. No proof changes.
  Metamath now allows a proof to put a `Lowest A` in for the variable p. No proof in the file does this, and
  `scripts/pm_mm/ramified_compr.py --check` refuses one that does. A theorem of the new file in whose hypotheses and
  conclusion `Lowest` stands only right after `|-` is a theorem of the old one too, with `Lowest A` for `|- Lowest A`. The
  page gives the argument, which no program checks.

## 8.2.0 — 2026-12-23

Products and sums of classes: ✱40–✱43 (Vol I, pp. 319–342), all 152 numbered propositions and the 5 definitions. With
them Part I of Volume I, ✱1–✱43, is formalized, but for the exceptions listed in docs/PROGRESS.md ("What is formalized of
Part I"). 1,377 of the 3,235 numbered assertions of Volume I are proved. No released Lean statement changes. What
docs/PRINCIPLES.md said of the coverage of docs/PM_CLAIMS.md is corrected (below).

- **What is proved.** The product p'κ and the sum s'κ of a class of classes (✱40, 63 propositions), the product ṗ'λ and the
  sum ṡ'λ of a class of relations (✱41, 43), propositions on products of products and the like (✱42, 9), and the relations
  R|, |R and R ‖ S of a relative product to its factors (✱43, 37). None of Lean's axioms is used. Each proposition has a ledger
  row.
- **✱43·491 is refuted as the 1910 edition prints it** (p. 342). The print has α where the 1925 edition has β. The
  statement with β is proved. We found no entry for it in the authors' errata lists. An AI model read the page images,
  and a person's check is still to come.
- **22 of the 152 have a premise that PM does not print, or prints only in part** (docs/FIDELITY.md, "Conditions that PM does
  not print"): three of ✱40, one of ✱41, three of ✱42 and fifteen of ✱43. The full list is in docs/PROGRESS.md ("What is formalized
  of Part I"). That of ✱40·7 is on the sign ♀, as in ✱38, and the others are on letters. For each a counter-model shows that
  what PM prints is not enough for all Lean functions.
- **✱40·18 is stated as its authors corrected it**, with = for the printed ≡.
- **What "✱1–✱43 are formalized" means.** docs/PROGRESS.md has a new section that lists the exceptions. The widest is that most
  propositions of ✱20–✱37, released before, are proved for classes of individuals or functions and for relations between
  individuals or functions, where PM means them for every type. In all, 49 propositions have a premise that PM does not
  print, or prints only in part. In the main system, which is built on ✱10's method, 19 take a variable that PM's formula
  does not show, and so does ✱9·33 in ✱9's own method. `tests/test_part_one.py` checks the totals and these lists, not
  what the section says of the print.
- **Things of every kind.** ✱40–✱43 use the calculus of classes and relations for classes of classes, relations between
  relations and so on. PM/KindCalculus.lean, PM/KindRelations.lean and PM/KindProducts.lean extend PM/Kinds.lean and
  PM/Star38.lean with the forms of earlier results that are needed, once for every kind. No rule or primitive is added.
- **The text.** docs/FIDELITY.md has notes on the four chapters: where the Gutenberg transcription differs from the 1910
  print, and slips of the print in the proofs of ✱40·27, ✱40·69, ✱41·35 and ✱41·5.
- **Corrected.** docs/PRINCIPLES.md said that docs/PM_CLAIMS.md lists each claim that PM makes about its own system. As the
  Scope paragraph of that page says, the list covers the Introduction and ✱1–✱21, with two remarks of ✱23 and ✱25.
- **Checks.** RedCheck.lean and StyleCheck.lean listed the digits that a proposition's name may begin with, and would have left
  out ✱40–✱43 without saying so. They now take any digit, and a test compares their counts with the list of statements.
- **Not done.** ✱40–✱43 have no export names yet, and docs/REDUCIBILITY_MAP.md does not cover ✱30–✱43. The next chapter is ✱50.

<details><summary>Figures measured again: build, axioms, ledger rows, mutation</summary>

With the figure of 8.1.0 in brackets; docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md have them. 106
build jobs (99); 4240 names in AxiomCheck.lean (3752), 4233 of them with no axioms (3745), and the same 7 others; 7337
declarations (6741) and 69 private ones (66) in AllAxioms.lean, of which the same 40 use an axiom; 1403 PM propositions in
RedCheck.lean (1251), 1029 of which use reducibility (877); 170 declarations, besides the rule itself, that are not PM
propositions and use comprehension (142), the 28 new ones being from the counter-models of ✱40–✱43; 1145 ledger rows of ✱11–✱43 checked (993)
and the same 36 of ✱9's own ledger; 450 check theorems (415). The statement mutation of ✱40–✱43, run alone, has 152
statements and 595 mutants, and no proof accepts one.

</details>

## 8.1.0 — 2026-12-22

Which propositions of ✱12–✱25 need the axiom of reducibility. No released Lean statement changes, and no released claim is
withdrawn.

- **A map of the axiom's uses** ([docs/REDUCIBILITY_MAP.md](docs/REDUCIBILITY_MAP.md)). ✱12·1 and ✱12·11 are taken away, and
  in their place each matrix is granted a predicative function equivalent to it (comprehension for matrices). This is our addition: PM calls a function
  predicative when it is a matrix (p. 172), and does not state such a principle. Of the 403 propositions whose proofs use the
  axioms, 247 are then theorems for letters of any order and 148 are not. The other 8, on functions of classes and
  relations, turn on what counts as a predicative function of φ!ẑ. Each label is a theorem that Lean checks and that uses
  no axiom of Lean. PM itself, which has the axioms, is not touched. ✱30–✱38 are not in the map.
- **Identity.** ✱13·101 is a theorem at every function written out from matrices by ∼, ∨ and quantifiers, in variables for
  predicative functions of one or two arguments, F! in F!(φ!ẑ, x) standing for a matrix (`written_13_101`), and not for a
  variable for a second-order function (`not_13_101`). Where F! may have apparent variables of its own, so that F!(φ!ẑ, x)
  need not be a matrix, and no formula is granted in which x stands anywhere but in predicative functions of individuals, it
  fails at (φ) . F!(φ!ẑ, x) for a variable F (`not_13_101_own_all`).
- **Classes.** ✱20·3 and α ∩ α = α are not theorems where ψx is x = a, PM's example of a function that is not of the form
  φ!x (p. 54), also with apparent variables for individuals granted (`not_20_3_ident`, `not_22_5_ident`). The class
  ẑ(z = a) need not then be identical with itself.
- **With nothing granted in their place**, 28 of the 403 are theorems for letters of any order, and the other 375 fail;
  90, the 28 among them, are theorems for predicative letters, and the other 313 fail. α ∩ β ⊂ α is one of the 28 (`alt_22_43`); x ∈ α ∩ β . ≡ : x ∈ α . x ∈ β fails even for
  predicative α and β (`not_22_33`).
- **Identity at PM's quantified formula** ([docs/PM_RAMIFIED.md](docs/PM_RAMIFIED.md);
  [docs/PM_CLAIMS.md](docs/PM_CLAIMS.md) B11, B13): in Lean, with matrices granted as predicative, a function
  (φ) . f!(φ!ẑ, x) does not tell x from y when x = y if f! stands for a matrix (`written_13_101_all`). The two questions about
  PM's alternative axiom (B13) remain open.
- **Corrected.** docs/PRINCIPLES.md said that one statement has a correction of our own (✱34·12). ✱22·84 and ✱22·85 have one
  too, as docs/FIDELITY.md already said.
- **Figures measured again.** 99 build jobs; 3752 names in AxiomCheck.lean, 3745 of them with no axioms; 6741
  declarations and 66 private ones in AllAxioms.lean, of which 40 use an axiom, the same 40 as before; 142 declarations,
  besides the rule itself, that are not PM propositions and use comprehension. Counted in the same way 8.0.0 had 83, where
  docs/VERIFICATION.md and docs/TYPES_DESIGN.md said 70. In its re-checks the kernel now unfolds a theorem, core's `Eq.symm`,
  in seven metatheorems of PM/WithoutRed/, and none in the closure of the derivations; in 8.0.0 it unfolded none at all
  (docs/KERNEL_CENSUS.md).

## 8.0.0 — 2026-12-22

The logic of relations: ✱30–✱38 (Vol I, pp. 245–313), all 481 numbered propositions and the 34 definitions. With them
1,225 of the 3,235 numbered assertions of Volume I are proved. No released Lean statement changes. One released claim is
withdrawn, about what the proof ledgers show, so it is a major release.

- **Claim withdrawn: that each proof counted as "along PM's lines" follows PM's.** Earlier releases said so in
  docs/PROGRESS.md, its charts and docs/FIDELITY.md; in 7.0.0 the count was 694. The ledgers record PM's citations and
  the additional propositions used in Lean. The newer ledgers also list unused citations and explain departures. ✱20·59,
  released before, is not proved by its Dem.: the Dem. eliminates the class first, the proof here the description first.
  Nor are ✱35·94, ✱35·941 and ✱35·942, new here, proved by their hints. In some others a step is made another way, as
  their rows say. The column and the charts now say "proof compared with PM". The labels, the released rows and the way
  of counting are as they were. docs/FORMALIZATION_COMPARISON.md counts proofs recorded as following PM's, and so no
  longer counts ✱20·59: 98 for ✱20–✱56, where it had 99.
- **Corrected: Volume I has 3,235 numbered assertions, not 3,231, among 3,454 numbered items, not 3,450.** Four
  propositions were missing from the list of items in earlier releases: ✱40·81, ✱71·341, ✱93·12 and ✱96·31. A fifth,
  ✱93·2, was in it under the wrong number ✱92·2, which PM does not have. The Gutenberg transcription does not set the
  labels of ✱40·81 and ✱71·341 in bold, and it numbers ✱93·12 and ✱93·2 as ✱92·12 and ✱92·2. The 1910 print itself
  numbers ✱96·31 as ✱95·31 (p. 644). So ✱20–✱56 has 1,368 assertions, where the list had 1,367, and ✱60–✱97 has 1,480,
  where it had 1,477. The pages given for 37 other items are corrected
  too, four of them in the ledgers as well. None of the five is in a chapter formalized
  here, so no count of what is proved changes; the shares are now out of the new totals, those of earlier releases in
  docs/HISTORY.md included. Three items were in the wrong category: ✱3·03 is a rule that PM derives, ✱9·131 is a
  definition, and ✱11·07 is a primitive proposition. So the other items are 187 definitions, 19 primitive propositions
  and 13 rules stated in words, where the list had 186, 19 and 14.
- **What is proved.** Descriptive functions R'y (✱30, 31 propositions), converses of relations (✱31, 25), referents and
  relata (✱32, 38), domains, converse domains and fields (✱33, 69), the relative product R | S (✱34, 53), relations with
  limited domains and converse domains (✱35, 97) and with limited fields (✱36, 23), plural descriptive functions R''β
  (✱37, 132), and relations and classes derived from a double descriptive function (✱38, 13). The proofs use PM's
  primitive propositions, the axiom of reducibility among them, and none of Lean's axioms. Each proposition has a ledger
  row recording what PM gives for its proof and which propositions the Lean proof uses.
- **23 of the 481 have a premise that PM does not print, or prints only in part** (docs/FIDELITY.md, "Conditions that PM
  does not print"). This does not correct PM. A letter in a Lean statement may stand for functions that PM's notation
  does not form, and the premises are there for those functions.
  - Seventeen have one on a letter: ✱31·51, ✱31·52; ✱35·93, ✱35·931, ✱35·932; ✱37·706, ✱37·707, ✱37·71, ✱37·711, ✱37·712,
    ✱37·713; ✱38·1, ✱38·101, ✱38·11, ✱38·12, ✱38·22, ✱38·23. For each a counter-model shows that without the premise the
    statement does not hold for all Lean functions.
  - Twelve, all of ✱38 but ✱38·2, have one on the sign ♀: PM's (x, y) . E!(x ♀ y), and that x ♀ y respects the identity of
    x and of y, which PM does not print. Six of the twelve are among the seventeen.
  - The page names the functions and signs for which the premises are proved.
- **Two statements have another letter than the print.** ✱34·12 has S⃗'z where the print has S⃗'x, and ✱35·89 has α ↑ γ for
  β ↑ γ, which is the authors' own published correction. Λ and V are read as Λ̇ and V̇ where a relation is meant
  (✱33·28, ✱33·29, ✱33·32, ✱34·301, ✱34·32), and ✱35·832, printed without the sign ⊢, is taken as an assertion.
- **Classes and relations of every type.** ✱37 and ✱38 need classes of classes, relations between classes, and so on.
  PM/Kinds.lean proves the propositions they use once, for every kind of argument that has a few laws, and PM/Star38.lean
  lists the kinds and proves that each has these laws. PM says of its own propositions on classes that they
  extend to classes of classes "by merely repeating the proofs" (p. 199). No rule or primitive is added.
- **What the proofs found in the text.** docs/FIDELITY.md has notes on each chapter: where the Gutenberg transcription
  differs from the 1910 print, and slips of the print itself, such as a number cited that is not the step taken. What is
  not in the authors' own errata lists awaits a human check.
- **The kernel census** (docs/KERNEL_CENSUS.md). Its list of accepted features changed on purpose. The new type of
  argument kinds adds two features to the derivation files, and both were already present in the foundations. Among the
  declarations on which the derivations depend, three more use universe level 2. No new kernel feature and no axiom
  occurs in them.
- **The plan.** docs/ROADMAP.md had classes of classes needed from ✱40 on; ✱37 already needs them, and what it needs is
  built. Most of ✱20–✱25 for classes of classes is still to do.
- **Not done.** ✱30–✱38 have no export names yet; docs/NAMING.md says what the card of a statement that differs from
  the print will carry. ✱35·7 is proved for descriptions of terms, and not for those of classes (D'R, ᗡ'R and C'R) with
  which PM illustrates it.

<details><summary>Figures measured again: build, axioms, ledger rows, mutation</summary>

docs/VERIFICATION.md, docs/TYPES_DESIGN.md and docs/KERNEL_CENSUS.md: 88 build jobs; 3390 names in AxiomCheck.lean, 3383
of them with no axioms, and the same 7 others; 5846 declarations and 48 private ones in AllAxioms.lean, of which the same
40 use an axiom; 1251 PM propositions in RedCheck.lean, 877 of which use reducibility; 993 ledger rows checked; 415 check
theorems. The statement mutation of ✱30–✱38, run alone, has 481 statements and 2,672 mutants, and no proof accepts one.

</details>

## 7.0.0 — 2026-12-22

✱9–✱13·101 in Metamath, with the axiom of reducibility and without it, and what ✱13·101 has without it. No released
Lean statement changes. One released claim is withdrawn, so it is a major release.

- **Claim withdrawn: that the derivations from ✱9 on cannot be exported as they are.** docs/ROADMAP.md said that the
  present derivations "cannot be numbered or exported as they are, because `QThm.gen` takes one premise for every
  variable, so a `QThm` proof is infinitely branching". A derivation can have infinitely branching nodes. But the Lean
  terms that prove the propositions exported here are finite, and `metamath/pm-ramified.mm` is written from them,
  without a finite first-order core. The page still says that the derivations cannot be numbered as they are. No
  theorem is affected.
- **Two Metamath files** ([docs/PM_RAMIFIED.md](docs/PM_RAMIFIED.md)), accepted by the three verifiers that the
  GitHub check runs.
  - `metamath/pm-ramified.mm` holds 119 numbered propositions, written from their Lean proofs: those of ✱9–✱11 that
    are proved here by ✱10's method, ✱12·1 and ✱12·11, which are the axiom of reducibility, ✱13·1 and ✱13·101.
  - `metamath/pm-ramified-compr.mm` leaves the axiom out and adds comprehension at the lowest order: a formula built
    from predicative functions of individuals, with no quantifier over functions, determines a predicative function.
    PM never states this as a proposition.

  Both are fragments at fixed types. They tell predicative functions from all others and keep no other orders.
- **✱13·101 without the axiom of reducibility** (docs/PM_CLAIMS.md B11). In the second file:
  - x = y gives A(x) ≡ A(y) for every formula A built from predicative functions of one or of two individuals by ∼, ∨
    and quantifiers over individuals and over predicative functions of one individual (so of order 1 or 2). The file
    proves the steps, and the induction over all A is in words. This extends Russell's argument for one quantifier over
    first-order functions (Introduction to the second edition, 1925, Vol. I, pp. xxxvii–xxxviii);
  - ✱13·101 for the letter ψ, a function of no stated order, has no proof, also when ✱12·11 is added. This is about the
    letter. It gives no example of two terms that agree in all predicative functions and not in some other function.
- **The same in Lean, and when ✱12·11 gives ✱12·1** (PM/IdentLowest.lean). With comprehension, and with a real function
  variable counted at its own order (p. 55), x = y gives ψx ≡ ψy for every function ψ of an individual in `OfPred`, at
  every variable family (`ident_iff_ofPred`). Such a ψ is built from elementary propositions, formulas without x, and
  f!x, f!(x, z) and the like, f a variable for a predicative function of one or of two individuals, by ∼, ∨ and
  quantifiers over variables of any type. There is no clause for F!(φ!ẑ, x), where F takes a function besides x. In
  such a system, given an individual, if every instance of ✱12·11 for functions of individuals is a theorem, so is
  every instance of ✱12·1 for them (`red1_of_red2_compr`). The proof uses ✱10's rules at predicative functions of two
  individuals. Every system here in Lean has them, and the second Metamath file does not.
- **How this fits with 6.0.0's results on reducibility** (docs/PM_CLAIMS.md B13, docs/PM_RAMIFIED.md). Under PM's
  alternative axiom, "any combination or disjunction of predicates is equivalent to a single predicate", ✱12·1 for χ
  is provably equivalent to the universal closure of ✱13·101 for χ, (x)(y) : x = y . ⊃ . χx ⊃ χy
  (`comb_red1_iff_ident`, 6.0.0). Neither Metamath file assumes that axiom. Replacing ✱12·1 by ✱13·101 in the first
  file does not recover ✱12·1, and adding ✱13·101 to the second does not give ✱12·1.
- **Pinned statements.** Checks/PinnedStatements.lean now fixes the statements of ✱12·1, ✱12·11 and ✱13·101, and the
  definition ✱13·01.
- **Figures measured again.** docs/KERNEL_CENSUS.md, docs/VERIFICATION.md and docs/TYPES_DESIGN.md: 77 build jobs;
  2340 names in AxiomCheck.lean, 2333 of them with no axioms; 4563 declarations and 46 private ones in
  AllAxioms.lean, of which 40 use an axiom, the same 40 as before; 328 check theorems; and 70 declarations, besides
  the rule's own statements, that are not PM propositions and use comprehension.

## 6.0.0 — 2026-12-22

New results on ✱9's method and on the axiom of reducibility, and two new standing checks. No released Lean
statement changes. One released claim is withdrawn and one is narrowed, so it is a major release.

- **Claim withdrawn: where the definitions of C and L differ.** C is the working reading of ✱9, and L is our
  formalization of Landini's ✱9+. Their definitions of ∨ can make different propositions of one expression. 5.0.0
  said where in three ways, and none was right:
  - where two quantifiers of the same kind meet (docs/REPAIRS.md R3, PM/Found9/Exch.lean). But the two
    definitions agree there if the left side has no further quantifier;
  - where two of the same kind meet and the left side has a further one (docs/STAR9_READINGS.md, and to the same
    effect Checks/PinnedStatements.lean). But of (x) : (∃u) . φ(x, u) . ∨ . (y) . ψy both make (x) : (y) : (∃u);
  - only where both sides begin with quantifiers of the same kind and the left has a further one
    (docs/STAR9_FOUNDATION.md §3, PM/Found9/Syntax.lean, and to the same effect docs/REPAIRS.md R2). But the two can
    also meet further in: (x) : (∃z) : (u) . φ(x, z, u) . ∨ . (∃y) : (∃w) . ψ(y, w) ends in (u) : (∃w) in C and in
    (∃w) : (u) in L.

  The pages now say that they can differ only where, as the quantifiers are taken out, two of the same kind meet
  and the left side then has a further one, and that they need not.
- **Claim narrowed: PM_CLAIMS A9.** PM says that the theory of deduction extends to any assigned number of
  apparent variables by that many applications of the same proof (p. 135). 5.0.0 counted this as checked for ✱10's
  method. `liftThm` proves the extension, for any number of variables at once, but not that PM's repetition gives
  it. The row is now partly checked.
- **✱1·2–✱1·6 hold for every proposition of ✱9, under all four readings, given a variable of every type**
  (`rep_all`; docs/STAR9_FOUNDATION.md §12). This is the claim of PM's p. 142 that the repository calls `Rep`, and it
  was open. The proof uses Switch in L and no exchange rule in the other three. Given a variable of every type:
  - ✱9's method and ✱10's agree: a formula of ✱10 is a theorem exactly when the ✱9 proposition it stands for is
    one (`star9_iff_star10_all`). For the four readings this had been proved only with `Rep` as a further
    hypothesis. With the prenex Switch, our earlier repair, as an added rule it had not needed that
    (`star9_iff_star10_prenex`);
  - the four readings prove the same propositions, and the same expressions, each in the order its definitions
    give (`readings_agree`, `readings_agree_read`). So ✱8·13 adds no theorem to the definitions as printed. This
    is about the readings as formalized here, and does not refute Landini's remark that such a rule is needed to
    complete ✱9;
  - the prenex Switch is admissible in each reading: if one prenex form of an expression is a theorem, so is any
    other (`prenexAdm_all`). Every theorem of ✱1–✱5 holds with ✱9 propositions for its letters (`lift_all`).

  PM says that this follows "by mere repetition of the proofs". Our proof goes another way, and whether
  repetition is enough for ✱1·2–✱1·6 is open.
- **Quantifiers that bind nothing** (PM/Found9/NoDummy.lean). That proof uses them, and this formalization allows
  them. Without comprehension, and given a function choosing a variable of every type, each reading restricted to
  lines that satisfy an occurrence test proves exactly the theorems of ✱9 that satisfy it (`noDummy_iff`). The
  test is on the values of the variables, not on written formulas; on a finite type a constant function can pass
  it. This is not a theorem about Landini's written calculus, whose formation rules exclude such quantifiers.
- **Three claims about the axiom of reducibility** (Introduction pp. 60–62; PM/Reducibility/;
  docs/PM_CLAIMS.md B12–B14, with details below table B).
  - B13, "any combination or disjunction of predicates is equivalent to a single predicate", now partly checked.
    We formalize PM's alternative, for functions of one variable, and add its analogue for two (`CombAx`). Both
    follow from ✱12·1 and ✱12·11 (`qthm_of_comb`). Without comprehension even the two together do not give ✱12·1
    for a second-order function variable of individuals, as a schema uniform in the variable family and the
    function (`not_comb_12_1`). With comprehension the first gives ✱12·1, in each of the four styles, for functions
    generated by ∼, ∨ and (t) from those the style admits as predicative and formulas not containing the argument
    (`red1_of_generated`). PM's descent by one order at a time is not proved.
  - B14, functions of a fixed n-th order, now partly checked. Without comprehension the two systems have
    corresponding theorems under a recursive exchange of types (`red_iff_nth`, `nth_iff_red`). With the original
    types and definitions, and every order chosen, for functions of one variable and of two, above the lowest, the
    n-th order form does not give ✱12·1 for a second-order function variable of individuals, as a schema uniform
    in the variable family and that variable, in any of the four styles, with or without comprehension
    (`not_nth_12_1`). Whether the correspondence captures PM's use of such functions is open.
  - B12, "if we assume the existence of classes", stays not attempted: we have no faithful formulation of the
    assumption in the present types. ✱12·1 is derived from an assumption of that form together with predicative
    representatives of membership, both as hypotheses (`red1_of_classAx`).
- **PM's claims recounted** (docs/PM_CLAIMS.md): 38 of the 79 rows are checked, where 34 were. The four new ones
  are given a variable of every type. Three are now checked in ✱9's method too: A8 (✱2–✱5 for propositions with
  apparent variables), A15 (✱10·01, for every function φ) and A18 (from ⊢ . φx and ⊢ . ψx to ⊢ . φx . ψx). The
  fourth is A29, that the two methods agree. A28, on repeating the proofs in ✱9's method, stays partly checked.
  11 rows are not attempted, where 13 were. That label now means that no Lean theorem is offered for the claim. It
  meant that there was no Lean work yet, which is no longer true of B12.
- **Three tasks of the roadmap are done** (data/roadmap.json): ✱9's method beside ✱10's, the one-variable cases of
  p. 142, and `Rep`.
- **✱10·23's letter used twice, read as printed** (docs/FIDELITY.md): a note on a point that Neo-Principia's audit
  raised and our proof did not. In PM's second proof (p. 148) the line cited [✱10·11] uses x both for the variable
  made apparent and for the apparent variable of (∃x) . φx. As we read it this is correct as printed, since
  (∃x) . φx has no real x.
- **Prove2Me descriptions** (scripts/prove2me/metadata.py, docs/EXPORT_LOG.md): for later exports the line that opens
  a description says that the entry's Lean statement is fixed and that its description may be revised. It said
  that the entry was a draft that "may still change". The descriptions already on the platform are not edited.
- **Made exact.** The pages call reading L our formalization of Landini's ✱9+, where many called it Landini's ✱9+.
  docs/PM_CLAIMS.md A10 credits to Landini the idea of carrying ✱8·13 over to ✱9, as the other pages do since 5.0.0.
  The Introduction is credited with the order of two quantifiers of the same kind for universal ones only. Of
  ✱9·2–✱9·521 only ✱9·31's proof uses ✱9·11; the proof of `rep_all` uses it too.
- **Two new standing checks**, both steps of `tests/run_all.sh` and so of the GitHub check (docs/VERIFICATION.md).
  Lean's kernel checks the declarations of every built module of `PM` and `Checks` again, `unsafe` and `partial` ones
  excepted (`scripts/kernel_replay.py`), since Lean can be told to add a declaration unchecked. And
  `data/statements.tsv` lists the statement of every theorem written in the built libraries and the definitions it
  uses: from the next release on, one that changes or leaves the list must be named in this file
  (`scripts/statement_list.py --check`).
- **Figures measured again.** docs/KERNEL_CENSUS.md, docs/VERIFICATION.md and docs/TYPES_DESIGN.md: 76 build jobs;
  2328 names in AxiomCheck.lean, 2321 of them with no axioms; 4520 declarations and 46 private ones in
  AllAxioms.lean, of which 40 use an axiom, the same 40 as before; 324 check theorems; and 66 declarations, besides
  the rule's own statements, that are not PM propositions and use comprehension.

## 5.0.0 — 2026-12-22

This release corrects places where the pages disagreed with the Lean files, PM's text or the articles they
cite. No Lean statement or proof changes, and no figure of what is proved. It withdraws released claims, so
it is a major one.

- **Claims withdrawn.**
  - *Whose idea it is to carry ✱8·13 over to ✱9.* The pages called carrying Russell's rule over from the
    second edition's ✱8 "our transposition" and did not say that the idea is Landini's. In his book *Russell's
    Hidden Substitutional Theory* (1998) he adds such a rule, Switch, to ✱9 (p. 282) and notes that such a
    rule occurs in Appendix A of the second edition (p. 220, n. 18); in 2005 he says that "A rule akin to
    ✱8.13 for switching quantifiers needs to be added to ✱9 to complete the system" (*History and Philosophy
    of Logic* 26, p. 54), and his encyclopedia entry "Bertrand Russell: Logic" borrows ✱8·13 for ✱9. What is
    ours is the form the rule takes here and what is proved about it in Lean (docs/STAR9_FOUNDATION.md §10,
    docs/REPAIRS.md R1).
  - *The long checks.* The pages said that the external checkers, the full statement mutation and the
    Mathlib counterparts run before every release. Releases 1.0.0 to 4.0.0 were pushed without a passing run
    of `scripts/release_check.sh`, which runs them. The pages now say so, and that from 5.0.0 on a release is
    pushed only after the script has passed on the commit pushed. They name the code on which the recorded
    results of the external checkers and of the full statement mutation were obtained: for the external
    checkers, the exports of `8dbf6e2` and of release 3.0.0.
  - *✱24·51.* The pages said that the Project Gutenberg transcription omits it. The transcription has it on
    p. 239, with its Dem.; its label is mistyped `*24*51`, and our parser did not read that label. The
    mistake was ours, not the transcribers'. The entry of 2026-10-14 below repeats it and is left as it was.
  - *✱1·5 (docs/PM_CLAIMS.md, A3).* The page asked for a proof that ✱1·5 is not derivable with the natural
    associative law in its place. There can be none: ✱1·5 follows from ✱1·2, ✱1·3, ✱1·4 and ✱1·6, a
    result of Bernays (1926).
  - *Existence-theorems (A20).* The page took PM's remark to be that every proof of (∃x) . φx goes through
    an instance. Read so, it fails in ✱10's method and in ✱9's as printed: the drinker,
    (∃x) : (y) . Px ⊃ Py, is a theorem of both, given a variable of every type, and its instances are not,
    as schemas.
  - *Landini's rule Switch.* The pages said that it was not yet checked whether the rest of his paper (2000)
    restricts the formula A of the rule. It has been read: it states no condition on A's other quantifiers,
    and his own use of the rule with a further quantifier (p. 66) satisfies the restriction used here.
  - *The Prove2Me export.* The roadmap said that no exporter was in the repository and that the pilot was
    private. ✱1–✱5 have been public on Prove2Me since export release 1.0.0 (docs/EXPORT_LOG.md).
  - *The scan reading of ✱24·431.* The print's (α ∩ β) was stated as settled. It is our reading; the text
    audit's human check could not confirm it.
- **Conditions and scope added.** (The readings of ✱9, docs/REPAIRS.md: A, the definitions as printed; C, the
  same with ✱8·13; L, Landini's ✱9+; B, an alternative convention of ours.) In C the drinker is a theorem given
  a variable of every type (`drinker_russell`). Under the definitions as printed with the prenex Switch as the
  rule, the 70 one-variable combinations of p. 142 are theorems given a variable of every type, which only the
  proof for ✱1·3 uses. 3.0.0's entry below reads as if ✱9·12 with a drinker as the premiss proved all 70: it
  proves 19 of them under the definitions as printed and 7 in L, and the others are proved without a drinker.
  ✱10·11 is shown to prove too much, with ✱12·1, at two families of variables, not at every family whose types
  are not full ranges. That every theorem of a reading is one with the prenex Switch is proved for A and B under
  any definitions of ∨ (`Thm9.toSwitch`), for C under the definitions as printed (`Thm9.russell_toPrenex`), and
  for L under L's own definitions (`Thm9.addSwitch`). Of the 770 declarations RedCheck.lean treats as PM
  propositions one uses comprehension, the helper `q12_1_of_var`; besides the rule's own statements, 38 other
  declarations do too. ✱10·01 by ✱9's method is proved for an elementary φ. Landini's completeness proof (2000)
  is for his ✱9+; the roadmap had read as if it were for reading L, whose Switch has a further restriction.
  con-leche's acceptance, which the roadmap gave for the whole build, is of the exports of `8dbf6e2` and of
  release 3.0.0. Also made exact: which chapters have a ledger, which statements were read against the scan, and
  docs/PM_CLAIMS.md A21, A26, B8, D14 and F2.
- **Figures and references put right.** docs/ARCHITECTURE.md had old counts of the ✱2–✱5 proofs (in
  PM/Replay.lean 94 use only what PM cites or leaves tacit and 9 need a further proposition; all 85 of
  PM/Replay2.lean follow PM's own proof), and said 32 order checks where there are 31. docs/TYPES_DESIGN.md:
  23 propositions of ✱13–✱21 use ✱12·1 or ✱12·11 directly or through its turned form (the page had listed 17);
  lines per proposition of ✱10 and ✱11; the number of build jobs. docs/KERNEL_CENSUS.md names the heaviest
  derivation checks its own table lists. The places of the text audit's Vol I list are no longer cited by
  number, since the list was renumbered, except in the Metamath export and its index, which still call ✱1·4's
  entry 1. Quotations of PM are corrected: p. 49 from the page image, and p. 58, p. 136, p. 144 and p. 174
  from the Project Gutenberg text.
- **The page of ✱72·32** in data/vol1_items.json is 468, where the proposition stands; it was 462, where ✱72's
  summary quotes it. The transcription mistypes this label too (`*72*32`), and data/README.md now says what our
  parser makes of the two mistyped labels in data/vol1.jsonl. The parser is unchanged, and so are the totals:
  3,450 numbered items, 3,231 assertions.
- **nanoda is pinned at `7aa17cf`** (crate version 0.4.33), the head of its repository, in place of `e0d76f5`,
  which had stopped being the head before release 1.0.0, so that the release check could not pass. With the new
  pin every part of the external-checker step passed on release 3.0.0. The times, memory and counts in the
  tables of docs/VERIFICATION.md are still those measured on `8dbf6e2` with the old pin; the page also gives the
  counts of release 3.0.0 with the new one.
- **`scripts/release_check.sh`** checks nanoda's pin before anything else, and stops at once if it is not
  current (`scripts/external_checkers.py --pin-only`, new); and it fetches Mathlib before the standing checks,
  since two of the Python tests need it and were skipped on a machine that did not have it yet. It says that all
  release checks passed only if every one of them ran: it needs the settings docs/VERIFICATION.md gives, and names
  whatever a partial run left out.
- **A checker that crashes no longer passes for one that rejects.** A negative control of the external checkers
  passes only if the checker rejects the planted axiom by name, and a hypothesis that `mutate.py --full` replaces
  by `True` counts as needed only if Lean reports an error.
- **README.md** opens with what the project is, how far the proofs reach and what kinds of assertion are not
  proved; how the four readings of ✱9 differ is in a section that opens on a click.
- **The roadmap** (data/roadmap.json, docs/ROADMAP.md): the state of the text audit; what ✱9–✱14, ✱20–✱24,
  ✱90–✱97, classes of classes and extensionality need; the PRA readings come after WKL₀, on which they
  depend; a task says when its prior work has not been searched, where the page had said that every task
  starts with a search. scripts/progress.py 1.6.0: a milestone is done when all that is left of it is what the
  embedding cannot count as proved (a primitive rule restated, or an assertion about significance built into
  the syntax), so ✱20–✱24 are done, 313 proved and 4 built into the syntax.
- **No dates in running text or headings, and no record of where tasks had been**: the pages, docstrings and
  comments state what is true now; when a measurement was taken, a decision made or a pin read is the git
  history's. Outside the files and the frozen copy that docs/MAINTAINING.md exempts, a date stays only in a
  table cell or where it identifies a source. docs/FORMALIZATION_COMPARISON.md loses its last such dates, with
  its figures and claims unchanged. docs/ROADMAP.md loses "Tasks that moved"
  (scripts/roadmap_chart.py 3.0.0); what it said that is still true is in the task's status.
  docs/MAINTAINING.md states the rule and `tests/test_doc_hygiene.py` checks it (`dated_prose_findings`); the
  marker `dated-fact` is retired, and `source-date` marks a date that identifies a source, one to a line.

## 4.0.0 — 2026-12-22

- **Two statements about other formalizations withdrawn** (docs/FORMALIZATION_COMPARISON.md), which makes this
  release a major one.
  - The page said that per-proof lists of the propositions a proof uses and PM does not cite had not been found
    in the other projects' files. That overlooked records in three of them. principia-rewrite at `3f3bfc0` and
    Neo-Principia at `752b04e` mark individual steps as "Not cited" in 23 and 22 of their ✱2–✱5 proofs
    respectively, and l-pommeret's metadata at `3fb187a` compares its reading of PM's dependencies with the Lean
    proof's dependencies for 151 of the 188 ✱2–✱5 propositions. For 78 of those it lists the numbers it counts as
    additional.
  - The page told readers to treat every Neo-Principia proof counted from ✱9 on as unproved. That was too broad.
    Four admitted stand-ins for PM's rules of generalization (`n9_13`, `n10_11`, `ch13.n10_11_pred` and `n11_11`)
    each imply `False`, by derivations we compiled, so a proof that depends on one does not by itself establish
    its statement. Grouping proofs by PM number, every counted proof uses at least one of the four for 25 of 28
    numbers in ✱9, 35 of 47 in ✱10 and 56 of 66 in ✱11–✱14. This holds for none of the 186 in ✱2–✱5 or the one in
    ✱20. At ✱10·253 the proof free of the four gives only one direction of PM's equivalence.
- **Rows measured again** (docs/FORMALIZATION_COMPARISON.md). Neo-Principia at `752b04e` is compiled, and its
  number of proved assertions is read from Coq's `Print Assumptions`; the counts in its row are as before.
  principia-rewrite at `3f3bfc0`, with the same figures, and a note on how its proofs are built. PM-MATS at
  `53c587c`, described from its README and its guide. Lacrimae-Angeli at `dbdd4ac`, now a typed expression
  language with ✱1·7, ✱1·71 and ✱1·72 stated as axioms; it states no numbered assertion of PM yet. The
  denominator of ✱20–✱56 is 1367, as in data/vol1_items.json; the page still had 1366, the count before ✱24·51
  was added. ✱4·8 and ✱4·81 are said to be proved in Neo-Principia under names without the chapter number. The
  page's opening no longer dates the survey: the Measured column does. The documentation index now gives the same
  description.
- **What a shallow embedding shows** (docs/FORMALIZATION_COMPARISON.md): the page said that a proof in the host
  logic says nothing about PM's deductive system; it now says that such a proof does not by itself show that the
  statement is derivable from PM's primitive propositions, nor, where what it uses is inconsistent, that the
  statement holds, and that "Fits within PM" says what kind of foundation a project has, not how closely its
  proofs follow PM's.
- **Which proofs count as complete** (docs/FORMALIZATION_COMPARISON.md). The page now distinguishes admitted
  assertions and their variants from the primitive rules, definitions and auxiliary constants allowed in a proof.
  It also explains how extra hypotheses affect the count. The figures are unchanged. The note on this
  repository's row says that ✱22–✱25, proved after the row's commit, are not counted in it, where it had listed
  ✱22 onward as not done.
- **The roadmap's lines on these projects** (data/roadmap.json, docs/ROADMAP.md): the task of comparing
  formalizations no longer says that Neo-Principia's row is to be measured again; Lacrimae-Angeli is read at
  `dbdd4ac`; and the line that only two projects use PM's own ✱1 rules, which did not agree with the
  comparison's row for PrincipiaMathematica_Agda, now says which two the comparison marks as fitting within PM for ✱1–✱5.

## 3.0.0 — 2026-12-04

- **The drinker with quantifiers between, and p. 142 for one apparent variable per letter under A, C
  and L** (PM/Found9/Drinker.lean, PM/Found9/DrinkerTactic.lean, PM/Found9/SimulDrinker.lean,
  PM/Found9/RepOneVar.lean, PM/Found9.lean, AxiomCheck.lean, Checks/Star9Readings.lean,
  scripts/star9_readings.py, docs/STAR9_READINGS.md, docs/STAR9_FOUNDATION.md, docs/REPAIRS.md,
  docs/ARCHITECTURE.md, docs/PM_CLAIMS.md, README.md, data/roadmap.json, docs/ROADMAP.md): in every
  system, given a variable of every type, the drinker (∃c) g (c′) . χc ⊃ χc′, for every elementary
  function χ and any list g of intervening quantifiers whose bound variables do not occur in the
  matrix, is a theorem under the definitions as printed with any rule (`drinker9_printed`, from ✱9·1
  for a function constant at a proposition with apparent variables), so under A and in C without
  ✱8·13, and in ✱9+ (L), with Switch (`drinker9_plus`). 2.4.0's `drinker_printed` proves the case of
  no quantifier between, χ a predicate letter, under A from an individual alone; `drinker9_printed`
  assumes a variable of every type, so `drinker_printed` is not an instance of it. With ✱9·12 and a
  drinker as the premiss, the 70 combinations of ✱1·2–✱1·6 with each of p, q, r elementary,
  (x) . φx or (∃x) . φx, φ elementary, and with at least one quantified letter, are all proved in
  every system under A, in C without ✱8·13 and in L, given a variable of every type
  (`PrintedDrinker.t1_2` … `t1_6`, `WithSwitchDrinker.t1_2` … `t1_6`): among
  them the 19 that the search of PM/Found9/Simul.lean leaves under A, the 5 it leaves in C and the 14
  it takes there with ✱8·13, and the 7 it leaves in L, whose proofs use Switch through the drinker. As
  `Rep` restricted to letters with at most one apparent variable each: `RepOneVar`, with
  `rep_oneVar_printed` (A, C) and `rep_oneVar_plus` (L). Under B the 3 combinations of ✱1·6 that the
  search leaves stay open; the drinker step is not used there, since B's convention puts the negated
  drinker's (∃c′) before the conclusion's first existential quantifier. That the propositions of
  ✱2–✱5 hold for such letters (PM_CLAIMS.md A28, partly checked) is not shown. Nothing here proves or
  refutes `Rep`, or the admissibility of the prenex Switch, for any reading in general; for these 70
  expressions only the prenex form each reading's definitions give is examined. Given a variable of
  every type, for each of A, C and L and each of the 70 expressions, that reading proves the prenex
  form its own definitions give the expression; in that reading, a pair with this form second
  therefore satisfies the implication required by `PrenexAdm`, the admissibility of the prenex Switch.
  The totals of PM/Found9/Simul.lean (A 51, C 65, L 63, B 67), counting the searches and the separate
  derivation of ✱1·2 `x`, are unchanged.
- **Measurements for 3.0.0** (docs/VERIFICATION.md, docs/TYPES_DESIGN.md, scripts/README.md,
  docs/KERNEL_CENSUS.md, docs/STAR9_FOUNDATION.md, docs/STAR9_READINGS.md through
  scripts/star9_readings.py, docs/REPAIRS.md, docs/PM_CLAIMS.md, tests/test_star9_readings.py,
  scripts/kernel_census/KernelCensus.lean, scripts/kernel_census/type_as_term.lean, scripts/render.py,
  docs/HISTORY.md): the hand-written counts and file lengths name release 3.0.0. All 39 new public
  theorems under `PM` are axiom-free. None has an export name. AxiomCheck 2039 names (2000 before),
  2032 axiom-free, the other 7 as before; AllAxioms 3854 declarations under `PM` (3776 before) and 42
  private declarations, 40 using an axiom, as before; besides the rule's own statements, 38
  declarations that are not PM propositions use comprehension, as before. The kernel census puts
  Drinker and SimulDrinker in group (a), RepOneVar in (b) and DrinkerTactic, meta code outside `PM`
  that is part of no proof, in (m): (a) 1913 declarations (1828 before), (b) 1366 (1352), the
  derivation theorems D 1384 (1348), their closure 3275 (3188), with no axiom in it, (m) 202 (133),
  and no new entry at a universe level above `Type`; the declarations of (m) whose closure contains
  `propext` are 56 (29 before), `Classical.choice` 21 (11) and `Quot.sound` 21 (11). PM/Found9 has
  5928 lines with PM/Found9.lean (5188 before). PM_CLAIMS.md 34 rows checked, 22 partly checked and 13
  not attempted, as before. `lake build` 68 jobs (64 before). STAR9_READINGS.md, STAR9_FOUNDATION.md
  and REPAIRS.md say that the coverage figures of PM/Found9/Simul.lean are those of release 2.5.0,
  unchanged, and that the drinker counts and rule-occurrence measurements are for release 3.0.0.
  scripts/render.py 1.4.0 renders the history commit and the number of releases measured in a
  two-column table.
- **Wording, and a claim withdrawn** (docs/STAR9_FOUNDATION.md, docs/STAR9_READINGS.md through
  scripts/star9_readings.py, docs/PM_CLAIMS.md, docs/REPAIRS.md, docs/ARCHITECTURE.md,
  docs/VERIFICATION.md, data/roadmap.json, docs/ROADMAP.md, and comments in PM/Found9/Simul.lean,
  PM/Found9/Drinker.lean and Checks/Star9Readings.lean): the p. 142 totals of PM/Found9/Simul.lean and
  their lists of what is not covered are said to be the searches', counting the separate derivation of
  ✱1·2 `x`. Where the pages said that an existential quantifier "needs" the variable of a later
  universal one, they say that the definitions put it before a later universal one of the same type
  and that the search gives each (∃) a variable already introduced. The sentences that expected ✱8·13
  with a stroke that is not the principal one to cover cases of p. 142 say that those cases are proved
  without ✱8·13. STAR9_READINGS.md's row of results whose proofs use the rule names, for L, the 7
  combinations proved with drinkers, whose drinker uses Switch, and its column of Switch in L's proofs
  with drinkers is said to count static occurrences through lemmas. The prenex Switch's 70
  combinations are stated with the variable of every type that `PrenexSwitch.t1_3` takes. Under B,
  the search finds no proof of the three cases. This release withdraws the earlier claim that no proof
  of the search's shape exists, which 2.5.0 made for B's three combinations of ✱1·6 left open (`axa`,
  `axe`, `axx`): "no proof of that shape exists" in PM/Found9/Simul.lean, and "no proof of the search's
  shape" in docs/STAR9_READINGS.md and in docs/PM_CLAIMS.md (A28), on an argument that no theorem
  states. Whether B proves those cases remains open. Since it withdraws a released claim, this release
  is a major one.

## 2.5.0 — 2026-12-04

- **`Rep` and the prenex Switch** (PM/Found9/RepPrenex.lean, PM/Found9.lean, PM/Found9/Equiv.lean,
  PM/Found9/FromStar10.lean, AxiomCheck.lean, Checks/Star9Readings.lean, scripts/star9_readings.py,
  docs/STAR9_READINGS.md, docs/STAR9_FOUNDATION.md, docs/REPAIRS.md, docs/ARCHITECTURE.md,
  docs/PM_CLAIMS.md, README.md, data/roadmap.json, docs/ROADMAP.md): in every system, given a variable
  of every type, `Rep` (✱1·2–✱1·6 for every ✱9 proposition) holds under a reading exactly when the
  prenex Switch is admissible in it: whenever X and Y are two prenex forms of one expression, ⊢ X gives
  ⊢ Y (`rep_iff_prenexAdm`). So, given that assumption: with the prenex Switch, under each definitions
  of ∨, `Rep` is proved (`rep_prenex`) and ✱9's method agrees with ✱10's (`star9_iff_star10_prenex`);
  in C, `Rep` holds exactly when C proves every theorem of the definitions as printed with the prenex
  Switch (`rep_russell_iff`), and in A, L and B exactly when the reading proves every theorem of its
  own definitions with it (`rep_iff_ofPrenex`). Under A, C, L and B `Rep` is not proved, and no result
  here refutes it. The step from the admissible prenex Switch to `Rep` is an induction that replaces
  one letter at a time, not a normal-form proof: the roadmap task "A normal-form proof of Rep" is in
  progress, and its note says that the row names no reading, what is proved, and that the
  admissibility of the prenex Switch is open under each of A, C, L and B. Open question 7 of
  STAR9_FOUNDATION.md now asks whether the prenex Switch is admissible in C or in ✱9+, the sense in
  which the repository calls ✱8·13 and Switch derivable in each other's systems; given a variable of
  every type, it is question 1 (`Rep`) for those readings.
- **What `Rep` under A, C, L and B would take** (docs/STAR9_FOUNDATION.md §6, docs/ROADMAP.md): the
  sentences that said PM's "mere repetition" does not carry over to these readings, and that a proof of
  `Rep` would need a normal-form theorem or a completeness theorem, now say what is shown: the
  repetition is not shown to carry over, since the induction above takes its steps by the prenex
  Switch, which none of the four has as a rule and which is not shown admissible in any of them; given
  a variable of every type, a proof of `Rep` in one of them is a proof that the prenex Switch is
  admissible there, which a normal-form theorem or a completeness theorem could give. ROADMAP.md says
  that checking every theorem under both foundations waits for the task Rep, open under A, C, L and B,
  and that with the prenex Switch `Rep` is proved, given a variable of every type.
- **Wording** (docs/STAR9_FOUNDATION.md, docs/REPAIRS.md, docs/STAR9_DESIGN.md, docs/KERNEL_CENSUS.md,
  data/roadmap.json, docs/ROADMAP.md, scripts/star9_readings.py, docs/STAR9_READINGS.md, and comments in
  PM/Found9/Star9.lean, PM/Found9/Simul.lean, PM/Found9/FromStar10.lean, PM/Found9/RepPrenex.lean):
  Landini's completeness theorem gives first-order instances in L if its proof carries over to the
  Switch side condition used in reading L (`Sep`, REPAIRS.md R3), where the pages said only "if right".
  PM's propositions for one quantified letter are named ✱9·3–✱9·521, not ✱9·3–✱9·52, and §6 of
  STAR9_FOUNDATION.md says that ✱9·5–✱9·521 have the disjunctions in the order of ✱2·38, not the order
  of ✱1·6 that `Rep` states; STAR9_DESIGN.md quotes PM's claim of p. 138 rather than attributing it to
  ✱9·2–✱9·52. Open question 1 says that `star9_iff_star10` assumes both `Rep` and a variable of every
  type, and that the roadmap's normal-form task names no reading. STAR9_READINGS.md states `Rep.distrib`
  and `qthm_toF9` with both hypotheses. The prose lists of the kernel census's groups (a) and (b) name
  Star9_31Printed and RepPrenex, as the census programs do.
- **Measurements for 2.5.0** (docs/VERIFICATION.md, docs/TYPES_DESIGN.md, scripts/README.md,
  docs/KERNEL_CENSUS.md, docs/STAR9_FOUNDATION.md, docs/PM_CLAIMS.md, tests/test_star9_readings.py,
  scripts/kernel_census/KernelCensus.lean, scripts/kernel_census/type_as_term.lean): the hand-written
  counts and file lengths name release 2.5.0. Every new declaration is axiom-free, and none has an
  export name. AxiomCheck 2000 names (1968 before), 1993 axiom-free, the other 7 as before; AllAxioms
  3776 declarations under `PM` (3722 before) and 42 private declarations, 40 using an axiom, as
  before; besides the rule's own statements, 38 declarations that are not PM propositions use
  comprehension (33 before): `prenexAdm_of_rep`, `rep_iff_prenexAdm`, `rep_russell_iff`,
  `rep_iff_ofPrenex` and `star9_iff_star10_prenex` reach it through `thm9_toQ` and `qthm_toF9`, as
  `star9_iff_star10` does. The kernel census puts the new module in group (b): (b) 1352 declarations
  (1285 before), the derivation theorems D 1348 (1332), their closure 3188 (3131), with no axiom in
  it, and no new entry at a universe level above `Type`. PM/Found9 has 5188 lines with PM/Found9.lean
  (4748 before). PM_CLAIMS.md 34 rows checked, 22 partly checked and 13 not attempted, as before.
  `lake build` 64 jobs (63 before).

## 2.4.0 — 2026-12-03

- **Completeness of ✱9's working reading C for the expressions whose universal quantifiers come first**
  (PM/Found9/Herbrand.lean, PM/Found9/Expr.lean, PM/Found9/Completeness.lean, PM/Found9.lean,
  AxiomCheck.lean, docs/STAR9_FOUNDATION.md, docs/REPAIRS.md, docs/SEMANTICS.md, docs/ARCHITECTURE.md,
  docs/KERNEL_CENSUS.md, data/roadmap.json, docs/ROADMAP.md): ✱9's propositions written out as finite
  data, universal quantifiers then existential ones in front of an elementary expression, that are true
  under every assignment to their variables in every structure without abstraction (`QStruct`; only those
  every type of which has a value count) are theorems of C under every assignment to their real variables
  (an assignment gives a value to every variable of every type), in every system and every family of
  variables, without ✱8·13, so of A too (`complete_AE_russell`, `complete_AE_printed`); for the system
  without comprehension and ✱12·1 the two coincide on that class under the definitions as printed
  (`valid_iff_AE`). With one step of ✱8·13 after that theorem, the drinker, (∃x) : (y) . Px ⊃ Py, P a
  predicate letter and x, y individuals, is a theorem of C in every system, given a variable of every type
  (`drinker_russell`); under A, without ✱8·13, it is a theorem too, in every system, given an individual,
  by another route: ✱9·1, ✱9·12, ✱9·13 and ✱2·08 under the definitions as printed (`drinker_printed`). The
  roadmap task "C complete" was renamed: it now asks for truth in every structure without abstraction,
  because for the system without comprehension and ✱12·1 its former statement, over the structures of
  `thm9_sound`, which have abstraction, is false: (∃f) . f!x is true in all of them and is not a theorem
  of that system at the variables of a structure with one value at each type (`fnEx_models_not_thm9`).
  Open: the expressions with an existential quantifier before a universal one, in general, and `Rep`.
- **✱9's soundness stated with its structures** (scripts/star9_readings.py, docs/STAR9_READINGS.md,
  PM/Found9/Equiv.lean, PM/Found9/Syntax.lean, docs/PM_CLAIMS.md, docs/STAR9_FOUNDATION.md):
  `thm9_sound` is soundness in every structure with abstraction (`QModel`) that has an individual, and
  the sentences that said "every structure with an individual" now say so, since the pages also speak
  of structures without abstraction; PM_CLAIMS' A29 states ✱10's `qsound` for every `QModel`,
  including the one with no individuals, and A29, the docstring of PM/Found9/Equiv.lean and
  STAR9_FOUNDATION.md §6 state `consistent9` at the variables of `twoModel`, as it is proved. Where an
  equivalence or a validity in every structure needs every type to have a value, STAR9_FOUNDATION.md
  and the docstring of PM/Found9/Syntax.lean say so.
- **Measurements for 2.4.0** (docs/VERIFICATION.md, docs/TYPES_DESIGN.md, scripts/README.md,
  docs/KERNEL_CENSUS.md, docs/STAR9_FOUNDATION.md, docs/PM_CLAIMS.md, tests/test_star9_readings.py,
  tests/expected_levels.txt, scripts/kernel_census/KernelCensus.lean,
  scripts/kernel_census/type_as_term.lean): the hand-written counts and file lengths name release
  2.4.0. Every new declaration is axiom-free, and none has an export name. AxiomCheck 1968 names, 1961
  axiom-free, the other 7 as before; AllAxioms 3722 declarations under `PM` and 42 private
  declarations, 40 using an axiom, as before; besides the rule's own statements, 33 declarations that
  are not PM propositions use comprehension (30 before). The kernel census puts the three new modules
  in group (b): (b) 1285 declarations (847 before), the derivation theorems D 1332 (1303), their
  closure 3131 (2759), with no axiom in it, and two new entries at a universe level above `Type` in
  the closure of D, the auxiliaries of structural recursion on the new syntax (`PM.F9.EExpr.below`,
  `PM.F9.PExpr.below`). PM/Found9 has 4748 lines with PM/Found9.lean (3184 before). PM_CLAIMS.md 34
  rows checked, 22 partly checked and 13 not attempted, as before. `lake build` 63 jobs.

## 2.3.0 — 2026-12-03

- **The styles of predicativity differ in the system with comprehension and without ✱12·1 (test S2)**
  (PM/StylesDiffer.lean, PM/Models/Graded.lean, PM/Vol1.lean, PM/Pred/Styles.lean,
  PM/Pred/RealAsArgument.lean, PM/StylesEquiv.lean, AxiomCheck.lean, docs/TYPES_DESIGN.md,
  docs/SEMANTICS.md, docs/ARCHITECTURE.md, docs/PM_CLAIMS.md,
  docs/FORMALIZATION_COMPARISON.md, docs/VERIFICATION.md, README.md, data/roadmap.json, docs/ROADMAP.md):
  there, no two of the four styles prove the same formulas at every variable family
  (`styles_not_equiv`). ✱12·1 for (y) . ψ!(x, y), with ψ a real variable for a predicative relation of
  individuals, is a theorem only of the lowest-order style with the p. 55 reading; p. 171 (1)'s
  existential is a theorem of both lowest-order styles and not of the matrix style with the p. 54
  reading; and ✱12·11 for g x with an idle first-order argument, g a second-order function variable of
  individuals, is a theorem of the p. 55 styles and not of the p. 54 styles. Each theorem is proved by one
  comprehension step at every variable family, and each "not" is for the schema uniform in the variable
  family and, where present, in its function variable, shown in three variants of the Cohen model whose
  predicative functions of low order take crisp or clopen truth values; each is sound, at its own
  variables, for the systems without ✱12·1 and ✱12·11 of some of the four styles, with or without
  comprehension (`Graded.sound`). With `QThm.matrix_to_lowestOrder` and the new
  `QThm.asArgument_to_ownOrder`, over all variable families the
  matrix style proves strictly fewer formulas than the lowest-order style in each reading of real
  variables, and the p. 54 reading strictly fewer than the p. 55 reading in each reading of
  "predicative". PM_CLAIMS' B4 still does not hold as stated; that the matrix reading derives fewer
  without reducibility, which it called not proved, is now shown for the system with comprehension, over
  all variable families. These are facts about the systems as encoded here, not about PM's own system.
  Open: in that system, whether the matrix style with the p. 55 reading proves p. 171 (1)'s existential,
  and more generally whether every theorem of the lowest-order style with the p. 54 reading is one of the
  matrix style with the p. 55 reading. The roadmap's task for a model that sees orders stays in progress,
  and the task for PM's claims about reducibility no longer lists the two definitions of "predicative" as
  work to do.
- **Measurements for 2.3.0** (docs/VERIFICATION.md, docs/TYPES_DESIGN.md, scripts/README.md,
  docs/KERNEL_CENSUS.md, docs/PM_CLAIMS.md, scripts/kernel_census/KernelCensus.lean,
  scripts/kernel_census/type_as_term.lean): the hand-written counts and file lengths name release 2.3.0.
  Every new declaration is axiom-free, and none has an export name. AxiomCheck 1865 names, 1858
  axiom-free, the other 7 as before; AllAxioms 3410 declarations under `PM` and 42 private declarations,
  40 using an axiom, as before; besides the rule's own statements, 30 declarations that are not PM
  propositions use comprehension (25 before). The kernel census puts the two new modules in group (b):
  (b) 847 declarations (670 before), the derivation theorems D 1303 (1297), their closure 2759 (2744),
  with no axiom in it. PM_CLAIMS.md 34 rows checked, 22 partly checked and 13 not attempted, as before.
  `lake build` 60 jobs.

## 2.2.0 — 2026-12-03

- **What comprehension forces in a two-valued structure, and failure of ✱12·1 at the generic second-order
  function of individuals in the Cohen model (B11, partly checked)** (PM/Models/OwnVariables.lean,
  PM/Models/Cohen.lean, PM/Models/Finite.lean, PM/Vol1.lean, AxiomCheck.lean, docs/PM_CLAIMS.md,
  docs/SEMANTICS.md, docs/TYPES_DESIGN.md, docs/ARCHITECTURE.md, docs/VERIFICATION.md, README.md,
  data/roadmap.json, docs/ROADMAP.md): in each of the four styles, a two-valued structure without
  abstraction (`QStruct`) in which the system with comprehension and without ✱12·1 is sound at its own
  variables is a model of every system of that style, the full system included
  (`qsound_of_predicativeSound`). So a structure in which no predicative function of individuals has the
  truth table of some Boolean function of individuals is not a model of that system
  (`not_predicativeSound_of_omits`), and `ordStruct` is such a structure
  (`not_predicativeSound_ordStruct`): what the 2.1.0 pages gave as an argument is now a theorem, and no
  two-valued structure at its own variables separates the system with comprehension and without ✱12·1 from
  the full system, in any of the four styles. The Cohen model's truth values are the regular sets of
  Cohen's forcing conditions and its individuals the natural numbers; the systems without ✱12·1, with or
  without comprehension, are sound in it in each of the four styles (`Cohen.sound`), and ✱12·1 is not valid
  there for the generic second-order function of individuals (`Cohen.not_valid_red1_generic`). So ✱12·1 for
  a second-order function variable of individuals is not a theorem of those systems, in each of the four
  styles, as a schema uniform in the variable family and the function
  (`not_qthm_12_1_nonpred_without_red`), and acceptance test F4 passes for that schema. B9 and B11 stay
  partly checked, and the roadmap's task for a model that sees orders stays in progress: whether the styles
  differ without ✱12·1 is open, since `ordStruct` and the Cohen model treat the four styles alike.
- **✱13·101 with comprehension and without ✱12·1, by an exotic term** (PM/Exotic.lean, PM/Star13.lean,
  PM/Vol1.lean, PM/Orders.lean, PM/Pred/Curry.lean, AxiomCheck.lean, docs/PM_CLAIMS.md, docs/SEMANTICS.md,
  docs/ARCHITECTURE.md, docs/TYPES_DESIGN.md, data/roadmap.json, docs/ROADMAP.md): `ident_imp_of_rep` is
  ✱13·101's derivation
  with its line (1) as a hypothesis. With comprehension, in each of the four styles, ✱13·101 is a theorem
  for every function at a variable family whose variables of x's type have decidable equality
  (`nident_of_ne_compr`, `ident_imp_predicative_dec`), by comprehension at a formula with a hole that
  compares its argument with x: an exotic term that matches no finite formula of PM. This is a fact about
  the encoding, not about PM, and it does not answer PM's remark on p. 177. PM_CLAIMS' B9 no longer calls
  the case with comprehension and without reducibility open. The docstring of the order checker
  (PM/Orders.lean) no longer says that every formula of the project is written uniformly in the variable
  family, which the exotic term is not; PM/Pred/Curry.lean, which cited it, changes with it.
- **Whether the styles differ without reducibility: test S2, not F4** (PM/StylesEquiv.lean,
  PM/Pred/Styles.lean, docs/TYPES_DESIGN.md, docs/SEMANTICS.md, docs/ARCHITECTURE.md, docs/PM_CLAIMS.md,
  docs/FORMALIZATION_COMPARISON.md): the pages and docstrings that sent this question to test F4 (PM_CLAIMS'
  B4 among them) now say that it needs a model that validates comprehension in one style and not in
  another, which the Cohen model is not.
- **Measurements for 2.2.0** (docs/VERIFICATION.md, docs/TYPES_DESIGN.md, scripts/README.md,
  docs/KERNEL_CENSUS.md, docs/PM_CLAIMS.md, scripts/kernel_census/KernelCensus.lean,
  scripts/kernel_census/type_as_term.lean, scripts/gen_axiomcheck.py, README.md): the hand-written counts
  and file lengths name release 2.2.0. Every new declaration is axiom-free, and none has an export name.
  AxiomCheck 1793 names, 1786 axiom-free; its descriptions now say that, besides every public theorem, it
  lists the public `def` and `abbrev` declarations written in the source whose full names contain "model",
  ignoring case, not every definition of a model (not those of `ordStruct` or of the Cohen model, which
  AllAxioms covers); AllAxioms 3265 declarations under `PM` and 39
  private declarations, 40 using an axiom, as before; besides the rule's own statements, 25 declarations
  that are not PM propositions use comprehension (RedCheck; 9 before, a figure that did not count the seven
  declarations of ✱9's own method). The kernel census puts the three new modules in group (b): (b) 670
  declarations (515 before), the derivation theorems D 1297 (1293), their closure 2744 (2730), with no
  axiom in it. PM_CLAIMS.md 34 rows checked, 22 partly checked and 13 not attempted, as before. `lake
  build` 58 jobs.

## 2.1.0 — 2026-12-03

- **Four underivability results for PM's examples** (PM/Models/Finite.lean, PM/Star14.lean, PM/Star20.lean,
  AxiomCheck.lean, docs/PM_CLAIMS.md, docs/ARCHITECTURE.md, docs/SEMANTICS.md, docs/TYPES_DESIGN.md,
  docs/VERIFICATION.md, scripts/README.md, data/roadmap.json, docs/ROADMAP.md, tests/test_roadmap.py):
  E1, p. 10: "p ⊃ q . ⊃ . q ⊃ r : ⊃ . p ⊃ r", which PM calls "in general untrue", the letters and signs of
  ✱2·06 with the dots placed otherwise, is not a theorem of ✱1–✱5 (`not_thm_syll_regrouped`): p true, q and r
  false make it false in the two-valued interpretation of p. 120, evaluated in the finite model through
  `liftThm`. E3, p. 155: the converse of ✱10·5, which PM calls false (`not_qthm_converse_10_5`). E5, p. 188:
  ✱14·17 with ⊃_ψ in place of ≡_ψ and the same scopes, which PM says "we do not have"
  (`not_qthm_14_17_fimp`). E6, p. 87: ẑ(φz) = ψ!ẑ . ẑ(φz) = χ!ẑ . ⊃ . ψ!ẑ = χ!ẑ, where PM says we may have
  the premises "without having" the conclusion, with ✱20·01 and ✱13·01 as macros (`not_qthm_cls_ident_fn`).
  Each of E3, E5 and E6 is not a theorem of ✱10's method in any system, with or without ✱12·1, ✱12·11 and
  comprehension, in every style, as a schema uniform in the variable family and the displayed arguments; E3
  and E5 are refuted in `twoModel` (E5 by PM's own reason, a description that does not exist). E6 is true in
  the models in which formally equivalent functions are identical, so it is refuted in a new one,
  `tagModel` (`tagFinModel`, `Ty.shTag`): a function value is a truth table with a tag beside it, which
  application ignores, so that two functions may be "formally equivalent without being identical", as PM
  says on the same page. E1, E3, E5 and E6 are checked; as for E4, the quantified ones by ✱10's method. E2's
  "not symmetrical" and E7 are not attempted. docs/PM_CLAIMS.md's section E is now headed "Negative claims
  in PM", and the roadmap's task for it is "Countervaluations and countermodels for PM's negative claims".
- **A structure that sees orders, and ✱13·101 without ✱12·1 and comprehension (B11, partly checked)**
  (PM/Models/Finite.lean, PM/Star13.lean, AxiomCheck.lean, docs/PM_CLAIMS.md, docs/SEMANTICS.md,
  docs/TYPES_DESIGN.md, docs/ARCHITECTURE.md, docs/VERIFICATION.md, docs/KERNEL_CENSUS.md,
  tests/expected_levels.txt, data/roadmap.json, docs/ROADMAP.md, README.md): a `QStruct` is a structure
  without abstraction (a `QModel` without `lam1`, `lam2`), evaluated by `QF.evalS`; `qsound_base` proves, by
  induction, ✱1–✱11 sound in every one for every system without comprehension and without ✱12·1, ✱12·11
  (`Sys.base`, in every style), a sufficient condition and not a necessary one, and `not_qthm_of_struct`
  turns a falsifying structure into a non-theorem. In `ordStruct` (`Ty.shOrd`, `ordAp1`, `ordAp2`: two
  individuals) the predicative functions of individuals are the two constants and the second-order ones all
  four Boolean functions, so it sees orders. `not_qthm_ident_nonpred_without_red` (p. 177):
  x = y . ⊃ . gx ⊃ gy, with g a second-order function of individuals, is not a theorem of any system without
  ✱12·1, ✱12·11 and comprehension, as a schema uniform in the variable family and the displayed arguments;
  with ✱12·1 it is (`q13_101`). So B11, PM's remark that but for ✱12·1 two terms might agree in respect of
  all predicative functions and not of all non-predicative ones, is checked for those systems only, and B9's
  remark that ✱13 could not do without ✱12·1 is shown for them. With comprehension and without ✱12·1 (the
  predicative fragment) neither is attempted: for each of the four project styles, comprehension at a
  structure's own variables requires a predicative representative of every Boolean function of individuals
  (an argument, not a Lean theorem), so that needs another kind of model, and test F4 stays skipped. For
  each of the four styles in `PM/Pred/`, `ordStruct` validates exactly the base system, with comprehension
  and reducibility both disabled (for comprehension by that argument); the README's limit on orders,
  docs/SEMANTICS.md, docs/TYPES_DESIGN.md §6 and the roadmap's known limits say so, and that the models of
  the full system forget orders. The roadmap's task for a model that sees orders is in progress, and its
  note says that `ordStruct` distinguishes the base system from the system with reducibility alone.
  docs/VERIFICATION.md says that `qsound` and `qsound_base` are proved by induction, and which models the
  consistency proofs and the counter-models use.
- **Measurements scoped to their release** (docs/TYPES_DESIGN.md, docs/VERIFICATION.md,
  docs/STATEMENT_MUTATION.md, docs/PM_CLAIMS.md, scripts/README.md, docs/KERNEL_CENSUS.md, scripts/charts.py,
  docs/charts/): several hand-written counts name the release they were
  measured at (2.1.0, or 2.0.0 for the statement mutation's count of theorems), and the history chart's
  description names each release's version beside its date. Counts: PM_CLAIMS.md 34 rows checked, 22
  partly checked and 13 not attempted (30, 21 and 18 before); AxiomCheck 1735 names, 1728 axiom-free;
  AllAxioms 3146 declarations under `PM` and 31 private declarations, 40 using an axiom, as before; every
  new declaration is axiom-free, and none has an export name. The kernel census has `PM.QStruct` beside
  `PM.QModel` among the sorts in `Type 1` of the closure of (a), reached from the counter-models and from
  no derivation theorem (tests/expected_levels.txt); the closure of the derivation theorems is unchanged
  (2730 declarations). `lake build` 55 jobs.

## 2.0.0 — 2026-12-03

- **✱9·31 derived under the definitions as printed, by another route than PM's** (PM/Found9/Star9_31Printed.lean,
  PM/Found9.lean, PM/Found9/Simul.lean, PM/Found9/Star9.lean, Checks/Star9Readings.lean,
  Checks/PinnedStatements.lean, scripts/star9_readings.py, docs/STAR9_READINGS.md, scripts/progress.py,
  scripts/render.py, README.md, docs/STAR9_FOUNDATION.md, docs/REPAIRS.md, docs/PM_CLAIMS.md,
  docs/ARCHITECTURE.md, data/roadmap.json, docs/ROADMAP.md, data/README.md, data/star9f_ledger.json,
  AxiomCheck.lean, scripts/kernel_census/KernelCensus.lean, scripts/kernel_census/type_as_term.lean,
  tests/expected_levels.txt, docs/KERNEL_CENSUS.md, tests/test_star9_readings.py, tests/README.md,
  docs/VERIFICATION.md, docs/TYPES_DESIGN.md, docs/STATEMENT_MUTATION.md, scripts/README.md,
  tests/test_progress_record.py):
  `f9_31_printed` derives ✱9·31 under reading A from ✱9's primitive propositions with no rule that changes
  the order of quantifiers, by ✱9·1 for a function that contains an apparent variable, ✱9·11, ✱9·12,
  ✱9·13 and an elementary tautology obtained from the completeness of ✱1. The same proof gives ✱9·31 in C
  without ✱8·13 (`f9_31_printed_any`) and in L without Switch (`f9_31_plus_any`), as the propositions
  that `f9_31_russell` and `f9_31_switch` prove; Checks/PinnedStatements.lean pins the three statements.
  A review found the route; the record had called a derivation under A open. PM's step (3)–(4) is still not
  a definitional rewrite under A or L (`f9_31_step`, `f9_31_step_plus`), so ✱8·13 and Switch are needed to
  follow PM's demonstration of ✱9·31, not to derive it, and under A ✱9·31 is derived, though not along
  PM's lines; the route's two qualifications are stated once, in docs/STAR9_READINGS.md. Counted as reading
  B's ✱9·31 already was, by its separate proof, p. 142 for one apparent variable per letter is 51 of 70
  under A (50 found by the search, as before, and ✱1·2 `x`, which is ✱9·31), 65 in C (51 without ✱8·13 and
  14 with it, 15 exchanges of (x)(∃y) and 3 of (∃x)(∃y)), 63 in L (49 without Switch and 14 with it) and
  67 under B. docs/STAR9_READINGS.md has a new row, what each reading derives without an exchange rule by
  any route (28 of 28 in each); the README's sentence on ✱9 by its own method, generated from it
  (progress.py 1.5.0, render.py 1.3.0), says that ✱9·31 is derived under A by another route.
  progress.py computes that row from the row of results whose proofs use the rule where a commit's
  table predates it, and `--update` computes all three output texts before opening any destination for
  writing. The new theorems have no export names (scripts/export_names.py exports the propositions of
  PM/Found9/Star9.lean). The kernel census counts the new file among the derivations (group (a));
  through `complete`, the closure of (a) has two more declarations used at a universe level above
  `Type`, `List.cons.noConfusion` and `List.eraseDupsBy.loop.eq_def`, which the closure of the
  derivation theorems already had (tests/expected_levels.txt); no kernel feature is added. The argument
  that B's three combinations of ✱1·6 left open have no proof is narrowed to proofs of the search's shape,
  in which ✱9·1 introduces each (∃) from a variable already introduced: the route of ✱9·31 gets past the
  same kind of obstacle, and whether a longer route proves them is open.
  The roadmap's task for p. 142 is renamed "The one-variable cases of p. 142 left in each reading: derived
  by ✱9's method, or shown underivable" (short name "p. 142's one-variable cases"), since ✱9·31 is
  derived under every reading. Counts: AxiomCheck 1726 names, 1719 axiom-free; AllAxioms 3111
  declarations under `PM` and 31 private declarations, 40 using an axiom; the statement mutation's
  quick tier 1791 theorems, the 316 check theorems among them, and 1039 hypotheses, none unused;
  `lake build` 55 jobs. This release withdraws the earlier exclusion of all proofs by ✱9·13, ✱9·1
  and ✱9·11 alone for the three reading-B cases, so it is a major one.

## 1.1.0 — 2026-12-02

- **Each principle stated once, and no notes of who edited a page and when** (docs/PRINCIPLES.md,
  docs/ROADMAP.md, docs/MAINTAINING.md, docs/TYPES_DESIGN.md, docs/VERIFICATION.md,
  docs/FORMALIZATION_COMPARISON.md, CONTRIBUTING.md, CHANGELOG.md, tests/test_doc_hygiene.py,
  tests/README.md): docs/PRINCIPLES.md is the one home of the project's principles. docs/ROADMAP.md's
  "Principles" section restated three principles and was the only home of a fourth, "One source, many
  checkers", which is now PRINCIPLES.md §8; the section points to all four and keeps only its own rule that
  every row of PM_CLAIMS.md belongs to one task. Where the copies differed, PRINCIPLES.md §6 now points to the
  roadmap's four evidence levels for prior work (it listed three), and the roadmap's note on which pages
  PM_CLAIMS.md covers, older than that page's own Scope paragraph, gives way to it. Other rules stated twice
  now point to their home: the forbidden constructs to docs/VERIFICATION.md, the standard of fidelity to
  docs/FIDELITY.md, the opt-in rules and slips in the print to docs/PRINCIPLES.md, the two commits of an
  update to docs/MAINTAINING.md, and which page changes when to docs/README.md; the version rule is stated
  once, in this file. The lines that said who edited a page and when (three in PRINCIPLES.md, three heading
  suffixes in TYPES_DESIGN.md, the roadmap's out-of-date note of when it was revised,
  FORMALIZATION_COMPARISON.md's note of its move) are removed, and docs/MAINTAINING.md says where such notes
  go. tests/test_doc_hygiene.py fails on such a note and on a principle restated outside PRINCIPLES.md. No
  figure and no claim changed.
- **The roadmap's line on Neo-Principia is worded more fairly, and its count is corrected** (data/roadmap.json,
  docs/ROADMAP.md). It said a shallow embedding "is known to have stalled" at ✱20 and called that project's
  audit "a failure report to learn from". The roadmap now describes what Neo-Principia reached at ✱20 and
  cites its audit on scoping, reducibility and Rocq's equality, and calls the audit a careful record to learn
  from. The count in `pm/ch20.v` (at `752b04e`) is corrected to 77 active `Admitted.` commands: the earlier
  count of 78 included a declaration inside a Rocq comment. A corrected figure, so this release is a minor
  one.

## 1.0.0 — 2026-11-30

- **pm.mm: ✱1–✱5 in Metamath, exported from the Lean derivations** (metamath/pm.mm,
  metamath/pm-unfolded.mm, scripts/pm_mm/, data/pm_mm_index.json, docs/PM_MM.md, docs/PM_MM_INDEX.md,
  tests/test_pm_mm.py): 193 theorems, 193 of the 195 of the first subject of
  proof-checking-across-foundations, each written mechanically from the Lean proof term of the theorem of
  the same name, on PM's own primitive propositions, rule and definitions and no set.mm;
  metamath/pm-unfolded.mm has the same theorems and proofs with every definition unfolded, on ✱1·1–✱1·6
  in ∼ and ∨ alone. Lean checks each `$p` with its `$e`, and the `ax-` and `df-` statements, against the
  Lean declarations, token for token. CI fetches three Metamath verifiers (metamath.exe, checkmm,
  mmverify.py) at pinned commits and requires each to accept both databases and to reject a copy of each
  with one step of a proof altered. docs/ROADMAP.md's section on the work tracked elsewhere now says that
  this export exists; checking it with six verifiers is tracked on the other board.
- **pm.mm's pages after the export landed** (docs/PM_MM.md, docs/README.md, docs/MAINTAINING.md,
  tests/test_roadmap.py): docs/PM_MM.md says which Lean files the derivations come from without referring
  to the branch it was written on, and cites the Metamath harness of proof-checking-across-foundations at
  its commit `840d746`, whose README describes that project's check of pm.mm as committed at `7c9b1fa`,
  with the scripts it publishes and what the check does and does not show; docs/README.md lists
  docs/PM_MM.md and docs/PM_MM_INDEX.md; docs/MAINTAINING.md's known limit (a) is stated for releases other
  than the newest, and limit (d) in the terms of the two-commit procedure it refers to; a test's docstring
  describes the export as present. No code and no check changed.
- **Corrected A12.** In readings A, C and L, `Rep.distrib` proves ✱10·12 for every p given `Rep` and a
  variable of every type. Whether those hypotheses are necessary remains open. (The entry of 2026-10-12
  said that it does so "only given" them.)
- **A version for the record** (CHANGELOG.md, CITATION.cff): this entry is the first with a version, by the
  rule above; `tests/test_record_version.py` checks that CITATION.cff gives the newest version and its date.
- **A front page that rarely moves** (README.md, docs/MAINTAINING.md, CONTRIBUTING.md, docs/README.md):
  routine updates go to docs/PROGRESS.md and leave the README alone; docs/MAINTAINING.md says what a routine
  update touches and what counts as a major milestone, and docs/README.md gives each page how often it
  changes. Off the README: the detailed counts of ✱9 under its four readings, which stay on
  docs/STAR9_READINGS.md, where each was already stated and pinned; the README keeps one generated sentence
  of what ✱9 by its own method derives under each reading, read from that page and the ledger (reading A
  with the convention it adds where ✱9 gives no order for two quantifiers, and how many of what A derives
  follow a printed demonstration and how many reconstruct a hint), and the
  condition under which ✱9's method agrees with ✱10's (a variable of every type and `Rep`, PM's claim of
  p. 142, which is not proved; docs/STAR9_FOUNDATION.md); the status table, now generated at the
  commit of the other tables, with its notes and the list of what is not yet done, to docs/PROGRESS.md; the
  check counts of "Build and check", already in docs/VERIFICATION.md; and the roadmap's lists of tasks,
  already in the tables of docs/ROADMAP.md. The README shows how many of the roadmap's milestones are met,
  generated from data/roadmap.json, and one chart. The tests that pinned README text pin the same
  statements where they now are; `render.py --check` fails if a region of the README that it writes differs
  from what it renders from the data, and `tests/test_progress_record.py` pins the README's paragraph on
  where the figures are, word for word.
- **The progress record as data, with charts** (data/progress.json, scripts/progress.py, scripts/render.py,
  scripts/charts.py, docs/charts/, docs/PROGRESS.md): `progress.py --update` writes everything the tables
  and charts show, for the commit it names, and what the standing checks cover, counted from the files they
  read; `progress.py --check` fails if any of it differs from what git gives. The item lists that give the
  totals (data/vol1_items.json, data/vol2_labels.json) are read from the commit measured, like the Lean
  files. Charts, each drawn for GitHub's light and dark themes and shown through a `<picture>` element: Vol I
  and its ranges, with Vol II given as its count of numbered labels, definitions included, since its
  assertion total is unknown; Vol I by chapter; the standing checks; the roadmap's milestones. No count
  changed: the tables now name the current commit, with the same counts as at `22c5aff`. Vol II's proved
  share, given there as 0% of its numbered labels, is no longer given: those labels include definitions and
  are not a count of its assertions, whose total is unknown, so the table shows a dash and
  data/progress.json gives the assertion total and the share as null.
- **Progress over time** (data/progress_history.json, docs/HISTORY.md): Vol I's counts at each dated release
  of this changelog, measured from git by `progress.py` at a commit chosen by rule, never typed, then stored
  and kept: a daily snapshot, the last commit whose changelog has the release as its newest entry and whose
  commit date (UTC) is on or before the release's date, so that no work committed later is credited to it
  when it is chosen, frozen once stored (only the newest release's commit moves, until the next heading
  appears). A stored commit is kept while it is an ancestor of the commit measured, by any parent, so that a
  branch landed by a merge commit keeps its measurements; one that is not stops `progress.py`, which names the release. A
  heading corrected later keeps its commit once the history's `"renamed"` table, which the maintainer
  writes, says so; `progress.py` infers no correction, and a stored heading that the changelog no longer
  has stops it until that table says what became of it. docs/MAINTAINING.md lists the known limits of this
  record. The rules and each commit's date are shown with the table.
  2026-10-04 and 2026-10-08 cannot be measured by today's script, and are recorded with the reason. A new
  dated release makes `progress.py --check` fail until it is measured.
- **The roadmap's charts in the same palette, light and dark** (scripts/roadmap_chart.py, docs/roadmap/,
  scripts/check_svg.py): each chart is a pair of files; a task's status has its colour as well as its
  shape. The alternative text of the overview, which gave five milestones where the data has six, is now
  generated from the data. `check_svg.py` checks that each file is one theme of a pair and that the two
  differ only in colour: the same size, texts and element tree (each element inside the same parent, and
  each run of text in the same place among its parent's child elements), with the same attributes once
  every colour is set aside, whichever file of the pair is named.
- **Checking underneath is planned on its own board** (data/roadmap.json, docs/ROADMAP.md, README.md,
  scripts/roadmap_chart.py, scripts/render.py): the roadmap's group "Checking underneath" and its two
  milestones, Lean's kernel fragment verified and The derivations' fragment of Lean grounded in ZF, are
  planned and tracked on the board of proof-checking-across-foundations. This plan keeps three groups and
  four milestones, links each moved part to its place on that board (the address given once in the data),
  and keeps the moved tasks and milestones as they stood, with no state changed. What this repository has
  done of that work, the census of the kernel features it uses and the re-check of the build by con-leche,
  stays documented here (docs/KERNEL_CENSUS.md, docs/VERIFICATION.md). Checking the Metamath export (the entry
  above) with Metamath verifiers is tracked on the other board. The moved tasks' status, as kept, is a
  column of docs/ROADMAP.md's table; the README names both companion repositories, from data/roadmap.json.
- **✱9 and ✱10 counted by ✱10's method, said so** (scripts/progress.py, scripts/charts.py, scripts/render.py,
  docs/PROGRESS.md, README.md): the chapter tables count ✱9 and ✱10 by ✱10's method (PM/Star10.lean), which
  keeps no per-proposition ledger; the chart, its labels and footnote a now say so, from flags in the record
  (`star10_method`, `own_method`), and point to docs/STAR9_READINGS.md for ✱9 by its own method (PM/Found9/,
  data/star9f_ledger.json), which the tables do not count. README.md and docs/PROGRESS.md give what ✱9 by its
  own method derives under each reading, generated from the record (`star9_own_method`), which reads it from
  docs/STAR9_READINGS.md's summary table and the ledger; `tests/test_star9_readings.py` pins that sentence.
- **The progress record checks more** (scripts/progress.py, tests/test_progress_record.py, tests/run_all.sh):
  `progress.py --check` fails if a file the record is measured from changed after the commit it names, if
  the measurement reads a file its list of inputs does not cover, and if a release a committed history
  measured is no longer measured, under its heading or the one the history's `"renamed"` table takes it to,
  or is no longer in the history with nothing in that table to say what became of it (every committed
  version reachable from HEAD is read, a merged side branch's included), if CHANGELOG.md's dated releases, in
  order, are not those the history was measured for, and if a heading names a date or a version but is not
  in the form of a release heading (a heading indented by up to three spaces, as Markdown allows, is read
  the same); only a file, or a field of a record in one, that the commit lacks makes a release not
  measurable, decided where it is read, so a fault of the script, or any other failure of `git`, stops the
  run. The ✱9 ledger's rows checked by
  Checks/LedgerCheck.lean are a row of the checks, tied to that check's output. Commit dates are read in UTC.
  `roadmap_chart.py --check` is a step of `tests/run_all.sh`. docs/MAINTAINING.md: an update is two commits,
  the work and then the record, squashed or not. data/roadmap.json: the groups' unread `tagline` is gone (the
  moved group keeps its own, as it moved). docs/ROADMAP.md and docs/VERIFICATION.md no longer imply that the
  checking underneath grounds the fragment in plain ZF first: the order of those steps, and which base comes
  first, is on the board that tracks it.
- **Three places where the transcription differs from the 1910 print, found by comparison, not by a proof**
  (docs/FIDELITY.md): ✱35·89's enunciation, where the transcription applies Whitehead and Russell's own
  correction from Vol II, `(α ↑ γ)` for the print's `(β ↑ γ)`; the brackets of `∼(∃ ! β)` in its Dem., which
  the transcription drops; and ✱81·23, where it applies the Vol II correction in the Dem. but not in the
  enunciation. Linsky's list of second-edition changes (2011, p. 28) identified the two propositions.
  Comparing the transcription with page images of the 1910 print revealed the three differences, and the Vol
  II errata page confirmed the two published corrections. No statement or proof changes, and `data/vol1.jsonl`
  is unchanged: it takes both enunciations from the transcription.

## 2026-11-28

- **✱9 by its own method: the summary overstated what is checked against PM's text** (docs/STAR9_READINGS.md,
  README.md, docs/REPAIRS.md, docs/STAR9_FOUNDATION.md, docs/ARCHITECTURE.md, docs/PM_CLAIMS.md,
  docs/NAMING.md, CITATION.cff, data/star9f_ledger.json, data/naming/readings.json, and the docstrings of
  PM/Found9/Star9.lean, System.lean, Syntax.lean and Equiv.lean). It said that 27 of the 28 numbered ✱9
  propositions are derived "along PM's Dem. lines" under the definitions as printed, and that 47 of "the 48
  steps PM justifies by definitions" are definitional rewrites. PM prints a demonstration for 12 of the 28
  (✱9·2, ✱9·21, ✱9·22, ✱9·3, ✱9·31, ✱9·32, ✱9·34, ✱9·36, ✱9·4, ✱9·5, ✱9·51, ✱9·52) and only a hint for the
  other 16, whose proofs here are our reconstructions (three of those hints, at ✱9·23, ✱9·24 and ✱9·25, name
  their warrants, and the proofs use them); of the 27 derived as printed, 11 follow a printed demonstration
  and 16 a reconstructed hint. Across the readings, 8 of the 28 ledger rows record a proposition that the
  proof uses and PM does not cite there; under A, C and L it is 7, under B 8, counts of the proof terms'
  dependencies; the split by reading is assigned in the generator (`EXTRA_READINGS` in
  scripts/star9_readings.py) from the proof's branch structure, and Checks/LedgerCheck.lean checks the
  rows' constants pooled across the readings, not the split (✱9·3's ✱2·08 comes in only through B's branch
  of `allImp`, by a general helper whose case for ✱9·3 is ∃-introduction alone).
  Of the 48 lines that cite a definition, counted by the kind of proof, 27 are
  in PM's printed demonstrations, 20 in our reconstructions of hints (their justifications are ours, except
  ✱9·25's, `[✱9·23.(✱9·04)]`, which is PM's printed hint) and 1 in ✱10·01. On 47 the definitional part checks
  under the definitions of every reading: on 42 the line is the Lean proof's line before rewritten, on 4
  (lines (2) and (3) of ✱9·5 and ✱9·501) what the rule ✱9·1 or ✱9·13 cited on the same line gives from the
  line before, on 1 (✱9·25) the instance of ✱9·23 that it cites. Of PM's 27 printed lines it checks on 26
  under the definitions as printed; the other is ✱9·31's line (4), the second of the two misapplications of
  ✱9·03 that Landini (2000, §4) identified. The Lean proof of ✱9·3 takes its line (4) from line (2), with no
  step for line (3), and states it for each x where PM asserts it as a universal, (x) :. φx . ∨ . (y) . φy : ⊃
  . φx (the module docstring and STAR9_FOUNDATION §5 had said that every line citing a definition is stated in
  its printed form); PM_CLAIMS A10 now gives its range as ✱9·3–✱9·521, 9 demonstrations and 13 hints. The four
  ✱10 results are derived by ✱9's method: ✱10·11 by PM's hint, ✱9·13 (`Thm9.gen`); ✱10·01, for elementary
  φ, with no proof of PM's to follow there; ✱10·1 without the hinted ✱9·2, which ✱9 proves for elementary
  functions; ✱10·12 without the hinted ✱9·25, as Id for elementary p and every φ, its two sides being the
  same proposition by ✱9·04 (p.
  146). CITATION.cff and README.md now describe following PM's Dem. lines and hints as the project's aim, with
  stated exceptions; say that the proofs are derived from PM's primitive propositions except where a
  registered repair adds a rule (✱8·13 carried over in C, Landini's Switch in L), as docs/PM_CLAIMS.md now
  says of PM/Found9; and give the ledgers' coverage as ✱2–✱5, ✱9 by its own method and the formalized chapters
  from ✱11 through ✱25 (✱1 has no ledger rows; ✱9–✱10 by ✱10's method have no ledger). ✱9 prints no definition
  for two quantifiers of the same kind, which ✱9·3 and ✱9·31 need; the order used (R2) is that of PM's own
  last lines of ✱9·3 and ✱9·31 and of ✱8, and with Landini's ✱9·yy and ✱9·zz instead the same 27 propositions
  are derived, without Switch. README.md, docs/STAR9_READINGS.md, docs/REPAIRS.md, docs/STAR9_FOUNDATION.md,
  docs/NAMING.md, data/naming/readings.json and PM/Found9/System.lean now say that Russell printed ✱8·13 for
  the second edition's ✱8 (Appendix A) and that carrying it over to ✱9 is our transposition (R1), rather than
  calling reading C the authors' own fix or repair. Also corrected: the restriction on the side condition of
  ✱8·13 and Switch is not stated by the wording of ✱8·13 or by the sentence of Switch quoted from Landini's p.
  64, and whether the rest of his paper states it is not yet checked (the docs had said "Landini's wording"
  without that limit); the claim that the restriction "holds of itself" where every function has one variable
  is withdrawn, since (x) : (∃y) : (z) . (χx ≡ χz) ∨ (χy ≡ ∼χz) is valid and the exchanged proposition is
  false for every χ that is not constant; the counterexample to the unrestricted rule bound (z) twice in its
  prose (docs/REPAIRS.md, docs/STAR9_FOUNDATION.md, Equiv.lean); the census of PM/Found9 gave 3033 lines, and
  the files now have 3049. `tests/test_star9_readings.py` now recomputes these counts from the ledger,
  data/vol1.jsonl and the proofs, and pins the statements of them that README.md, docs/ARCHITECTURE.md,
  docs/REPAIRS.md, docs/STAR9_FOUNDATION.md, docs/PM_CLAIMS.md, docs/ROADMAP.md, data/roadmap.json,
  data/README.md and PM/Found9/Star9.lean copy by hand, each listed in the test (`hand_copied`); changing any
  number of a listed statement fails, which a test checks for each one. No statement or proof changes.

- **The corrections at ✱23·81, ✱25·37 and ✱25·412 were published by Whitehead and Russell** (docs/FIDELITY.md).
  They are entries of Whitehead and Russell's own "Additional Errata to Volume I", printed in Vol II (1912),
  p. [viii], which change `∸R ⪽ ∸S` to `∸S ⪽ ∸R` at ✱23·81 (p. 228), `zRw` to `zSw` at ✱25·37 and `R` to
  `S` at ✱25·412 (both p. 242). The Gutenberg transcription of Vol I (#78050) applies them, as its
  Transcriber's Note says of the errata of all three volumes. They were found in the Gutenberg
  transcription of Vol II (#78255) and checked against a scan of Vol II (docs/FIDELITY.md). No statement or
  proof changes. The notes that said their source was not yet identified now name it, in docs/FIDELITY.md,
  docs/ARCHITECTURE.md, PM/Star23.lean, PM/Star25.lean, the ✱23 and ✱25 ledgers (data/star23_ledger.json,
  data/star25_ledger.json), data/roadmap.json and docs/ROADMAP.md (regenerated by scripts/roadmap_chart.py).

## 2026-10-18

- **The second edition prints ✱22·84 and ✱22·85 with ∨ too** (docs/FIDELITY.md). In the 1963 impression of
  Vol. I of the second edition (p. 211), ✱22·84 and ✱22·85 have the pointed ∨ between −α and −β, and ✱22·86
  and ✱22·87 the rounded ∪, as in the 1910 print.

## 2026-10-17

- **Universe levels ratcheted** (docs/KERNEL_CENSUS.md). `scripts/kernel_census/census.py --ratchet` now also
  compares the declarations used at a universe level above `Type` (48 in the closure of D, 49 in the closure
  of (a)) with `tests/expected_levels.txt`, so a new one fails the census ratchet like a new kernel feature,
  and a vanished one fails too. A new test checks that the module lists of
  `scripts/kernel_census/type_as_term.lean` equal the census's groups.
- **Transcription data: the Dem. lines of 34 more records.** `scripts/parse_vol1.py` now also reads Dems set
  `\begin {array}` (with a space), `align`, `align*` or `aligned`, and a Dem. of one displayed line. In
  `data/vol1.jsonl`, 34 of the 40 records with a Dem. and no lines gain them (✱2·53, ✱3·24, 11 of ✱4–✱5, 12
  of ✱9, 4 of ✱20, ✱40·71, ✱73·28, ✱73·801, ✱73·81, ✱96·502); the other 6 give the Dem. in words. A line
  whose cells after the first hold nothing but its label, which the parser recorded as hint with an empty
  formula, is now the formula, as a line without `&` is: 251 lines of 115 records (114 that already had
  lines, and ✱5·16).
  No other field of any record changed, and `PM/Statements.lean` regenerates unchanged.
- **The second edition prints the three apparent slips too** (docs/FIDELITY.md). ✱4·32, ✱4·43 and ✱10·27
  read as in the 1910 print in a 1963 impression of Vol. I of the second edition, which has no list of
  errata.

## 2026-10-16

- **✱2–✱5 closer to PM's own proofs** (docs/FIDELITY.md, "By chapter"). 22 proofs of `PM/Replay.lean` that
  needed propositions PM does not cite now follow PM's Dem. or hint with its citations alone (`FAITHFUL`), and
  the 11 proofs of `PM/Replay2.lean` recorded as having no PM proof to follow now follow the Dem. lines PM
  prints for them (6 `pm-lines`, 5 `pm-lines+extra`); our parsed transcription data (`data/vol1.jsonl`) has no
  lines for these Dems because they are set `\begin {array}`, which the parser does not read. ✱2–✱5 now: 140
  proofs with PM's citations only, 48 with extras, none without a PM proof to follow (was 112 / 65 / 11). The
  9 still `REPAIRED` need a step PM leaves tacit or a proposition proved only in `PM/Replay2.lean`. No
  statement changed: the export lock and the export names are byte-identical. The replay ledger gains an
  optional `tacit` field. No ✱2–✱5 proof uses the natural-deduction layer any more, so the kernel census's
  closure of the derivation theorems is 2,719 declarations (was 2,727). The statement mutation's 14 renamings,
  which those natural-deduction scripts accepted, no longer survive: a full run on this code finds no
  tautological mutant that compiles, and they are removed from `scripts/mutation/expected.json`
  (docs/STATEMENT_MUTATION.md, "Part 2, re-elaborated").

## 2026-10-15

- **The proofs are re-checked by two external kernels, con-leche and nanoda, in the standing checks and
  the release check** (ruling 69; docs/VERIFICATION.md, "External checkers"). `scripts/external_checkers.py`
  fetches and builds lean4export `076e8e5`, con-leche `c26f793` and nanoda `e0d76f5` at pinned commits and
  exports `PM` and `Checks.PinnedStatements`, Lean's core library included (167,603 declaration records,
  175,577 constants when an inductive's types, constructors and recursors are counted separately; sha256
  `0ad60837…94df` at `8dbf6e2`, the same as an earlier export of `6b95af9`, whose proofs are the same). The
  exporter takes no internal name as a root (one is exported where an exported declaration uses it), and
  leaves out `unsafe` and `partial` declarations and the compiler's attributes.
  con-leche `--verified` must accept every declaration record (167,603) and nanoda must check every constant
  less the three axioms it skips (175,574); any other count, or a crash, fails the step. nanoda runs with
  the three standard axioms and `Lean.trustCompiler` permitted and the hard error off, since Lean core
  declares `sorryAx` and the bodies of two opaque core constants name `Lean.trustCompiler`. A scan of the
  export is therefore part of the check, comparing names component by component: only core's seven axioms
  are declared, and `sorryAx`, `Lean.ofReduceBool` and `Lean.ofReduceNat` are named by nothing,
  `Lean.trustCompiler` only by those two constants. A Lean-side check finds no `@[implemented_by]` or
  `@[extern]`, which the export leaves out, on the repository's 3,444 declarations. Ten negative controls
  must each be rejected: a `sorry` and a stray axiom (by both checkers and the scan); `native_decide`
  (which declares an axiom in Lean v4.34) and direct uses of `Lean.ofReduceBool`, `Lean.ofReduceNat` and
  `Lean.trustCompiler` (by the scan; con-leche accepts the last three, nanoda the last); two names that
  print like core's but are one component (`«Classical.choice»`, `«Lean.reduceBool»`); and one each of
  the two attributes. The step is part of `tests/run_all.sh` (`SKIP_EXTERNAL=1` leaves it out; about
  3 min once the tools are built). The release check runs it once, failing on a nonzero exit, and also
  requires nanoda's pin to be upstream's head. `tests/test_external_checkers.py` checks the scan's rules on
  hand-written exports, the names, the counts (wrong counts and crashes injected for each checker), the
  pins, the configuration and the wiring.
- **Roadmap: Lean's own kernel, reshaped to rulings 69–72.** Item (c), its first step, is done: an existing
  verified checker, con-leche, re-checks the build in the release check. Independent kernels in CI are
  not yet there: CI leaves the external checkers out (SKIP_EXTERNAL=1) until their cost there is measured. (d) is the audit of con-leche's theorem. New items:
  (e) a model in plain ZF of the fragment the derivations use, which shows it consistent relative to ZF.
  Its measured input, over the kernel census's 1,289 derivation theorems and their closure
  (`scripts/kernel_census/type_as_term.lean`, universe parameters set to zero): no axioms; universe levels
  at most 2 as measured; among the repository's own declarations, a type as a term only as a leading
  parameter (the schematic `V`, or a recursor's motive), apart from `PM.Style` and
  `PM.Style.AdmitsPredApp`, the values of Style's definitions, `PM.OrderCheck` and three theorems about
  styles and the trap, and the generated `.below` and `noConfusion` of the syntaxes; Lean's library
  constants in the closure (`HEq.rec`, `cast`, `Eq.mp` and others) are not listed. Building the model in ZF is the
  research task: ZF does not supply even one uncountable Grothendieck universe. (f) is one restricted checker for that fragment, with its
  soundness proved against ZF in Lean (f1) and in set.mm (f2), and against PM's ramified theory with (f3)
  and without (f4) reducibility. (g) is a per-proof translation from Lean to set.mm, after (f1) and (f2)
  by choice. A new milestone covers the fragment grounded in ZF. Running Lean4Lean stays; proving all of
  Lean correct is not a goal. The work of (e)–(g) lives in a separate repository, not yet public.
- **Statement mutation docs**: the load at the end of the full run of `608ba9d` is given as about 27, as
  its record shows. For the direct run of `07f82e0`, the docs now give only what its record shows.

- **The style of predicativity takes the family of variables as a parameter** (the maintainer's ruling 74;
  docs/TYPES_DESIGN.md, decision 13). `Style`'s fields quantified over the family V, so `Style`, `Sys`
  and `OrderCheck` lived in `Type 1`, and an external measurement of the exported environment found
  `Style.mk` to be the one statement in the closure of the derivations that quantified over V below the
  top. Now `Style V`, `Sys V` and `OrderCheck V` take V as a parameter; `QThm {V} (S : Sys V)`,
  `Thm9 {V} (S : Sys V) R`, the classes `Comprehension S` and `Reducibility S`, the four styles and the
  named systems follow, each still defined once for every V. A theorem takes `{S : Sys V}` at the V it
  already quantifies over; one stated at a structure's variables takes its system there
  (`consistent (S : Sys twoModel.den)`); the counter-models that quantify over every family inside the
  statement take a system at every family (`S : (V : Ty → Type) → Sys V`); `Rep S R V` is now `Rep S R`.
  No theorem's meaning changes, and none of the 196 locked ✱1–✱5 export entries does (the lock check
  passes); the statement digests of the 611 unreleased ✱9–✱25 entries change. Measured after the change,
  on the kernel census's closure of the derivation theorems (1,289 theorems, 2,727 constants): no PM
  statement there quantifies over a type below the top, also with type synonyms such as `OrderCheck`
  unfolded; no constructor field there is a type or has a type that binds one; and no sort `Type 1` or
  higher is written there, which the ratchet now keeps (`proofClosure sort.TypeN` left
  tests/expected_kernel_features.txt). Constants are still used at universe level 2 (`Type 1`) there,
  by 48 declarations that were all there before: Lean core's classes with an `outParam (Type w)`
  argument (`HAdd` …), equalities of types in no-confusion constructions and decidable equality, what
  Lean generates for structural recursion and constructor elimination (`PM.Ty.below` …), and the trap's
  family `PM.Vbad`, defined by cases into `Type` (`PM.Ty.casesOn.{2}`). The census now lists them (`census.py --levels`, and a
  generated table in docs/KERNEL_CENSUS.md); the ratchet does not pin them. StyleCheck's table and
  RedCheck's report are unchanged. The statement mutation, compared with the branch base `8dbf6e2`
  (`--quick` on both): the same verdicts on all 469 mutants, 13 statements and 1,039 hypotheses; the
  hypotheses' texts differ in `Rep S R V` → `Rep S R` (18). `--full`, compared with the earlier full run
  on `07f82e0`: the 16,512 mutants agree on their keys and on every field both records have, verdicts
  and printed source and mutant texts included; the 999 statements agree on their keys and on every
  shared field except the three timings (`checkMs`, `tautMs`, `defeqMs`) and the line numbers of 140 of
  them, the variable lists of 403 of them after hygienic names are normalized; hypotheses go
  from 1,009 to 1,039, and among the common ones the types differ in 17 `Rep S R V` → `Rep S R`, from
  this change, and in 3 premises no longer auto-params, which with the 30 added hypotheses were already
  on `8dbf6e2`; line numbers, six binder positions and hygienic names differ too. The new records have
  fields the earlier run's lack (the audit's, and a self-test record): their statements count 522
  fallbacks to the direct comparison, which the earlier run's records cannot be compared on.
  The external checkers re-check this code with the same counts (con-leche 167,603 declaration records,
  nanoda 175,574), and `scripts/kernel_census/type_as_term.lean`, on this code, finds no repository
  statement in the census's closure that binds a type below its leading parameters, no inductive type
  there with a constructor field that holds a type, and repository values that bind one only in the
  generated `.below` of the syntaxes and `PM.F9.PF.noConfusion` (universe parameters set to zero).
- **References to an earlier proof that name no number keep `hint`, with the reason recorded.** A release
  review found ✱9·35 ("[Proof as above]", p. 141) still `hint` after ruling 63 with no reason given. The
  transcription's hints have 16 such references among the ledgers' rows: ✱9·33, ✱9·35 ("Proof as
  above"), ✱9·361, ✱9·37, ✱9·371 ("Similar proof"), ✱9·401, ✱9·41, ✱9·411, ✱9·42, ✱9·421, ✱9·501, ✱9·511,
  ✱9·521 ("As above") and ✱22·391, ✱22·392, ✱22·69 ("[Similar proof]"). Ruling 63's `analogue` is a proof
  that follows an analogous earlier number, and these name none; the maintainer has been asked. Each row's
  note now says so, docs/FIDELITY.md lists them with the other exceptions, and `tests/test_ledger_files.py`
  requires every row whose hint is such a reference to be `analogue` or to carry the reason. Only the notes
  changed.
- **The statement mutation's audit no longer remembers a failed classification as a successful one**
  (`608ba9d`; docs/STATEMENT_MUTATION.md, "How a mutant is compared"). A third release review found that
  the audit entered a subterm in its set of subterms checked, which is kept for all mutants of a
  statement, before classifying it, while the fallback a failure sets lasts for one normal form. So
  after a failure a later mutant of the same statement skipped the subterm and could be decided on its
  normal forms although they contain a proof. Its witness: `failedObserve failedProof`, then `… ∨ False`,
  then `… ∧ True`, where the type of `failedProof`'s type is `Prop` behind an irreducible definition and
  cannot be inferred; the first two fell back, the third audited clean. A subterm now enters the set only
  once its classification has succeeded, together with what it found, so every normal form containing a
  subterm whose classification fails falls back. The witness is a planted case: the run fails unless all
  three propositions, normalized in one state in that order, fall back, and a copy of the tool that
  enters the subterm first fails. The full run falls back on the same 522 comparisons as before (all of
  ✱9), so the fault decided none of them. The insertion is now also made in place: before, it copied the
  set each time (on Part 2 of ✱24 and ✱25, 378 s in the normal forms against 42 s in place, the same
  verdicts); the comparisons of the full run take 74 s, against 469 s on `28757e6`. Measured
  again on this code, on an otherwise idle machine: the full run (703 s with 8 jobs, about 1.94 GiB; the
  same verdicts on all 16,512 mutants and 999 statements), the side-by-side check (0 disagreements,
  13,556 + 1,902 + 1,006 mutants) and `--quick` by both methods (the same records apart from the
  method, the times, the normal forms' step counts and the audit's node count).
- **The statement mutation's audit decides as the kernel does** (`28757e6`; docs/STATEMENT_MUTATION.md,
  "How a mutant is compared"). A second release review found that the audit of the normal forms decided
  "a proof" and "unit-like" by reducing types at the elaborator's default transparency, which does not
  unfold a definition marked irreducible; the kernel ignores the mark. Its witness: a variable of type
  `HiddenAcc`, where `HiddenAcc : HiddenProp := Acc …` and `HiddenProp := Prop` is irreducible, is a proof
  for the kernel, and the audit passed it clean while the comparison on normal forms said "not equal"
  where the direct one says "equal". Both questions are now decided on `Kernel.whnf` of the inferred
  types (inferred at transparency `all`); if inference or the kernel fails, the comparison falls back to
  the direct one. The witness and a projection whose type is `PUnit` behind an irreducible definition
  are planted cases: the run fails unless both are flagged and the witness's comparison takes the direct
  verdict, and copies of the tool that decide the old way fail. The audit also checks the partial
  applications of every application, so that it checks every node of the normal forms (2,321,447
  subterms in the full run, 1,767,312 before; about a third more time in the normal forms, measured on
  `608ba9d`). The full run, the side-by-side check (0 disagreements, 13,556 + 1,902 + 1,006 mutants) and
  `--quick` by both methods (the same records apart from the method, the times, the normal forms' step
  counts and the audit's node count) were measured again on this code, and again on
  `608ba9d` (above); the full run gives the same verdicts as before on all 16,512 mutants and 999
  statements.

## 2026-10-14

- **✱22, the calculus of classes** (`PM/Star22.lean`, pp. 219–225). The definitions ✱22·01–✱22·05,
  ✱22·53 and ✱22·71 are macros with PM's notation (⊂, ∩, ∪, −), and all 72 numbered propositions
  ✱22·1–✱22·95 are proved along PM's Dem. lines or hints. Ledger `data/star22_ledger.json`, checked by
  LedgerCheck: as recorded 19 `pm-lines`, 53 `pm-lines+extra`.
  - ✱20·18's proof, for an extensional expression (`qcls20_18`), is used for ✱22·54, ✱22·55 and ✱22·94.
    ✱22·94·95 are stated for an extensional expression fα (`ClsExt`); the generic form follows as an
    example.
  - ✱22·84·85, checked against the 1910 scan: the print itself has `−α ∨ −β`, a disjunction between two
    classes, and the transcription follows it. The statements read the sum of classes `−α ∪ −β`, as
    ✱22·86·87 on the same page do; this repair of a slip in the print is recorded in docs/FIDELITY.md.
- **✱23, the calculus of relations** (`PM/Star23.lean`, pp. 226–228). The 7 definitions are macros with
  PM's relational signs (⪽, ∩̇, ⊍, ∸), and all 72 propositions are proved. PM prints no proofs here
  ("precisely analogous to those of analogous propositions in ✱22", p. 226, now PM_CLAIMS D16, checked), so
  each proof follows the analogous ✱22 proof, with ✱21 for ✱20 and ✱11 for ✱10. Names and representations
  mirror ✱22 (`relSubset` … `relDiff`, `RelExt`, `qrel21_18`). Ledger `data/star23_ledger.json`: 19 / 53.
  - The ledger's rows have a new `pm_text` value, `analogue`: PM omits the proposition's proof and refers
    to analogous propositions, and the proof followed is the analogue's, here the analogous ✱22 proof,
    which each row's note names. The maintainer adopted the value (ruling 63, 2026-10-14);
    data/README.md documents it.
  - ✱23·02 follows the 1910 print (the Gutenberg transcription drops an R).
  - ✱23·81, checked against the 1910 scan: the print has `R ⪽ S . ≡ . ∸R ⪽ ∸S`, which is not a theorem.
    The ebook applies a correction, `∸S ⪽ ∸R`, the analogue of ✱22·81, and that is the statement proved.
    The source of the correction is not yet identified: the Errata page bound into the 1910 print has no
    entry for p. 228, and the ebook's Transcriber's Note says only that all items in the Errata, from all
    three volumes, were applied.
  - ✱23·45, checked against the 1910 scan (p. 227): the print has ⊃ where ✱22·45 has ≡, and the ebook
    follows it. The statement follows the print. The equivalence is proved as a variant, `q23_45_iff`
    (not exported, and not counted as an assertion), because ✱23·74's proof uses it, as ✱22·74's uses
    ✱22·45. A first version proved the equivalence under the number ✱23·45 without recording the change.
- **✱24, the universal class, the null-class and the existence of classes** (`PM/Star24.lean`,
  pp. 229–240). The definitions ✱24·01–✱24·03 are macros: V is `clsUniv`, with the notation `𝐕` (`V`
  names the variable family, so it cannot be a token); Λ is `clsEmpty`, with `Λ`; ∃!α is `clsNonempty α`
  (`∃!` is Lean's unique existence). All 70 numbered propositions ✱24·1–✱24·63 are proved along PM's Dem.
  lines or hints. Ledger `data/star24_ledger.json`, checked by LedgerCheck in both directions: as
  recorded 16 `pm-lines`, 54 `pm-lines+extra` (strict 14 / 56).
  - A chain of identities of classes, "α = β = γ", is a `calc` block of `≐` lines joined by ✱20·22.
    ✱20·22 is counted as chain glue, as ✱4·22 is for ≡; docs/FIDELITY.md says why.
  - **✱24·51 is added to Vol I's list of items.** The 1910 print has ✱24·51, `⊢ : ∼∃!α . ≡ . α = Λ`
    (p. 239), with its own Dem. The Gutenberg transcription leaves it out and prints that Dem. under
    ✱24·5. `scripts/vol1_items.py` now adds it, from a table of items missing from the transcription
    kept beside its page corrections. So `data/vol1_items.json` has 3,450 items and 3,231 assertions
    (3,449 and 3,230 before), and ✱24 counts 70 of 70.
  - The statements follow the 1910 print where the transcription differs: ✱24·21, ✱24·311, ✱24·41,
    ✱24·411, ✱24·431, ✱24·45, ✱24·55, ✱24·58 and ✱24·6 (docs/FIDELITY.md).
  - ✱24·63's "[✱13·191]" is its class analogue ✱20·53 for the expression α ∼∈ κ, proved by ✱20·53's
    lines (`qcls20_53`); the row lists ✱13·191 as cited, not used (below, LedgerCheck).
- **✱25, the universal relation, the null relation and the existence of relations** (`PM/Star25.lean`,
  pp. 241–243). The definitions ✱25·01–✱25·03 are macros: V̇ is `relUniv`, with the notation `𝐕̇`; Λ̇ is
  `relEmpty`, with `Λ̇`; ∃̇!R is `relNonempty`. All 70 numbered propositions ✱25·1–✱25·63 are proved. PM
  prints no proofs ("they proceed precisely as in ✱24", p. 241, now PM_CLAIMS D15, checked); each proof
  follows its ✱24 analogue's, translated. Ledger `data/star25_ledger.json`, checked by LedgerCheck in both
  directions: as recorded 15 `pm-lines`, 55 `pm-lines+extra` (`pm_text` "analogue").
  - A chain of identities of relations is a `calc` block of `≑` lines joined by ✱21·22, counted as chain
    glue, as ✱20·22 is in ✱24.
  - The statements follow the 1910 print where the transcription differs: ✱25·47 and ✱25·56 (the text
    audit's list). ✱25·313 is formalized as printed (R ∸ S = R, where ✱24·313 has α = α − β).
  - ✱25·37 and ✱25·412, checked against the 1910 scan (p. 242): the print has zRw in ✱25·37 and the
    hypothesis R ⪽ Q in ✱25·412, neither a theorem. The ebook applies corrections, zSw and S ⪽ Q, the
    analogues of ✱24·37 and ✱24·412, and those are the statements proved. As at ✱23·81, the source of
    the corrections is not yet identified: the Errata page bound into the 1910 print has no entry for
    p. 242.
  - ✱25·47 uses ✱23·45 as an equivalence, as ✱24·47 uses ✱22·45: the variant `q23_45_iff`, as ✱23·74
    does.
- **The maintainer's rulings 63–66.**
  - Ruling 63: the ledger value `analogue` is adopted. data/README.md defines it once: PM omits the
    proposition's proof and refers to an analogous earlier number, and our proof follows that analogue's.
    Besides ✱23 and ✱25 (all their rows; neither chapter prints a hint or a Dem.), it now marks the rows of
    the same kind that said `hint`: the 14 propositions of ✱21 where PM prints "Proof as in ✱20·…", ✱14·112
    and ✱20·702. Only the value changed. ✱11·13 and ✱11·311 keep `hint`, since their proofs apply ✱10·13
    rather than follow its proof; ✱22 and ✱24 print no such reference, and their "[Similar proof]" rows
    (✱22·391, ✱22·392, ✱22·69) keep `hint`, as do the rows of ✱9 whose hint names no number (above,
    2026-10-15; docs/FIDELITY.md).
  - Ruling 64: `Lean.Syntax` and `Lean.Name` left the closure of the PM derivations. The three auto-params
    that brought them in are explicit arguments: `PM.Pf.hy n rfl` (the bound, by evaluation),
    `qclsEqCongr F _ _ (by cls_expr)` at each of its 38 uses and `qrelEqCongr F _ _ (by rel_expr)` at each
    of its 38. The kernel census ratchet lost five features: `@[implemented_by]` and nested inductive types
    from the closure of (a) and of D, and the hint `opaque` from the closure of D. No auto-param and no
    meta code reaches the derivations now (docs/KERNEL_CENSUS.md; `tests/test_census_routes.py` requires
    the page to say so while none is found). `Array` stays, with the strings (a `String` is an
    `Array UInt8`).
  - Ruling 65: every `example` in the build is a named check theorem, `check_<words>` (docs/NAMING.md):
    the 193 truth-table checks of PM/Statements.lean (`check_s2_01_tautology` …, from scripts/gen_lean.py)
    and 120 written by hand, ✱25's six notation checks among them. They are never exported
    (`scripts/export_names.py`, rule `no_checks`). The kernel census reads them as a column of their own,
    its copy of the files that renamed examples is gone, and it refuses a library file with an `example`.
    Counts: AxiomCheck 1722 names, 1715 axiom-free; AllAxioms, which now also imports the pinned
    statements, 3097 declarations, 40 using an axiom (the new one, `PM.check_pinned_star1_4_variant`, pins
    `PM.star1_4_variant_not_a_theorem`). The statement mutation's Part 1 now counts the check theorems
    too: `--quick` and `--full` find 1784 theorems and 1039 hypotheses, none unused (1471 and 1009 in the
    earlier full run, on the Lean code and scripts of `07f82e0`, when the checks were `example`s).
  - Ruling 66: the roadmap has a subtask under lk-l4l, lk-l4l-count: an instrumented independent checker
    that counts what a static census cannot (proof irrelevance, eta, unit-like types, K versus iota,
    literal to constructor).
- **Kernel census** (docs/KERNEL_CENSUS.md). `scripts/kernel_census/census.py` and `KernelCensus.lean`
  report which features of Lean's kernel the PM derivations, the metatheory and their closure in Lean
  core rely on. Each is measured three ways: statically, over every declaration and its closure; from the
  kernel's own record of a re-check of each theorem, definition and opaque constant (inductive types,
  constructors, recursors and `partial` or `unsafe` definitions are not re-checked); and by probes of the
  Nat operations it computes on literals. The `example`s are included.
  - The closure of the 1289 derivation theorems (✱22–✱25 included) needs no mutual inductive, quotient,
    axiom, opaque or partial/unsafe declaration. Its one nested type, `Lean.Syntax`, arrived only through
    three auto-params (until ruling 64, above), those of `PM.Pf.hy`, of ✱24's `PM.qclsEqCongr` and of ✱25's `PM.qrelEqCongr`. `Nat.log2` is not computed on
    literals in Lean 4.34.1, though it is commonly listed as one of the operations that are.
  - A ratchet (`tests/test_kernel_census.py`, `tests/expected_kernel_features.txt`): a new kernel feature
    reaching the PM derivations, or a new axiom user, fails the tests until it is accepted deliberately.
    ✱22–✱25 added none.
- **LedgerCheck checks claimed uses too.** Before, it checked only that every proposition a proof uses is
  listed in its row; a release review found that a fabricated citation (✱5·19 added to ✱22·1) passed.
  Checks 2 and 3 now also check the converse, over the ledgers of ✱11–✱25 and ✱9's own: every entry a row
  claims as used (`cited_used`, `extra_used`, `glue`) is used by the row's proof, through helpers. A
  definition counts as used only where a declaration realizing it is referenced (✱22·01 by
  `QF.clsSubset`, ✱24·01 by `QF.clsUniv`, ✱25·01 by `QF.relUniv`, …), and ✱1·2–✱1·6, ✱10·1, ✱10·11, ✱10·12, ✱12·1, ✱12·11 and
  the rule where their constructor is applied. Suffix forms of a row's own proposition (`f9_31_dem`) are
  followed in both directions. `tests/ledger_negative.sh`, a new step of `tests/run_all.sh`, checks that a
  fabricated claim, a fabricated definition and a removed use each make it fail;
  `tests/ledger_unused_claims.txt`, for claims awaiting a decision, is empty.
  - 83 claimed uses in 72 rows were not uses, and are corrected. Moved to `cited_unused`, with the reason
    in the row:
    - lines that are a definition, taken in Lean by the macro: ✱13·1 in ✱13·11, ✱13·15, ✱13·17, ✱13·101;
      ✱14·1 in ✱14·13, ✱14·15, ✱14·16, ✱14·18, ✱14·28, ✱14·34, ✱14·111, ✱14·112, ✱14·142, ✱14·145,
      ✱14·202, ✱14·205, ✱20·5, ✱20·55, ✱20·57, ✱20·58, ✱21·55, ✱21·57, ✱21·58; ✱14·11 in ✱14·3, ✱14·18,
      ✱14·21, ✱14·22, ✱14·25–✱14·28, ✱14·31–✱14·33, ✱14·203, ✱14·204, ✱14·331, ✱14·332; ✱14·101 in
      ✱14·22, ✱14·272; ✱20·1 in ✱20·3, ✱20·11, ✱20·13, ✱20·14, ✱20·111, ✱20·703, ✱21·704, ✱21·705;
      ✱21·1 in ✱21·3, ✱21·11, ✱21·13, ✱21·14, ✱21·19, ✱21·111, ✱21·703–✱21·705; ✱4·2 with a definition
      in ✱14·112, ✱20·34, ✱20·63, ✱20·64, ✱21·63, ✱21·64;
    - a proposition whose analogue or whose proof is used instead: ✱20·3 in ✱20·4 and ✱21·4; ✱20·54 in
      ✱20·55, ✱20·58; ✱21·54 in ✱21·55, ✱21·58; ✱14·21 in ✱20·56, ✱21·56; ✱20·111 in ✱20·701, ✱20·702;
      ✱21·111 in ✱21·701, ✱21·702; ✱20·18 in ✱22·54, ✱22·55, ✱22·94 (as ✱21·18 already was in ✱23);
      ✱13·191 in ✱24·63 (its class analogue ✱20·53, `qcls20_53`);
    - in ✱9's own ledger, a proposition proved for elementary functions where the proof uses its form for
      every function: ✱9·21 in ✱9·3, ✱9·2 in ✱10·1, ✱9·25 in ✱10·12; and ✱9·2, listed as an extra of
      ✱9·3, is dropped.
  - No row's `fidelity` changes, since no row lost its last extra: the counts of docs/FIDELITY.md stand.
- **Statement mutation is standing** (docs/STATEMENT_MUTATION.md, "Where it runs").
  - `mutate.py --quick` is a step of `tests/run_all.sh`. It is also check 0 of
    `scripts/prove2me/verify.py`, which an export must pass before upload; there it runs on the commit
    exported, with the platform's Lean.
  - `verify.py --no-mutation` skips check 0 for a commit that predates the tool, such as the 1.0.0
    export, and `verify_report.json` records that the check was skipped and why. For a commit that has
    the tool, the option fails the check.
  - `mutate.py --full` runs before a release. Its run with ✱1–✱25 found nothing unexpected: no unused
    hypothesis in 1784 theorems (1039 hypotheses, the check theorems' included), none of 16,512 mutants of
    999 statements accepted by a proof term (4668 of ✱1–✱5, 11,844 from ✱9 on), none of 188 hypotheses
    replaced by `True` compiling, and only the 14 known renamings surviving re-elaboration. On the Lean
    code and scripts of `608ba9d` (2026-10-15, the audit as fixed then, above; docs/STATEMENT_MUTATION.md,
    "Measured code") it took 703 s, 11 min 43 s, with 8 jobs on an otherwise idle machine: the
    meta-program 329 s, of which 74 s the kernel's comparisons (the normal forms and their audit
    included) and 199 s the tautology tests; re-elaboration 61 s; hypothesis recompilation 313 s; a
    maximum resident set of about 1.94 GiB for any one process. The
    tool takes every numbered proposition from ✱9 on, so its output no longer calls that group ✱9–✱21.
  - Hypothesis recompilation stays in `--full` (the maintainer's ruling 68): at 5 to 9 minutes it costs
    only time on our own machines.
  - The kernel now compares each proof's type with each mutant after bringing both to normal form by
    its own reductions (`Kernel.whnf` everywhere, memoized), instead of directly. The earlier full run,
    comparing directly on the Lean code and scripts of `07f82e0`, took 9142 s, 2 h 32 min (1708 s with ✱1–✱24),
    8519 s of it in the comparisons, which grow steeply with the nesting of the class and relation
    definitions (✱22 70 s, ✱23 276 s, ✱24 689 s, ✱25 7482 s, of which ✱25·431 3452 s and ✱25·432
    3282 s), with a maximum resident set of about 22 GiB; on normal forms ✱25·431's comparisons take
    0.6 s. The verdicts are the same: checked side by side (`mutate.py --compare-methods`, 0
    disagreements, on `608ba9d`) on every mutant of ✱1–✱24 and of ✱25 but ✱25·431 and ✱25·432 (997
    statements, 16,464 mutants), and on all 16,512 mutants by the two full runs' records
    (docs/STATEMENT_MUTATION.md, "How a mutant is compared", with the argument and its limits).
  - An audit of every subterm of the normal forms for what the kernel's rules that can break
    transitivity need: a proof (proof irrelevance, K-like reduction), an application of a structure's
    constructor (eta for structures, string literals) and a term of a unit-like type (eta for unit-like
    types). A statement it flags (the 36 of ✱9) is compared directly, as is any normal form past a bound
    of 200,000 steps (none reached; the largest needs 968). `--method direct` keeps the old comparison.
    It is a conservative syntactic check with a fallback, not a proof of transitivity.
  - A release review found that the audit's first version checked only the heads of applications and
    the constants and variables standing alone. A proof-valued projection passed it: a recursor stuck on
    `b.proof`, for `b` in a structure holding a proof of `Acc`, on which the comparison on normal forms
    says "not equal" and the direct one "equal". The audit now checks every subterm, projections
    included (`10fb7d0`). The witness is a planted case: the run fails unless the audit flags its
    projection and its comparison takes the direct verdict; a unit-like projection is planted too. The
    run records the witness, and `tests/test_statement_mutation.py` pins the record (the two comparisons
    disagree with the audit bypassed, agree with it) and checks on a sample of 16 statements that the
    two comparisons agree (it runs Lean, about 20 s). A second and a third review found more (above, 2026-10-15).
- **`scripts/release_check.sh`** puts the checks before a release in one place (docs/VERIFICATION.md,
  "Before a release"). It runs `tests/run_all.sh`, the full statement mutation, the Mathlib
  counterparts, and, given checkouts of the pins, the counterparts' sources. `tests/run_all.sh` runs the
  standing checks, `mutate.py --quick` among them; not `census.py --check` or `mutate.py --full`.
- **The 14 Mathlib counterparts are compiled against Mathlib 0df444a** (`Checks/MathlibCounterparts/`, a
  Lake project of its own; the repository's build stays free of Mathlib). All 14 state PM's formula
  exactly, and their `classical` flags match their axioms. The records now say `checked: "lean-mathlib"`.
- **Regeneration test** (`tests/test_regeneration.py`). Every generated file must be its generator's
  output, byte for byte. That includes `PM/Statements.lean` from `data/vol1.jsonl`, the tie to PM's text
  that no proof checks. `PM/Statements.lean` now says on its first line that it is generated.
- **docs/PROGRESS.md's paragraph on the checks' unit is generated.** Written by hand, it kept the counts
  of an earlier revision (485 PM propositions; 276 numbered assertions from ✱9 on, 272 proved; 460 proved
  in all) under tables of a later one, while saying that its figures were for the tables' commit.
  `scripts/progress.py` now generates it with the tables, from the same files at the same commit: 770
  (with the variant `q23_45_iff`), 560, 556 and 744. `tests/test_progress_units.py` checks that both
  regions are their regeneration and that the total is the count RedCheck and StyleCheck print.
- **Supporting changes.** Export names for ✱22, ✱23, ✱24 and ✱25 (72, 72, 70 and 70), none locked (807
  in all). One descriptor word each for subset, inter, union, compl and sdiff, whose meaning covers
  classes and relations; univ, empty and nonempty for ✱24, extended to relations for ✱25 (heads
  relUniv, relEmpty, relNonempty). `scripts/progress.py` lists chapters not started in runs,
  so a gap is not printed as a range across a done chapter. The supersede test no longer pins the total
  number of exports.
- **Counts recounted** from the checks with ✱22–✱25 in: 770 PM propositions, 406 of them using
  reducibility; AxiomCheck 1450 names, 1443 axiom-free; AllAxioms 2778 declarations, 39 using an axiom;
  LedgerCheck 512 rows; `lake build` 54 jobs. Vol I: 744 of 3,231 assertions proved. The AxiomCheck and
  AllAxioms totals and the job count were already stale before these chapters, and are corrected with
  them.

## 2026-10-13

- **Statement mutation, a trial: are statements tied to their proofs and to PM?** New
  `scripts/mutation/` (a Lean meta-program and its driver), with two tiers: `--quick`, about 10 s, for
  the export path, and `--full`, about 10 minutes. Both run `lake build` first, so that they analyse
  the proofs in the sources. The results:
  - No theorem has an unused hypothesis: 673 hypotheses in the 1147 theorems written in the source,
    found from the proof terms. Theorems that Lean generates are told apart by their missing declaration
    range, not by their name. Of 174 hypotheses recompiled as `True`, none compiles.
  - No proof term accepts any of 12,711 one-change mutants of the ✱1–✱5 and ✱9–✱21 statements. Among
    them are 836 misreadings of ✱1–✱5 that remain tautologies, which the truth-table test of
    `PM/Statements.lean` alone would pass.
  - The ✱1–✱5 proof scripts were re-elaborated against every tautological mutant of the statements
    proved in the replay files: 1155, of which 813 are not renamings. Only 14 compile, all renamings of
    the variables in eight natural-deduction proofs, which are equivalent statements. The other 31
    (23 not renamings) are mutants of the primitive propositions ✱1·2–✱1·6. These are `Thm`'s
    constructors and have no script, so only the term check covers them.
  - No fidelity problem was found. Which parts become standing checks awaits a ruling
    (docs/STATEMENT_MUTATION.md; roadmap task "statement mutation"). Not in `tests/run_all.sh`. New:
    `tests/test_statement_mutation.py`, for the trial's source editor and its build step.
  - Before publication, a release review found three faults in the first version. A handwritten
    theorem named `eq_…` was skipped as if Lean had generated it. The same filter also skipped 10
    private theorems and 12 Prop-valued structure fields, and counted 9 generated lemmas. Nothing rebuilt the proofs before they
    were analysed. And the script-level check was claimed for all 836 tautological misreadings. All
    three are fixed, and the check now plants an `eq_…` and a private theorem among its own cases.

- **Export release 1.0.0 is public** (docs/EXPORT_LOG.md): version 1.0.0+m.7d40537313d3, PM ✱1–✱5 on
  Prove2Me, exported from 2e43991 and tagged `export-v1.0.0` there; its 68 roots were made public, and with
  them all 196 cards and the 4 definition bundles. Its descriptions were corrected by aeb8eab before
  release. The lock and its root are unchanged. The Merkle test vectors are attributed to their source:
  they come from the tests of Certificate Transparency's reference implementation
  (python/ct/crypto/merkle_test.py), not from RFC 6962, which publishes none; the entry below called them
  the RFC's (docs/VERSIONING.md).
- **Two descriptions of export 1.0.0 corrected before release** (docs/EXPORT_LOG.md). Found by a release
  review. The bundle `PM_core_statement_formulas` was described as containing a tautology check after
  each definition; the checks are in PM/Statements.lean, not in the bundle, and the description now
  links them. The bundle `PM_core_star1_system` said every card states that a formula is a theorem of ✱1,
  which is true of the numbered propositions only. Only `metadata.json` changes; the Lean files and the
  lock do not, and the version stays 1.0.0+m.7d40537313d3.
- **The search for forbidden keywords exempts one file only.** Found by the same review: the exemption
  for `unsafe def main` covered any Lean file under scripts/; it now covers
  scripts/prove2me/extract_commands.lean alone, by path and line (`tests/forbidden_keywords.sh`), and
  `tests/test_forbidden_keywords.py` checks that the same line anywhere else is found.
- **Export release 1.0.0 prepared** (docs/EXPORT_LOG.md), not yet public: PM ✱1–✱5 on Prove2Me, 196
  cards and 4 definition bundles, version **1.0.0+m.7d40537313d3**. `data/export_names.lock` now holds the
  196 names released (`scripts/export_names.py --write-lock --chapters 1-5`, which locks only the chapters
  given and only the readings they use; none here). The Merkle root is built: RFC 6962's tree hash over
  the lock (`--root`), tested against the RFC's test vectors (docs/VERSIONING.md).
  - **The exporter is in the repository**, `scripts/prove2me/`: the platform's files from a commit, built
    with the platform's Lean, with names read from data/export_names.json and counterparts from
    data/naming/counterparts.json; titles and descriptions (each beginning with a DRAFT line); and the
    checks before upload. One check is new: each card's statement and definitions digests, computed from
    the uploaded files, must equal the locked ones. The canonical text of statements moved to
    `Checks/Canon.lean` for that, shared with `Checks/ExportStatements.lean` (whose output is unchanged).
    No credentials or network calls are in the repository.
  - **Definition bundles have their own names**, `PM_core_<words>` (data/naming/definition_bundles.json),
    checked by the new `bundle_names` rule (docs/NAMING.md).
  - **docs/NAMING.md lists the rules proved as theorems** (✱9·12, ✱9·13, ✱10·11, ✱10·13, ✱11·07,
    ✱11·11, ✱11·13, ✱11·311): their names keep `_rule`, PM's classification, and each theorem states the
    rule, with the premisses as hypotheses, not an asserted implication. A test checks the table against
    the export names and the source lines.
  - **docs/VERSIONING.md, rule 7**: a Lean or Mathlib upgrade that changes a statement's canonical text
    without changing its meaning is examined by a person and re-locked in a MAJOR release.
- **A locked replacement keeps its link to the card it replaces.** Found by a release review of the
  export names, before any release. Once a replacement `_v2` was itself locked, the generator dropped
  its `supersedes`, and the next check failed with no change to the source. The link now comes from the
  Lean names whether or not the replacement is locked, so locking is a fixed point: generate,
  `--write-lock`, generate gives the same files. `tests/test_versioning.py` now runs the whole life
  cycle twice (supersede, release, regenerate; then `_v3`), and `tests/test_export_names.py` checks the
  fixed point for the repository and for a chain locked in turn (docs/VERSIONING.md).
- **Counterparts checked against their declarations' types; superseded cards keep their names.** Found by
  a release review of the export names, before any release.
  - **Counterparts.** A counterpart's record was trusted for its formula. Another real declaration with
    its real signature and line (`Or.inl` for ✱1·3), or the signature `NOT A LEAN TYPE`, passed the
    check. Now each record gives the instantiation of the declaration's variables. The 54 Lean core
    counterparts are checked by Lean, in the new `Checks/Counterparts.lean`, generated from the records
    and the exported statements and run by `tests/run_all.sh`. The kernel checks each declaration as a
    proof of PM's formula, and a `#counterpart` command checks that its type is that formula exactly,
    with its printed signature, its variables, and the recorded swaps and specializations. It also
    passes with the pinned Lean v4.33.1. The 14 Mathlib counterparts are checked from source:
    `scripts/export_names.py` reads every signature strictly as a type of the propositional fragment and
    compares it, instantiated, with PM's formula. `--verify-counterparts` also checks the header at the
    pinned line. Compiling the Mathlib ones remains a follow-up (docs/NAMING.md). New:
    `tests/test_counterparts.py`.
  - **Versions.** Adding a row to data/changes.tsv renamed the unchanged locked declaration to `_v2`, and
    declarations moved to `Deprecated/` were not exported. Now a row renames nothing. A superseded
    declaration keeps its Lean name in `PM/Deprecated/<module>.lean` with `@[deprecated]`, and is still
    exported under its locked name and digest, marked deprecated and pointing to its replacement. The
    replacement is the Lean declaration `<name>_v<N>`, exported as `_v<N>` with its own digest.
    `Checks/ExportStatements.lean` prints `PM.Deprecated` and each `@[deprecated]` target. The `versions`
    check requires the row, the attribute and both declarations to agree (docs/VERSIONING.md). New:
    `tests/test_versioning.py` supersedes ✱21·71 end to end in a scratch copy.
- **Export names: PM's number and PM's own name only** (docs/NAMING.md), before any release. A name is
  `PM.star<N>_<M>[_<pmname>][_df|_rule][_reading_<word>][_v<N>]`: no generated descriptor and no Mathlib
  word (✱2·01 is `PM.star2_01_abs`, ✱2·14 `PM.star2_14`); 523 names, the longest 33 characters (was 56).
  The descriptor stays in data/export_names.json as a field for titles and search. New slots `_df` for
  definitions and `_rule` for inference rules (data/naming/slots.json), used now by twelve names (✱9·12,
  ✱9·13, ✱10·01, ✱10·11, ✱10·13, ✱11·07, ✱11·11, ✱11·13, ✱11·311). `_vN` is the last part. Exact Lean and
  Mathlib counterparts of ✱1–✱5 are metadata, data/naming/counterparts.json: 68 records pinned to Lean
  `819816b` and Mathlib `0df444a`, under a structural criterion stated in docs/NAMING.md (only the two
  sides of an equivalence may be swapped; 20 counterparts are classical, 17 swap sides). The lock binds
  meaning: `Checks/ExportStatements.lean` also prints each statement's elaborated type in a canonical text
  and the definitions it uses, data/export_names.json carries a statement digest and a definitions digest,
  and data/export_names.lock (empty until the first release) records them with the reading each card is
  released under; a locked name whose statement or definitions change fails with a pointer to `_vN` and
  data/changes.tsv, and a later change of ✱9's working reading renames nothing locked. Reading meanings
  are append-only once locked (data/naming/readings.lock). Checks for slug uniqueness ignoring case, the
  order of suffixes, the slots, a changes.tsv row for each `_vN`, and the counterparts (pinned commit,
  well-formed file:line, statement equal to the exported one up to the recorded swaps); 33 seeded
  mutations in tests/test_export_names.py. Follows an external review of the naming plan.
- **Licence: `MIT OR Apache-2.0`.** The code, ledgers and documentation are now dual licensed, at the
  user's option, under the MIT License (`LICENSE`, renamed `LICENSE-MIT`, same holder) and the Apache
  License 2.0 (`LICENSE-APACHE`, the text of apache.org, sha256 `cfc7749b…`). docs/FORMALIZATION_COMPARISON.md
  stays CC0 1.0. CITATION.cff gives the SPDX expression. CONTRIBUTING.md has an inbound=outbound clause
  (contributions are dual licensed the same way unless stated otherwise) and a section on questions,
  corrections and proposals (GitHub issues). data/README.md adds, as fact, that terms outside the USA may
  differ (in the UK a joint work's term runs from the death of the last author; Russell died in 1970).
- **Export names** (docs/NAMING.md). Each PM proposition the repository states has an export name for
  formalization platforms, `PM.star<N>_<M>_<descriptor>[_reading_<word>]`: PM's number, PM's own name when
  it gives one (data/naming/pm_names.json, from PM's list of propositions referred to by names), a
  descriptor generated from the elaborated statement in Mathlib's style from a closed vocabulary
  (data/naming/vocabulary.json), and for ✱9 by its own method the reading (data/naming/readings.json:
  A `printed`, C `russell`, L `landini`, B `convention`, P `prenex`). `Checks/ExportStatements.lean` prints
  the statements; `scripts/export_names.py` writes data/export_names.json (523 names: ✱1–✱5 196 with three
  results about the system, 156 marked for review) and checks it: pattern, unique names and platform
  slugs, vocabulary, PM's name first, readings, no top-level `PM_`, and released names frozen in
  data/export_names.lock (empty until the first release). A step of tests/run_all.sh;
  tests/test_export_names.py seeds a mutation for each rule.
- **Versioning of exports** (docs/VERSIONING.md): names permanent and never reused; a new statement is
  `name_vN` and the old card is deprecated; proofs and descriptions change in place; superseded
  declarations kept forever as `@[deprecated]`; SemVer releases (MAJOR an environment move, MINOR cards
  added or superseded, PATCH proofs and documentation) with the Merkle root of the statements as build
  metadata (planned); data/changes.tsv for dated name changes (header only). The first public export will
  be 1.0.0.
- **Export log** (docs/EXPORT_LOG.md): a dated public log, starting with the private pilot of ✱1–✱5
  (2026-10-12).
- **No auto-bound implicits.** `upd_self` (PM/Complete.lean) declares its binder `{b : Bool}`; it was the
  only declaration that relied on an auto-bound implicit, and lakefile.toml now sets `autoImplicit = false`.

## 2026-10-12

- **Roadmap: ✱25, and every claim of PM_CLAIMS.md in a task.** A task for ✱25 (the universal and null
  relations and the existence of relations, pp. 241–243: 3 definitions, 70 assertions, whose proofs PM
  omits as proceeding "precisely as in ✱24"), after ✱20–✱24 and before ✱30–✱38, which cites it. A
  subgroup *PM's claims about its own system* groups the 77 rows of `docs/PM_CLAIMS.md` by the page's
  sections and the kind of work left: the 27 rows checked with their chapters (done), ✱9's method,
  metatheorems of ✱1–✱11, reducibility and orders, the hierarchy of types, descriptions, classes and
  relations, formulas PM says are not theorems, and claims about the whole work; B11 stays with the
  order-seeing model and D1 with extensionality. `scripts/roadmap_chart.py` refuses data in which a row is
  covered by no task or by two, or a task with claims is done while one is open (or not done when all are
  checked); `tests/test_roadmap.py` checks both, with mutations. A subgroup *Formalization platforms*
  under *Comparing across* holds a task for exporting to formalization platforms, in progress: the
  repository stays the source of truth, an exporter generates the platform's definitions, statements and
  solutions from it, and proofs found there are pulled back and re-checked here; the first pilot is a
  private mission for ✱1–✱5 on Prove2Me, whose default environment (Lean v4.33.1) builds the repository
  at e3f64c3 with only the toolchain line edited. docs/ROADMAP.md records as open that PM_CLAIMS.md
  covers the Introduction and ✱1–✱21 only, so the claims of ✱22–✱97 are not yet catalogued.
- **✱9 under four readings; the working reading C is the definitions as printed with Russell's ✱8·13
  carried over to ✱9** (`PM/Found9/`; docs/REPAIRS.md R1–R5, docs/STAR9_READINGS.md,
  docs/STAR9_FOUNDATION.md §4, §10). ✱9's system is now parametrized by a reading `R`: its definitions
  of ∨ (`Defs`) and its rule (`Rule`: `basic`, `exch`, `prenex`). The working reading went B → C
  (Landini's ✱9+) → C (Russell's ✱8·13) the same day, by the maintainer's rulings: the authors' own fix
  ranks first, a published repair second (kept as L), and our own convention is kept as a cross-check
  (B). ✱8·13 is read in the second edition (1925, Vol. I, Appendix A, p. 636, page image of a 1963
  impression): "If all occurrences of x are separated from all occurrences of y by a certain stroke, we
  can change the order of x and y in the prefix, i.e. we can replace "(y) : (∃x) . φx | ψy" by
  "(∃x) : (y) . φx | ψy" and vice versa. Pp".
  - **A** (`Reading.printed`): ✱9·01–✱9·08 as printed (`PF.orPrinted`), kept and marked; with two
    quantifiers of the same kind the left side's first, the order ✱8 states (p. 635) and the
    Introduction defines (1910 p. 49; second edition p. 47) (R2).
  - **C** (`Reading.russell`, the default): A's definitions and ✱8·13 as a primitive rule (`Thm9.exch`,
    `ExchStep`; R1): two adjacent quantifiers of the prefix, of any kinds, separated by the ∨ of the
    matrix (`Sep`), change their order, both ways (`ExchStep.symm`). ✱8·13 is derived in ✱10
    (`exchStep_q10`), so C is sound; it is no general exchange (`exch_not_general`). `Sep` asks each
    quantifier of the matrix to bind a variable of one part only; with the wording alone the rule would
    be unsound (`switch_wide_unsound`).
  - **L** (`Reading.withSwitch`): Landini's ✱9+ (2000, p. 64; the flaw at ✱9·31 in his §4), credited,
    not the default: his definitions ✱9·yy and ✱9·zz (`PF.orPlus`) and his rule Switch (`Thm9.switch`,
    `SwitchStep`; R3). Switch is the (x)(∃y) direction of ✱8·13 (`SwitchStep.toExch`,
    `ExchStep.toSwitch`) and a derived rule of C (`switch_russell`); every step of ✱8·13 is derivable
    in L (`exch_plus`); Switch is derived in ✱10 (`switchStep_q10`).
  - **B** (`Reading.convention`): a precedence convention read off PM's proofs (`PF.or`; R4), kept as a
    cross-check. The prenex Switch, an earlier repair, is kept for comparison (`Reading.prenexSwitch`,
    `Thm9.prenexSwitch`; R5); every theorem of C is one with it (`Thm9.russell_toPrenex`).

  Every proof of ✱9·2–✱9·521 except ✱9·31 is stated once for every reading; each step PM justifies by
  definitions is taken by `by_defs`. Results, measured and pinned (docs/STAR9_READINGS.md,
  `tests/test_star9_readings.py`, generated by `scripts/star9_readings.py` from
  `Checks/Star9Readings.lean`):
  - the 28 numbered ✱9 propositions: 27 under A (✱9·31 open), 28 under C, L and B. In C ✱8·13 takes
    one step of PM's proofs, ✱9·31 (3)–(4) (`f9_31_russell`); in L Switch takes the same step
    (`f9_31_switch`); under B it is a definitional rewrite (`f9_31`);
  - the four ✱10 assertions under every reading;
  - p. 142 for one apparent variable per letter: 50 (A), 65 (C), 63 (L), 67 (B) of 70;
  - ✱10·12 for every p given `Rep` and a variable of every type; under B from the primitive
    propositions (`distrib_convention`); `star9_iff_star10` under every reading, given `Rep` for it.

  Open: whether C and L prove the same expressions; completeness of C (ROADMAP; Landini's §5 as prior
  work). Names: the former `PF.or` is `PF.orPrinted` (A), the former `PF.orL` is `PF.or` (B); `f9_31_3`
  is `f9_31_dem`; `QF.toF9` takes the definitions, `Rep` the reading. New: PM/Found9/Exch.lean,
  Switch.lean, SearchTactic.lean (meta code for the proof search, outside the `PM` namespace),
  docs/REPAIRS.md. PM_CLAIMS A10 is checked under the working reading (28 checked, 21 partly checked);
  A11, A12, A14, A15, A17, A28, A29 give results per reading. The ✱9 ledger check also reads
  `f9_N_russell` and `f9_N_switch`. AllAxioms: 39 axiom users (6 new compiler-generated `injEq`
  lemmas); the AxiomCheck generator now reads `mutual` blocks and `_root_` names.
- **The roadmap as nested groups, generated from data.** `data/roadmap.json` holds the plan: four groups (PM
  itself; checking underneath; comparing across; results about PM), their subgroups, and 66 tasks, each with
  status, size, dependencies, order (by dependency, or by choice with the reason) and the prior work found for
  it, with an evidence level for each entry. `scripts/roadmap_chart.py` draws the charts in `docs/roadmap/`
  and writes the roadmap section of the README and the tables of `docs/ROADMAP.md`, filling in counts from
  `docs/PROGRESS.md`, `docs/PM_CLAIMS.md` and the ✱9 ledger; `tests/test_roadmap.py` keeps them in step.
  Changes to the plan: the finite first-order core (adequacy, stage 2) is the gate for pm.mm beyond ✱5, the
  Rocq re-check and incompleteness, because a `QThm` proof is infinitely branching; incompleteness goes
  through a first-order presentation of PM, reusing an existing library in a separate package; the Rocq
  re-check is our own small checker over our own certificates; a verified checker for Lean's kernel fragment
  follows the census directly, starting with existing ones; the Lean–ZFC links are cited and re-checked, not
  rebuilt; Appendix B's goal is to locate the failing step and prove a narrower replacement; Mathlib bridges
  start at ✱100, in a separate package. New tasks: ✱9·31 and the one-variable cases of p. 142, a normal-form
  proof of `Rep`, every theorem under both foundations, the converse of adequacy, and a check that the
  transcribed ✱1–✱5 formulas parse with the printed dots and are derivable. Tasks that moved say why.
  `docs/PRINCIPLES.md`: principles 6 (search prior work first) and 7 (the order is a plan, not a contract).
- **Corrections after a second external review.** PM_CLAIMS A12 is partly checked (27 checked, 22
  partly checked): ✱10·12 is proved in ✱9's method for an elementary p (`f10_12`), and for every p only
  given `Rep` and a variable of every type (`Rep.distrib`); A14 names both hypotheses of `qthm_toF9`.
  For a p with apparent variables the two sides of ✱10·12 can be the same proposition (p = (∃u) . χu,
  φ elementary: pinned by `rfl` in `Checks/PinnedStatements.lean`) or differ (`distrib_sides_ne`); the
  docs had said they always differ. The ✱9·31 finding is stated as what it shows: the cited
  definitional step fails, not that ✱9·31 is false or underivable.
- **✱9·07–✱9·08 as printed** (after an external review; `PM/Found9/Syntax.lean`): ✱9's disjunction
  `PF.or` now applies ✱9·03–✱9·08 to the outermost quantifier of each side, as printed, with ✱9·07·08
  "also when φ and ψ are not both elementary" (pp. 135–136). It had taken every leading universal
  quantifier of the left side out first, so that, for φx = (z) . R(x, z), "(x) . φx . ∨ . (∃y) . ψy" was
  (x) : (z) : (∃y) instead of (x) : (∃y) : (z) (pinned in `Checks/PinnedStatements.lean`). Changed
  results, which correct the entry below: in PM's proof of ✱9·31 the step from line (3) to line (4),
  cited as "[(3).(✱9·03·02)]", is not a definitional rewrite under the printed definitions (it reads
  ✱9·03 where ✱9·07 applies; `f9_31_step`), and no step exchanging quantifiers is cited. So ✱9·31 is
  open: lines (1)–(3) are proved, and whether ✱9's method derives it is not settled (28 numbered ✱9
  propositions, 27 proved). PM_CLAIMS A10 is partly checked; p. 142 for one apparent
  variable per letter: 50 of 70 cases (was 67), the 20 open ones listed in docs/STAR9_FOUNDATION.md §7;
  ✱10·12 is proved in ✱9 for an elementary p, and for every p given `Rep` and a variable of every type
  (`Rep.distrib`), so `qthm_toF9` now takes `hV` as `star9_iff_star10` already did. ✱9·21 and ✱9·22
  are now direct rules for every function. `star9_iff_star10`, `thm9_toQ`, `thm9_sound`, `consistent9`
  and `thm9_unsound_empty` are unchanged. The earlier reading is kept as `PF.orL`, only to state the
  ✱9·31 finding. Ledger rows may now have method `open` (✱9·31).
- **✱9 by its own method** (`PM/Found9/`, docs/STAR9_FOUNDATION.md): ✱9's primitive propositions as
  `Thm9 S`, ✱9·2–✱9·52 along PM's lines, ✱10's primitive propositions proved in ✱9. `star9_iff_star10`:
  every ✱9 theorem is a ✱10 theorem (given a variable of every type), and every ✱10 theorem is a ✱9
  theorem given `Rep`, ✱1·2–✱1·6 for every ✱9 proposition (PM's claim on p. 142, not proved). p. 142 for
  one apparent variable per letter: 67 of 70 cases; the three ✱1·6 cases with p universal and q
  existential are open. Without an individual ✱9's method asserts a false instance of ✱9·1
  (`thm9_unsound_empty`); ✱10's is sound in every structure. PM_CLAIMS: new rows A28, A29; A10, A12
  checked, A11 (use) checked, A15, A17 partly checked; 77 rows. Ledger `data/star9f_ledger.json`, checked
  by `Checks/LedgerCheck.lean` (check 3). AllAxioms: 33 declarations use an axiom (was 25), the 8 new
  ones Lean's `injEq` lemmas of ✱9's syntax; no PM derivation uses one. AxiomCheck now prints every
  public theorem of every file under PM/ (1017).
- **PM's claim of p. 200 checked** (docs/PM_CLAIMS.md, D1): "every proposition about a class expresses an
  extensional property of the determining function of the class". `ClsExpr` (PM/Star20.lean) is the
  expressions of a class that PM's notation forms, and `clsExpr_ext` proves each of them extensional, so the
  analogue of ✱20·3 for classes of classes holds for them with no premise (`qclsExpr20_3`). The same for
  relations, p. 213 (`RelExpr`, `relExpr_ext`, `qrelExpr20_3`). `qcls20_3` keeps its premise for an
  arbitrary Lean function (docs/CLASSES_OF_CLASSES.md). The bare ψx is not an expression PM's notation
  forms about the class, and is extensional anyway (`clsExt_app`, `relExt_app`). ✱20·4 and ✱21·4 keep
  their proofs from the premise version; checks prove the same statements by the premise-free route.
- **Design principles and PM's claims** (`docs/PRINCIPLES.md`, `docs/PM_CLAIMS.md`): the standing principles
  collected on one page, with a new one (maintainer): PM's claims about its own system are checked in Lean,
  not adopted. 75 such claims from the Introduction and ✱1–✱21 are listed with their pages and status.
- **LICENSE-CC0**: the CC0 1.0 legal code, for `docs/FORMALIZATION_COMPARISON.md`.
- **Classes of classes** (maintainer's decision, docs/TYPES_DESIGN.md §5, Q6): ✱20·03, ✱20·08, ✱20·081
  and ✱21·03, ✱21·08–✱21·083 as printed, and ✱20·4, ✱20·41, ✱21·4, ✱21·41 by the analogue of ✱20·3 for
  classes of classes (p. 206). ✱20 is at 53 of 55, ✱21 at 46 of 48 (docs/CLASSES_OF_CLASSES.md).
- **Regression tests** (`tests/`, `Checks/`): one test for each mistake a review has caught; the statements
  once corrected are pinned in the build; `Checks/LedgerCheck.lean` checks citations and ledger rows
  against proof terms; `tests/run_all.sh` runs every check.
- **Ledgers list every proposition a proof uses.** ✱10·21, and the steps carried under an apparent
  variable inside helper lemmas, are listed as under-exists glue; an equivalence read as an implication is
  tacit outside a displayed chain and chain glue inside one (docs/FIDELITY.md). ✱20·11, ✱21·11 and ✱21·21
  become `pm-lines+extra`.
- **Repository reorganization.** The README was shortened. New pages: `docs/PROGRESS.md`, `docs/FIDELITY.md`,
  `docs/VERIFICATION.md`, `docs/ARCHITECTURE.md`, `docs/SEMANTICS.md`, and `docs/FORMALIZATION_COMPARISON.md`
  (moved from the text audit's README, still CC0). Also new: `data/README.md`, `scripts/README.md`,
  `CITATION.cff`, `CONTRIBUTING.md`. The generators moved from `data/` to `scripts/`. Statement regeneration
  is now public and reproducible: `scripts/parse_vol1.py`, a self-contained `scripts/gen_lean.py`,
  `data/vol1.jsonl`. Also published: the Vol I item list (`data/vol1_items.json`), the Vol II label list
  (`data/vol2_labels.json`) and the progress counter (`scripts/progress.py`). No proof changed.
- **Three fidelity counts kept** (maintainer's decision; docs/TYPES_DESIGN.md §5, Q7).
- **✱14·3 as a schema** (`aea2007`): its antecedent, with p, q real, is a premise, so it is one theorem per
  f, φ, χ, proved along PM's Dem. `qtfnCongr` proves the premise for every truth-function built by
  ✱1–✱11's processes. All 47 numbered ✱14 propositions are now proved. A type of propositions, needed for the
  printed form, is an open question (Q8).
- **Ledgers** (`ac0cdd1`): `extra_used` no longer lists chain glue or tacit steps, and
  `data/fidelity_counts.py` checks this. The ≡ `Trans` instance of `PM/Chain.lean` is by ✱4·22.
- **✱20 and ✱21** (`1efb323`, `99b4643`, `87e802a`, `26ea05e`): 51 of ✱20's 55 numbered propositions
  and 44 of ✱21's 48 are proved along PM's lines, with ledgers, glue annotations and three fidelity counts.
  ✱20·4, ✱20·41, ✱21·4 and ✱21·41 (classes of classes) are open (Q6). ✱20·631, ✱20·632, ✱21·631 and
  ✱21·632 are built into the syntax.
- **Displayed chains as `calc` blocks** (`3169c1a`): `PM/Chain.lean`, and a `glue` field in the ledgers
  beside `fidelity`.
- **✱14·32 as printed**, with ≡ after E!(ιx)(φx) (`aae43c2`), after an external review.
- **✱13 and ✱14 along PM's lines** (`6bc1b54`, `7e627b9`, `002ccf3`): all 25 numbered ✱13 propositions,
  including ✱13·3, and 46 of the 47 of ✱14. Theorems that use ✱12·1 take `[Reducibility S]`.
- **Fidelity ledgers for ✱12, ✱13, ✱14 and ✱20** (`78a4281`), to the ✱11 standard.

## 2026-10-11

- **Styles of predicativity** (`5274808`, `76d18ca`, `ea63888`, `d27f5f9`): there are two readings of
  "predicative", matrix (p. 172, primary) and lowest order (p. 56), and two of a real function variable
  (p. 55, default; p. 54), so four styles. Every PM theorem is checked under each (`StyleCheck.lean`).
  `styles_equiv`: with reducibility, any two styles derive the same theorems. `realPhi_every_system`.
- **Finite coded model** (`57e8404`): consistency and the five counter-models without Lean axioms.
- **Rules as opt-in modules** (`d40230d`): `QThm S` over a system `Sys`; reducibility and comprehension as
  modules with classes; `RedCheck.lean` cross-checks signatures against proofs.
- **Ramified types (1910)** (`5a6a38b`, `61b81ba`): `Ty` with functions of one and two arguments and their
  orders, ✱12·1/✱12·11 as rules, collapse-model soundness, and first ✱12, ✱13, ✱14, ✱20 results. Design
  note `docs/TYPES_DESIGN.md`. A follow-up (`8a626c7`) applied fixes from an external review.
- **✱11** (`fbe97da`): all 51 assertions and the four rules along PM's lines; ledger
  `data/star11_ledger.json`.
- **Many-sorted formulas** (`bea0bbe`): `QF V` over `V : Ty → Type`; counter-models and consistency at a
  model's own variables.
- **Public release** (`6368067`, `a7ac5b8`): MIT licence, build and check instructions, the exhaustive
  axiom audit (`AllAxioms.lean`), exact fidelity counts and the scope of the ✱9–✱10 semantics.
- **✱9–✱10** (`66a0601`): ✱10's alternative method (`PM/Quant.lean`: syntax, primitives, soundness,
  counter-models), ✱1–✱5 lifted, ✱9's primitives and ✱10·1–✱10·57. Design note `docs/STAR9_DESIGN.md`.

## 2026-10-08

- **✱2–✱5 follow PM's proofs** (`b6cefb8` … `4471b5c`): 74 of the 85 `Replay2` proofs were rewritten to
  follow PM's Dem. lines or hints; ledger `data/replay2_ledger.json`.
- **Proof anomalies** (`3d20959`): ✱4·32, ✱4·42 and ✱4·43 checked against the 1910 print.

## 2026-10-04

- **Baseline** (`e5dfa14` … `7f51c0d`): the deep embedding of ✱1; all ✱2–✱5 statements; 103 replayed
  theorems; derived rules and the remaining 85; the completeness theorem; ledger `data/replay_ledger.json`
  and the statement generator.

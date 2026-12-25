# Roadmap

What this project plans to do, how the pieces depend on each other, which tasks wait for others and why,
and what is already known about each from prior work. <!-- deps: none --> PM's claims about its own system, and their status,
are in [PM_CLAIMS.md](PM_CLAIMS.md); decisions already taken are in [TYPES_DESIGN.md](TYPES_DESIGN.md);
measured progress is in [PROGRESS.md](PROGRESS.md). Statuses are those of the commit that contains this
page; the counts in it are read from PROGRESS.md, PM_CLAIMS.md and the ✱9 ledger (data/star9f_ledger.json)
when it is generated, not copied by hand.

<!-- generated:overviewchart:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="roadmap/overview-dark.svg">
  <img alt="Roadmap overview: three groups of work (PM itself; Comparing across; Results about PM) and four milestones (Vol I checked; Vol II checked; Vol III checked; First edition audited); tracked elsewhere: Checking underneath, with two milestones (Lean's kernel fragment verified; The derivations' fragment of Lean grounded in ZF)" src="roadmap/overview-light.svg">
</picture>
<!-- generated:overviewchart:end -->

## Principles

The project's standing principles are in [PRINCIPLES.md](PRINCIPLES.md). Four of them shape this plan: check
PM's claims (§5), search prior work first (§6), the order is a plan, not a contract (§7), and one source,
many checkers (§8). For the claims: every row of PM_CLAIMS.md belongs to exactly one task of this plan, most
of them in the subgroup *PM's claims about its own system*, grouped by the page's sections and by the kind
of work they ask for, and a task with claims is done exactly when each of its claims is checked; which pages
PM_CLAIMS.md covers is stated in its Scope paragraph. What the searches for prior work found so far is
listed under each subgroup below.

## How the plan is organized

The work here is in three **groups** that run side by side:

1. **PM itself**: the text, volume by volume and chapter by chapter, with PM's claims checked as each
   chapter is reached; and the 1925 second edition.
2. **Comparing across**: the same statements compared with other readings of PM, with mainstream
   mathematics (Mathlib), and with the printed text; and exported to formalization platforms, whose
   proofs come back to be checked here.
3. **Results about PM**: adequacy, incompleteness, the finitist audit, WKL₀ and decision procedures.

A fourth, **checking underneath** (the same derivations re-checked by independent Lean kernels, by
Metamath and Rocq checkers, and in ZFC; and Lean's own kernel, verified for the fragment this project
uses), is planned and tracked, with its two milestones, on another repository's board: see
[Tracked elsewhere](#tracked-elsewhere). What this repository has done of it stays documented here.

Each group is split into **subgroups**, and each subgroup into **tasks** the size of a chapter block or of
one stage of a larger piece of work. For each task the plan gives:

- its **status**: done, in progress or not started, read from the repository;
- its **size**: S (days to a few weeks), M (weeks to a few months) or L (several months or more), with the
  reason;
- what it **needs**: the tasks whose results it cannot do without. <!-- deps: none --> These are the **gates**: arrows between
  particular tasks, not walls between phases; <!-- deps: none -->
- what it is **helped by**: tasks that make it easier (shared tools, comparisons, experience) but are not
  required; <!-- deps: none -->
- its **order**: *by dependency* if it is placed as early as what it needs allows, or *by choice* if it is
  placed later than that, with the reason; <!-- deps: none -->
- the **prior work** found for it, with what the search found it good for (*reuse*: licensed code or data
  to import or depend on; *ideas*: read it, write our own; *check against*: an independent result to
  compare with; *nothing found*; *not yet searched*) and an evidence level for each entry: *measured* (its
  source was inspected at a pinned commit, and the entry links the repository, the commit and the file,
  with lines where useful; nothing was built unless said), *documented* (a paper or README says so; where
  the place has been recorded, it is cited), *unverified* (reported, not checked), or *from memory* (listed
  before the search reached this task). <!-- deps: none --> "Not found" means not found by the searches so far, not that nothing
  exists. Every repository inspected, with the commit read, is listed under
  [Where the prior work was read](#where-the-prior-work-was-read).

A few **milestones** mark the plan's progress, each named by what is true when it is reached:

<!-- generated:milestones:start -->
| Milestone | True when |
|---|---|
| Vol I checked | Every numbered assertion of ✱1–✱97 is derived from PM's primitive propositions, or listed with the reason it is not; every Vol I claim in PM_CLAIMS.md is checked or marked with why not. |
| Vol II checked | The same for ✱100–✱234: every assertion derived or listed with the reason; every Vol II claim checked or marked. |
| Vol III checked | The same for Vol III (✱250–✱375), read from its proofread transcription. |
| First edition audited | Vols I–III checked; the transcriptions of all three volumes checked against scans of the print; the census of which results use reducibility, infinity or the multiplicative axiom complete; the statement comparisons with set.mm and with other formalizations of PM complete. |

Two more, for the work tracked elsewhere ([below](#tracked-elsewhere)), are planned on the board of [proof-checking-across-foundations](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md):

| Milestone | True when |
|---|---|
| [Lean's kernel fragment verified](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#leans-kernel-fragment-verified) | The kernel features this project exercises are listed; a checker with a machine-checked correctness theorem for that fragment (an existing one, or our own restricted checker) re-checks the PM derivations and, if it accepts the three standard axioms, the whole build; and what that theorem covers, and what it does not, is stated. |
| [The derivations' fragment of Lean grounded in ZF](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#the-derivations-fragment-of-lean-grounded-in-zf) | Our restricted checker for the fragment the derivations use re-checks them; its soundness is proved against plain ZF in Lean and in set.mm, and against PM's ramified theory with and without reducibility (or the attempt without it shows where it fails); so the fragment is consistent relative to ZF. Full Lean4Lean is not required. |
<!-- generated:milestones:end -->

## The plan

The tables, lists and charts on this page and in the README are generated from one data file,
[data/roadmap.json](../data/roadmap.json), by [scripts/roadmap_chart.py](../scripts/roadmap_chart.py)
(see [Maintaining this page](#maintaining-this-page)).

<!-- generated:plan:start -->
### 1. PM itself

Formalize the text, volume by volume and chapter by chapter, and check PM's claims about its own system as each chapter is reached.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="roadmap/group-pm-dark.svg">
  <img alt="Group 1, PM itself: its subgroups and tasks" src="roadmap/group-pm-light.svg">
</picture>

#### Vol I (1910)

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| ✱1–✱5: the theory of deduction | done. 188 of 188 assertions proved from ✱1·1–✱1·6; complete for two-valued truth tables (PM_CLAIMS A1: checked). | M: 188 assertions with ledgers and a completeness theorem; finished. | nothing | nothing | by dependency |
| ✱9–✱14: apparent variables, types, identity, descriptions | in progress. By ✱10's method: ✱10 46 of 48, ✱11 51 of 51, ✱13 25 of 25, ✱14 47 of 47, ✱9 4 of 28. ✱14·3 is proved as a schema; a type of propositions is revisited if Vols II–III or the 1925 pass need propositions as variables (TYPES_DESIGN.md, Q8). By ✱9's own method all 28 of its numbered propositions are proved (next task); the next three tasks, about that method, are done. ✱20–✱25 use only the part by ✱10's method. | M: 199 assertions, 173 of 199 proved by ✱10's method; of the rest, those of ✱9 are proved by ✱9's own method. | ✱1–✱5 | ✱9 beside ✱10 | by dependency |
| ✱9's method beside ✱10's, shown to derive the same results (p. 144) | done. Built (PM/Found9, docs/STAR9_FOUNDATION.md), under four readings (docs/REPAIRS.md, docs/STAR9_READINGS.md): 28 of 28 numbered ✱9 propositions proved by ✱9's own method, along PM's lines (its Dem. lines for 12, our reconstructions of its hints for 16), in the working reading C (the definitions as printed with Russell's ✱8·13 carried over to ✱9), and in L, our formalization of Landini's ✱9+, and the cross-check B; 27 under the definitions as printed (A, with R2's order for two quantifiers of the same kind, which ✱9 leaves undefined), where ✱9·31 is derived by another route, without an exchange rule. `star9_iff_star10` makes the agreement conditional on Rep (✱1·2–✱1·6 for every ✱9 proposition) and on a variable of every type (PM_CLAIMS A29: checked); with the prenex Switch, under each choice of definitions for ∨, given a variable of every type, Rep is proved (`rep_prenex`), so for those readings the agreement needs only that assumption (`star9_iff_star10_prenex`); and so it is under every reading, where Rep is proved given that assumption (`rep_all`), so that a variable of every type alone is enough for the agreement (`star9_iff_star10_all`, PM/Found9/RepAll.lean). | M: A second set of primitive propositions, ✱9's development and an equivalence theorem. | nothing | nothing | by dependency |
| The one-variable cases of p. 142 left in each reading: derived by ✱9's method, or shown underivable | done. By the maintainer's ruling the working reading of ✱9 is C: the definitions as printed, with two quantifiers of the same kind the left side's first (the order ✱8 states and the Introduction gives for two universal propositions: 1910 p. 49; second edition p. 47), and Russell's own rule ✱8·13 of the second edition (1925, Vol. I, Appendix A, p. 636) carried over to ✱9 as a primitive rule, each a marked repair (docs/REPAIRS.md, R1, R2). In C ✱9·31 is derived along PM's lines, ✱8·13 taking the step (3)–(4) (`f9_31_russell`). Reading L, our formalization of Landini's ✱9+, is kept as a checked variant, where his rule Switch takes the same step (`f9_31_switch`; R3), and our own convention as a cross-check, reading B (R4). Under the definitions as printed alone (reading A) PM's demonstration of ✱9·31 does not go through: line (4), cited as definitional, is not a definitional rewrite (`f9_31_step`), and no other step is cited; ✱9·31 itself is derived there by another route, without an exchange rule (`f9_31_printed`), and the same route derives it in C without ✱8·13 and in L without Switch. Of the 70 one-variable cases of p. 142 (PM_CLAIMS A28: partly checked), 65 in C, 63 in L, 51 under A and 67 under B are covered in PM/Found9/Simul.lean, as in release 2.5.0, counting the searches and the separate derivation of ✱1·2 `x` (docs/STAR9_READINGS.md). With drinkers, given a variable of every type, all 70 are proved under A, in C without ✱8·13 and in L (PM/Found9/SimulDrinker.lean; the drinker (∃c) g (c′) . χc ⊃ χc′ with any list of intervening quantifiers whose bound variables do not occur in the matrix, PM/Found9/Drinker.lean; as Rep for such letters, `rep_oneVar_printed`, `rep_oneVar_plus`; docs/STAR9_FOUNDATION.md §7). The 3 cases that the search leaves under B are instances of `rep_all` (PM/Found9/RepAll.lean), which proves ✱1·2–✱1·6 for every ✱9 proposition under every reading, given a variable of every type. Given that assumption, all four readings prove the same expressions, each as the proposition its own definitions make of the expression (`readings_agree_read`), and the prenex Switch (R5) is admissible in each (`prenexAdm_all`). ✱8·13 with a separating stroke that is not the principal one, as Russell allows (p. xxvi; R1), is not needed for the one-variable cases in C, all proved without ✱8·13. Landini (2000) and ✱8 of the second edition are read (R1–R3; docs/STAR9_FOUNDATION.md §10). Landini's paper states no condition on the other quantifiers of Switch's formula A, where our formalization needs one (`switch_wide_unsound`; docs/STAR9_FOUNDATION.md §6). What is still to be read or checked in the sources of the repairs is listed in docs/REPAIRS.md, Literature. | M: The cases of ✱1·2–✱1·6 for one apparent variable per letter that the searches leave under each reading (5 in the working reading, 19 under the definitions as printed, 7 in L, 3 under B), all proved, given a variable of every type: with drinkers under A, C and L, and under B as instances of `rep_all`. | nothing | ✱9 beside ✱10 | by dependency |
| Rep: ✱1·2–✱1·6 for every proposition of ✱9's method (p. 142) | done. `rep_all` proves ✱1·2–✱1·6 for every ✱9 proposition in every system and reading, given a variable of every type. The proof establishes disjunctions in every order of their quantifiers and uses ✱9·11 for a constant function. It uses Switch in L and no exchange rule in A, C or B. Given that assumption, the prenex Switch is therefore admissible in every reading (`prenexAdm_all`), and ✱9's method agrees with ✱10's (`star9_iff_star10_all`). Whether the repetition of the proofs that PM proposes is enough for ✱1·2–✱1·6 is open. See docs/STAR9_FOUNDATION.md §§6 and 12. | L: Proved under every reading, given a variable of every type, by proving lists of propositions for every order of their quantifiers. | nothing | nothing | by dependency |
| Every theorem checked under both foundations, ✱9's and ✱10's | not started | M: As StyleCheck does for the predicativity styles; done if the cost measured on a trial branch is reasonable. | Rep | ✱9 beside ✱10 | by dependency |
| ✱20–✱24: classes and relations | done. ✱20 53 of 55, ✱21 46 of 48, ✱22 72 of 72, ✱23 72 of 72 and ✱24 70 of 70 proved: done, the rest being ✱20·631·632 and ✱21·631·632, about significance, which are built into the syntax. ✱23's proofs follow the analogous ✱22 proofs, as PM directs (p. 226; PM_CLAIMS D16: checked). ✱24's statements follow the 1910 print, as we read the scan, where the transcription differs, and ✱24·51, whose label the transcription mistypes, is proved and counted (docs/FIDELITY.md). Claims of [PM_CLAIMS.md](PM_CLAIMS.md): D16. | M: 317 assertions, ✱24·51 included (the transcription mistypes its label); ✱20–✱24 are done, ✱22 and ✱23 being the calculus of classes and of relations, ✱24 the universal class, the null-class and the existence of classes. | ✱9–✱14 | nothing | by dependency |
| ✱25: the universal relation, the null relation, and the existence of relations | done. ✱25 70 of 70 proved: all 70 numbered propositions and the three definitions (PM/Star25.lean). PM gives none of the proofs ("Proofs will not be given, as they proceed precisely as in ✱24", p. 241); each is written out along its ✱24 analogue's, and the ledger names the analogue per row (pm_text "analogue"); PM_CLAIMS D15: checked. The 1910 print's ✱25·37 and ✱25·412 are not theorems; the corrections the transcription applies, the analogues of ✱24·37 and ✱24·412, are proved (they are entries of Whitehead and Russell's own "Additional Errata to Volume I", printed in Vol II (1912), p. [viii]: docs/FIDELITY.md). Later chapters cite ✱25, from ✱31, ✱33, ✱34 and ✱35 on. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): D15. | S: 3 definitions and 70 assertions (pp. 241–243), the analogues for relations of ✱24's, with the same numbering; PM prints no proofs, so each is written out along ✱24's. | ✱20–✱24 | nothing | by dependency |
| Apparent classes of classes and their identity, needed from ✱37 on | in progress. Decided (literal reading of ✱20·08) and built for the definitions and ✱20·4, ✱21·4; for ✱37, apparent classes of classes, their identity, inclusion and descriptions, and the analogues of the propositions of ✱20 that ✱37 uses, are built too; for ✱38 classes and relations of every kind of argument, with the same laws; and for ✱40 to ✱43 and ✱50 to ✱56 the analogues for every kind of what those chapters use of ✱22–✱25; the rest of ✱20–✱25 for classes of classes is not (docs/CLASSES_OF_CLASSES.md). | M: A second layer of the class construction, built as printed (✱20·08), with its identity. | ✱20–✱24 | nothing | by dependency |
| Extensionality of expressions of classes of terms and relations between terms (pp. 200, 213) | done. PM_CLAIMS D1: checked, for PM's expressions of classes of terms and of relations between terms. Every expression that `ClsExpr` or `RelExpr` generates is extensional (`clsExpr_ext`, `relExpr_ext`). The general result at higher types remains open. For a Lean function that uses the class otherwise, which PM's notation cannot form, the premise remains. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): D1. | M: A general theorem over the expressions that `ClsExpr` and `RelExpr` generate, replacing an explicit premise. | ✱20–✱24 | nothing | by dependency |
| ✱30–✱38: the logic of relations | done. ✱30 (descriptive functions), ✱31 (converses of relations), ✱32 (referents and relata), ✱33 (domains, converse domains and fields), ✱34 (the relative product), ✱35 (limited domains and converse domains), ✱36 (limited fields), ✱37 (plural descriptive functions) and ✱38 (relations and classes derived from a double descriptive function) are done: every numbered proposition and definition of the nine is in PM/Star30.lean to PM/Star38.lean, with a ledger row for each proposition; ✱34·12 is stated with S⃗'z where the print has S⃗'x, and ✱35·89 as its authors corrected it (docs/FIDELITY.md). Seventeen have a premise on a letter that PM does not print, and do not hold for all Lean functions without it: in ✱31·51 and ✱31·52, that the function of a relation is extensional; in ✱35·93, ✱35·931 and ✱35·932, and in ✱37·706, ✱37·707, ✱37·71, ✱37·711, ✱37·712 and ✱37·713, that the function of a class is; in ✱38·1, ✱38·101, ✱38·11, ✱38·12, ✱38·22 and ✱38·23, that certain real letters are given by predicative functions, which for terms, classes of terms and relations between terms is a theorem. For ✱31, ✱35 and ✱37 the extensionality premises are proved for expressions of classes of terms built by `ClsExpr` and of relations between terms built by `RelExpr` (docs/FIDELITY.md, 'Conditions that PM does not print'). Twelve propositions of ✱38, all but ✱38·2 and six of them among the seventeen, have a condition on the sign ♀: PM's (x, y) . E!(x ♀ y), and that x ♀ y respects the identity of x and of y, which PM does not print (docs/ARCHITECTURE.md). So 23 of the 481 have a premise that PM does not print, or prints only in part. The ledgers compare each proof with PM's Dem. or hint where one is given (✱35·94, ✱35·941 and ✱35·942 are not proved by their hints); for ✱32·31 to ✱32·35 the note after ✱32·35 supplies the comparison, and for thirteen propositions of ✱33 and six of ✱35 without a proof, hint or reference the row names the earlier proposition used for it (docs/FIDELITY.md). ✱35·7 is proved for descriptions of terms, not for those of classes that PM's examples D, ᗡ and C give (docs/ARCHITECTURE.md). Cnv is a relation of relations, and ✱32, ✱33 and ✱37 relate classes, individuals and relations to one another: ✱21·08 and ✱21·081 are read at those arguments (docs/CLASSES_OF_CLASSES.md). | M: Descriptive functions, converses, domains, relative products; mostly short proofs. | ✱20–✱24, ✱25 | nothing | by dependency |
| ✱40–✱56: products and sums of classes; unit classes and couples, including ✱54·43 | done. ✱40 (products and sums of classes of classes) is done: every numbered proposition and definition is in PM/Star40.lean, with a ledger row for each proposition; ✱40·18 is stated as its authors corrected it. Three have a premise that PM does not print, or prints only in part, and do not hold for all Lean functions without it: in ✱40·1 and ✱40·62, that a predicative function gives x or R, which for terms, classes of terms and relations between terms is a theorem; in ✱40·7, the condition of ✱38 on ♀ (docs/FIDELITY.md). ✱41 (products and sums of classes of relations), ✱42 (miscellaneous propositions) and ✱43 (the relations of a relative product to its factors) are done in the same way, in PM/Star41.lean, PM/Star42.lean and PM/Star43.lean: 89 propositions, 19 of them with the premise that a predicative function gives a letter; ✱43·491 is stated with β for the printed α, since the printed statement is refuted in Lean. With Section E (✱40–✱43) Part I is formalized, but for the exceptions listed in docs/PROGRESS.md ('What is formalized of Part I'). ✱50 (identity and diversity as relations), ✱51 (unit classes) and ✱52 (the cardinal number 1) are done in the same way, for things of any kind, in PM/Star50.lean, PM/Star51.lean and PM/Star52.lean: 137 propositions, 44 of them with a premise on a real letter that PM does not print, each with a counter-model without it, and five given a variable that the formula does not show. ✱53 (miscellaneous propositions involving unit classes) and ✱54 (cardinal couples) are done in the same way, in PM/Star53.lean and PM/Star54.lean: 85 propositions, 43 of them with a premise on a real letter that PM does not print, each letter with a counter-model without it. ✱54·43 is one of the 42 with no premise on a letter. PM says that from it 1 + 1 = 2 will follow, "when arithmetical addition has been defined" (p. 379). ✱55 (ordinal couples) is done in the same way, in PM/Star55.lean: 79 propositions, 46 of them with a premise that PM does not print, 44 on a real letter and two on the function φ, each with a counter-model without it; ✱55·281 is stated as its authors corrected it, and ✱55·35 with Λ̇ for the printed Λ. ✱56 (the ordinal number 2ᵣ) is done in the same way, in PM/Star56.lean: 47 propositions, nine of them with a premise on a real letter that PM does not print, each letter with a counter-model without it, and two given two variables that the formula does not show; ✱56·121 is stated with ⊂ for the printed ⪽, and ✱56·261 with Λ̇ for the printed Λ. With it Section A of Part II (✱50–✱56) is formalized. That 0, 1 and 2 are cardinal numbers, and that 2ᵣ is an ordinal number, is not proved: PM leaves both for later. | L: Classes of classes throughout. Of ✱54·43 PM says that 1 + 1 = 2 will follow from it (p. 379). | ✱30–✱38, classes of classes | nothing | by dependency |
| ✱60–✱74: sub-classes, relative types; one-many and one-one relations | in progress. ✱60 (the classes contained in a class), ✱61 (the relations contained in a relation), ✱62 (∈ as a relation), ✱70 (relations with referents and relata in given classes), ✱71 (one-many, many-one and one-one relations), ✱72 (more on them, with the principle of abstraction) and ✱73 (similarity, with the Schröder-Bernstein theorem) are done, for things of any kind, in PM/Star60.lean, PM/Star61.lean, PM/Star62.lean, PM/Star70.lean, PM/Star71.lean, PM/Star72.lean and PM/Star73.lean: 489 propositions, 184 of them with a premise on a real letter that PM does not print, each letter with a counter-model without it, and ✱72·14 with the condition on ♀ of ✱38 (docs/FIDELITY.md). Still to do: ✱63 to ✱65 (relative types) and ✱74 (one-many and many-one relations with limited fields). | L: Typical ambiguity and relative types become central here. | ✱40–✱56 | nothing | by dependency |
| ✱80–✱88: selections, with the multiplicative axiom as hypothesis | not started | M: Selections and ✱88's multiplicative axiom, carried as an explicit hypothesis as PM states it. | ✱60–✱74 | nothing | by dependency |
| ✱90–✱97: inductive relations | not started. Some properties of the ancestral with classes of one order are proved already, in PM/WithoutRed/Induction/. | L: The ancestral and induction in ramified types; the base for Vol II and Appendix B. | ✱60–✱74, ✱80–✱88 | nothing | by dependency |
| A model that sees orders: what reducibility adds (claim B11) | in progress. A structure that sees orders is built for the systems without comprehension and without ✱12·1 (`ordStruct`, PM/Models/Finite.lean); in them ✱13·101 is not a theorem for a second-order function, as a schema uniform in the variable family and the displayed arguments, so B11: partly checked. With comprehension, no two-valued structure at its own variables separates the system without ✱12·1 from the full system, in any of the four styles (`qsound_of_predicativeSound`, PM/Models/OwnVariables.lean). The Cohen model (PM/Models/Cohen.lean), with more than two truth values, does: ✱12·1 for a second-order function variable of individuals is not a theorem of a system without ✱12·1, with or without comprehension, in each of the four styles, as a schema uniform in the variable family and the function (`not_qthm_12_1_nonpred_without_red`). With comprehension, in each of the four styles, ✱13·101 is a theorem for every function at a variable family whose variables of x's type have decidable equality, by an exotic term that matches no finite formula of PM (`ident_imp_predicative_dec`, PM/Exotic.lean): a fact about this encoding, not about PM. For a finite syntax, in Metamath, with comprehension at the lowest order, a real function variable at its own order (p. 55), and without ✱12·1 and ✱12·11: ✱13·101 has no proof for the letter ψ, a function of no stated order, and holds for each function built from predicative functions of one or of two individuals by ∼, ∨ and quantifiers over individuals and over predicative functions of one individual, by an induction in words over theorems proved there, which extends Russell's argument of 1925 for one quantifier over first-order functions. So no such function is an example of what B11 says (metamath/pm-ramified-compr.mm; docs/PM_RAMIFIED.md). In Lean, with comprehension for all matrices and without ✱12·1 and ✱12·11: ✱13·101 is a theorem at every function written out from matrices in function variables of one or two arguments, (φ) . F!(φ!ẑ, x) among them where F! stands for a matrix, and not for a variable for a second-order function; ✱12·1 and ✱20·3 fail at x = a, which PM gives as a function that is not predicative (PM/WithoutRed/; docs/REDUCIBILITY_MAP.md). The styles differ only through comprehension. Without ✱12·1 and ✱12·11, with comprehension, no two of the four styles prove the same formulas at every variable family: three variants of the Cohen model (PM/Models/Graded.lean) each validate, at their own variables, the systems of some styles and refute a schema, uniform in the variable family, that another style proves (`styles_not_equiv`, PM/StylesDiffer.lean); in that system, whether every theorem of the lowest-order style with the p. 54 reading is one of the matrix style with the p. 55 reading is open. These are facts about the encoding, not about PM's own system. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): B11. | M: A new model in which the predicativity styles can differ without ✱12·1. | nothing | ✱9–✱14 | by dependency |

Prior work:

- **✱1–✱5** (check against). Done many times elsewhere; docs/FORMALIZATION_COMPARISON.md marks two projects as fitting within PM for ✱1–✱5, this one and l-pommeret/Principia-Mathematica, and one as fitting partly, PrincipiaMathematica_Agda, which uses the ✱1 rules over the Sheffer stroke. Metamath set.mm: 230 theorems labelled `pm1.`–`pm5.` and 280 with a PM number in all (labels matching `pm[0-9]+\.`, `$p` statements only, comments excluded, counted by scripts/count_setmm.py), CC0 (*measured*: [set.mm@405ce88 set.mm](https://github.com/metamath/set.mm/blob/405ce8897374f337393b19d25a128fdc52210fec/set.mm), [set.mm@405ce88 LICENSE](https://github.com/metamath/set.mm/blob/405ce8897374f337393b19d25a128fdc52210fec/LICENSE)); Metamath pmproofs.txt, ✱2–✱5 by condensed detachment, CC0 (*documented*); principia-rewrite (Coq, shallow: PM's propositions as Coq propositions over classical Coq, GPL-3.0): a comparison only (*measured*: [principia-rewrite@3f3bfc0 PL.v:1-4](https://github.com/LogicalAtomist/principia-rewrite/blob/3f3bfc09b43df42b34b03b2efb6ecdd764d1ea10/PL.v#L1-L4), [principia-rewrite@3f3bfc0 LICENSE](https://github.com/LogicalAtomist/principia-rewrite/blob/3f3bfc09b43df42b34b03b2efb6ecdd764d1ea10/LICENSE)).
- **✱9–✱14** (check against, ideas). l-pommeret/Principia-Mathematica (Lean 4): a deep ramified layer, ✱9 26 of 28 and ✱10 34 of 35 by our count (docs/FORMALIZATION_COMPARISON.md, built by us); no LICENSE file, so ideas only (*measured*: [Principia-Mathematica@3fb187a Principia/FirstEdition](https://github.com/l-pommeret/Principia-Mathematica/blob/3fb187a763db7865a46ec9204d33f1f318490a29/Principia/FirstEdition)); Metamath set.mm: 48 PM-numbered ✱10–✱14 theorems (✱10 13, ✱11 15, ✱13 11, ✱14 9), CC0 (*measured*: [set.mm@405ce88 set.mm](https://github.com/metamath/set.mm/blob/405ce8897374f337393b19d25a128fdc52210fec/set.mm)); Neo-Principia (Rocq, MIT): shallow, ✱9's definitions over Coq's `Prop → Prop` (*measured*: [Neo-Principia@752b04e pm/ch9.v:14-37](https://github.com/MudroadWhite/Neo-Principia/blob/752b04e18a9f1106b7088f6bdd05932a1876f8b5/pm/ch9.v#L14-L37)); Wang (1960): the predicate part of ✱10–✱14 is a decidable fragment (*documented*).
- **✱9 beside ✱10** (ideas, check against). Faithful ✱9 is reported hard. Landini (2000): §4 locates the flaw in ✱9·31's demonstration, which applies ✱9·03 to a p that contains quantifiers, and repairs ✱9 with two definitions (✱9·yy, ✱9·zz) and a rule, Switch; §5 proves the repaired system semantically complete for predicate logic without identity (*documented*: G. Landini, 'Quantification Theory in ✱9 of Principia Mathematica', History and Philosophy of Logic 21(1) (2000), 57–77, doi:10.1080/01445340050044646, §4 (pp. 63–64) and §5 (pp. 64–75); read in full); Urquhart (2016), on ✱9 and ✱10 (*documented*); Holmes's SML code (2002–04): a partial proof checker for ramified type theory, `theoldbook()` loading PM's ✱1 and ✱9/✱10 axioms, under a notice permitting free copying and use (*measured*: [Randall-Holmes.github.io@925857d RTT/rtt.sml:3](https://github.com/Randall-Holmes/Randall-Holmes.github.io/blob/925857da70ac7491cd5565574813fe0cccfc3599/RTT/rtt.sml#L3), [Randall-Holmes.github.io@925857d RTT/rtt.sml:4731](https://github.com/Randall-Holmes/Randall-Holmes.github.io/blob/925857da70ac7491cd5565574813fe0cccfc3599/RTT/rtt.sml#L4731)).
- **p. 142's one-variable cases** (ideas, check against). Landini (2000), §4: the flaw located in ✱9·31's demonstration (the moves from his lines 2 to 3 and 4 to 5 apply ✱9·03, stated for a quantifier-free p), and the repair: ✱9·yy, (x)Ax ∨ (y)By for (x)(y)(Ax ∨ By); ✱9·zz, (∃x)Ax ∨ (∃y)By for (∃x)(∃y)(Ax ∨ By); and Switch, from B[(x)(∃y)Axy] infer B[(∃y)(x)Axy] when a connective in A separates every free x from every free y. Formalized and kept as reading L, a checked variant (docs/REPAIRS.md, R3) (*documented*: G. Landini, 'Quantification Theory in ✱9 of Principia Mathematica', History and Philosophy of Logic 21(1) (2000), 57–77, doi:10.1080/01445340050044646, §4, pp. 63–64; read in full); PM's own Introduction defines the disjunction of two universal propositions: "(x).φx .∨. (y).ψy" as meaning "(x, y). φx ∨ ψy", which is Landini's ✱9·yy; ✱9 never states it (*documented*: Whitehead and Russell, Principia Mathematica Vol. I (1910), Introduction, Chapter II: 1910 p. 49 (Project Gutenberg eBook #78050, #Page_49; our transcription is from a scan of the 1910 edition); second edition p. 47, the page Landini cites); Russell's own rule in the second edition, ✱8·13: "If all occurrences of x are separated from all occurrences of y by a certain stroke, we can change the order of x and y in the prefix … and vice versa. Pp" (a primitive proposition, both directions, on the prefix). Carried over to ✱9 as the working reading C (docs/REPAIRS.md, R1) (*measured*: [Internet Archive item principia-mathematica_l2o7Ic0GMLeSLqcPnq, Principia_Mathematica_vol1.pdf, Appendix A, p. 636 (PDF page 680)](https://archive.org/details/principia-mathematica_l2o7Ic0GMLeSLqcPnq)); Landini: the idea of adding such a rule to ✱9. In his book Russell's Hidden Substitutional Theory (1998) he adds such a rule, Switch, to ✱9 (p. 282) and notes that such a rule occurs in Appendix A of the second edition (p. 220, n. 18); in 2005 he says that "A rule akin to ✱8.13 for switching quantifiers needs to be added to ✱9 to complete the system", and his encyclopedia entry borrows ✱8·13 for ✱9. Reading C states the idea in a form of our own (docs/STAR9_FOUNDATION.md §10) (*documented*: G. Landini, Russell's Hidden Substitutional Theory (Oxford University Press, 1998), p. 282 and p. 220, n. 18; 'Quantification Theory in ✱8 of Principia Mathematica and the Empty Domain', History and Philosophy of Logic 26(1) (2005), 47–59, doi:10.1080/0144534042000271148, p. 54; 'Bertrand Russell: Logic', Internet Encyclopedia of Philosophy, https://iep.utm.edu/russ-log/, §§2–3).
- **Rep** (ideas). No search of its own yet; found while reading Landini (2000). Landini (2000), §5: semantic completeness of his ✱9+ for predicate logic without identity, through a Russellian prenex normal form; the proof of Rep here (`rep_all`) does not use it (*documented*: G. Landini, 'Quantification Theory in ✱9 of Principia Mathematica', History and Philosophy of Logic 21(1) (2000), 57–77, doi:10.1080/01445340050044646, §5, pp. 64–75; read in full).
- **both foundations** (not yet searched).
- **✱20–✱24** (ideas, check against). A shallow embedding has reached ✱20. Neo-Principia (Rocq, MIT): `pm/ch20.v` contains 77 active `Admitted.` commands (a 78th is inside a comment); its audit identifies difficulties with the scoping of incomplete symbols and says that this embedding cannot implement the axiom of reducibility, and it explains how Rocq's equality hides the need for that axiom: a careful record to learn from (*measured*: [Neo-Principia@752b04e pm/ch20.v](https://github.com/MudroadWhite/Neo-Principia/blob/752b04e18a9f1106b7088f6bdd05932a1876f8b5/pm/ch20.v), [Neo-Principia@752b04e docs/5_audit.md:17-21](https://github.com/MudroadWhite/Neo-Principia/blob/752b04e18a9f1106b7088f6bdd05932a1876f8b5/docs/5_audit.md#L17-L21), [Neo-Principia@752b04e docs/5_audit.md:108](https://github.com/MudroadWhite/Neo-Principia/blob/752b04e18a9f1106b7088f6bdd05932a1876f8b5/docs/5_audit.md#L108)); l-pommeret/Principia-Mathematica: 183 statements and 128 proofs over ✱20–✱56 (our count, docs/FORMALIZATION_COMPARISON.md) (*measured*: [Principia-Mathematica@3fb187a Principia/FirstEdition](https://github.com/l-pommeret/Principia-Mathematica/blob/3fb187a763db7865a46ec9204d33f1f318490a29/Principia/FirstEdition)); Holmes: polymorphic typing for PM's classes (*documented*).
- **✱25** (ideas, check against). Of ✱24's pointers, Neo-Principia stops at ✱20 and the l-pommeret count is for ✱20–✱56 as a whole, so ✱25's own file is cited here. l-pommeret/Principia-Mathematica: ✱25's three definitions, and theorems named for three of its assertions (✱25·104, ✱25·5, ✱25·58), with no sorry; its header records PM's remark that the unprinted proofs proceed as ✱24's (*measured*: [Principia-Mathematica@3fb187a Principia/Deduction/Star25Derived.lean:9-16](https://github.com/l-pommeret/Principia-Mathematica/blob/3fb187a763db7865a46ec9204d33f1f318490a29/Principia/Deduction/Star25Derived.lean#L9-L16), [Principia-Mathematica@3fb187a Principia/Deduction/Star25Derived.lean:244-392](https://github.com/l-pommeret/Principia-Mathematica/blob/3fb187a763db7865a46ec9204d33f1f318490a29/Principia/Deduction/Star25Derived.lean#L244-L392)).
- **classes of classes** (not yet searched).
- **extensionality** (not yet searched).
- **✱30–✱38** (ideas). Landini, 'A Note on Principia's ✱38 on Operations' (Russell 41, no. 2, doi 10.15173/russell.v41i2.5046) (*documented*); l-pommeret/Principia-Mathematica: proofs into this range (*from memory*).
- **✱40–✱56** (check against). Metamath set.mm: pm54.43, with its own note on the translation (*measured*: [set.mm@405ce88 set.mm:110227-110244](https://github.com/metamath/set.mm/blob/405ce8897374f337393b19d25a128fdc52210fec/set.mm#L110227-L110244)); l-pommeret/Principia-Mathematica: proofs into ✱56 (our count, docs/FORMALIZATION_COMPARISON.md) (*measured*: [Principia-Mathematica@3fb187a Principia/FirstEdition](https://github.com/l-pommeret/Principia-Mathematica/blob/3fb187a763db7865a46ec9204d33f1f318490a29/Principia/FirstEdition)).
- **✱60–✱74** (ideas). l-pommeret/Principia-Mathematica: deep to about ✱70, then shallow, with nothing derived in ✱63 to ✱65 (docs/FORMALIZATION_COMPARISON.md) (*measured*: [Principia-Mathematica@3fb187a Principia/FirstEdition](https://github.com/l-pommeret/Principia-Mathematica/blob/3fb187a763db7865a46ec9204d33f1f318490a29/Principia/FirstEdition)); PM-MATS citation graph: 9,944 numbered propositions and 35,380 citations; all rights reserved, so consulted for ordering only (*measured*: [PM-MATS@53c587c src/pmdata.json](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/src/pmdata.json), [PM-MATS@53c587c LICENSE](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/LICENSE)).
- **✱80–✱88** (ideas). PM-MATS citation graph: consulted for ordering only (*measured*: [PM-MATS@53c587c src/pmdata.json](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/src/pmdata.json), [PM-MATS@53c587c LICENSE](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/LICENSE)).
- **✱90–✱97** (ideas). PM-MATS citation graph: consulted for ordering only (*measured*: [PM-MATS@53c587c src/pmdata.json](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/src/pmdata.json), [PM-MATS@53c587c LICENSE](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/LICENSE)).
- **order-seeing model** (ideas). The collapse and full truth-table models validate reducibility. `ordStruct` distinguishes the base system from the system with reducibility alone; in each of the four styles, the Cohen model distinguishes the system with comprehension and without reducibility from the full system, at ✱12·1 for a second-order function variable of individuals, as a schema uniform in the variable family and the function. Without reducibility and with comprehension, three variants of the Cohen model tell every pair of the four styles apart, as schemas uniform in the variable family, in this encoding; whether every theorem of the lowest-order style with the p. 54 reading is one of the matrix style with the p. 55 reading remains open. Reported research-level. Mares (2007): a semantics validating reducibility (*documented*); Fitch (1938), Lorenzen (1951): consistency of ramified PM without reducibility (*documented*); Kamareddine, Laan and Nederpelt: a modern reconstruction of PM's ramified types (*from memory*).

#### PM's claims about its own system

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Claims checked with their chapters (✱1–✱21) | done. Each row's Lean column in PM_CLAIMS.md names the theorem, check or construction. A claim of another task that is checked later stays with that task. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): A1, A2, A6, A7, A10, A22, A23, A24, A25, A27, B2, B10, C2, C4, C5, C6, C7, C9, D2, D4, D5, D6, D7, D10, D11, D12, E4. | S: Each was checked as its chapter was built. | nothing | nothing | by dependency |
| Claims about ✱9's method and its agreement with ✱10's (pp. 133–153) | in progress. A8, A15 and A18 are checked in ✱10's method and, given a variable of every type, in ✱9's under all four readings; A9, A12–A14, A16 and A17 are partly checked. In ✱9's method, under every reading, given a variable of every type, A29 is proved (A29: checked), and so is the conclusion of A28, though not that mere repetition of the proofs gives it for ✱1·2–✱1·6 (A28: partly checked). Claims of [PM_CLAIMS.md](PM_CLAIMS.md): A8, A9, A12, A13, A14, A15, A16, A17, A18, A28, A29. | M: Mostly settled by Rep and the ✱9 tasks; left of its own: whether repetition of the proofs is enough for ✱1·2–✱1·6 (A9, A28), ✱9's proofs of the ✱10 propositions PM proves both ways, and whether the five propositions of p. 144 are independent. | Rep | ✱9 beside ✱10, p. 142's one-variable cases, C complete | by dependency |
| Non-derivability and other metatheorems of ✱1–✱11: independence, the witness property, any number of variables | in progress. Checked so far: that of ✱9·2–✱9·521 only ✱9·31's proof uses ✱9·11 (A11), and ✱11 as PM states it, for two variables and in three propositions for three (A26). ✱10·221 is built into the typing (A19: assumed). Claims of [PM_CLAIMS.md](PM_CLAIMS.md): A3, A4, A11, A19, A20, A26. | M: ✱1·5 derived from the other four; independence by non-standard truth tables and models (an implicational base, ✱9·11); what remains of the witness property, which fails in its plain form; ✱11 for any finite number of variables; ✱10·221 in each particular case. | nothing | ✱9 beside ✱10, p. 142's one-variable cases | by dependency |
| Claims about reducibility and orders (pp. 54–62, 171–177) | in progress. B4: does not hold as stated. B9: ✱13 reaches ✱12·1 only through ✱13·101 (RedCheck.lean). Whether each proposition of ✱12–✱25 needs the axioms, when matrices are granted as predicative in their place: docs/REDUCIBILITY_MAP.md, and of ✱30–✱38, in a system for each of three readings of "predicative", in each of which some are not theorems without them: docs/REDUCIBILITY_MAP_RELATIONS.md; for classes the axiom is needed at x = a; for identity, F! in F!(φ!ẑ, x) standing for a matrix, ✱13·101 is a theorem at every formula written out from matrices and not for a letter for a second-order function. For a finite syntax, in Metamath, with comprehension at the lowest order and without ✱12·1, ✱13·101 has no proof for the letter ψ, also when ✱12·11 is added; in Lean, whose systems have ✱10's rules at predicative functions of two individuals, ✱12·11 gives ✱12·1 for functions of individuals, with comprehension in the two p. 55 styles and given an individual (docs/PM_RAMIFIED.md). B13: partly checked. We take PM's unary alternative (`CombAx1`) and its binary analogue (`CombAx2`) together as `CombAx`, in place of ✱12·1 and ✱12·11. With comprehension, in each of the four styles, it gives ✱12·1 for the functions obtained by ∼, ∨ and (t) from those that style admits as predicative and formulas not containing the argument, an induction that does not establish PM's descent by one order; without comprehension it does not give ✱12·1 for a second-order function variable of individuals, as a schema uniform in the variable family and the function. In every system that has it, with or without comprehension, ✱12·1 for χ is provably equivalent to the universal closure of ✱13·101 for χ, (x)(y) : x = y . ⊃ . χx ⊃ χy (PM/Reducibility/Combination.lean). B14: partly checked. Without comprehension, the system with ✱12·1 and ✱12·11 and the system with their n-th order forms have corresponding theorems under a recursive exchange, in the types of formulas and their variable families, of the predicative functions and those of the chosen order; whether that captures PM's use of representatives in a fixed hierarchy is a separate question (PM/Reducibility/NthOrder.lean). B12: checked, with classes and relations as objects of types of their own (docs/CLASSES_GIVE_REDUCIBILITY.md). Claims of [PM_CLAIMS.md](PM_CLAIMS.md): B4, B9, B12, B13, B14. | M: What a chapter can do without ✱12·1 and ✱12·11, asked for ✱12–✱25 in docs/REDUCIBILITY_MAP.md and for ✱30–✱38 in docs/REDUCIBILITY_MAP_RELATIONS.md, and to be asked of later ones (the two definitions of "predicative" are told apart without ✱12·1, with comprehension, as schemas uniform in the variable family: B4); then what is still open about the equivalent forms of reducibility of pp. 60–62. Open in B13: whether, with comprehension, the alternative gives ✱12·1 for a function variable of higher order without an exotic term. Open in B14: whether PM's use of representatives in a fixed hierarchy, for extensional functions of functions, is captured; and, with comprehension, a formulation of the converse of full_to_nth for uniform formulas or suitably restricted variable families, since raising excesses omits types, and comprehension at an omitted type can make the target inconsistent at a family where the source is consistent (full_to_nth_converse_fails). Open in B12, in Lean: that the existence of classes still proves nothing more about functions when classes with the same members are identical, for formulas written out with separate variables for functions and classes; docs/CLASSES_GIVE_REDUCIBILITY.md argues it on paper. | order-seeing model | ✱9–✱14 | by dependency |
| Claims about the hierarchy of types (Introduction, ✱12) | in progress. B1: partly checked. B16, that what is proved for a lower type is proved for a higher one: partly checked (docs/TYPICAL_AMBIGUITY.md). B17, on significance: partly checked, for a small part of PM's signs (docs/SIGNIFICANCE.md) and the propositions of ✱63 to ✱65 (docs/SIGNIFICANCE_63_65.md). B18, on the indices of t in ✱63: partly checked (docs/TYPE_INDICES.md). B3 and B15 are built into the formalization (assumed); B5 and B6 are not attempted. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): B1, B3, B5, B6, B15, B16, B17, B18. | M: The paradoxes formalized and shown avoided; consistency beyond a model's variables; every function obtained from matrices; elementary functions and matrices; the hierarchy of propositions from that of functions, which needs a type of propositions (its cost is estimated in TYPES_DESIGN.md §5, Q8). | nothing | ✱9–✱14 | by dependency |
| Claims about descriptions left open (✱14) | in progress. C8: partly checked. C3 is not attempted. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): C3, C8. | M: A counter-model for the converse of the scope propositions in general (C8); ✱14·3 with propositions as apparent variables, which needs a type of propositions, as B6 does (C3). | nothing | hierarchy claims | by dependency |
| Claims about classes and relations: transfer, scope, classes of classes, and the calculus of ✱22–✱25 | in progress. D8: partly checked. D9: partly checked. D13 and D14 are not attempted; D14 is about ✱22–✱25. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): D8, D9, D13, D14. | M: A general transfer theorem for the analogues PM quotes (D8); classes of classes and higher (D9); the scope of class symbols, the analogue of ✱14·113 (D13); the calculus of classes and relations as the analogue of the propositional one (D14). | ✱20–✱24, ✱25, classes of classes | extensionality | by dependency |
| Countervaluations and countermodels for PM's negative claims | in progress. E1: checked. E2: partly checked. E3: checked. E5: checked. E6: checked. E7 is about ✱22. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): E1, E2, E3, E5, E6, E7. | S: A countervaluation or a finite counter-model for each, as for the transcribed ✱1·4 and the converse of ✱11·26. | ✱20–✱24 | ✱9–✱14 | by dependency |
| Claims about the whole work, checked as the volumes are built | in progress. Each is checked over the chapters built, as far as its row in PM_CLAIMS.md says; F2: not attempted. Claims of [PM_CLAIMS.md](PM_CLAIMS.md): A5, A21, B7, B8, C1, D3, F1, F2, F3. | M: Kept up chapter by chapter: truth-functions and extensional functions are all PM needs (A5, C1, D3); no axioms of existence beyond those stated (A21); propositions as variables never needed (B7), nor reducibility beyond two variables (B8); PM's remarks on repeated proofs and on use (F1, F2); the Introduction's informal results (F3). | assumption census | nothing | by dependency |

Prior work:

- **claims checked** (not yet searched). The prior work of each chapter is under its task.
- **✱9 claims** (not yet searched). The prior work of ✱9's method is under its tasks (✱9 beside ✱10, p. 142's one-variable cases, Rep); the independence of the five propositions of p. 144 is not yet searched.
- **metatheorems ✱1–✱11** (ideas, check against). ✱1·5 adds nothing beside the other four primitive propositions (the derivation is sketched in PM_CLAIMS.md, A3), so A3's "less deductive power" does not hold of what can be derived. Bernays (1926), 'Axiomatische Untersuchung des Aussagen-Kalkuls der Principia Mathematica', Mathematische Zeitschrift 25, 305–320: ✱1·5 derivable from PM's other propositional primitive propositions (*documented*: B. Linsky, 'The Notation in Principia Mathematica', Stanford Encyclopedia of Philosophy, https://plato.stanford.edu/entries/pm-notation/, §3.2, which reports the result; Bernays's paper itself not read); Bernays (1926): the remaining four independent (*from memory*); Herbrand's theorem and Gentzen's midsequent theorem: the standard routes to a witness property for existential theorems (*from memory*).
- **reducibility claims** (not yet searched). The model's prior work is under the order-seeing model.
- **hierarchy claims** (not yet searched).
- **descriptions claims** (not yet searched).
- **class claims** (not yet searched).
- **non-theorems** (not yet searched).
- **whole-work claims** (check against). PM-MATS's citation graph, for PM's remarks on use (F2) beyond the formalized range: its 'Proves' edges give ✱9·31 as the only use of ✱9·11, and ✱20·701–✱20·703 and then ✱21 as the uses of ✱12·11, as PM's remarks on pp. 136 and 214 say; counts and checks only, no copying (all rights reserved) (*measured*: [PM-MATS@53c587c src/pmdata.json](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/src/pmdata.json)).

#### Vol II (1912)

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Per-item list of Vol II, and its claims listed by reading | not started. Only an upper bound on Vol II's labels exists (data/vol2_labels.json). | S: Reading and parsing; no proofs. | nothing | Vol I–II text | by dependency |
| ✱100–✱126 (Part III): cardinal arithmetic, to ✱110·643 (1 + 1 = 2) and inductive cardinals | not started | L: PM's cardinal numbers, their arithmetic, finite and infinite; Infinity (✱120·03) as hypothesis. | ✱80–✱88, ✱90–✱97 | Vol II list | by dependency |
| ✱150–✱186 (Part IV): relation-arithmetic | not started. Which Part III propositions it cites is to be measured from the citation graph. | L: Ordinal similarity and relation-numbers, with their arithmetic. | ✱90–✱97 | ✱100–✱126 | by dependency |
| ✱200–✱234 (Part V, first half): series | not started | L: Series, sections, limits; the base for Vol III. | ✱90–✱97 | ✱150–✱186 | by dependency |

Prior work:

- **Vol II list** (check against). PM-MATS citation graph: counts only, no copying (all rights reserved) (*measured*: [PM-MATS@53c587c src/pmdata.json](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/src/pmdata.json), [PM-MATS@53c587c LICENSE](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/LICENSE)).
- **✱100–✱126** (ideas). No deep formalization found. Burgess and Hazen (1998): elementary arithmetic inside ramified PM with infinity, without reducibility (*documented*); l-pommeret/Principia-Mathematica: ✱110 shallowly, through Lean's sets (*documented*); Metamath set.mm: ✱110·643 (1 + 1 = 2 for cardinals) as `dju1p1e2`, derived from pm54.43 (*measured*: [set.mm@405ce88 set.mm:113180-113190](https://github.com/metamath/set.mm/blob/405ce8897374f337393b19d25a128fdc52210fec/set.mm#L113180-L113190)).
- **✱150–✱186** (nothing found).
- **✱200–✱234** (nothing found).

#### Vol III (1913)

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Per-item list of Vol III, and its claims listed by reading | not started | S: Reading and parsing; no proofs. | Vol III text | nothing | by dependency |
| ✱250–✱276 (Part V, continued): well-ordered series, ordinals, compact and continuous series | not started | L: Well-ordering, transfinite ordinals and the order theory PM's reals use. | ✱150–✱186, ✱200–✱234, Vol III text | Vol III list | by dependency |
| ✱300–✱375 (Part VI): quantity: ratios, real numbers, measurement, cyclic families | not started | L: PM's own theory of quantity, little studied and not formalized as far as known. | ✱200–✱234, Vol III text | ✱250–✱276, Vol III list | by dependency |

Prior work:

- **Vol III list** (nothing found).
- **✱250–✱276** (nothing found). l-pommeret/Principia-Mathematica: shallow declarations; ✱260 as a list of strings (*documented*).
- **✱300–✱375** (nothing found). Gandon, Russell's Unknown Logicism (2012), on PM's Part VI (*from memory*).

#### 1925 second edition

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Record the edition differences, and the new Introduction's claims | not started | S: A list from reading, no proofs. | nothing | nothing | by dependency |
| ✱8 and Appendix A, in place of ✱9 | not started | M: A second quantification theory, compared with ✱9 and ✱10. | ✱9 beside ✱10 | finite core, edition differences | by dependency |
| Appendix B (✱89, induction without reducibility): locate the failing step and prove a narrower replacement | in progress. Line (3) of the proof of ✱89·16 is not a theorem of any of the first-edition systems considered in docs/MATHEMATICAL_INDUCTION.md, with ✱12·1 and ✱12·11 or without them (`not_89_16_3`); by the account of Linsky (2011, p. 152) Gödel had called it false in 1944. For relations between individuals ✱89·29 and ✱89·33, for any m above 0, and ✱89·34, for λ of any higher order, are not theorems, whatever numbers stand for Russell's 3 and 5, in two systems that have the types of the first edition and neither axiom, with comprehension by orders (in the second limited for functions of two arguments), ✱13·101 for functions of every order and extensionality granted (`own_not_89`, `s55_not_89`); docs/MATHEMATICAL_INDUCTION.md says what is granted and what is not shown. In three systems of ours with a grammar that by Linsky's account (pp. 158–160, 166–168) others find in Appendix B, for relations of the first order between individuals: in the larger system, which grants ✱13·101 at every type, R∗ₘ gives induction for the properties of every order, for m from 2 up (`sysAll_ind`); in the smaller system, which grants ✱13·101 for individuals alone, no order is enough (`not_ind`); the third has induction granted; docs/APPENDIX_B_INDUCTION.md says what is not answered. Which rules the second edition intends, and a narrower replacement in its own, are still to do. | M: The argument is a known dead end as stated: the step that fails (reported around ✱89·16) is located, and a narrower replacement is proved, or a countermodel to the step is given. | ✱90–✱97 | edition differences | by dependency |
| Appendix C: truth-functions and extensionality | not started | M: Builds on the truth-function results of ✱14 and the extensionality work. | ✱9–✱14 | extensionality, edition differences | by dependency |
| Full second-edition pass | not started | L: The revised calculus carried through the volumes, as a second pass. | edition differences, ✱8 and Appendix A, Appendix B, Appendix C | nothing | by choice, after ✱250–✱276, ✱300–✱375. After Vol III, as a second pass over a finished first edition. |

Prior work:

- **edition differences** (ideas). Linsky, The Evolution of Principia Mathematica (2011) (*documented*); PM-MATS's citation graph includes the 1925 edition's ✱8 (56 numbers) and ✱89 (43) (*measured*: [PM-MATS@53c587c src/pmdata.json](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/src/pmdata.json)).
- **✱8 and Appendix A** (ideas). No mechanization found. ✱8 and Appendix A are treated together; a treatment with the stroke alone misses the change to quantification. Russell's ✱8·13: the order of x and y in a prefix may be changed, in both directions, when a stroke separates their occurrences (a primitive proposition) (*measured*: [Internet Archive item principia-mathematica_l2o7Ic0GMLeSLqcPnq, Principia_Mathematica_vol1.pdf, Appendix A, p. 636 (PDF page 680)](https://archive.org/details/principia-mathematica_l2o7Ic0GMLeSLqcPnq)); Landini (2000), §6: ✱8's single set of definitions and its rule ✱8·13 avoid ✱9's flaw (*documented*: G. Landini, 'Quantification Theory in ✱9 of Principia Mathematica', History and Philosophy of Logic 21(1) (2000), 57–77, doi:10.1080/01445340050044646, §6, pp. 75–76; read in full); Hazen and Davoren (2000), 'Russell's 1925 logic', not read; cited by Linsky (2011, pp. 159, 167) (*documented*); a paper on ✱8 and the empty domain (History and Philosophy of Logic) (*documented*).
- **Appendix B** (ideas). Gödel (1944), 'Russell's mathematical logic', not read; by the account of Linsky (2011, p. 152) he objects to the proof of ✱89·16 and calls the question unsolved (*documented*); Myhill (1974), not read; by Linsky's account (pp. 148–153, 168) he proves that no fixed order is enough for the natural numbers (*documented*); Hazen (2004), not read; cited by Linsky (p. 168, n. 25) for a negative conjecture about induction (*documented*); Landini (1996); by Linsky's account (pp. 166–168) he proves ✱89·17 with a further principle of extensionality (*documented*).
- **Appendix C** (ideas). Nothing mechanized found. Hazen, on the 1925 Introduction and Appendix C; Russell concedes losses there (*documented*).
- **second-edition pass** (nothing found).

### 2. Comparing across

The same statements compared with other readings of PM, with mainstream mathematics, and with the printed text; and exported to formalization platforms, whose proofs come back to be checked here.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="roadmap/group-across-dark.svg">
  <img alt="Group 2, Comparing across: its subgroups and tasks" src="roadmap/group-across-light.svg">
</picture>

#### Other readings of PM

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Compare with set.mm's own PM theorems, chapter by chapter | not started. set.mm is listed in the formalization comparison but not measured. | S: Statement-level matching by PM number; a few hundred theorems. | nothing | ✱20–✱24 | by dependency |
| Compare other formalizations of PM, number by number | in progress. docs/FORMALIZATION_COMPARISON.md measures several projects, at the commits its Measured column gives. set.mm is not measured there, and four rows (PrincipiaMathematica_Agda, luk-pmproofs, pmproofs.txt, ndrwnaguib/principia) do not record which version was measured. | S: Statement-level comparison on the survey's common scale. | nothing | nothing | by dependency |

Prior work:

- **set.mm comparison** (check against). 280 theorems labelled with a PM number in set.mm and 201 in iset.mm (labels matching `pm[0-9]+\.`, `$p` statements only, comments excluded, counted by scripts/count_setmm.py), CC0, reaching ✱10–✱14 (48 in set.mm) and ✱54, not only ✱1–✱5 (*measured*: [set.mm@405ce88 set.mm](https://github.com/metamath/set.mm/blob/405ce8897374f337393b19d25a128fdc52210fec/set.mm), [set.mm@405ce88 iset.mm](https://github.com/metamath/set.mm/blob/405ce8897374f337393b19d25a128fdc52210fec/iset.mm)).
- **other formalizations** (check against). docs/FORMALIZATION_COMPARISON.md is itself the survey. l-pommeret/Principia-Mathematica: HEAD is still the commit docs/FORMALIZATION_COMPARISON.md measured (*measured*: [Principia-Mathematica@3fb187a README.md](https://github.com/l-pommeret/Principia-Mathematica/blob/3fb187a763db7865a46ec9204d33f1f318490a29/README.md)); the Agda PM development's ✱9 imports a module, PMClasses, that is not in the repository, so it cannot build as published (*measured*: [PrincipiaMathematica_Agda@023478b Star9.agda:10](https://github.com/yangg1g/PrincipiaMathematica_Agda/blob/023478b36c67fd0cd66e8015c06645b1161ead56/Star9.agda#L10)); Lacrimae-Angeli (Rocq): a deep embedding, begun: a typed expression language, and ✱1·7, ✱1·71 and ✱1·72 as axioms; no LICENSE file (*measured*: [Lacrimae-Angeli@dbdd4ac pm/lib/lib.v:112-228](https://github.com/MudroadWhite/Lacrimae-Angeli/blob/dbdd4ac039f9f65edf9369007e7573e6dfbbb72f/pm/lib/lib.v#L112-L228), [Lacrimae-Angeli@dbdd4ac pm/ch1.v:20-31](https://github.com/MudroadWhite/Lacrimae-Angeli/blob/dbdd4ac039f9f65edf9369007e7573e6dfbbb72f/pm/ch1.v#L20-L31), [Lacrimae-Angeli@dbdd4ac README.md:17](https://github.com/MudroadWhite/Lacrimae-Angeli/blob/dbdd4ac039f9f65edf9369007e7573e6dfbbb72f/README.md#L17)).

#### Mainstream mathematics (Mathlib), in a separate package

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Cardinal arithmetic (✱100–✱126) agrees with Mathlib's Nat and Cardinal | not started. A semantic agreement, not a conservativity result about the proof system, and labelled so. Bridges start at ✱100, where PM's cardinals start, and go through the collapse model, which already reads function types as Lean function spaces, so reading classes there is part of this bridge. They live in a separate package that depends on Mathlib, because the core depends on nothing. | M: The first bridge, with the package: theorems about the collapse model's denotations; typical ambiguity as a family of bridges that commute with type raising. | ✱100–✱126 | ZFC model of PM's types (tracked elsewhere) | by dependency |
| Relation-numbers (✱150–✱186) agree with Mathlib's order types, and with Ordinal for well-orders | not started | M: PM's relation-numbers cover relations that are not well-orders; Mathlib's Ordinal covers well-orders only. | ✱150–✱186, Mathlib: cardinals | nothing | by dependency |
| Series, ordinals and real numbers (Vol III) agree with Mathlib | not started | M: Order types, ordinals and PM's reals mapped to Mathlib's; the last step is easy once a complete ordered field is in hand. | ✱250–✱276, ✱300–✱375, Mathlib: cardinals | Mathlib: relation-numbers | by dependency |

Prior work:

- **Mathlib: cardinals** (ideas, reuse). No bridge from any historical or type-theoretic system to Mathlib found. Mathlib: `Cardinal.eq`, `mk_sum`, `mk_prod`, `lift_mk_eq` (*measured*: [mathlib4@9454a4c Mathlib/SetTheory/Cardinal/Defs.lean:115-279](https://github.com/leanprover-community/mathlib4/blob/9454a4c25a2b923eb55dba3098f2d6ae0484d09b/Mathlib/SetTheory/Cardinal/Defs.lean#L115-L279)); ZFLean (Apache-2.0): isomorphisms of products, powersets and function spaces (*measured*: [ZFLean@ae92823 ZFLean/Isomorphisms.lean:194-668](https://github.com/VTrelat/ZFLean/blob/ae928234e7ed6b26241344ef4ba6d7cf98c0ed91/ZFLean/Isomorphisms.lean#L194-L668)).
- **Mathlib: relation-numbers** (ideas). Mathlib: `RelIso`, `Ordinal.type_eq` (well-orders only) (*measured*: [mathlib4@9454a4c Mathlib/Order/RelIso/Basic.lean:558](https://github.com/leanprover-community/mathlib4/blob/9454a4c25a2b923eb55dba3098f2d6ae0484d09b/Mathlib/Order/RelIso/Basic.lean#L558), [mathlib4@9454a4c Mathlib/SetTheory/Ordinal/Basic.lean:131](https://github.com/leanprover-community/mathlib4/blob/9454a4c25a2b923eb55dba3098f2d6ae0484d09b/Mathlib/SetTheory/Ordinal/Basic.lean#L131)).
- **Mathlib: series and reals** (ideas, reuse). Mathlib: `inducedOrderRingIso` (*measured*: [mathlib4@9454a4c Mathlib/Algebra/Order/CompleteField.lean:279](https://github.com/leanprover-community/mathlib4/blob/9454a4c25a2b923eb55dba3098f2d6ae0484d09b/Mathlib/Algebra/Order/CompleteField.lean#L279)); Spivak Lean (Apache-2.0): Dedekind cuts made a field, then `isoFun_eq_inducedOrderRingIso` (*measured*: [spivak-lean@c24e9fc SpivakCalculus/Chapter29.lean:59](https://github.com/stormj-UH/spivak-lean/blob/c24e9fcb7e96873ea9d4769c453be1b3ca48d211/SpivakCalculus/Chapter29.lean#L59), [spivak-lean@c24e9fc SpivakCalculus/Chapter30.lean:675](https://github.com/stormj-UH/spivak-lean/blob/c24e9fcb7e96873ea9d4769c453be1b3ca48d211/SpivakCalculus/Chapter30.lean#L675)).

#### The printed text

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Vol I and Vol II transcriptions checked against scans; errata reported | in progress. Companion text audit. Vol I: a person checked every entry of the 107-entry errata report against the scan, and the report was sent to Project Gutenberg, which has replied and has a corrected source file, not yet applied to the ebook; further Vol I candidates await a human check. Vol II: 156 candidates, checked by a person on a sample only, not reported. | M: The Vol I report is checked and sent; the other Vol I candidates and all of Vol II each still need a person's check against the scan before they are reported. | nothing | nothing | by dependency |
| Vol III transcription proofread and checked against scans | in progress. At Distributed Proofreaders (companion text audit). | M: The volunteers' three proofing rounds are complete and the formatting round is open; the text audit has read the pages against the scan and has 161 candidates, checked by a person on a sample only, still to be reported to Distributed Proofreaders. | nothing | nothing | by dependency |
| ✱1–✱5 as transcribed: every formula parses with the printed dots and is derivable | in progress. PM/Statements.lean was generated from the transcription by a dot parser (scripts/gen_lean.py); ✱1·4's transcription error is the kind this catches, since the transcribed formula is not derivable. (✱4·42's, a citation missing from its Dem., was found by replaying PM's proof.) Not yet a standing check. It catches underivable transcriptions only: a derivable formula can still be mistranscribed. | S: The dot parser and the completeness theorem exist; the task runs them on the raw transcription as a standing check and reports each failure to the text audit. | nothing | Vol I–II text | by dependency |
| Statement mutation: are statements tied to their proofs and to PM? | done. Standing, in two tiers (docs/STATEMENT_MUTATION.md, 'Where it runs'): --quick is a step of tests/run_all.sh and check 0 of an export's checks before upload (scripts/prove2me/verify.py, run on the commit exported; --no-mutation, recorded in the report, for a commit that predates the tool, such as the 1.0.0 export); --full is run by hand, with scripts/release_check.sh, from release 5.0.0 on before a release is pushed. The last full run, on the code of eadb13e, takes in ✱1–✱5, ✱9–✱62 and ✱70–✱73: no proof term accepts any of 26,284 mutants, and none is left undecided. The full run of 2026-10-15, ✱1–✱25 included (the Lean code and scripts of 608ba9d; docs/STATEMENT_MUTATION.md, 'Measured code'): no theorem has an unused hypothesis (1039 hypotheses in 1784 theorems written in the source, the 313 check theorems among them), and none of the 188 recompiled with a hypothesis replaced by True compiles. No proof term accepts any of 16,512 mutants, among them 836 one-change misreadings of ✱1–✱5 that are still tautologies, which the truth-table test alone would accept. Re-elaborating the ✱1–✱5 proof scripts, 14 of 1,155 tautological mutants compile, all renamings of the variables in eight natural-deduction proofs, so equivalent; 813 of the 836 misreadings are among the 1,155. The other 23 are mutants of the primitive propositions ✱1·2–✱1·6, Thm's constructors, which have no script and are checked against the proof term only. The eight are explicit terms that follow PM's Dem. lines on the Lean code of 1b3c4e6. In the full run on that code, none of the 1,155 tautological mutants recompiled. The tie of PM/Statements.lean to the transcription, which mutation cannot check, is tests/test_regeneration.py. The kernel compares each proof's type with each mutant on their normal forms (docs/STATEMENT_MUTATION.md, 'How a mutant is compared'), with the same verdicts as the direct comparison: checked side by side on 997 of the 999 statements, and on all 16,512 mutants by the records of two full runs. An audit of every node of the normal forms, deciding as the kernel does whatever the reducibility attributes and remembering a node only once its classification has succeeded, sends a statement to the direct comparison wherever a proof, a structure constructor or a unit-like term could make the two differ (33 of the 36 of ✱9), and wherever a node cannot be classified; three release reviews' witnesses, a proof-valued projection, a proof whose type is a proposition only behind an irreducible definition, and a node whose failed classification a later mutant of the same statement skipped, which earlier versions of the audit missed, are planted cases. The run on 608ba9d took 11 min 43 s with 8 jobs on an otherwise idle machine and about 1.94 GiB per process; comparing directly (the Lean code and scripts of 07f82e0) it took 2 h 32 min and about 22 GiB, nearly all of it in comparisons that grow steeply with the nesting of the class and relation definitions (✱22 70 s, ✱23 276 s, ✱24 689 s, ✱25 7482 s; ✱25·431 and ✱25·432 alone 3452 s and 3282 s). Hypothesis recompilation stays in --full (the maintainer's ruling 68). | S: A Lean meta-program over the proof terms and a driver that recompiles mutated sources: unused hypotheses in every theorem written in the source; one-change mutants of every ✱1–✱5 statement and the theorems from ✱9 on whose names are a PM number, generated lifts and some helpers among them, checked against the original proof term by the kernel; for the ✱1–✱5 statements proved in the replay files, the proof scripts re-elaborated against every mutant that is a tautology. Two tiers, each building first: the full run (its time: docs/STATEMENT_MUTATION.md, 'Results') and a quick sample for the export path (about 10 seconds). | nothing | nothing | by dependency |

Prior work:

- **Vol I–II text** (ideas, check against). No tool found that certifies formula transcriptions against scans. Gerrata (MIT): transcription against scans, the same architecture (*measured*: [Gerrata@045eebc README.md:5-17](https://github.com/Impression-Editions/Gerrata/blob/045eebc7e3328d2a7321d1f525fd95e82e5adf61/README.md#L5-L17), [Gerrata@045eebc pyproject.toml:10](https://github.com/Impression-Editions/Gerrata/blob/045eebc7e3328d2a7321d1f525fd95e82e5adf61/pyproject.toml#L10)); PM-MATS: counts only (all rights reserved) (*measured*: [PM-MATS@53c587c src/pmdata.json](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/src/pmdata.json), [PM-MATS@53c587c LICENSE](https://github.com/LogicalAtomist/PM-MATS/blob/53c587ce95c5c66d2489f10b8b5b2dce10e522a4/LICENSE)); Project Gutenberg eBooks #78050 (Vol I) and #78255 (Vol II) (*from memory*).
- **Vol III text** (ideas). Distributed Proofreaders' LaTeX workflow (*documented*).
- **dots check** (reuse). The text audit's scan comparison sets differences in PM's dots aside, but its scripts/dots.py parses the transcribed ✱1–✱5 formulas and tests them by truth tables, and scripts/gen_lean.py here copies that parser. What is still to be added here is the standing check, in which the completeness theorem is to turn each tautology into a derivation.
- **statement mutation** (ideas). Listed from memory; not yet searched with several engines. Lean's own unused-variables linter sees four of the seven cases the check plants for itself (docs/STATEMENT_MUTATION.md). Vacuity detection in model checking: a specification that holds for a reason other than the intended one (Beer, Ben-David, Eisner and Rodeh, 1997; Kupferman and Vardi, 1999) (*from memory*); Mutated conjectures used to evaluate Isabelle's counterexample generators (Blanchette and Nipkow, Nitpick, 2010) (*from memory*); the unusedArguments linter of Batteries, run on Mathlib by #lint: a declaration with an argument its value does not use (*from memory*).

#### Formalization platforms

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Export to formalization platforms, starting with Prove2Me (✱1–✱5) | in progress. ✱1–✱5 are exported and public on Prove2Me: 196 cards and 4 definition bundles, all proved there (docs/EXPORT_LOG.md), after a private pilot. The exporter and the checks it runs before upload are in scripts/prove2me/. Not yet exported: ✱9 onward. Making a private submission public cannot be undone, so that step is the maintainer's. The task sits with the comparisons rather than under checking: a platform is another place where proofs are found, not a checker of this repository, and what it returns is checked here. The platform description, environment list and terms were read on 2026-10-12. The terms took effect on 2026-09-24. | S: This repository stays the source of truth: an exporter generates a platform's files (definitions, statements, solutions) from it, and a proof found on a platform is pulled back and re-checked here before it counts. ✱1–✱5 are done; later chapters reuse the exporter. | ✱1–✱5 | nothing | by dependency |

Prior work:

- **platform export** (reuse). Prove2Me is the first platform exported to, not prior work on PM; the entries record what the export has to fit. Proofs contributed publicly there are Apache-2.0, so they can be imported once re-checked here. Prove2Me (prove2.me; Columbia): a platform on which definitions, statements and solutions in Lean are verified and organized into missions (*documented*: arXiv:2608.28433; https://prove2.me); Prove2Me's environments: Lean v4.33.1 (the default), v4.30.0 and v4.29.0-rc3, each pinned to a Mathlib commit (*documented*: Prove2Me's API, https://prove2.me/api/v1/environments); Prove2Me's terms: public contributions are licensed Apache-2.0, and the contributor keeps the copyright (*documented*: https://prove2.me/terms); Prove2Me's private missions and submissions: making a private theorem or mission public cannot be undone (*measured*: [prove2me_workspace@7898980 SKILL.md:23](https://github.com/prove2me/prove2me_workspace/blob/78989800ba0b3149ee34205257025bd0f617e8ef/SKILL.md#L23), [prove2me_workspace@7898980 references/contribute.md:198](https://github.com/prove2me/prove2me_workspace/blob/78989800ba0b3149ee34205257025bd0f617e8ef/references/contribute.md#L198), [prove2me_workspace@7898980 references/mission_captain.md:383](https://github.com/prove2me/prove2me_workspace/blob/78989800ba0b3149ee34205257025bd0f617e8ef/references/mission_captain.md#L383)); the repository at e3f64c3, built with only the toolchain line edited to Lean v4.33.1: it builds unchanged (49 build steps, no errors) (*measured*: [principia-mathematica-lean@e3f64c3 lean-toolchain](https://github.com/willmcginnis/principia-mathematica-lean/blob/e3f64c3e8973793bb6ec060a92ac8d2deee51aa4/lean-toolchain)).

### 3. Results about PM

Metatheorems about the formalized system: adequacy, incompleteness, the finitist audit, WKL₀ and decision procedures.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="roadmap/group-about-dark.svg">
  <img alt="Group 3, Results about PM: its subgroups and tasks" src="roadmap/group-about-light.svg">
</picture>

#### Finite syntax and adequacy

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Adequacy, stage 1: ✱1–✱5, a finite certificate format and both translations | not started | S: Propositional formulas are already finite; the work is the certificate format and both translations. | nothing | nothing | by dependency |
| Adequacy, stage 2: a finite first-order core for ✱9–✱14, with derivations as data, and the easy direction (every core derivation gives a QThm theorem) | in progress. A finite core for ✱1, ✱10·1, ✱10·11, ✱10·12, ✱12·1 and ✱12·11, its variables being places in a list of types, and the easy direction for it are proved (`QProof`, `QProof.toQThm`, PM/Types/Finite.lean; docs/TYPICAL_AMBIGUITY.md). Left: ✱9's own primitive propositions, comprehension, and signs for what ✱13 and ✱14 define, which this core writes out. Today `QF` binds with Lean functions and `QThm.gen` takes one premise for every variable, so a `QThm` derivation can have infinitely branching nodes (docs/SEMANTICS.md). In the plan as it stood, the core is the source for pm.mm beyond ✱5, the Rocq re-check and incompleteness; the Metamath files on ✱9–✱13·101 are written from the Lean terms, without it (docs/PM_RAMIFIED.md). | M: Finite syntax with named or de Bruijn variables, types and orders; finite derivations; a translation into QF and soundness at every V. | adequacy ✱1–✱5 | ✱9 beside ✱10 | by dependency |
| Adequacy, stage 2, the converse: from QThm back to the finite core | not started. Three ways, to be chosen before incompleteness starts: (a) a restricted QThm whose formulas are all well-formed; (b) the theorems needed re-derived in the core; (c) full conservativity. | L: Exotic intermediate formulas, the infinitary generalization rule and order side conditions; no precedent found. Possibly research-level. | finite core | nothing | by dependency |
| Completeness of ✱9's working reading C (the definitions as printed with Russell's ✱8·13): every expression true in every structure without abstraction is a theorem | in progress. Proved for the expressions whose quantifiers, all in front of an elementary expression as ✱9's definitions leave every proposition, are universal ones followed by existential ones (`complete_AE_russell`, PM/Found9/Completeness.lean; docs/STAR9_FOUNDATION.md §11): written out as finite data and true in every structure without abstraction (which need not have it), under every assignment to their variables, of any types, they are theorems of C in every system under every assignment to their real variables, without ✱8·13, so of A too; with soundness in those structures, every type having a value, for the system without comprehension and ✱12·1 (`thm9_sound_struct`), the two coincide on that class under the definitions as printed (`valid_iff_AE`). For that system the structures of `thm9_sound`, which have abstraction, are not the right ones: (∃f) . f!x is true in all of them and is not a theorem of that system at the variables of a structure with one value at each type (`fnEx_models_not_thm9`). With one step of ✱8·13 after that theorem, C proves, given a variable of every type, some expressions with an existential quantifier before a universal one, such as (∃x) : (y) . Px ⊃ Py, P a predicate letter (`drinker_russell`); under A, without ✱8·13, it is a theorem too, given an individual variable, by another route (`drinker_printed`), and so is the drinker for every elementary function with any quantifiers between its two that bind no variable, given a variable of every type (`drinker9_printed`, PM/Found9/Drinker.lean). Left: the expressions with an existential quantifier before a universal one, in general. The theorem covers finite expressions only, so it does not give Rep, which is stated for every ✱9 proposition and is proved by another route, given a variable of every type (`rep_all`). | M: A normal form for ✱9 expressions and a completeness proof for the reading, over the structures without abstraction (`QStruct`), in which, every type having a value, every reading is sound in the system without comprehension and ✱12·1 (`thm9_sound_struct`). | nothing | p. 142's one-variable cases, ✱9 beside ✱10 | by dependency |
| Adequacy, stage 3: classes and beyond | not started | M: Defined notation, classes of classes, and whatever the later volumes add (for example functions of three or more arguments), on stage 2's core. | finite core | classes of classes, ✱20–✱24 | by dependency |

Prior work:

- **adequacy ✱1–✱5** (nothing found). Propositional formulas have no binders; none needed.
- **finite core** (ideas). Two independent searches recommend this architecture: a finite core as the source of truth, related to the present encoding by a proved translation. FormalizedFormalLogic/Foundation (Apache-2.0): locally nameless first-order formulas (*measured*: [Foundation@611d57c Foundation/FirstOrder/Syntax/Classical/Formula.lean:28](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Syntax/Classical/Formula.lean#L28)); HOL_in_HOL_Deep (BSD): a locally nameless deep embedding (*documented*); lean-hoas: in Lean, a parametric encoding does not exclude exotic terms; no license, ideas only (*measured*: [lean-hoas@c550018 LeanHoas/PHOAS/Exotic.lean:27](https://github.com/p-pavel/lean-hoas/blob/c550018b5a18c00a1c9c50798f5ffdd0ba18a553/LeanHoas/PHOAS/Exotic.lean#L27), [lean-hoas@c550018 LeanHoas/PHOAS/Exotic.lean:91](https://github.com/p-pavel/lean-hoas/blob/c550018b5a18c00a1c9c50798f5ffdd0ba18a553/LeanHoas/PHOAS/Exotic.lean#L91)); Grenrus (2025, Agda): a well-formedness predicate and a proved round trip between de Bruijn and parametric terms; no license (*measured*: [nbexp@6c073dd src/NbEXP/SelfContained/Conv.agda:127](https://github.com/phadej/nbexp/blob/6c073dda6c9c5c0e498c72dbb05f55d5498420e1/src/NbEXP/SelfContained/Conv.agda#L127), [nbexp@6c073dd src/NbEXP/SelfContained/Conv.agda:261](https://github.com/phadej/nbexp/blob/6c073dda6c9c5c0e498c72dbb05f55d5498420e1/src/NbEXP/SelfContained/Conv.agda#L261)); Hybrid (Isabelle): an encoding over de Bruijn terms with an admissibility predicate and adequacy results (*documented*); Landini (2000), §5: ✱9 with his repair is semantically complete for predicate logic without identity, by a Russellian prenex normal form; for the core's ✱9 part, a completeness proof to follow or check against (*documented*: G. Landini, 'Quantification Theory in ✱9 of Principia Mathematica', History and Philosophy of Logic 21(1) (2000), 57–77, doi:10.1080/01445340050044646, §5, pp. 64–75; read in full); nothing for ramified types, or for derivations with an infinitary generalization rule (*unverified*).
- **converse** (ideas). Chlipala's well-formedness predicate for parametric syntax (*documented*).
- **C complete** (ideas, check against). No search of its own yet; found while reading Landini (2000). Landini (2000), §5: semantic completeness of his ✱9+ for predicate logic without identity, through a Russellian prenex normal form; whether his proof carries over to reading L, which formalizes ✱9+ with a further restriction on Switch (docs/REPAIRS.md, R1 and R3), is to be checked; L's rule Switch is a derived rule of C (`switch_russell`), so the proof is a model to adapt, not a result about C. Given a variable of every type, C and L prove the same propositions (`readings_agree`), so a completeness proof for L would give C's at every family of variables with a variable of every type (*documented*: G. Landini, 'Quantification Theory in ✱9 of Principia Mathematica', History and Philosophy of Logic 21(1) (2000), 57–77, doi:10.1080/01445340050044646, §5, pp. 64–75; read in full).
- **adequacy from ✱20** (nothing found).

#### Incompleteness

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| PM as a many-sorted first-order theory (the finite core), in a separate package that reuses the Foundation library | not started | M: The core presented as a first-order theory in Foundation's sense; Foundation brings Mathlib and classical axioms, so it stays out of the core package. | finite core | nothing | by dependency |
| Numbering of the core's formulas and derivations; 'is a derivation of' representable | not started | M: Standard arithmetization, taken from Foundation where its encoding fits. | first-order PM | adequacy from ✱20 | by dependency |
| Arithmetic interpreted inside the chosen PM theory, with Infinity as hypothesis: Robinson's Q, and IΣ₁ for the library's Gödel–Rosser theorem | not started. PM's cardinal route (✱100–✱126) is the default; a shorter internal interpretation may exist. Default: interpret IΣ₁, so that the library's theorem applies as stated; the alternative, a Gödel–Rosser proof from Q written here, is extra work the library does not provide. | L: Every axiom of Q proved inside the theory, with typical ambiguity resolved to one type; then induction for Σ₁ formulas, from PM's induction for inductive cardinals. Foundation's Gödel–Rosser theorem needs IΣ₁ ⪯ T, which Q alone does not give. | ✱100–✱126 | numbering | by dependency |
| Gödel's first theorem for PM, in the Gödel–Rosser form | not started | L: The diagonal argument is reused (Foundation's `incomplete_GR`); the work is the translation of PM's arithmetic into the language of ordered rings and the theorem's hypotheses for it: a Δ₁ or r.e. axiomatization, IΣ₁ ⪯ T, and consistency, which stays a hypothesis. | first-order PM, numbering, arithmetic interpreted | converse, adequacy from ✱20 | by choice, after ✱250–✱276, ✱300–✱375. The maintainer's priority: the theorem after Vol III. Not a dependency: nothing in Vol III feeds it. |
| Gödel's second theorem for PM: derivability conditions, then Con unprovable | not started | L: The derivability conditions for PM's provability predicate need induction inside the theory. | Gödel I, ✱90–✱97 | nothing | by dependency |

Prior work:

- **first-order PM** (reuse). Foundation's incompleteness theorems are stated for arithmetic theories, in the language of ordered rings, or abstractly for a theory and a base theory in one language; hence the first-order presentation, and an arithmetic theory of PM (the arithmetic sentences whose translations PM proves) to apply them to. That theory is consistent if PM is, and r.e. if PM's proof relation is decidable; it contains IΣ₁ only if PM proves the translation of every axiom of IΣ₁. A sentence it leaves undecided, PM leaves undecided. Foundation (Lean 4, Apache-2.0): Gödel's first theorem as `incomplete`, for an arithmetic theory T with a Δ₁ axiomatization, R₀ ⪯ T and T Σ₁-sound (*measured*: [Foundation@611d57c Foundation/FirstOrder/Incompleteness/First.lean:19](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/First.lean#L19), [Foundation@611d57c Foundation/FirstOrder/Arithmetic/Basic/Misc.lean:42](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Arithmetic/Basic/Misc.lean#L42), [Foundation@611d57c Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Theory.lean:16-25](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Theory.lean#L16-L25)); Foundation: Gödel–Rosser as `incomplete_GR`, for an arithmetic theory T with a Δ₁ axiomatization, IΣ₁ ⪯ T and T consistent, and `incomplete_GR_of_RE`, the same with T r.e.; the abstract `rosser_first_incompleteness` needs a base theory with diagonalization in T's own language (*measured*: [Foundation@611d57c Foundation/FirstOrder/Incompleteness/RosserProvability.lean:164-172](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/RosserProvability.lean#L164-L172), [Foundation@611d57c Foundation/FirstOrder/Incompleteness/ProvabilityAbstraction/Basic.lean:334-350](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/ProvabilityAbstraction/Basic.lean#L334-L350), [Foundation@611d57c Foundation/FirstOrder/Arithmetic/Schemata.lean:62-68](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Arithmetic/Schemata.lean#L62-L68)); Foundation: Gödel's second theorem as `consistent_unprovable`, for a consistent arithmetic theory with a Δ₁ axiomatization and IΣ₁ ⪯ T, with the derivability conditions proved; no `sorry` under its Incompleteness directory (not built) (*measured*: [Foundation@611d57c Foundation/FirstOrder/Incompleteness/Second.lean:16-19](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/Second.lean#L16-L19), [Foundation@611d57c Foundation/FirstOrder/Incompleteness/StandardProvability.lean:33-71](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/StandardProvability.lean#L33-L71)).
- **numbering** (reuse). Foundation: the coding of formulas and proofs, and the classes Δ₁ and RE of theories (*measured*: [Foundation@611d57c Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Proof/Coding.lean](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Proof/Coding.lean), [Foundation@611d57c Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Theory.lean:16-25](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Arithmetic/Bootstrapping/Syntax/Theory.lean#L16-L25)); Paulson, Gödel's theorems in Isabelle/HOL (hereditarily finite sets) (*documented*).
- **arithmetic interpreted** (ideas). Without the axiom of infinity PM has a finite model, so this route needs infinity. Burgess and Hazen (1998): arithmetic in ramified PM (*documented*); Foundation: Q, R₀ and IΣₙ as arithmetic theories, the targets of the interpretation (*measured*: [Foundation@611d57c Foundation/FirstOrder/Arithmetic/Q/Basic.lean:26](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Arithmetic/Q/Basic.lean#L26), [Foundation@611d57c Foundation/FirstOrder/Arithmetic/Schemata.lean:62-68](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Arithmetic/Schemata.lean#L62-L68)).
- **Gödel I** (reuse, ideas). Nothing for any type theory or for PM. Foundation: `incomplete_GR`, as above (*measured*: [Foundation@611d57c Foundation/FirstOrder/Incompleteness/RosserProvability.lean:164-172](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/RosserProvability.lean#L164-L172)); O'Connor (Coq, MIT): the Gödel–Rosser first theorem; essential incompleteness of arithmetic (*measured*: [goedel@8e02b20 README.md:26](https://github.com/rocq-community/goedel/blob/8e02b2035e6441b9d0bb1ec1062089866fc17e0d/README.md#L26), [goedel@8e02b20 LICENSE](https://github.com/rocq-community/goedel/blob/8e02b2035e6441b9d0bb1ec1062089866fc17e0d/LICENSE)); Popescu and Traytel: abstract, syntax-independent formalization in Isabelle (*documented*).
- **Gödel II** (ideas). A too-weak specification of the provability predicate can give a theorem that only looks like the second theorem, so the predicate's adequacy is stated here as an explicit theorem. Foundation: the second theorem over IΣ₁, with the derivability conditions proved (*measured*: [Foundation@611d57c Foundation/FirstOrder/Incompleteness/Second.lean:16-19](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/Second.lean#L16-L19), [Foundation@611d57c Foundation/FirstOrder/Incompleteness/StandardProvability.lean:33-71](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/StandardProvability.lean#L33-L71)); Paulson; Popescu and Traytel (*documented*); O'Connor's Coq development assumes two of the derivability conditions (HBL2, HBL3) and proves the first (*measured*: [hydra-battles@ed8e604 theories/goedel/goedel2.v:88](https://github.com/rocq-community/hydra-battles/blob/ed8e6048018a61b4fe6d7d6f96daf0d63da2eba8/theories/goedel/goedel2.v#L88), [hydra-battles@ed8e604 theories/goedel/goedel2.v:179-180](https://github.com/rocq-community/hydra-battles/blob/ed8e6048018a61b4fe6d7d6f96daf0d63da2eba8/theories/goedel/goedel2.v#L179-L180)); Coquand (Agda): Gödel I and II for Basic Recursive Arithmetic, `--safe`, no postulates; no LICENSE file, so ideas only (*measured*: [agda-godel-tree@5475628 README.md:17-18](https://github.com/coquand/agda-godel-tree/blob/5475628ea4b648f956dce4baee7d0273ba257730/README.md#L17-L18), [agda-godel-tree@5475628 README.md:161-163](https://github.com/coquand/agda-godel-tree/blob/5475628ea4b648f956dce4baee7d0273ba257730/README.md#L161-L163)); a paper by Coquand reported to describe an earlier attempt whose too-weak specification of the verifier gave a theorem with the appearance of the second theorem; the paper has not been read here (*unverified*: arXiv:2606.01898).

#### Finitist audit

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Assumption provenance: which results use reducibility, infinity, the multiplicative axiom | in progress. Reducibility tags exist for ✱2–✱5, ✱9–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62 and ✱70–✱73 of ✱10's method (RedCheck.lean); ✱9's own method is not yet among them; which of the tagged propositions of ✱12–✱25 and ✱30–✱38 need it, and which have another proof, is in docs/REDUCIBILITY_MAP.md and docs/REDUCIBILITY_MAP_RELATIONS.md; infinity and choice are added as the volumes reach them. | S: Extends RedCheck and AllAxioms, which exist; kept up per chapter. | nothing | nothing | by dependency |
| PRA readings: which results have an arithmetic reading provable in PRA | not started | L: A formal PRA, a translation of PM statements, and a PRA proof or certified reduction for each. | assumption tags, PRA, RCA₀, WKL₀ | Π⁰₂-conservativity, Mathlib: relation-numbers, numbering | by choice, after ✱250–✱276, ✱300–✱375. The maintainer's order: alongside incompleteness, as far as its needs allow. It needs PRA, RCA₀, WKL₀, which are placed after Gödel I. |
| Complete census of assumptions, all three volumes | not started | S: Collected from the per-chapter tags. | assumption tags, ✱100–✱126, ✱150–✱186, ✱200–✱234, ✱250–✱276, ✱300–✱375 | nothing | by dependency |

Prior work:

- **assumption tags** (ideas). set.mm's per-theorem axiom usage lists (*from memory*).
- **PRA readings** (ideas). Tags of rule use do not certify provability in PRA. No PRA object theory in Lean found. Foundation has IΣ₀ and IΣ₁ as arithmetic theories (*measured*: [Foundation@611d57c Foundation/FirstOrder/Arithmetic/Schemata.lean:62-68](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Arithmetic/Schemata.lean#L62-L68)); Tait, 'Finitism' (1981) (*documented*).
- **assumption census** (not yet searched).

#### WKL₀

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| PRA, RCA₀ and WKL₀ as formal systems | not started | M: Their own syntax and proof systems, separate from PM's. | nothing | nothing | by choice, after Gödel I. The maintainer's order: after incompleteness. Nothing in PM's volumes is needed. |
| WKL₀ is Π⁰₂-conservative over PRA | not started | L: A substantial proof (Friedman; Sieg; Simpson), not formalized as far as known. | PRA, RCA₀, WKL₀ | nothing | by dependency |

Prior work:

- **PRA, RCA₀, WKL₀** (ideas). reverse-mathlib (Lean 4, Apache-2.0): ω-model facts and one syntactic result, kept apart (*measured*: [reverse-mathlib@e299be8 README.md:14-18](https://github.com/cameronfreer/reverse-mathlib/blob/e299be8e05881c797571041c66af8e6b46ace507/README.md#L14-L18), [reverse-mathlib@e299be8 LICENSE](https://github.com/cameronfreer/reverse-mathlib/blob/e299be8e05881c797571041c66af8e6b46ace507/LICENSE)); Simpson, Subsystems of Second Order Arithmetic (*from memory*).
- **Π⁰₂-conservativity** (ideas). A first formal proof would be new. Not mechanized anywhere found (*unverified*); Sieg (1985), the syntactic route; Simpson (1988) (*documented*); Simpson credits the result to Friedman's 1977 communication to Harrington (*documented*).

#### Decision procedures

| Task | Status | Size | Needs | Helped by | Order |
|---|---|---|---|---|---|
| Monadic first-order fragment | not started. Prior work searched (below); the build comes with the other decision procedures. The fragment: one type of individuals, one-place predicate variables of that type, quantifiers over individuals only. | M: Known algorithm; the work is producing PM derivations for the restricted fragment. | finite core | ✱9–✱14 | by choice, after PRA, RCA₀, WKL₀. The maintainer's order: built with the other decision procedures, after WKL₀ is started. |
| Presburger arithmetic (addition only) | not started | M: Proof-producing procedures exist elsewhere; the target is PM's interpreted addition. | ✱100–✱126 | arithmetic interpreted | by choice, after PRA, RCA₀, WKL₀. Same reason as the monadic procedure. |
| Tarski: real closed fields | not started | L: Real quantifier elimination is hard to make proof-producing. | ✱300–✱375 | nothing | by choice, after PRA, RCA₀, WKL₀. Same reason as the monadic procedure. |

Prior work:

- **monadic** (ideas, check against). What is new here: validity over arbitrary domains, PM's convention on the empty domain, and producing PM derivations. Coq library of undecidability proofs (MPL-2.0): decides finite satisfiability for monadic signatures (*measured*: [coq-library-undecidability@c7257b7 theories/FOL/TRAKHTENBROT/Sig1.v:145](https://github.com/uds-psl/coq-library-undecidability/blob/c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c/theories/FOL/TRAKHTENBROT/Sig1.v#L145), [coq-library-undecidability@c7257b7 theories/FOL/TRAKHTENBROT/red_dec.v:179](https://github.com/uds-psl/coq-library-undecidability/blob/c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c/theories/FOL/TRAKHTENBROT/red_dec.v#L179)); Orlandelli and Tesi (2024): a syntactic decision procedure; models of size at most 2^k (*documented*); Löwenheim (1915); Behmann (1922) (*from memory*).
- **Presburger** (ideas). Nipkow, linear quantifier elimination (Isabelle, BSD) (*documented*); Théry (Coq, LGPL-2.1) (*measured*: [presburger@2b2636f description](https://github.com/rocq-archive/presburger/blob/2b2636f989a93c6f374401f797319c3bad4596e9/description), [presburger@2b2636f LICENSE](https://github.com/rocq-archive/presburger/blob/2b2636f989a93c6f374401f797319c3bad4596e9/LICENSE)); Lean's `omega` is not a decision procedure (no dark and grey shadows), so not relied on for metatheory (*measured*: [lean4@157bd5b src/Lean/Elab/Tactic/Omega.lean:16](https://github.com/leanprover/lean4/blob/157bd5b80cfc0c5e8b8fa4936a044fc5acb42e08/src/Lean/Elab/Tactic/Omega.lean#L16), [lean4@157bd5b src/Lean/Elab/Tactic/Omega.lean:93](https://github.com/leanprover/lean4/blob/157bd5b80cfc0c5e8b8fa4936a044fc5acb42e08/src/Lean/Elab/Tactic/Omega.lean#L93)).
- **Tarski** (ideas, reuse). Cohen and Mahboubi (Coq, CeCILL-B) (*measured*: [real-closed@05e77d8 theories/qe_rcf.v:983](https://github.com/math-comp/real-closed/blob/05e77d874e7432b8908bade7a60e45cd59670a13/theories/qe_rcf.v#L983)); Rocq CAD, `cylindrical_decomposition` (LGPL-3.0) (*measured*: [cad@52e6b88 theories/cylinder.v:2202](https://github.com/math-comp/cad/blob/52e6b88b8801b79d2a906332b7c42960dcf27b8f/theories/cylinder.v#L2202)); Sturm–Tarski theorems in Lean (Apache-2.0; no quantifier elimination) (*measured*: [real_closed_field@b34b84f RealClosedField/SturmTarski/Theorem.lean:15-135](https://github.com/artie2000/real_closed_field/blob/b34b84f0bbf8cb4942961490ba3d6f90d74cb4af/RealClosedField/SturmTarski/Theorem.lean#L15-L135)); McLaughlin and Harrison (HOL Light, proof-producing) (*documented*).

### Tracked elsewhere

**Checking underneath.** The plan for checking this repository's derivations underneath Lean: independent Lean kernels, Metamath and Rocq checkers, ZFC, and Lean's own kernel verified for the fragment the project uses. It is planned and tracked on the board of [proof-checking-across-foundations](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#checking-work-for-the-principia-formalization), with its milestones [Lean's kernel fragment verified](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#leans-kernel-fragment-verified) and [The derivations' fragment of Lean grounded in ZF](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#the-derivations-fragment-of-lean-grounded-in-zf). Its 23 tasks, with the prior work found for each, are kept in [data/roadmap.json](../data/roadmap.json) (`tracked_elsewhere`) as they stood when they moved, on 2026-11-29; they are not updated here. This repository holds a Metamath export of the derivations of ✱1–✱5 (metamath/pm.mm, with metamath/pm-unfolded.mm; docs/PM_MM.md), built directly from the Lean proof terms, not from a finite core (the rows below that build pm.mm from a finite core are the plan as it stood when the work moved), and checked in CI by three Metamath verifiers at pinned commits; checking it with six verifiers is tracked on the other board. In the same way, and under design choices not yet decided, it holds one of ✱9–✱13·101 with the axiom of reducibility (metamath/pm-ramified.mm; docs/PM_RAMIFIED.md), checked by the same three: a fragment at fixed types, which tells predicative functions from all others and has no other orders. A second file is the same without that axiom and with comprehension at the lowest order (metamath/pm-ramified-compr.mm).

Done, and documented in this repository:

- (a) Census of the kernel features the project exercises: [docs/KERNEL_CENSUS.md](KERNEL_CENSUS.md)
- (c) A restricted checker for that fragment, first step: existing verified checkers (con-leche) re-check the build: [docs/VERIFICATION.md#external-checkers](VERIFICATION.md#external-checkers)

Their status, as kept when they moved: 2 done, 21 not started.

| Task | Status when it moved (2026-11-29) | Tracked at |
|---|---|---|
| Independent Lean kernels re-check the build in CI, one checker per code family | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| A small, readable independent checker written for this project (a Metamath verifier in a few hundred lines), chosen for clarity over speed | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| pm.mm for ✱1–✱5, from the finite propositional core, checked by several Metamath verifiers | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| pm.mm for ✱9–✱14, from the finite first-order core: binding, substitution, distinct-variable conditions | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| pm.mm from ✱20 on, chapter by chapter | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| Rocq re-check: our own small checker for our certificate format, proved sound in Rocq | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| set.mm: replay ✱1–✱5 inside ZFC | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| A model of PM's types in ZFC: each primitive proposition and rule proved true once | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| Every exported derivation transferred through the model | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| (a) Census of the kernel features the project exercises | done | [Lean's kernel fragment verified](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#leans-kernel-fragment-verified) |
| (b) Lean in Lean: Lean4Lean re-checks the build | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| (b1) An instrumented independent checker that counts what a static census cannot (proof irrelevance, eta, unit-like types, K versus iota, literal to constructor) | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| (c) A restricted checker for that fragment, first step: existing verified checkers (con-leche) re-check the build | done | [Lean's kernel fragment verified](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#leans-kernel-fragment-verified) |
| (d) What the existing checker's correctness theorem covers: con-leche's specification and theorem audited | not started | [Lean's kernel fragment verified](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#leans-kernel-fragment-verified) |
| (e) The fragment the derivations use is consistent relative to plain ZF: a model of it in ZF | not started | [The derivations' fragment of Lean grounded in ZF](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#the-derivations-fragment-of-lean-grounded-in-zf) |
| (f) Our restricted checker for that fragment: one checker, shared by every base below | not started | [The derivations' fragment of Lean grounded in ZF](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#the-derivations-fragment-of-lean-grounded-in-zf) |
| (f1) Its soundness against plain ZF, proved in Lean | not started | [The derivations' fragment of Lean grounded in ZF](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#the-derivations-fragment-of-lean-grounded-in-zf) |
| (f2) The same soundness proved in Metamath's set.mm | not started | [The derivations' fragment of Lean grounded in ZF](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#the-derivations-fragment-of-lean-grounded-in-zf) |
| (f3) The same soundness against PM's own ramified theory, with reducibility | not started | [The derivations' fragment of Lean grounded in ZF](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#the-derivations-fragment-of-lean-grounded-in-zf) |
| (f4) The same soundness against PM's own ramified theory, without reducibility | not started | [The derivations' fragment of Lean grounded in ZF](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#the-derivations-fragment-of-lean-grounded-in-zf) |
| (g) Per-proof translation of the derivations from Lean to set.mm | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| Lean proves Con(ZFC): existing mechanizations cited and re-checked | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
| ZFC with inaccessibles proves Con(Lean's type theory): existing mechanizations cited and re-checked | not started | [other checking work](https://github.com/willmcginnis/proof-checking-across-foundations/blob/main/docs/progress.md#other-checking-work) |
<!-- generated:plan:end -->

## What runs now, what waits, and why

### Now, in parallel

Every task under way, and every task whose gates are all done and that is not held back by choice: <!-- deps: none -->

<!-- generated:now:start -->
- **PM itself.** Under way: ✱9–✱14; classes of classes; ✱60–✱74; order-seeing model; ✱9 claims; metatheorems ✱1–✱11; reducibility claims; hierarchy claims; descriptions claims; class claims; non-theorems; whole-work claims; Appendix B. Can start: both foundations; Vol II list; edition differences; ✱8 and Appendix A.
- **Comparing across.** Under way: other formalizations; Vol I–II text; Vol III text; dots check; platform export. Can start: set.mm comparison.
- **Results about PM.** Under way: finite core; C complete; assumption tags. Can start: adequacy ✱1–✱5.
<!-- generated:now:end -->

Prior work is searched for task by task; the tasks not yet searched are marked in the lists above.

The groundwork that several tasks share starts now: a finite syntax for PM's formulas and proofs, and
adequacy in stages (✱1–✱5, then ✱9–✱14, then classes and beyond). The second stage builds a finite
first-order core, with derivations as data, and proves the easy direction: every derivation in the core
gives a theorem of the present embedding. The present derivations cannot be numbered as they are, because
`QThm.gen` takes one premise for every variable, so a `QThm` derivation can have infinitely branching nodes;
the Lean terms that prove ✱9–✱13·101 are finite and are exported ([PM_RAMIFIED.md](PM_RAMIFIED.md)), under
design choices not yet decided. In the plan as it stood, pm.mm beyond ✱5, the Rocq re-check, the model of
PM's types in ZFC and the incompleteness work are all built on the core. <!-- deps: gates adq-2 > mm-2 rocq sm-2 g-fo g1 g2 -->

With one maintainer, the limit is not how many tasks could start but how many decisions and reviews one
person can make. So one principal task on PM's text and one bounded support task are in review at a time;
searches, mappings and isolated proofs are prepared alongside; changes to shared interfaces are made one at
a time; long builds run against pinned commits; and coherent changes are released together. Decisions are
batched, and where an open choice is cheap to build both ways, both are built and both must pass
([PRINCIPLES.md](PRINCIPLES.md) §3), as the project already does for the readings of "predicative".

### Waits for a dependency

These are the main gates; the dependency view below shows the gates between tasks still tracked here. <!-- deps: none --> The gates that
involve the work tracked elsewhere (pm.mm, the exports, the Rocq re-check, the model in ZFC, Lean's kernel)
are those of the plan as it stood when that work moved; they are now planned on its board
([Tracked elsewhere](#tracked-elsewhere)). <!-- deps: none --> Every sentence
on this page that says one task needs, gates or waits for another, or is helped by it, ends with an HTML
comment naming those dependencies as task ids: `deps: gates A > B C` (B and C need A, directly or through
other tasks), `deps: helps A > B` (A is among B's soft dependencies, not a hard one), `deps: not A > B` (A
is not a hard dependency of B), or `deps: none` (the sentence's words name no dependency between tasks).
<!-- deps: none --> `scripts/roadmap_chart.py` and `tests/test_roadmap.py` check each comment against the
data, and check that gate wording carries only gates and soft wording only helps. <!-- deps: none -->

- **The volumes, chapter by chapter.** ✱20–✱24 → ✱25 → ✱30–✱38 → ✱40–✱56 (which also needs apparent
  classes of classes) → ✱60–✱74 → ✱80–✱88 → ✱90–✱97 → Vol II's Parts III–V → Vol III, which also needs
  its proofread transcription.
  <!-- deps: gates v1-20-24 > v1-25 v1-30-38; v1-25 > v1-30-38; v1-30-38 > v1-40-56; v1-coc > v1-40-56; v1-40-56 > v1-60-74; v1-60-74 > v1-80-88 v1-90-97; v1-80-88 > v1-90-97 v2-100-126; v1-90-97 > v2-100-126 v2-150-186 v2-200-234; v2-150-186 > v3-250-276; v2-200-234 > v3-250-276 v3-300-375; tx-3 > v3-250-276 v3-300-375 -->
  Dependencies are on the chapters actually cited, not on whole volumes.
- **PM's claims.** The claims about ✱9's method need Rep; those about reducibility and orders need the
  model that sees orders; those about classes and relations need ✱22–✱25 and apparent classes of classes,
  and E7 concerns the class analogues of ✱4·78 and ✱4·79 in ✱22, which PM calls false on page 127. <!-- deps: gates v1-rep > cl-9; v1-ord > cl-red; v1-20-24 > cl-D cl-E; v1-25 > cl-D; v1-coc > cl-D -->
  The claims about the whole work wait for the complete assumption census, and with it every volume.
  <!-- deps: gates fa-3 > cl-all; v3-250-276 v3-300-375 > cl-all -->
- **✱9's own method.** Checking every theorem under both foundations needs the task Rep, which is
  proved under A, C, L and B, given a variable of every type (`rep_all`).
  <!-- deps: gates v1-rep > v1-both --> The proof of Rep uses neither the one-variable proofs under A, C
  and L nor the completeness of the working reading C. <!-- deps: none -->
- **The finite core.** pm.mm for ✱1–✱5 needs the first stage of adequacy, and so does the second stage.
  <!-- deps: gates adq-1 > mm-1 adq-2 --> In the plan as it stood, the second stage (the finite
  first-order core) gates pm.mm beyond ✱5, the Rocq re-check, the model of PM's types in ZFC, the first-order
  presentation of PM and with it both incompleteness theorems, and the monadic decision procedure; pm.mm from ✱20 on needs the third stage.
  <!-- deps: gates adq-2 > mm-2 mm-3 rocq sm-2 g-fo g1 g2 d-monadic; adq-3 > mm-3 --> The core helps ✱8's
  comparison with ✱9 but does not gate it (see the 1925 edition below).
  <!-- deps: helps adq-2 > e2-8a; not adq-2 > e2-8a -->
- **The exports.** The set.mm replay needs pm.mm for ✱1–✱5; transferring every derivation through the ZFC
  model needs both the model and the quantified export.
  <!-- deps: gates mm-1 > sm-1; sm-2 > sm-3; mm-2 > sm-3 -->
- **Incompleteness.** The first theorem needs the first-order presentation, the numbering, and arithmetic
  interpreted inside the chosen PM theory: Robinson's Q, and IΣ₁ for the Gödel–Rosser theorem of the library
  the plan reuses, which needs Vol II's cardinal arithmetic (✱100–✱126) and the induction of ✱90–✱97 on
  which it rests. <!-- deps: gates g-fo > g-num g1; g-num > g1; g-arith > g1; v2-100-126 > g-arith; v1-90-97 > g-arith -->
  Nothing in Vol III feeds it. <!-- deps: not v3-250-276 v3-300-375 > g1 --> The second theorem needs the
  first, and induction inside the theory (✱90–✱97). <!-- deps: gates g1 > g2; v1-90-97 > g2 -->
- **Decision procedures that produce PM derivations.** The monadic procedure needs the finite core;
  Presburger needs PM's addition (✱100–✱126); Tarski needs PM's real numbers (✱300–✱375).
  <!-- deps: gates adq-2 > d-monadic; v2-100-126 > d-presburger; v3-300-375 > d-tarski --> Studying the
  algorithms needs none of these. <!-- deps: none -->
- **The 1925 edition.** ✱8 and Appendix A need ✱9 beside ✱10, and are helped by the finite core; Appendix
  B needs Vol I's induction (✱90–✱97); Appendix C needs the truth-function results of ✱9–✱14.
  <!-- deps: gates v1-9eq > e2-8a; v1-90-97 > e2-b; v1-9-14 > e2-c; helps adq-2 > e2-8a -->
- **Lean's kernel.** The re-check by an existing verified checker needed the census; the audit of its
  theorem needs both. <!-- deps: gates lk-census > lk-restricted lk-proof; lk-restricted > lk-proof -->
  Our own restricted checker and the model of the fragment in ZF need the census; the checker's soundness
  proofs need the checker, and those against ZF also the model.
  <!-- deps: gates lk-census > lk-checker lk-consistency; lk-checker > lk-zf-lean lk-zf-setmm lk-ram-red lk-ram-nored; lk-consistency > lk-zf-lean lk-zf-setmm -->
- **Comparisons with Mathlib**, from ✱100 on, need the chapters they compare; the **complete assumption
  census** needs all three volumes; the **PRA readings** need a formal PRA.
  <!-- deps: gates v2-100-126 > x-ml-1; v2-150-186 > x-ml-2; v3-250-276 > x-ml-3; v3-300-375 > x-ml-3 fa-3; v2-200-234 > fa-3; w-1 > fa-2 -->
### Waits by choice

The maintainer's order of priorities: the three volumes first, with PM's claims checked in each; then
incompleteness, with the assumption census alongside; then WKL₀, the PRA readings and the decision procedures. Where that places
a task later than its dependencies require, the task is marked *by choice*: <!-- deps: none -->

<!-- generated:choice:start -->
| Task | Placed after | Why |
|---|---|---|
| Full second-edition pass | ✱250–✱276, ✱300–✱375 | After Vol III, as a second pass over a finished first edition. |
| Gödel's first theorem for PM, in the Gödel–Rosser form | ✱250–✱276, ✱300–✱375 | The maintainer's priority: the theorem after Vol III. Not a dependency: nothing in Vol III feeds it. |
| PRA readings: which results have an arithmetic reading provable in PRA | ✱250–✱276, ✱300–✱375 | The maintainer's order: alongside incompleteness, as far as its needs allow. It needs PRA, RCA₀, WKL₀, which are placed after Gödel I. |
| PRA, RCA₀ and WKL₀ as formal systems | Gödel I | The maintainer's order: after incompleteness. Nothing in PM's volumes is needed. |
| Monadic first-order fragment | PRA, RCA₀, WKL₀ | The maintainer's order: built with the other decision procedures, after WKL₀ is started. |
| Presburger arithmetic (addition only) | PRA, RCA₀, WKL₀ | Same reason as the monadic procedure. |
| Tarski: real closed fields | PRA, RCA₀, WKL₀ | Same reason as the monadic procedure. |
<!-- generated:choice:end -->

Nothing else is held back: any task whose dependencies are met and that is not listed here can start.

### What would change the order

Some findings would bring foundational work forward before more dependent proofs pile up: adequacy
failing for some part of the embedding, or its converse direction turning out to need more than a
restricted form of `QThm`; the completeness of ✱9's reading C staying open; a claim of PM turning out false;
class or relation interfaces that do not fit the later volumes; churn in the checkers or the toolchain. <!-- deps: none --> A
claim that fails is a valid result of the audit, not a reason to stop.

## Dependency view

Every task in its group's column, at the level of its longest chain of hard dependencies (level 0 needs
nothing else). <!-- deps: none --> A solid arrow points from a task to one that needs it; a dashed arrow, to one placed after
it by choice. <!-- deps: none --> The image is large; open it on its own to read it at full size.

<!-- generated:depschart:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="roadmap/deps-dark.svg">
  <img alt="Dependency view: every task, the hard dependencies between them, and the placements by choice" src="roadmap/deps-light.svg">
</picture>
<!-- generated:depschart:end -->

## Incompleteness, consistency and related statements

Each statement below is given with its hypotheses. Where the plan has a task to check one in Lean, it says
so.

**Gödel's first theorem for PM (Gödel–Rosser form).** Let T_H be a specified, effectively axiomatized
theory: the chosen PM calculus, with finite formulas, finite derivations and a decidable proof relation,
together with explicit hypotheses H. If T_H interprets Robinson arithmetic Q and T_H is consistent, then
some sentence is neither provable nor refutable in T_H. For PM's own cardinal numbers, Q's axiom that
successor is injective holds only given the axiom of infinity, so H includes it, as PM's ✱120·03 states it
as a hypothesis. Gödel's original argument draws the same conclusion from the stronger hypothesis of
ω-consistency; a reproduction of that argument states that hypothesis. Gödel's 1931 system P was a
PM-style typed logic with Peano's axioms for the natural numbers, not this repository's encoding. The plan
presents T_H as a many-sorted first-order theory, the finite core, so that an existing library's proofs of
the theorem can be reused; that library stays in a separate package.

The library's theorem has narrower hypotheses than the statement above. In the Foundation library, at
commit [`611d57c`](https://github.com/FormalizedFormalLogic/Foundation/blob/611d57ccebaaac64d77e8a6128a6e1413c40a6e3/Foundation/FirstOrder/Incompleteness/RosserProvability.lean#L164-L172),
`incomplete_GR` proves that T is incomplete for an arithmetic theory T (a theory in the language of ordered
rings) with a Δ₁ axiomatization, IΣ₁ ⪯ T and T consistent, and `incomplete_GR_of_RE` the same for an r.e.
axiomatization. Its abstract form, `rosser_first_incompleteness`, needs a base theory with diagonalization
in T's own language. <!-- deps: none --> So the route must supply three things: an arithmetic theory of T_H (the arithmetic
sentences whose translations T_H proves), whose incompleteness then carries back to T_H; that this theory is
r.e., from the numbering; and that it contains IΣ₁, which needs T_H to prove the translation of every
axiom of IΣ₁, including induction for Σ₁ formulas, and not only Q. <!-- deps: gates g-arith g-num > g1 -->
The plan's default is to interpret IΣ₁, which needs PM's induction (✱90–✱97) and its inductive cardinals
(✱100–✱126), so that the theorem applies as stated; the alternative, a Gödel–Rosser proof from Q written
here, is extra work the library does not provide. <!-- deps: gates v1-90-97 v2-100-126 > g-arith -->
Consistency stays a hypothesis either way.

What does not suffice: interpreting PM's formulas in Lean's natural numbers from outside, or adding Peano's
axioms to PM, shows nothing about PM without them; the interpretation's obligations must be proved inside
T_H. The present Lean embedding is not itself an effective presentation (its quantifier constructors take
Lean functions, and its generalization rule has one premise for every variable), which is why adequacy and
the numbering come first. An export that preserves provability does not carry unprovability back to the
embedding, which may prove more.

The theorem is conditional on the consistency of T_H. The finite model in this repository shows the
encoding consistent at the model's variables; it does not establish the consistency of a theory that
includes the axiom of infinity.

**Gödel's second theorem.** Consistency cannot be vouched for from inside: by Gödel's second incompleteness
theorem, a consistent, recursively axiomatized theory that interprets enough arithmetic does not prove its
own consistency. In more detail: if a theory T is consistent and effectively axiomatized, and its standard
provability predicate satisfies the Hilbert–Bernays–Löb derivability conditions (as it does when T
contains, or suitably interprets, enough arithmetic; IΣ₁ suffices), then T does not prove its own
consistency statement Con(T). For PM, the derivability conditions must be proved for T_H's provability
predicate under its interpretation of arithmetic, which needs induction inside T_H; that is why it is a
separate, later task. <!-- deps: gates v1-90-97 g1 > g2 --> A consistency proof has to be given in another theory, whose own consistency is then
assumed; those links are documented, not finished. Checking, by contrast, can be repeated side by side by
independent tools, which is where this project spends its effort.

**Checking both ways, and consistency both ways.** Two different things are meant by "checking both
ways", and Gödel separates them:

- **Proofs, both ways: possible.** The same theorem checked in two systems, with proofs translated in each
  direction (Lean ⟷ Metamath, Metamath's set.mm being ZFC). Each direction catches errors the other might
  miss.
- **Consistency, both ways: impossible.** Take two consistent, recursively axiomatized systems that each
  contain enough arithmetic (Peano arithmetic is more than enough). If each proved the other consistent,
  each would prove its own consistency, which the second incompleteness theorem rules out. So between such
  systems a consistency proof can go only one way: Lean proves ZFC consistent (it can build a model of
  ZFC), and in the other direction ZFC with added inaccessible cardinals suffices to prove Lean consistent
  (Carneiro, 2019, builds a model of Lean's type theory there, with inaccessibles for its universes). That
  assumption is sufficient; it is not shown to be necessary.

In more detail: let S and T be effectively axiomatized theories, with T consistent and containing enough
arithmetic for the second theorem and for formalized Σ₁-completeness (IΣ₁ suffices), and S interpreting Q.
If S proves Con(T), then T does not prove Con(S). (T proves the true Σ₁ sentence "S proves Con(T)", and
proves that if T were inconsistent, S would prove that too; so from Con(S), T would derive Con(T).)

**Lean and ZFC.** Lean's type theory, with its standard axioms and universes, can construct a model of ZFC;
with a formal syntax of ZFC and a soundness theorem, this becomes a Lean proof of Con(ZFC). In the other
direction, ZFC together with countably many inaccessible cardinals suffices to build a model of Lean's type
theory, and so to prove it consistent (Carneiro, 2019, for the type theory specified there). That
assumption is sufficient; it is not shown to be necessary. By the previous paragraph, once Lean proves
Con(ZFC), ZFC itself, if consistent, does not prove the consistency of Lean's type theory. Both links are
relative consistency results; neither shows any of these systems consistent outright. Mechanized proofs of
both directions exist (their prior-work entries are kept with the tasks that moved, in
[data/roadmap.json](../data/roadmap.json), `tracked_elsewhere`), so those tasks, as planned when they moved,
cite them, re-check them on a pinned toolchain, and state exactly what each proves: in which system, from
which hypotheses, for which type theory, and how many universe levels.

A model of Lean's type theory is a model of a calculus; it does not verify the program that checks proofs.
That is the separate work on Lean's kernel, which in turn does not need a ZFC model. <!-- deps: not lz-2 > lk-census lk-restricted lk-proof -->

**Lean's kernel.** The plan is to re-check the whole build with external checkers of Lean's kernel (see
the Lean Kernel Arena), one per code family: separately written ones such as nanoda (Rust) or Tenet
(.NET), con-leche, which has a machine-checked theorem that every environment it accepts has a set model,
and Lean4Lean (Lean), whose own documentation says it follows the C++ kernel closely and is not really an
independent implementation, so it guards less against bugs the two share. Two of them run now:
con-leche (`--verified`) and nanoda re-check an export of the library and the pinned
statements, Lean's core library included, in `tests/run_all.sh` and in `scripts/release_check.sh`
([VERIFICATION.md](VERIFICATION.md#external-checkers)). CI runs `tests/run_all.sh` on every push with
`SKIP_EXTERNAL=1`, which leaves these two checkers out; they are run by hand, with either script or on their
own. Releases 1.0.0 to 4.0.0 were pushed without a passing run of `scripts/release_check.sh`; from 5.0.0 on, a
release is pushed only after that script has passed on the commit pushed. A checker of another family is still
to be added. The plan verifies the kernel in four stages: (a) a census of the kernel features this project
exercises (done: [KERNEL_CENSUS.md](KERNEL_CENSUS.md)); (b) Lean4Lean run on the build; (c) a re-check by an
existing verified checker (done: con-leche, above); (d) an audit of that checker's theorem and of what it does
not cover. Stage (c) needed only the census, and stage (d) needs stage (c).
<!-- deps: gates lk-census > lk-restricted lk-proof; lk-restricted > lk-proof -->

Two things can be re-checked, and they differ. The PM theorems (✱2–✱5, ✱9–✱25, ✱30–✱38, ✱40–✱43 and ✱50–✱56, ✱9 by its
own method, and the completeness theorem for ✱1–✱5) use none of Lean's axioms. The whole build does: 40 declarations use
`propext`, and some also `Quot.sound` or `Classical.choice`. They are compiler-generated `injEq` lemmas and
a `Repr` instance, propositional metatheorems such as `PM.sound`, and the classical collapse model
([VERIFICATION.md](VERIFICATION.md), "Lean's axioms"). So a restricted export of the PM derivations,
with the declarations they depend on, needs a checker only for an axiom-free fragment, while the whole build
needs one that accepts the three standard axioms, as con-leche does. <!-- deps: none --> The census is taken for both. In stage
(c) con-leche accepted the export of `PM` and `Checks.PinnedStatements` at commit `8dbf6e2`, which holds that
commit's PM derivations and the declarations they use. con-leche and nanoda (at `7aa17cf`) also accepted that
export at release 3.0.0 (`11fd166`; [VERIFICATION.md](VERIFICATION.md#external-checkers)).
Mathlib is not used, and is not part of either.

**The fragment, grounded in ZF.** Proving all of Lean correct, the aim of the full Lean4Lean project, is
not a goal of this roadmap. The aim is narrower: the soundness of the fragment the derivations use,
grounded in plain ZF (ZFC if ZF does not suffice) together with Lean itself. Measured on `8dbf6e2` by
`scripts/kernel_census/type_as_term.lean`, over the kernel census's 1,289 derivation theorems and their
closure of 2,727 constants, with every universe parameter set to zero (a syntactic measurement, not a
bound on every instantiation): the closure uses no axioms; the universe levels that occur are at most 2.
Among the repository's own declarations in the closure, a statement binds a type below its leading
parameters only in `PM.Style` and `PM.Style.AdmitsPredApp`, and a value binds one only in Style's
definitions, `PM.OrderCheck`, three theorems about styles and the trap, and the generated `.below` and
`noConfusion` of the syntaxes; elsewhere a type appears as a term only as a leading parameter (the
schematic `V`, or a recursor's motive such as `PM.Ty.rec`'s). Lean's library constants in the closure,
which the script does not list, bind types too: for example `HEq.rec`, `cast`, `eq_of_heq`, `Eq.mp`,
`Eq.mpr`, `List.below`, `List.noConfusion`, `Nat.below` and `Prod.noConfusion`. Measured again, by the same
script and with the same qualifications, on the code that makes `Style` take V as a parameter (ruling 74):
no repository statement in the closure binds a type below its leading parameters, no inductive type in
the closure has a constructor field that holds a type, and a repository value binds one only in the
generated `.below` of the syntaxes and `PM.F9.PF.noConfusion`. In release 14.2.0 the same script, over
4,819 derivation theorems and a closure of 8,872 constants, finds more. The
repository statements that bind a type are those of `PM.Signif.replace_word` and `PM.Signif.Stands.form`
(PM/Types/IndexArithmetic.lean), of one auxiliary that Lean generates for the second, and of two that it generates for
`PM.F9.mem_map_inv` (PM/Found9/Expr.lean). The values that bind one are the generated `.below` of the syntaxes, of the
finite expressions, of the kinds of argument (`PM.Arg.below`), of the types and formulas with classes (`PM.CTy.below`,
`PM.CQF.below`), of the formulas of PM/WithoutRed/Presupposed.lean (`PM.WithoutRed.Frm.below`,
`PM.WithoutRed.Place.below`), of the places of PM/WithoutRed/Induction/Formulas.lean (`PM.WithoutRed.Plc.below`), of the formulas and proofs of PM/Types/Finite.lean (`PM.QExpr.below`, `PM.QProof.below`)
and of the signs, formulas and readings of PM/Types/Significance.lean (`PM.Signif.Sign.below`, `PM.Signif.Form.below`,
`PM.Signif.Reads.below`, `PM.Signif.PReads.below`), `PM.Signif.Everywhere`, `PM.Signif.Stands` with four theorems of
PM/Types/IndexArithmetic.lean (`PM.Signif.true_of_replace` among them) and two auxiliaries of theirs,
`PM.F9.PF.noConfusion`, `PM.F9.PExpr.Valid`, `PM.F9.mem_map_inv` and one of its auxiliaries, and 25 theorems of
PM/WithoutRed/, `PM.WithoutRed.spared_20_3` among them. The levels are still at most 2.
Besides, `PM.Arg.Sym` (PM/Star38.lean) gives a Lean type for each kind of argument by recursion on the kind, which the
model of task (e) has to cover. (An earlier measurement took only the 1,240 such theorems of the derivation
modules, and found `PM.Style` and the generated `.below`.) This suggests that a short chain of universes
may suffice for a model, not the ω-chain of the general models. But plain ZF does not prove that even one
uncountable Grothendieck universe exists, so ZF does not hand us that chain: building a model of the
fragment in ZF, which shows the fragment consistent relative to ZF, is the research task (e). One
restricted checker for the fragment, task (f), is shared by every
base: its soundness is proved against ZF in Lean (f1) and in Metamath's set.mm (f2), and against PM's own
ramified theory, with reducibility (f3) and without it (f4). The proofs against ZF need both the checker
and the model, those against PM's theory the checker.
<!-- deps: gates lk-checker > lk-zf-lean lk-zf-setmm lk-ram-red lk-ram-nored; lk-consistency > lk-zf-lean lk-zf-setmm -->
A translation of each derivation's proof from Lean to set.mm, task (g), comes after (f1) and (f2) by
choice, not by need. <!-- deps: not lk-zf-lean lk-zf-setmm > lk-translate --> These tasks are kept here as
they stood when the work moved to another repository's board ([Tracked elsewhere](#tracked-elsewhere)),
which plans and tracks it now; the order of these steps there, and which base comes first, is on that
board.

**WKL₀ and PRA.** RCA₀ is the usual base system of reverse mathematics; WKL₀ adds weak König's lemma.
WKL₀ is Π⁰₂-conservative over primitive recursive arithmetic (PRA): every Π⁰₂ sentence of arithmetic that
WKL₀ proves, PRA proves. The result is for Π⁰₂ sentences, not for all sentences.

**The finitist audit.** A tag that records which rules a proof uses shows that this proof uses them; it
shows neither that the assumption is necessary nor that the result is provable in PRA. A PRA claim needs
an arithmetic reading of the statement and a PRA proof or a certified reduction. <!-- deps: none -->

**Reducibility, infinity and choice.** PM prints the axioms of reducibility, ✱12·1 and ✱12·11, as
primitive propositions. The axiom of infinity (✱120·03) and the multiplicative axiom (✱88) are not
assumed; PM carries them as hypotheses where they are used, and so does this project. The repository also
makes reducibility an explicit, selectable rule, so that the tags can show which results use it.

**The 1925 edition.** Its new Introduction explores doing without the axiom of reducibility, and Russell discusses
there what is then lost. Appendix B argues for induction without reducibility; steps of its proof (✱89·12, ✱89·16)
are disputed, and the argument is reported to fail as stated. The task is to locate the step that fails and prove a
narrower replacement, not to promise a reconstruction of the whole. So far, line (3) of the proof of ✱89·16, which
by the account of Linsky (2011, p. 152) Gödel called false in 1944, is shown not to be a theorem of the systems
with the types of the first edition, with reducibility or without it. For relations between individuals, ✱89·29 and ✱89·33 for any m above 0, and ✱89·34 for λ of any
higher order, are shown not to be theorems of two systems that have the types of the first edition and, in place of
reducibility, what [MATHEMATICAL_INDUCTION.md](MATHEMATICAL_INDUCTION.md) says is granted. In three systems of ours with a
grammar that by Linsky's account others find in Appendix B, the larger has induction, in the smaller no order is enough, and
the third has induction granted ([APPENDIX_B_INDUCTION.md](APPENDIX_B_INDUCTION.md)).

**Decision procedures.** Each produces ordinary PM derivations that the kernel checks, which requires PM
derivations of the fragment's axioms and inference steps. <!-- deps: none --> The monadic fragment is defined as a restricted
first-order fragment: variables range over one type of individuals, predicate letters are one-place
predicates of that type, and there is no quantification over functions; "one-place functions" alone would
not delimit it, since PM's language is higher-order. Presburger arithmetic is the first-order theory of
the natural numbers with addition only. Tarski's procedure decides the first-order theory of real closed
fields; it does not decide statements of real analysis in general. Propositional logic already has a
decision procedure in effect: a truth-table test plus the completeness theorem for ✱1–✱5 turns every
tautology into a derivation.

**Mathlib.** The bridges to Mathlib are semantic agreements (PM's notions, read in a model, agree with
Mathlib's), not results about PM's proof system, and they are labelled so. They live in a separate package
that depends on Mathlib; the core depends on nothing. <!-- deps: none -->

## What is established

From [PROGRESS.md](PROGRESS.md), [PM_CLAIMS.md](PM_CLAIMS.md), [STAR9_FOUNDATION.md](STAR9_FOUNDATION.md)
and [VERIFICATION.md](VERIFICATION.md):

<!-- generated:established:start -->
- ✱1–✱5: 188 of 188 numbered assertions derived from ✱1·1–✱1·6, and ✱1–✱5 complete for two-valued truth tables.
- Vol I: 2,214 of 3,235 numbered assertions proved (✱1–✱5 from ✱1·1–✱1·6; from ✱9 on, from the primitive propositions of ✱10's method and ✱12·1, ✱12·11), as counted in docs/PROGRESS.md at commit `0de6ef5`. Vols II and III are not started.
- ✱9 by its own method (PM/Found9): 28 of 28 numbered ✱9 propositions proved in the working reading, the definitions as printed with Russell's ✱8·13 of the second edition carried over to ✱9; under the definitions as printed alone ✱9·31 is derived by another route than PM's, without an exchange rule (docs/STAR9_READINGS.md). Every ✱9 theorem is a ✱10 theorem given a variable of every type; the converse is proved given that assumption too, under every reading, where ✱1·2–✱1·6 hold for every ✱9 proposition given it.
- Every expression that `ClsExpr` or `RelExpr` generates, of a class of terms or of a relation between terms, is extensional (pp. 200, 213). The general result at higher types remains open.
- No PM derivation depends on any Lean axiom; consistency is shown in a finite model, at the model's variables.
- scripts/release_check.sh runs every standing check (tests/run_all.sh), the external checkers, the full statement mutation and the 14 Mathlib counterparts compiled against the pinned Mathlib. It is run by hand, and from release 5.0.0 on a release is pushed only after it has passed on the commit pushed; docs/VERIFICATION.md ('The long checks') says which releases were pushed without a passing run, and the page names the code on which its recorded results of the external checkers and of the full statement mutation were obtained.
- PM's claims, with their status, are in PM_CLAIMS.md. Release 14.2.0. Of the 82 rows: 39 checked (C2 as a schema, D1 for PM's expressions of classes of terms and of relations between terms, A10 under the working reading C); 26 partly checked, and 2 more partly checked with the rest in progress; 1 does not hold as stated (B4); 3 assumed; 1 checked for one part and not attempted for the other (A11); 10 not attempted.
- Known limits: no adequacy theorem yet (the formula type has terms that match no finite PM formula, and a `QThm` derivation can have infinitely branching nodes); the models of the full system forget orders. Of the four systems of each of the four styles in `PM/Pred/` (with or without comprehension, with or without ✱12·1 and ✱12·11), `ordStruct` validates only the base system, which has neither. In each of those styles, a structure with two truth values that validates comprehension without ✱12·1 at its own variables validates ✱12·1; the Cohen model, with more than two, shows that ✱12·1 for a second-order function variable of individuals is not a theorem of the systems without it, in each of the four styles, as a schema uniform in the variable family and the function. Three variants of it show that, without ✱12·1 and with comprehension, no two of the four styles prove the same formulas at every variable family, as schemas uniform in the variable family show.
<!-- generated:established:end -->

## Scope

The project formalizes the first edition of *Principia Mathematica* (1910–1913) in Lean, checks PM's
claims about its own system, checks the result with independent tools, and studies the results about PM
listed above; the 1925 second edition follows as a second pass.

Out of scope:

- The halting problem, P versus NP, and any attempt to prove the consistency of PM, Lean or ZFC outright.
  The first is proved unsolvable (Turing, 1936); the third is ruled out by Gödel's second incompleteness
  theorem for any system of the kind stated above; the second is an open problem this project does not
  address. What the project does instead is check proofs, check PM's claims, and record which assumptions
  each result rests on.
- Cryptography, and claims about it.
- New mathematics beyond PM itself: the aim is to check what Whitehead and Russell wrote, not to extend it.
- Rewriting PM separately for each foundation (see "One source, many checkers",
  [PRINCIPLES.md](PRINCIPLES.md) §8).
- Lean as a whole, beyond the kernel fragment this project exercises (not features or library axioms it
  does not use): of that fragment, this repository records the census and the external re-check.
  Verification of the fragment is a milestone on the companion board ([Tracked elsewhere](#tracked-elsewhere)).

## Where the prior work was read

The repositories and other items whose source a *measured* entry rests on, each at the commit or version
that was inspected. The entries above link to the files, at that commit. A repository may have moved on
since; an entry says what was true at the commit given.

<!-- generated:sources:start -->
| Source | Commit or version | Commit date |
|---|---|---|
| [acorrenson/metamatix](https://github.com/acorrenson/metamatix) | [`e18d03bb7f609e936972862854be009d49c32b94`](https://github.com/acorrenson/metamatix/tree/e18d03bb7f609e936972862854be009d49c32b94) | 2023-04-17 |
| [ammkrn/nanoda_lib](https://github.com/ammkrn/nanoda_lib) | [`0f88b5f382f0f3f08aed4af0dd6c0e48c3fd7a44`](https://github.com/ammkrn/nanoda_lib/tree/0f88b5f382f0f3f08aed4af0dd6c0e48c3fd7a44) | 2026-10-11 |
| [artie2000/real_closed_field](https://github.com/artie2000/real_closed_field) | [`b34b84f0bbf8cb4942961490ba3d6f90d74cb4af`](https://github.com/artie2000/real_closed_field/tree/b34b84f0bbf8cb4942961490ba3d6f90d74cb4af) | 2026-10-10 |
| [cameronfreer/reverse-mathlib](https://github.com/cameronfreer/reverse-mathlib) | [`e299be8e05881c797571041c66af8e6b46ace507`](https://github.com/cameronfreer/reverse-mathlib/tree/e299be8e05881c797571041c66af8e6b46ace507) | 2026-09-12 |
| [coquand/agda-godel-tree](https://github.com/coquand/agda-godel-tree) | [`5475628ea4b648f956dce4baee7d0273ba257730`](https://github.com/coquand/agda-godel-tree/tree/5475628ea4b648f956dce4baee7d0273ba257730) | 2026-07-12 |
| [Deducteam/coq-hol-light](https://github.com/Deducteam/coq-hol-light) | [`253961a55312e51e0ab4177121ca10cb533638ae`](https://github.com/Deducteam/coq-hol-light/tree/253961a55312e51e0ab4177121ca10cb533638ae) | 2026-04-01 |
| [digama0/lean4lean](https://github.com/digama0/lean4lean) | [`67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3) | 2026-10-10 |
| [digama0/lean4lean-model](https://github.com/digama0/lean4lean-model) | [`27fb3b656c0d536469f6817cf277904dee8eb5ca`](https://github.com/digama0/lean4lean-model/tree/27fb3b656c0d536469f6817cf277904dee8eb5ca) | 2026-09-23 |
| [digama0/mm-lean4](https://github.com/digama0/mm-lean4) | [`58123caf246f4d7afc903d8a749512449bef75c1`](https://github.com/digama0/mm-lean4/tree/58123caf246f4d7afc903d8a749512449bef75c1) | 2025-12-11 |
| [flypitch/flypitch](https://github.com/flypitch/flypitch) | [`d72904c17fbb874f01ffe168667ba12663a7b853`](https://github.com/flypitch/flypitch/tree/d72904c17fbb874f01ffe168667ba12663a7b853) | 2024-08-26 |
| [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) | [`611d57ccebaaac64d77e8a6128a6e1413c40a6e3`](https://github.com/FormalizedFormalLogic/Foundation/tree/611d57ccebaaac64d77e8a6128a6e1413c40a6e3) | 2026-10-10 |
| [FrederickPu/Canonical-min](https://github.com/FrederickPu/Canonical-min) | [`f893c756591b3a9aa086feb3f2754e6af12df747`](https://github.com/FrederickPu/Canonical-min/tree/f893c756591b3a9aa086feb3f2754e6af12df747) | 2026-03-02 |
| [harp-project/AML-Formalization](https://github.com/harp-project/AML-Formalization) | [`99d0fee29e29aa68a8de84bc1538a81af248eea0`](https://github.com/harp-project/AML-Formalization/tree/99d0fee29e29aa68a8de84bc1538a81af248eea0) | 2026-02-27 |
| [ianklatzco/flypitch](https://github.com/ianklatzco/flypitch) | [`ad649f89e9f3107b7e2ea97a58b2eafdfc80b815`](https://github.com/ianklatzco/flypitch/tree/ad649f89e9f3107b7e2ea97a58b2eafdfc80b815) | 2026-07-09 |
| [Impression-Editions/Gerrata](https://github.com/Impression-Editions/Gerrata) | [`045eebc7e3328d2a7321d1f525fd95e82e5adf61`](https://github.com/Impression-Editions/Gerrata/tree/045eebc7e3328d2a7321d1f525fd95e82e5adf61) | 2026-07-29 |
| [Internet Archive item principia-mathematica_l2o7Ic0GMLeSLqcPnq](https://archive.org/details/principia-mathematica_l2o7Ic0GMLeSLqcPnq) | file Principia_Mathematica_vol1.pdf: Vol. I of the second edition (text of 1925), a 1963 impression | |
| [intgrah/metalean](https://github.com/intgrah/metalean) | [`2172d5a20f65229e262c915ca1fbaec70c9124d4`](https://github.com/intgrah/metalean/tree/2172d5a20f65229e262c915ca1fbaec70c9124d4) | 2026-10-04 |
| [keithadler/tenet](https://github.com/keithadler/tenet) | [`2cb6438b9844b683d4a20a3817148fb2355ec584`](https://github.com/keithadler/tenet/tree/2cb6438b9844b683d4a20a3817148fb2355ec584) | 2026-10-11 |
| [l-pommeret/Principia-Mathematica](https://github.com/l-pommeret/Principia-Mathematica) | [`3fb187a763db7865a46ec9204d33f1f318490a29`](https://github.com/l-pommeret/Principia-Mathematica/tree/3fb187a763db7865a46ec9204d33f1f318490a29) | 2026-08-24 |
| [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | [`9454a4c25a2b923eb55dba3098f2d6ae0484d09b`](https://github.com/leanprover-community/mathlib4/tree/9454a4c25a2b923eb55dba3098f2d6ae0484d09b) | 2026-10-12 |
| [leanprover/con-leche](https://github.com/leanprover/con-leche) | [`3b37939f0d9d37bfd86299dc92d9a97fbacba29e`](https://github.com/leanprover/con-leche/tree/3b37939f0d9d37bfd86299dc92d9a97fbacba29e) | 2026-10-10 |
| [leanprover/lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena) | [`10429df702e854564cd8df46646a07929fddaa3f`](https://github.com/leanprover/lean-kernel-arena/tree/10429df702e854564cd8df46646a07929fddaa3f) | 2026-10-12 |
| [leanprover/lean4](https://github.com/leanprover/lean4) | [`157bd5b80cfc0c5e8b8fa4936a044fc5acb42e08`](https://github.com/leanprover/lean4/tree/157bd5b80cfc0c5e8b8fa4936a044fc5acb42e08) | 2026-10-12 |
| [LogicalAtomist/PM-MATS](https://github.com/LogicalAtomist/PM-MATS) | [`53c587ce95c5c66d2489f10b8b5b2dce10e522a4`](https://github.com/LogicalAtomist/PM-MATS/tree/53c587ce95c5c66d2489f10b8b5b2dce10e522a4) | 2026-04-10 |
| [LogicalAtomist/principia-rewrite](https://github.com/LogicalAtomist/principia-rewrite) | [`3f3bfc09b43df42b34b03b2efb6ecdd764d1ea10`](https://github.com/LogicalAtomist/principia-rewrite/tree/3f3bfc09b43df42b34b03b2efb6ecdd764d1ea10) | 2025-01-30 |
| [math-comp/cad](https://github.com/math-comp/cad) | [`52e6b88b8801b79d2a906332b7c42960dcf27b8f`](https://github.com/math-comp/cad/tree/52e6b88b8801b79d2a906332b7c42960dcf27b8f) | 2025-08-25 |
| [math-comp/real-closed](https://github.com/math-comp/real-closed) | [`05e77d874e7432b8908bade7a60e45cd59670a13`](https://github.com/math-comp/real-closed/tree/05e77d874e7432b8908bade7a60e45cd59670a13) | 2026-07-23 |
| [metamath/set.mm](https://github.com/metamath/set.mm) | [`405ce8897374f337393b19d25a128fdc52210fec`](https://github.com/metamath/set.mm/tree/405ce8897374f337393b19d25a128fdc52210fec) | 2026-10-11 |
| [MetaRocq/metarocq](https://github.com/MetaRocq/metarocq) | [`c8cd46054518193103c3bb33aa6e15c7f489e72c`](https://github.com/MetaRocq/metarocq/tree/c8cd46054518193103c3bb33aa6e15c7f489e72c) | 2026-08-10 |
| [MudroadWhite/Lacrimae-Angeli](https://github.com/MudroadWhite/Lacrimae-Angeli) | [`dbdd4ac039f9f65edf9369007e7573e6dfbbb72f`](https://github.com/MudroadWhite/Lacrimae-Angeli/tree/dbdd4ac039f9f65edf9369007e7573e6dfbbb72f) | 2026-12-01 |
| [MudroadWhite/Neo-Principia](https://github.com/MudroadWhite/Neo-Principia) | [`752b04e18a9f1106b7088f6bdd05932a1876f8b5`](https://github.com/MudroadWhite/Neo-Principia/tree/752b04e18a9f1106b7088f6bdd05932a1876f8b5) | 2026-10-12 |
| [nomeata/lean-mini-kernel](https://github.com/nomeata/lean-mini-kernel) | [`7ea4f55f5a9f27e096ac8a6a0cf4ecb42e8b7759`](https://github.com/nomeata/lean-mini-kernel/tree/7ea4f55f5a9f27e096ac8a6a0cf4ecb42e8b7759) | 2026-08-11 |
| [p-pavel/lean-hoas](https://github.com/p-pavel/lean-hoas) | [`c550018b5a18c00a1c9c50798f5ffdd0ba18a553`](https://github.com/p-pavel/lean-hoas/tree/c550018b5a18c00a1c9c50798f5ffdd0ba18a553) | 2026-09-26 |
| [phadej/nbexp](https://github.com/phadej/nbexp) | [`6c073dda6c9c5c0e498c72dbb05f55d5498420e1`](https://github.com/phadej/nbexp/tree/6c073dda6c9c5c0e498c72dbb05f55d5498420e1) | 2025-02-14 |
| [prove2me/prove2me_workspace](https://github.com/prove2me/prove2me_workspace) | [`78989800ba0b3149ee34205257025bd0f617e8ef`](https://github.com/prove2me/prove2me_workspace/tree/78989800ba0b3149ee34205257025bd0f617e8ef) | 2026-10-10 |
| [Randall-Holmes/Randall-Holmes.github.io](https://github.com/Randall-Holmes/Randall-Holmes.github.io) | [`925857da70ac7491cd5565574813fe0cccfc3599`](https://github.com/Randall-Holmes/Randall-Holmes.github.io/tree/925857da70ac7491cd5565574813fe0cccfc3599) | 2026-10-08 |
| [rocq-archive/presburger](https://github.com/rocq-archive/presburger) | [`2b2636f989a93c6f374401f797319c3bad4596e9`](https://github.com/rocq-archive/presburger/tree/2b2636f989a93c6f374401f797319c3bad4596e9) | 2018-10-22 |
| [rocq-community/goedel](https://github.com/rocq-community/goedel) | [`8e02b2035e6441b9d0bb1ec1062089866fc17e0d`](https://github.com/rocq-community/goedel/tree/8e02b2035e6441b9d0bb1ec1062089866fc17e0d) | 2022-10-20 |
| [rocq-community/hydra-battles](https://github.com/rocq-community/hydra-battles) | [`ed8e6048018a61b4fe6d7d6f96daf0d63da2eba8`](https://github.com/rocq-community/hydra-battles/tree/ed8e6048018a61b4fe6d7d6f96daf0d63da2eba8) | 2025-01-22 |
| [rocq-community/rocq-lean-import](https://github.com/rocq-community/rocq-lean-import) | [`2d28bbe80e7361bf3ac54f5ef099207fc61ce837`](https://github.com/rocq-community/rocq-lean-import/tree/2d28bbe80e7361bf3ac54f5ef099207fc61ce837) | 2026-10-01 |
| [stormj-UH/spivak-lean](https://github.com/stormj-UH/spivak-lean) | [`c24e9fcb7e96873ea9d4769c453be1b3ca48d211`](https://github.com/stormj-UH/spivak-lean/tree/c24e9fcb7e96873ea9d4769c453be1b3ca48d211) | 2026-09-26 |
| [uds-psl/coq-library-undecidability](https://github.com/uds-psl/coq-library-undecidability) | [`c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c`](https://github.com/uds-psl/coq-library-undecidability/tree/c7257b736763d7b2bc3bd25ac47d5fb7ce749c9c) | 2026-06-24 |
| [VTrelat/ZFLean](https://github.com/VTrelat/ZFLean) | [`ae928234e7ed6b26241344ef4ba6d7cf98c0ed91`](https://github.com/VTrelat/ZFLean/tree/ae928234e7ed6b26241344ef4ba6d7cf98c0ed91) | 2026-09-02 |
| [willmcginnis/principia-mathematica-lean](https://github.com/willmcginnis/principia-mathematica-lean) | [`e3f64c3e8973793bb6ec060a92ac8d2deee51aa4`](https://github.com/willmcginnis/principia-mathematica-lean/tree/e3f64c3e8973793bb6ec060a92ac8d2deee51aa4) | 2026-10-12 |
| [yangg1g/PrincipiaMathematica_Agda](https://github.com/yangg1g/PrincipiaMathematica_Agda) | [`023478b36c67fd0cd66e8015c06645b1161ead56`](https://github.com/yangg1g/PrincipiaMathematica_Agda/tree/023478b36c67fd0cd66e8015c06645b1161ead56) | 2026-04-09 |
<!-- generated:sources:end -->

<!-- generated:evidence:start -->
Of the 114 prior-work entries above: 55 *measured*, 44 *documented*, 3 *unverified*, 12 *from memory*.
<!-- generated:evidence:end -->

## Maintaining this page

The plan's data is [data/roadmap.json](../data/roadmap.json). After editing it, or after the counts in
PROGRESS.md or PM_CLAIMS.md change, run

```
python3 scripts/roadmap_chart.py          # the charts in docs/roadmap/, every generated region here, and the README's region roadmap (scripts/render.py writes its others)
python3 scripts/check_svg.py docs/roadmap/*.svg   # an independent check of the charts
```

Each chart is drawn twice, `NAME-light.svg` and `NAME-dark.svg`, in the palette of
[scripts/charts.py](../scripts/charts.py), and shown through a `<picture>` element, so GitHub shows the one
that matches the reader's theme.

`tests/test_roadmap.py` runs `python3 scripts/roadmap_chart.py --check` and `check_svg.py`, and fails if a
committed chart or generated region differs from what the data gives. The chart script refuses to write a
chart in which two labels overlap or a label leaves its box, and checks that every dependency names an
existing task, that there is no cycle, that every task placed *by choice* really is later than its
dependencies require, that every prior-work entry has an evidence level, that every *measured* entry names
its source and every source is pinned to a full commit (or a version), and that every row of PM_CLAIMS.md
is covered by exactly one task, done exactly when
each of its claims is checked. <!-- deps: none --> It also checks the dependencies the prose states: every sentence
here that uses a gate word (needs, gates, waits for, requires, depends on, ...) or a soft word (helps,
benefits) carries a `deps:` comment, each pair it names is checked against the data, gate wording may
carry only gates and soft wording only helps, and `tests/test_roadmap.py` checks that the check fails when
"helped by" becomes "gated by", or the reverse. <!-- deps: none --> Text between `<!-- generated:… -->`
markers is overwritten; edit the rest by hand.

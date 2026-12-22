# ✱9 by its own method, and its agreement with ✱10

Tags as in docs/STAR9_DESIGN.md: **[DOC]** is what a text says (PM's 1910 printed pages, the second
edition's, or a paper we have read), **[MEAS]** was run or checked in this repository, **[EST]** is a
judgement. The `Simul.lean` coverage figures are those of release 2.5.0, unchanged in release 3.0.0. The
drinker counts and rule-occurrence measurements are for release 3.0.0.

## 1. The question

- The rest of the project uses ✱10's "alternative method" (PM/Quant.lean; docs/STAR9_DESIGN.md says why).
- PM says the two methods are interchangeable. "✱10·1 is ✱9·2, ✱10·11 is ✱9·13, ✱10·12 is ✱9·25,
  ✱10·121 is ✱9·14, and ✱10·122 is ✱9·15. These five propositions must all be taken as primitive
  propositions in the alternative method; on the other hand, ✱9·1 and ✱9·11 are not required
  as primitive propositions in the alternative method." **[DOC] p. 144**
- And: "by merely repeating the proofs", ✱1·2–✱1·6 hold when the letters are replaced by propositions
  with apparent variables, and so all of ✱2–✱5 hold for them. **[DOC] pp. 133, 138, 142**
- The project checks such claims rather than adopting them. PM/Found9/ builds ✱9's method alongside the
  existing foundation (no file of ✱10's foundation is changed) and checks the agreement.
- ✱9's definitions of disjunction, as printed, do not support one step of PM's own proof of ✱9·31
  (§3). Landini found this flaw and published a repair (1998, pp. 217–220, and 2000, §4; §10 below). Russell printed a rule,
  ✱8·13, for the second edition's ✱8, which replaces ✱9 (1925; §10). The idea of adding such a rule to ✱9
  is Landini's: his book of 1998 adds the rule Switch to ✱9, and in 2005 he says that a rule akin to ✱8·13
  needs to be added to it (§10). The form it takes in reading C, and the derivations in Lean, are ours (R1
  in [REPAIRS.md](REPAIRS.md)). So ✱9 is formalized under four readings:
  - **A, as printed**: the definitions as printed, kept so that what PM printed stays visible;
  - **C, as printed + ✱8·13** (the working reading, the default): the same definitions and Russell's
    rule ✱8·13 of the second edition, carried over to ✱9;
  - **L, Landini's ✱9+** (a published variant, cross-check): the definitions as printed with two
    definitions for quantifiers of the same kind (✱9·yy, anticipated by PM in the Introduction,
    1910 p. 49, second edition p. 47; and ✱9·zz) and his rule Switch;
  - **B, alternative convention** (a cross-check): a precedence convention of our own, read off PM's
    proofs. It is kept because it shows that the ambiguity at ✱9·31 is real (a second, independent
    way of reading the text also makes PM's proof go through), and because where B and C agree,
    neither repair changes anything beyond ✱9·31. It is not the default and not precedent.

  [REPAIRS.md](REPAIRS.md) registers the repairs (R1–R5) and [STAR9_READINGS.md](STAR9_READINGS.md)
  gives the results under each reading, generated from the Lean statements, with where C uses ✱8·13
  and L uses Switch.

## 2. Files

| File | Contents |
|---|---|
| PM/Found9/Syntax.lean | elementary formulas `EF`, ✱9 propositions `PF`, ✱9·01–✱9·08 (`PF.neg`; `PF.orPrinted` as printed, `PF.orPlus` ✱9+, `PF.or` the alternative convention), readings (`Reading`, `Rule`), printed expressions and their prenex forms (`PE`, `Merge`, `Prenex`), the steps of ✱8·13 and of Switch (`Sep`, `ExchStep`, `SwitchStep`), translations `PF.toQ`, `QF.toF9` |
| PM/Found9/System.lean | `Thm9 S R`: ✱1·2–✱1·6 for elementary propositions, ✱9·1, ✱9·11, ✱9·12, ✱9·13, ✱8·13 carried over (the rule of C), Switch (the rule of ✱9+), the opt-in rules (the prenex Switch among them); `by_defs` |
| PM/Found9/Base.lean | tools from ✱9's primitives, for every reading: ✱9·2 and Id for every proposition (in L, ✱9·2 with Switch: `inst_plus`), ✱9·21 as a rule for every function, ✱9·25 for an elementary p; ✱9·22 as a rule as printed and in L; ✱9·25 for every p under B (`distrib_convention`) |
| PM/Found9/Star9.lean | the primitive propositions ✱9·1–✱9·13; ✱9·2–✱9·521 along PM's Dem. lines for the 12 it demonstrates, or for the 16 propositions PM proves by a hint along our reconstruction of the hint, for every reading except ✱9·31 (C: `f9_31_russell`; L: `f9_31_switch`; B: `f9_31`); ✱10·01, ✱10·1, ✱10·11, ✱10·12 (✱10·01 for an elementary φ, ✱10·12 for an elementary p) as ✱9 theorems, derived by ✱9's method |
| PM/Found9/Switch.lean | the converse of Switch in L (`switch_converse`); a step of Switch at the front is a step of the prenex Switch (`switch_here_prenex`); with the prenex Switch, every theorem of A and of B, under any definitions of ∨ (`Thm9.toSwitch`; for C, under the definitions as printed, `Thm9.russell_toPrenex` in Exch.lean), ✱10·12 for every p (`distrib_switch`), the prenex form with universal quantifiers first (`PE.readU`) |
| PM/Found9/Exch.lean | ✱8·13 and the other rules: "and vice versa" (`ExchStep.symm`); Switch is its (x)(∃y) direction and a derived rule of C (`switch_russell`); every step of it is derivable in L (`exch_plus`); every theorem of C is one with the prenex Switch (`Thm9.russell_toPrenex`) |
| PM/Found9/SearchTactic.lean | `merge_split`, meta code for the proof search in C and L: it proposes the two parts of a merge for the side condition `Sep`; the proof is built from `Merge`'s constructors |
| PM/Found9/Star9_31Printed.lean | ✱9·31 by another route than PM's Dem., without a rule that changes the order of quantifiers: under the definitions as printed (`f9_31_printed`), with any rule of the reading (`f9_31_printed_any`; in C without ✱8·13) and under ✱9+'s definitions (`f9_31_plus_any`; in L without Switch) |
| PM/Found9/Simul.lean | p. 142 for one apparent variable per letter, under A, C, L and B and with the prenex Switch (the `search9`, `search9r` and `search9s` tactics) |
| PM/Found9/ToStar10.lean | every ✱9 theorem is a ✱10 theorem, under every reading (`thm9_toQ`); ✱8·13, Switch and the prenex Switch are derivable in ✱10 (`exchStep_q10`, `switchStep_q10`, `switch_q10`) |
| PM/Found9/FromStar10.lean | `Rep S R` (✱1·2–✱1·6 for every ✱9 proposition under R); given it and a variable of every type, ✱9·25 for every p (`Rep.distrib`) and every ✱10 theorem is a ✱9 theorem (`qthm_toF9`) |
| PM/Found9/Equiv.lean | `star9_iff_star10`; soundness, consistency, failure without individuals; neither ✱8·13 nor Switch is a general exchange, and as formalized here both are unsound without a restriction on the other quantifiers (`switch_wide_unsound`) |
| PM/Found9/Herbrand.lean | for a proposition whose quantifiers are all existential, from an asserted elementary disjunction of its instances to the proposition, by ✱9·1, ✱9·11, ✱9·12 and ✱9·13 under the definitions as printed, without a rule of the reading (`herbrand_printed_any`); choices of witnesses, and how they combine over a merge (`Witnessing`, `Merge.witnessing`) |
| PM/Found9/Expr.lean | ✱9's propositions written out as finite data with named variables (`EExpr`, `PExpr`), read at values in any family of variables (`PExpr.den`); the completeness of ✱1 for elementary expressions in ✱9's method, under every reading (`tauto_complete`) |
| PM/Found9/Completeness.lean | completeness for the expressions whose universal quantifiers come before their existential ones, in structures without abstraction, which need not have it (`complete_AE_russell` in C, `complete_AE_printed` in A); soundness in those structures, every type having a value, for the system without comprehension and ✱12·1 (`thm9_sound_struct`, `valid_iff_AE`); structures with abstraction validate more (`fnEx_models_not_thm9`, `fnEx_not_valid`); the drinker in C, given a variable of every type, by one step of ✱8·13 after completeness (`drinker_russell`), and in A, given an individual variable, by another route, without ✱8·13 (`drinker_printed`) (§11) |
| PM/Found9/RepPrenex.lean | `Rep` and the prenex Switch, in every system, each given a variable of every type: `Rep S R` holds exactly when the prenex Switch is admissible in R (`rep_iff_prenexAdm`); with the prenex Switch, under each choice of definitions for ∨, `Rep` holds (`rep_prenex`), and the agreement with ✱10 needs only that assumption (`star9_iff_star10_prenex`); in C, `Rep` holds exactly when C proves every theorem of the definitions as printed with the prenex Switch (`rep_russell_iff`), and in A, L and B exactly when the reading proves every theorem of its own definitions with it (`rep_iff_ofPrenex`); under A, C, L and B, `Rep` is not proved (§6) |
| PM/Found9/Drinker.lean | the drinker with any quantifiers between its two that bind no variable, (∃c) g (c′) . χc ⊃ χc′, for every elementary function χ, given a variable of every type: under the definitions as printed with any rule, from ✱9·1 for a function constant at a proposition with apparent variables (`drinker9_printed`, `drinker_gen`), and in ✱9+ with Switch (`drinker9_plus`) (§7) |
| PM/Found9/DrinkerTactic.lean | `search9d`, meta code for the proof search with drinkers: the search of Simul.lean with ✱9·12 and a drinker as the premiss, the elementary matrix closed through `elift` and `complete` (§7) |
| PM/Found9/SimulDrinker.lean | p. 142 for one apparent variable per letter with drinkers, given a variable of every type: all 70 combinations under the definitions as printed with any rule (A, and C without ✱8·13; `PrintedDrinker.t1_2` …) and in ✱9+ (L; `WithSwitchDrinker.t1_2` …) (§7) |
| PM/Found9/RepOneVar.lean | `RepOneVar`, `Rep` for letters with at most one apparent variable: it holds under the definitions as printed with any rule (`rep_oneVar_printed`) and in ✱9+ (`rep_oneVar_plus`), given a variable of every type (§6, §7) |
| data/star9f_ledger.json | one row per ✱9 number (and ✱10·01, ✱10·1, ✱10·11, ✱10·12 in ✱9), in the format of the other ledgers; for ✱9·31 the check reads C's proof, L's and B's |
| Checks/Star9Readings.lean, scripts/star9_readings.py | the results under each reading, read from the Lean statements, where C uses ✱8·13 and L uses Switch, and how many drinkers each proof with drinkers takes; docs/STAR9_READINGS.md |

Names: `PM.F9.f9_21` is ✱9·21 by ✱9's method; `PM.q9_21` (PM/Star10.lean) is the same proposition by ✱10's.

## 3. Representation

- **Elementary formulas** (`EF V`): predicate letters on individual variables, function variables
  applied to arguments, ∼, ∨. Same atoms as ✱10's `QF V` (PM/Quant.lean), same family `V : Ty → Type` of
  variables. "In what follows the single letters p and q will represent *elementary* propositions, and so
  will "φx," "ψx," etc." **[DOC] p. 134**
- **✱9 propositions** (`PF V`): `el e`, `all φ` ((x) . φx), `ex φ` ((∃x) . φx), with `φ : V τ → PF V` a
  Lean function as in PM/Quant.lean. Both quantifiers are primitive. **[DOC] pp. 132, 134**
- **∼ and ∨ are computed**, not primitive: `PF.neg` and the disjunction move every quantifier to the
  front, by ✱9·01–✱9·08. "The true scope of an apparent variable is always the whole of the asserted
  proposition." **[DOC] p. 136** ⊃, . and ≡ are ✱1·01, ✱3·01, ✱4·01 over them: "transferred unchanged"
  **[DOC] p. 136**.
- **The definitions of disjunction, as printed.** "To define disjunction when one or both of the
  propositions concerned is of the first order, we have to distinguish six cases, as follows:
  ✱9·03. (x) . φx . ∨ . p : = . (x) . φx ∨ p Df; ✱9·04. p . ∨ . (x) . φx : = . (x) . p ∨ φx Df;
  ✱9·05. (∃x) . φx . ∨ . p : = . (∃x) . φx ∨ p Df; ✱9·06. p . ∨ . (∃x) . φx : = . (∃x) . p ∨ φx Df;
  ✱9·07. (x) . φx . ∨ . (∃y) . ψy : = : (x) : (∃y) . φx ∨ ψy Df; ✱9·08. (∃y) . ψy . ∨ . (x) . φx : = :
  (x) : (∃y) . ψy ∨ φx Df. (The definitions ✱9·07·08 are to apply also when φ and ψ are not both
  elementary functions.)" **[DOC] pp. 135–136**. And: "The above definitions can be repeated for
  successive types, and thus reach propositions of any type." **[DOC] p. 136**
- **Two quantifiers of the same kind.** ✱9's text prints no definition of "(x) . φx . ∨ . (y) . ψy" or
  "(∃x) . φx . ∨ . (∃y) . ψy". The Introduction does, for two universal propositions with φ, ψ
  elementary (1910 p. 49, read on the page image; second edition p. 47): "Similarly we can define a
  disjunction of two universal propositions: "(x) . φx . ∨ . (y) . ψy" will be defined as meaning "(x, y) . φx
  ∨ ψy," i.e. "either φx is always true or ψy is always true" is to mean "'φx or ψy' is always true."" **[DOC]
  Introduction, 1910 p. 49; second edition p. 47** PM's proofs read both cases with the left side's quantifier
  first: the last line of ✱9·3 reads "(x) : φx . ∨ . (y) . φy" as "(x) . φx . ∨ . (y) . φy" (✱9·03), and the
  last line of ✱9·31 reads "(∃x) : (∃y) . φx ∨ φy" as "(∃x) . φx . ∨ . (∃y) . φy" (✱9·05·06)
  **[DOC] p. 140**. The second edition states the order as a rule for ✱8: "When the stroke occurs
  between two propositions which are both of the first order, we shall adopt the rule that the above
  definitions are to be applied first to the one on the left, treating the one on the right as if it
  were elementary, and are then to be applied to the one on the right" **[DOC] 2nd ed., Vol. I,
  p. 635, page image** (R2). For sides with one apparent variable each, all four readings below agree
  with these.
- **Reading A, as printed** (`PF.orPrinted`, `Reading.printed`): the equations applied to the outermost
  quantifier of each side; the disjunction left on the right-hand side (φx ∨ p, φx ∨ ψy, …) computed by
  the same definitions. When one side begins with (x) and the other with (∃y), ✱9·07 or ✱9·08 takes
  out both, the universal first, whatever φ and ψ contain. With φx = (z) . R(x, z) and ψy = S(y),
  "(x) . φx . ∨ . (∃y) . ψy" is (x) : (∃y) : (z) . R(x, z) ∨ S(y) **[MEAS]** (pinned in
  Checks/PinnedStatements.lean, with its ✱9·08 analogue). An external review found that the earlier
  disjunction of this repository did not follow this. Two quantifiers of the same kind: ✱9·03 or ✱9·05
  with p the other side, treated as if elementary (R2), so the left side's quantifier comes out first.
- **Where a step cited as definitional is not one, as printed.** In the proof of ✱9·31, PM goes from
  line (3), "(x) : (∃y) . φx ∨ φy . ⊃ . (∃z) . φz", to line (4), "(∃x) : (∃y) . φx ∨ φy : ⊃ . (∃z) . φz",
  by "[(3).(✱9·03·02)]" **[DOC] p. 140**: by definitions alone, with no step that exchanges quantifiers.
  That reads "(x) : (y) . ∼(φx ∨ φy) . ∨ . (∃z) . φz" by ✱9·03 with p = (∃z) . φz, which gives
  (x) : (y) : (∃z), line (3). But the left side begins with (x) and the right with (∃z), and ✱9·07
  applies "also when φ and ψ are not both elementary": it gives (x) : (∃z) : (y). **[MEAS]**
  `f9_31_step` proves the two propositions different under the definitions as printed (A and C),
  `f9_31_step_plus` under L's (given a variable of every type). Landini published this finding (2000,
  §4): "Unique among all the demonstrations of ✱9, this one misapplies the definition ✱9.03"
  **[DOC]**; the Lean check confirms it, and §5 relates his line numbers to PM's.
- **Reading C, as printed + ✱8·13** (`Reading.russell`, the default; R1 in [REPAIRS.md](REPAIRS.md)): A's
  definitions, unchanged, and Russell's rule ✱8·13 carried over to ✱9 (§4). Every proposition of C is
  the proposition A makes of the same expression.
- **Reading L, ✱9+** (`PF.orPlus`, `Reading.withSwitch`; R3, a published variant, cross-check):
  Landini's repaired system (2000, p. 64) **[DOC]**. ✱9·03–✱9·06 apply to a side without apparent
  variables only, ✱9·07·08 as printed, and for two quantifiers of the same kind
  "✱9.yy (x)Ax ∨ (y)By = df (x)(y)(Ax ∨ By)" and "✱9.zz (∃x)Ax ∨ (∃y)By = df (∃x)(∃y)(Ax ∨ By)": like
  ✱9·07·08, each takes out the outermost quantifier of each side. ✱9·yy is the Introduction's
  definition (1910 p. 49; second edition p. 47), which Landini says Whitehead and Russell
  "anticipated" in the Introduction but which "never made an appearance in Principia's formal
  statement of the system of ✱9"; ✱9·zz is his. L agrees with A and C except where both sides begin
  with quantifiers of the same kind and the left has a further one:
  (∃x) : (∃u) . φ(x, u) . ∨ . (∃y) . ψy is (∃x) : (∃y) : (∃u) in L and (∃x) : (∃u) : (∃y) in A and C
  (pinned). L's rule, Switch, is in §4.
- **Reading B, the alternative convention** (`PF.or`, `Reading.convention`; R4, a cross-check): *to
  write p ∨ q with its quantifiers in front, take them out one at a time from the front of p or of q,
  keeping each side's own order: a universal quantifier before an existential one, and of two of the
  same kind, the one in p first.* It is a convention of our own, read off the order PM's proofs use.
  Under it the step of ✱9·31 is a definitional rewrite (`f9_31_step_convention`, by `rfl`). It agrees
  with A when one side is elementary or each side has one apparent variable. The example above is
  (x) : (z) : (∃y) under B. Why it is kept: §1.
- The orders that different definitions give are equivalent in every structure in which every type
  has a value (in one with abstraction, a `QModel`, an individual is enough), since the quantified
  variables are distinct and each occurs on one side only. In ✱9 they are different propositions, and
  without ✱8·13 or Switch ✱9's primitive propositions have no rule that moves a quantifier.
- **Printed expressions** (`PE V`): ✱9 propositions combined by ∼, ∨ and quantifiers, as PM prints
  them before the definitions apply. `Prenex t X`: X is one of the propositions the definitions could
  make of t. The quantifiers of each disjunct keep their own order; those of different disjuncts are
  interleaved in some order (`Merge`). Each reading's definitions give one (`prenex_read`).
- **✱9·14, ✱9·15** (significance, types) are built into the syntax, as ✱10·121, ✱10·122 are in the ✱10
  system: every `φ : V τ → PF V` is a function and `φ a` (`a : V τ`) is a proposition. ✱9·131 and
  ✱9·6–✱9·63 are Lean's typing of `V τ` and are not stated. **[MEAS]**

## 4. The system `Thm9 S R`

- `R : Reading` is the definitions of ∨ (as printed, L's or B's) and the rule it adds, if any
  (`Rule`: ✱8·13 in C, or the prenex Switch). `R.imp`, `R.or`, `R.iff` are ✱1·01, ∨, ✱4·01 under its
  definitions.
- ✱1·2–✱1·6 for elementary propositions only (`taut` … `sum`): that they hold for the others is what
  ✱9·3–✱9·521 are for **[DOC] p. 138**.
- ✱9·12 is `mp` for all propositions; ✱9·13 is `gen` (a rule, as ✱10·11 is).
- ✱9·1 and ✱9·11 are stated for every function φ, with or without apparent variables. PM uses ✱9·1 so:
  line (3) of ✱9·21's proof applies it to a function containing (∃y) **[DOC] p. 139**.
- Comprehension and ✱12·1, ✱12·11 are the same gated rules as in `QThm S`, so every `Sys` has a ✱9
  counterpart. ✱12·1 is stated as printed, `(∃f) : φx . ≡ₓ . f!x` **[DOC] p. 174**, with (∃f) primitive.
  The styles of predicativity (PM/Pred/) inspect ✱10 formulas. So ✱9's comprehension rule takes ψ as a
  ✱10 formula, asks the style about it, and asserts the ✱9 proposition that ψ stands for (`QF.toF9`).
- **✱8·13 carried over** (`exch`, the rule of C, admitted when `R.rule = .exch`; R1). Russell's rule:
  "✱8·13. If all occurrences of x are separated from all occurrences of y by a certain stroke, we can
  change the order of x and y in the prefix, i.e. we can replace "(y) : (∃x) . φx | ψy" by
  "(∃x) : (y) . φx | ψy" and vice versa. Pp" **[DOC] 2nd ed., Vol. I, Appendix A, p. 636, page image**.
  Carried over (the idea is Landini's, §10; the form is ours, R1): the stroke is the ∨ of ✱9's matrix, the
  prefix the quantifiers ✱9's definitions put in front, x and y two adjacent quantifiers of any kinds, both
  directions (`ExchStep`, `ExchStep.symm`), a primitive rule. The side condition is `Sep`: the proposition under
  the two quantifiers is a merge (`Merge`) of a part in which x alone is free and a part in which y
  alone is, in either order. Three points, registered in R1:
  - each further quantifier binds a variable of one part only. The wording of ✱8·13 does not state
    it, nor does the sentence of Switch quoted from Landini's p. 64, and the rest of his paper states no
    condition on A's other quantifiers (§6); without it the rule is unsound (`switch_wide_unsound`,
    §6) **[MEAS]**;
  - the ∨ is the one that joins the two parts' matrices; Russell admits a stroke that is not the
    principal one (p. xxvi), which is not formalized (§7, §8);
  - the variables may be of any type, not only individuals, as ✱9's definitions are "repeated for
    successive types" (p. 136).
  ✱10 derives it (`exchStep_q10`), and it is no general exchange (`exch_not_general`).
- **Switch** (`switch`, the rule of ✱9+, admitted exactly when `R.defs = .plus`; R3). Landini states it:
  "Switch (S): From B[(x)(∃y)Axy] infer B[(∃y)(x)Axy], where there is a logical connective in A on one
  side of which occur all free occurrences of the individual variable x and on the other side of which
  occur all free occurrences of the individual variable y." **[DOC] Landini 2000, p. 64** One
  direction only. A formula of ✱9 has its quantifiers in front, so an occurrence of (x)(∃y)A is a tail
  of it and B is the quantifiers before it (`SwitchStep`). The side condition is the same `Sep`, with
  the same three points. ✱10 derives it (`switchStep_q10`). Its converse is derived in L without
  Switch (`switch_converse`).
- **✱8·13 and Switch** (PM/Found9/Exch.lean) **[MEAS]**. A step of Switch is a step of ✱8·13 from
  (x)(∃y) to (∃y)(x), and conversely (`SwitchStep.toExch`, `ExchStep.toSwitch`): so Switch is a derived
  rule of C (`switch_russell`). Every step of ✱8·13 is derivable in L (`exch_plus`): (x)(∃y) to (∃y)(x)
  by Switch; (∃x)(y) to (y)(∃x) without it (`exch_imp_plus_ea`); two universal or two existential
  quantifiers with one step of Switch (`exch_imp_plus_aa`, `exch_imp_plus_ee`). The two rules thus
  derive each other in each other's systems. The systems still differ, in their definitions for two
  quantifiers of the same kind (§3); whether they prove the same expressions is open (§8).
- **The prenex Switch** (`prenexSwitch`, when `R.rule = .prenex`; off by default, gated like
  comprehension and reducibility; R5): if X and Y are two prenex forms of the same expression, from
  ⊢ X infer ⊢ Y. Our earlier repair, kept for comparison. It moves a quantifier past several at once,
  and reorders the quantifiers of the disjuncts of a nested expression; a step of ✱8·13 or of Switch at
  the front is one of its steps (`exch_here_prenex`, `switch_here_prenex`), and every theorem of C is a
  theorem with it (`Thm9.russell_toPrenex`). Whether it is admissible in C or in ✱9+ (for X and Y as
  above, ⊢ X gives ⊢ Y without the rule) is open (§8, question 7): Landini's completeness theorem
  (§10), if its proof carries over to the Switch side condition used in reading L (`Sep`, R3), gives
  its first-order instances in L, since it is sound. In every system, given a variable of every type,
  `Rep` holds under a reading exactly when the prenex Switch is admissible in it (`rep_iff_prenexAdm`,
  §6). The gates are in the reading rather than in `Sys`, which is shared with
  ✱10's method; there all three rules are theorems (`exchStep_q10`, `switchStep_q10`, `switch_q10`).
- **`by_defs`**: a proof stated for every reading cannot use ✱9·03–✱9·08 silently, since `R.or` does
  not compute until the reading is known. Each line that cites a definition in a proof stated for
  every reading (in PM's Dem. lines or in our reconstruction of a hint) is taken by `by_defs`, which
  checks its definitional part, after any rule or citation on the same line, under the definitions as
  printed (A and C), L's and B's; the one other, ✱9·31's line (4) in `f9_31`, is a plain step under B
  only (§5).

## 5. ✱9's own development (PM/Found9/Star9.lean, data/star9f_ledger.json)

- ✱9·2–✱9·521 are 28 numbered ✱9 propositions, proved with φ, ψ elementary as in ✱9: along PM's Dem.
  lines for the 12 it demonstrates in full, along our reconstruction of the hint for the other 16
  (`pm_text` in the ledger). Across the readings, 8 of the 28 ledger rows record a proposition that
  the proof uses and PM does not cite there (`extra_used`); under A, C and L it is 7 of the 28, under
  B 8 (counts of the proof terms' dependencies; the split by reading is assigned in the generator,
  `EXTRA_READINGS` in scripts/star9_readings.py, from the proof's branch structure, and
  Checks/LedgerCheck.lean checks the rows' constants pooled across the readings, not the split: ✱9·3's
  ✱2·08 comes in only through B's branch of
  `allImp`, by a general helper whose case for ✱9·3's elementary consequent is ∃-introduction alone).
  Each line that cites a definition ("[(4).(✱9·06)]") is stated in the form PM prints, or in a
  reconstructed hint in ours, except ✱9·3's line (4): PM asserts the universal
  (x) :. φx . ∨ . (y) . φy : ⊃ . φx, and the Lean line states it for each x (a Lean "for all x", with
  x a real variable, as ✱9·21's rule form `allImp` takes it), rewriting line (2) at that x. Lean
  accepts each as the same proposition as the line before in the Lean proof (on lines (2) and (3) of
  ✱9·5 and ✱9·501, as what the rule ✱9·1 or ✱9·13 cited with it gives from the line before; on
  ✱9·25's, as the instance of ✱9·23 it cites), except ✱9·31's line (4), which it accepts under B
  only.
- **[MEAS]** By reading ([STAR9_READINGS.md](STAR9_READINGS.md)):
  - C: 28 of 28; ✱9·31 with its step (3)–(4) by ✱8·13 (`f9_31_russell`), the only step of PM's
    proofs that ✱8·13 takes. The other 27 are derived without it, each the same proposition as under
    A, and ✱9·31 itself is derived without it by another route (below).
  - A: 27 of 28, along PM's lines, with R2's order for two quantifiers of the same kind, which ✱9
    leaves undefined; with Landini's ✱9·yy and ✱9·zz instead, the same 27 propositions are derived,
    without Switch (STAR9_READINGS.md, table (b)). ✱9·31 is derived under A by another route
    (below).
    Every proof except ✱9·31's is stated for every reading. Of the 48 lines that cite a definition,
    counted by the kind of proof (27 in PM's printed demonstrations, 20 in our reconstructions of
    hints, 1 in ✱10·01), the definitional part of 47 is checked under all three definitions.
  - L: 28 of 28; ✱9·31 with the same step by Switch (`f9_31_switch`).
  - B: 28 of 28.
- **✱9·31 under each reading.**
  - Lines (1)–(3) (`f9_31_dem`, the use of ✱9·11 in PM's demonstration) and the last step
    (`f9_31_last`) hold under every reading.
  - C: line (3) to line (4) is not a definitional rewrite (`f9_31_step`). Line (3) is
    (x) : (y) : (∃z), line (4) (x) : (∃z) : (y). In "∼(φx ∨ φy) ∨ φz" the ∨ separates all occurrences of
    y from all occurrences of z, so ✱8·13 changes the order of (y) and (∃z) inside (x).
  - L: not a definitional rewrite either (`f9_31_step_plus`), the same two propositions; Switch takes
    (y) : (∃z) to (∃z) : (y) inside (x): that is Landini's repair.
  - A: it is not a definitional rewrite (§3), and PM cites no other step. As printed, ✱9·31 is
    (x) : (∃z) : (y) . ∼(φx ∨ φy) ∨ φz. A proof that obtains the matrix ∼(φx ∨ φy) ∨ φz from ✱1 and
    then introduces (y) by ✱9·13 and (∃z) by ✱9·1 must choose z before y, and needs both z = x and
    z = y. **[MEAS]** ✱9·31 is nonetheless derived under A from ✱9's primitive propositions, without
    a rule that changes the order of quantifiers, by another route (`f9_31_printed`,
    PM/Found9/Star9_31Printed.lean): ✱9·1 for K(t) = (w) . (φt ∨ φw) ⊃ ∼φw, a function with an
    apparent variable, gives P = K(x) ⊃ (∃t) . K(t);
    ✱9·11 with ✱9·12, then ✱9·13 and ✱9·1, give P ⊃ Q_x from an elementary tautology, where
    Q_x = (∃z) : (y) . ∼(φx ∨ φy) ∨ φz; modus ponens gives Q_x, and ✱9·13 the proposition. The same
    proof gives ✱9·31 in C without ✱8·13 and in L without Switch (`f9_31_printed_any`,
    `f9_31_plus_any`). Its two qualifications are stated in [STAR9_READINGS.md](STAR9_READINGS.md)
    (Notes).
  - B: line (3) to line (4) is a definitional rewrite (`f9_31`).
- **Landini's line numbers and PM's.** Landini writes ✱9·31's proof in six lines **[DOC] (2000, §4)**:
  1 "Ax v Ay .⊃. (∃z)Az" (✱9.11); 2 its (y) (UG); 3 "(∃y)(Ax v Ay) ⊃ (∃z)Az" (2, ✱9.02, ✱9.03); 4 its (x)
  (UG); 5 "(∃x)(∃y)(Ax v Ay) ⊃ (∃z)Az" (4, ✱9.02, ✱9.03, df(⊃)); 6 the proposition (5, ✱9.05, ✱9.06).
  PM's line (1), cited "✱9·11·13", is his 1 and 2; PM's (2) is his 3, PM's (3) his 4, PM's (4) his 5,
  and PM's last line his 6. He finds two misapplications of ✱9·03, 2→3 and 4→5, and repairs 2→3 when A
  is quantifier-free, by ✱9·06, UG and ✱9·07, "But one cannot similarly correct the move from line 4 to
  line 5." **[MEAS]** Our one disagreeing step, PM's (3)–(4), is his 4→5. His 2→3, PM's (1)–(2), does
  not show up as a failing step here, because Lean checks a definitional step as "the same proposition
  as the line before", not by the definitions cited: with φ elementary, line (1) is (y) : (∃z) by
  ✱9·06, and line (2) is (y) : (∃z) by ✱9·02 and ✱9·07, the same proposition under all three
  definitions. The citation of ✱9·03 there is a misapplication, as Landini says, but of the citation,
  not of the step; his repair of it uses the same definitions.
- Ledger: 28 numbered ✱9 propositions, 28 proved in C; with the four ✱10 items (✱10·01, ✱10·1,
  ✱10·11, ✱10·12), 32 of 32 proved (✱10·01 for an elementary φ, ✱10·12 for an elementary p). For ✱9·31 the ledger check reads C's proof (`f9_31_russell`), L's
  (`f9_31_switch`) and B's (`f9_31`); its row says how the readings differ. **[MEAS]**
- Text notes:
  - ✱9·5, ✱9·51, ✱9·52 cite ✱1·6 for line (1), but the line is ✱2·38 (✱1·6 with the disjunctions in the
    other order). **[MEAS]** ✱2·38 holds for elementary propositions, so the step is sound.
  - ✱9·3, line (5), applies ✱9·21 to "φx . ∨ . (y) . φy", which contains an apparent variable, while
    ✱9·21 is proved for elementary functions. The Lean line uses ✱9·21 as a rule for every function
    (`allImp`, PM/Found9/Base.lean, for every reading), whose premiss is line (4) with x real, taken
    from (2) by the same definitions. As printed (A and C) and in L, "(x) . φx . ⊃ . (x) . ψx" is
    (y) : (∃x) . ∼φx ∨ ψy by ✱9·08, so ✱9·13 and ✱9·1 give the rule from φx ⊃ ψx directly. Under B
    the proof also uses ∃-introduction inside a disjunction (`exI_or_convention`). **[MEAS]**
  - ✱9·31, line (4): see §3 and above.
  - ✱9·33 ("Proof as above") cannot copy ✱9·32: the (∃x) analogue of its line (2) is not ✱9·25. The
    reconstruction uses ✱9·1 at a real variable, so the Lean statement takes one. **[MEAS]**
  - PM's "(1).✱9·1.(✱9·06)" and "(2).✱9·13.(✱9·04)" in ✱9·5, and the same citations in our
    reconstruction of ✱9·501 (PM's hint is "As above"), each combine a rule with a definition; the
    Lean line takes the rule, then the definition by `by_defs`.
  - ✱10·12 "is a mere example of "q ⊃ q"" by the definitions in ✱9 **[DOC] p. 146**: true for elementary
    p (`f9_25` is Id), under every reading. For a p with apparent variables the two sides can be the
    same proposition or differ. For p = (∃u) . χu and φ elementary both are (x) : (∃u) . χu ∨ φx,
    under each choice of definitions (pinned by `rfl` in Checks/PinnedStatements.lean), so that instance is Id
    as well. As printed, for p = (∃u) . χu and φx = (w) . ψ(x, w) they are (x) : (w) : (∃u) and
    (x) : (∃u) : (w) over the same matrix (`distrib_sides_ne`, PM/Found9/Base.lean). **[MEAS]**
- ✱10's primitive propositions as ✱9 theorems:
  - ✱10·1 (`f10_1`) for every function φ, under every reading. In A and C its proof uses no rule
    that moves a quantifier (`ai_printed`). In L it uses Switch (`inst_plus`, through
    `exDrinker_plus`): where ✱9·zz puts an existential quantifier of φy before the universal one of
    ∼(x) . φx whose variable it needs, ✱9·13 and ✱9·1 prove the other order and Switch gives the one
    the definitions give. For elementary φ (✱9·2) it does not. **[MEAS]**
  - ✱10·11 is ✱9·13;
  - ✱10·12 (`f10_12`) for an elementary p and every function φ, under every reading. For every p:
    - A, C and L: given `Rep` and a variable of every type (`Rep.distrib`,
      PM/Found9/FromStar10.lean). Those are assumptions of the proof for every p, not of each
      instance: an instance whose two sides are the same proposition, as for p = (∃u) . χu above, is
      Id and needs neither. ✱9·13 and ✱9·1 alone do not reach it as they do under B. With p = (u) . χu
      and φ elementary it is (x) : (u) . χu ∨ φx . ⊃ : (u) : (x) . χu ∨ φx, and ✱9·08 asks for the x
      of the antecedent before the consequent's x has been introduced. Whether ✱9's primitive
      propositions (with ✱8·13 in C, Switch in L) prove it for every p without `Rep` is not settled.
      **[MEAS]**
    - B: from the primitive propositions (`distrib_convention`). The definitions put every universal
      quantifier of the consequent first, then ✱9·1 chooses the antecedent's x.
    - With the prenex Switch: `distrib_switch`.
  - ✱10·01, "in either case we have ⊢ : (∃x) . φx . ≡ . ∼(x) . ∼φx" **[DOC] p. 145**, for elementary φ
    (`f10_01`), under every reading; in L its four quantifiers come out in the order ✱9·yy and ✱9·zz
    give, (x) : (x′) : (∃y) : (∃y′), and the proof takes them so (`f10_01_pre`).

  The general ✱10·1 rests, as printed and under B, on one lemma (`ai`): if Y is X with some leading
  universal quantifiers turned into real variables, then ⊢ X ⊃ Y. It is proved by induction on X from
  ✱9·13, ✱9·1 (for a φ with apparent variables) and Id for elementary propositions, once for each
  definition of ∨ (`ai_printed`, `ai_convention`). In L, Id for every proposition is proved without
  Switch (`idt_plus`) and ✱9·2 with it (`inst_plus`); `ai` itself is stated for A, C and B. **[MEAS]**

## 6. The agreement

**Theorem `PM.F9.star9_iff_star10`** (PM/Found9/Equiv.lean): for every system `S`, every reading `R`
and every ✱10 formula q, `QThm S q ↔ Thm9 S R (q.toF9 R.defs)`. It assumes that every type has a
variable (`hV`) and `Rep S R`. **[MEAS]** No axioms.

- **✱9 ⊆ ✱10, unconditional apart from `hV`** (`thm9_toQ`), under every reading. Every ✱9 theorem,
  written with ✱10's primitive ideas, is a ✱10 theorem in the same `S`. ✱10 proves each of ✱9's prenex
  moves (✱10·2, ✱10·252, ✱10·253, ✱10·36): every way of taking the quantifiers of a disjunction to the
  front (`toQ_merge`), so every reading's definitions of ∨; a step of ✱8·13 (`exchStep_q10`: before and
  after it the proposition is a merge of the same two parts, and each merge is, in ✱10, their
  disjunction); a step of Switch (`switchStep_q10`); and the prenex Switch (`switch_q10`). Its own
  ✱9·1 and ✱9·11 (PM/Star10.lean) are reused. **[MEAS]**
- **✱10 ⊆ ✱9, given `Rep` and `hV`** (`qthm_toF9`), under every reading. Here `Rep S R` is
  ✱1·2–✱1·6 for every ✱9 proposition under R: the conclusion PM draws on p. 142 ("the propositions of
  ✱1—✱5 hold when p, q, r are replaced by propositions containing any number of apparent variables").
  Given it and a variable of every type, every primitive of the ✱10 system holds in ✱9:
  - ✱1·1–✱1·6;
  - ✱10·1 and ✱10·11 (without `Rep`; in L ✱10·1 uses Switch, in C it uses no rule);
  - ✱10·12 (`Rep.distrib`; under B and with the prenex Switch also without `Rep`, §5);
  - the same gated rules.

  So, by induction on the derivation, every ✱10 theorem does. **[MEAS]**
- **`Rep` and the prenex Switch** (PM/Found9/RepPrenex.lean) **[MEAS]**. In every system and under
  every reading R, given a variable of every type, `Rep S R` holds exactly when the prenex Switch is
  admissible in R: whenever X and Y are two prenex forms of one expression, ⊢ X gives ⊢ Y
  (`rep_iff_prenexAdm`). No axioms.
  - From the prenex Switch, admissible in R, to `Rep` (`rep_of_prenexAdm`), by induction on the
    propositions put for p, q and r, one letter at a time, as PM's "mere repetition" replaces one
    letter after another. Each occurrence of a letter in the expression of ✱1·k stands under ∼ and ∨
    only, and its quantifier, taken to the front, gives a prenex form of the expression. In
    ✱1·3–✱1·6 each letter occurs once positively and once negatively, except p in ✱1·3, which occurs
    once, positively: ✱9·13 takes the universal quantifier of the two occurrences, ✱9·1 and ✱9·12
    give the existential one its variable, and what is left is ✱1·k with φx in place of the letter,
    which the induction gives. An existential p in ✱1·3 is given a variable of its type, the one use
    of the assumption in this direction. In ✱1·2, p ∨ p . ⊃ . p, for (x) . φx ✱9·13 takes the
    consequent's (x) and the antecedent's two (∃x) take its variable; for (∃x) . φx, ✱9·11 and ✱9·13
    give it without the induction. A step of the prenex Switch, admissible by assumption, takes each
    prenex form reached to the proposition the reading's definitions make of the expression.
  - From `Rep` to the prenex Switch (`prenexAdm_of_rep`): a ✱9 theorem is a ✱10 theorem
    (`thm9_toQ`), in ✱10 any two prenex forms of one expression are equivalent (`switch_q10`), and
    given `Rep` the ✱9 proposition for which the other form stands is a ✱9 theorem (`qthm_toF9`) that
    implies it (`Rep.back`).
  - **With the prenex Switch** (R5), under each choice of definitions for ∨, `Rep` holds, given a variable of
    every type (`rep_prenex`), so there the agreement of the two methods needs only that assumption
    (`star9_iff_star10_prenex`).
- **Under A, C, L and B, `Rep` is not proved, and nothing here refutes it.** In every system, given a
  variable of every type, it holds in C exactly when C proves every theorem of the definitions as
  printed with the prenex Switch (`rep_russell_iff`; every theorem of C is one of them,
  `Thm9.russell_toPrenex`), and in A, L and B exactly when the reading proves every theorem of its
  own definitions with the prenex Switch (`rep_iff_ofPrenex`). Whether any of the four does is open
  (§8, questions 1 and 7). PM's ✱9·3–✱9·521 each treat one quantified letter, with φ elementary; the
  last group, ✱9·5–✱9·521, has the disjunctions in the order of ✱2·38, not in the order of ✱1·6
  that `Rep` states, and our reconstruction of ✱9·33 takes a variable of φ's argument type (§5).
  Under A, ✱9·31 is derived by another route than PM's (§5). §7 reports, for each reading, which
  instances of ✱1·2–✱1·6 in the order `Rep` states are proved when each of p, q, r is elementary or
  has one apparent variable, several letters replaced at once included. With drinkers (§7) all of them
  are proved under A, in C and in L, given a variable of every type: `Rep` restricted to such letters
  holds there (`RepOneVar`; `rep_oneVar_printed`, `rep_oneVar_plus`, PM/Found9/RepOneVar.lean). Given
  a variable of every type, for each of A, C and L and each of the 70 expressions with at least one
  quantified letter, that reading proves the prenex form its own definitions give the expression. In
  that reading, a pair with this form second therefore satisfies the implication required by
  `PrenexAdm`, the admissibility of the prenex Switch.
  `Rep` for B gives `Rep` with the prenex Switch without a variable of every type (`Rep.toSwitch`).
  Beyond one apparent variable per letter, PM's "mere repetition" is not shown to carry over to these
  readings: the induction above takes each prenex form it reaches to the proposition the reading's
  definitions make by a step of the prenex Switch, which none of the four has as a rule and which is
  not shown admissible in any of them. **[EST]** The definitions put the quantifiers of a compound
  proposition in orders that PM's proofs do not have, and moving them without the prenex Switch seems
  to take modus ponens through propositions of the same size. Given a variable of every type, a proof
  of `Rep` in one of these readings is a proof that the prenex Switch is admissible there
  (`rep_iff_prenexAdm`). It could come from a normal-form theorem for the reading's derivations, in
  the style of Herbrand's work on quantification theory, or from a completeness theorem: Landini
  proves ✱9+ complete for first-order logic without identity (2000, §5) **[DOC]**, which, if its proof
  carries over to the Switch side condition used in reading L (`Sep`, R3), gives `Rep`'s first-order
  instances in L.
  Completeness of C is proved for the expressions whose universal quantifiers come before their
  existential ones (§11), which does not give `Rep`; one step of ✱8·13 takes some expressions from
  that class to expressions outside it (the drinker, given a variable of every type,
  `drinker_russell`), and beyond it completeness is
  ours to prove in general, with Landini's proof, not formalized here, as prior work
  ([ROADMAP.md](ROADMAP.md)).
- **`Rep` under each reading.** `Rep` states a different proposition under each choice of definitions for ∨.
  **[MEAS]** The proofs counted in §7 give the following totals, including the separate derivations
  of ✱1·2 `x`; the first five are those of PM/Found9/Simul.lean, the last the proofs with
  drinkers:
  - 51 of the 70 one-variable combinations under A (✱1·2 `x`, which is ✱9·31, by its derivation by
    another route, §5);
  - 65 in C (51 without ✱8·13, the same as A's, and 14 with it);
  - 63 in L (49 without Switch, 14 with it);
  - 67 under B;
  - all 70 with the prenex Switch, given a variable of every type, which under the same assumption
    also has `Rep` itself (`rep_prenex`);
  - with drinkers (§7), given a variable of every type, all 70 under A, in C (without ✱8·13) and in
    L (`rep_oneVar_printed`, `rep_oneVar_plus`); under B, the 67 above.

  **[EST]** It is no less plausible under A: its instances are valid in every structure in which every
  type has a value, and the readings differ only in the order of independent quantifiers.
- **Individuals.** `hV` cannot be dropped (`thm9_unsound_empty`, every reading). In a structure with
  no individuals, take ✱9·1 for φf = (w) . Pw, f a function of individuals (the empty table exists),
  w an individual. ✱9·01 and ✱9·05 put (∃w) at the front, and the proposition is false there; ✱10's
  method is sound in that structure. **[MEAS]** So ✱9's method, unlike ✱10's, presupposes an
  individual through its definitions, not only through proofs that take a real variable
  (docs/STAR9_DESIGN.md §4).
- **Soundness and consistency of ✱9** (`thm9_sound`, `consistent9`), under every reading, ✱8·13,
  Switch and the prenex Switch included: every ✱9 theorem is true in every structure with abstraction
  (`QModel`) that has an individual, and at the variables of `twoModel` the letter p is not a ✱9
  theorem. **[MEAS]** No axioms.
- **Neither rule is a general exchange** (`exch_not_general`, `switch_not_general`). Neither C nor L
  asserts (x) : (∃y) . R(x, y) : ⊃ : (∃y) : (x) . R(x, y): it is false where R is identity on two
  individuals. **[MEAS]**
- **The side condition needs a restriction** (`switch_wide_unsound`). Take
  A = (z) . R(x, z) ∨ ∼R(y, z): its ∨ has every free x on one side and every free y on the other, as
  the sentence of Switch quoted from Landini's p. 64 asks and Russell's ("all occurrences of x are
  separated from all occurrences of y by a certain stroke") admits, but the quantified z occurs on both
  sides. (x) : (∃y) . A is a theorem under every reading (y the x, ✱2·11); read with the wording
  alone, Switch, or ✱8·13, would
  give (∃y) : (x) . A, false where R is identity on two individuals (take z the y and x the
  other). So `Sep` asks each quantifier of A to bind a variable of one side only, and does not hold for
  this A. **[MEAS]** The rest of Landini's paper states no condition on A's other quantifiers, and his own
  use of the rule with a further quantifier after the two exchanged (p. 66, the proof of T2.1, line 5)
  satisfies the restriction. This is about the rule as formalized here; it makes no claim about
  Landini's rule as he uses it.

## 7. p. 142 for one apparent variable per letter (PM/Found9/Simul.lean and SimulDrinker.lean)

- Each of p, q, r in ✱1·2–✱1·6 is an elementary proposition, (x) . φx or (∃x) . φx with φ elementary:
  70 combinations besides the five all-elementary ones. Each theorem states the proposition that a reading's
  definitions make of the expression of ✱1·k (`e1_2` … `e1_6`).
- The tactic `search9` uses only what ✱9·3–✱9·521 use:
  - ✱9·13 for each leading (x);
  - ✱9·1 for each leading (∃x), the real variable found by unification, or the given one where
    nothing else is at hand (as in ✱9·33; `t1_3` takes a variable of every type);
  - an instance of ✱1·2–✱1·6 for the elementary matrix.

  In C, `search9r` may also take a step of ✱8·13 backwards: to prove (∃y) : (x) . Z it proves
  (x) : (∃y) . Z, where Z is a merge of a part with x and a part with y (`exchL`, `exchR`; the parts are
  proposed by `merge_split`), or it exchanges two leading existential quantifiers whose variables the
  ∨ separates (`exchEL`, `exchER`). In L, `search9s` does the same with Switch (`switchL`, `switchR`),
  and exchanges two leading existential quantifiers with one step of Switch (`exSwap`). Each tries
  every step without the rule first, so a combination proved without the rule is proved without it.
- **[MEAS] A, as printed: 51 cases covered in `Simul.lean`**, counting ✱1·2 `x`, which is ✱9·31, by
  its derivation by another route (§5); 50 are found by the search itself. Not covered by the search
  (forms of p, q, r: `a` (x) . φx, `x` (∃x) . φx, `e` elementary):
  - ✱1·3 `aa`;
  - ✱1·4 `aa`, `xx`;
  - ✱1·5 `aaa`, `aae`, `aax`, `axa`, `xxa`, `xxe`, `xxx`;
  - ✱1·6 `aaa`, `aea`, `axa`, `axe`, `axx`, `xea`, `xxa`, `xxe`, `xxx`.

  In each, the definitions put an existential quantifier before a later universal one of the same
  type, and the search gives each (∃) a variable already introduced. For ✱1·3 `aa`: "p ∨ q" is
  (x) : (y) . φx ∨ ψy, and "q . ⊃ . p ∨ q" is
  (x) : (∃y′) : (y) . ∼ψy′ ∨ φx ∨ ψy (✱9·08), so y′ is chosen before y.
- **[MEAS] C, as printed + ✱8·13: 65 cases covered in `Simul.lean`**: A's 51 without ✱8·13 (✱1·2
  `x`, which is ✱9·31, by its derivation without the rule), and 14 with it (1 or 2 steps each: 15
  exchanges of (x)(∃y), 3 of (∃x)(∃y)). Not covered by the search: ✱1·5 `axa`; ✱1·6 `aaa`, `axa`, `axx`, `xxx`.
  In ✱1·5 `axa`, for the search, the order of the quantifiers is a cycle: the antecedent's ∃ for r
  must precede its ∀ for q, that ∀ must precede the consequent's ∃ for q, which precedes its ∀ for r,
  which must precede the antecedent's ∃ for r. **[EST]** Breaking it by ✱8·13 needs an exchange at a
  connective inside one side, whose remaining quantifiers bind variables outside both of its sides,
  which `Sep` does not admit (§4); we have not analysed the four of ✱1·6 one by one. All five are
  proved in C without ✱8·13, with drinkers, given a variable of every type (below).
- **[MEAS] L, ✱9+: 63 cases covered in `Simul.lean`**, 49 without Switch (✱1·2 `x` by the derivation
  of ✱9·31 without it) and 14 with it (1 to 3 steps each). Not covered by the search:
  C's five, and ✱1·6 `xae`, `xax`, which A and C prove and which are different propositions in L
  (✱9·zz takes the sides' existential quantifiers out in pairs). The search's details per combination
  are in [STAR9_READINGS.md](STAR9_READINGS.md).
- **[MEAS] B, the alternative convention: 67 cases covered in `Simul.lean`** (66 found by the search
  itself, ✱1·2 `x` by ✱9·31). The three left are ✱1·6 `axa`, `axe`, `axx`. Here the order of (x) and (∃y) in
  p ∨ q is fixed by ✱9·07 under each choice of definitions. As an antecedent, p ∨ q becomes (∃x) : (y); with r
  elementary the whole is "(x′) : (∃y′) : (∃x) : (y)" over the matrix, and the (∃y′) from ∼(q ⊃ r)
  comes before the later (y). In all three cases the search, which gives each (∃) a variable already
  introduced, chooses the existential witness for q before it introduces the universal variable for
  q, and it finds no proof of its shape. Whether a longer derivation proves any of the three is open
  (§8, question 2).
- **[MEAS] With drinkers (PM/Found9/SimulDrinker.lean): 70 under A, 70 in C, 70 in L**, given a
  variable of every type. The search `search9d` (PM/Found9/DrinkerTactic.lean) adds to the steps of
  `search9` ✱9·12 with a drinker as the premiss: (∃c) g (c′) . χc ⊃ χc′, χ the function of one of the
  letters or its negation, g the kinds and types of the quantifiers between a leading (∃y) and a later
  (y′) of the same type. The drinker is a theorem, in every system, given a variable of every type,
  for every elementary function χ and every list g of quantifiers that bind no variable
  (PM/Found9/Drinker.lean): under the definitions as printed with any rule, from ✱9·1 for the function
  constant at (w) : (u₁) … (uₙ) . χw, with ✱9·12, by induction on the universal quantifiers of g
  (`drinker9_printed`); in ✱9+, from g (c′) : (∃c) . χc ⊃ χc′ by steps of ✱8·13 that take (∃c) to the
  front, each derivable in ✱9+ (`exch_plus`; the step (x)(∃y) to (∃y)(x) is Switch)
  (`drinker9_plus`). The definitions put the negated drinker's (c) before (∃y), each of its
  quantifiers between with the one it is matched with, and its (∃c′) after (y′): y takes the value of
  c, c′ that of y′, and the matrix gains the disjunct ∼(χc ⊃ χy′), with which the search closes it by
  an elementary tautology.
  Under A's definitions, which C shares, 19 combinations take one or two drinkers and none uses ✱8·13,
  so in C the 14 that `search9r` takes with ✱8·13 and the 5 it leaves are proved without it; in L, 7
  take one or two drinkers, whose proof uses Switch (`PrintedDrinker.t1_2` …,
  `WithSwitchDrinker.t1_2` …; STAR9_READINGS.md lists them). As `Rep` restricted to such letters:
  `rep_oneVar_printed` (A, C) and `rep_oneVar_plus` (L). Under B the drinker step is not used: the
  convention takes out every quantifier of the negated premiss before the conclusion's first existential
  one (STAR9_READINGS.md, Notes), and the three combinations of ✱1·6 stay open there.
- **[MEAS] With the prenex Switch (R5): 70 proved**, given a variable of every type, which only
  `PrenexSwitch.t1_3` uses. The prenex Switch takes each to the prenex form of its expression with the
  universal quantifiers out as early as possible (`PE.readU`). There every (∃) comes after the
  (x)s, and the search succeeds; ✱1·2 `x` is ✱9·31 with the prenex Switch.
- The cases the searches leave under A, C and L are proved with drinkers, given a variable of every
  type (above), by modus ponens with a drinker as the premiss. Under A and in C the drinker is derived
  from ✱9·1 for a function that contains apparent variables, the kind of route by which ✱9·31 is
  derived under A (§5), and no step of ✱8·13 is used; in L it is derived with Switch
  (`drinker9_plus`). Under B, whether ✱9's primitives prove the three cases of ✱1·6
  left by the search is not settled. Completeness of C is proved only for the expressions whose
  universal quantifiers come before their existential ones (§11), a class that does not contain these
  cases (each puts an existential quantifier before a universal one, and its φ is any elementary
  function, not a finite expression); the drinker proofs do not use it.

## 8. Open questions

1. `Rep` (§6): prove it, refute it, or leave the agreement conditional, under each reading. *As it
   stands:* with the prenex Switch, under each choice of definitions for ∨, `Rep` is proved, given a variable of
   every type (`rep_prenex`), and there the agreement needs only that assumption
   (`star9_iff_star10_prenex`). Under A, C, L and B the agreement (`star9_iff_star10`) assumes both
   `Rep` for the reading and a variable of every type. Given a variable of every type, `Rep` holds
   exactly when the prenex Switch is admissible in the reading (`rep_iff_prenexAdm`); that is open
   under all four, and question 7 asks it for C and ✱9+. [ROADMAP.md](ROADMAP.md) lists a normal-form
   proof of `Rep` without naming a reading, with Landini's completeness proof for ✱9+ (§10) as prior
   work. It also lists the completeness of C, which is proved for one class of expressions (§11 and
   §8, question 9). For letters with at most one apparent variable each, `Rep` restricted to them
   holds under A, in C and in L, given a variable of every type (`RepOneVar`, §6, §7).
2. Under A, the 19 cases of §7 (✱9·31 is derived, by another route, §5); in C, the 5 cases; in L, the
   7; under B, the 3 cases of
   ✱1·6: do ✱9's primitives (with the reading's rule) prove them? Under B, a proof of underivability for
   any of the three would refute the corresponding instance of PM's claim on p. 142 under B's
   alternative convention. *As it stands:* under A, in C
   and in L, all are proved with drinkers, given a variable of every type (§7; in C without ✱8·13), so
   for one apparent variable per letter, with φ elementary, ✱1·2–✱1·6 hold under A, C and L with every
   letter so replaced, simultaneously, given that assumption (`RepOneVar`); that the propositions of
   ✱2–✱5 hold for such letters (A28) is not shown. Under B, the 3 cases are open
   ([PM_CLAIMS.md](PM_CLAIMS.md), A10, A28, partly checked).
3. One step of PM's proof of ✱9·31, cited as definitional, is not a definitional rewrite under the
   definitions as printed (§3; Landini 2000, §4). *As it stands:* repaired with Russell's ✱8·13, which
   he printed for the second edition's ✱8, carried over to ✱9 in a form of our own (C, R1; the idea is
   Landini's, §10); Landini's ✱9+ is kept as
   a checked variant (L, R3). A is kept and its results are reported beside the others; B is kept as
   a cross-check (R4) ([STAR9_READINGS.md](STAR9_READINGS.md)).
4. ✱8·13 and Switch as formalized (§4): their connective is the one that joins the two parts.
   Russell admits a stroke that is not the principal one (p. xxvi) and the sentence of Switch on
   Landini's p. 64 a connective deeper inside A. The cases of §7 that the searches leave in C and L are
   proved without it, with drinkers, given a variable of every type (§7). *As it
   stands:* not formalized; its derivation in ✱10 needs a normal form for formulas with one
   occurrence of a subformula.
5. Two quantifiers of the same kind (§3): A, C and B take the left side's quantifier first, as ✱8 of
   the second edition orders the elimination and the Introduction defines it (1910 p. 49; second
   edition p. 47; R2); L has ✱9·yy and ✱9·zz (R3).
   *As it stands:* each reading's choice is pinned, and the results of each are measured.
6. Do C and L prove the same expressions, each in the order its definitions give? *As it stands:*
   each rule is derivable in the other's system (`switch_russell`, `exch_plus`); whether the theorems
   correspond is open.
7. Is the prenex Switch (R5) admissible in C or in ✱9+: whenever X and Y are two prenex forms of one
   expression, does ⊢ X give ⊢ Y (`PrenexAdm`)? That is the sense in which ✱8·13 and Switch are each
   derivable in the other's system (`switch_russell`, `exch_plus`; question 6), and the sense of
   "derives" where the repository asks whether C or ✱9+ derives the prenex Switch. *As it stands:*
   open; a step of ✱8·13 or of Switch at the front is one of its steps (`exch_here_prenex`,
   `switch_here_prenex`), and every theorem of C is a theorem with it (`Thm9.russell_toPrenex`); the
   converse is not shown. In each system, it is admissible in C exactly when the converse holds
   (`prenexAdm_russell_iff`), and in ✱9+ exactly when L proves every theorem of its own definitions
   with the prenex Switch (`prenexAdm_iff`). Given a variable of every type, it is admissible in a
   reading exactly when `Rep` holds there (`rep_iff_prenexAdm`; `rep_russell_iff`,
   `rep_iff_ofPrenex`). So, given that assumption, this question for C and for ✱9+ is question 1 for
   those readings. For each of C and L, that reading proves its own prenex form of each of the 70
   expressions of ✱1·2–✱1·6 with at most one apparent variable per letter and at least one quantified
   letter, given that assumption (§6, §7).
8. ✱9's comprehension rule takes a ✱10 formula, because the styles of predicativity (`PM/Pred/`) are
   written for ✱10's formulas (§4). *As it stands:* kept; a style written for ✱9's propositions would
   let the rule take a ✱9 function directly.

9. Is C complete for every expression, in the structures without abstraction (§11)? *As it stands:*
   proved for the expressions whose universal quantifiers come before their existential ones, without
   ✱8·13. Some expressions with an existential quantifier before a universal one are theorems of C by
   that theorem and one step of ✱8·13: the drinker, (∃x) : (y) . Px ⊃ Py, P a predicate letter, x and
   y individuals, given a variable of every type (`drinker_russell`, §11). Under A, without ✱8·13, the
   drinker is a theorem given only an individual variable, by another route (`drinker_printed`, §11), and so
   is the drinker with any list of intervening quantifiers whose bound variables do not occur in the matrix,
   for every elementary function, given a variable of every type (`drinker9_printed`, §7). For the expressions
   with an existential quantifier before a universal one, completeness of C is open in general, with
   Landini's completeness proof for ✱9+ (§10) as prior work.

## 9. Measurements

The measurements below are for release 3.0.0.

- Files: PM/Found9/*.lean (5928 lines with PM/Found9.lean), data/star9f_ledger.json; PM.lean imports
  PM/Found9.lean. No file of ✱10's foundation was changed for it. **[MEAS]**
- Checking time of each PM/Found9 file alone (`lake env lean`, Lean 4.34.1; two runs each, on the
  files of this release): PM/Found9/SimulDrinker.lean, the slowest, 25.9 s to 27.1 s, its search
  trying a drinker at existential quantifiers; PM/Found9/Simul.lean 11.2 s to 11.5 s, searching five
  readings; the others under 2 s; the three files of §11 0.6 s to 1.0 s each (0.58 s to 1.02 s),
  PM/Found9/RepPrenex.lean 0.5 s, Drinker.lean 0.5 s, DrinkerTactic.lean 1.6 s and RepOneVar.lean
  1.0 s. **[MEAS]**
- `AllAxioms.lean`: 40 declarations use an axiom. The 14 axiom users in ✱9's syntax are `injEq`
  lemmas generated for the following types; `EExpr` and `PExpr` (PM/Found9/Expr.lean) are declared
  without them:
  - `EF` (5), `PF` (3);
  - `PE` (5) and `Reading` (1), new with the readings.

  No theorem of PM/Found9 uses an axiom. The meta code of PM/Found9/SearchTactic.lean and
  PM/Found9/DrinkerTactic.lean is outside the `PM` namespace and is part of no proof; the proof terms
  that `search9d` builds are checked by the kernel like every other. **[MEAS]**
- `AxiomCheck.lean` prints every public theorem of PM/Found9 (its generator globs every file under
  PM/, and reads `mutual` blocks and `_root_` names); each reports "does not depend on any axioms".
  **[MEAS]**
- `Checks/LedgerCheck.lean`, check 3, checks data/star9f_ledger.json against the proofs: every ✱9
  proposition, ✱2–✱5 theorem (through `elift`) and primitive of `Thm9` a row's proof uses is listed in
  the row, and every proposition the row claims as used is used by the proof of one of its readings
  (✱9·12 and ✱1·11 where `Thm9.mp` is applied; ✱9·01–✱9·08 where the reading's ∼ or ∨ is referenced).
  36 rows, 0 disagreements, none open. The 7 rows of ✱9·14, ✱9·15, ✱9·131, ✱9·6–✱9·63 have
  no declaration. **[MEAS]**
- `Checks/Star9Readings.lean` and `tests/test_star9_readings.py`: the results of each reading, read
  from the statements; the 48 lines of PM/Found9/Star9.lean that cite a definition; and where C uses ✱8·13 and
  L uses Switch (STAR9_READINGS.md, "Where the exchange rule is used"). **[MEAS]**
- RedCheck and StyleCheck count 770 PM propositions: the 582 declarations `PM.q…` numbered from ✱9
  to ✱25 (`q9…` to `q25…`) and the 188 lifted ✱2–✱5 declarations `PM.QL.t…`. The `PM.F9.f…`
  declarations fall outside that count. **[MEAS]**

## 10. ✱8·13 of the second edition, and Landini (2000)

**✱8 of the second edition.** *Principia Mathematica*, second edition (1925), Vol. I, read in a 1963
impression (Internet Archive item principia-mathematica_l2o7Ic0GMLeSLqcPnq, described as a
photographic reprint of the 1925 text; documented there, not checked by us against a 1925 printing).
**[DOC]**

- ✱8 replaces ✱9: "This chapter is to replace ✱9 of the text" (Appendix A, p. 635, footnote, page
  image); "The new chapter ✱8 (given in Appendix A) should replace ✱9 in Principia Mathematica"
  (Introduction to the Second Edition, p. xxv, text layer). It is built on the stroke, with ✱8·01–✱8·013
  for taking a quantifier out of one side, the rule that the left side is eliminated first (p. 635,
  page image; R2), and the primitive propositions ✱8·1, ✱8·11, ✱8·12, ✱8·13 (p. 636).
- ✱8·13, verbatim (p. 636, page image): "If all occurrences of x are separated from all occurrences of
  y by a certain stroke, we can change the order of x and y in the prefix, i.e. we can replace
  "(y) : (∃x) . φx | ψy" by "(∃x) : (y) . φx | ψy" and vice versa. Pp". On the same page: "We assume
  the legitimacy of this interchange by a primitive proposition, and in practice arrange to have all
  the ∃-prefixes as far to the right as possible, because this facilitates proofs." And p. xxv (text
  layer): "The order of the variables in the prefix is indifferent whenever the occurrences of one
  variable are all on one side of a certain stroke, while those of the other are all on the other side
  of it."
- Reading C carries ✱8·13 over to ✱9 (§4, R1). Russell printed it for the system that replaces ✱9;
  we do not claim that ✱9 intended it. In *Russell's Hidden Substitutional Theory*
  (Oxford University Press, 1998) Landini adds the rule Switch to ✱9 as "absent and needed" (p. 282), and
  notes that "Such a rule does occur in Appendix A of the 1925 second edition" (p. 220, n. 18). In 2005 he
  names ✱8·13: "A rule akin to ✱8.13 for switching quantifiers needs to be added to ✱9 to complete the system"
  (G. Landini, "Quantification Theory in ✱8 of *Principia Mathematica* and the Empty Domain", *History and
  Philosophy of Logic* 26(1) (2005), 47–59, p. 54, doi:10.1080/0144534042000271148). His encyclopedia entry,
  "Bertrand Russell: Logic" (*Internet Encyclopedia of Philosophy*, <https://iep.utm.edu/russ-log/>, §§2–3),
  sets out ✱9 with "the rule Switch from section ✱8" added, and says of ✱8·13: "We have borrowed it on behalf
  of Principia Mathematica's system ✱9 since it is clearly intended there". What is ours is the statement of
  the rule in reading C, in which the separating connective is the ∨ that joins the matrices of the two parts
  and each further quantifier binds a variable of one part only (§4), and what is proved about it in Lean. A
  connective of ✱9 in place of the stroke, and variables with type indices, are already in Landini's 1998
  statement of Switch for ✱9 (p. 282). That the two quantifiers may be of any kinds is our reading of "we can
  change the order of x and y in the prefix" and of the sentence of p. xxv quoted above; the one case that
  ✱8·13 writes out is a (y) and an (∃x). ✱8 itself (the stroke, its
  definitions and its other primitive propositions) is not formalized.

**Landini (2000).** G. Landini, "Quantification Theory in ✱9 of *Principia Mathematica*", *History and
Philosophy of Logic* 21(1) (2000), 57–77, doi:10.1080/01445340050044646. Read in full;
short quotations only. Landini cites PM by the pages of the second edition (Cambridge, 1962). **[DOC]**

- **The flaw is his.** §4, "The flaw of Principia's ✱9" (pp. 63–64): "Unique among all the
  demonstrations of ✱9, this one [✱9·31] misapplies the definition ✱9.03." He finds two
  misapplications, repairs one, and says the other cannot be repaired the same way (§5 above relates
  his lines to PM's). The step of ✱9·31 that this repository's checks flag is his 4→5.
- **✱9+ is his.** The system ✱9+ (p. 64): ✱9's language and rules with the two definitions ✱9.yy and
  ✱9.zz and the rule Switch, quoted in §3 and §4. He says Whitehead and Russell "anticipated the need
  of ✱9.yy in their introduction to the first edition" (p. 47, his page, which is the second
  edition's; 1910 p. 49), that "Without ✱9.yy and ✱9.zz, however, definitions dfs(P)p would be
  ambiguous", and that Russell "misconstrued definitions dfs(P)p and applied them to cases where p
  contains quantifiers". In this article he does not say that ✱9 intended Switch; in his encyclopedia entry
  (above) he says of ✱8·13, which he borrows for ✱9, that "it is clearly intended there". Reading L is his
  ✱9+, formalized with the points of §4 (R3).
- **Completeness.** §5 (pp. 64–75) proves ✱9+ semantically complete for predicate logic without
  identity, through a Russellian prenex normal form, with derived rules (among them dr(S*), the
  converse of Switch, from Switch, his T1 and MP2) and theorem schemata T1–T12. Section 11 proves the
  completeness of C for its class by Herbrand's theorem. Landini's proof is prior work for extending
  it beyond that class, for `Rep` and for the open cases (§6–§8); not formalized here.
- **✱8 of the second edition, as he quotes it** (§6, pp. 75–76): "a stronger inference rule for
  switching quantifiers: Rule(✱8.13) From B[(x)(∃y)Axy] infer B[(∃y)(x)Axy], and vice versa, provided
  that every free occurrence of x in A is on one side and every free occurrence of y in A is on the
  other side of a stroke." Landini: "This suggests that Russell himself had noticed the flaw of the
  original ✱9." His paraphrase agrees with the rule as printed (quoted above).
- **What this repository adds** **[MEAS]**: a machine-checked confirmation of the flaw (of the 48
  lines of the Lean proofs that cite a definition, counted by the kind of proof (27 in PM's printed
  demonstrations, 20 in our reconstructions of hints, 1 in ✱10·01), the definitional part checks
  under the definitions as printed on 47, on 4 after the rule ✱9·1 or ✱9·13 cited with it; the one
  where it does not is PM's line (4) of ✱9·31, `f9_31_step`); formalizations of ✱9 with
  ✱8·13 carried over and of ✱9+, each rule derived in ✱10 and shown sound, and each derivable in the other's
  system; the measured use of each rule (one step of PM's proofs in both; ✱10·1 for every function in L
  only; 14 of the 70 combinations of p. 142 in each, by the searches of §7, and in L the 7 that its
  search leaves, with drinkers); the coverage of p. 142 for one apparent variable per letter under
  each reading, all 70 under A, in C without ✱8·13 and in L with drinkers, given a variable of every
  type (§7); and the finding that the side condition, as worded in ✱8·13 and in
  the sentence of Switch quoted from Landini's p. 64, needs a restriction on the quantifiers of A to be
  sound as formalized here (`switch_wide_unsound`, §6).
- G. Landini, "Will the real *Principia Mathematica* please stand up? Reflections on the formal logic
  of the *Principia*", in R. Monk and A. Palmer (eds.), *Bertrand Russell and the Origins of Analytical
  Philosophy* (Thoemmes, 1996), pp. 314–315, is reported to add the same definitions and Switch. Not
  read here.

## 11. Completeness for the expressions with the universal quantifiers first

- **Expressions and structures** **[MEAS]** (PM/Found9/Expr.lean, PM/Found9/Completeness.lean). A
  ✱9 proposition is written out as finite data with named variables (`PExpr`): quantifiers in front,
  each binding a variable of a given type, over an elementary expression; at values of its real
  variables in any family of variables it stands for a proposition `PF` (`PExpr.den`). It is *true in
  every structure* (`PExpr.Valid`) when that proposition, read with ✱10's primitive ideas as
  `thm9_sound` reads it, is true under every assignment to its variables in every structure without
  abstraction (`QStruct`: at each type a set of values, with application and a quantifier;
  `PExpr.valid_iff`). Such a structure need not have abstraction, and every `QModel` gives one by
  forgetting it. Since every variable is given a value, only structures in which every type has one
  count.
- **The theorem** **[MEAS]**. An expression whose universal quantifiers all come before its existential
  ones (`PExpr.isAE`), its variables of any types, that is true in every structure, stands for a
  theorem of C under every assignment to its real variables, in every system and every family of
  variables (`complete_AE_russell`; an assignment gives a value to every variable of every type,
  `Env V`, so at a family with an empty type there is none and it says nothing). ✱8·13 is not used,
  so the same holds under A (`complete_AE_printed`; with any rule of the reading,
  `complete_AE_printed_any`). Every declaration of the three files is axiom-free.
- **The proof** **[MEAS]**. ✱9·13 takes the universal quantifiers. For the existential part,
  Herbrand's theorem needs no function symbol: if every structure makes it true, so does the
  structure whose values at every type are finitely many names and whose atoms and applications are
  true as an assignment of truth values says (`valR`, `valAp1`, `valAp2`, `valA`), so every such
  assignment makes one of finitely many instances true (`PExpr.anyv_insts`). Their elementary
  disjunction, closed by ∼(p ∨ ∼p), is then a ✱9 theorem (`tauto_complete`: a decision procedure
  using elementary ✱1 inferences and tautologies proved by `complete`), and ✱9·1, ✱9·11, ✱9·12 and
  ✱9·13 take it back to the proposition (`herbrand_printed_any`, PM/Found9/Herbrand.lean): each
  instance after the first is absorbed by ✱9·11, the definitions as printed putting each existential
  quantifier of a consequent after the universal quantifier of the antecedent, whose value it can
  take (✱9·07); ✱9·11 gives the first of them two values, that one and the one that leads to the
  instance.
- **The converse** **[MEAS]**. In the system without comprehension and without ✱12·1, under every
  reading, a ✱9 theorem at the variables of a structure every type of which has a value is true there
  (`thm9_sound_struct`). So for this class an expression is true in every structure exactly when it
  stands, at the variables of every structure, for a theorem of A and C (the definitions as printed,
  any rule) in every system without comprehension and ✱12·1 (`valid_iff_AE`).
- **Which structures** **[MEAS]**. `thm9_sound` uses `QModel`, which has at every type of functions a
  value for every Boolean function of the arguments. (∃f) . f!x, f a predicative function of
  individuals, is true in every one and is in the class, and it is not a theorem of the system without
  comprehension and without ✱12·1 at the variables of a structure with one value at each type
  (`unitStruct`, `fnEx_models_not_thm9`). So for that system "every expression true in every structure
  is a theorem" is false for the structures of `thm9_sound`; it is stated for the structures without
  abstraction.
- **With one step of ✱8·13** **[MEAS]**. (y) : (∃x) . ∼Px ∨ Py, P a predicate letter, x and y
  individuals, is in the class and true in every structure (`drinkerAE`, `drinkerAE_valid`), so it is a
  theorem of C. One step of ✱8·13 exchanges its two quantifiers, which the ∨ separates (x occurs only
  in ∼Px, y only in Py), and gives the drinker, (∃x) : (y) . Px ⊃ Py, a theorem of C in every system
  and every family of variables given a variable of every type (`drinker_russell`, axiom-free). So C
  proves some expressions with an existential quantifier before a universal one.
- **The drinker in A** **[MEAS]**. Under A, without ✱8·13, the drinker is a theorem too, by another
  route: in every system and every family of variables given an individual c (`drinker_printed`,
  axiom-free). ✱9·1 at c, for the function of t constant at (w) . Pw, asserts
  (∃z) . ∼Pz . ∨ . (∃t) : (w) . Pw, which ✱9·01, ✱9·05, ✱9·06 and ✱9·04 write
  (∃z) : (∃t) : (w) . ∼Pz ∨ Pw. By ✱9·01, ✱9·02, ✱9·07, ✱9·03 and ✱9·08 the implication from it to
  the drinker is (z) : (∃x) : (t) : (y) : (∃w) . ∼Pz ∨ Pw . ⊃ . ∼Px ∨ Py, asserted from an instance
  of ✱2·08 by ✱9·1 with ✱9·12 (x the value of z, w that of y) and ✱9·13; ✱9·12 then gives the
  drinker. No rule of the reading is used. PM/Found9/Drinker.lean extends the route to every
  elementary function and any quantifiers between the drinker's two that bind no variable, given a
  variable of every type (`drinker9_printed`, §7).
- **Not covered**. Expressions with an existential quantifier before a universal one, beyond those
  that ✱8·13 takes from the class (§8, question 9); and the propositions `PF` that are not the reading
  of a finite expression (their functions may be exotic, [SEMANTICS.md](SEMANTICS.md)). So it does
  not give `Rep`, which is stated for every ✱9 proposition.

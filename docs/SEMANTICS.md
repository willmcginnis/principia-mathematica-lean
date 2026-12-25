# Scope of the semantics of ✱9–✱62, ✱70–✱74, ✱80–✱85, ✱88 and ✱90–✱97

What the soundness and consistency theorems show, and what they do not. These limits bound what
"formalizing PM" means here; the README keeps a summary of them. The design behind them is in
[TYPES_DESIGN.md](TYPES_DESIGN.md) and [STAR9_DESIGN.md](STAR9_DESIGN.md).

## What the models show, and what they do not

- `qsound` holds in every structure (`QModel`), for every system.
- Two kinds of structure forget orders: the collapse model (`PM/Models/Collapse.lean`, every type of functions
  a full function space, classical quantifiers) and the finite coded model (`PM/Models/Finite.lean`, truth
  tables, quantifiers by enumeration, with a variant, `tagModel`, whose function values carry a tag). With
  reducibility the collapse model is a model of the 1910 system.
- `consistent` is proved in the finite model. So it shows that `QThm`, with ✱12·1, ✱12·11 and comprehension,
  does not prove everything, relative to Lean's type theory with no axioms.
- Neither model can see orders: a wrong order condition would still be "sound". So in the full system the
  order discipline is checked only syntactically (`PM/Orders.lean`). In each of the four styles, that the
  system with comprehension and without ✱12·1 is weaker than the full system is shown for one schema, in the
  Cohen model below (test F4 in [TYPES_DESIGN.md](TYPES_DESIGN.md)).
- `ordStruct` (`PM/Models/Finite.lean`) sees orders: its predicative functions of individuals are the
  constants, its second-order functions all four Boolean functions. It is a `QStruct`, a structure without
  abstraction. `qsound_base` proves every system with comprehension and reducibility both disabled sound in
  every `QStruct`: a sufficient condition, not a necessary one (every `QModel` gives a `QStruct` by
  forgetting its abstraction, and a style that admits nothing makes comprehension vacuous). Of the four
  systems of each of the four styles in `PM/Pred/` (with or without comprehension, with or without ✱12·1 and
  ✱12·11), `ordStruct` validates only the base system, which has neither. ✱13·101 is false in it for a
  second-order function ([PM_CLAIMS.md](PM_CLAIMS.md), B11), so `ordStruct` validates no system with
  reducibility, and, in each of the four styles, no system with comprehension
  (`not_predicativeSound_ordStruct`, below).
- `PM/Models/OwnVariables.lean`: in each of the four styles, a `QStruct` in which the system with
  comprehension and without ✱12·1 is sound at its own variables is one in which every system of that style is
  sound, the full system included (`qsound_of_predicativeSound`). The reason is a formula with a hole whose
  value is p ∨ ∼p where a given Boolean function is true and its negation where it is false, an exotic term
  (below) unless that function is constant: it is admitted at every type of functions, so soundness of
  comprehension gives the double negation of the existence of a predicative representative
  (`represented_of_predicativeSound`). So a structure whose predicative functions of individuals omit a
  Boolean function of individuals is not a model of the system with comprehension
  (`not_predicativeSound_of_omits`), and no two-valued structure at its own variables separates that system
  from the full system.
- The Cohen model (`PM/Models/Cohen.lean`) has more than two truth values: the regular sets of Cohen's
  forcing conditions (finite lists of Booleans), with the connectives and quantifier of forcing, every law
  the proof uses proved without an axiom. Its individuals are the natural numbers; a function of order 1
  takes truth values that do not depend on the condition, every other function any truth value. Every
  formula that passes the order check at order 1 has such a value, whatever Lean function it is built from,
  so the systems without ✱12·1, with or without comprehension, are sound in it in each of the four styles
  (`Cohen.sound`). ✱12·1 is false there for the generic second-order function of individuals (n ↦ "the
  n-th entry is true"). So ✱12·1 for a second-order function variable of individuals is not a theorem of
  those systems, as a schema uniform in the variable family and the function
  (`not_qthm_12_1_nonpred_without_red`). Its individuals are infinitely many because the proof uses, for
  each condition, an entry that the condition has not decided.
- Three variants of the Cohen model (`PM/Models/Graded.lean`) change which truth values low-order
  functions may take. The first requires crisp values at predicative types of order at most 2. The
  second requires clopen values at those types. The third requires clopen values only at order 1. In
  Lean, clopen means that beyond some fixed depth every condition decides the value up to double
  negation. Each variant is sound at its own variables for the styles named with its schema below, with
  either setting of comprehension and with ✱12·1 and ✱12·11 disabled. For those styles, every admitted
  body at a restricted type takes values in the required class, including exotic bodies. In each, a
  schema fails that another style proves by
  comprehension (`PM/StylesDiffer.lean`): ✱12·11 for g x with an idle first-order argument, g a
  second-order function variable of individuals (the two p. 54 styles); p. 171 (1)'s existential (the
  matrix style with the p. 54 reading); ✱12·1 for (y) . ψ!(x, y), ψ a real variable for a predicative
  relation of individuals (every style but the lowest-order style with the p. 55 reading; the p. 54
  readings count ψ as an argument). So in the system with comprehension and without ✱12·1, ✱12·11, no
  two of the four styles prove the same formulas at every variable family (`styles_not_equiv`), as
  schemas uniform in the variable family and, where there is one, in the function variable. This is
  about the systems as encoded here, not about PM's own system.
- `tableStruct` (`PM/Models/Tables.lean`) is a family of two-valued structures without abstraction. It chooses
  independently for each excess k (how far the order of a function is above the lowest order compatible with
  its arguments) and each arity whether the function domain contains all Boolean truth tables or just the two
  constant tables. Each is a model of the systems with comprehension and reducibility both disabled
  (`qsound_base`), and of such a system with further primitive propositions that are true in it
  (`qthmWith_sound`, `PM/Reducibility/Extension.lean`).
- Other forms of the axiom of reducibility (`PM/Reducibility/`; [PM_CLAIMS.md](PM_CLAIMS.md), B12–B14). We
  examine two extensions separately, each starting from a system without ✱12·1 and ✱12·11. One adds `CombAx`
  (B13), the other `NthAx` (B14), through `QThmWith S Ax`. The class assumption of B12 is stated over
  types that include classes; its structures, in which each type has finitely many values, are in
  `PM/Reducibility/ExistenceOfClasses.lean`. In `ordStruct` PM's alternative axiom of p. 61, on combinations and disjunctions of
  predicates, is true and ✱12·1 false for a second-order function of individuals, since the predicates are the
  constants. In the Cohen model the form with functions of a fixed n-th order is valid if the order chosen is
  above the lowest at every type of argument and, for functions of two arguments, at every pair of types
  (`Cohen.nthAx_valid`), and ✱12·1 for the generic function is not. With comprehension, in each of the four
  styles, `CombAx1` gives ✱12·1 for every function whose argument type has decidable equality at the variable
  family, by an exotic term (below) (`red1_of_comb_dec`), and with decidable equality at every type `CombAx`
  and the two usual axioms give the same theorems (`comb_iff_red_dec`): a fact about this encoding, not about
  PM.
- Four structures (`constS`, `ownS`, `Periodic.struct` and `Entries.struct` in `PM/WithoutRed/`;
  [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md)) are for systems without ✱12·1 and ✱12·11 whose comprehension
  is given by clauses on how x may stand in a formula, not by one of the four styles. `constS` and `ownS`
  are finite, with two truth values; `Periodic.struct` and `Entries.struct` are infinite, with the truth
  values of the Cohen model. In `constS` and `ownS` the clauses on functions of individuals keep a formula
  from telling the two individuals apart by a comparison of variables, and in `Periodic.struct` they keep
  what is granted periodic; in `Entries.struct` functions of individuals are not restricted. So `constS`,
  with two truth values, validates such comprehension and not ✱12·1, which in the four styles no structure
  with two truth values does at its own variables (`qsound_of_predicativeSound`). For systems with no
  comprehension at all `PM/WithoutRed/` has finite structures besides (`Few` in `NoComprehension.lean`,
  `isOne` and the like in `Constant.lean`, `noPairs` in `RenamingMatrices.lean`). The structures
  that the rest of this paragraph describes are for the conditions that
  [REDUCIBILITY_MAP_RELATIONS.md](REDUCIBILITY_MAP_RELATIONS.md#exactly-what-is-granted) lists, with the
  one property of each that the refutations use. These are infinite; `Tagged.struct` has one individual, and
  infinitely many functions with the same values. `Limit.struct`, with the truth values of the Cohen model
  too, is for `MatrixIndividuals`. The functions of the rest have propositions of Lean for values.
  `Exchange.struct` is for `IndividualsOnly` and `FirstOrderOnly`, and `Tagged.struct` for `UpToTwo`. Two
  kinds are made from data. `Far.struct`, for `MatricesOnly`, is given by what is far out among classes,
  relations and classes of relations. A predicative function of these is in the end the same, that is, it
  has one value for all that is far enough out, and functions of individuals are not restricted.
  `Closed.struct`, for `MatrixIndividuals` and `MatrixPairs`, is given by which functions of one and of
  two individuals are predicative, a choice closed under what a matrix can do; functions that take only
  functions are not restricted in its first form, and in its second, for `MatrixClasses`, a function of a
  class depends on the membership of finitely many individuals. `FiniteValues.struct` and
  `CountableValues.struct` are for `ClassesOnly`. In them a predicative function of classes depends, near
  each argument, on finitely many of its values, or on countably many. `FirstOrder.struct` and
  `Uniform.struct` are for `IndividualClasses`. In the first the predicative functions of individuals, of
  classes and of relations are defined by first-order formulas. The second has one individual to which
  others come nearer and nearer. A predicative function F of a class and an individual has there the same
  value for this individual and for all that are near enough to it, if the class does not divide them
  either, and how near is near enough depends on F only. `Twofold.struct` is for `FunctionsOnly`. There
  the letter chosen for a function ψx̂ of which `Named` speaks has a mark, except possibly for φ!x̂, so
  that a predicative function can be true of φ!x̂ and false of ψx̂ where the two are true of the same
  individuals.
- For ✱73·88 ([SCHROEDER_BERNSTEIN.md](SCHROEDER_BERNSTEIN.md)) there are six structures. In three the individuals stand in two
  endless rows. A predicative function of individuals does not tell the rows apart far enough out in `Rows.struct`, for
  `IndividualsOnly`, and in `Families.struct`, for `IndividualClasses`. `Moves.struct` is for a system that grants functions of
  every order (`sysOrdersFrm`). There every function of order n or lower has a finite set of individuals such that the permutations
  within the rows that fix each of these preserve it. `ManyRows.struct` and `ManyRows.Coloured.struct`, for the same system, have
  infinitely many rows, and marks on the individuals. `Swaps.struct` is for `IndividualsOnly`. Its individuals are the numbers,
  every class of them is predicative, and ✱73·88 is true in it and ✱12·11 is not.
- For the systems that satisfy `Below g N` of `PM/WithoutRed/Induction/Formulas.lean`, which have neither ✱12·1 nor
  ✱12·11 and whose comprehension is bounded up to the order N, there is a structure for each order N (`chains`,
  `PM/WithoutRed/Induction/Structure.lean`; [MATHEMATICAL_INDUCTION.md](MATHEMATICAL_INDUCTION.md)): a value of a
  type of order N at most is a sequence of values, one over each of infinitely many finite chains, and its truth
  values are sets of infinite selections of the chains. ✱13·101 for functions of every order, and extensionality
  for functions of one type, are true in it.
- For the systems of [APPENDIX_B_INDUCTION.md](APPENDIX_B_INDUCTION.md), in which a function takes arguments of every order,
  there are structures of another kind (`Frame`, `PM/WithoutRed/AppendixB/Structure.lean`): a function has a value for every
  argument, whatever the orders, and a variable of low order takes only some of the functions as values. Extensionality is
  true in them.
- The collapse model and `twoModel` are extensional, so they validate sentences that are true only
  extensionally. This does not affect soundness, but such a counter-model can never refute a sentence that is
  false only intensionally. `tagModel` is not extensional: two functions with the same truth table and
  different tags are formally equivalent and not identical. It refutes one such sentence, that
  ẑ(φz) = ψ!ẑ . ẑ(φz) = χ!ẑ implies ψ!ẑ = χ!ẑ (p. 87; [PM_CLAIMS.md](PM_CLAIMS.md), E6).

## Consistency is stated at a model's variables

- `QThm` is defined for every family `V`. At a family whose types are not full ranges, ✱10·11 can say too
  much, and at two such families ✱12·1 is shown to prove everything (`PM/Trap.lean`).
- In one, the type of predicative functions of individuals is empty; in the other, every type has exactly
  one variable. So requiring non-empty types would not help.
- At the one-element family comprehension alone does the same as ✱12·1 (`trap_unit_compr`), so the limitation
  also affects the predicative fragment.
- Every PM theorem here is a Lean theorem for every `V`, so it holds at every model's variables. `consistent`
  names the variables of a model (`twoModel.den`), and `consistent_all` says that the theorems holding at
  every `V` do not include `p`.
- `QThm` at an arbitrary `V` is not PM's system.

## Completeness, for one class of ✱9's expressions

- `complete_AE_russell` (`PM/Found9/Completeness.lean`): take a ✱9 proposition written out as finite
  data (`PExpr`, `PM/Found9/Expr.lean`) whose universal quantifiers all come before its existential
  ones, with variables of any types. If it is true under every assignment to its variables in every
  structure without abstraction (`QStruct`, which need not have abstraction; every `QModel` gives one
  by forgetting it; only structures in which every type has a value count), it is a theorem of ✱9's
  working reading C under every assignment `ρ : Env V` to its real variables, in every system and
  every family of variables (an assignment gives a value to every variable of every type; at a family
  with an empty type there is none, and it says nothing). ✱8·13 is not used, so the same holds under
  the definitions as printed alone (`complete_AE_printed`).
- In the system without comprehension and without ✱12·1, a ✱9 theorem at the variables of such a
  structure every type of which has a value is true there (`thm9_sound_struct`), so for this class,
  under the definitions as printed (A and C), the two coincide (`valid_iff_AE`).
- The structures are those without abstraction because a `QModel`, which has at every type of functions
  a value for every Boolean function of the arguments, validates more: (∃f) . f!x is true in every
  `QModel` and is not a theorem of that system at the variables of a structure with one value at each
  type (`unitStruct`, `fnEx_models_not_thm9`).
- Not covered: expressions with an existential quantifier before a universal one, and propositions of
  ✱9's `PF` that are not the reading of a finite expression (below). So it does not give `Rep`, which
  is stated for every ✱9 proposition and is proved by another route, given a variable of every type
  (`rep_all`; [STAR9_FOUNDATION.md](STAR9_FOUNDATION.md) §§11 and 12). One step of
  ✱8·13 takes some members of the class to expressions with an existential quantifier before a
  universal one: in C the drinker, (∃x) : (y) . Px ⊃ Py, is a theorem, given a variable of every
  type (`drinker_russell`). Under A, without ✱8·13, it is a theorem given only an individual variable,
  by another route (`drinker_printed`).

## Exotic terms; no adequacy theorem

- `QF V` uses functions `V τ → QF V` for φx̂ (higher-order abstract syntax). Lean allows such functions to
  inspect their argument, so `QF V` also contains "exotic" terms that correspond to no finite formula of PM.
- `qsound` covers them in every `QModel` at the model's own variables, so nothing false there becomes
  provable.
- The following derivation uses an exotic term that compares its argument with x. With comprehension and
  without ✱12·1, in each of the four styles, at a variable family whose variables of x's type have
  decidable equality, comprehension at that formula refutes x = y for every other variable y, and so ✱13·101
  holds for every function (`nident_of_ne_compr`, `ident_imp_predicative_dec`, `PM/Exotic.lean`). PM's
  remark that without ✱12·1 two terms "might agree in respect of all predicative functions" (p. 177) is
  therefore not borne out in the encoding with comprehension at such a family, for a reason that is about
  the encoding, not about PM.
- For the functions of an individual in `OfPred`, built from elementary propositions, formulas without the argument,
  and variables for predicative functions of one or of two individuals, applied to individuals, by ∼, ∨ and
  quantifiers over variables of any type, no such term is needed: in the two p. 55 styles, with comprehension and
  without ✱12·1, x = y gives ψx ≡ ψy for them at every variable family (`ident_iff_ofPred`, `PM/IdentLowest.lean`).
  What holds for a finite syntax, which has no exotic terms, is in [PM_RAMIFIED.md](PM_RAMIFIED.md).
- Comprehension can also be given by clauses on how x may stand in a formula, in place of a style. With comprehension
  for all matrices given so, and without ✱12·1, x = y gives ψx ≡ ψy at every type for every function ψ written out from
  matrices in function variables of one or two arguments (`iff_written`, `PM/WithoutRed/Written.lean`;
  [REDUCIBILITY_MAP.md](REDUCIBILITY_MAP.md)).
- An exotic term can also use one variable as a function and as a class, where the variables for classes have the range of
  those for functions, as in the comparison of ✱12·1 with the existence of classes. With the identity of classes that have
  the same members, such a term proves a sentence without classes that ✱12·1 and ✱12·11 do not prove
  (`existence_identity_not_conservative`, `PM/Reducibility/ClassContrasts.lean`;
  [CLASSES_GIVE_REDUCIBILITY.md](CLASSES_GIVE_REDUCIBILITY.md#if-classes-with-the-same-members-are-identical)).
- One half of adequacy is proved, for ✱1, ✱10, ✱12·1 and ✱12·11: a proof written out as finite data gives a `QThm`
  theorem at every variable family, in a system that has ✱12·1 and ✱12·11 if the proof may use them (`QProof.toQThm`,
  `PM/Types/Finite.lean`; [TYPICAL_AMBIGUITY.md](TYPICAL_AMBIGUITY.md)). The other half is not: nothing shows that what
  `QThm` proves at every family has a finite proof. So there is no adequacy theorem, and `QF`/`QThm` are not shown to
  correspond exactly to PM's finite formulas and derivations. The soundness theorem `qsound` covers exotic terms as well.

## The order checker and p. 56

- `PM/Orders.lean` decides the order condition for formulas over the one-element variable family `U` only.
  There is no theorem transferring the result to an arbitrary `V`.
- p. 56's second clause agrees with the lowest-order rule within this encoding (`second_clause_iff_lowestOrder`;
  `ClauseSearch.lean` finds no disagreement on 2,784,780 cases). This does not independently show that the
  encoding captures PM's "assignment of values", nor extend to arbitrary variable families.
- `p171_lowestOrder_predicative` derives p. 171 (1)'s existential in the lowest-order predicative system.
  In the matrix style with the p. 54 reading it is not a theorem of the predicative fragment, as a schema
  uniform in the variable family (`not_qthm_p171_matrix_asArgument`); in the matrix style with the p. 55
  reading that is not proved either way (test S2 in [TYPES_DESIGN.md](TYPES_DESIGN.md)).

## Not formalized

- *Not as printed:* ✱14·3, proved as a schema: its propositions as apparent variables need a type of
  propositions ([TYPES_DESIGN.md](TYPES_DESIGN.md) §5, Q8; open: maintainer decision).
- The rest of ✱20–✱25 for classes of classes; what ✱37, ✱38, ✱40 to ✱43, ✱50 to ✱56, ✱60 to ✱62, ✱70 to ✱74 and ✱80 to ✱97 use of it is built and proved, (κ) . fκ and
  the identity of classes of classes included ([CLASSES_OF_CLASSES.md](CLASSES_OF_CLASSES.md)). Classes of
  classes themselves are built (✱20·03–✱20·081, ✱21·03–✱21·083), with the extensionality of a class's
  defining expression as an explicit premise of the analogue of ✱20·3, where PM asserts it in general (p. 200). The premise
  is proved for every expression of a class of terms generated by `ClsExpr` (`clsExpr_ext`; [PM_CLAIMS.md](PM_CLAIMS.md),
  D1).
- ✱63 to ✱65, but for what [SIGNIFICANCE_63_65.md](SIGNIFICANCE_63_65.md) says of when they can be read;
  Volumes II and III; function types of three or more arguments, though `PM/WithoutRed/ThreePlaces.lean` examines fixing a
  third argument; the 1925 second edition's system.

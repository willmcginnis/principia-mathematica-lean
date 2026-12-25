-- ✱1–✱5
import PM.Basic
import PM.Star2
import PM.Statements
import PM.Replay
import PM.Derived
import PM.Replay2
import PM.Complete
-- ✱9–✱11 (no rule beyond ✱1, ✱10)
import PM.Quant
import PM.QuantLift
import PM.Star10
import PM.Star11
-- opt-in rules, each with its PM warrant
import PM.Rules.Comprehension
import PM.Rules.Reducibility
-- styles of predicativity
import PM.Pred.RealOwnOrder
import PM.Pred.RealAsArgument
import PM.Pred.LowestOrder
import PM.Pred.Matrix
import PM.Pred.Styles
import PM.Pred.Curry
import PM.StylesEquiv
import PM.StylesDiffer
import PM.Systems
-- semantics: the general (classical collapse) model, the finite coded model, what comprehension forces
-- at a structure's own variables, the Cohen model of the systems without ✱12·1 and ✱12·11 in each of
-- the four styles, and three variants of it that tell the styles apart (PM/Models/Graded.lean)
import PM.Models.Collapse
import PM.Models.Finite
import PM.Models.OwnVariables
import PM.Models.Cohen
import PM.Models.Graded
-- ✱12–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88, ✱90–✱97
import PM.Star12
import PM.Star13
import PM.Star14
import PM.Star20
import PM.Star21
import PM.Star22
import PM.Star23
import PM.Star24
import PM.Star25
import PM.Star30
import PM.Star31
import PM.MixedRelations
import PM.Star32
import PM.Star33
import PM.Star34
import PM.Star35
import PM.Star36
import PM.Kinds
import PM.Star37
import PM.Star38
import PM.KindCalculus
import PM.KindRelations
import PM.Star40
import PM.KindProducts
import PM.Star41
import PM.Star42
import PM.Star43
import PM.KindUnits
import PM.Star50
import PM.Star51
import PM.Star52
import PM.KindCouples
import PM.Star53
import PM.Star54
import PM.KindPairs
import PM.WiderStatements
import PM.Star55
import PM.KindPairClasses
import PM.Star56
import PM.KindParts
import PM.Star60
import PM.Star61
import PM.KindReferents
import PM.Star62
import PM.KindSides
import PM.Star70
import PM.Star71
import PM.KindImages
import PM.Star72
import PM.Star73
import PM.KindLimits
import PM.KindCorrelates
import PM.Star74
import PM.KindSubrelations
import PM.KindLimitSums
import PM.KindRemainders
import PM.Star80
import PM.Star81
import PM.KindProductSteps
import PM.KindProductMaps
import PM.Star82
import PM.KindTypeClasses
import PM.KindSelectedClasses
import PM.Star83
import PM.KindExclusiveImages
import PM.Star84
import PM.KindRelationSums
import PM.KindCoupleClasses
import PM.KindSubclassSelections
import PM.Star85
import PM.KindMultipliable
import PM.Star88
import PM.KindHereditary
import PM.KindAncestrySteps
import PM.Star90
import PM.KindPowerSteps
import PM.KindPowerSums
import PM.Star91
import PM.KindOneManyPowers
import PM.Star92
import PM.KindGenerations
import PM.Star93
import PM.KindPowerProducts
import PM.Star94
import PM.KindEqualFactors
import PM.Star95
import PM.KindPosterity
import PM.KindJunctions
import PM.Star96
import PM.Star97
-- formulas of ✱14 to ✱74, and lines of Dem.s of ✱91 to ✱97, that are false in the print of 1910, each refuted
import PM.AsPrinted
import PM.AsPrinted90
-- order checker, golden tests, degenerate families, exotic terms in the predicative fragment, and what
-- ✱13·101 needs there for functions built from predicative functions of individuals
import PM.Orders
import PM.Trap
import PM.Exotic
import PM.IdentLowest
-- the forms of the axiom of reducibility that PM compares with ✱12·1 (Introduction pp. 60–62): systems
-- with further primitive propositions, "any combination or disjunction of predicates", functions of a
-- fixed n-th order, and the axiom from the existence of classes; two-valued structures used for them
import PM.Reducibility.Extension
import PM.Reducibility.Combination
import PM.Reducibility.NthOrder
import PM.Reducibility.Classes
import PM.Reducibility.ClassTypes
import PM.Reducibility.ExistenceOfClasses
import PM.Reducibility.ClassContrasts
import PM.Models.Tables
-- which propositions need ✱12·1, ✱12·11 (docs/REDUCIBILITY_MAP.md, docs/REDUCIBILITY_MAP_RELATIONS.md)
import PM.WithoutRed.Selected
import PM.WithoutRed.NoComprehension
import PM.WithoutRed.Domain
import PM.WithoutRed.EveryReading
import PM.WithoutRed.Given
import PM.WithoutRed.Assigned
import PM.WithoutRed.Tagged
import PM.WithoutRed.Renaming
import PM.WithoutRed.RenamingMatrices
import PM.WithoutRed.NotGivenClasses
import PM.WithoutRed.NotGivenBoth
import PM.WithoutRed.NoProduct
import PM.WithoutRed.LimitContexts
import PM.WithoutRed.WithContexts
import PM.WithoutRed.Uniform
import PM.WithoutRed.RenamingClasses
import PM.WithoutRed.FiniteValuesByHand
import PM.WithoutRed.CountableValues
import PM.WithoutRed.FirstOrderImages
import PM.WithoutRed.ClosedClasses
import PM.WithoutRed.Twofold
-- mathematical induction without ✱12·1, ✱12·11 (docs/MATHEMATICAL_INDUCTION.md)
import PM.WithoutRed.Induction.Page55
import PM.WithoutRed.Induction.Grant
import PM.WithoutRed.Induction.MapWritten
import PM.WithoutRed.Induction.Limits
import PM.WithoutRed.Induction.Relations
-- the same question in a grammar of types that some find in Appendix B, 1925 (docs/APPENDIX_B_INDUCTION.md)
import PM.WithoutRed.AppendixB.Refuted
import PM.WithoutRed.AppendixB.Support
import PM.WithoutRed.AppendixB.Cantor
import PM.WithoutRed.AppendixB.Sums
import PM.WithoutRed.AppendixB.ImplicationA
import PM.WithoutRed.AppendixB.Infinity
-- typical ambiguity as a theorem about derivations, about finite proofs, and for things of any kind in
-- the place of individuals (docs/TYPICAL_AMBIGUITY.md)
import PM.Types.Raise
import PM.Types.Finite
import PM.Types.Examples
import PM.Types.Significance
import PM.Types.SignificancePilot
import PM.Types.TypeFinding
import PM.Types.TrueByShape
import PM.Types.KindConditions
import PM.Types.Star63To65
import PM.Types.Star63To65Notes
import PM.Types.RangeOfSignificance
import PM.Types.IndexArithmetic
import PM.Types.RowsOfSigns
import PM.Types.RowsCompared
/-!
  Entry file for Volume I of Principia Mathematica (1910): ✱1–✱97, as far as built (✱1–✱5, ✱9–✱14,
  ✱20–✱25, ✱30–✱38, ✱40–✱43, ✱50–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88, ✱90–✱97, all but a few propositions). It imports the propositional part, the quantifier base, the
  opt-in rules (PM/Rules/), the styles of predicativity (PM/Pred/), the named systems, the semantics, the
  chapters, and results about the system, among them those on the other forms of the axiom of
  reducibility (PM/Reducibility/) and on types (PM/Types/). Volumes II and III will get their own entry
  files (PM/Vol2.lean, PM/Vol3.lean).

  Which theorem needs which rule is in its signature (`[Reducibility S]`, `[Comprehension S]`);
  docs/VERIFICATION.md has the table, and RedCheck.lean cross-checks it against the proofs.
-/

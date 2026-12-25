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
-- ✱34·1 and ✱33·11, asserted for all types, are equivalent to ✱12·11 and ✱12·1, "predicative" being read as on p. 56
import PM.WithoutRed.AllTypesByOrder
import PM.WithoutRed.IdentityByMatrices
-- ✱32·11, ✱33·11, ✱33·111, ✱34·1 and ✱42·12, for all types, and the same axioms for classes and relations, "predicative" meaning a matrix (✱12)
import PM.WithoutRed.MatrixConverse
import PM.WithoutRed.MatrixLetter
-- mathematical induction without ✱12·1, ✱12·11 (docs/MATHEMATICAL_INDUCTION.md)
import PM.WithoutRed.Induction.Page55
import PM.WithoutRed.Induction.Grant
import PM.WithoutRed.Induction.MapWritten
import PM.WithoutRed.Induction.Limits
import PM.WithoutRed.Induction.Relations
-- relative products that are given, single instances of ✱12·11: what they give of ✱90, ✱91, and what not
import PM.WithoutRed.OneStep.Limits
import PM.WithoutRed.OneStep.Separate
import PM.WithoutRed.TwoSteps.Whole
import PM.WithoutRed.TwoSteps.Converse
import PM.WithoutRed.TwoSteps.Joined
import PM.WithoutRed.TwoSteps.Signs
import PM.WithoutRed.TwoSteps.Apart
import PM.WithoutRed.TwoSteps.Tags
-- the same question in a grammar of types that some find in Appendix B, 1925 (docs/APPENDIX_B_INDUCTION.md)
import PM.WithoutRed.AppendixB.Refuted
import PM.WithoutRed.AppendixB.Support
import PM.WithoutRed.AppendixB.Cantor
import PM.WithoutRed.AppendixB.Sums
import PM.WithoutRed.AppendixB.ImplicationA
import PM.WithoutRed.AppendixB.Infinity
-- ✱73·88, the Schröder-Bernstein theorem, without the axiom of reducibility (docs/SCHROEDER_BERNSTEIN.md)
import PM.WithoutRed.SchroederBernsteinSteps
import PM.WithoutRed.SchroederBernsteinOrder
import PM.WithoutRed.SchroederBernsteinAssigned
import PM.WithoutRed.SchroederBernsteinRule
import PM.WithoutRed.SchroederBernsteinAnyOrder
import PM.WithoutRed.SchroederBernsteinOrders
import PM.WithoutRed.SimilarOrders
import PM.WithoutRed.SchroederBernsteinSecondOrder
import PM.WithoutRed.SchroederBernsteinWeaker
import PM.WithoutRed.SchroederBernsteinSupposed
import PM.WithoutRed.CorrelationsOfEachOrder
import PM.WithoutRed.UnitClasses
import PM.WithoutRed.AssignedSections
import PM.WithoutRed.SchroederBernsteinSigns
import PM.WithoutRed.SchroederBernsteinPredicativeClasses
import PM.WithoutRed.SchroederBernsteinClasses
-- which propositions of ✱50 to ✱56 are theorems without the axiom of reducibility, at the lowest types (docs/REDUCIBILITY_MAP_40_TO_81.md)
import PM.WithoutRed.Star50Granted
import PM.WithoutRed.Star50Identity
import PM.WithoutRed.Star51Granted
import PM.WithoutRed.Star51Identity
import PM.WithoutRed.Star52Granted
import PM.WithoutRed.Star52Identity
import PM.WithoutRed.Star53Granted
import PM.WithoutRed.Star53Identity
import PM.WithoutRed.Star54Granted
import PM.WithoutRed.Star54Identity
import PM.WithoutRed.Star55Granted
import PM.WithoutRed.Star55Sums
import PM.WithoutRed.Star55Products
import PM.WithoutRed.Star55Identity
import PM.WithoutRed.Star56Granted
import PM.WithoutRed.Star56Pairs
import PM.WithoutRed.Star56Identity
import PM.WithoutRed.OneUnitClass
import PM.WithoutRed.OneUnitClassMore
import PM.WithoutRed.SomeLetters
import PM.WithoutRed.SumsAndProducts
-- and those of ✱40 to ✱43
import PM.WithoutRed.HoldsStar43Classes
import PM.WithoutRed.FailsStar42
import PM.WithoutRed.FailsStar43
import PM.WithoutRed.FailsImages
import PM.WithoutRed.FailsSupports
import PM.WithoutRed.MatricesStar41
import PM.WithoutRed.MatricesStar43
import PM.WithoutRed.MatricesClosed
-- and those of ✱60 to ✱62 and ✱70 to ✱73, with what gives back those that fail
import PM.WithoutRed.FailsMixed
import PM.WithoutRed.FailsStar60A
import PM.WithoutRed.FailsStar61A
import PM.WithoutRed.FailsStar62A
import PM.WithoutRed.FailsStar71
import PM.WithoutRed.FailsStar72A
import PM.WithoutRed.FailsStar72B
import PM.WithoutRed.FailsStar72C
import PM.WithoutRed.FailsStar73A
import PM.WithoutRed.FailsStar73B
import PM.WithoutRed.FailsStar73C
import PM.WithoutRed.FailsStar73D
import PM.WithoutRed.FailsStar73E
import PM.WithoutRed.FailsSums
import PM.WithoutRed.GivesSimilar
import PM.WithoutRed.GrantedSimilar
import PM.WithoutRed.HoldsHandG
import PM.WithoutRed.HoldsHandI
import PM.WithoutRed.HoldsHandJ
import PM.WithoutRed.HoldsParts
import PM.WithoutRed.HoldsStar60
import PM.WithoutRed.HoldsStar61
import PM.WithoutRed.HoldsStar62
import PM.WithoutRed.HoldsStar70
import PM.WithoutRed.HoldsStar71A
import PM.WithoutRed.HoldsStar71B
import PM.WithoutRed.HoldsStar71C
import PM.WithoutRed.HoldsStar72A
import PM.WithoutRed.HoldsStar72B
import PM.WithoutRed.HoldsStar72C
import PM.WithoutRed.HoldsStar73
import PM.WithoutRed.HoldsStar73E
import PM.WithoutRed.HoldsStar73F
import PM.WithoutRed.HoldsStar73G
import PM.WithoutRed.HoldsStar73H
import PM.WithoutRed.LGivesBack
import PM.WithoutRed.SimilarGrantedB
import PM.WithoutRed.ThreePlaces
-- and those of ✱74, ✱80 and ✱81
import PM.WithoutRed.OrderSystem
import PM.WithoutRed.InSorts
import PM.WithoutRed.Star74Granted1
import PM.WithoutRed.Star74Granted2
import PM.WithoutRed.Star74Granted3
import PM.WithoutRed.Star74Granted4
import PM.WithoutRed.Star74Granted5
import PM.WithoutRed.Star74Granted6
import PM.WithoutRed.Star80Granted1
import PM.WithoutRed.Star80Granted2
import PM.WithoutRed.Star80Granted3
import PM.WithoutRed.Star80Granted4
import PM.WithoutRed.Star80Granted5
import PM.WithoutRed.Star80Granted6
import PM.WithoutRed.Star80Granted7
import PM.WithoutRed.Star80Granted8
import PM.WithoutRed.Star80Granted9
import PM.WithoutRed.Star80Granted10
import PM.WithoutRed.Star81Granted1
import PM.WithoutRed.Star81Granted2
import PM.WithoutRed.Star80Similar
import PM.WithoutRed.Star81Similar
import PM.WithoutRed.FromOneProduct
-- what the propositions of ✱30 to ✱81 that are no theorems come to: two relative products, and "sm" (docs/REDUCIBILITY_AT_THE_LOWEST_TYPES.md)
import PM.WithoutRed.TwoSteps.ToStar81
import PM.WithoutRed.TwoSteps.SimFree
import PM.WithoutRed.TwoSteps.Product34
import PM.WithoutRed.TwoSteps.ThirdWithin
import PM.WithoutRed.TwoSteps.ThirdAny
import PM.WithoutRed.TwoSteps.Stronger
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

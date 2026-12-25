-- Kernel census: which features of Lean's kernel the repository relies on. Run by
-- scripts/kernel_census/census.py, which sets PM_CENSUS_OUT (the JSON file this writes) and
-- PM_CENSUS_MODE (`ratchet`: the walk without the meta code's closure; `static`: the walk of every
-- declaration; `full`, the default: also the kernel re-check below); docs/KERNEL_CENSUS.md says what
-- each feature means and how it is measured.
--
-- Static part. Every declaration of the repository's modules is put in one group by its module (the
-- lists below; a module in no list stops the run), notation and meta code by its type, and check
-- theorems (`check_…`, docs/NAMING.md) in a group of their own (census.py refuses a library file with
-- an `example`, which the kernel checks but the environment does not keep). For every
-- declaration, of the repository and of the closure in Lean core of what they use, the walk reads
-- its kind, its universe parameters, its
-- `ConstantInfo` (inductive families: indices, mutual, nested, recursive, structure-like; recursors:
-- K-like, large elimination out of Prop; definitions: safety, reducibility hints, the elaborator's
-- reducibility attribute, the compiler's attributes) and every node of its type and value (sorts and
-- levels, literals, projections, `let`, the constants named). A declaration has a feature when its
-- own type or value shows it ("direct"); a column of the report counts the declarations of a set
-- that have it. Apart from the features, the declarations of the closures of D and of (a) with a node
-- at a universe level of 2 or more, as a sort or as a universe argument of a constant, are listed
-- with those nodes (`highLevels`).
--
-- Dynamic part (`full`). Each theorem, definition and opaque constant of the repository and of the
-- core closure is checked again by the kernel, as a copy under a fresh name, with the kernel's
-- diagnostics on: the kernel then records every constant it unfolds (delta) and every recursor it
-- reduces (iota) while checking. Inductive
-- types, constructors and recursors are not re-checked (a copy would need its whole block renamed).
-- Probes: for each Nat operation the kernel is said to compute on literals, a theorem `op a b = c`
-- with large literals, proved by `Eq.refl`, is checked the same way; the operation is accelerated
-- when the check succeeds without unfolding it.
import Lean
import PM
import Checks.PinnedStatements
import Checks.Canon
import Checks.StructureFiles
open Lean Meta Elab Command

namespace KernelCensus

/-! ## The groups -/

/-- (a) PM's derivations: the statements, the replays, ✱9–✱56, ✱60–✱62, ✱70–✱74, ✱80–✱85, ✱88, ✱90–✱97 and ✱9 by its own method. -/
def derivationModules : List Name := [`PM.Statements, `PM.Replay, `PM.Replay2, `PM.Derived,
  `PM.QuantLift, `PM.Star10, `PM.Star11, `PM.Star12, `PM.Star13, `PM.Star14, `PM.Star20, `PM.Star21,
  `PM.Star22, `PM.Star23, `PM.Star24, `PM.Star25, `PM.Star30, `PM.Star31, `PM.MixedRelations, `PM.Star32, `PM.Star33,
  `PM.Star34, `PM.Star35, `PM.Star36, `PM.Kinds, `PM.Star37, `PM.Star38,
  `PM.KindCalculus, `PM.KindRelations, `PM.Star40, `PM.KindProducts, `PM.Star41, `PM.Star42, `PM.Star43,
  `PM.KindUnits, `PM.Star50, `PM.Star51, `PM.Star52,
  `PM.KindCouples, `PM.Star53, `PM.Star54,
  `PM.KindPairs, `PM.Star55, `PM.KindPairClasses, `PM.Star56, `PM.KindParts, `PM.Star60, `PM.Star61, `PM.KindReferents, `PM.Star62, `PM.KindSides, `PM.Star70, `PM.Star71, `PM.KindImages, `PM.Star72, `PM.Star73, `PM.KindLimits, `PM.KindCorrelates, `PM.Star74, `PM.KindSubrelations,
  `PM.KindLimitSums, `PM.KindRemainders, `PM.Star80, `PM.Star81, `PM.KindProductSteps, `PM.KindProductMaps, `PM.Star82,
  `PM.KindTypeClasses, `PM.KindSelectedClasses, `PM.Star83, `PM.KindExclusiveImages, `PM.Star84, `PM.KindRelationSums,
  `PM.KindCoupleClasses, `PM.KindSubclassSelections, `PM.Star85,
  `PM.KindMultipliable, `PM.Star88, `PM.KindHereditary, `PM.KindAncestrySteps, `PM.Star90, `PM.KindPowerSteps,
  `PM.KindPowerSums, `PM.Star91, `PM.KindOneManyPowers, `PM.Star92, `PM.KindGenerations, `PM.Star93,
  `PM.KindPowerProducts, `PM.Star94, `PM.KindEqualFactors, `PM.Star95, `PM.KindPosterity, `PM.KindJunctions,
  `PM.Star96, `PM.Star97,
  `PM.AsPrinted, `PM.AsPrinted90, `PM.WiderStatements,
  `PM.Chain, `PM.Found9.Base, `PM.Found9.Star9, `PM.Found9.Star9_31Printed, `PM.Found9.Switch,
  `PM.Found9.Exch, `PM.Found9.Simul, `PM.Found9.Drinker, `PM.Found9.SimulDrinker]

/-- (f) The foundations: the syntaxes and the proof systems the derivations are built in (with their
    soundness theorems, which live in the same files). -/
def foundationModules : List Name := [`PM.Basic, `PM.Quant, `PM.Rules.Reducibility,
  `PM.Rules.Comprehension, `PM.Found9.Syntax, `PM.Found9.System]

/-- (b) The repository's metatheorems, models, styles and pinned statements. -/
def metatheoryModules : List Name := [`PM.Complete, `PM.Star2, `PM.Systems, `PM.Orders, `PM.Trap,
  `PM.Pred.Curry, `PM.Pred.LowestOrder, `PM.Pred.Matrix, `PM.Pred.RealAsArgument,
  `PM.Pred.RealOwnOrder, `PM.Pred.Styles, `PM.StylesEquiv, `PM.Models.Collapse, `PM.Models.Finite,
  `PM.Models.OwnVariables, `PM.Models.Cohen, `PM.Models.Graded, `PM.Exotic, `PM.IdentLowest,
  `PM.WithoutRed.Basic, `PM.WithoutRed.Written, `PM.WithoutRed.Constant, `PM.WithoutRed.Struct,
  `PM.WithoutRed.Periodic, `PM.WithoutRed.Entries, `PM.WithoutRed.Steps, `PM.WithoutRed.Selected,
  `PM.WithoutRed.NoComprehension, `PM.WithoutRed.Presupposed, `PM.WithoutRed.Limit, `PM.WithoutRed.Absent,
  `PM.WithoutRed.Domain, `PM.WithoutRed.Symbols, `PM.WithoutRed.Exchange, `PM.WithoutRed.EveryReading,
  `PM.WithoutRed.Tagged, `PM.WithoutRed.Given, `PM.WithoutRed.Assigned, `PM.WithoutRed.Supplied, `PM.WithoutRed.ByHand,
  `PM.WithoutRed.Renaming, `PM.WithoutRed.RenamingMatrices, `PM.WithoutRed.FromFacts, `PM.WithoutRed.Far, `PM.WithoutRed.NotGiven, `PM.WithoutRed.NotGivenClasses,
  `PM.WithoutRed.NotGivenBoth, `PM.WithoutRed.Contexts, `PM.WithoutRed.Closed, `PM.WithoutRed.NoProduct, `PM.WithoutRed.NoImage,
  `PM.WithoutRed.LimitContexts, `PM.WithoutRed.EmptyGiven, `PM.WithoutRed.WithContexts, `PM.WithoutRed.Uniform,
  `PM.WithoutRed.Classes, `PM.WithoutRed.WithClasses, `PM.WithoutRed.RenamingClasses, `PM.WithoutRed.FiniteValues,
  `PM.WithoutRed.FiniteValuesRelations, `PM.WithoutRed.FiniteValuesByHand, `PM.WithoutRed.CountableValues, `PM.WithoutRed.FirstOrderFormulas,
  `PM.WithoutRed.FirstOrderStruct, `PM.WithoutRed.FirstOrderImages, `PM.WithoutRed.ClosedClasses, `PM.WithoutRed.Twofold,
  `PM.WithoutRed.AllTypes, `PM.WithoutRed.AllTypesClasses, `PM.WithoutRed.AllTypesPrinted, `PM.WithoutRed.AllTypesKinds,
  `PM.WithoutRed.AllTypesByOrder, `PM.WithoutRed.IdentityByMatrices, `PM.WithoutRed.MatrixStatement, `PM.WithoutRed.MatrixOperations,
  `PM.WithoutRed.MatrixCalculus, `PM.WithoutRed.MatrixFormulas, `PM.WithoutRed.MatrixConverse, `PM.WithoutRed.MatrixLetter,
  `PM.WithoutRed.FromModels, `PM.WithoutRed.ModelKinds, `PM.WithoutRed.ReadSymbols, `PM.WithoutRed.InExchange, `PM.WithoutRed.Shuffle,
  `PM.WithoutRed.InShuffle, `PM.WithoutRed.Settle, `PM.WithoutRed.Star50Granted, `PM.WithoutRed.Star50Identity, `PM.WithoutRed.Star51Granted,
  `PM.WithoutRed.Star51Identity, `PM.WithoutRed.Star52Granted, `PM.WithoutRed.Star52Identity, `PM.WithoutRed.Star53Granted,
  `PM.WithoutRed.Star53Identity, `PM.WithoutRed.Star54Granted, `PM.WithoutRed.Star54Identity, `PM.WithoutRed.Star55Granted,
  `PM.WithoutRed.Star55Identity, `PM.WithoutRed.Star56Granted, `PM.WithoutRed.Star56Identity, `PM.WithoutRed.Star55Sums,
  `PM.WithoutRed.Star55Products, `PM.WithoutRed.Star56Pairs, `PM.WithoutRed.SumsAndProducts, `PM.WithoutRed.ReadTables, `PM.WithoutRed.Principles,
  `PM.WithoutRed.ProductInStructures, `PM.WithoutRed.OneProduct, `PM.WithoutRed.OrderSystem, `PM.WithoutRed.InSorts, `PM.WithoutRed.SimilarLow,
  `PM.WithoutRed.SimilarHigh, `PM.WithoutRed.Star74Granted1, `PM.WithoutRed.Star74Granted2, `PM.WithoutRed.Star74Granted3,
  `PM.WithoutRed.Star74Granted4, `PM.WithoutRed.Star74Granted5, `PM.WithoutRed.Star74Granted6, `PM.WithoutRed.Star80Granted1,
  `PM.WithoutRed.Star80Granted2, `PM.WithoutRed.Star80Granted3, `PM.WithoutRed.Star80Granted4, `PM.WithoutRed.Star80Granted5,
  `PM.WithoutRed.Star80Granted6, `PM.WithoutRed.Star80Granted7, `PM.WithoutRed.Star80Granted8, `PM.WithoutRed.Star80Granted9,
  `PM.WithoutRed.Star80Granted10, `PM.WithoutRed.Star81Granted1, `PM.WithoutRed.Star81Granted2, `PM.WithoutRed.Star80Similar,
  `PM.WithoutRed.Star81Similar, `PM.WithoutRed.Star74Identity, `PM.WithoutRed.Star80Identity, `PM.WithoutRed.Star81Identity,
  `PM.WithoutRed.Star74Sums, `PM.WithoutRed.Star74ProductsSums1, `PM.WithoutRed.Star74ProductsSums2, `PM.WithoutRed.Star74ProductsSums3,
  `PM.WithoutRed.Star74ProductsSums4, `PM.WithoutRed.Star74Exclusive, `PM.WithoutRed.FromOneProduct,
  `PM.WithoutRed.TwoSteps.Product34, `PM.WithoutRed.TwoSteps.SimFree, `PM.WithoutRed.TwoSteps.Stronger, `PM.WithoutRed.TwoSteps.ThirdWithin,
  `PM.WithoutRed.TwoSteps.ThirdAny,
  `PM.WithoutRed.AnyKind,
  `PM.WithoutRed.BlockMoves, `PM.WithoutRed.Blocks, `PM.WithoutRed.ByForms, `PM.WithoutRed.ByValues, `PM.WithoutRed.Closure,
  `PM.WithoutRed.Correlators, `PM.WithoutRed.FailsImages, `PM.WithoutRed.FailsMixed, `PM.WithoutRed.FailsStar40, `PM.WithoutRed.FailsStar41,
  `PM.WithoutRed.FailsStar42, `PM.WithoutRed.FailsStar43, `PM.WithoutRed.FailsStar60A, `PM.WithoutRed.FailsStar61A, `PM.WithoutRed.FailsStar62A,
  `PM.WithoutRed.FailsStar71, `PM.WithoutRed.FailsStar72A, `PM.WithoutRed.FailsStar72B, `PM.WithoutRed.FailsStar72C, `PM.WithoutRed.FailsStar73A,
  `PM.WithoutRed.FailsStar73B, `PM.WithoutRed.FailsStar73C, `PM.WithoutRed.FailsStar73D, `PM.WithoutRed.FailsStar73E, `PM.WithoutRed.FailsSums,
  `PM.WithoutRed.FailsSupports, `PM.WithoutRed.FarRelations, `PM.WithoutRed.FarSymbols, `PM.WithoutRed.Follows, `PM.WithoutRed.FormLemmas,
  `PM.WithoutRed.FromL, `PM.WithoutRed.GivesSimilar, `PM.WithoutRed.GrantedIdentity, `PM.WithoutRed.GrantedSimilar, `PM.WithoutRed.Guided,
  `PM.WithoutRed.HoldsClosed, `PM.WithoutRed.HoldsFields, `PM.WithoutRed.HoldsHand, `PM.WithoutRed.HoldsHandB, `PM.WithoutRed.HoldsHandC,
  `PM.WithoutRed.HoldsHandD, `PM.WithoutRed.HoldsHandE, `PM.WithoutRed.HoldsHandF, `PM.WithoutRed.HoldsHandG, `PM.WithoutRed.HoldsHandI,
  `PM.WithoutRed.HoldsHandJ, `PM.WithoutRed.HoldsParts, `PM.WithoutRed.HoldsSimilar, `PM.WithoutRed.HoldsStar40, `PM.WithoutRed.HoldsStar43,
  `PM.WithoutRed.HoldsStar43Classes, `PM.WithoutRed.HoldsStar60, `PM.WithoutRed.HoldsStar61, `PM.WithoutRed.HoldsStar62, `PM.WithoutRed.HoldsStar70,
  `PM.WithoutRed.HoldsStar71A, `PM.WithoutRed.HoldsStar71B, `PM.WithoutRed.HoldsStar71C, `PM.WithoutRed.HoldsStar72A, `PM.WithoutRed.HoldsStar72B,
  `PM.WithoutRed.HoldsStar72C, `PM.WithoutRed.HoldsStar73, `PM.WithoutRed.HoldsStar73E, `PM.WithoutRed.HoldsStar73F, `PM.WithoutRed.HoldsStar73G,
  `PM.WithoutRed.HoldsStar73H, `PM.WithoutRed.IfItHeld, `PM.WithoutRed.LGivesBack, `PM.WithoutRed.MatricesClosed, `PM.WithoutRed.MatricesStar40,
  `PM.WithoutRed.MatricesStar41, `PM.WithoutRed.MatricesStar43, `PM.WithoutRed.OneStep.Deduction, `PM.WithoutRed.OneStep.Limits,
  `PM.WithoutRed.OneStep.Powers, `PM.WithoutRed.OneStep.Product, `PM.WithoutRed.OneStep.Separate, `PM.WithoutRed.OneStep.Similar,
  `PM.WithoutRed.OneStep.Statement, `PM.WithoutRed.OneStep.Written, `PM.WithoutRed.OneUnitClass, `PM.WithoutRed.OneUnitClassMore,
  `PM.WithoutRed.TwoSteps.Back41, `PM.WithoutRed.TwoSteps.Back73a, `PM.WithoutRed.TwoSteps.Carried, `PM.WithoutRed.TwoSteps.Cols,
  `PM.WithoutRed.TwoSteps.IdentGiven, `PM.WithoutRed.TwoSteps.Match, `PM.WithoutRed.TwoSteps.Pairings, `PM.WithoutRed.TwoSteps.Rows60,
  `PM.WithoutRed.TwoSteps.Rows71, `PM.WithoutRed.TwoSteps.Rows72, `PM.WithoutRed.TwoSteps.Rows73, `PM.WithoutRed.TwoSteps.Sim73a,
  `PM.WithoutRed.TwoSteps.Sim73b, `PM.WithoutRed.TwoSteps.Sim73c, `PM.WithoutRed.TwoSteps.Sim73d, `PM.WithoutRed.TwoSteps.Sim73e,
  `PM.WithoutRed.TwoSteps.Sim73f, `PM.WithoutRed.TwoSteps.Sim73g, `PM.WithoutRed.TwoSteps.SimBridge, `PM.WithoutRed.TwoSteps.SimForms,
  `PM.WithoutRed.TwoSteps.SimOnly, `PM.WithoutRed.TwoSteps.SimOnly73, `PM.WithoutRed.TwoSteps.SimOrders, `PM.WithoutRed.TwoSteps.SimUp,
  `PM.WithoutRed.TwoSteps.ToStar81,
  `PM.WithoutRed.NoUnitClass, `PM.WithoutRed.SomeLetters, `PM.WithoutRed.FormulaSigns,
  `PM.WithoutRed.Operations, `PM.WithoutRed.Reads,
  `PM.WithoutRed.RowMissing, `PM.WithoutRed.Separated, `PM.WithoutRed.SimilarCoded, `PM.WithoutRed.SimilarGiven, `PM.WithoutRed.SimilarGivenC,
  `PM.WithoutRed.SimilarGranted, `PM.WithoutRed.SimilarGrantedB, `PM.WithoutRed.SimilarMarked, `PM.WithoutRed.SimilarNotGiven,
  `PM.WithoutRed.SimilarSteps, `PM.WithoutRed.SumsNotGiven, `PM.WithoutRed.Supports, `PM.WithoutRed.ThreePlaces, `PM.WithoutRed.TwoSteps.Apart,
  `PM.WithoutRed.TwoSteps.Chain, `PM.WithoutRed.TwoSteps.Chain1, `PM.WithoutRed.TwoSteps.Chain2, `PM.WithoutRed.TwoSteps.Chain3,
  `PM.WithoutRed.TwoSteps.Chain4, `PM.WithoutRed.TwoSteps.Chain5, `PM.WithoutRed.TwoSteps.Chain6, `PM.WithoutRed.TwoSteps.Chain7,
  `PM.WithoutRed.TwoSteps.Chapters, `PM.WithoutRed.TwoSteps.Col, `PM.WithoutRed.TwoSteps.Command, `PM.WithoutRed.TwoSteps.Converse,
  `PM.WithoutRed.TwoSteps.Exact, `PM.WithoutRed.TwoSteps.Hand37, `PM.WithoutRed.TwoSteps.Hand40, `PM.WithoutRed.TwoSteps.Hand41,
  `PM.WithoutRed.TwoSteps.Hand42, `PM.WithoutRed.TwoSteps.Joined, `PM.WithoutRed.TwoSteps.Links, `PM.WithoutRed.TwoSteps.Rows38c,
  `PM.WithoutRed.TwoSteps.Rows38x, `PM.WithoutRed.TwoSteps.Rows38y, `PM.WithoutRed.TwoSteps.Rows40a, `PM.WithoutRed.TwoSteps.Rows40b,
  `PM.WithoutRed.TwoSteps.Rows41a, `PM.WithoutRed.TwoSteps.Rows41b, `PM.WithoutRed.TwoSteps.Rows42, `PM.WithoutRed.TwoSteps.Rows43,
  `PM.WithoutRed.TwoSteps.Rows52, `PM.WithoutRed.TwoSteps.Same, `PM.WithoutRed.TwoSteps.Signs, `PM.WithoutRed.TwoSteps.Strength,
  `PM.WithoutRed.TwoSteps.Sums, `PM.WithoutRed.TwoSteps.Tags, `PM.WithoutRed.TwoSteps.Tall, `PM.WithoutRed.TwoSteps.Whole, `PM.WithoutRed.Valued,
  `PM.WithoutRed.Induction.Forcing, `PM.WithoutRed.Induction.Formulas, `PM.WithoutRed.Induction.Chains,
  `PM.WithoutRed.Induction.Structure, `PM.WithoutRed.Induction.Extensional, `PM.WithoutRed.Induction.Ancestral,
  `PM.WithoutRed.Induction.Refuted, `PM.WithoutRed.Induction.Predicative, `PM.WithoutRed.Induction.NoDefinition,
  `PM.WithoutRed.Induction.Page55, `PM.WithoutRed.Induction.Grant, `PM.WithoutRed.Induction.MapWritten,
  `PM.WithoutRed.Induction.Limits, `PM.WithoutRed.Induction.Relations,
  `PM.WithoutRed.AppendixB.Grammar, `PM.WithoutRed.AppendixB.Deduction, `PM.WithoutRed.AppendixB.Extensionality,
  `PM.WithoutRed.AppendixB.Inductive, `PM.WithoutRed.AppendixB.Identity, `PM.WithoutRed.AppendixB.Structure,
  `PM.WithoutRed.AppendixB.Refuted, `PM.WithoutRed.AppendixB.Support, `PM.WithoutRed.AppendixB.AllOrders,
  `PM.WithoutRed.AppendixB.Cantor, `PM.WithoutRed.AppendixB.Sums, `PM.WithoutRed.AppendixB.ImplicationA,
  `PM.WithoutRed.AppendixB.Infinity,
  `PM.WithoutRed.TwoRows, `PM.WithoutRed.Similar, `PM.WithoutRed.Rows, `PM.WithoutRed.SchroederBernstein, `PM.WithoutRed.SchroederBernsteinSteps,
  `PM.WithoutRed.SchroederBernsteinOrder, `PM.WithoutRed.SchroederBernsteinAssigned, `PM.WithoutRed.SchroederBernsteinRule,
  `PM.WithoutRed.SchroederBernsteinAnyOrder, `PM.WithoutRed.SchroederBernsteinOrders, `PM.WithoutRed.SimilarOrders, `PM.WithoutRed.ManyRows,
  `PM.WithoutRed.ManyRowsCount, `PM.WithoutRed.SchroederBernsteinSecondOrder, `PM.WithoutRed.SchroederBernsteinWeaker, `PM.WithoutRed.SchroederBernsteinSupposed,
  `PM.WithoutRed.CorrelationsOfEachOrder, `PM.WithoutRed.UnitClasses, `PM.WithoutRed.AssignedSections, `PM.WithoutRed.SchroederBernsteinSigns,
  `PM.WithoutRed.ColouredRows, `PM.WithoutRed.SchroederBernsteinPredicativeClasses,
  `PM.WithoutRed.Families, `PM.WithoutRed.SchroederBernsteinClasses,
  `PM.StylesDiffer, `PM.Models.Tables, `PM.Reducibility.Extension,
  `PM.Reducibility.Combination, `PM.Reducibility.NthOrder, `PM.Reducibility.Classes,
  `PM.Reducibility.ClassTypes, `PM.Reducibility.ExistenceOfClasses, `PM.Reducibility.ClassContrasts,
  `PM.Types.Raise, `PM.Types.Finite, `PM.Types.Examples, `PM.Types.Significance,
  `PM.Types.SignificancePilot, `PM.Types.TypeFinding,
  `PM.Types.TrueByShape, `PM.Types.KindConditions, `PM.Types.Star63To65,
  `PM.Types.Star63To65Notes, `PM.Types.RangeOfSignificance, `PM.Types.IndexArithmetic,
  `PM.Types.RowsOfSigns, `PM.Types.RowsCompared,
  `PM.Found9.ToStar10, `PM.Found9.FromStar10, `PM.Found9.Equiv, `PM.Found9.Herbrand,
  `PM.Found9.Expr, `PM.Found9.Completeness, `PM.Found9.RepPrenex, `PM.Found9.RepOneVar,
  `PM.Found9.Orders, `PM.Found9.RepAll, `PM.Found9.NoDummy,
  `Checks.PinnedStatements]

/-- (m) Meta code: programs run by the elaborator or by the tools, part of no proof. -/
def metaModules : List Name := [`PM.WithoutRed.Letters, `PM.WithoutRed.Deduce, `PM.WithoutRed.Spare, `PM.WithoutRed.Tableau, `PM.WithoutRed.Refute, `PM.WithoutRed.Reader, `PM.WithoutRed.FoProofs, `PM.Found9.SearchTactic,
  `PM.Found9.DrinkerTactic, `Checks.Canon, `Checks.StructureFiles]

/-- Entry files: imports only, no declarations. -/
def entryModules : List Name := [`PM, `PM.Vol1, `PM.Found9]

def isRepoModule (m : Name) : Bool := (`PM).isPrefixOf m || (`Checks).isPrefixOf m

/-- A check theorem (docs/NAMING.md): its last component begins `check_`. Checks are counted apart
    from the group of their module, as their own column. -/
def isCheck (c : Name) : Bool :=
  match c with
  | .str _ s => s.startsWith "check_"
  | _ => false

def groupOf (m : Name) : Option String :=
  if derivationModules.contains m then some "derivations"
  else if foundationModules.contains m then some "foundations"
  else if metatheoryModules.contains m then some "metatheory"
  else if metaModules.contains m then some "meta"
  else if entryModules.contains m then some "entry"
  else none

def modOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

/-! ## Kernel facts named in the report -/

/-- The Nat operations the kernel's type checker is said to compute on literals (GMP-backed); the
    probes below check each one (in Lean 4.34.1, `Nat.log2` is not among them). -/
def natAccelOps : List Name := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd,
  ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
  ``Nat.pow, ``Nat.log2]

/-- Other constants the kernel knows by name, or that mark a computation done by the kernel. -/
def specialConsts : List Name := [``Nat, ``Nat.zero, ``Nat.succ, ``String, ``Char, ``Eq, ``HEq,
  ``Lean.reduceBool, ``Lean.reduceNat, ``Lean.ofReduceBool, ``Lean.ofReduceNat,
  ``Lean.trustCompiler, ``of_decide_eq_true, ``of_decide_eq_false, ``Decidable.decide]

/-! ## Static features of one declaration -/

structure Info where
  feats : Std.HashSet String := {}
  deps : NameSet := {}

def levelFeats (l : Level) : Array String := Id.run do
  let mut out := #[]
  let rec go : Level → Array String → Array String
    | .zero, a => a
    | .succ l, a => go l a
    | .max l r, a => go r (go l (a.push "level.max"))
    | .imax l r, a => go r (go l (a.push "level.imax"))
    | .param _, a => a.push "level.param"
    | .mvar _, a => a
  out := go l out
  return out

def sortFeat (l : Level) : String :=
  if l.isZero then "sort.Prop"
  else match l.toNat with
    | some 1 => "sort.Type"
    | some _ => "sort.TypeN"
    | none => "sort.poly"

/-- Is `I` an inductive type whose sort is `Prop` (after its parameters and indices)? -/
def inProp (env : Environment) (I : Name) : Bool :=
  match env.find? I with
  | some (.inductInfo v) => match v.type.getForallBody with
    | .sort l => l.isZero
    | _ => false
  | _ => false

/-- A recursor of an inductive in `Prop` that eliminates into every sort: its extra universe
    parameter (the motive's) comes first. -/
def largePropRec? (env : Environment) (r : Name) : Bool :=
  match env.find? r with
  | some (.recInfo v) =>
    match env.find? v.getMajorInduct with
    | some (.inductInfo iv) => inProp env iv.name && v.levelParams.length > iv.levelParams.length
    | _ => false
  | _ => false

/-- Walk an expression once (shared subterms once), adding features and named constants. -/
partial def walk (env : Environment) (e : Expr) : StateT (Std.HashSet Expr) (StateM Info) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  let add (f : String) : StateT (Std.HashSet Expr) (StateM Info) Unit :=
    modifyThe Info fun i => { i with feats := i.feats.insert f }
  match e with
  | .sort l =>
    add (sortFeat l)
    for f in levelFeats l do add f
  | .const c us =>
    modifyThe Info fun i => { i with deps := i.deps.insert c }
    for u in us do for f in levelFeats u do add f
    if largePropRec? env c then
      if let some u := us.head? then
        unless u.isZero do add "rec.largeElimFromProp.used"
    if let some (.recInfo v) := env.find? c then
      if v.k then add "rec.k.used"
  | .lit (.natVal _) => add "lit.nat"
  | .lit (.strVal _) => add "lit.string"
  | .proj _ _ b => add "expr.proj"; walk env b
  | .letE _ t v b _ => add "expr.let"; walk env t; walk env v; walk env b
  | .app f a => walk env f; walk env a
  | .lam _ t b _ => walk env t; walk env b
  | .forallE _ t b _ => walk env t; walk env b
  | .mdata _ b => walk env b
  | .bvar _ => pure ()
  | .fvar _ | .mvar _ => add "expr.openTerm"

/-! ## Universe levels above `Type` -/

/-- The least value of a level: its parameters at 0. -/
def leastLevel (l : Level) : Nat :=
  ((l.substParams fun _ => some Level.zero).normalize.toNat).getD 0

/-- The nodes of an expression at a universe level of 2 or more (`Sort 2` is `Type 1`), each shared
    subterm once: a sort (`Type 1`, `Sort (u + 2)`), or a constant with such a universe argument
    (`PM.Ty.casesOn.{2}`), which `sortFeat` does not see. -/
partial def highLevels (e : Expr) : StateT (Std.HashSet Expr) (StateM (Std.HashSet String)) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  match e with
  | .sort l => if leastLevel l ≥ 2 then modifyThe (Std.HashSet String) (·.insert s!"{e}")
  | .const _ us => if us.any (leastLevel · ≥ 2) then modifyThe (Std.HashSet String) (·.insert s!"{e}")
  | .app f a => highLevels f; highLevels a
  | .lam _ t b _ | .forallE _ t b _ => highLevels t; highLevels b
  | .letE _ t v b _ => highLevels t; highLevels v; highLevels b
  | .mdata _ b | .proj _ _ b => highLevels b
  | _ => pure ()

/-- The nodes at a level of 2 or more in a declaration's type, and in its value. -/
def highLevelsOf (ci : ConstantInfo) : Array String × Array String :=
  let run (e : Expr) : Array String :=
    (((highLevels e).run {}).run {}).2.toArray.qsort (· < ·)
  let value? : Option Expr := match ci with
    | .defnInfo v => some v.value | .thmInfo v => some v.value | .opaqueInfo v => some v.value
    | _ => none
  (run ci.type, (value?.map run).getD #[])

def structureLike (v : InductiveVal) : Bool :=
  v.all.length == 1 && v.ctors.length == 1 && v.numIndices == 0 && !v.isRec

def infoOf (env : Environment) (ci : ConstantInfo) : Info := Id.run do
  let mut fs : Array String := #[]
  let mut deps : NameSet := {}
  let c := ci.name
  unless ci.levelParams.isEmpty do fs := fs.push "decl.universePolymorphic"
  match ci with
  | .axiomInfo _ => fs := fs.push "decl.axiom"
  | .defnInfo v =>
    fs := fs.push "decl.definition"
    fs := fs.push (match v.safety with
      | .safe => "def.safe" | .partial => "def.partial" | .unsafe => "def.unsafeSafety")
    fs := fs.push (match v.hints with
      | .opaque => "def.hints.opaque" | .abbrev => "def.hints.abbrev" | .regular _ => "def.hints.regular")
  | .thmInfo _ => fs := fs.push "decl.theorem"
  | .opaqueInfo v =>
    fs := fs.push "decl.opaque"
    if v.isUnsafe then fs := fs.push "opaque.unsafeFlag"
  | .quotInfo v =>
    fs := fs.push "decl.quotPrimitive"
    for q in [``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Eq] do deps := deps.insert q
    let _ := v
  | .inductInfo v =>
    fs := fs.push "decl.inductive"
    if v.numIndices > 0 then fs := fs.push "ind.indexed"
    if v.all.length > 1 then fs := fs.push "ind.mutual"
    if v.numNested > 0 then fs := fs.push "ind.nested"
    if v.isRec then fs := fs.push "ind.recursive"
    if v.isReflexive then fs := fs.push "ind.reflexive"
    if v.isUnsafe then fs := fs.push "ind.unsafeFlag"
    if v.numIndices == 0 && v.all.length == 1 && v.numNested == 0 then fs := fs.push "ind.plain"
    if inProp env c then fs := fs.push "ind.prop"
    if structureLike v then
      fs := fs.push "ind.structureLike"
      if let some (.ctorInfo cv) := env.find? v.ctors.head! then
        if cv.numFields == 0 then fs := fs.push "ind.structureLike.noFields"
    for n in v.all do
      deps := deps.insert n
      deps := deps.insert (mkRecName n)
    for n in v.ctors do deps := deps.insert n
  | .ctorInfo v =>
    fs := fs.push "decl.constructor"
    deps := deps.insert v.induct
  | .recInfo v =>
    fs := fs.push "decl.recursor"
    if v.k then fs := fs.push "rec.k"
    if largePropRec? env c then fs := fs.push "rec.largeElimFromProp"
    for n in v.all do deps := deps.insert n
  -- the elaborator's and the compiler's attributes (the kernel reads neither)
  if ci matches .defnInfo _ | .thmInfo _ | .opaqueInfo _ then
    match getReducibilityStatusCore env c with
    | .irreducible => fs := fs.push "attr.irreducible"
    | .reducible => fs := fs.push "attr.reducible"
    | _ => pure ()
  if (Compiler.getImplementedBy? env c).isSome then fs := fs.push "attr.implementedBy"
  if isExtern env c then fs := fs.push "attr.externAttr"
  if (`_unsafe_rec).isSuffixOf c then fs := fs.push "name.unsafeRec"
  -- the nodes of the type and the value
  let value? : Option Expr := match ci with
    | .defnInfo v => some v.value | .thmInfo v => some v.value | .opaqueInfo v => some v.value
    | _ => none
  let go : StateT (Std.HashSet Expr) (StateM Info) Unit := do
    walk env ci.type
    if let some v := value? then walk env v
  let ((_, _), i) := (go.run {}).run {}
  let mut feats := i.feats
  for f in fs do feats := feats.insert f
  for d in i.deps do
    deps := deps.insert d
    if natAccelOps.contains d then feats := feats.insert s!"nat.op.{d}"
    if specialConsts.contains d then feats := feats.insert s!"const.{d}"
    match env.find? d with
    | some (.quotInfo _) => feats := feats.insert s!"quot.{d}"
    | some (.axiomInfo _) => feats := feats.insert s!"axiom.{d}"
    | _ => pure ()
  return { feats, deps }

/-! ## Closures, columns, the report -/

/-- The static information of `roots` and of everything they reach. -/
def collectInfos (env : Environment) (roots : Array Name) : Except String (Std.HashMap Name Info) := do
  let mut infos : Std.HashMap Name Info := {}
  let mut todo := roots
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if infos.contains c then continue
    let some ci := env.find? c | throw s!"unknown constant {c}"
    let i := infoOf env ci
    infos := infos.insert c i
    for d in i.deps do unless infos.contains d do todo := todo.push d
  return infos

/-- The closure of `roots`, with for each member the declaration through which it was first reached
    (breadth first, so a shortest path). -/
def closureWithParents (infos : Std.HashMap Name Info) (roots : Array Name) :
    Std.HashMap Name Name := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  for r in roots do parent := parent.insert r .anonymous
  let mut layer := roots
  while !layer.isEmpty do
    let mut next := #[]
    for c in layer do
      if let some i := infos.get? c then
        for d in (i.deps.toArray.qsort Name.lt) do
          unless parent.contains d do
            parent := parent.insert d c
            next := next.push d
    layer := next
  return parent

def closure (infos : Std.HashMap Name Info) (roots : Array Name) : NameSet :=
  (closureWithParents infos roots).fold (fun s c _ => s.insert c) {}

/-- The path from a root to `c`. -/
def pathTo (parent : Std.HashMap Name Name) (c : Name) : Array Name := Id.run do
  let mut out := #[c]
  let mut cur := c
  for _ in [:10000] do
    match parent.get? cur with
    | some p => if p.isAnonymous then break else out := out.push p; cur := p
    | none => break
  return out.reverse

/-- Does the type of `c` name a constant of the `Lean` namespace? Then `c` is notation or meta code
    (syntax, macros, elaborators and what Lean generates for them), whatever its module. -/
def isNotation (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some ci => (ci.type.getUsedConstants.any fun d => (`Lean).isPrefixOf d)
  | none => false

/-- Names for examples: the ones written by hand first, then by their text. -/
def exampleOrder (a b : Name) : Bool :=
  if a.isInternalDetail != b.isInternalDetail then !a.isInternalDetail else a.toString < b.toString

def featureTable (infos : Std.HashMap Name Info) (decls : Array Name)
    (parent? : Option (Std.HashMap Name Name) := none) (nEx : Nat := 5) : Json := Id.run do
  let mut byFeat : Std.HashMap String (Array Name) := {}
  for c in decls do
    if let some i := infos.get? c then
      for f in i.feats do byFeat := byFeat.insert f ((byFeat.getD f #[]).push c)
  let keys := byFeat.toArray.map (·.1) |>.qsort (· < ·)
  return Json.mkObj <| keys.toList.map fun f =>
    let cs := (byFeat.getD f #[]).qsort exampleOrder
    let why := match parent? with
      | some p => [("path", toJson ((pathTo p cs[0]!).map (·.toString)))]
      | none => []
    (f, Json.mkObj ([("count", toJson cs.size),
      ("examples", toJson ((cs.extract 0 nEx).map (·.toString)))] ++ why))

/-- Every declaration of `decls` with each feature (all of them, for merging sets across runs). -/
def featureSets (infos : Std.HashMap Name Info) (decls : Array Name) : Json := Id.run do
  let mut byFeat : Std.HashMap String (Array Name) := {}
  for c in decls do
    if let some i := infos.get? c then
      for f in i.feats do byFeat := byFeat.insert f ((byFeat.getD f #[]).push c)
  let keys := byFeat.toArray.map (·.1) |>.qsort (· < ·)
  return Json.mkObj <| keys.toList.map fun f =>
    (f, toJson (((byFeat.getD f #[]).qsort exampleOrder).map (·.toString)))

def kindCounts (env : Environment) (decls : Array Name) : Json := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for c in decls do
    let k := match env.find? c with
      | some (.axiomInfo _) => "axiom" | some (.defnInfo _) => "definition"
      | some (.thmInfo _) => "theorem" | some (.opaqueInfo _) => "opaque"
      | some (.quotInfo _) => "quot" | some (.inductInfo _) => "inductive"
      | some (.ctorInfo _) => "constructor" | some (.recInfo _) => "recursor" | none => "?"
    m := m.insert k (m.getD k 0 + 1)
  return Json.mkObj (m.toList.map fun (k, n) => (k, toJson n))

/-! ## The kernel re-check -/

/-- The renamed copy of a theorem, definition or opaque constant, if it is one the kernel checks. -/
def copyDecl (ci : ConstantInfo) : Option Declaration :=
  let n := ci.name ++ `_kernelCensusCopy
  match ci with
  | .thmInfo v => some (.thmDecl { v with name := n, all := [n] })
  | .defnInfo v =>
    if v.safety matches .safe then some (.defnDecl { v with name := n, all := [n] }) else none
  | .opaqueInfo v => if v.isUnsafe then none else some (.opaqueDecl { v with name := n, all := [n] })
  | _ => none

structure Recheck where
  unfolded : Std.HashMap Name (Array Name) := {}  -- declaration ↦ the constants unfolded
  total : Std.HashMap Name Nat := {}              -- declaration ↦ the number of unfoldings
  failed : Array Name := #[]
  skipped : Array Name := #[]

def recheck (env : Environment) (decls : Array Name) : Recheck := Id.run do
  let opts : Options := maxHeartbeats.set ({} : Options) 0
  let kenv := (env.toKernelEnv.enableDiag true)
  let mut r : Recheck := {}
  for c in decls do
    let some ci := env.find? c | continue
    let some d := copyDecl ci | do r := { r with skipped := r.skipped.push c }; continue
    match Kernel.Environment.addDecl kenv opts d with
    | .ok k' =>
      let m := k'.getDiagnostics.unfoldCounter
      let names := m.toList.map (·.1) |>.toArray
      r := { r with unfolded := r.unfolded.insert c names,
                    total := r.total.insert c (m.foldl (fun a _ n => a + n) 0) }
    | .error _ => r := { r with failed := r.failed.push c }
  return r

/-- What kind of constant the kernel unfolded. -/
def unfoldClasses (env : Environment) (u : Name) : Array String := Id.run do
  let mut out := #[]
  out := out.push (if isRepoModule (modOf env u) then "unfold.repository" else "unfold.core")
  match env.find? u with
  | some (.thmInfo _) => out := out.push "unfold.theorem"
  | some (.defnInfo v) =>
    out := out.push (match v.hints with
      | .opaque => "unfold.hints.opaque" | .abbrev => "unfold.hints.abbrev"
      | .regular _ => "unfold.hints.regular")
  | some (.opaqueInfo _) => out := out.push "unfold.opaque"
  | some (.recInfo _) => out := out.push "unfold.recursor"
  | some (.quotInfo _) => out := out.push "unfold.quot"
  | _ => out := out.push "unfold.other"
  if getReducibilityStatusCore env u matches .irreducible then out := out.push "unfold.attr.irreducible"
  if (Compiler.getImplementedBy? env u).isSome then out := out.push "unfold.attr.implementedBy"
  if isExtern env u then out := out.push "unfold.attr.externAttr"
  if natAccelOps.contains u then out := out.push s!"unfold.nat.op.{u}"
  if [`String, `Char, `ByteArray].any (·.isPrefixOf u) then out := out.push "unfold.stringInternals"
  return out

def unfoldTable (env : Environment) (r : Recheck) (decls : Array Name) : Json := Id.run do
  let mut byFeat : Std.HashMap String (Array Name) := {}
  let mut consts : Std.HashMap String NameSet := {}
  let mut nChecked := 0
  let mut nAny := 0
  for c in decls do
    let some us := r.unfolded.get? c | continue
    nChecked := nChecked + 1
    if !us.isEmpty then nAny := nAny + 1
    let mut fs : Std.HashSet String := {}
    for u in us do
      for f in unfoldClasses env u do
        fs := fs.insert f
        consts := consts.insert f ((consts.getD f {}).insert u)
    for f in fs do byFeat := byFeat.insert f ((byFeat.getD f #[]).push c)
  let keys := byFeat.toArray.map (·.1) |>.qsort (· < ·)
  let heavy := (decls.filterMap fun c => (r.total.get? c).map (c, ·)).qsort
    (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1.toString < b.1.toString))
  let inSet (s : Array Name) := s.filter decls.contains
  return Json.mkObj [
    ("checked", toJson nChecked), ("unfoldedAnything", toJson nAny),
    ("failed", toJson ((inSet r.failed).map (·.toString))),
    ("skipped", toJson (inSet r.skipped).size),
    ("totalUnfoldings", toJson (heavy.foldl (fun a (_, n) => a + n) 0)),
    ("heaviest", toJson ((heavy.extract 0 10).map fun (c, n) => Json.mkObj
      [("decl", toJson c.toString), ("unfoldings", toJson n)])),
    ("features", Json.mkObj <| keys.toList.map fun f =>
      let cs := (byFeat.getD f #[]).qsort exampleOrder
      let us := ((consts.getD f {}).toArray).qsort exampleOrder
      (f, Json.mkObj [("count", toJson cs.size),
        ("examples", toJson ((cs.extract 0 5).map (·.toString))),
        ("constants", toJson us.size),
        ("constantExamples", toJson ((us.extract 0 8).map (·.toString)))]))]

/-- Probes of the kernel's Nat acceleration: `op a b = c` by `Eq.refl`, with large literals. -/
def natProbes (env : Environment) : Json := Id.run do
  let big : Nat := 2 ^ 200 + 12345
  let mid : Nat := 2 ^ 130 + 777
  let cases : List (Name × Nat × Nat × Expr) := [
    (``Nat.add, big, mid, mkRawNatLit (big + mid)), (``Nat.sub, big, mid, mkRawNatLit (big - mid)),
    (``Nat.mul, big, mid, mkRawNatLit (big * mid)), (``Nat.div, big, mid, mkRawNatLit (big / mid)),
    (``Nat.mod, big, mid, mkRawNatLit (big % mid)), (``Nat.gcd, big, mid, mkRawNatLit (Nat.gcd big mid)),
    (``Nat.beq, big, big, mkConst ``Bool.true), (``Nat.ble, mid, big, mkConst ``Bool.true),
    (``Nat.land, big, mid, mkRawNatLit (big &&& mid)), (``Nat.lor, big, mid, mkRawNatLit (big ||| mid)),
    (``Nat.xor, big, mid, mkRawNatLit (big ^^^ mid)),
    (``Nat.shiftLeft, big, 300, mkRawNatLit (big <<< 300)),
    (``Nat.shiftRight, big, 100, mkRawNatLit (big >>> 100)),
    (``Nat.pow, mid, 40, mkRawNatLit (mid ^ 40)), (``Nat.log2, big, 0, mkRawNatLit (Nat.log2 big))]
  let opts : Options := maxHeartbeats.set ({} : Options) 0
  let kenv := env.toKernelEnv.enableDiag true
  let mut out := #[]
  for (op, a, b, res) in cases do
    let lhs := if op == ``Nat.log2 then mkApp (mkConst op) (mkRawNatLit a)
      else mkApp2 (mkConst op) (mkRawNatLit a) (mkRawNatLit b)
    let ty := if op == ``Nat.beq || op == ``Nat.ble then mkConst ``Bool else mkConst ``Nat
    let stmt := mkApp3 (mkConst ``Eq [1]) ty lhs res
    let prf := mkApp2 (mkConst ``Eq.refl [1]) ty lhs
    let n := (`KernelCensus.probe).str op.toString
    let d := Declaration.thmDecl { name := n, levelParams := [], type := stmt, value := prf, all := [n] }
    let (ok, us) : Bool × List String := match Kernel.Environment.addDecl kenv opts d with
      | .ok k' => (true, k'.getDiagnostics.unfoldCounter.toList.map fun (u, _) => u.toString)
      | .error _ => (false, [])
    out := out.push (Json.mkObj [("op", toJson op.toString), ("checked", toJson ok),
      ("unfolded", toJson us), ("accelerated", toJson (ok && !us.contains op.toString))])
  return toJson out

end KernelCensus

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
open KernelCensus in
#eval show CommandElabM Unit from do
  let mode := (← IO.getEnv "PM_CENSUS_MODE").getD "full"
  let path := (← IO.getEnv "PM_CENSUS_OUT").getD ".lake/kernel_census/census.json"
  if let some d := (System.FilePath.mk path).parent then IO.FS.createDirAll d
  let t0 ← IO.monoMsNow
  let env ← getEnv
  -- the repository's declarations, by group; a module of the repository in no group stops the run
  let mut groups : Std.HashMap String (Array Name) := {}
  for (c, _) in env.constants.toList do
    let m := modOf env c
    unless isRepoModule m do continue
    let some g := groupOf m | throwError "module {m} is in no group of the census (scripts/kernel_census/KernelCensus.lean)"
    let g := if g != "entry" && isNotation env c then "meta" else g
    let g := if g != "entry" && g != "meta" && isCheck c then "checks" else g
    groups := groups.insert g ((groups.getD g #[]).push c)
  unless (groups.getD "entry" #[]).isEmpty do
    throwError "entry files declare {groups.getD "entry" #[]}"
  -- every declaration's static information, for everything reachable from the repository (in mode
  -- `ratchet`, not from the meta code: two thirds of the walk, and not needed by the ratchet)
  let walked := (if mode == "ratchet" then ["derivations", "foundations", "metatheory", "checks"]
    else ["derivations", "foundations", "metatheory", "checks", "meta"]).foldl
      (fun a g => a ++ groups.getD g #[]) #[]
  let infos ← match collectInfos env walked with
    | .ok i => pure i
    | .error e => throwError e
  let t1 ← IO.monoMsNow
  let sorted (s : NameSet) : Array Name := s.toArray.qsort Name.lt
  let isRepo (c : Name) : Bool := isRepoModule (modOf env c)
  let gA := groups.getD "derivations" #[]
  let gF := groups.getD "foundations" #[]
  let gB := groups.getD "metatheory" #[]
  let gM := groups.getD "meta" #[]
  let gC := groups.getD "checks" #[]
  let pA := closureWithParents infos gA
  let clA := closure infos gA
  let pAFB := closureWithParents infos (gA ++ gF ++ gB)
  let clAFB := closure infos (gA ++ gF ++ gB)
  let pM := closureWithParents infos gM
  let clM := closure infos gM
  let pC := closureWithParents infos gC
  let clC := closure infos gC
  let core := (sorted clAFB).filter (!isRepo ·)
  let metaCore := (sorted clM).filter fun c => !isRepo c && !clAFB.contains c
  -- the derivation theorems proper: a theorem of the repository concluding `Thm`, `QThm` or `Thm9`
  let derivHeads := [``PM.Thm, ``PM.QThm, ``PM.F9.Thm9]
  let mut proper := #[]
  for c in gA ++ gF ++ gB do
    if let some (.thmInfo v) := env.find? c then
      if derivHeads.any (v.type.getForallBody.getAppFn.constName? == some ·) then proper := proper.push c
  let pP := closureWithParents infos proper
  let clP := closure infos proper
  -- meta code reached from a proof: there should be none
  let gMs : NameSet := gM.foldl (·.insert ·) {}
  let metaReached := (sorted clAFB).filter gMs.contains
  -- axioms: which repository declarations depend on each
  -- (everything from which an axiom is reachable, by the reversed uses)
  let mut usedBy : Std.HashMap Name (Array Name) := {}
  for (c, i) in infos.toList do
    for d in i.deps do usedBy := usedBy.insert d ((usedBy.getD d #[]).push c)
  let axioms := (infos.toList.filterMap fun (c, _) =>
    if env.find? c matches some (.axiomInfo _) then some c else none).toArray.qsort Name.lt
  let mut reaching : Std.HashMap Name NameSet := {}
  for a in axioms do
    let mut seen : NameSet := ({} : NameSet).insert a
    let mut todo := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      for u in usedBy.getD c #[] do
        unless seen.contains u do
          seen := seen.insert u
          todo := todo.push u
    reaching := reaching.insert a seen
  let users (ds : Array Name) : Std.HashMap Name (Array Name) := Id.run do
    let mut m := {}
    for a in axioms do
      let r := reaching.getD a {}
      let us := (ds.filter r.contains).qsort Name.lt
      unless us.isEmpty do m := m.insert a us
    return m
  -- the declarations that the rule of Checks/StructureFiles.lean sets apart, in the files that tests/structure_files.txt lists, are counted by themselves
  let files ← StructureFiles.listed
  let (gSt, gPm) := (gA ++ gF ++ gB ++ gC).partition (StructureFiles.aboutStructures env files)
  let uAFB := users gPm
  let uSt := users gSt
  let uM := users gM
  let axNames := ((uAFB.toList ++ uM.toList).map (·.1)).eraseDups.toArray.qsort Name.lt
  let axJson := Json.mkObj <| axNames.toList.map fun a => (a.toString, Json.mkObj [
    ("repository", toJson ((uAFB.getD a #[]).map (·.toString))),
    ("structures", toJson (uSt.getD a #[]).size),
    ("meta", toJson ((uM.getD a #[]).map (·.toString)))])
  -- the columns
  let cols : List (String × Array Name × Option (Std.HashMap Name Name)) := [
    ("derivations", gA, none), ("foundations", gF, none), ("metatheory", gB, none),
    ("core", core, some pAFB), ("derivationClosure", sorted clA, some pA),
    ("proofClosure", sorted clP, some pP), ("checks", gC, none), ("checksClosure", sorted clC, some pC),
    ("meta", gM, none), ("metaCore", metaCore, some pM)]
  let colsJson := cols.map fun (k, ds, p) => (k, Json.mkObj [("declarations", toJson ds.size),
    ("kinds", kindCounts env ds), ("features", featureTable infos ds p)])
  -- universe levels above `Type`, as sorts or as universe arguments of constants
  let highJson (ds : Array Name) (p : Std.HashMap Name Name) : Json := toJson <| ds.filterMap fun c =>
    match (env.find? c).map highLevelsOf with
    | some (ty, val) =>
      if ty.isEmpty && val.isEmpty then none
      else some (Json.mkObj [("decl", toJson c.toString), ("type", toJson ty), ("value", toJson val),
        ("path", toJson ((pathTo p c).map (·.toString)))])
    | none => none
  let highLevelsJson := Json.mkObj [("proofClosure", highJson (sorted clP) pP),
    ("derivationClosure", highJson (sorted clA) pA)]
  let checksByModule : Std.HashMap String Nat := gC.foldl (init := {}) fun m c =>
    let k := (modOf env c).toString
    m.insert k (m.getD k 0 + 1)
  -- the kernel re-check
  let mut recheckJson := Json.null
  let mut probes := Json.null
  if mode == "full" then
    let r := recheck env (sorted ((sorted clC).foldl (·.insert ·) clAFB))
    recheckJson := Json.mkObj (cols.filterMap fun (k, ds, _) =>
      if k == "meta" || k == "metaCore" then none else some (k, unfoldTable env r ds))
    probes := natProbes env
  let t2 ← IO.monoMsNow
  let j := Json.mkObj [("toolchain", toJson Lean.versionString), ("mode", toJson mode),
    ("modules", Json.mkObj [("derivations", toJson (derivationModules.map (·.toString))),
      ("foundations", toJson (foundationModules.map (·.toString))),
      ("metatheory", toJson (metatheoryModules.map (·.toString))),
      ("meta", toJson (metaModules.map (·.toString))),
      ("entry", toJson (entryModules.map (·.toString)))]),
    ("proofTheorems", toJson proper.size),
    ("checksByModule", Json.mkObj (checksByModule.toList.map fun (m, n) => (m, toJson n))),
    ("closureCore", Json.mkObj [("derivationClosure", toJson ((sorted clA).filter (!isRepo ·)).size),
      ("proofClosure", toJson ((sorted clP).filter (!isRepo ·)).size)]),
    ("metaReached", toJson (metaReached.map (·.toString))),
    ("columns", Json.mkObj colsJson), ("highLevels", highLevelsJson), ("axiomUsers", axJson),
    ("recheck", recheckJson), ("natProbes", probes),
    ("timing", Json.mkObj [("staticMs", toJson (t1 - t0)), ("totalMs", toJson (t2 - t0))])]
  IO.FS.writeFile path (j.pretty 120 ++ "\n")
  logInfo m!"kernel census ({mode}): {gA.size + gF.size + gB.size + gC.size + gM.size} repository declarations ({gC.size} check theorems), {infos.size} walked with their closure; {proper.size} derivation theorems; written to {path}"

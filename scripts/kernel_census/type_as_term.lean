-- Types as terms and universe levels in the closure of the PM derivation theorems, the measurement
-- that docs/ROADMAP.md gives ("What a model of the fragment has to cover"). Run by hand:
--
--   lake env lean scripts/kernel_census/type_as_term.lean
--
-- The set and its closure are the kernel census's (KernelCensus.lean): the derivation theorems are the
-- theorems of the derivation, foundation and metatheory modules, neither notation nor check theorems,
-- whose statement concludes `Thm`, `QThm` or `Thm9` (the census's `proofTheorems`); the closure follows
-- the constants a declaration's type and value name, an inductive type's constructors and recursors,
-- a constructor's type, a recursor's types (the census's `proofClosure`). The module lists below are
-- the census's and must be kept equal to them (tests/test_type_as_term_modules.py checks they are).
-- For comparison it also gives the set an earlier
-- measurement used: the theorems with those conclusions in the derivation modules alone.
--
-- Measured over the closure: (1) constants whose type binds a type (a binder whose type ends in a sort
-- other than Prop, as `V : Ty → Type`); (2) inductive types with a constructor field that holds a type;
-- (3) universe-polymorphic constants; (4) the repository's constants whose statement binds a type
-- below its leading binders, and those whose value does, after a definition's own parameters; (5) the
-- highest universe level a constant is used at, universe parameters set to 0.
import PM
import Checks.PinnedStatements
open Lean

namespace TypeAsTerm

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
def foundationModules : List Name := [`PM.Basic, `PM.Quant, `PM.Rules.Reducibility,
  `PM.Rules.Comprehension, `PM.Found9.Syntax, `PM.Found9.System]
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
def derivHeads : List Name := [``PM.Thm, ``PM.QThm, ``PM.F9.Thm9]

def modOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

def isRepo (env : Environment) (c : Name) : Bool :=
  let m := modOf env c
  (`PM).isPrefixOf m || (`Checks).isPrefixOf m

def isCheck (c : Name) : Bool :=
  match c with
  | .str _ s => s.startsWith "check_"
  | _ => false

def isNotation (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some ci => ci.type.getUsedConstants.any fun d => (`Lean).isPrefixOf d
  | none => false

def concludes (ci : ConstantInfo) : Bool :=
  derivHeads.any (ci.type.getForallBody.getAppFn.constName? == some ·)

/-- The constants the census follows from `ci` (KernelCensus.infoOf). -/
def deps (ci : ConstantInfo) : Array Name := Id.run do
  let mut ds := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then ds := ds ++ v.getUsedConstants
  match ci with
  | .quotInfo _ => ds := ds ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Eq]
  | .inductInfo v => ds := ds ++ v.all.toArray ++ (v.all.map mkRecName).toArray ++ v.ctors.toArray
  | .ctorInfo v => ds := ds.push v.induct
  | .recInfo v => ds := ds ++ v.all.toArray
  | _ => pure ()
  return ds

def closure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in deps ci do unless seen.contains d do todo := todo.push d
  return seen

/-- `e` ends, after its binders, in a sort other than Prop. -/
partial def endsInBigSort : Expr → Bool
  | .forallE _ _ b _ => endsInBigSort b
  | .sort l => !(l.normalize == Level.zero)
  | .mdata _ e => endsInBigSort e
  | _ => false

/-- The binders of `e` whose type ends in a sort other than Prop; with `inPrefix`, not those of its
    leading ∀-binders. -/
partial def bigBinders (e : Expr) (inPrefix : Bool) (acc : Array String := #[]) : Array String :=
  match e with
  | .forallE n t b _ =>
    let acc := if endsInBigSort t && !inPrefix then acc.push s!"{n} : {t}" else acc
    bigBinders b inPrefix (bigBinders t false acc)
  | .lam n t b _ =>
    let acc := if endsInBigSort t then acc.push s!"fun {n} : {t}" else acc
    bigBinders b false (bigBinders t false acc)
  | .app f a => bigBinders a false (bigBinders f false acc)
  | .letE _ t v b _ => bigBinders b false (bigBinders v false (bigBinders t false acc))
  | .mdata _ b | .proj _ _ b => bigBinders b false acc
  | _ => acc

partial def maxLevel (e : Expr) : Nat :=
  let lv (l : Level) : Nat := (l.substParams (fun _ => some Level.zero)).normalize.toNat.getD 0
  match e with
  | .const _ ls => ls.foldl (fun m l => max m (lv l)) 0
  | .sort l => lv l
  | .app f a => max (maxLevel f) (maxLevel a)
  | .lam _ t b _ | .forallE _ t b _ => max (maxLevel t) (maxLevel b)
  | .letE _ t v b _ => max (maxLevel t) (max (maxLevel v) (maxLevel b))
  | .mdata _ b | .proj _ _ b => maxLevel b
  | _ => 0

def sorted (a : Array Name) : List String := ((a.qsort Name.lt).map (·.toString)).toList

end TypeAsTerm

open TypeAsTerm in
/-- The measurements over the closure of `roots`. -/
def report (env : Environment) (label : String) (roots : Array Name) : IO Unit := do
  let cl := closure env roots
  let members := cl.toArray.qsort Name.lt
  IO.println s!"{label}, {roots.size} theorems: closure: {members.size} constants, {(members.filter (isRepo env)).size} of the repository"
  -- (1)
  let typeBinds := members.filter fun c => match env.find? c with
    | some ci => !(bigBinders ci.type false).isEmpty
    | none => false
  IO.println s!"(1) constants whose type binds a type: {typeBinds.size}, {(typeBinds.filter (isRepo env)).size} of the repository"
  -- (2)
  let mut large : Array Name := #[]
  for c in members do
    let some (.inductInfo v) := env.find? c | continue
    for k in v.ctors do
      let some ci := env.find? k | continue
      let mut t := ci.type
      for _ in [:v.numParams] do
        if let .forallE _ _ b _ := t then t := b
      if !(bigBinders t false).isEmpty then
        large := large.push c
        break
  IO.println s!"(2) inductive types with a constructor field that holds a type: {sorted large}"
  -- (3)
  let poly := members.filter fun c => match env.find? c with
    | some ci => !ci.levelParams.isEmpty
    | none => false
  IO.println s!"(3) universe-polymorphic constants: {poly.size}"
  -- (4)
  let mut inStatement : Array Name := #[]
  let mut inValue : Array Name := #[]
  let mut maxLv := 0
  let mut maxAt : Name := .anonymous
  for c in members do
    let some ci := env.find? c | continue
    let v? := ci.value? (allowOpaque := true)
    let m := max (maxLevel ci.type) ((v?.map maxLevel).getD 0)
    if m > maxLv then
      maxLv := m
      maxAt := c
    unless isRepo env c do continue
    unless (bigBinders ci.type true).isEmpty do inStatement := inStatement.push c
    if let some v := v? then
      let mut body := v
      while body.isLambda do body := body.bindingBody!
      unless (bigBinders body false).isEmpty do inValue := inValue.push c
  IO.println s!"(4) repository constants whose statement binds a type below its leading binders: {sorted inStatement}"
  IO.println s!"    whose value binds a type, after a definition's own parameters: {sorted inValue}"
  -- (5)
  IO.println s!"(5) highest universe level used (parameters at 0): {maxLv}, at {maxAt}"

open TypeAsTerm in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut census : Array Name := #[]
  let mut earlier : Array Name := #[]
  for (c, ci) in env.constants.toList do
    let m := modOf env c
    let inGroups := derivationModules.contains m || foundationModules.contains m ||
      metatheoryModules.contains m
    unless inGroups && ci matches .thmInfo _ && concludes ci do continue
    if derivationModules.contains m then earlier := earlier.push c
    unless isNotation env c || isCheck c do census := census.push c
  let tally (cs : Array Name) : List (String × Nat) :=
    (cs.foldl (init := (∅ : Std.HashMap String Nat)) fun m c =>
      m.insert (modOf env c).toString (m.getD (modOf env c).toString 0 + 1)).toList.mergeSort (·.1 < ·.1)
  let onlyCensus := census.filter fun c => !earlier.contains c
  let onlyEarlier := earlier.filter fun c => !census.contains c
  IO.println s!"derivation theorems: {census.size} (the census's set); {earlier.size} in the derivation modules alone"
  IO.println s!"  only in the census's set, by module: {tally onlyCensus}"
  IO.println s!"  only in the other (notation or check theorems): {sorted onlyEarlier}"
  report env "the census's set" census
  report env "the derivation modules alone" earlier

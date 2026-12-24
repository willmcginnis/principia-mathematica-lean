-- The map of which propositions need ✱12·1 or ✱12·11 (docs/REDUCIBILITY_MAP.md): for each numbered proposition whose
-- library proof uses the axiom, look for a structure in which it fails and for a proof without the axiom, and have
-- Lean's kernel check whichever is found, as a theorem. Run by reducibility_map.py, which names the chapters in the
-- environment variable RED_MAP_CHAPTERS and the output file in RED_MAP_OUT. For ✱30 to ✱38 relations_map.py does the same, for
-- docs/REDUCIBILITY_MAP_RELATIONS.md.
--
-- What a search returns is not trusted. A refutation is a theorem `¬ ∀ V, …` and a proof without the axiom one of
-- `QThm S` for every S without the class `Reducibility`; the statement of each is made here from the library's own.
-- Theorems written by hand (PM/WithoutRed/Selected.lean, Periodic.lean, Entries.lean, NoComprehension.lean, Domain.lean,
-- EveryReading.lean, Tagged.lean, Given.lean, ByHand.lean, Renaming.lean, RenamingMatrices.lean, NotGiven.lean, NotGivenClasses.lean,
-- NotGivenBoth.lean, NoProduct.lean, NoImage.lean, LimitContexts.lean, WithContexts.lean, WithClasses.lean, FiniteValuesRelations.lean,
-- FiniteValuesByHand.lean, CountableValues.lean, FirstOrderImages.lean and Uniform.lean) are used in the same way, for the statement
-- made here.
-- Each is added to the environment with `addDecl`, and its axioms are collected: any axiom at all is an error.
import Lean
import PM
import PM.WithoutRed.Selected
import PM.WithoutRed.NoComprehension
import PM.WithoutRed.Refute
import PM.WithoutRed.Domain
import PM.WithoutRed.Assigned
import PM.WithoutRed.Tagged
import PM.WithoutRed.ByHand
import PM.WithoutRed.Renaming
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
open Lean Meta Elab Command PM PM.WithoutRed
open SpareRed (premiss statement)

namespace RedMap
/-! Candidate values, as terms. -/
/-- the type of the values of a shape in constructor form, and its values, as `Sh.T` computes them -/
partial def values (sh : Expr) : MetaM (Expr × List Expr) := do
  let sh ← whnfD sh
  match sh.getAppFnArgs with
  | (``Sh.empty, _) => return (mkConst ``Empty, [])
  | (``Sh.unit, _) => return (mkConst ``Unit, [mkConst ``Unit.unit])
  | (``Sh.bool, _) => return (mkConst ``Bool, [mkConst ``Bool.false, mkConst ``Bool.true])
  | (``Sh.prod, #[A, B]) =>
    let (α, as) ← values A
    let (β, bs) ← values B
    return (mkApp2 (mkConst ``Prod [.zero, .zero]) α β,
      as.flatMap fun a => bs.map fun b => mkApp4 (mkConst ``Prod.mk [.zero, .zero]) α β a b)
  | _ => throwError "not a shape: {sh}"
/-- Has the shape more values than n? Asked before they are listed: a type of functions of functions can have more than fit in
    memory. -/
partial def moreThan (n : Nat) (sh : Expr) : MetaM Bool := return (← left n sh).isNone
where
  /-- how many times over the values fit in n, if they do -/
  left (n : Nat) (sh : Expr) : MetaM (Option Nat) := do
    let fits (k : Nat) : Option Nat := if n < k then none else some (n / k)
    let sh ← whnfD sh
    match sh.getAppFnArgs with
    | (``Sh.prod, #[A, B]) => do
      let some m ← left n A | return none
      left m B
    | (``Sh.bool, _) => return fits 2
    | _ => return fits 1
/-- a long list of values for a letter is cut to its first and last and a few between: a search may fail, never mislead -/
def cut {α} (l : List α) : List α :=
  if l.length ≤ 4 then l else
    let n := l.length
    l.zipIdx.filterMap fun (a, i) => if i == 0 || i == 1 || i == n / 2 - 2 || i == n / 2 || i == n - 1 then some a else none

/-- A finite structure to refute by: its shape for each type, the structure itself, and the theorem that a formula false in it
    is no theorem of a system with neither comprehension nor the axiom. -/
structure Model where
  name : Name
  sh : Expr
  struct : Expr
  no : Expr
def Model.sm (D : Name) : Model :=
  ⟨D, mkApp (mkConst ``SmData.sh) (mkConst D), mkApp (mkConst ``SmData.struct) (mkConst D), mkApp (mkConst ``refute_base) (mkConst D)⟩
def Model.few (D : Name) : Model :=
  ⟨D, mkApp (mkConst ``Few.sh) (mkConst D), mkApp (mkConst ``Few.struct) (mkConst D), mkApp (mkConst ``refute_few) (mkConst D)⟩

/-! The value of a formula in a structure, by a program: the kernel evaluates only the tables of the functions, and then, in
the theorem, the formula at the values found. -/
/-- a formula whose variables are numbered; an application names its table -/
inductive Fml where
  | atom
  | ap (table : Nat) (f x : Nat) (y : Option Nat)
  | neg (p : Fml)
  | or (p q : Fml)
  | all (size : Nat) (p : Fml)
structure Tables where
  /-- the values of each type met -/
  vals : Std.HashMap Expr (Array Expr) := {}
  /-- the application at each type of function met, and the values of the function and its arguments -/
  heads : Array (Expr × Array (Array Expr)) := #[]
  ids : Std.HashMap Expr Nat := {}
abbrev EvalM := StateT Tables MetaM
def valuesOf (D : Model) (τ : Expr) : EvalM (Array Expr) := do
  if let some v := (← get).vals[τ]? then return v
  if ← moreThan 65536 (mkApp D.sh τ) then throwError "too many values: {τ}"
  let v := (← values (mkApp D.sh τ)).2.toArray
  modify fun s => { s with vals := s.vals.insert τ v }
  return v
def tableOf (D : Model) (head : Expr) (τs : List Expr) : EvalM Nat := do
  if let some i := (← get).ids[head]? then return i
  let vs ← τs.mapM (valuesOf D)
  let i := (← get).heads.size
  modify fun s => { s with heads := s.heads.push (head, vs.toArray), ids := s.ids.insert head i }
  return i
partial def numbered (D : Model) (V : Expr) (vars : Array Expr) (p : Expr) : EvalM Fml := do
  let var (x : Expr) : EvalM Nat := do
    let some i := vars.idxOf? x | throwError "no variable: {x}"
    return i
  match p.getAppFnArgs with
  | (``QF.atom, _) => return .atom
  | (``QF.neg, #[_, q]) => return .neg (← numbered D V vars q)
  | (``QF.or, #[_, q, r]) => return .or (← numbered D V vars q) (← numbered D V vars r)
  | (``QF.all, #[_, τ, f]) =>
    let n := (← valuesOf D τ).size
    if n > 64 then throwError "too many values: {τ}"
    withLocalDeclD `x (mkApp V τ) fun x => return .all n (← numbered D V (vars.push x) (f.bindingBody!.instantiate1 x))
  | (``QF.app1, #[_, a, k, f, x]) =>
    let τ ← SpareRed.Tableau.tyForm (mkApp2 (mkConst ``Ty.fn1) a k)
    let #[a, k] := τ.getAppArgs | throwError "no type of function: {τ}"
    return .ap (← tableOf D (mkAppN (mkConst ``QStruct.ap1) #[D.struct, a, k]) [τ, a]) (← var f) (← var x) none
  | (``QF.app2, #[_, a, b, k, f, x, y]) =>
    let τ ← SpareRed.Tableau.tyForm (mkApp3 (mkConst ``Ty.fn2) a b k)
    let #[a, b, k] := τ.getAppArgs | throwError "no type of function: {τ}"
    return .ap (← tableOf D (mkAppN (mkConst ``QStruct.ap2) #[D.struct, a, b, k]) [τ, a, b]) (← var f) (← var x) (← var y)
  | _ => throwError "no formula: {p}"
/-- the truth values of a function at its arguments, and the numbers of these -/
structure Table where
  at_ : Array Bool
  x : Nat
  y : Nat
/-- Of a type with many values only those are entered that are tried for a letter. -/
def filled : EvalM (Array Table) := do
  (← get).heads.mapM fun (head, vs) => do
    let n := vs[0]!.size
    let used := if n ≤ 64 then List.range n else cut (List.range n)
    let ys := vs[2]?.getD #[]
    let args := vs[1]!.toList.flatMap fun x => if vs.size == 2 then [#[x]] else ys.toList.map fun y => #[x, y]
    let mut at_ := #[]
    for f in [0:n] do
      for a in args do
        let v ← if used.contains f then ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkAppN (mkApp head vs[0]![f]!) a))
          else pure (mkConst ``Bool.false)
        at_ := at_.push (v.isConstOf ``Bool.true)
    return ⟨at_, vs[1]!.size, if vs.size == 2 then 1 else ys.size⟩
/-- The truth value, and how many of so many steps are left; it means nothing if none is. No elementary proposition is true in these
    structures. -/
partial def evaluate (tables : Array Table) (env : Array Nat) (p : Fml) (steps : Nat) : Bool × Nat :=
  if steps == 0 then (true, 0) else
  match p with
  | .atom => (false, steps - 1)
  | .neg p => let (v, n) := evaluate tables env p (steps - 1); (!v, n)
  | .or p q => match evaluate tables env p (steps - 1) with
    | (true, n) => (true, n)
    | (false, n) => evaluate tables env q n
  | .all n p => each p n 0 steps
  | .ap t f x y => (match tables[t]? with
    | none => false
    | some T => T.at_[(env[f]! * T.x + env[x]!) * T.y + (y.map (env[·]!)).getD 0]!, steps - 1)
where
  each (p : Fml) (n i steps : Nat) : Bool × Nat :=
    if i == n then (true, steps) else
    match evaluate tables (env.push i) p (steps - 1) with
    | (true, left) => each p n (i + 1) left
    | (false, left) => (false, left)

/-- values of the letters at which the statement ty is false in D, if one is met among those tried within so many steps -/
partial def search (V : Expr) (D : Model) (steps : Nat) (ty : Expr) : MetaM (Option (List Expr)) := do
  (go ty #[] #[]).run' {}
where
  /-- `vars` the letters that are variables, and `all` all, a proposition or a premiss with what stands for it -/
  go (ty : Expr) (vars : Array (Expr × Expr)) (all : Array (Expr ⊕ Expr)) : EvalM (Option (List Expr)) := do
    if ty.isForall then
      let t := ty.bindingDomain!
      if t.isApp && t.appFn! == V then
        return ← withLocalDeclD ty.bindingName! t fun x => do
          go (ty.bindingBody!.instantiate1 x) (vars.push (x, ← SpareRed.Tableau.tyForm t.appArg!)) (all.push (.inl x))
      let p := mkApp3 (mkConst ``QF.atom) V (toExpr "p") (mkApp (mkConst ``List.nil [.zero]) (mkApp V (mkConst ``Ty.ind)))
      for v in ← if t.isAppOf ``QF then pure [p, mkApp2 (mkConst ``QF.neg) V p] else pure [← premiss t] do
        if let some r ← go (ty.bindingBody!.instantiate1 v) vars (all.push (.inr v)) then return some r
      return none
    let ty := ty.headBeta
    unless ty.isAppOf ``QThm do throwError "a premiss: {ty}"
    let p ← numbered D V (vars.map (·.1)) (← SpareRed.Tableau.form V ty.appArg!)
    let choices ← vars.mapM fun (_, τ) => return cut (List.range (← valuesOf D τ).size)
    let tables ← filled
    -- `left` counts the choices of values still tried, and `steps` those of the evaluation
    let rec try_ (env : Array Nat) : List (List Nat) → StateM (Nat × Nat) (Option (Array Nat))
      | [] => do
        let (left, steps) ← get
        if left == 0 || steps == 0 then return none
        let (v, steps) := evaluate tables env p steps
        set (left - 1, steps)
        return if v || steps == 0 then none else some env
      | c :: cs => c.findSomeM? fun v => try_ (env.push v) cs
    let some env := (try_ #[] choices.toList).run' (5000, steps) | return none
    let vals ← vars.zipIdx.mapM fun ((x, τ), i) => return (x, (← valuesOf D τ)[env[i]!]!)
    return some (all.toList.map fun
      | .inl x => ((vals.find? (·.1 == x)).map (·.2)).get!
      | .inr v => v)

/-- the condition on the system of a refutation -/
def condition (withCompr : Bool) (V S : Expr) : MetaM Expr := do
  if withCompr then return mkApp2 (mkConst ``WrittenOnly) V S
  let no (f : Name) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst f) V S) (mkConst ``Bool.false)
  return mkApp2 (mkConst ``And) (no ``Sys.compr) (no ``Sys.red)
/-- `¬ ∀ V, statement`, for every family of systems satisfying the condition, by the structure D -/
def refute (c : Name) (m : SpareRed.Letters) (D : Model) (withCompr : Bool) : MetaM (Option (Expr × Expr)) := do
  let den := mkApp (mkConst ``QStruct.den) D.struct
  let famTy := mkForall `x .default (mkConst ``Ty) (mkSort 1)
  let dummy := mkApp (mkConst ``Sys.base) den
  let ty ← statement c m den (mkApp dummy (← mkAppOptM ``Style.primary #[some den]))
  -- the formulas of ✱30 to ✱38 can take hours
  let steps := if ((((c.getString!.drop 1).toString.splitOn "_").head!).toNat?.getD 0) < 30 then 10 ^ 18 else 20 * 1000 * 1000
  let some w ← search den D steps ty | return none
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← condition withCompr V (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← statement c m V (mkApp Sf V))
      withLocalDeclD `h all fun h => do
        let mut t := all.bindingBody!.instantiate1 den
        let mut pf := mkApp h den
        for v in w do
          -- a premiss is one on the system at hand
          let v ← if ← isProp t.bindingDomain! then premiss t.bindingDomain! else pure v
          pf := mkApp pf v
          t := t.bindingBody!.instantiate1 v
        let p := t.headBeta.appArg!
        let rfl' := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false)
        let S := mkApp Sf den
        let no := if withCompr then mkAppN (mkConst ``refute_written) #[S, mkApp hS den, p, rfl', pf]
          else mkAppN D.no #[S, mkApp hS den, p, rfl', pf]
        return some (← mkForallFVars #[Sf, hS] (mkApp (mkConst ``Not) all), ← mkLambdaFVars #[Sf, hS, h] no)

/-- add the theorem, and refuse any axiom -/
def record (n : Name) (ty pf : Expr) : MetaM Unit := do
  addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := pf })
  let ax ← collectAxioms n
  unless ax.isEmpty do throwError "{n} uses {ax}"

def key (n : Name) : List String := (n.getString!.drop 1).toString.splitOn "_"
def isNumbered (s : String) : Bool :=
  s.startsWith "q" && ((s.drop 1).toString.splitOn "_").length == 2 && ((s.drop 1).toString.splitOn "_").all (·.isNat)
def propositions : MetaM (Array Name) := do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc c ci =>
    match c with
    | .str (.str .anonymous "PM") s =>
      if isNumbered s && ci.type.getUsedConstants.contains ``PM.Reducibility then acc.push c else acc
    | _ => acc
  return names.qsort fun a b => key a < key b

def attempt {α} (x : MetaM (Option α)) : MetaM (Option α) :=
  tryCatchRuntimeEx (withCurrHeartbeats x) fun _ => return none

structure Cell where
  v : String
  how : String := ""
  /-- what stands for the letters where the proposition fails -/
  at_ : String := ""
  /-- the reading of F!(φ!ẑ, x) for which it is shown, if not for both -/
  reading : String := ""
  /-- the theorem -/
  thm : Name := .anonymous
  /-- what the theorem asks of a system, where `thm` is its instance for one system (`asked`) -/
  asks : String := ""
def Cell.json (c : Cell) : Json :=
  .mkObj ([("v", .str c.v)] ++ ([("how", c.how), ("at", c.at_), ("reading", c.reading)].filter (·.2 != "")).map fun (k, s) => (k, .str s))

def baseStructures : List Model :=
  [``constD, ``constAll, ``isOne, ``isZero, ``onlyFalse, ``onlyTrue, ``fullOne, ``oneEach].map .sm
/-- those tried first for predicative letters -/
def fewStructures : List Model := [``Few.twins, ``Few.single, ``Few.crossed, ``Few.noUnion, ``Few.pairs,
  ``Few.implications].map .few

/-- It fails with comprehension for matrices, for variables for predicative functions: by the structure of
    PM/WithoutRed/Entries.lean, whatever functions of individuals are predicative; or by that of PM/WithoutRed/Limit.lean,
    whatever functions of functions are. -/
def failsBy (c : Name) (how : String) (x : MetaM (String × Expr × Expr)) (tag : String) : MetaM (Option Cell) := do
  let why := (← IO.getEnv "RED_MAP_WHY").isSome
  tryCatchRuntimeEx (withCurrHeartbeats do
    let (names, ty, pf) ← x
    let n := `RedMapThm ++ .mkSimple s!"{how}_{c.getString!}_{tag}"
    record n ty pf
    return some { v := "N", how := how, at_ := names, thm := n }) fun ex => do
      if why then IO.eprintln s!"{c} {how}: {(← ex.toMessageData.toString).take 1500}"
      return none
/-- the theorem that the program's refutation, read in the structure of PM/WithoutRed/LimitContexts.lean, gives -/
def absentName (c : Name) : Name := `RedMapThm ++ .mkSimple s!"contexts_absent_{c.getString!}"
def absent (c : Name) (tag : String) : MetaM (Option Cell) := do
  if let some r ← failsBy c "functions" (SpareRed.Absent.fails c) tag then return some r
  failsBy c "individuals" (do
    let (names, ty, pf) ← SpareRed.LimitR.fails c
    let _ ← attempt do
      record (absentName c) (SpareRed.inContexts ty) (SpareRed.inContexts pf)
      return some ()
    return (names, ty, pf)) tag
def spared (c : Name) (m : SpareRed.Letters) (low : Option Bool) (tag : String) : MetaM (Option Cell) := do
  for indOnly in [false, true] do
    let n := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}{if indOnly then "_individuals" else ""}"
    let r ← attempt do
      let (ty, pf) ← SpareRed.spare c m low indOnly
      record n ty pf
      return some ()
    if r.isSome then return some { v := "S", how := if indOnly then "individuals" else "", thm := n }
  return none
/-- so many million heartbeats and no more for a search -/
def bounded {α} (n : Nat) (x : MetaM α) : MetaM α := withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 * 1000 }) (withCurrHeartbeats x)
/-- a proof where the formulas of `Presupposes` are granted, for individuals: with quantifiers over individuals, or, failing
    that, over the functions that the arguments presuppose as well (p. 57) -/
def sparedMore (c : Name) (m : SpareRed.Letters) : MetaM (Option Cell) := do
  for lo in [false, true] do
    for cases in if m == .any && !lo then [false, true] else [false] do
      -- a proof for predicative letters is looked for longer: few of them are left
      let n := if m == .any then SpareRed.knownMoreName c lo else `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_P3{if lo then "f" else ""}"
      let r ← tryCatchRuntimeEx (bounded (if m == .pred then 400 else 100) do
          let (ty, pf) ← if cases then SpareRed.spareCases c false true (some lo) else SpareRed.spare c m (some false) true (some lo)
          record n ty pf
          return none) fun e => return some (← e.toMessageData.toString)
      match r with
      | none => return some { v := "S", how := (if lo then "functions" else "") ++ (if cases then (if lo then ", cases" else "cases") else ""), thm := n }
      | some e => if (← IO.getEnv "RED_MAP_WHY").isSome then IO.eprintln s!"{c} {m == .any} {lo} {cases}: {e.take 700}"
  return none
/-- by cases on each letter; at individuals only where an order did not come out for the types in general -/
def byCases (c : Name) (tag : String) : MetaM (Option Cell) := do
  let name (indOnly : Bool) := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}{if indOnly then "_individuals" else ""}"
  let go (indOnly : Bool) : MetaM Unit := do
    let (ty, pf) ← SpareRed.spareCases c false indOnly
    record (name indOnly) ty pf
  let r ← tryCatchRuntimeEx (withCurrHeartbeats do go false; return "") fun e => return (← e.toMessageData.toString)
  if r == "" then return some { v := "S", how := "cases", thm := name false }
  unless r.startsWith "order:" do return none
  if (← attempt do go true; return some ()).isSome then return some { v := "S", how := "cases, individuals", thm := name true }
  return none
/-- a proof by ✱1 to ✱11, looked for afresh in so many steps -/
def tableau (c : Name) (m : SpareRed.Letters) (steps : Nat) (tag : String) : MetaM (Option Cell) := attempt do
  let (ty, pf) ← SpareRed.bare c m false steps
  let n := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}"
  record n ty pf
  return some { v := "S", thm := n }
def needed (c : Name) (m : SpareRed.Letters) (withCompr : Bool) (tag : String) : MetaM (Option Cell) := do
  for D in if withCompr then [.sm ``constD] else (if m == .pred then fewStructures else []) ++ baseStructures do
    let r ← attempt do
      let some (ty, pf) ← refute c m D withCompr | return none
      record (`RedMapThm ++ .mkSimple s!"needed_{c.getString!}_{tag}") ty pf
      return some ()
    if r.isSome then return some { v := "N", how := D.name.getString!, thm := `RedMapThm ++ .mkSimple s!"needed_{c.getString!}_{tag}" }
  return none
/-- the library's statement, in every system with the condition, from a theorem that takes the types, then the condition,
    then the letters; a condition on a letter that the theorem does not ask for is passed over -/
def handSpared (n : Name) (cond : Expr → Expr → Expr) (m : SpareRed.Letters) (c : Name) (tag : String)
    (indOnly : Bool := false) : MetaM (Option Cell) := attempt do
  let (ty, pf) ← withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
    withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => withLocalDeclD `hS (cond V S) fun hS => do
      let st ← statement c m V S indOnly
      forallTelescope st fun xs _ => do
        let types ← xs.filterM fun x => return (← inferType x).isConstOf ``Ty
        let letters ← xs.filterM fun x => return !(← inferType x).isConstOf ``Ty
        let mut pf := mkAppN (mkConst n) (#[V, S] ++ types ++ #[hS])
        for x in letters do
          let .forallE _ d _ _ ← whnf (← inferType pf) | if ← isProof x then continue else throwError "a letter too many"
          if ← isDefEq d (← inferType x) then pf := mkApp pf x
        return (← mkForallFVars #[V, S, hS] st, ← mkLambdaFVars (#[V, S, hS] ++ xs) pf)
  let n := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}"
  record n ty pf
  return some { v := "S", how := "by hand", thm := n }
/-- a proof written by hand in PM/WithoutRed/Selected.lean, of the library's statement: `alt_…` for letters of any order,
    `pred_…` for predicative ones; if `low`, with comprehension for matrices -/
def byHand (c : Name) (m : SpareRed.Letters) (low : Bool) (tag : String) : MetaM (Option Cell) := do
  let alt := `PM.WithoutRed ++ .mkSimple ((if m == .pred then "pred_" else "alt_") ++ "_".intercalate (key c))
  unless (← getEnv).contains alt do return none
  unless (← getConstInfo alt).type.getUsedConstants.contains ``Low == low do return none
  if low then return ← handSpared alt (fun V S => mkApp3 (mkConst ``Low) V (toExpr false) S) m c tag
  attempt do
    let ty ← withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
      withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => do mkForallFVars #[V, S] (← statement c m V S false)
    let n := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}"
    record n ty (mkConst alt)
    return some { v := "S", how := "by hand", thm := n }
/-- the theorem written by hand in PM/WithoutRed/ for this proposition, with this name about its number, if there is one -/
def handName (c : Name) (before after : String) : MetaM (Option Name) := do
  let n := `PM.WithoutRed ++ .mkSimple (before ++ "_".intercalate (key c) ++ after)
  return if (← getEnv).contains n then some n else none
/-- it fails for second-order letters: ✱14·3, whose premiss the search by evaluation does not treat -/
def handNeeds (c : Name) (withCompr : Bool) (tag : String) : MetaM (Option Cell) := do
  let some n ← handName c "needs_" "" | return none
  attempt do
    let famTy := mkForall `x .default (mkConst ``Ty) (mkSort 1)
    let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
    let (ty, pf) ← withLocalDeclD `Sf sfTy fun Sf => do
      let hTy ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← condition withCompr V (mkApp Sf V))
      withLocalDeclD `hS hTy fun hS => do
        let all ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← statement c .second V (mkApp Sf V))
        let bare ← withLocalDecl `V .default famTy fun V => do
          let b := mkApp3 (mkConst ``writtenOnly_bare) V (mkApp Sf V) (mkApp hS V)
          mkLambdaFVars #[V] b
        let h := if withCompr then hS else bare
        return (← mkForallFVars #[Sf, hS] (mkApp (mkConst ``Not) all), ← mkLambdaFVars #[Sf, hS] (mkApp2 (mkConst n) Sf h))
    record (`RedMapThm ++ .mkSimple s!"needed_{c.getString!}_{tag}") ty pf
    return some { v := "N", how := "by hand" }
/-- the value of a function letter f in the refutations by hand: `x = a` if an argument is an individual x, and otherwise
    that the first argument, a class or relation, is universal -/
def letterValue (V a t : Expr) : MetaM (String × Expr) := forallTelescope t fun ys r => do
  unless r.isAppOf ``QF do throwError "a letter not treated: {t}"
  let ind := mkConst ``Ty.ind
  for y in ys do
    if (← inferType y) == mkApp V ind then return ("x = a", ← mkLambdaFVars ys (mkAppN (mkConst ``QF.ident) #[V, ind, y, a]))
  let some y := ys[0]? | throwError "a letter not treated: {t}"
  let all (f : Expr → MetaM Expr) : MetaM Expr := withLocalDeclD `x (mkApp V ind) fun x => do
    return mkApp3 (mkConst ``QF.all) V ind (← mkLambdaFVars #[x] (← f x))
  let two := (← whnfR (← inferType y).appArg!).isAppOf ``Ty.fn2
  let v ← if two then all fun x => all fun z => mkAppM ``QF.app2 #[y, x, z] else all fun x => mkAppM ``QF.app1 #[y, x]
  return (if two then "(x, y) . xRy" else "(x) . x ∈ α", ← mkLambdaFVars ys v)
/-- the formula that the proposition asserts at these values, at individuals; `what` is set to the name of the value -/
partial def atValues (V a : Expr) (what : IO.Ref String) (ty : Expr) : MetaM Expr := do
  match ty with
  | .forallE _ d body _ =>
    if d.isAppOf ``PM.Reducibility then return ← withLocalDeclD `inst d fun i => atValues V a what (body.instantiate1 i)
    if d.isConstOf ``Ty then return ← atValues V a what (body.instantiate1 (mkConst ``Ty.ind))
    let (s, v) ← letterValue V a d
    what.set s
    atValues V a what (body.instantiate1 v)
  | _ => return ty.headBeta.appArg!
/-- the statement that the proposition fails at these values, from the theorem n -/
def handFails (n : Name) (cond : Expr → Expr → Expr) (c : Name) (tag : String) : MetaM (Option String) := attempt do
  let ci ← getConstInfo c
  let what ← IO.mkRef ""
  let (ty, pf) ← SpareRed.fails cond
    (fun V k => SpareRed.bindUsed (mkApp V (mkConst ``Ty.ind)) (fun a _ => do
      let S := mkApp2 (mkConst ``sysBuilt) V (mkConst ``Bool.false)
      return (#[], ← atValues V a what (← instantiateForall ci.type #[V, S]))) k)
    fun Sf hS h => return mkApp3 (mkConst n) Sf hS h
  record (`RedMapThm ++ .mkSimple s!"{tag}_{c.getString!}") ty pf
  return some (← what.get)
/-- the statement that the proposition is a theorem at these values, in every system that meets the condition of the theorem n -/
def handHolds (n c : Name) (tag : String) : MetaM (Option Unit) := attempt do
  let ci ← getConstInfo c
  let what ← IO.mkRef ""
  let (ty, pf) ← withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
    withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => withLocalDeclD `a (mkApp V (mkConst ``Ty.ind)) fun a => do
      let p ← atValues V a what (← instantiateForall ci.type #[V, S])
      let pf := mkApp3 (mkConst n) V S a
      let .forallE _ cond _ _ ← whnfR (← inferType pf) | throwError "no condition"
      withLocalDeclD `h cond fun h => do
        return (← mkForallFVars #[V, S, a, h] (mkApp3 (mkConst ``QThm) V S p), ← mkLambdaFVars #[V, S, a, h] (mkApp pf h))
  record (`RedMapThm ++ .mkSimple s!"{tag}_{c.getString!}") ty pf
  return some ()
/-- It fails with comprehension for matrices alone, at the formula named, and is a theorem for every letter if every
    written formula is admitted. -/
def depends (c : Name) : MetaM (Option Cell) := do
  let some n ← handName c "not_" "_matrices" | return none
  let some n' ← handName c "written_" "" | return none
  let some s ← handFails n (mkApp2 (mkConst ``MatricesOnly)) c "matrices" | return none
  let some _ ← handSpared n' (mkApp2 (mkConst ``AllWritten)) .any c "allwritten" | return none
  return some { v := "M", how := "by hand", at_ := s }
/-! At written formulas -/
def keep (c : Name) (tag : String) (x : MetaM (String × Expr × Expr)) : MetaM (Option Cell) := attempt do
  let (names, ty, pf) ← x
  record (`RedMapThm ++ .mkSimple s!"{tag}_{c.getString!}") ty pf
  return some { v := "N", at_ := names }
/-- It fails at `x = a`; or it is a theorem at every written formula, with comprehension for matrices. -/
def written (c : Name) : MetaM (Option Cell) := do
  if let some r ← keep c "written" (SpareRed.writtenAt c 300) then return some r
  if let some n ← handName c "not_" "_ident" then
    let some s ← handFails n (fun V S => mkApp3 (mkConst ``FirstOrderOnly) V (mkConst ``Reading.first) S) c "written" | return none
    -- and it holds there where `x = a` is granted as a function of φ!ẑ and x, as it may be on the second reading
    let some n' ← handName c "ident_" "_second" | return none
    let some _ ← handHolds n' c "second" | return none
    return some { v := "N", how := "by hand", at_ := s, reading := "first" }
  for indOnly in [false, true] do
    let r ← attempt do
      let (ty, pf) ← SpareRed.spare c .built (some false) indOnly
      record (`RedMapThm ++ .mkSimple s!"every_{c.getString!}{if indOnly then "_individuals" else ""}") ty pf
      return some ()
    if r.isSome then return some { v := "S", how := if indOnly then "individuals" else "", reading := "first" }
  let some n ← handName c "written_" "" | return none
  return (← handSpared n (mkApp2 (mkConst ``Matrices)) .built c "every").map fun x => { x with reading := "first" }
/-- the formula that the proposition asserts at the values given for its letters, in order, at individuals; a premiss is
    passed over, since the formula does not depend on its proof -/
partial def atGiven (vals : List Expr) (ty : Expr) : MetaM Expr := do
  match ty with
  | .forallE _ d body _ =>
    if d.isAppOf ``PM.Reducibility then return ← withLocalDeclD `inst d fun i => atGiven vals (body.instantiate1 i)
    if d.isConstOf ``Ty then return ← atGiven vals (body.instantiate1 (mkConst ``Ty.ind))
    if ← isProp d then return ← withLocalDeclD `h d fun i => atGiven vals (body.instantiate1 i)
    let v :: rest := vals | throwError "too few values"
    atGiven rest (body.instantiate1 v)
  | _ => return ty.headBeta.appArg!
/-- the statement that the proposition fails at these values on the second reading, from the theorem n -/
def ownByHand (n c : Name) (names : String) (vals : Expr → Expr → MetaM (List Expr)) : MetaM (Option Cell) := attempt do
  let ci ← getConstInfo c
  let (ty, pf) ← SpareRed.fails (mkApp2 (mkConst ``OwnOrder))
    (fun V k => SpareRed.bindUsed (mkApp V (mkConst ``Ty.ind)) (fun a _ => do
      let S := mkApp2 (mkConst ``sysBuilt) V (mkConst ``Bool.false)
      return (#[], ← atGiven (← vals V a) (← instantiateForall ci.type #[V, S]))) k)
    fun Sf hS h => return mkApp3 (mkConst n) Sf hS h
  record (`RedMapThm ++ .mkSimple s!"own_{c.getString!}") ty pf
  return some { v := "N", how := "by hand", at_ := names }
/-- It fails at a written formula where F!(φ!ẑ, x) is not counted a predicative function of x. -/
def own (c : Name) : MetaM (Option Cell) := do
  if let some r ← keep c "own" (SpareRed.ownAt c 300) then return some r
  if let some r ← keep c "own" (SpareRed.ownEval c 3000) then return some r
  unless c == ``PM.q14_3 do return none
  ownByHand ``own_14_3 c "T, W, ∼" fun V a => do
    let t ← withLocalDeclD `x (mkApp V (mkConst ``Ty.ind)) fun x => mkLambdaFVars #[x] (mkApp (mkConst ``PM.WithoutRed.T) V)
    return [t, mkApp2 (mkConst ``sameAs) V a, mkApp (mkConst ``QF.neg) V]
def orElse (a b : MetaM (Option Cell)) : MetaM (Option Cell) := do
  if let some r ← a then return some r else b

def row (c : Name) : MetaM Json := do
  let H ← byHand c .any false "L0"
  let L1 ← orElse (pure H) <| orElse (spared c .any (some false) "L1") <| orElse (byHand c .any true "L1") <| orElse (needed c .second true "L1") <|
    orElse (depends c) <| orElse (byCases c "L1") (handNeeds c true "L1")
  let L0 ← orElse (pure H) <| orElse (spared c .any none "L0") <| orElse (tableau c .any 4000 "L0") <| orElse (needed c .second false "L0") (handNeeds c false "L0")
  let P ← byHand c .pred false "P0"
  let P1 ← orElse (pure H) <| orElse (pure P) <| orElse (spared c .pred (some false) "P1") <|
    orElse (byHand c .pred true "P1") (needed c .pred true "P1")
  let P0 ← orElse (pure H) <| orElse (pure P) <| orElse (spared c .pred none "P0") <| orElse (tableau c .pred 4000 "P0") <|
    orElse (needed c .pred false "P0") (tableau c .pred 20000 "P0")
  -- what fails for predicative letters fails for letters of any order
  let L0 := if L0.isNone && (P0.map (·.v)) == some "N" then P0 else L0
  let isN := (L1.map (·.v)) == some "N"
  let W ← if isN then written c else pure none
  -- the second reading matters only where the first gives a proof at every written formula
  let isS := (W.map (·.v)) == some "S"
  let D ← if isS then own c else pure none
  let E ← if isN then attempt do
      for indOnly in [false, true] do
        let r ← attempt do
          let (ty, pf) ← SpareRed.equivOf c false indOnly
          record (`RedMapThm ++ .mkSimple s!"equivalent_{c.getString!}") ty pf
          return some indOnly
        if r.isSome then return some r
      return none
    else pure none
  let cell (x : Option Cell) : Json := (x.getD { v := "O" }).json
  let e := match E with | some (some true) => [("E", Json.str "individuals")] | some _ => [("E", .str "yes")] | none => []
  return .mkObj ([("name", .str c.getString!), ("L1", cell L1), ("L0", cell L0), ("P1", cell P1), ("P0", cell P0)] ++ e ++
    (if isN then [("W", cell W)] else []) ++ if isS then [("D", cell D)] else [])

/-- a proof for individuals by simplifying the proposition and proving what is left by ✱1 to ✱11 -/
def simplified (c : Name) (m : SpareRed.Letters) (more : Option Bool) (steps : Nat) (tag : String) : MetaM (Option Cell) := attempt <| bounded 50 do
  let (ty, pf) ← SpareRed.normBare c m more steps
  let n := `RedMapThm ++ .mkSimple s!"simplified_{c.getString!}_{tag}"
  record n ty pf
  return some { v := "S", how := "individuals", thm := n }
/-- the same with what a description by D, C, F, R⃗ or R_∈ in a premiss makes given (PM/WithoutRed/Supplied.lean), tried last -/
def supplied (c : Name) (tag : String) : MetaM (Option Cell) := attempt <| bounded 100 do
  let (ty, pf) ← SpareRed.normBare c .pred none 8000 false true
  let n := `RedMapThm ++ .mkSimple s!"supplied_{c.getString!}_{tag}"
  record n ty pf
  return some { v := "S", how := "individuals", thm := n }
/-- the operation by which a proposition of ✱38 is refuted by hand, for individuals -/
def operation (c : Name) : String :=
  match (key c)[1]! with
  | "22" | "23" | "3" => "x ♀ y = y"
  | _ => "x ♀ y = c"
def ind : Expr := mkApp (mkConst ``Arg.ind) (mkConst ``Ty.ind)
/-- The library's statement of a proposition for V and S, without the class, with these types and kinds for the letters that it has for types and
    for kinds, in order: with the premisses on ♀ and on the real letters as they are, and a predicative function for each letter that stands
    for a class or for a relation; or, if any, whatever function it is. The library proves ✱38·2 for every ♀, without the premiss that the
    other propositions of ✱38 have on it; here it has this premiss as they have it. -/
partial def statementAt (c : Name) (kinds : List Expr) (V S : Expr) (any : Bool := false) : MetaM Expr := do
  go (← instantiateForall (← getConstInfo c).type #[V, S]) kinds #[]
where
  go (ty : Expr) (kinds : List Expr) (xs : Array Expr) : MetaM Expr := do
    let .forallE n d b _ := ty | mkForallFVars xs ty.headBeta
    if d.isAppOf ``PM.Reducibility then return ← withLocalDeclD `inst d fun i => go (b.instantiate1 i) kinds xs
    if d.isConstOf ``Arg || d.isConstOf ``Ty then
      let k :: ks := kinds | throwError "too few kinds"
      return ← go (b.instantiate1 k) ks xs
    if let (``Arg.Sym, #[_, k]) := d.getAppFnArgs then if k.isAppOf ``Arg.cls && !any then
      return ← withLocalDeclD n (mkApp V (← whnfR (mkApp (mkConst ``Arg.ty) k))) fun φ => go (b.instantiate1 (mkApp3 (mkConst ``Arg.app) V k φ)) kinds (xs.push φ)
    -- a relation V a → V b → QF V
    if d.isArrow then if d.bindingBody!.isArrow then if d.bindingBody!.bindingBody!.isAppOf ``QF then
      let (a, e) := (d.bindingDomain!.appArg!, d.bindingBody!.bindingDomain!.appArg!)
      return ← withLocalDeclD n (mkApp V (mkApp2 (mkConst ``Ty.pred2) a e)) fun φ => do
        go (b.instantiate1 (← withLocalDeclD `x (mkApp V a) fun x => withLocalDeclD `y (mkApp V e) fun y => do
          mkLambdaFVars #[x, y] (← mkAppOptM ``QF.app2 #[V, a, e, mkNatLit 0, φ, x, y]))) kinds (xs.push φ)
    if c == ``PM.q38_2 && xs.isEmpty then
      return ← withLocalDeclD n d fun x => do
        withLocalDeclD `h (← mkAppM ``PM.Double #[S, x]) fun h => go (b.instantiate1 x) kinds #[x, h]
    withLocalDeclD n d fun x => go (b.instantiate1 x) kinds (xs.push x)
/-- the statement of a refutation by hand: for predicative letters, or for any, for individuals -/
def statementFor (c : Name) (V S : Expr) (any : Bool := false) : MetaM Expr :=
  if (key c).head! == "38" then statementAt c [ind, ind, ind] V S any else statement c (if any then .any else .pred) V S
def famTy : Expr := mkForall `x .default (mkConst ``Ty) (mkSort 1)
/-- the statement that the proposition fails, for predicative letters, in every family of systems that meets the condition, from its proof pf by
    hand -/
def refutedByHand (c : Name) (cond : Expr → Expr → Expr) (pf : Expr) (how tag : String) : MetaM (Option Cell) := attempt do
  let n := `RedMapThm ++ .mkSimple s!"{tag}_{c.getString!}"
  let cell : Cell := { v := "N", how := how, at_ := if (key c).head! == "38" then operation c else "by hand", thm := n }
  if (← getEnv).contains n then return some cell
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  let ty ← withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (cond V (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← statementFor c V (mkApp Sf V))
      mkForallFVars #[Sf, hS] (mkApp (mkConst ``Not) all)
  record n ty pf
  return some cell
/-- the refutation written by hand in PM/WithoutRed/NotGiven.lean and the two files after it, where predicative functions of functions are
    matrices, whatever those of individuals are -/
def failsForFunctions (c : Name) : MetaM (Option Cell) := withCurrHeartbeats do
  let some n ← handName c "not_" "_functions" | return none
  refutedByHand c (mkApp2 (mkConst ``MatricesOnly)) (mkConst n) "functions" "functions_hand"
/-- the refutation written by hand in PM/WithoutRed/Domain.lean, NoProduct.lean or NoImage.lean, where predicative functions of individuals are
    matrices, or those of two individuals, whatever those of functions are; or the one above -/
def failsByHand (c : Name) : MetaM (Option Cell) := withCurrHeartbeats do
  let single := mkApp2 (mkConst ``MatrixIndividuals)
  if let some n ← handName c "not_" "_individuals" then return ← refutedByHand c single (mkConst n) "individuals" "individuals_hand"
  if let some n ← handName c "not_" "_either" then return ← refutedByHand c single (← mkAppM ``And.left #[mkConst n]) "individuals" "individuals_hand"
  if let some n ← handName c "not_" "_pairs" then return ← refutedByHand c (mkApp2 (mkConst ``MatrixPairs)) (mkConst n) "individuals" "pairs_hand"
  failsForFunctions c
/-- the refutation written by hand in PM/WithoutRed/EveryReading.lean, where predicative functions of individuals have no apparent
    variables but individuals, or none in formulas other than statements about a class: for either reading of F!(φ!ẑ, x), or for the first -/
def failsOnEvery (c : Name) (second : Bool) (tag : String) : MetaM (Option Cell) := withCurrHeartbeats do
  let r := mkConst (if second then ``Reading.second else ``Reading.first)
  let some pf ← (do
    unless second do if let some n ← handName c "fails_" "_first" then return some (mkConst n)
    return (← handName c "fails_" "").map fun n => mkApp (mkConst n) r) | return none
  let cond := if (← inferType pf).getUsedConstants.contains ``FirstOrderOnly then ``FirstOrderOnly else ``IndividualsOnly
  refutedByHand c (fun V S => mkApp3 (mkConst cond) V r S) pf "variables" s!"every_{tag}"
/-- The refutations by hand in PM/WithoutRed/EveryReading.lean and Tagged.lean on the third reading where a class or a function stands for an
    individual: the theorem, the types or kinds of the statement's letters, in order, and what they come to. -/
def atOtherKinds : List (Name × Expr × List Expr × String × String) :=
  let cls := [mkApp (mkConst ``Arg.cls) ind, ind, ind]
  let kind (τ : Name) := mkApp (mkConst ``Arg.ind) (mkConst τ)
  [(``PM.q33_13, mkApp (mkConst ``not_33_13_to_functions) (mkConst ``Reading.second),
      [mkConst ``Ty.ind, mkApp (mkConst ``Ty.pred1) (mkConst ``Ty.ind)], "variables", "R a relation of individuals to functions φ!ẑ"),
   (``PM.q38_2, mkConst ``fails_38_2_class_double, cls, "variables", "x a class, x ♀ y = c"),
   (``PM.q38_22, mkConst ``fails_38_22_class, cls, "variables", "x a class, x ♀ y = c"),
   (``PM.q38_23, mkConst ``fails_38_23_class, cls, "variables", "x a class, x ♀ y = c"),
   (``PM.q38_3, mkConst ``fails_38_3_functions, [kind ``Tagged.X, kind ``Tagged.Y, mkConst ``Tagged.K], "orders",
      "y a function of functions φ!ẑ, x a function of such y, x ♀ y = û(x!y)")]
/-- the statement that the proposition fails there, for the systems for which the theorem has it -/
def elsewhere (c : Name) : MetaM (Option Cell) := withCurrHeartbeats do
  let some (_, pf, kinds, how, at_) := atOtherKinds.find? (·.1 == c) | return none
  let .forallE _ sfTy b _ ← inferType pf | throwError "no family of systems: {pf}"
  let ty ← withLocalDeclD `Sf sfTy fun Sf => do
    let .forallE _ hTy _ _ := b.instantiate1 Sf | throwError "no condition: {pf}"
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← statementAt c kinds V (mkApp Sf V))
      mkForallFVars #[Sf, hS] (mkApp (mkConst ``Not) all)
  let n := `RedMapThm ++ .mkSimple s!"elsewhere_{c.getString!}"
  record n ty pf
  return some { v := "N", how := how, at_ := at_, thm := n }
/-- the proof pf by hand, for the statement st; a premiss, on ♀ or on a letter, that it does not ask for is passed over; if it is for any class, it is one for a predicative
    function too -/
def passOver (st pf : Expr) : MetaM Expr := forallTelescope st fun xs _ => do
  let mut pf := pf
  for x in xs do
    let .forallE _ d _ _ ← whnf (← inferType pf) | if ← isProof x then continue else throwError "a letter too many"
    if ← isDefEq d (← inferType x) then pf := mkApp pf x
    else if let (``Arg.Sym, #[V, k]) := d.getAppFnArgs then unless ← isProof x do pf := mkApp pf (mkApp3 (mkConst ``Arg.app) V k x)
  mkLambdaFVars xs pf
/-- a proposition of ✱38 for individuals, from the proof n by hand: for predicative letters, or for any -/
def holds38ByHand (n c : Name) (cond : Expr → Expr → Expr) (tag : String) (any : Bool := false) : MetaM (Option Cell) := attempt do
  let (ty, pf) ← withLocalDecl `V .implicit famTy fun V =>
    withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => withLocalDeclD `hS (cond V S) fun hS => do
      let st ← statementFor c V S any
      return (← mkForallFVars #[V, S, hS] st, ← mkLambdaFVars #[V, S, hS] (← passOver st (mkApp3 (mkConst n) V S hS)))
  let n := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}"
  record n ty pf
  return some { v := "S", how := "by hand", thm := n }
/-- the proofs by hand of PM/WithoutRed/RenamingMatrices.lean, ✱38·2: wherever matrices are granted and other letters may be put for the
    letters for individuals, or wherever apparent variables for individuals are granted; for predicative letters, or for any -/
def matricesByHand (c : Name) (tag : String) (any : Bool) : MetaM (Option Cell) := do
  let some n ← handName c "matrices_" "" | return none
  return (← holds38ByHand n c (mkApp2 (mkConst ``LetteredLow)) tag any).map fun x => { x with how := "individuals, by hand, letters" }
def anyByHand (c : Name) (tag : String) : MetaM (Option Cell) := do
  let some n ← handName c "any_" "" | return none
  holds38ByHand n c (fun V S => mkApp3 (mkConst ``Presupposes) V (mkConst ``Apparent.individuals) S) tag true
/-- the refutation by hand where nothing is granted: ✱38·2 -/
def bareByHand (c : Name) : MetaM (Option Cell) := do
  let some n ← handName c "not_" "_bare" | return none
  refutedByHand c (fun V S => mkApp2 (mkConst ``And) (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``Sys.compr) V S) (mkConst ``Bool.false))
    (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkApp2 (mkConst ``Sys.red) V S) (mkConst ``Bool.false))) (mkConst n) "noPairs" "bare_hand"
/-- a proof wherever matrices are granted, and apparent variables for individuals in functions of individuals (`ForIndividuals`): by hand, or
    found by the programs -/
def forIndividuals (c : Name) : MetaM (Option Cell) := do
  if let some n ← handName c "individuals_" "" then
    let cond := mkApp2 (mkConst ``ForIndividuals)
    return (← if (key c).head! == "38" then holds38ByHand n c cond "P2" else handSpared n cond .pred c "P2" true).map fun x =>
      { x with how := "individuals, by hand" }
  let found (x : MetaM (Expr × Expr)) : MetaM (Option Cell) := attempt <| bounded 400 do
    let (ty, pf) ← x
    let n := `RedMapThm ++ .mkSimple s!"individuals_{c.getString!}_P2"
    record n ty pf
    return some { v := "S", how := "individuals", thm := n }
  orElse (found (SpareRed.spare c .pred (some false) true none true)) (found (SpareRed.normBare c .pred none 8000 true true))
/-- the proof written by hand in PM/WithoutRed/Given.lean or PM/WithoutRed/Domain.lean, for predicative letters and at individuals, with
    apparent variables for individuals granted, or with those for functions too that the arguments presuppose -/
def moreByHand (c : Name) : MetaM (Option Cell) := do
  let some n ← handName c "pred_" "" | return none
  let used := (← getConstInfo n).type.getUsedConstants
  if used.contains ``Lettered then
    return (← holds38ByHand n c (mkApp2 (mkConst ``Lettered)) "P3").map fun x => { x with how := "functions, by hand, letters" }
  unless used.contains ``Presupposes do return none
  let wide := used.contains ``Apparent.presupposed
  let cond (V S : Expr) := mkApp3 (mkConst ``Presupposes) V (SpareRed.extent wide) S
  let r ← if (key c).head! == "38" then holds38ByHand n c cond "P3" else handSpared n cond .pred c "P3" true
  return r.map fun x => if wide then { x with how := "functions, by hand" } else x
/-! ## What a label asks of a system

  The page's table of what is granted names, for each column, what a proof asks a system to grant at least and what a refutation asks it to grant at most. Here the condition is read
  off the theorem of a label, and relations_map.py compares it with that table. -/
def conditions : List Name := [``Low, ``LetteredLow, ``ForIndividuals, ``Presupposes, ``Lettered, ``ForContexts, ``ForStatements, ``PresupposesContexts, ``ForClasses, ``MatricesOnly,
  ``MatrixIndividuals, ``MatrixPairs, ``MatrixContexts, ``IndividualsOnly, ``FirstOrderOnly, ``ClassesOnly, ``IndividualClasses, ``MatrixClasses, ``UpToTwo, ``WrittenOnly]
/-- the condition on the system in the theorem t, as the page writes it, `Low false` or `IndividualsOnly .first`; or that it grants nothing; or that there is none -/
def asked (t : Name) : MetaM String := do
  let some ci := (← getEnv).find? t | throwError "no theorem: {t}"
  let named (e : Expr) : Option String := do
    let e := e.headBeta
    let c ← e.getAppFn.constName?
    guard (conditions.contains c)
    return " ".intercalate (c.getString! :: e.getAppArgs.toList.filterMap fun a => match a.constName? with
      | some (.str (.str _ "Bool") s) => some s
      | some (.str _ s) => some ("." ++ s)
      | _ => none)
  let ty := ci.type
  if ty.bindingDomain! != famTy' then
    -- a refutation: for every family of systems of which each meets the condition
    let cond := ty.bindingBody!.bindingDomain!.bindingBody!
    if let some s := named cond then return s
    unless cond.isAppOf ``And && (cond.getUsedConstants.contains ``Sys.compr) && (cond.getUsedConstants.contains ``Sys.red) do throwError "{t}: a condition not known: {cond}"
    return "nothing"
  -- a proof: for every V and every system S that meets the condition
  let rest := ty.bindingBody!
  unless rest.isForall && rest.bindingDomain!.isAppOf ``Sys do throwError "{t} is about one system"
  if let some s := (if rest.bindingBody!.isForall then named rest.bindingBody!.bindingDomain! else none) then return s
  if ci.type.getUsedConstants.any conditions.contains then throwError "{t}: a condition not at its place"
  return "nothing"
where famTy' : Expr := mkForall `x .default (mkConst ``Ty) (mkSort 1)

/-! ## The systems of the readings

  A label is a theorem about all systems within a bound. That each of the three readings is one of them is a theorem too, and with it the
  label is one about that system. -/
inductive SystemOf where
  | matrices
  | onIndividuals
  | within
  /-- the systems to compare with those of the second and the third reading, in which F!(φ!ẑ, x), F and φ being assigned, is granted as a
      function of x (PM/WithoutRed/Assigned.lean) -/
  | assigned (third : Bool)
  /-- the system with the statements F!{x̂(xRy)} besides, or, if wide, with all formulas of `St` (PM/WithoutRed/Contexts.lean) -/
  | extended (wide : Bool) (s : SystemOf)
  /-- for the first two readings, the system in which classes and relations of individuals, defined without apparent variables, may stand for
      arguments (PM/WithoutRed/Classes.lean) -/
  | classes (s : SystemOf)
def SystemOf.expr (V : Expr) : SystemOf → Expr
  | .matrices => mkApp (mkConst ``sysMatrices) V
  | .onIndividuals => mkApp (mkConst ``sysOnIndividuals) V
  | .within => mkApp2 (mkConst ``sysWithin) V (mkConst ``Apparent.presupposed)
  | .assigned third => mkApp2 (mkConst ``sysAssigned) V (toExpr third)
  | .extended wide s => mkApp2 (mkConst (if wide then ``withStatements else ``withContexts)) V (s.expr V)
  | .classes s => mkApp2 (mkConst ``withClasses) V (s.expr V)
/-- the system without what is granted besides, and what that is: from `Low.withContexts` it follows that the wider system grants what
    `Low` asks for -/
def SystemOf.inner : SystemOf → Option (SystemOf × Name)
  | .extended wide s => some (s, if wide then `withStatements else `withContexts)
  | .classes s => some (s, `withClasses)
  | _ => none
/-- what the system grants at least, and what at most -/
def SystemOf.bounds : SystemOf → List Name
  | .matrices => [``low_matrices, ``matricesOnly_matrices, ``matrixIndividuals_matrices, ``individualsOnly_matrices, ``matrixPairs_sysMatrices]
  | .onIndividuals => [``low_onIndividuals, ``forIndividuals_onIndividuals, ``matricesOnly_onIndividuals, ``individualsOnly_onIndividuals]
  | .within => [``low_within, ``individuals_within, ``presupposes_within, ``individualsOnly_within, ``upToTwo_within]
  | .assigned _ => [``low_assigned, ``forIndividuals_assigned, ``presupposes_assigned, ``matricesOnly_assigned, ``individualsOnly_assigned]
  | .extended false .matrices => [``forContexts_matrixContexts, ``matricesOnly_matrixContexts, ``matrixContexts_matrices, ``matrixPairs_matrices, ``firstOrderOnly_matrixContexts]
  | .extended true .matrices => [``forContexts_matrixStatements, ``forStatements_matrixStatements, ``matricesOnly_matrixStatements, ``matrixContexts_statements,
      ``firstOrderOnly_matrixStatements]
  | .extended false .onIndividuals => [``matricesOnly_onIndividualsContexts, ``firstOrderOnly_onIndividualsContexts]
  | .extended true .onIndividuals => [``matricesOnly_onIndividualsStatements, ``firstOrderOnly_onIndividualsStatements]
  | .extended false .within => [``presupposesContexts_withinContexts, ``firstOrderOnly_withinContexts]
  | .extended true .within => [``presupposesContexts_withinStatements, ``firstOrderOnly_withinStatements]
  | .classes .matrices => [``forClasses_matrices, ``forStatements_matrixClasses, ``forContexts_matrixClasses, ``classesOnly_matrices, ``individualClasses_matrices,
      ``matrixClasses_matrices]
  | .classes .onIndividuals => [``forClasses_onIndividuals, ``classesOnly_onIndividuals, ``individualClasses_onIndividuals]
  | .extended _ _ => []
  | .classes _ => []
/-- the theorem that the system proves with other letters for individuals what it proves, if they are finitely many, or as many as
    `Letters` asks for: this the proofs of ✱38·2 where matrices are granted need, and those of ✱38·22·23·3 on the third reading -/
def SystemOf.lettered : SystemOf → Option Name
  | .matrices => some ``letteredLow_matrices
  | .extended false .matrices => some ``letteredLow_contexts
  | .extended true .matrices => some ``letteredLow_statements
  | .classes .matrices => some ``letteredLow_classes
  | .within => some ``lettered_within
  | .extended false .within => some ``lettered_contexts
  | .extended true .within => some ``lettered_statements
  | _ => none
/-- a proof that the system grants so much, or no more -/
partial def SystemOf.meets (s : SystemOf) (goal : Expr) : MetaM (Option Expr) := forallTelescope goal.headBeta fun xs g => do
  let g ← Core.betaReduce g
  for l in s.bounds do
    let st ← saveState
    let (ms, _, r) ← forallMetaTelescope (← inferType (mkConst l))
    if ← isDefEq r g then return some (← mkLambdaFVars xs (← instantiateMVars (mkAppN (mkConst l) ms)))
    st.restore
  if let (some (inner, more), some cond) := (s.inner, g.getAppFn.constName?) then if (← getEnv).contains (cond ++ more) then
    let st ← saveState
    let (ms, _, r) ← forallMetaTelescope (← inferType (mkConst (cond ++ more)))
    if ← isDefEq r g then
      let mut all := true
      for m in ms do
        if all && !(← m.mvarId!.isAssigned) then
          match ← inner.meets (← instantiateMVars (← inferType m)) with
          | some h => m.mvarId!.assign h
          | none => all := false
      if all then return some (← mkLambdaFVars xs (← instantiateMVars (mkAppN (mkConst (cond ++ more)) ms)))
    st.restore
  -- `IndividualsOnly` is the narrower condition
  let (``FirstOrderOnly, #[V, r, S]) := g.getAppFnArgs | return none
  let some h ← s.meets (mkApp3 (mkConst ``IndividualsOnly) V r S) | return none
  return some (← mkLambdaFVars xs (← mkAppM ``IndividualsOnly.firstOrder #[h]))
/-- the theorem t, of the systems within some bound, for this one, if the bounds above have it -/
def SystemOf.instance? (s : SystemOf) (t : Name) : MetaM (Option (Expr × Expr)) := withCurrHeartbeats do
  let ty := (← getConstInfo t).type
  if ty.bindingDomain! == famTy then
    withLocalDecl `V .implicit famTy fun V => do
      let S := s.expr V
      let ty ← instantiateForall ty #[V, S]
      let cond := if ty.isForall && ty.bindingDomain!.isApp then ty.bindingDomain!.getAppFn.constName else .anonymous
      if [``Lettered, ``LetteredLow].contains cond then
        let some l := s.lettered | return none
        return ← withLocalDeclD `hV (mkApp (mkConst ``Letters) (mkApp V (mkConst ``Ty.ind))) fun hV => do
          let h := mkApp2 (mkConst l) V hV
          unless ← isDefEq (← inferType h) ty.bindingDomain! do return none
          let pf := mkApp3 (mkConst t) V S h
          return some (← mkForallFVars #[V, hV] (← Core.betaReduce (← inferType pf)), ← mkLambdaFVars #[V, hV] pf)
      let some pf ← (if [``Low, ``Presupposes, ``ForIndividuals, ``ForContexts, ``ForStatements, ``PresupposesContexts, ``ForClasses].contains cond then
          return (← s.meets ty.bindingDomain!).map (mkApp3 (mkConst t) V S) else return some (mkApp2 (mkConst t) V S)) | return none
      return some (← mkForallFVars #[V] (← Core.betaReduce (← inferType pf)), ← mkLambdaFVars #[V] pf)
  else
    let Sf ← withLocalDeclD `V famTy fun V => mkLambdaFVars #[V] (s.expr V)
    let ty ← instantiateForall ty #[Sf]
    let some h ← s.meets ty.bindingDomain! | return none
    return some (← Core.betaReduce (← instantiateForall ty #[h]), mkApp2 (mkConst t) Sf h)
/-- the label for this system; an error if it is not one of those that the label is about -/
def SystemOf.check (s : SystemOf) (c : Name) (x : Option Cell) (tag : String) : MetaM Unit := withCurrHeartbeats do
  let some x := x | return
  let some (ty, pf) ← s.instance? x.thm | throwError "{c}: {x.thm} is not about {s.expr (mkConst ``Unit)}"
  record (`RedMapThm ++ .mkSimple s!"{tag}_{c.getString!}") ty pf
/-- What becomes of a label where statements about classes are granted besides as functions of individuals, in the narrower extension (`withContexts`) and in the
    wider (`withStatements`). A label S stays. A label N stays if one of the refutations is one for the system so extended. If none is, there is a proof by hand in
    PM/WithoutRed/WithContexts.lean, and the label becomes S: in both ("contexts"), or in the wider alone ("statements"). -/
def SystemOf.withStatementsToo (s : SystemOf) (c : Name) (x : Option Cell) (tag : String) : MetaM (Option String) := withCurrHeartbeats do
  let some x := x | return none
  let hand (after : String) (cond : Name) (tag : String) (pick : Expr → MetaM Expr := pure) : MetaM (Option Name) := withCurrHeartbeats do
    let some n ← handName c "not_" after | return none
    return (← refutedByHand c (mkApp2 (mkConst cond)) (← pick (mkConst n)) "individuals" tag).map (·.thm)
  let refuted : List (MetaM (Option Name)) := [pure (some x.thm), return (← failsForFunctions c).map (·.thm),
    return if (← getEnv).contains (absentName c) then some (absentName c) else none, hand "_either" ``MatrixContexts "contexts_hand" fun e => mkAppM ``And.right #[e],
    hand "_contexts" ``MatrixContexts "contexts_hand", hand "_pairs" ``MatrixPairs "pairs_hand"]
  let one (wide : Bool) : MetaM Bool := do
    let e := SystemOf.extended wide s
    let name := `RedMapThm ++ .mkSimple s!"{tag}_{if wide then "statements" else "contexts"}_{c.getString!}"
    for r in if x.v == "N" then refuted else [pure (some x.thm)] do
      let some t ← r | continue
      let some (ty, pf) ← e.instance? t | continue
      record name ty pf
      return true
    if x.v == "N" then for before in ["contexts_", "statements_"] do
      let some t ← handName c before "" | continue
      let some (_, pf) ← e.instance? t | continue
      let (st, pf) ← withLocalDecl `V .implicit famTy fun V => do
        let st ← statementFor c V (e.expr V)
        return (← mkForallFVars #[V] st, ← mkLambdaFVars #[V] (← passOver st (mkApp pf V)))
      record name st pf
      return false
    throwError "{c}: neither a refutation nor a proof for {e.expr (mkConst ``Unit)}"
  match ← one false, ← one true with
  | true, true => return none
  | false, false => return some "contexts"
  | true, false => return some "statements"
  | false, true => throwError "{c}: a proof in the narrower extension alone"
/-- The propositions that `SpareRed.fallsAt` (PM/WithoutRed/FiniteValues.lean) refutes where classes and relations of individuals may stand for arguments: the facts that it uses, and the
    values of the letters for functions: 1 what is true of everything, 0 what is true of nothing, 2 the relation of equals or the class with one member. -/
def inFiniteValues : List (Nat × List Nat × String) := [
  (0, [], "33_28 33_29"),
  (0, [0], "33_241"),
  (0, [0, 0], "33_3 33_31"),
  (0, [1], "32_11 32_111 32_12 32_121 32_13 32_131 32_18 32_181 33_103 33_11 33_111 33_112 33_12 33_121 33_122 33_13 33_131 33_132 33_14 \
      33_15 33_151 33_152 33_16 33_161 33_17 33_2 33_21 33_22 33_24 33_27 33_271 33_272 33_4 33_41 33_42 35_93"),
  (0, [1, 1], "32_1 32_101 32_132 32_133 32_19 33_1 33_101 33_102 33_25 33_251 33_252 33_26 33_261 33_262 33_263 33_264 33_265 33_35 33_351 \
      33_352 35_92 37_73"),
  (0, [2], "32_4 33_431 33_432"),
  (0, [2, 2], "32_41"),
  (1, [], "31_21 31_22 33_5"),
  (1, [1], "31_111 31_12 31_13 31_131 31_16 31_33"),
  (1, [1, 1], "31_1 31_132 31_14 31_15 32_14 32_15"),
  (2, [0], "34_531"),
  (2, [0, 0], "34_301 37_462"),
  (2, [1], "34_33 34_53 34_56 34_702 34_703 34_82 35_9 36_33 37_25 37_28 37_36"),
  (2, [1, 0], "33_45 33_46 33_47 33_48"),
  (2, [1, 1], "34_11 34_3 34_36 34_37 34_38 35_35 35_351 35_61 35_63 35_64 35_66 35_671 35_672 35_85 35_86 35_91 36_25 36_3 37_11 37_111 \
      37_15 37_16 37_18 37_181 37_26 37_261 37_265 37_32 37_4 37_401 37_41 37_501 37_502 37_51 37_52 37_704 37_74"),
  (2, [1, 1, 1], "35_352 35_83 37_101 37_402 37_411 37_702 37_706"),
  (2, [2], "33_43")]
/-- A proposition that fails on the second reading, where classes and relations of individuals may stand for arguments: a proof wherever they may (`ForClasses`), by hand or by the two
    cases that `α = Λ` is given and that it is not; or a refutation for every system that grants no more, by hand or found. -/
def classesLabel (c : Name) : MetaM (Option Cell) := withCurrHeartbeats do
  let cond := mkApp2 (mkConst ``ForClasses)
  if let some n ← handName c "classes_" "" then
    let t := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_classes"
    if (← getEnv).contains t then return some { v := "S", how := "by hand", thm := t }
    return ← handSpared n cond .pred c "classes" true
  if let some n ← handName c "not_" "_classes" then
    let bound := if (← getConstInfo n).type.getUsedConstants.contains ``IndividualClasses then ``IndividualClasses else ``ClassesOnly
    return (← refutedByHand c (mkApp2 (mkConst bound)) (mkConst n) "by hand" "classes_hand").map fun x => { x with at_ := "" }
  let name := `RedMapThm ++ .mkSimple s!"classes_{c.getString!}"
  let q := "_".intercalate (key c)
  if let some (level, vals, _) := inFiniteValues.find? fun (_, _, qs) => (qs.splitOn " ").contains q then
    unless (← getEnv).contains name do
      let (ty, pf) ← bounded 4000 (SpareRed.fallsAt c vals level)
      withCurrHeartbeats (record name ty pf)
    return some { v := "N", how := "found", thm := name }
  unless (← getEnv).contains name do
    let (_, pf) ← bounded 4000 (SpareRed.classesProof c)
    -- the steps of the search are not counted for what comes after it
    withCurrHeartbeats do
      let ty ← withLocalDecl `V .implicit famTy fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => withLocalDeclD `hS (cond V S) fun hS => do
        mkForallFVars #[V, S, hS] (← statementFor c V S)
      record name ty pf
  return some { v := "S", how := "found", thm := name }
/-- The label where classes and relations of individuals, defined without apparent variables, may stand for arguments, on the first or the second reading. A label S stays; for a label N there
    is the proof or the refutation above. For what fails on the first reading alone there is a proof by hand in PM/WithoutRed/WithContexts.lean, or its refutation where statements about
    classes are functions of individuals only is one here too (PM/WithoutRed/ClosedClasses.lean). -/
def SystemOf.withClassesToo (s : SystemOf) (c : Name) (x second : Option Cell) (tag : String) : MetaM (Option Cell) := withCurrHeartbeats do
  let some x := x | return none
  let e := SystemOf.classes s
  let name := `RedMapThm ++ .mkSimple s!"{tag}_classes_{c.getString!}"
  let keep (x : Cell) : MetaM Cell := withCurrHeartbeats do
    let some (ty, pf) ← e.instance? x.thm | throwError "{c}: {x.thm} is not about {e.expr (mkConst ``Unit)}"
    record name ty pf
    return { x with at_ := "" }
  if x.v == "S" then return some (← keep x)
  if (second.map (·.v)) == some "N" then
    let some x ← classesLabel c | throwError "{c}: neither a refutation nor a proof for {e.expr (mkConst ``Unit)}"
    return some (← keep x)
  for before in ["contexts_", "statements_"] do
    let some t ← handName c before "" | continue
    let some (_, pf) ← e.instance? t | throwError "{c}: {t} is not about {e.expr (mkConst ``Unit)}"
    let (st, pf) ← withLocalDecl `V .implicit famTy fun V => do
      let st ← statementFor c V (e.expr V)
      return (← mkForallFVars #[V] st, ← mkLambdaFVars #[V] (← passOver st (mkApp pf V)))
    record name st pf
    return some { v := "S", how := "by hand", thm := name, asks := ← asked t }
  let pf ← if (← getEnv).contains (absentName c) then do
      let some v := (← getConstInfo (absentName c)).value? (allowOpaque := true) | throwError "no proof: {absentName c}"
      pure (SpareRed.forClassesToo v)
    else bounded 4000 (SpareRed.firstFails c)
  let some x ← withCurrHeartbeats (refutedByHand c (mkApp2 (mkConst ``MatrixClasses)) pf "found" "classes_first") | throwError "{c}: no refutation for {e.expr (mkConst ``Unit)}"
  return some (← keep x)
/-- The second reading, for predicative letters: what the theorem for matrices says of its system; or a refutation by hand that asks only for
    functions of functions to be matrices; or a proof for individuals. The same comes out where F!(φ!ẑ, x) is granted as a function of x. -/
def secondPred (c : Name) (P1 : Option Cell) : MetaM (Option Cell) := withCurrHeartbeats do
  let ofBound (x : Option Cell) : MetaM (Option Cell) := do
    let some x := x | return none
    let some (ty, pf) ← SystemOf.onIndividuals.instance? x.thm | return none
    record (`RedMapThm ++ .mkSimple s!"second_{c.getString!}") ty pf
    SystemOf.check (.assigned false) c x "secondA"
    return some x
  if let some x ← ofBound P1 then return some x
  if let some x ← ofBound (← failsForFunctions c) then return some x
  let some x ← forIndividuals c | return none
  SystemOf.onIndividuals.check c x "second"
  SystemOf.check (.assigned false) c x "secondA"
  return x
/-- refuted by hand and by the program too, whose values for the letters are the ones recorded -/
def foundToo : List Name := [``PM.q31_13, ``PM.q33_11, ``PM.q33_13, ``PM.q34_1, ``PM.q37_2, ``PM.q37_31, ``PM.q37_311]
/-- for predicative letters, matrices being granted -/
def matricesPred (c : Name) : MetaM (Option Cell) := do
  if let some r ← matricesByHand c "P1" false then return some r
  if let some r ← failsOnEvery c false "P1" then return some r
  if foundToo.contains c then return ← absent c "P1"
  -- of what is refuted by hand no proof is sought, and no other refutation
  if ← ["_individuals", "_either", "_pairs", "_functions"].anyM fun after => return (← handName c "not_" after).isSome then return ← failsByHand c
  orElse (spared c .pred (some false) "P1") <| orElse (simplified c .pred none 8000 "P1") <| orElse (absent c "P1") <|
    orElse (byHand c .pred true "P1") (supplied c "P1")
/-- for the same, apparent variables being granted too -/
def morePred (c : Name) : MetaM (Option Cell) :=
  orElse (failsOnEvery c true "P3") <| orElse (moreByHand c) <| orElse (sparedMore c .pred) (simplified c .pred (some false) 8000 "P3")
/-- The rows of ✱30 to ✱38 (docs/REDUCIBILITY_MAP_RELATIONS.md): any function (L) or a predicative one (P) for each letter, with no
    comprehension (0), or with that of the first reading (1), the second (2) or the third (3); what fails on the third for another kind
    of argument (K); and the label for a predicative function on the first and the second reading where classes and relations of individuals may
    stand for arguments (C). A label S carries over from the first reading to the third, and from any function to a predicative one, and a
    label N the other way. Last, what the theorem of each label asks of a system (`asks`), which relations_map.py compares with the page. -/
def rowMore (c : Name) : MetaM Json := withTheReader Core.Context (fun c => { c with maxHeartbeats := 60 * 1000 * 1000 }) do
  let t0 ← IO.monoMsNow
  let isS (x : Option Cell) := (x.map (·.v)) == some "S"
  let isN (x : Option Cell) := (x.map (·.v)) == some "N"
  -- a proof that puts other letters for the letters of individuals is one for the system of its reading, and not for the others
  let ofLetters (x : Option Cell) := ((x.map (·.how)).getD "").endsWith "letters"
  let step (s : String) : MetaM Unit := do
    if let some f ← IO.getEnv "RED_MAP_TIMES" then
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s!"{c} {s} {(← IO.monoMsNow) - t0}"
  -- a proof by hand for any letters, where matrices are granted, is one in four columns
  let H ← byHand c .any true "L1"
  -- what fails where matrices are granted, or apparent variables too, fails where nothing is, so that is asked first
  let P1 ← if isS H then pure H else matricesPred c
  let E ← if isN P1 then pure P1 else failsOnEvery c true "P3"
  step "P1"
  -- everything written out being granted
  let W ← needed c .second true "L3"
  step "W"
  -- with no comprehension
  let bare ← bareByHand c
  let L0 ← if isN E then pure E else if isN W then pure W else if isN bare then pure bare else
    orElse (spared c .any none "L0") <| orElse (tableau c .any 4000 "L0") (needed c .second false "L0")
  step "L0"
  let P0 ← if isN E then pure E else if isS L0 then pure L0 else if isN bare then pure bare else
    orElse (spared c .pred none "P0") <| orElse (tableau c .pred 4000 "P0") <| orElse (needed c .pred false "P0") (tableau c .pred 20000 "P0")
  step "P0"
  let L0 := if L0.isNone && isN P0 then P0 else L0
  let P1 := if isS P0 then P0 else P1
  let P3 ← if isS P1 && !ofLetters P1 then pure P1 else if isN E && P1.isNone then pure E else morePred c
  let P2 ← secondPred c P1
  let K ← elsewhere c
  -- where statements about classes are granted as functions of individuals
  let with_ := [("P1", ← SystemOf.matrices.withStatementsToo c P1 "first"), ("P2", ← SystemOf.onIndividuals.withStatementsToo c P2 "second"),
    ("P3", ← SystemOf.within.withStatementsToo c P3 "third")].filterMap fun (k, x) => x.map fun x => (k, Json.str x)
  -- the labels for the systems themselves
  SystemOf.matrices.check c P1 "first"
  SystemOf.within.check c P3 "third"
  SystemOf.within.check c K "thirdK"
  -- the same where F!(φ!ẑ, x) is granted as a function of x: for what fails by (e), and for the proofs in which no formula with an apparent
  -- function is admitted to comprehension
  if isN P3 || (P1.map (·.how)) == some "variables" then SystemOf.check (.assigned true) c P1 "thirdA"
  else if isS P3 && !((P3.map (·.how)).getD "").startsWith "functions" then SystemOf.check (.assigned true) c P3 "thirdA"
  step "P3"
  let L1 ← if isS L0 then pure L0 else if isS H then pure H else if isN W then pure W else if isN P1 then pure P1 else
    orElse (matricesByHand c "L1" true) <| orElse (spared c .any (some false) "L1") (orElse (byCases c "L1") (simplified c .any none 8000 "L1"))
  step "L1"
  let L3 ← if isS L1 && !ofLetters L1 then pure L1 else if isN W then pure W else if isN P3 then pure P3 else
    orElse (anyByHand c "L3") <| orElse (sparedMore c .any) (simplified c .any (some false) 8000 "L3")
  step "L3"
  let A ← if isN W then keep c "written" (SpareRed.writtenAt c 300) else pure none
  -- where classes and relations of individuals may stand for arguments: last, since a search may take many steps
  let C1 ← SystemOf.matrices.withClassesToo c P1 P2 "first"
  let C2 ← SystemOf.onIndividuals.withClassesToo c P2 P2 "second"
  step "C"
  let cell (x : Option Cell) : Json := (x.getD { v := "O" }).json
  let asks ← [("L0", L0), ("L1", L1), ("L3", L3), ("P0", P0), ("P1", P1), ("P2", P2), ("P3", P3), ("C1", C1), ("C2", C2), ("K", K)].filterMapM fun (k, x) =>
    x.mapM fun x => return (k, Json.str (← if x.asks == "" then asked x.thm else pure x.asks))
  let ms := (← IO.monoMsNow) - t0
  if (← IO.getEnv "RED_MAP_WHY").isSome then IO.eprintln s!"{c}: {ms} ms"
  return .mkObj ([("name", .str c.getString!), ("L0", cell L0), ("L1", cell L1), ("L3", cell L3), ("P0", cell P0), ("P1", cell P1), ("P2", cell P2), ("P3", cell P3),
    ("C1", cell C1), ("C2", cell C2)] ++
    ([("K", K), ("W", A)].filterMap fun (k, x) => x.map fun x => (k, cell (some x))) ++ (if with_.isEmpty then [] else [("with", .mkObj with_)]) ++ [("asks", .mkObj asks)])
end RedMap

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
#eval show CommandElabM Unit from do
  let chapters := ((← IO.getEnv "RED_MAP_CHAPTERS").getD "13").splitOn ","
  let some out ← IO.getEnv "RED_MAP_OUT" | throwError "RED_MAP_OUT is not set"
  let h ← IO.FS.Handle.mk out .write
  liftTermElabM do
    if chapters.any fun k => ((k.splitOn ".").head!.toNat?.getD 0) ≥ 30 then
      for c in SpareRed.rules do
        let (ty, pf) ← withCurrHeartbeats <| SpareRed.spare c .pred (some false) true (some false)
        RedMap.record (SpareRed.ruleName c) ty pf
    for c in ← RedMap.propositions do
      let k := RedMap.key c
      unless chapters.contains k.head! || chapters.contains (k.head! ++ "." ++ ((k[1]!.take 1).toString)) do continue
      if let some cells := ← IO.getEnv "RED_MAP_CELLS" then
        let t0 ← IO.monoMsNow
        let mut out := [("name", Json.str c.getString!)]
        for k in cells.splitOn "," do
          let v ← match k with
            | "L3" => RedMap.sparedMore c .any
            | "P3" => RedMap.morePred c
            | "P1" => RedMap.matricesPred c
            | _ => pure none
          out := out ++ [(k, (v.getD { v := "O" }).json)]
        h.putStrLn (Json.mkObj (out ++ [("ms", toJson ((← IO.monoMsNow) - t0))])).compress
        h.flush
        continue
      let more := (k.head!.toNat?.getD 0) ≥ 30
      h.putStrLn (← if more then RedMap.rowMore c else RedMap.row c).compress
      h.flush
  h.putStrLn "done"

-- The map of which propositions need ✱12·1 or ✱12·11 (docs/REDUCIBILITY_MAP.md): for each numbered proposition whose
-- library proof uses the axiom, look for a structure in which it fails and for a proof without the axiom, and have
-- Lean's kernel check whichever is found, as a theorem. Run by reducibility_map.py, which names the chapters in the
-- environment variable RED_MAP_CHAPTERS and the output file in RED_MAP_OUT.
--
-- What a search returns is not trusted. A refutation is a theorem `¬ ∀ V, …` and a proof without the axiom one of
-- `QThm S` for every S without the class `Reducibility`; the statement of each is made here from the library's own.
-- Theorems written by hand (PM/WithoutRed/Selected.lean, Periodic.lean, Entries.lean, NoComprehension.lean) are used in the
-- same way, for the statement made here. Each is added to the environment with `addDecl`, and its axioms are collected: any axiom at
-- all is an error.
import Lean
import PM
import PM.WithoutRed.Selected
import PM.WithoutRed.NoComprehension
open Lean Meta Elab Command PM PM.WithoutRed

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

/-- the premiss of ✱22·94, ✱22·95 and the like, that fα is extensional: for the f's that stand for the letter, ✱20·11 and ✱21·11 -/
def premiss (t : Expr) : MetaM Expr := do
  let some n := if t.isAppOf ``ClsExt then some ``clsExt_cls else if t.isAppOf ``RelExt then some ``relExt_rel else none
    | throwError "a premiss: {t}"
  let c ← mkConstWithFreshMVarLevels n
  let (xs, _, r) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq r t do throwError "a premiss: {t}"
  instantiateMVars (mkAppN c xs)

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
/-- the truth value; no elementary proposition is true in these structures -/
def evaluate (tables : Array Table) (env : Array Nat) : Fml → Bool
  | .atom => false
  | .neg p => !evaluate tables env p
  | .or p q => evaluate tables env p || evaluate tables env q
  | .all n p => (List.range n).all fun i => evaluate tables (env.push i) p
  | .ap t f x y =>
    match tables[t]? with
    | none => false
    | some T => T.at_[(env[f]! * T.x + env[x]!) * T.y + (y.map (env[·]!)).getD 0]!

/-- values of the letters at which the statement ty is false in D, if one is met among those tried -/
partial def search (V : Expr) (D : Model) (ty : Expr) : MetaM (Option (List Expr)) := do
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
    -- `left` counts the choices of values still tried
    let rec try_ (env : Array Nat) : List (List Nat) → StateM Nat (Option (Array Nat))
      | [] => do
        if (← get) == 0 then return none
        modify (· - 1)
        return if evaluate tables env p then none else some env
      | c :: cs => c.findSomeM? fun v => try_ (env.push v) cs
    let some env := (try_ #[] choices.toList).run' 5000 | return none
    let vals ← vars.zipIdx.mapM fun ((x, τ), i) => return (x, (← valuesOf D τ)[env[i]!]!)
    return some (all.toList.map fun
      | .inl x => ((vals.find? (·.1 == x)).map (·.2)).get!
      | .inr v => v)

/-- the proposition's statement for the family V and system S, at individuals, without the class -/
def statement (c : Name) (m : SpareRed.Letters) (V S : Expr) (indOnly : Bool := true) : MetaM Expr := do
  let ci ← getConstInfo c
  withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
    let ty ← instantiateForall ci.type #[V, S]
    SpareRed.withLetters V m indOnly ty (fun _ => return inst) fun xs vals => do
      let stmt := (← inferType (mkAppN (mkConst c) (#[V, S] ++ vals))).headBeta
      mkForallFVars xs stmt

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
  let some w ← search den D ty | return none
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
def Cell.json (c : Cell) : Json :=
  .mkObj ([("v", .str c.v)] ++ ([("how", c.how), ("at", c.at_), ("reading", c.reading)].filter (·.2 != "")).map fun (k, s) => (k, .str s))

def baseStructures : List Model :=
  [``constD, ``constAll, ``isOne, ``isZero, ``onlyFalse, ``onlyTrue, ``fullOne, ``oneEach].map .sm
/-- those tried first for predicative letters -/
def fewStructures : List Model := [``Few.twins, ``Few.single, ``Few.crossed, ``Few.noUnion, ``Few.pairs,
  ``Few.implications].map .few

def spared (c : Name) (m : SpareRed.Letters) (low : Option Bool) (tag : String) : MetaM (Option Cell) := do
  for indOnly in [false, true] do
    let r ← attempt do
      let (ty, pf) ← SpareRed.spare c m low indOnly
      record (`RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}{if indOnly then "_individuals" else ""}") ty pf
      return some ()
    if r.isSome then return some ⟨"S", if indOnly then "individuals" else "", "", ""⟩
  return none
/-- by cases on each letter; at individuals only where an order did not come out for the types in general -/
def byCases (c : Name) (tag : String) : MetaM (Option Cell) := do
  let go (indOnly : Bool) : MetaM Unit := do
    let (ty, pf) ← SpareRed.spareCases c false indOnly
    record (`RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}{if indOnly then "_individuals" else ""}") ty pf
  let r ← tryCatchRuntimeEx (withCurrHeartbeats do go false; return "") fun e => return (← e.toMessageData.toString)
  if r == "" then return some ⟨"S", "cases", "", ""⟩
  unless r.startsWith "order:" do return none
  if (← attempt do go true; return some ()).isSome then return some ⟨"S", "cases, individuals", "", ""⟩
  return none
/-- a proof by ✱1 to ✱11, looked for afresh in so many steps -/
def tableau (c : Name) (m : SpareRed.Letters) (steps : Nat) (tag : String) : MetaM (Option Cell) := attempt do
  let (ty, pf) ← SpareRed.bare c m false steps
  record (`RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}") ty pf
  return some ⟨"S", "", "", ""⟩
def needed (c : Name) (m : SpareRed.Letters) (withCompr : Bool) (tag : String) : MetaM (Option Cell) := do
  for D in if withCompr then [.sm ``constD] else (if m == .pred then fewStructures else []) ++ baseStructures do
    let r ← attempt do
      let some (ty, pf) ← refute c m D withCompr | return none
      record (`RedMapThm ++ .mkSimple s!"needed_{c.getString!}_{tag}") ty pf
      return some ()
    if r.isSome then return some ⟨"N", D.name.getString!, "", ""⟩
  return none
/-- the library's statement, in every system with the condition, from a theorem that takes the types, then the condition,
    then the letters; a condition on a letter that the theorem does not ask for is passed over -/
def handSpared (n : Name) (cond : Expr → Expr → Expr) (m : SpareRed.Letters) (c : Name) (tag : String) : MetaM (Option Cell) := attempt do
  let (ty, pf) ← withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
    withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => withLocalDeclD `hS (cond V S) fun hS => do
      let st ← statement c m V S false
      forallTelescope st fun xs _ => do
        let types ← xs.filterM fun x => return (← inferType x).isConstOf ``Ty
        let letters ← xs.filterM fun x => return !(← inferType x).isConstOf ``Ty
        let mut pf := mkAppN (mkConst n) (#[V, S] ++ types ++ #[hS])
        for x in letters do
          let .forallE _ d _ _ ← whnf (← inferType pf) | throwError "a letter too many"
          if ← isDefEq d (← inferType x) then pf := mkApp pf x
        return (← mkForallFVars #[V, S, hS] st, ← mkLambdaFVars (#[V, S, hS] ++ xs) pf)
  record (`RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}") ty pf
  return some ⟨"S", "by hand", "", ""⟩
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
    record (`RedMapThm ++ .mkSimple s!"spared_{c.getString!}_{tag}") ty (mkConst alt)
    return some ⟨"S", "by hand", "", ""⟩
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
    return some ⟨"N", "by hand", "", ""⟩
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
  return some ⟨"M", "by hand", s, ""⟩
/-! At written formulas -/
def keep (c : Name) (tag : String) (x : MetaM (String × Expr × Expr)) : MetaM (Option Cell) := attempt do
  let (names, ty, pf) ← x
  record (`RedMapThm ++ .mkSimple s!"{tag}_{c.getString!}") ty pf
  return some ⟨"N", "", names, ""⟩
/-- It fails at `x = a`; or it is a theorem at every written formula, with comprehension for matrices. -/
def written (c : Name) : MetaM (Option Cell) := do
  if let some r ← keep c "written" (SpareRed.writtenAt c 300) then return some r
  if let some n ← handName c "not_" "_ident" then
    let some s ← handFails n (fun V S => mkApp3 (mkConst ``FirstOrderOnly) V (mkConst ``Reading.first) S) c "written" | return none
    -- and it holds there where `x = a` is granted as a function of φ!ẑ and x, as it may be on the second reading
    let some n' ← handName c "ident_" "_second" | return none
    let some _ ← handHolds n' c "second" | return none
    return some ⟨"N", "by hand", s, "first"⟩
  for indOnly in [false, true] do
    let r ← attempt do
      let (ty, pf) ← SpareRed.spare c .built (some false) indOnly
      record (`RedMapThm ++ .mkSimple s!"every_{c.getString!}{if indOnly then "_individuals" else ""}") ty pf
      return some ()
    if r.isSome then return some ⟨"S", if indOnly then "individuals" else "", "", "first"⟩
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
  return some ⟨"N", "by hand", names, ""⟩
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
  let cell (x : Option Cell) : Json := (x.getD ⟨"O", "", "", ""⟩).json
  let e := match E with | some (some true) => [("E", Json.str "individuals")] | some _ => [("E", .str "yes")] | none => []
  return .mkObj ([("name", .str c.getString!), ("L1", cell L1), ("L0", cell L0), ("P1", cell P1), ("P0", cell P0)] ++ e ++
    (if isN then [("W", cell W)] else []) ++ if isS then [("D", cell D)] else [])
end RedMap

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
#eval show CommandElabM Unit from do
  let chapters := ((← IO.getEnv "RED_MAP_CHAPTERS").getD "13").splitOn ","
  let some out ← IO.getEnv "RED_MAP_OUT" | throwError "RED_MAP_OUT is not set"
  let h ← IO.FS.Handle.mk out .write
  liftTermElabM do
    for c in ← RedMap.propositions do
      let k := RedMap.key c
      unless chapters.contains k.head! || chapters.contains (k.head! ++ "." ++ ((k[1]!.take 1).toString)) do continue
      h.putStrLn (← RedMap.row c).compress
      h.flush
  h.putStrLn "done"

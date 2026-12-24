import Lean
import PM.WithoutRed.Spare
/-!
  Proofs by ✱1 to ✱11 alone, found by a program (docs/REDUCIBILITY_MAP.md). Without comprehension the types are so many
  kinds of variable, and a formula is one of first-order logic over them, `f!x` and `f!(x, y)` being its atoms. The program
  looks for a proof by analytic tableaux: to prove F it breaks F up, until each branch has a formula and its negation. A
  failure means only that none was found within the bounds set.

  A branch is kept as one formula, the disjunction g of what stands on it, F last: `or f g` where f is added. A branch closed
  is g proved. The steps are lemmas of PM/WithoutRed/Steps.lean (`Tableau`), each from the branches above it to the one below.
  As with PM/WithoutRed/Spare.lean, what the search returns is a proof term that Lean's kernel checks.
-/
namespace SpareRed
open Lean Meta Elab PM PM.WithoutRed
namespace Tableau
/-- the constructor form of a type -/
partial def tyForm (τ : Expr) : MetaM Expr := do
  let τ ← whnfR τ
  let num (k : Expr) : MetaM Expr := do
    let k ← whnfD k
    match ← getNatValue? k with
    | some n => return mkRawNatLit n
    | none => return if k.isConstOf ``Nat.zero then mkRawNatLit 0 else k
  match τ.getAppFnArgs with
  | (``Ty.fn1, #[a, k]) => return mkApp2 (mkConst ``Ty.fn1) (← tyForm a) (← num k)
  | (``Ty.fn2, #[a, b, k]) => return mkApp3 (mkConst ``Ty.fn2) (← tyForm a) (← tyForm b) (← num k)
  | _ => return τ
/-- a formula with ∼, ∨, quantifiers and applications of variables made plain; what is applied otherwise stays as it is -/
partial def form (V p : Expr) : MetaM Expr := do
  let p ← qf p
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => return mkApp2 (mkConst ``QF.neg) V (← form V q)
  | (``QF.or, #[_, q, r]) => return mkApp3 (mkConst ``QF.or) V (← form V q) (← form V r)
  | (``QF.all, #[_, τ, f]) =>
    let τ ← tyForm τ
    withLocalDeclD `x (mkApp V τ) fun x => do
      return mkApp3 (mkConst ``QF.all) V τ (← mkLambdaFVars #[x] (← form V (beta1 f x)))
  | (``QF.app1, #[_, a, k, f, x]) => return mkAppN (mkConst ``QF.app1) #[V, a, k, ← whnfR f, ← whnfR x]
  | (``QF.app2, #[_, a, b, k, f, x, y]) => return mkAppN (mkConst ``QF.app2) #[V, a, b, k, ← whnfR f, ← whnfR x, ← whnfR y]
  | _ => return p
/-- the formula without the types of its applications, to compare formulas by -/
partial def key (p : Expr) : Expr :=
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => .app (mkConst `n) (key q)
  | (``QF.or, #[_, q, r]) => mkApp2 (mkConst `o) (key q) (key r)
  | (``QF.all, #[_, τ, .lam _ _ b _]) => .app (mkConst `a) (.lam `x τ (key b) .default)
  | (``QF.app1, #[_, _, _, f, x]) => mkApp2 (mkConst `r) f x
  | (``QF.app2, #[_, _, _, _, f, x, y]) => mkApp3 (mkConst `r) f x y
  | _ => p
def negKey (k : Expr) : Expr := if k.isAppOf `n then k.appArg! else .app (mkConst `n) k

/-- A proof found: the formulas are numbered, and each step names the one it breaks up and those it adds. -/
inductive Proof where
  | close (p np : Nat)
  | or_ (i a b : Nat) (k : Proof)
  | negNeg (i a : Nat) (k : Proof)
  | negOr (i a b : Nat) (k1 k2 : Proof)
  | all_ (i : Nat) (y : Expr) (a : Nat) (k : Proof)
  | negAll (i : Nat) (y : Expr) (a : Nat) (k : Proof)
deriving Inhabited
/-- with the numbers of the formulas used -/
abbrev Found := Proof × List Nat
def using_ (add : List Nat) (also : List Nat) (k : Found) (mk : Proof → Proof) : Found :=
  if add.any k.2.contains then (mk k.1, ((k.2.filter (!add.contains ·)) ++ also).eraseDups) else k

structure Branch where
  known : Std.HashMap Expr Nat := {}
  /-- to be broken up: without branching, and with -/
  plain : List (Nat × Expr) := []
  forks : List (Nat × Expr) := []
  /-- formulas ∼(x)φx: the variables put for x, and how many -/
  rest : List (Nat × Expr × List Expr) := []
  vars : List (Expr × Expr) := []
structure State where
  forms : Array Expr := #[]
  lctx : LocalContext
  fuel : Nat
  /-- the count of heartbeats at which to stop, if not 0 -/
  stop : Nat := 0
  /-- for each variable that a step (x)φx brought in, the number of the formula it brought in -/
  brought : List (Expr × Nat) := []
abbrev SearchM := StateT State MetaM

/-- add a formula; a pair (p, ∼p) if the branch closes -/
def add (b : Branch) (p : Expr) : SearchM (Nat × Branch × Option Found) := do
  let n := (← get).forms.size
  modify fun s => { s with forms := s.forms.push p }
  let k := key p
  if let some m := b.known[negKey k]? then
    let (i, j) := if k.isAppOf `n then (m, n) else (n, m)
    return (n, b, some (.close i j, [i, j]))
  let b := if b.known.contains k then b else { b with known := b.known.insert k n }
  let b := match p.getAppFnArgs with
    | (``QF.or, _) | (``QF.all, _) => { b with plain := b.plain ++ [(n, p)] }
    | (``QF.neg, #[_, q]) => match q.getAppFnArgs with
      | (``QF.neg, _) => { b with plain := b.plain ++ [(n, p)] }
      | (``QF.or, _) => { b with forks := b.forks ++ [(n, p)] }
      | (``QF.all, _) => { b with rest := b.rest ++ [(n, p, [])] }
      | _ => b
    | _ => b
  return (n, b, none)

partial def search (V : Expr) (b : Branch) : SearchM (Option Found) := do
  let s ← get
  if s.fuel == 0 then return none
  if s.stop != 0 then if (← IO.getNumHeartbeats) > s.stop then return none
  set { s with fuel := s.fuel - 1 }
  let has (p : Expr) := b.known.contains (key p)
  let neg (p : Expr) := mkApp2 (mkConst ``QF.neg) V p
  let one (b : Branch) (p : Expr) (also : List Nat) (mk : Nat → Proof → Proof) : SearchM (Option Found) := do
    let (a, b, c) ← add b p
    let some k ← (match c with | some c => pure (some c) | none => search V b) | return none
    return some (using_ [a] also k (mk a))
  match b.plain with
  | (i, p) :: plain =>
    let b := { b with plain }
    match p.getAppFnArgs with
    | (``QF.or, #[_, q, r]) =>
      if has q && has r then return ← search V b
      let (a1, b, c1) ← add b q
      let (a2, b, c2) ← add b r
      let some k ← (match c1.orElse fun _ => c2 with | some c => pure (some c) | none => search V b) | return none
      return some (using_ [a1, a2] [i] k (.or_ i a1 a2))
    | (``QF.neg, #[_, q]) =>
      let q := q.appArg!
      if has q then return ← search V b
      one b q [i] (.negNeg i)
    | (_, #[_, τ, f]) =>
      if b.vars.any fun (y, σ) => σ == τ && has (beta1 f y) then return ← search V b
      let y ← mkFreshFVarId
      modify fun s => { s with lctx := s.lctx.mkLocalDecl y `y (mkApp V τ) }
      modify fun s => { s with brought := (.fvar y, s.forms.size) :: s.brought }
      one { b with vars := b.vars ++ [(.fvar y, τ)] } (beta1 f (.fvar y)) [i] (.all_ i (.fvar y))
    | _ => return none
  | [] =>
  let sides (p : Expr) : Expr × Expr := (p.appArg!.appFn!.appArg!, p.appArg!.appArg!)
  -- what one side of is already there needs no branching; a side that closes at once comes first
  let forks := b.forks.filter fun (_, p) => let (q, r) := sides p; !(has (neg q) || has (neg r))
  let closes (p : Expr) := b.known.contains (key p)
  let next := (forks.find? fun (_, p) => let (q, r) := sides p; closes q || closes r).orElse fun _ => forks.head?
  match next with
  | some (i, p) =>
    let b := { b with forks := forks.filter (·.1 != i) }
    let (q, r) := sides p
    let branch (p : Expr) : SearchM (Option (Nat × Found)) := do
      let (a, b, c) ← add b p
      let some k ← (match c with | some c => pure (some c) | none => search V b) | return none
      return some (a, k)
    let some (a1, k1) ← branch (neg q) | return none
    if !k1.2.contains a1 then return some k1
    let some (a2, k2) ← branch (neg r) | return none
    if !k2.2.contains a2 then return some k2
    return some (.negOr i a1 a2 k1.1 k2.1, ((k1.2.erase a1) ++ (k2.2.erase a2) ++ [i]).eraseDups)
  | none =>
    let b := { b with forks }
    -- the instance that has been longest due, by how many each formula has had
    let due := b.rest.filterMap fun (i, p, used) =>
      let τ := p.appArg!.appFn!.appArg!
      let f := p.appArg!.appArg!
      (b.vars.find? fun (y, σ) => σ == τ && !used.contains y).map fun (y, _) => (used.length, i, y, f)
    let first : Option (Nat × Nat × Expr × Expr) := due.foldl (init := none) fun
      | some m, d => if d.1 < m.1 then some d else some m
      | none, d => some d
    let some (_, i, y, f) := first | return none
    let b := { b with rest := b.rest.map fun (j, p, used) => if j == i then (j, p, y :: used) else (j, p, used) }
    let p := neg (beta1 f y)
    if has p then return ← search V b
    -- where the variable is put for another, the step that brought it in is used, even if its formula is not
    one b p (i :: ((← get).brought.lookup y).toList) (.negAll i y)

/-- The proof term, g being the disjunction of the formulas `on`, the last first. -/
partial def term (V S : Expr) (forms : Array Expr) (goal : Expr) (on : List (Nat × Expr)) (P : Proof) : MetaM Expr := do
  let g := match on with | (_, g) :: _ => g | [] => goal
  let lem (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst (`PM.WithoutRed.Tableau ++ n)) (#[V, S] ++ args)
  let or_ (p g : Expr) := mkApp3 (mkConst ``QF.or) V p g
  let f (i : Nat) := forms[i]!
  -- `f i ⊃ g`
  let rec mem (i : Nat) : List (Nat × Expr) → MetaM Expr
    | (j, _) :: rest => do
      let g' := match rest with | (_, g) :: _ => g | [] => goal
      if i == j then return lem `here #[f i, g']
      return lem `there #[f j, f i, g', ← mem i rest]
    | [] => if i == 0 then return mkAppN (mkConst ``QL.t2_08) #[V, S, goal] else throwError "tableau: formula {i} is not there"
  let push (a : Nat) (on : List (Nat × Expr)) := (a, or_ (f a) (match on with | (_, g) :: _ => g | [] => goal)) :: on
  match P with
  | .close i j => return lem `close #[f i, g, ← mem i on, ← mem j on]
  | .or_ i a b k => return lem `or_ #[f a, f b, g, ← mem i on, ← term V S forms goal (push b (push a on)) k]
  | .negNeg i a k => return lem `negNeg #[f a, g, ← mem i on, ← term V S forms goal (push a on) k]
  | .negOr i a b k1 k2 =>
    return lem `negOr #[(f a).appArg!, (f b).appArg!, g, ← mem i on, ← term V S forms goal (push a on) k1, ← term V S forms goal (push b on) k2]
  | .all_ i y a k =>
    let p := f i
    return lem `all_ #[p.appFn!.appArg!, p.appArg!, g, ← mem i on, ← mkLambdaFVars #[y] (← term V S forms goal (push a on) k)]
  | .negAll i y a k =>
    let p := (f i).appArg!
    return lem `negAll #[p.appFn!.appArg!, p.appArg!, g, ← mem i on, y, ← term V S forms goal (push a on) k]
end Tableau

/-- a proof of the formula p, in any system S, from ✱1 to ✱11 -/
def tableau (V S p : Expr) (fuel : Nat) (million : Nat := 0) : MetaM Expr := do
  let goal ← Tableau.form V p
  let mut vars := []
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isApp && t.appFn! == V then vars := vars ++ [(d.toExpr, ← Tableau.tyForm t.appArg!)]
  let go : Tableau.SearchM (Option Tableau.Found) := do
    let (_, b, _) ← Tableau.add { vars } goal
    Tableau.search V b
  let now ← IO.getNumHeartbeats
  let (r, s) ← go.run { lctx := ← getLCtx, fuel, stop := if million == 0 then 0 else now + 1000000 * million }
  let some (P, _) := r | throwError "tableau: nothing found, {s.fuel} steps left"
  withLCtx s.lctx (← getLocalInstances) <| Tableau.term V S s.forms goal [] P

/-- the statement of a proposition of PM without its reducibility class, and a proof by ✱1 to ✱11 if one is found -/
def bare (c : Name) (m : Letters) (indOnly : Bool) (fuel : Nat := 4000) : MetaM (Expr × Expr) := do
  let ci ← getConstInfo c
  withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
  withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => do
    let (xs, stmt) ← withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
      withLetters V m indOnly (← instantiateForall ci.type #[V, S]) (fun _ => return inst) fun xs vals => do
        return (#[], ← mkForallFVars xs (← inferType (mkAppN (mkConst c) (#[V, S] ++ vals))).headBeta)
    forallTelescope stmt fun ys st => do
      unless st.isAppOf ``QThm do throwError "a premiss: {st}"
      let pf ← tableau V S st.appArg! fuel
      let outer := #[V, S] ++ xs ++ ys
      return (← mkForallFVars outer st, ← mkLambdaFVars outer pf)
/-- the statement of a proposition for individuals, where comprehension is granted, for matrices or for the formulas of
    `Presupposes` (`more`), and a proof if one is found: it is simplified by `norm`, and what is left proved by ✱1 to ✱11 -/
def normBare (c : Name) (m : Letters) (more : Option Bool) (fuel : Nat) (ind : Bool := false) (supplied : Bool := false) : MetaM (Expr × Expr) := do
  let ci ← getConstInfo c
  withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
  withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S =>
  withLocalDeclD `hS (if ind then mkApp2 (mkConst ``ForIndividuals) V S else condOf V S false (mkConst ``Bool.false) more) fun hS => do
    let stmt ← withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
      withLetters V m true (← instantiateForall ci.type #[V, S]) (fun _ => return inst) fun xs vals => do
        mkForallFVars xs (← inferType (mkAppN (mkConst c) (#[V, S] ++ vals))).headBeta
    forallTelescope stmt fun ys st => do
      unless st.isAppOf ``QThm do throwError "a premiss: {st}"
      let p := st.appArg!
      let low ← if ind then mkAppM ``ForIndividuals.low #[hS] else if more.isSome then mkAppM ``Presupposes.low #[hS] else pure hS
      let ctx : Ctx := { V := V, S := S, low := some low, q := mkConst ``Bool.false, more := more.map (·, hS), supplied := supplied }
      let ((q, h), _) ← ((norm p).run (if ind then { ctx with ind := some hS } else ctx)).run {}
      let pf ← if isT q then mkAppOptM ``PM.WithoutRed.T_thm #[V, S] else tableau V S q fuel 30
      let pf ← match h with | some h => mkAppM ``QThm.mp #[pf, ← mkAppM ``qiffMpr #[h]] | none => pure pf
      let outer := #[V, S, hS] ++ ys
      return (← mkForallFVars outer st, ← mkLambdaFVars outer pf)
/-- a proof by ✱1 to ✱11 of the formula expected, whose variables are those at hand -/
elab "byLogic% " n:num : term <= ty => do
  let ty ← instantiateMVars ty
  let (``QThm, #[V, S, p]) := (← whnfR ty).getAppFnArgs | throwError "no theorem of a system: {ty}"
  withOptions (fun o => maxRecDepth.set o 100000) <| tableau V S p n.getNat
/-- for a proposition, where the formulas of `Presupposes .individuals` are granted, or matrices, at individuals and predicative letters: that it is
    equivalent to what `norm` makes of it -/
elab "simplified% " c:ident more:(&"more")? : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo c
  let more := if more.isSome then some false else none
  withOptions (fun o => maxRecDepth.set o 100000) <|
    withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
    withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S =>
    withLocalDeclD `hS (condOf V S false (mkConst ``Bool.false) more) fun hS => do
      forallTelescope (← statement c .pred V S) fun ys st => do
        let low ← if more.isSome then mkAppM ``Presupposes.low #[hS] else pure hS
        let ((_, h), _) ← ((norm st.appArg!).run { V := V, S := S, low := some low, q := mkConst ``Bool.false, more := more.map (·, hS) }).run {}
        let some h := h | throwError "nothing to simplify"
        mkLambdaFVars (#[V, S, hS] ++ ys) h
/-- the proof found, for letters of `any` order or `pred`icative -/
elab "byTableau% " c:ident l:spareLetters : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let mut (ty, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| bare n (readLetters l) false
  -- the types, V and S are left to be found from the statement
  while ty.isForall && ty.bindingInfo! != .default do
    let v ← mkFreshExprMVar ty.bindingDomain!
    (ty, pf) := (ty.bindingBody!.instantiate1 v, mkApp pf v)
  return pf
end SpareRed

import Lean
import PM.Found9.Drinker
/-!
  Meta code for the proof search of PM/Found9/SimulDrinker.lean: `search9d`, the search of
  PM/Found9/Simul.lean (`search9`) with, at a leading (∃y), ✱9·12 with a drinker as the premiss
  (`drinker9_printed` under the definitions as printed, `drinker9_plus` under those of reading L,
  PM/Found9/Drinker.lean). It is not part of any proof: it builds a proof term,
  which Lean's kernel checks like every other. It lives outside the `PM` namespace, as the check
  programs and `merge_split` (PM/Found9/SearchTactic.lean) do.

  - ✱9·13 for a leading (x), the variable introduced.
  - ✱9·1 with ✱9·12 (`exI`) for a leading (∃x), at variables of its type in the context: first the
    latest dummy (a variable introduced for a universal quantifier whose variable does not occur in
    what follows, or taken from `hV`; earlier dummies are not tried), then the others, the most recent
    first; if there is none, one is taken from the hypothesis `hV : ∀ τ, Nonempty (V τ)`. Where the
    variable of (∃x) does not occur in what follows (after β-reduction), only the first is tried.
  - An elementary matrix closed by an elementary tautology (`etaut`): its ∼ and ∨ are read as ✱1's,
    every other part is a letter, the truth table is computed here, and the proof is
    `elift (complete t _) σ` (✱1 for elementary propositions, PM/Found9/Base.lean, with the completeness
    of ✱1, PM/Complete.lean, `complete`), whose instance of `decide` the kernel checks.
  - At most `n` times (two by default), at a leading (∃y): ✱9·12 with the drinker
    (∃c) g (c′) . χc ⊃ χc′ as the premiss, for a later (y′) of the same type, g the kinds and types of
    the quantifiers between (∃y) and (y′), and χ a local function `V τ → EF V` or its negation. Under
    the definitions as printed, the implication from the drinker takes the drinker's negated
    quantifiers out with the proposition's, (c) before (∃y), (∃c′) after (y′) (PM/Found9/Drinker.lean),
    so y may take the value of c and c′ that of y′.
-/
namespace Star9Drinker
open Lean Meta Elab Tactic

/-- A formula of ✱1 at the meta level, its letters numbered. -/
inductive Fm where
  | var : Nat → Fm
  | neg : Fm → Fm
  | or : Fm → Fm → Fm

def Fm.eval (v : Nat → Bool) : Fm → Bool
  | .var i => v i
  | .neg a => !a.eval v
  | .or a b => a.eval v || b.eval v

def Fm.isTaut (n : Nat) (f : Fm) : Bool :=
  (List.range (2 ^ n)).all fun m => f.eval fun i => (m >>> i) % 2 == 1

/-- The letter names `a0`, `a1`, … -/
def letter (i : Nat) : String := s!"a{i}"

def Fm.toExpr : Fm → Expr
  | .var i => mkApp (mkConst ``PM.F.var) (mkStrLit (letter i))
  | .neg a => mkApp (mkConst ``PM.F.neg) a.toExpr
  | .or a b => mkApp2 (mkConst ``PM.F.or) a.toExpr b.toExpr

/-- An elementary proposition read as a formula of ✱1: ∼ and ∨ are read, every other part is a
    letter (equal parts, the same letter). -/
partial def reflect (e : Expr) (atoms : Array Expr) : MetaM (Fm × Array Expr) := do
  let e ← whnfR e
  match e.getAppFnArgs with
  | (``PM.F9.EF.neg, #[_, a]) => do
    let (f, at₁) ← reflect a atoms
    return (.neg f, at₁)
  | (``PM.F9.EF.or, #[_, a, b]) => do
    let (f, at₁) ← reflect a atoms
    let (g, at₂) ← reflect b at₁
    return (.or f g, at₂)
  | _ => do
    let e ← instantiateMVars e
    match atoms.findIdx? (· == e) with
    | some i => return (.var i, atoms)
    | none => return (.var atoms.size, atoms.push e)

/-- Close `Thm9 S R (.el e)` when e is an elementary tautology: `elift (complete t _) σ`. -/
def etaut (g : MVarId) : MetaM Bool := g.withContext do
  let tgt ← whnfR (← g.getType)
  let some (V, S, R, P) := tgt.app4? ``PM.F9.Thm9 | return false
  let P ← whnfD P
  let some (_, e) := P.app2? ``PM.F9.PF.el | return false
  let (f, atoms) ← reflect e #[]
  if atoms.isEmpty then return false
  unless f.isTaut atoms.size do return false
  let tE := f.toExpr
  let σ ← withLocalDeclD `s (mkConst ``String) fun s => do
    let mut body := atoms[0]!
    for i in (List.range atoms.size).reverse do
      body ← mkAppM ``ite #[← mkEq s (mkStrLit (letter i)), atoms[i]!, body]
    mkLambdaFVars #[s] body
  let hdec ← mkDecideProof (← mkEq (mkApp (mkConst ``PM.F.isTaut) tE) (mkConst ``Bool.true))
  let hThm ← mkAppM ``PM.complete #[tE, hdec]
  let pf ← mkAppOptM ``PM.F9.elift #[V, S, R, none, hThm, σ]
  unless ← isDefEq (← inferType pf) tgt do return false
  g.assign pf
  return true

/-- The quantifiers in front of a proposition: kind (`true` for (x)) and type. -/
partial def prefixOf (P : Expr) : MetaM (List (Bool × Expr)) := do
  let P ← whnfD P
  match P.getAppFnArgs with
  | (``PM.F9.PF.all, #[V, τ, f]) =>
    withLocalDeclD `z (mkApp V τ) fun z => return (true, τ) :: (← prefixOf (f.beta #[z]))
  | (``PM.F9.PF.ex, #[V, τ, f]) =>
    withLocalDeclD `z (mkApp V τ) fun z => return (false, τ) :: (← prefixOf (f.beta #[z]))
  | _ => return []

/-- The list `[(k₁, τ₁), …]` as a term of type `List (Bool × Ty)`. -/
def listExpr (l : List (Bool × Expr)) : MetaM Expr := do
  let ty ← mkAppM ``Prod #[mkConst ``Bool, mkConst ``PM.Ty]
  let es ← l.mapM fun (k, τ) => mkAppM ``Prod.mk #[toExpr k, τ]
  mkListLit ty es

/-- The local functions `V τ → EF V`. -/
def letterFns (V τ : Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← whnfR d.type
    unless t.isForall do continue
    if t.bindingBody!.hasLooseBVars then continue
    unless ← isDefEq t.bindingBody! (mkApp (mkConst ``PM.F9.EF) V) do continue
    unless ← isDefEq t.bindingDomain! (mkApp V τ) do continue
    out := out.push d.toExpr
  return out

/-- The search: ✱9·13 for a leading (x); for a leading (∃x), ✱9·1 with ✱9·12 at the variables of its
    type in the context, the latest dummy first and then the others, the most recent first (one is
    taken from `hV` if there is none); an elementary tautology for the
    matrix; and, `cuts` times at most, ✱9·12 with a drinker (`drinker9_printed`, or `drinker9_plus`
    under L's definitions) as the premiss, for
    a local function χ or its negation, its two quantifiers matched with the leading (∃y) and a later
    (y′) of the same type, the quantifiers between them matched with dummies. -/
partial def search (hV : Expr) (g : MVarId) (cuts : Nat) (dums : Array FVarId := #[]) :
    MetaM Bool := g.withContext do
  let tgt ← whnfR (← g.getType)
  let some (V, S, R, P) := tgt.app4? ``PM.F9.Thm9 | return false
  let P ← whnfD P
  match P.getAppFnArgs with
  | (``PM.F9.PF.el, _) => etaut g
  | (``PM.F9.PF.all, #[_, τ, f]) => do
    let hTy ← withLocalDeclD `y (mkApp V τ) fun y => do
      mkForallFVars #[y] (mkApp4 (mkConst ``PM.F9.Thm9) V S R (f.beta #[y]))
    let h ← mkFreshExprSyntheticOpaqueMVar hTy
    g.assign (mkAppN (mkConst ``PM.F9.Thm9.gen) #[V, S, R, τ, f, h])
    let (y, g') ← h.mvarId!.intro1
    let dummy ← withLocalDeclD `z (mkApp V τ) fun z => do
      let b ← Core.betaReduce (← instantiateMVars (f.beta #[z]))
      return !b.containsFVar z.fvarId!
    search hV g' cuts (if dummy then dums.push y else dums)
  | (``PM.F9.PF.ex, #[_, τ, f]) => do
    let ty := mkApp V τ
    -- the variables of its type; of those that occur in nothing (from a universal quantifier whose
    -- variable did not occur in what follows), only the latest
    let mut cands : Array Expr := #[]
    let mut lastDummy : Option Expr := none
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      unless ← isDefEq d.type ty do continue
      if dums.contains d.fvarId then lastDummy := some d.toExpr
      else cands := cands.push d.toExpr
    if let some x := lastDummy then cands := cands.push x
    if cands.isEmpty then
      let gty ← g.getType
      let hTy ← withLocalDeclD `x ty fun x => mkForallFVars #[x] gty
      let h ← mkFreshExprSyntheticOpaqueMVar hTy
      g.assign (← mkAppOptM ``Nonempty.elim #[ty, gty, mkApp hV τ, h])
      let (x, g') ← h.mvarId!.intro1
      return ← search hV g' cuts (dums.push x)
    -- a quantifier whose variable does not occur in what follows takes any value, once
    let dummy ← withLocalDeclD `z ty fun z => do
      let b ← Core.betaReduce (← instantiateMVars (f.beta #[z]))
      return !b.containsFVar z.fvarId!
    let tries := if dummy then #[cands.back!] else cands
    for y in tries.reverse do
      let s ← saveState
      let h ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``PM.F9.Thm9) V S R (f.beta #[y]))
      g.assign (← mkAppOptM ``PM.F9.exI #[V, S, R, τ, f, y, h])
      if ← search hV h.mvarId! cuts dums then return true
      s.restore
    if cuts == 0 then return false
    let R' ← whnfD R
    let some (d, sw) := R'.app2? ``PM.F9.Reading.mk | return false
    let d ← whnfD d
    -- the drinker under the reading's definitions: as printed (any rule), or L's (with Switch)
    let lemma ← if d.isConstOf ``PM.F9.Defs.printed then pure ``PM.F9.drinker9_printed
      else if d.isConstOf ``PM.F9.Defs.plus then pure ``PM.F9.drinker9_plus
      else return false
    let pre ← prefixOf P
    let rest := pre.drop 1
    let fns ← letterFns V τ
    for j in List.range rest.length do
      let (k, σ) := rest[j]!
      unless k do continue
      unless ← isDefEq σ τ do continue
      let gl ← listExpr (rest.take j)
      for χ in fns do
        for neg in [false, true] do
          let χ' ← if neg then withLocalDeclD `x ty fun x => do
              mkLambdaFVars #[x] (mkApp2 (mkConst ``PM.F9.EF.neg) V (mkApp χ x))
            else pure χ
          let s ← saveState
          let L ← mkAppOptM lemma #[V, S, sw, hV, τ, χ', gl]
          let X := (← whnfR (← inferType L)).appArg!
          let h ← mkFreshExprSyntheticOpaqueMVar
            (mkApp4 (mkConst ``PM.F9.Thm9) V S R (← mkAppM ``PM.F9.Reading.imp #[R, X, P]))
          g.assign (mkAppN (mkConst ``PM.F9.Thm9.mp) #[V, S, R, X, P, L, h])
          if ← search hV h.mvarId! (cuts - 1) dums then return true
          s.restore
    return false
  | _ => return false

/-- `search9d hV`: the search above with at most two drinkers, `hV : ∀ τ, Nonempty (V τ)`. -/
syntax "search9d " term (" with " num)? : tactic
elab_rules : tactic
  | `(tactic| search9d $hV $[with $n]?) => do
    let g ← getMainGoal
    let hV ← g.withContext do instantiateMVars (← Term.elabTerm hV none)
    let cuts := match n with | some n => n.getNat | none => 2
    unless ← search hV g cuts do throwError "search9d: no proof found"
    replaceMainGoal []

end Star9Drinker

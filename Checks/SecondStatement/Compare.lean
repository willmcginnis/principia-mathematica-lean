import PM
/-!
  Compares a statement of the other model (Theirs/) with a theorem of the library, and has Lean's kernel check what is
  found. README.md in this folder says what the comparison is for; scripts/second_statement.py runs it.

  `derive` asks whether one statement gives another. The two formulas must be one formula when definitions are written
  out, or be joined by an equivalence that is proved (`Link`); the letters of the one are then settled by the other, and
  each premise of the one must be found among those of the other. What is found is a proof, and it is added to the
  environment as a theorem, `Second.theirs_…` or `Second.ours_…`, so that nothing here is taken on trust.
-/
open Lean Meta Elab Command
namespace Second

/-! ## The statements -/
/-- `Sym V (.ind a)` is `V a`, and so on: the types written out. -/
partial def clean (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    if e.isAppOfArity ``PM.Arg.Sym 2 then
      let e' ← whnfR e
      if e' != e then return .visit e'
    return .continue)
/-- Theirs is for things of any kind. Ours of ✱30 to ✱37 is for terms, of any type, and is compared at those kinds. -/
def atTerms (n : String) : Bool := ["30", "31", "32", "33", "34", "35", "36", "37"].contains (n.take 2).toString
def ours (n : String) : Name := `PM ++ Name.mkSimple s!"q{n}"
/-- The statement `b…` of Theirs/, closed: a type that begins with ∀ for its letters. -/
partial def theirs (n : String) : MetaM Expr := do
  let some v := (← getConstInfo (`PM ++ Name.mkSimple s!"b{n}")).value? | throwError "no statement b{n}"
  let rec go (e : Expr) (xs : Array Expr) : MetaM Expr := do
    match e with
    | .lam nm d b bi | .forallE nm d b bi =>
      if d.isConstOf ``PM.Arg && atTerms n then
        withLocalDecl nm .implicit (mkConst ``PM.Ty) fun a => go (b.instantiate1 (mkApp (mkConst ``PM.Arg.ind) a)) (xs.push a)
      else withLocalDecl nm bi (← clean d) fun x => go (b.instantiate1 x) (xs.push x)
    | _ => mkForallFVars xs (← clean e)
  go v #[]
/-- The formula of a statement at letters named in order, for the theorems of ByHand.lean. -/
def formulaAt (ty : Expr) (S : Expr) (as : List (Expr → Elab.TermElabM Expr)) : Elab.TermElabM Expr := do
  let rec go (ty : Expr) (as : List (Expr → Elab.TermElabM Expr)) : Nat → Elab.TermElabM Expr
    | 0 => throwError "too many letters"
    | n + 1 => do
      let .forallE _ d b bi := ty | return ty.getArg! 2
      let d ← instantiateMVars d
      if d.isAppOf ``PM.Sys then
        unless ← isDefEq (← inferType S) d do throwError "another system"
        return ← go (b.instantiate1 S) as n
      if bi.isInstImplicit then return ← go (b.instantiate1 (← synthInstance d)) as n
      if (← isProp d) || d.isConstOf ``PM.Arg || d.isConstOf ``PM.Ty || d.isForall && !d.hasFVar && !d.hasMVar then
        return ← go (b.instantiate1 (← mkFreshExprMVar d)) as n
      let a :: as := as | throwError "a letter too few"
      go (b.instantiate1 (← a d)) as n
  go ty as 60
open Term in
elab "theirs% " n:str S:term:max as:term:max* : term => do
  let f ← formulaAt (← theirs n.getString) (← elabTerm S none) (as.toList.map fun a d => elabTermEnsuringType a.raw d)
  synthesizeSyntheticMVarsNoPostponing; instantiateMVars f
/-- the whole statement of the other model, with ∀ for its letters -/
elab "whole_theirs% " n:str : term => do theirs n.getString
open Term in
elab "ours% " n:str S:term:max as:term:max* : term => do
  let f ← formulaAt (← getConstInfo (ours n.getString)).type (← elabTerm S none) (as.toList.map fun a d => elabTermEnsuringType a.raw d)
  synthesizeSyntheticMVarsNoPostponing; instantiateMVars f

/-! ## Premises -/
section
open PM
variable {V : Ty → Type} {S : Sys V} {a b : Ty}
/-- Two ways to say that φ, a function of a class or of a relation, is extensional. -/
theorem clsExtOfKind [Reducibility S] {φ : (V a → QF V) → QF V} (h : Kind.Ext S (Arg.el (.cls (.ind a))) φ) : ClsExt S φ := fun ψ χ =>
  qsyl (qiffMp (q20_15 ψ χ)) (h ψ χ)
theorem kindOfClsExt [Reducibility S] {φ : (V a → QF V) → QF V} (h : ClsExt S φ) :
    Kind.Ext S (Arg.el (.cls (.ind a))) φ := Kind.ext_cls h
theorem relExtOfKind [Reducibility S] {φ : (V a → V b → QF V) → QF V} (h : Kind.Ext S (Arg.el (.rel (.ind a) (.ind b))) φ) :
    RelExt S φ := fun ψ χ => qsyl (qiffMp (q21_15 ψ χ)) (h ψ χ)
theorem kindOfRelExt [Reducibility S] {φ : (V a → V b → QF V) → QF V} (h : RelExt S φ) :
    Kind.Ext S (Arg.el (.rel (.ind a) (.ind b))) φ := qrel21_18 φ h
end
/-- a proof of t by the theorem n, if its premises are found by f -/
def byLemma (n : Name) (t : Expr) (f : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := observing? do
  let c ← mkConstWithFreshMVarLevels n
  let (ms, bs, u) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq u t do throwError "no"
  for m in ms, b in bs do unless ← m.mvarId!.isAssigned do
    let d ← instantiateMVars (← inferType m)
    if b.isInstImplicit then m.mvarId!.assign (← synthInstance d)
    else let some p ← f d | throwError "no"
         m.mvarId!.assign p
  instantiateMVars (mkAppN c ms)
def among (xs : Array Expr) (t : Expr) : MetaM (Option Expr) := do
  for x in xs do if ← isProp (← inferType x) then if ← isDefEq (← inferType x) t then return some x
  return none
/-- A premise from the premises xs: one of them; that a term, a class of terms or a relation between terms is given, which
    is a theorem; that a function of terms is extensional, which is ✱13·12; or the other way to say that a function is
    extensional, and then `true`. -/
def premise (xs : Array Expr) (t : Expr) : MetaM (Option (Expr × Bool)) := do
  if let some x ← among xs t then return some (x, false)
  if t.isAppOf ``PM.QThm then
    for n in [``PM.Arg.given_ind, ``PM.Arg.given_cls, ``PM.Arg.given_rel] do
      if let some p ← byLemma n t fun _ => return none then return some (p, false)
  else if let some p ← byLemma ``PM.Kind.ext_ind t fun _ => return none then return some (p, false)
  else for n in [``clsExtOfKind, ``kindOfClsExt, ``relExtOfKind, ``kindOfRelExt] do
      if let some p ← byLemma n t (among xs) then return some (p, true)
  return none

/-! ## Links: a proof that two formulas are equivalent -/
/-- For S, the formula of theirs and that of ours, letters still open: a proof of `QThm S (iff theirs ours)`, and the
    letters and premises that it leaves open; or none, if the two are one formula. An error if there is no link. -/
abbrev Link := Expr → Expr → Expr → MetaM (Option (Expr × Array Expr))
def Link.same : Link := fun _ a b => do unless ← isDefEq a b do throwError "not one formula"
                                        return none
/-- the factors of a product, each with the proof that the product implies it -/
partial def factors (S A : Expr) : MetaM (Array (Expr × Expr)) := do
  let rec go (X p : Expr) : MetaM (Array (Expr × Expr)) := do
    if X.isAppOf ``PM.QF.and then
      let P := X.appFn!.appArg!; let Q := X.appArg!
      return (← go P (← mkAppM ``PM.qsyl #[p, ← mkAppOptM ``PM.QL.t3_26 #[none, S, P, Q]])) ++
        (← go Q (← mkAppM ``PM.qsyl #[p, ← mkAppOptM ``PM.QL.t3_27 #[none, S, P, Q]]))
    else return #[(X, p)]
  go A (← mkAppOptM ``PM.QL.t2_08 #[none, S, A])
/-- the product B from its factors, taken in order -/
partial def product (S B : Expr) (fs : Array (Expr × Expr)) : MetaM Expr := do
  let rec go (B : Expr) (i : Nat) : MetaM (Expr × Nat) := do
    if B.isAppOf ``PM.QF.and then
      let (p, i) ← go B.appFn!.appArg! i; let (q, i) ← go B.appArg! i
      return (← mkAppM ``PM.qcomp #[p, q], i)
    let p := fs[i]!.2
    return (← mkExpectedTypeHint p (← mkAppM ``PM.QThm #[S, ← mkAppM ``PM.QF.imp #[((← inferType p).getArg! 2).getArg! 1, B]]), i + 1)
  return (← go B 0).1
/-- a and b differ in the brackets of a product (✱4·32) -/
partial def brackets (S a b : Expr) : MetaM Expr := do
  if ← isDefEq a b then return ← mkAppOptM ``PM.QL.t4_2 #[none, S, a]
  let hd (e : Expr) : MetaM Expr := do
    let mut e := e.headBeta
    for _ in [0:6] do
      if e.isAppOf ``PM.QF.and || e.isAppOf ``PM.QF.iff || e.isAppOf ``PM.QF.ex then return e
      match ← unfoldDefinition? e with | some x => e := x.headBeta | none => return e
    return e
  let a ← hd a; let b ← hd b
  let two (n : Name) : MetaM Expr := do
    mkAppM n #[← brackets S a.appFn!.appArg! b.appFn!.appArg!, ← brackets S a.appArg! b.appArg!]
  if a.isAppOf ``PM.QF.and && b.isAppOf ``PM.QF.and then
    let fa ← factors S a; let fb ← factors S b
    if fa.size == fb.size then
      let mut ok := true
      for (X, _) in fa, (Y, _) in fb do unless ← isDefEq X Y do ok := false
      if ok then return ← mkAppM ``PM.qiffI #[← product S b (← factors S a), ← product S a (← factors S b)]
    return ← two ``PM.qandIffCongr
  if a.isAppOf ``PM.QF.iff && b.isAppOf ``PM.QF.iff then return ← two ``PM.qiffIffCongr
  if a.isAppOf ``PM.QF.ex && b.isAppOf ``PM.QF.ex then
    let F := a.appArg!; let G := b.appArg!
    let dom := (← whnfR (← inferType F)).bindingDomain!
    let h ← withLocalDeclD `x dom fun x => do mkLambdaFVars #[x] (← brackets S (mkApp F x).headBeta (mkApp G x).headBeta)
    return ← mkExpectedTypeHint (← mkAppM ``PM.q10_11_281 #[h]) (← mkAppM ``PM.QThm #[S, ← mkAppM ``PM.QF.iff #[a, b]])
  throwError "not one but for brackets"
def Link.brackets : Link := fun S a b => return some (← Second.brackets S a b, #[])
/-- the theorem `Second.iff_…` of ByHand.lean -/
def Link.theorem (n : String) : Link := fun S a b => do
  let c ← mkConstWithFreshMVarLevels (`Second ++ Name.mkSimple s!"iff_{n}")
  let (ms, _, t) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq t (← mkAppM ``PM.QThm #[S, ← mkAppM ``PM.QF.iff #[a, b]]) do throwError "the theorem is of other formulas"
  return some (mkAppN c ms, ms)

/-! ## Does one statement give another? -/
structure Found where
  proof : Expr
  missing : Array Bool := #[]   -- what the target does not supply: true for a premise, false for a letter
  other : Bool := false         -- a premise was found in its other form
/-- The statement tgt from the proof pf of src. `link` joins the formulas; `turned` if src is ours. -/
def derive (pf src tgt : Expr) (link : Link) (turned : Bool) : MetaM Found := forallTelescope tgt fun xs tb => do
  let (ms, _, sb) ← forallMetaTelescope src
  let S := tb.getArg! 1
  unless ← isDefEq (sb.getArg! 1) S do throwError "another system"
  let s := sb.getArg! 2; let t := tb.getArg! 2
  let l ← if turned then link S t s else link S s t
  let mut missing := #[]; let mut other := false; let mut used : Array Expr := #[]
  for m in ms ++ (l.map (·.2)).getD #[] do unless ← m.mvarId!.isAssigned do
    let d ← instantiateMVars (← inferType m)
    if (← isClass? d).isSome then m.mvarId!.assign (← synthInstance d)
    else if ← isProp d then
      match ← premise xs d with
      | some (p, o) => m.mvarId!.assign p; other := other || o
      | none => missing := missing.push true
    else -- a term that only shows that there is something of its type
      let mut found := false
      for x in xs do unless found do
        if !used.contains x && !tb.containsFVar x.fvarId! && !(← isProp (← inferType x)) then
          if ← isDefEq (← inferType x) d then m.mvarId!.assign x; used := used.push x; found := true
      unless found do missing := missing.push false
  let p := mkAppN pf ms
  let p ← match l with
    | none => mkExpectedTypeHint p tb
    | some (e, _) => do mkAppM ``PM.QThm.mp #[p, ← mkAppM (if turned then ``PM.qiffMpr else ``PM.qiffMp) #[← instantiateMVars e]]
  if missing.isEmpty then return { proof := ← mkLambdaFVars xs (← instantiateMVars p), other }
  return { proof := pf, missing, other }
end Second

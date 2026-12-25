import Lean
import PM.WithoutRed.Presupposed
import PM.Star73
/-!
  The propositions of ✱1 to ✱73 as the library has them, for predicative letters and individuals (docs/REDUCIBILITY_MAP_RELATIONS.md).

  A proposition of the library, `q71_16` say, is a theorem about every system S with ✱12·1 and ✱12·11, for symbols for classes and relations of any kinds. Here is what it says
  where each of its kinds is that of individuals, and each class or relation in it a letter for a predicative function. `pmForm% q71_16 S R` is the formula, for the letter R;
  `pmHolds% q71_16` says that it is a theorem of each system that is as the third reading of "predicative" asks, and `pmFails% q71_16` that there is no family of systems, bounded as
  `FirstOrderOnly .second` says (`IndividualsOnly .second` for `pmFailsIndividuals%`), in which it is a theorem for all letters. `pmGranted% q71_16 G` says that it follows from G in each such system, and `pmGrantedAlways%` that it does in every system. So the statement is not copied by hand. Lean's kernel checks the statement so found, as any other.
-/
namespace PM.WithoutRed.Letters
open Lean Meta Elab Term
def ind : Expr := mkApp (mkConst ``Arg.ind) (mkConst ``Ty.ind)
/-- the library's statement for V and S, with individuals for its kinds, and a letter for a predicative function for each class or relation -/
partial def statement (V S : Expr) (ty : Expr) (xs : Array Expr) : MetaM Expr := do
  let .forallE n d b _ := ty | mkForallFVars xs ty.headBeta
  if d.isAppOf ``PM.Reducibility then return ← withLocalDeclD `inst d fun i => do
    let t ← statement V S (b.instantiate1 i) xs
    if t.containsFVar i.fvarId! then throwError "the class occurs"
    return t
  if d.isConstOf ``Arg then return ← statement V S (b.instantiate1 ind) xs
  -- that a letter is given is a theorem of every system, and is left out
  if d.isAppOf ``QThm && d.appArg!.isAppOf ``QF.symGiven && !b.hasLooseBVars then return ← statement V S b xs
  if let (``Arg.Sym, #[_, k]) := d.getAppFnArgs then if !k.isAppOf ``Arg.ind then
    return ← withLocalDeclD n (mkApp V (mkApp (mkConst ``Arg.ty) k)) fun φ => statement V S (b.instantiate1 (mkApp3 (mkConst ``Arg.app) V k φ)) (xs.push φ)
  withLocalDeclD n d fun x => statement V S (b.instantiate1 x) (xs.push x)
def library (V S : Expr) (c : Name) : MetaM Expr := do statement V S (← instantiateForall (← getConstInfo c).type #[V, S]) #[]
def types : MetaM Expr := mkArrow (mkConst ``Ty) (mkSort 1)
/-- it is a theorem of each system that is as the third reading asks -/
elab "pmHolds% " c:ident : term => do
  let c ← realizeGlobalConstNoOverload c
  withLocalDecl `V .implicit (← types) fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S =>
    withLocalDeclD `hS (mkAppN (mkConst ``Presupposes) #[V, mkConst ``Apparent.presupposed, S]) fun hS => do mkForallFVars #[V, S, hS] (← library V S c)
/-- it is not a theorem, for all letters, of systems within the bounds of the second and the third reading -/
elab "pmFails% " c:ident : term => do
  let c ← realizeGlobalConstNoOverload c
  let Fam ← withLocalDeclD `V (← types) fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf Fam fun Sf => do
    let hS ← withLocalDeclD `V (← types) fun V => mkForallFVars #[V] (mkAppN (mkConst ``FirstOrderOnly) #[V, mkConst ``Reading.second, mkApp Sf V])
    withLocalDeclD `hS hS fun hS => do
      let all ← withLocalDeclD `V (← types) fun V => do mkForallFVars #[V] (← library V (mkApp Sf V) c)
      mkForallFVars #[Sf, hS] (mkNot all)
/-- it is not a theorem, for all letters, of systems in which a predicative function of individuals has individuals only for apparent variables; that is so on the second and on the third reading -/
elab "pmFailsIndividuals% " c:ident : term => do
  let c ← realizeGlobalConstNoOverload c
  let Fam ← withLocalDeclD `V (← types) fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf Fam fun Sf => do
    let hS ← withLocalDeclD `V (← types) fun V => mkForallFVars #[V] (mkAppN (mkConst ``IndividualsOnly) #[V, mkConst ``Reading.second, mkApp Sf V])
    withLocalDeclD `hS hS fun hS => do
      let all ← withLocalDeclD `V (← types) fun V => do mkForallFVars #[V] (← library V (mkApp Sf V) c)
      mkForallFVars #[Sf, hS] (mkNot all)
/-- it follows, in each system that is as the third reading asks, if what is named is granted -/
elab "pmGranted% " c:ident g:term:max : term => do
  let c ← realizeGlobalConstNoOverload c
  withLocalDecl `V .implicit (← types) fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S =>
    withLocalDeclD `hS (mkAppN (mkConst ``Presupposes) #[V, mkConst ``Apparent.presupposed, S]) fun hS => do
      let G ← elabTerm g (some (← withLocalDeclD `V (← types) fun V => mkForallFVars #[V] (mkApp (mkConst ``QF) V)))
      forallTelescope (← library V S c) fun xs p => do
        let (``QThm, #[_, _, p]) := p.getAppFnArgs | throwError "no theorem of a system"
        let g := (mkApp G V).headBeta
        mkForallFVars (#[V, S, hS] ++ xs) (mkApp3 (mkConst ``QThm) V S (mkApp3 (mkConst ``QF.imp) V g p))
/-- it follows in every system, if what is named is granted -/
elab "pmGrantedAlways% " c:ident g:term:max : term => do
  let c ← realizeGlobalConstNoOverload c
  withLocalDecl `V .implicit (← types) fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => do
    let G ← elabTerm g (some (← withLocalDeclD `V (← types) fun V => mkForallFVars #[V] (mkApp (mkConst ``QF) V)))
    forallTelescope (← library V S c) fun xs p => do
      let (``QThm, #[_, _, p]) := p.getAppFnArgs | throwError "no theorem of a system"
      let g := (mkApp G V).headBeta
      mkForallFVars (#[V, S] ++ xs) (mkApp3 (mkConst ``QThm) V S (mkApp3 (mkConst ``QF.imp) V g p))
/-- the formula, for the system S and the letters named -/
elab "pmForm% " c:ident S:term:max xs:term:max* : term => do
  let c ← realizeGlobalConstNoOverload c
  let S ← elabTerm S none
  synthesizeSyntheticMVarsNoPostponing
  let S ← instantiateMVars S
  let (``Sys, #[V]) := (← whnfR (← inferType S)).getAppFnArgs | throwError "no system"
  let mut ty ← library V S c
  for x in xs do
    -- a premise that a thing is given says nothing of the formula
    while ← (do if let .forallE _ d _ _ := ty then Meta.isProp d else return false) do ty := ty.bindingBody!
    let .forallE _ d b _ := ty | throwError "too many letters"
    let x ← elabTermEnsuringType x d
    synthesizeSyntheticMVarsNoPostponing
    ty := b.instantiate1 (← instantiateMVars x)
  while ← (do if let .forallE _ d _ _ := ty then Meta.isProp d else return false) do ty := ty.bindingBody!
  let (``QThm, #[_, _, p]) := ty.getAppFnArgs | throwError "letters are missing: {ty}"
  if p.hasLooseBVars then throwError "a premise occurs in the formula"
  return p
def written (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).headBeta
  if e.isAppOf ``QF.imp then return e
  return ((← unfoldDefinition? e).getD e).headBeta
/-- p, and q, of the formula p ⊃ q -/
elab "ifPart% " e:term:max : term => do
  let e ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  let (``QF.imp, #[_, p, _]) := (← written e).getAppFnArgs | throwError "no implication"
  return p
elab "thenPart% " e:term:max : term => do
  let e ← elabTerm e none
  synthesizeSyntheticMVarsNoPostponing
  let (``QF.imp, #[_, _, q]) := (← written e).getAppFnArgs | throwError "no implication"
  return q
end PM.WithoutRed.Letters

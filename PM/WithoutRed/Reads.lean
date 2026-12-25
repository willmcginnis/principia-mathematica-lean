import PM.WithoutRed.ByForms
/-!
  A proof written by hand for a proposition of PM: `reads% hS h`, where h says the same with the contextual definitions of both written out. And the abbreviations of a file written out for the program.
-/
namespace PM.WithoutRed
open QF
/-- the abbreviations of the present file, and of those of proofs by hand, written out -/
def openAbbrevs (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.instantiateMVars e
  Lean.Meta.transform e (pre := fun e => do
    let e' := e.headBeta
    if let .const n _ := e'.getAppFn then
      let env ← Lean.getEnv
      let here := match env.getModuleIdxFor? n with
        | none => true
        | some i => (`PM.WithoutRed.HoldsHand).toString.isPrefixOf (env.header.moduleNames[i.toNat]!).toString
      if here && (← Lean.isReducible n) then
        if let some e := ← Lean.Meta.unfoldDefinition? e' then return .visit e.headBeta
    return .continue e')
elab "open% " t:term : term <= ty => do Lean.Elab.Term.elabTermEnsuringType t (← openAbbrevs ty)
elab "opened% " t:term : term => do
  let e ← Lean.Elab.Term.elabTerm t none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Lean.instantiateMVars e
  Lean.Meta.mkExpectedTypeHint e (← openAbbrevs (← Lean.Meta.inferType e))
/-- `reads% hS h`, where h is a theorem that reads as the goal does once the contextual definitions of both are written out: the goal -/
elab "reads% " hS:term:max h:term:max : term <= ty => do
  let ty ← openAbbrevs ty
  let (``QThm, #[_, _, p]) := (← Lean.Meta.whnfR ty).getAppFnArgs | throwError "no theorem of a system: {ty}"
  let get (h : Lean.Syntax) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let h ← Lean.Elab.Term.elabTerm h none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars h
  let c ← SpareRed.formsCtx (← get hS)
  let h ← get h
  let (``QThm, #[_, _, p']) := (← Lean.Meta.whnfR (← openAbbrevs (← Lean.Meta.inferType h))).getAppFnArgs | throwError "no theorem of a system"
  let h ← Lean.Meta.mkExpectedTypeHint h (Lean.mkApp3 (Lean.mkConst ``QThm) c.V c.S p')
  Lean.withOptions (fun o => Lean.maxRecDepth.set o 100000) do
    let ((q, e, q', e'), _) ← ((do
      let (q1, e1) ← SpareRed.ByForms.norm p
      let (q, e2) ← SpareRed.ByForms.norm q1
      let e ← Lean.Meta.mkAppM ``qiffTrans #[e1, e2]
      let (q', e') ← SpareRed.ByForms.norm p'
      return (q, e, q', e') : SpareRed.ByForms.FM _).run c).run {}
    unless ← Lean.Meta.isDefEq q q' do throwError "reads otherwise:\n{q}\n{q'}"
    let mp (a b x y : Lean.Expr) := Lean.mkAppN (Lean.mkConst ``QThm.mp) #[c.V, c.S, a, b, x, y]
    return mp q p (mp p' q h (← Lean.Meta.mkAppM ``qiffMp #[e'])) (← Lean.Meta.mkAppM ``qiffMpr #[e])
theorem chain2 {V : Ty → Type} {S : Sys V} {a b c : QF V} (h : QThm S (imp a b)) (k : QThm S (imp b c)) : QThm S (imp a c) := QThm.mp k (QThm.mp h (QL.t2_06 a b c))
end PM.WithoutRed

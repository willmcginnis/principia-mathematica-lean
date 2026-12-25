import PM.WithoutRed.TwoSteps.Command
import PM.WithoutRed.OneStep.Written
namespace PM
namespace WithoutRed
/-- `LU` of PM/WithoutRed/OneStep/Statement.lean, for a family of letters -/
@[reducible] def LUr (V : Ty → Type) : QF V := LU
namespace Sem
theorem descE {M : PStruct} (g : Good M) {k : PM.Arg} {Φ G : PM.Arg.Sym M.den k → QF M.den} (h : M.holds (QF.symDesc Φ G)) : M.holds (QF.symE Φ) :=
  (e_iff g Φ).mpr (have ⟨θ, a, _⟩ := (desc_iff g Φ G).mp h; ⟨θ, a⟩)
end Sem
end WithoutRed
end PM
/-! The command `yields c A by t`: the implication from the library's proposition c, for all predicative letters and for individuals, to A. -/
namespace SymbolReader
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
/-- `premises → goal`, a derivation: the premises are propositions of the library for all letters, or formulas read as they stand; t proves the semantic form `sem` of the goal A, or `holds A` -/
def link (M g : Expr) : List Char → Expr → Expr → MetaM (Expr × Expr)
  | [], p, h => return (p, h)
  | 'd' :: cs, p, h => do
    let (``QF.symDesc, #[V, k, f, _]) := p.getAppFnArgs | throwError "no description"
    link M g cs (mkApp3 (mkConst ``QF.symE) V k f) (← mkAppM ``PM.WithoutRed.Sem.descE #[g, h])
  | c :: cs, p, h => do
    let (``QF.and, #[_, a, b]) := p.getAppFnArgs | throwError "no conjunction"
    let e ← mkAppM ``Iff.mp #[← mkAppOptM ``Read.and #[M, a, b], h]
    if c == 'l' then link M g cs a (← mkAppM ``And.left #[e]) else link M g cs b (← mkAppM ``And.right #[e])
/-- `path` picks out a link of the first proposition, if that is a conjunction: `lr` is the right part of the left part, and `d` says of a description only that there is what it describes -/
def yieldsProof (path : String) (cs : Array Name) (more : Array Name) (A : Name) (sem : Option Name) (t : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS => do
  let all (c : Name) (V : Expr) : TermElabM Expr := propositionT c V fun xs p => do bindAll V xs p
  let prem (V : Expr) : TermElabM Expr := do
    let ps := (← cs.mapM fun c => all c V) ++ more.map fun n => mkApp (mkConst n) V
    let mut r := ps.back!
    for a in ps.pop.reverse do r := mkApp3 (mkConst ``QF.and) V a r
    return r
  let goal (V : Expr) := mkApp (mkConst A) V
  let p' := mkApp3 (mkConst ``QF.imp) V (← prem V) (goal V)
  let pf ← FromModels.deriveAt V S hS p' fun M g => do
    let V' := mkApp (mkConst ``PStruct.den) M
    let H ← prem V'
    let hol (x : Expr) := mkApp2 (mkConst ``PStruct.holds) M x
    let rd (x : Expr) : TermElabM Rd := do return (← ((readAll x).run { M, g }).run {}).1
    let f ← withLocalDeclD `h0 (hol H) fun h0 => do
      let mut hs : Array (Expr × Expr) := #[]
      let mut h := h0; let mut rest := H
      for k in [0:cs.size + more.size] do
        let last := k + 1 == cs.size + more.size
        let (hk, hr, qr) ← if last then pure (h, h, rest) else do
          let (``QF.and, #[_, a, b]) := rest.getAppFnArgs | throwError "and"
          let e ← mkAppM ``Iff.mp #[← mkAppOptM ``Read.and #[M, a, b], h]
          pure (← mkAppM ``And.left #[e], ← mkAppM ``And.right #[e], b)
        if hk' : k < cs.size then
          let c := cs[k]
          let pf ← propositionT c V' fun xs p => do
            let (p, h) ← link M g (if k == 0 then path.toList else []) p (← mkExpectedTypeHint (mkAppN hk xs) (hol p))
            let r ← rd p
            mkLambdaFVars xs (← mkAppM ``Iff.mp #[r.pf, h])
          let ty ← propositionT c V' fun xs p => do
            let p ← linkP (if k == 0 then path.toList else []) p
            mkForallFVars xs (← rd p).P
          hs := hs.push (ty, pf)
        else
          let m := mkApp (mkConst more[k - cs.size]!) V'
          let r ← rd m
          hs := hs.push (r.P, ← mkAppM ``Iff.mp #[r.pf, hk])
        h := hr; rest := qr
      let G := goal V'
      let (gP, back) ← match sem with
        | some s => do let r ← rd G; let sP := mkApp (mkConst s) M; pure (sP, fun (x : Expr) => do mkAppM ``Iff.mpr #[r.pf, ← mkExpectedTypeHint x r.P])
        | none => pure (hol G, fun (x : Expr) => pure x)
      let rec go (k : Nat) (vs : Array Expr) : TermElabM Expr := do
        if hk : k < hs.size then withLocalDeclD (Name.mkSimple s!"h{k + 1}") hs[k].1 fun v => go (k + 1) (vs.push v)
        else mkLambdaFVars vs (← byTactics gP t)
      let b ← go 0 #[]
      mkLambdaFVars #[h0] (← back (mkAppN b (hs.map (·.2))))
    mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, H, goal V'], f]
  return (← thm S p', pf)
end SymbolReader
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed SymbolReader
/-- `yields n : c … | P … ⊢ A at s by t` -/
elab "yields " n:ident " : " path:(str)? cs:(ident)* " | " ps:(ident)* " ⊢ " a:ident " at " s:ident " by " t:tacticSeq : command => do
  let cs ← cs.mapM fun c => liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let ps ← ps.mapM fun c => liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let s ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
  let s := if s == a then none else some s
  big do record (`PM.WithoutRed ++ n.getId) (← yieldsProof ((path.map (·.getString)).getD "") cs ps a s t) s!"From the propositions named, for all letters, to {a}."
end FoSearch
namespace FoSearch
open Lean Meta Elab Tactic
/-- take apart every conjunction among what is at hand -/
partial def splitAll (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).consumeMData.isAppOfArity ``And 2 then
      let gs ← g.cases d.fvarId
      let some s := gs[0]? | return g
      return ← splitAll s.mvarId
  return g
elab "show_h1" : tactic => do 
  let g ← getMainGoal
  g.withContext do
  let some d := (← getLCtx).findFromUserName? `h1 | throwError "none"
  throwError "H1 {← instantiateMVars d.type}"
elab "split_all" : tactic => do replaceMainGoal [← splitAll (← getMainGoal)]
end FoSearch
open PM PM.WithoutRed PM.WithoutRed.Sem
/-! ✱41·11, for all λ, gives the sums of classes of relations: if some member of λ holds of something, ✱41·11 says that ṡ‘λ does, and then it is given; if none
  does, the empty relation gives it. -/
yields sums_of_41_11 : q41_11 | ⊢ HU at sumU by (
  intro lam
  by_cases k : ∃ u v c, Sem.In kL lam c ∧ Sem.Ho kI kI c u v
  · obtain ⟨u, v, k⟩ := k
    exact ((h1 lam u v).2 k).1
  · obtain ⟨n, hn⟩ := rel% fun _ _ => False
    exact ⟨n, fun u v => ⟨fun m => ((hn u v).1 m).elim, fun m => (k ⟨u, v, m⟩).elim⟩⟩)
/-! ✱42·21, for the P that has V to W if V = W and V ∈ λ, says that ṡ‘C‘P is given, and that is ṡ‘λ. -/
yields sums_of_42_21 : "lrd" q42_21 | ⊢ HB at sumB by (
  intro lam
  obtain ⟨P, hP⟩ := relRelM% fun N W => Sem.In kM lam N ∧ ∀ u v : (PM.WithoutRed.ofLetters V ap1 ap2).den (Ty.pred2 .ind .ind), Sem.Ho kL kL N u v ↔ Sem.Ho kL kL W u v
  have h := h1 P
  clear h1 h0
  split_all
  have hz : ∃ z : (PM.WithoutRed.ofLetters V ap1 ap2).den (Ty.pred2 (Ty.pred2 .ind .ind) (Ty.pred2 .ind .ind)), ∀ u v, Sem.Ho kL kL z u v ↔
    ∃ x, (∃ y, Sem.Ho kM kM P x y ∨ Sem.Ho kM kM P y x) ∧ Sem.Ho kL kL x u v := by assumption
  obtain ⟨z, hz⟩ := hz
  exact ⟨z, fun u v => (hz u v).trans ⟨fun ⟨x, ⟨y, k⟩, l⟩ => k.elim (fun k => ⟨x, ((hP x y).1 k).1, l⟩) (fun k => ⟨y, ((hP y x).1 k).1, (((hP y x).1 k).2 u v).2 l⟩),
    fun ⟨c, k, l⟩ => ⟨c, ⟨c, Or.inl ((hP c c).2 ⟨k, fun _ _ => Iff.rfl⟩)⟩, l⟩⟩⟩)
/-! ✱62·44 for the relation of x to α that `P!(x, S) . x ∈ α` is, S being assigned, says at α = V that P!(·, S) is a class. So with the sums `LU` follows. -/
yields lu_of_62_44 : q62_44 | HU ⊢ LUr at LUr by (
  obtain ⟨u, hu⟩ := class% fun _ => True
  have one (R : (PM.WithoutRed.ofLetters V ap1 ap2).den (Ty.pred2 .ind (Ty.pred1 .ind))) (P : (PM.WithoutRed.ofLetters V ap1 ap2).den .ind → Prop)
      (hR : ∀ x α, Sem.Ho kI kC R x α ↔ (P x ∧ x ∈ᵢ α)) (x y) (e : x ≈ᵢ y) : P x ↔ P y := by
    obtain ⟨⟨z, hz⟩, _⟩ := (h1 R).1 (fun x α m => ((hR x α).1 m).2) u
    have hz' (v) : v ∈ᵢ z ↔ P v := (hz v).trans ((hR v u).trans ⟨fun k => k.1, fun k => ⟨k, (hu v).2 trivial⟩⟩)
    exact (hz' x).symm.trans ((in_congr (k := .ind .ind) ‹Good _› z e).trans (hz' y))
  intro P Q
  obtain ⟨r, hr⟩ := product_raw ‹Good _› h2 P Q
    (fun S => have ⟨R, hR⟩ := indCls% fun x α => (PM.WithoutRed.ofLetters V ap1 ap2).ap2 P x S ∧ x ∈ᵢ α; one R _ hR)
    (fun S => have ⟨R, hR⟩ := indCls% fun x α => (PM.WithoutRed.ofLetters V ap1 ap2).ap2 Q S x ∧ x ∈ᵢ α; one R _ hR)
  exact Read.ex.mpr ⟨r, fun x y => Read.iff.mpr ((Read.ex.trans (exists_congr fun S => Read.and.trans (and_congr Read.app2 Read.app2))).trans ((hr x y).symm.trans Read.app2.symm))⟩)

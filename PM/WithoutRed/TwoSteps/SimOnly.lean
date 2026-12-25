import PM.WithoutRed.TwoSteps.Match
import PM.WithoutRed.Principles
/-!
  ✱73·34·5·501 where "sm" is given between classes of individuals (`SimF`), whether identity between individuals is given or not.
-/
namespace PM.WithoutRed.Sem
open QF
variable {M : PStruct}
theorem simF_iff : M.holds (SimF M.den) ↔ simR M :=
  have one {a b c d : M.den .ind} {x : M.den (Rl .ind)} {u v : M.den .ind} : M.holds (QF.imp (QF.and (.app2 x a b) (.app2 x c d)) (ident u v)) ↔ ((M.ap2 x a b ∧ M.ap2 x c d) → Idr u v) :=
    Read.imp.trans (imp_congr (Read.and.trans (and_congr Read.app2 Read.app2)) (forall_congr' fun _ => Read.imp.trans (imp_congr Read.app1 Read.app1)))
  Read.ex.trans (exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => Read.iff.trans (iff_congr (Read.ex.trans (exists_congr fun _ =>
    Read.and.trans (and_congr (Read.and.trans (and_congr (Read.and.trans (and_congr (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => one) (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => one)))
      (forall_congr' fun _ => Read.iff.trans (iff_congr Read.app1 (Read.ex.trans (exists_congr fun _ => Read.app2))))))
      (forall_congr' fun _ => Read.iff.trans (iff_congr Read.app1 (Read.ex.trans (exists_congr fun _ => Read.app2))))))) Read.app2))
end PM.WithoutRed.Sem
open PM PM.WithoutRed PM.WithoutRed.Sem
namespace SymbolReader
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
/-- `withProof` of Principles.lean, but that what is given without a premiss is put away first, as in Command.lean -/
def withProofG (H Hiff c : Name) (t1 t2 : Tacs) (op : Nat := 0) : TermElabM (Expr × Expr) := withSystem fun V S hS =>
  propositionAT op c V fun xs p => do
    let p' := mkApp3 (mkConst ``QF.imp) V (mkApp (mkConst H) V) p
    let pf ← FromModels.deriveAt V S hS p' fun M g => do
      let q ← propositionA op c (mkApp (mkConst ``PStruct.den) M) fun ys p => return p.replaceFVars ys xs
      let H' := mkApp (mkConst H) (mkApp (mkConst ``PStruct.den) M)
      let holds (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
      let f ← withLocalDeclD `h0 (holds H') fun h0 => do
        let e ← mkAppOptM Hiff #[M]
        let b ← withLocalDeclD `s (← inferType e).appArg! fun s => do
          mkLambdaFVars #[s] (← byCase M g (holds q) (fun a => solveS M g (mkConst ``True) none a q t1) (fun a => solveS M g (mkConst ``True) none a q t2))
        mkLambdaFVars #[h0] (mkApp b (← mkAppM ``Iff.mp #[e, h0]))
      mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, H', q], f]
    return (← mkForallFVars xs (← thm S p'), ← mkLambdaFVars xs pf)
end SymbolReader
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed SymbolReader
/-- `sim_only c by t by t'`: the proposition c from `SimF`, `s` in a structure; t where identity is given, t' where it is not; name `sim_only_c` -/
elab "sim_only " c:ident " by " t:tacticSeq " by " t':tacticSeq : command => do
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  big do record (Name.mkStr `PM.WithoutRed s!"sim_only_{number k}") (← withProofG ``PM.WithoutRed.SimF ``PM.WithoutRed.Sem.simF_iff k t t') s!"{star k} follows if \"sm\" is given."
/-- `given_by_sim c by t by t'`: the same for the formula c, a definition; name `c_of_sim` -/
elab "given_by_sim " c:ident " by " t:tacticSeq " by " t':tacticSeq : command => do
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  big do record (k.appendAfter "_of_sim") (← withProofG ``PM.WithoutRed.SimF ``PM.WithoutRed.Sem.simF_iff k t t' 5) "It holds if \"sm\" is given."
/-- `given_by_identity c by t by t'`: the formula c from `Identity`; name `c_of_identity` -/
elab "given_by_identity " c:ident " by " t:tacticSeq " by " t':tacticSeq : command => do
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  big do record (k.appendAfter "_of_identity") (← withProofG ``PM.WithoutRed.Identity ``PM.WithoutRed.Sem.identity_iff k t t' 5) "It holds if identity between individuals is given."
end FoSearch

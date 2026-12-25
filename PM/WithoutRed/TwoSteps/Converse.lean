import PM.WithoutRed.TwoSteps.Strength
/-!
  `ColsF`: for a letter R between individuals and classes, and a class α, `û(u R α)` is given; our proof of ✱62·44 uses it. On either page `LU` gives it (`cols_of_lu`), and with `HU` it gives `LU`
  (`lu_of_cols`, ToStar81.lean).

  For put F!(x, α) . ≡ . (∃χ) . χ!t ≡ₜ α!t . R!(x, χ): the argument α brings the apparent class. Then hold α constant, and put P!(x, T) . ≡ . F!(x, α), with T an idle relation, and Q!(T, y) always
  true. The product of P and Q holds of x and x just if xRα, with R applied by ✱20·01.
-/
namespace FoSearch
open Lean
elab "rawRelInd% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) kL ind0) t
elab "rawIndCls% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) ind0 kC) t
elab "rawIndRel% " t:term : term => rawTerm (mkApp2 (mkConst ``PM.Arg.rel) ind0 kL) t
end FoSearch
namespace PM
namespace WithoutRed
open QF
@[reducible] def ColsF (V : Ty → Type) : QF V := .all fun R : V (Ty.pred2 .ind (Ty.pred1 .ind)) => .all fun α : V (Ty.pred1 .ind) => QF.ex fun z : V (Ty.pred1 .ind) =>
  .all fun u => iff (.app1 z u) (QF.ex fun χ : V (Ty.pred1 .ind) => QF.and (.all fun t => iff (.app1 χ t) (.app1 α t)) (.app2 R u χ))
namespace Sem
@[reducible] def cols (M : PStruct) : Prop := ∀ (R : M.den (Ty.pred2 .ind (Ty.pred1 .ind))) (α : M.den (Ty.pred1 .ind)), ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind,
  M.ap1 z u ↔ ∃ χ : M.den (Ty.pred1 .ind), (∀ t : M.den .ind, M.ap1 χ t ↔ M.ap1 α t) ∧ M.ap2 R u χ
theorem cols_first {M : PStruct} (g : Good M) (hL : ∀ (P : M.den (Ty.pred2 .ind (Rl .ind))) (Q : M.den (Ty.pred2 (Rl .ind) .ind)), ∃ r : M.den (Rl .ind), ∀ x y : M.den .ind, (∃ S, M.ap2 P x S ∧ M.ap2 Q S y) ↔ M.ap2 r x y) :
    cols M := by
  intro R α
  obtain ⟨F, hF⟩ : ∃ F : M.den (Ty.pred2 .ind (Ty.pred1 .ind)), ∀ (x : M.den .ind) (β : M.den (Ty.pred1 .ind)), M.ap2 F x β ↔ ∃ χ : M.den (Ty.pred1 .ind), (∀ t : M.den .ind, M.ap1 χ t ↔ M.ap1 β t) ∧ M.ap2 R x χ :=
    rawIndCls% fun x β => ∃ χ : M.den (Ty.pred1 .ind), (∀ t : M.den .ind, M.ap1 χ t ↔ M.ap1 β t) ∧ M.ap2 R x χ
  obtain ⟨P, hP⟩ : ∃ P : M.den (Ty.pred2 .ind (Rl .ind)), ∀ x T, M.ap2 P x T ↔ M.ap2 F x α := rawIndRel% fun x T => M.ap2 F x α
  obtain ⟨Q, hQ⟩ : ∃ Q : M.den (Ty.pred2 (Rl .ind) .ind), ∀ T y, M.ap2 Q T y ↔ ¬ False := rawRelInd% fun T y => ¬ False
  obtain ⟨T, _⟩ := rel% fun _ _ => False
  obtain ⟨r, hr⟩ := hL P Q
  obtain ⟨z, hz⟩ := class% fun u => r⟪u, u⟫
  exact ⟨z, fun u => (hz u).trans ((hr u u).symm.trans ⟨fun ⟨S, a, _⟩ => (hF u α).mp ((hP u S).mp a), fun h => ⟨T, (hP u T).mpr ((hF u α).mpr h), (hQ T u).mpr id⟩⟩)⟩
end Sem
end WithoutRed
end PM
open PM PM.WithoutRed PM.WithoutRed.Sem
yields cols_of_lu : | LUr ⊢ ColsF at cols by (exact cols_first ‹Good _› h1)
namespace SymbolReader
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
/-- `bothProof` of Command.lean with another formula B, that comes to semB, in place of `HB` -/
def columnsProof (B semB : Name) (c : Name) (t : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS =>
  propositionT c V fun xs p => do
    let prem (V : Expr) := let u := mkApp (mkConst ``PM.WithoutRed.HU) V; if true then mkApp3 (mkConst ``QF.and) V u (mkApp (mkConst B) V) else u
    let p' := mkApp3 (mkConst ``QF.imp) V (prem V) p
    let pf ← FromModels.deriveAt V S hS p' fun M g => do
      let q ← propositionOf c (mkApp (mkConst ``PStruct.den) M) fun ys p => return p.replaceFVars ys xs
      let V' := mkApp (mkConst ``PStruct.den) M
      let hol (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
      let f ← withLocalDeclD `h (hol (prem V')) fun h => do
        let u := mkApp (mkConst ``PM.WithoutRed.HU) V'; let b := mkApp (mkConst B) V'
        let (h1, h2?) ← if true then do
            let a ← mkAppM ``Iff.mp #[← mkAppOptM ``Read.and #[M, u, b], h]
            pure (← mkAppM ``And.left #[a], some (← mkAppM ``And.right #[a]))
          else pure (h, none)
        let read (q h ty : Expr) : TermElabM Expr := do let r ← readIn M g (.no (mkConst ``True)) q; mkExpectedTypeHint (← mkAppM ``Iff.mp #[r.pf, h]) ty
        let tU := mkApp (mkConst ``Sem.sumU) M; let tB := mkApp (mkConst semB) M
        let pU ← read u h1 tU
        let body (hU : Expr) (extra : Array Expr) : TermElabM Expr := do
          let idt ← mkAppM ``Sem.idt_of_sums #[g, hU]
          withLocalDeclD `i (mkApp2 (mkConst ``PStruct.den) M (mkApp2 (mkConst ``Ty.pred2) letterI letterI)) fun i => do
            withLocalDeclD `hi (← hiType M i) fun hi => do
              let b ← mkLambdaFVars #[i, hi] (← solveS M g hU none (.yes i hi) q t)
              mkLambdaFVars extra (← exElim M (hol q) idt b)
        let inner ← withLocalDeclD `hU tU fun hU => do
          match h2? with
          | none => return mkApp (← body hU #[hU]) pU
          | some h2 => withLocalDeclD `hB tB fun hB => do return mkApp2 (← body hU #[hU, hB]) pU (← read b h2 tB)
        mkLambdaFVars #[h] inner
      mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, prem V', q], f]
    return (← mkForallFVars xs (← thm S p'), ← mkLambdaFVars xs pf)
end SymbolReader
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed SymbolReader
/-- `by_columns c by t`: the proposition c from `HU` and `ColsF`; name `cols_c` -/
elab "by_columns " c:ident t:(byProof)? : command => do
  let d ← match t with | some s => pure (⟨s.raw[1]⟩ : TSyntax ``Lean.Parser.Tactic.tacticSeq) | none => `(tacticSeq| fos)
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  big do record (Name.mkStr `PM.WithoutRed s!"cols_{number k}") (← columnsProof ``PM.WithoutRed.ColsF ``PM.WithoutRed.Sem.cols k d)
end FoSearch
by_columns q62_44 by (exact ⟨fun H x => ⟨have ⟨z, hz⟩ := hB R x; ⟨z, fun u => (hz u).trans
    ⟨fun ⟨χ, a, b⟩ => ⟨χ, fun t => (a t).symm, b⟩, fun ⟨χ, a, b⟩ => ⟨χ, fun t => (a t).symm, b⟩⟩⟩, fun y h => H y x h⟩, fun H x a => (H a).2 x⟩)
namespace PM
namespace WithoutRed
open QF
open PM.Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
/-- ✱62·44 follows from `LU`, -/
theorem lu_gives_62_44 (hS : Presupposes .presupposed S) (hU : QThm S LU) : ∀ R : V (PM.Arg.rel (.ind .ind) (.cls (.ind .ind))).ty, QThm S (iff ((PM.Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R) ⪽ₖ ϵₖ)
      (symAll fun α => symDesc ((PM.Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R)⃗ₖ ʻₖ α) fun β => β ⊂ₖ α)) :=
  fun R => QThm.mp (qandI (QThm.mp (QThm.mp hU (sumAt_of_lAt hS _)) (hu_of_raw hS)) (QThm.mp hU (cols_of_lu hS))) (cols_62_44 hS R)
/-- and so the 294 propositions of ✱30 to ✱56 and ✱62·44 are theorems if and only if `LU` and `LBh` are: the relative product through relations is given,
    for individuals, and for relations between individuals applied by ✱20·01 and ✱21·01. -/
theorem strength_products (hS : Presupposes .presupposed S) : (The294 S ∧ ∀ R : V (PM.Arg.rel (.ind .ind) (.cls (.ind .ind))).ty, QThm S (iff ((PM.Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R) ⪽ₖ ϵₖ)
      (symAll fun α => symDesc ((PM.Arg.app (.rel (.ind .ind) (.cls (.ind .ind))) R)⃗ₖ ʻₖ α) fun β => β ⊂ₖ α))) ↔ (QThm S LU ∧ QThm S (LBh V)) :=
  ⟨fun h => strength_with_62_44 hS h.1 h.2, fun h => ⟨(strength hS).mpr ⟨QThm.mp (QThm.mp h.1 (sumAt_of_lAt hS _)) (hu_of_raw hS), QThm.mp h.2 (hb_of_lbh hS)⟩, lu_gives_62_44 hS h.1⟩⟩
end WithoutRed
end PM

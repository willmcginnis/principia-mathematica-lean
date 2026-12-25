import PM.WithoutRed.Shuffle
import PM.WithoutRed.FoProofs
/-!
  What `SumsNotGiven` (PM/WithoutRed/Shuffle.lean) comes to in a structure, in the notation of PM/WithoutRed/ModelKinds.lean; and the command `sums c by t`: `sums_c`, that c, if it holds for all letters,
  excludes `SumsNotGiven`; and `fails_c`, that no system within the bounds of the third reading proves c, not even from the premiss that
  identity between individuals is predicative. In the proof t there are at hand `i` and `hi`, that identity between individuals is predicative;
  `h`, what c comes to, for all letters; and `more`, the four statements on sums and products.
-/
namespace PM
namespace WithoutRed
open QF
namespace Sem
variable {M : PStruct}
/-- a class of classes that does not tell apart classes with the same members, as a class -/
theorem of_ext1 {κ : M.den (Ty.pred1 (Ty.pred1 .ind))} (h : ∀ θ χ : M.den (Ty.pred1 .ind), M.ap1 κ θ → (∀ u, M.ap1 θ u ↔ M.ap1 χ u) → M.ap1 κ χ) (θ : M.den (Ty.pred1 .ind)) :
    In (.cls (.ind .ind)) κ θ ↔ M.ap1 κ θ :=
  in_of_table (.cls (.ind .ind)) (P := fun θ => M.ap1 κ θ) (fun _ => Iff.rfl) (fun θ χ s => ⟨fun k => h θ χ k s, fun k => h χ θ k fun u => (s u).symm⟩) θ
theorem of_ext2 {κ : M.den (Ty.pred1 (Ty.pred2 .ind .ind))} (h : ∀ θ χ : M.den (Ty.pred2 .ind .ind), M.ap1 κ θ → (∀ u v, M.ap2 θ u v ↔ M.ap2 χ u v) → M.ap1 κ χ) (θ : M.den (Ty.pred2 .ind .ind)) :
    In (.rel (.ind .ind) (.ind .ind)) κ θ ↔ M.ap1 κ θ :=
  in_of_table (.rel (.ind .ind) (.ind .ind)) (P := fun θ => M.ap1 κ θ) (fun _ => Iff.rfl) (fun θ χ s => ⟨fun k => h θ χ k s, fun k => h χ θ k fun u v => (s u v).symm⟩) θ
theorem spread (h : M.holds (SumsNotGiven M.den)) : Idt M ∧
    (∃ κ : M.den (Ty.pred1 (Ty.pred1 .ind)), (∀ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c → ∃ x : M.den .ind, ∀ u : M.den .ind, u ε c ↔ u ≈ x) ∧ ∀ z : M.den (Ty.pred1 .ind), ¬ ∀ u : M.den .ind, u ε z ↔ ∃ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c ∧ u ε c) ∧
    (∃ κ : M.den (Ty.pred1 (Ty.pred1 .ind)), ∀ z : M.den (Ty.pred1 .ind), ¬ ∀ u : M.den .ind, u ε z ↔ ∀ c : M.den (Ty.pred1 .ind), In (.cls (.ind .ind)) κ c → u ε c) ∧
    (∃ κ : M.den (Ty.pred1 (Ty.pred2 .ind .ind)), (∀ c : M.den (Ty.pred2 .ind .ind), In (.rel (.ind .ind) (.ind .ind)) κ c → ∃ x y : M.den .ind, ∀ u v : M.den .ind, c⟪u, v⟫ ↔ u ≈ x ∧ v ≈ y) ∧ ∀ z : M.den (Ty.pred2 .ind .ind), ¬ ∀ u v : M.den .ind, z⟪u, v⟫ ↔ ∃ c : M.den (Ty.pred2 .ind .ind), In (.rel (.ind .ind) (.ind .ind)) κ c ∧ c⟪u, v⟫) ∧
    ∃ κ : M.den (Ty.pred1 (Ty.pred2 .ind .ind)), ∀ z : M.den (Ty.pred2 .ind .ind), ¬ ∀ u v : M.den .ind, z⟪u, v⟫ ↔ ∀ c : M.den (Ty.pred2 .ind .ind), In (.rel (.ind .ind) (.ind .ind)) κ c → c⟪u, v⟫ := by
  have ⟨h0, h⟩ := Read.and.mp h
  have ⟨h1, h⟩ := Read.and.mp h
  have ⟨h2, h⟩ := Read.and.mp h
  have ⟨h3, h4⟩ := Read.and.mp h
  have a1 {a : Ty} {k : Nat} {f g : M.den (.fn1 a k)} {x : M.den a} : (M.holds (iff (.app1 f x) (.app1 g x))) ↔ (M.ap1 f x ↔ M.ap1 g x) := Read.iff.trans (iff_congr Read.app1 Read.app1)
  have a2 {f g : M.den (Ty.pred2 .ind .ind)} {x y : M.den .ind} : (M.holds (iff (.app2 f x y) (.app2 g x y))) ↔ (M.ap2 f x y ↔ M.ap2 g x y) := Read.iff.trans (iff_congr Read.app2 Read.app2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, h⟩ := Read.ex.mp h0
    exact ⟨i, fun x y => Read.app2.symm.trans (Read.iff.mp (h x y))⟩
  · obtain ⟨κ, h⟩ := Read.ex.mp h1
    have ⟨e, h⟩ := Read.and.mp h
    have ⟨m, n⟩ := Read.and.mp h
    have e := of_ext1 fun θ χ a b => Read.app1.mp (Read.imp.mp (Read.imp.mp (e θ χ) (Read.app1.mpr a)) fun u => a1.mpr (b u))
    refine ⟨κ, fun c hc => ?_, fun z hz => n z fun u => Read.iff.mpr ((Read.app1.trans (hz u)).trans (Iff.trans (exists_congr fun c => ?_) Read.ex.symm))⟩
    · obtain ⟨x, k⟩ := Read.ex.mp (Read.imp.mp (m c) (Read.app1.mpr ((e c).mp hc)))
      exact ⟨x, fun u => Read.app1.symm.trans (Read.iff.mp (k u))⟩
    · exact (and_congr ((e c).trans Read.app1.symm) Read.app1.symm).trans Read.and.symm
  · obtain ⟨κ, h⟩ := Read.ex.mp h2
    have ⟨e, n⟩ := Read.and.mp h
    have e := of_ext1 fun θ χ a b => Read.app1.mp (Read.imp.mp (Read.imp.mp (e θ χ) (Read.app1.mpr a)) fun u => a1.mpr (b u))
    exact ⟨κ, fun z hz => n z fun u => Read.iff.mpr ((Read.app1.trans (hz u)).trans (forall_congr' fun c => (imp_congr ((e c).trans Read.app1.symm) Read.app1.symm).trans Read.imp.symm))⟩
  · obtain ⟨κ, h⟩ := Read.ex.mp h3
    have ⟨e, h⟩ := Read.and.mp h
    have ⟨m, n⟩ := Read.and.mp h
    have e := of_ext2 fun θ χ a b => Read.app1.mp (Read.imp.mp (Read.imp.mp (e θ χ) (Read.app1.mpr a)) fun u v => a2.mpr (b u v))
    refine ⟨κ, fun c hc => ?_, fun z hz => n z fun u v => Read.iff.mpr ((Read.app2.trans (hz u v)).trans (Iff.trans (exists_congr fun c => ?_) Read.ex.symm))⟩
    · obtain ⟨x, k⟩ := Read.ex.mp (Read.imp.mp (m c) (Read.app1.mpr ((e c).mp hc)))
      obtain ⟨y, k⟩ := Read.ex.mp k
      exact ⟨x, y, fun u v => Read.app2.symm.trans ((Read.iff.mp (k u v)).trans Read.and)⟩
    · exact (and_congr ((e c).trans Read.app1.symm) Read.app2.symm).trans Read.and.symm
  · obtain ⟨κ, h⟩ := Read.ex.mp h4
    have ⟨e, n⟩ := Read.and.mp h
    have e := of_ext2 fun θ χ a b => Read.app1.mp (Read.imp.mp (Read.imp.mp (e θ χ) (Read.app1.mpr a)) fun u v => a2.mpr (b u v))
    exact ⟨κ, fun z hz => n z fun u v => Read.iff.mpr ((Read.app2.trans (hz u v)).trans (forall_congr' fun c => (imp_congr ((e c).trans Read.app1.symm) Read.app2.symm).trans Read.imp.symm))⟩
end Sem
end WithoutRed
end PM
namespace SymbolReader
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
/-- the implication from the proposition for all letters to the negation of `SumsNotGiven` -/
def sumsProof (c : Name) (t : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS => do
  let all (V : Expr) : TermElabM Expr := propositionT c V fun xs p => do bindAll V xs p
  let sp (V : Expr) := mkApp (mkConst ``SumsNotGiven) V
  let p' := mkApp3 (mkConst ``QF.imp) V (← all V) (mkApp2 (mkConst ``QF.neg) V (sp V))
  let pf ← FromModels.deriveAt V S hS p' fun M g => do
    let V' := mkApp (mkConst ``PStruct.den) M
    let H ← all V'
    let F := mkApp2 (mkConst ``QF.neg) V' (sp V')
    let holds (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
    let f ← withLocalDeclD `h0 (holds H) fun h0 => withLocalDeclD `s0 (holds (sp V')) fun s0 => do
      let m ← mkAppM ``Sem.spread #[s0]
      let more ← mkAppM ``And.right #[m]
      let b ← withLocalDeclD `i (mkApp2 (mkConst ``PStruct.den) M (mkApp2 (mkConst ``Ty.pred2) letterI letterI)) fun i => do
        withLocalDeclD `hi (← hiType M i) fun hi => do
          let h ← propositionT c V' fun xs p => do
            let r ← readIn M g (.yes i hi) p
            mkLambdaFVars xs (← mkAppM ``Iff.mp #[r.pf, ← mkExpectedTypeHint (mkAppN h0 xs) (holds p)])
          let ty ← propositionT c V' fun xs p => do mkForallFVars xs (← readIn M g (.yes i hi) p).P
          let b ← withLocalDeclD `h ty fun hv => do withLocalDeclD `more (← inferType more) fun hm => do mkLambdaFVars #[hv, hm] (← byTactics (mkConst ``False) t)
          mkLambdaFVars #[i, hi] (mkApp2 b h more)
      let pf ← exElim M (mkConst ``False) (← mkAppM ``And.left #[m]) b
      mkLambdaFVars #[h0] (← mkExpectedTypeHint (← mkLambdaFVars #[s0] pf) (holds F))
    mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, H, F], f]
  return (← thm S p', pf)
/-- `fails_c`: no system within the bounds of the third reading proves c, not even from the premiss that identity between individuals is predicative -/
def sumsFails (c n : Name) (by_ : Name := ``false_by_sums) : TermElabM (Expr × Expr) := do
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (mkApp3 (mkConst ``IndividualsOnly) V (mkConst ``Reading.second) (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let ofId (V p : Expr) := mkApp3 (mkConst ``QF.imp) V (mkApp (mkConst ``PM.WithoutRed.Identity) V) p
      let all ← withLocalDecl `V .default famTy fun V => propositionT c V fun xs p => do mkForallFVars (#[V] ++ xs) (← thm (mkApp Sf V) (ofId V p))
      let Q ← withLocalDecl `V .default famTy fun V => do mkLambdaFVars #[V] (← propositionT c V fun xs p => do bindAll V xs p)
      let D := mkApp (mkConst ``Shuffle.den) (mkConst ``Reading.second)
      let pf ← withLocalDeclD `h all fun h => do
        let hQ ← propositionT c D fun xs p => do
          mkLambdaFVars xs (mkAppN (mkConst ``Shuffle.sound_identity) #[mkConst ``Reading.second, mkApp Sf D, mkApp hS D, p, mkAppN (mkApp h D) xs])
        mkLambdaFVars #[h] (mkAppN (mkConst by_) #[Q, mkConst n, hQ])
      return (← mkForallFVars #[Sf, hS] (mkNot all), ← mkLambdaFVars #[Sf, hS] pf)
end SymbolReader
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed SymbolReader
/-- `sums c by t`: see the head of this file -/
elab "sums " c:ident " by " t:tacticSeq : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let nn := Name.mkStr `PM.WithoutRed s!"sums_{number n}"
  let nf := Name.mkStr `PM.WithoutRed s!"fails_{number n}"
  big do
    try
      record nn (← sumsProof n t) s!"{star n}, if it holds for all letters, excludes that identity between individuals is predicative and yet certain sums and products are not given."
      record nf (← sumsFails n nn) s!"{star n} is not a theorem of a system within the bounds of the third reading, not even from the premiss that identity between individuals is predicative."
    catch e => throwErrorAt c "{n}: {e.toMessageData}"
end FoSearch

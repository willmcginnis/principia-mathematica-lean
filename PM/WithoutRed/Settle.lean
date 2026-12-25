import PM.WithoutRed.Reader
/-!
  The commands by which PM/WithoutRed/Star50.lean and the files after it settle a proposition of the library for the third reading, for individuals and predicative letters. Each makes a
  theorem whose statement is formed from the library's own (`SymbolReader.propositionOf`), from a proof of what the proposition comes to in a structure.

  - `granted c by …  by …`: `pred_c`, the proposition is a theorem of every system that grants what the third reading grants; the first proof is for the case that identity is
    predicative, and the second for the other.
  - `identical c by …`: `identity_c`, the implication from `Identity V`, that identity between individuals is predicative, to the proposition.
  - `needs c by …`: `needs_c`, the converse, from the proposition for all letters to `Identity V`; and `fails_c`, the proposition is not a theorem of the third reading.
-/
namespace PM
namespace WithoutRed
open QF
/-- Identity between individuals is predicative: `(∃i) : i!(x, y) . ≡_{x,y} . x = y`. By ✱13·01 `x = y` has an apparent variable for a function, which an individual does not presuppose. -/
@[reducible] def Identity (V : Ty → Type) : QF V := QF.ex fun i : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (.app2 i x y) (ident x y)
namespace Sem
variable {M : PStruct} (g : Good M)
include g
theorem symm {x y : M.den .ind} (h : x ≈ y) : y ≈ x := id_symm g h
theorem equivalence : (∀ x : M.den .ind, x ≈ x) ∧ (∀ {x y : M.den .ind}, x ≈ y → y ≈ x) ∧ ∀ {x y z : M.den .ind}, x ≈ y → y ≈ z → x ≈ z := ⟨id_refl, id_symm g, id_trans⟩
theorem in_sub {x y : M.den .ind} (φ : M.den (Ty.pred1 .ind)) (h : x ≈ y) (k : x ε φ) : y ε φ := (in_congr g (k := .ind .ind) φ h).mp k
theorem ho_subl {x x' : M.den .ind} (y : M.den .ind) (ρ : M.den (Ty.pred2 .ind .ind)) (h : x ≈ x') (k : ρ⟪x, y⟫) : ρ⟪x', y⟫ := (ho_id g ρ h (id_refl y)).mp k
theorem ho_subr {y y' : M.den .ind} (x : M.den .ind) (ρ : M.den (Ty.pred2 .ind .ind)) (h : y ≈ y') (k : ρ⟪x, y⟫) : ρ⟪x, y'⟫ := (ho_id g ρ (id_refl x) h).mp k
omit g
end Sem
/-- There are two classes, of one individual each, and not of the same. -/
@[reducible] def Units (V : Ty → Type) : QF V := QF.ex fun a : V .ind => QF.ex fun b : V .ind => QF.and (.neg (ident a b)) (QF.and
  (QF.ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (.app1 φ x) (ident x a)) (QF.ex fun φ : V (Ty.pred1 .ind) => .all fun x => iff (.app1 φ x) (ident x b)))
theorem units {M : PStruct} (h : M.holds (Units M.den)) : ∃ a b, ¬ Sem.Same (M := M) (.ind .ind) a b ∧
    (∃ φ, ∀ x, Sem.In (.ind .ind) φ x ↔ Sem.Same (.ind .ind) x a) ∧ ∃ φ, ∀ x, Sem.In (.ind .ind) φ x ↔ Sem.Same (.ind .ind) x b := by
  obtain ⟨a, h⟩ := Read.ex.mp h
  obtain ⟨b, h⟩ := Read.ex.mp h
  have ⟨h1, h⟩ := Read.and.mp h
  have ⟨h2, h3⟩ := Read.and.mp h
  obtain ⟨φ, h2⟩ := Read.ex.mp h2
  obtain ⟨θ, h3⟩ := Read.ex.mp h3
  exact ⟨a, b, Read.neg.mp h1, ⟨φ, fun x => Read.app1.symm.trans (Read.iff.mp (Read.all.mp h2 x))⟩, θ, fun x => Read.app1.symm.trans (Read.iff.mp (Read.all.mp h3 x))⟩
end WithoutRed
end PM
/-- first-order logic with identity between individuals -/
macro "fo" : tactic => `(tactic| first | trivial | (
  obtain ⟨h2, h1, h3⟩ := PM.WithoutRed.Sem.equivalence ‹PM.WithoutRed.Good _›
  have h4 := @PM.WithoutRed.Sem.in_sub _ ‹PM.WithoutRed.Good _›
  have h5 := @PM.WithoutRed.Sem.ho_subl _ ‹PM.WithoutRed.Good _›
  have h6 := @PM.WithoutRed.Sem.ho_subr _ ‹PM.WithoutRed.Good _›
  clear ‹PM.WithoutRed.Good _›
  first | grind | grind (splits := 20) (ematch := 12) (gen := 12) (instances := 4000)))
namespace SymbolReader
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
/-- which case: identity is predicative, by i; or it is not -/
inductive Case where
  | yes (i hi : Expr)
  | no (h : Expr)
def Case.ctx (M g : Expr) : Case → Ctx
  | .yes i hi => { M, g, idt := some (i, hi) }
  | .no h => { M, g, no := some h }
def readIn (M g : Expr) (c : Case) (q : Expr) : MetaM Rd := do
  let (r, _) ← ((readAll q).run { c.ctx M g with tables := pm.readTables.get (← getOptions) }).run {}
  return r
/-- a proof of P by the tactics t -/
def byTactics (P : Expr) (t : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TermElabM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar P
  let mut idle := #[]
  for d in ← getLCtx do
    if d.type.isAppOf ``Sys || d.type.isAppOf ``Presupposes || d.type.isAppOf ``PM.Reducibility then idle := idle.push d.fvarId
  let goal ← m.mvarId!.tryClearMany idle
  let rest ← Tactic.run goal (do Tactic.evalTactic t; Tactic.done)
  unless rest.isEmpty do throwError "open"
  instantiateMVars m
def letterI : Expr := mkConst ``Ty.ind
def hiType (M i : Expr) : MetaM Expr := do
  let d := mkApp2 (mkConst ``PStruct.den) M letterI
  withLocalDeclD `x d fun x => withLocalDeclD `y d fun y => do
    mkForallFVars #[x, y] (mkApp2 (mkConst ``Iff) (mkAppN (mkConst ``Sem.Ho) #[M, ind, ind, i, x, y]) (mkApp4 (mkConst ``Sem.Same) M ind x y))
/-- `goal` from a proof h of `Idt M` and one f of `∀ i, … → goal` -/
def exElim (M goal h f : Expr) : MetaM Expr := do
  let some e ← unfoldDefinition? (mkApp (mkConst ``Idt) M) | throwError "Idt"
  let (``Exists, #[d, p]) := e.getAppFnArgs | throwError "Idt"
  return mkAppN (mkConst ``Exists.elim [1]) #[d, p, goal, h, f]
/-- `R` from the two cases -/
def byCase (M g goal : Expr) (yes no : Case → TermElabM Expr) : TermElabM Expr := do
  let idt := mkApp (mkConst ``Idt) M
  let y ← withLocalDeclD `h idt fun h => do
    let i ← mkFreshId
    let _ := i
    withLocalDeclD `i (mkApp2 (mkConst ``PStruct.den) M (mkApp2 (mkConst ``Ty.pred2) letterI letterI)) fun i => do
      withLocalDeclD `hi (← hiType M i) fun hi => do
        let f ← mkLambdaFVars #[i, hi] (← yes (.yes i hi))
        mkLambdaFVars #[h] (← exElim M goal h f)
  let n ← withLocalDeclD `no (mkNot idt) fun no' => do mkLambdaFVars #[no'] (← no (.no no'))
  let _ := g
  return mkAppN (mkConst ``Or.elim) #[idt, mkNot idt, goal, mkApp (mkConst ``Classical.em) idt, y, n]
abbrev Tacs := TSyntax ``Lean.Parser.Tactic.tacticSeq
def famTy : Expr := mkForall `x .default (mkConst ``Ty) (mkSort 1)
/-- the statement and the proof, from V, S and `hS` -/
def withSystem (k : Expr → Expr → Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) :=
  withLocalDecl `V .implicit famTy fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S =>
  withLocalDeclD `hS (mkApp3 (mkConst ``Presupposes) V (mkConst ``Apparent.presupposed) S) fun hS => do
    let (t, p) ← k V S hS
    let xs := #[V, S, hS]
    return (← mkForallFVars xs t, ← mkLambdaFVars xs p)
def thm (S p : Expr) : MetaM Expr := mkAppM ``QThm #[S, p]
/-- in a structure of letters V: the proposition c with the same letters -/
def atLetters (c : Name) (V M : Expr) (xs : Array Expr) : MetaM Expr :=
  propositionOf c (mkApp (mkConst ``PStruct.den) M) fun ys p => do
    let _ := V
    return (p.replaceFVars ys xs)
def solve (M g : Expr) (c : Case) (q : Expr) (t : Tacs) : TermElabM Expr := do
  let r ← readIn M g c q
  let h ← if r.P.isConstOf ``True then pure (mkConst ``trivial) else byTactics r.P t
  mkAppM ``Iff.mpr #[r.pf, h]
def propositionT {α : Type} (c : Name) (V : Expr) (k : Array Expr → Expr → TermElabM α) : TermElabM α := map2MetaM (fun k => propositionOf c V k) k
def grantedProof (c : Name) (t1 t2 : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS =>
  propositionT c V fun xs p => do
    let pf ← FromModels.deriveAt V S hS p fun M g => do
      let q ← atLetters c V M xs
      byCase M g (mkApp2 (mkConst ``PStruct.holds) M q) (fun a => solve M g a q t1) (fun a => solve M g a q t2)
    return (← mkForallFVars xs (← thm S p), ← mkLambdaFVars xs pf)
def identicalProof (c : Name) (t : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS =>
  propositionT c V fun xs p => do
    let idV := mkApp (mkConst ``PM.WithoutRed.Identity) V
    let p' := mkApp3 (mkConst ``QF.imp) V idV p
    let pf ← FromModels.deriveAt V S hS p' fun M g => do
      let q ← atLetters c V M xs
      let V' := mkApp (mkConst ``PStruct.den) M
      let idM := mkApp (mkConst ``PM.WithoutRed.Identity) V'
      let goal := mkApp2 (mkConst ``PStruct.holds) M q
      -- `holds (Identity) → holds q`
      let f ← withLocalDeclD `h (mkApp2 (mkConst ``PStruct.holds) M idM) fun h => do
        let r ← readIn M g (.no (mkConst ``True)) idM
        let h' ← mkExpectedTypeHint (← mkAppM ``Iff.mp #[r.pf, h]) (mkApp (mkConst ``Idt) M)
        withLocalDeclD `i (mkApp2 (mkConst ``PStruct.den) M (mkApp2 (mkConst ``Ty.pred2) letterI letterI)) fun i => do
          withLocalDeclD `hi (← hiType M i) fun hi => do
            let b ← mkLambdaFVars #[i, hi] (← solve M g (.yes i hi) q t)
            mkLambdaFVars #[h] (← exElim M goal h' b)
      mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, idM, q], f]
    return (← mkForallFVars xs (← thm S p'), ← mkLambdaFVars xs pf)
/-- `q` with these letters bound -/
def bindAll (V : Expr) (xs : Array Expr) (q : Expr) : MetaM Expr := do
  let mut q := q
  for x in xs.reverse do
    let τ := (← inferType x).appArg!
    q := mkApp3 (mkConst ``QF.all) V τ (← mkLambdaFVars #[x] q)
  return q
/-- the implication from the proposition for all letters, and where `more` is set from `Units` too, to `Identity`: t proves False in a structure, from `h`, that the proposition as read there is true for all
    letters, and `no` -/
def needsProof (c : Name) (more : Bool) (t : Tacs) : TermElabM (Expr × Expr) := withSystem fun V S hS => do
  let all (V : Expr) : TermElabM Expr := propositionT c V fun xs p => do bindAll V xs p
  let idV := mkApp (mkConst ``PM.WithoutRed.Identity) V
  let un (V : Expr) := mkApp (mkConst ``PM.WithoutRed.Units) V
  let hyp (V : Expr) : TermElabM Expr := do let a ← all V; return if more then mkApp3 (mkConst ``QF.and) V a (un V) else a
  let p' := mkApp3 (mkConst ``QF.imp) V (← hyp V) idV
  let pf ← FromModels.deriveAt V S hS p' fun M g => do
    let V' := mkApp (mkConst ``PStruct.den) M
    let idM := mkApp (mkConst ``PM.WithoutRed.Identity) V'
    let H ← hyp V'
    let holds (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
    let f ← withLocalDeclD `h0 (holds H) fun h0 => do
      let no0 := mkNot (mkApp (mkConst ``Idt) M)
      let b ← withLocalDeclD `no no0 fun no => do
        let hAll ← if more then mkAppM ``And.left #[← mkAppM ``Iff.mp #[← mkAppOptM ``Read.and #[M, ← all V', un V'], h0]] else pure h0
        let hMore ← if more then pure (some (← mkAppM ``units #[← mkAppM ``And.right #[← mkAppM ``Iff.mp #[← mkAppOptM ``Read.and #[M, ← all V', un V'], h0]]])) else pure none
        -- at the letters, and read
        let h ← propositionT c V' fun xs p => do
          let r ← readIn M g (.no no) p
          mkLambdaFVars xs (← mkAppM ``Iff.mp #[r.pf, ← mkExpectedTypeHint (mkAppN hAll xs) (holds p)])
        let ty ← propositionT c V' fun xs p => do mkForallFVars xs (← readIn M g (.no no) p).P
        withLocalDeclD `h ty fun hv => do
          let go (extra : Array Expr) : TermElabM Expr := do
            let pf ← byTactics (mkConst ``False) t
            mkLambdaFVars (#[hv] ++ extra) pf
          match hMore with
          | none => let b ← go #[]; mkLambdaFVars #[no] (mkApp b h)
          | some m => withLocalDeclD `more (← inferType m) fun hm => do let b ← go #[hm]; mkLambdaFVars #[no] (mkApp2 b h m)
      let r ← readIn M g (.no (mkConst ``True)) idM
      let i := mkApp2 (mkConst ``Classical.byContradiction) (mkApp (mkConst ``Idt) M) b
      mkLambdaFVars #[h0] (← mkAppM ``Iff.mpr #[r.pf, ← mkExpectedTypeHint i r.P])
    mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, H, idM], f]
  return (← thm S p', pf)
def record (n : Name) (r : Expr × Expr) (doc : String := "") : TermElabM Unit := do
  let ty ← instantiateMVars r.1; let v ← instantiateMVars r.2
  setEnv (← ofExceptKernelException ((← getEnv).addDeclCore 0 0 (.thmDecl { name := n, levelParams := [], type := ty, value := v }) none))
  let ax ← collectAxioms n
  unless ax.isEmpty do throwError "{n} uses {ax}"
  unless doc == "" do addDocStringCore n doc
  -- where it is written: at the command that makes it, so that the lists of what the source has take it in
  addDeclarationRangesFromSyntax n (← getRef)
end SymbolReader

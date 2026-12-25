import PM.WithoutRed.TwoSteps.Same
/-!
  The command `chapter N : c …`: from the theorems c, each of which gives a proposition of PM from `HU`, from `HU` and `HB`, or from identity, the
  statement `N S`, that all these propositions are theorems of S for all letters, and the theorem `N_given`, that they are if `HU` and `HB` are; it has only those of the premisses that its proof uses.
-/
namespace SymbolReader
open Lean Meta Elab Command PM PM.WithoutRed
/-- the arguments of a theorem, in whatever order they come: V, S, `hS`, and the letters -/
partial def free (V S hS ty : Expr) (ys xs : Array Expr) (k : Array Expr → Array Expr → Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
  let .forallE n d b _ := ty | k ys xs ty
  let go (a : Expr) (xs : Array Expr) := free V S hS (b.instantiate1 a) (ys.push a) xs k
  if d.isArrow && d.bindingDomain!.isConstOf ``Ty then return ← go V xs
  if d.isAppOf ``Sys then return ← go S xs
  if d.isAppOf ``Presupposes then return ← go (← if d.getAppArgs[1]!.isConstOf ``Apparent.individuals then mkAppM ``Presupposes.individuals #[hS] else pure hS) xs
  if d.isAppOf ``Low then return ← go (← mkAppM ``Presupposes.low #[hS]) xs
  if d.isAppOf ``ForIndividuals then return ← go (← mkAppM ``Presupposes.forIndividuals #[hS]) xs
  -- the library's premiss that some predicative function gives a letter stays in the statement
  if ← isProp d then unless d.isAppOf ``QThm do throwError "a premiss: {d}"
  withLocalDeclD n d fun x => go x (xs.push x)
/-- the proposition of c, with its letters, in the system S, and its proof -/
def item (c : Name) (V S hS hU hB hI : Expr) : MetaM (Expr × Expr) := do
  if c.getString!.startsWith "pred_" then return ← free V S hS (← getConstInfo c).type #[] #[] fun ys xs t => do
    unless t.isAppOf ``QThm do throwError "{c}: {t}"
    return (← mkForallFVars xs t, ← mkLambdaFVars xs (mkAppN (mkConst c) ys))
  let h := mkApp3 (mkConst c) V S hS
  let q (p : Expr) := mkApp3 (mkConst ``QThm) V S p
  let u := mkApp (mkConst ``PM.WithoutRed.HU) V; let b := mkApp (mkConst ``PM.WithoutRed.HB) V; let i := mkApp (mkConst ``PM.WithoutRed.Identity) V
  let ty ← instantiateMVars (← inferType h)
  let (h, ty) := match ty with
    | .forallE _ d r _ => if d == q u then (mkApp h hU, r.instantiate1 hU) else (h, ty)
    | _ => (h, ty)
  if h.appArg! == hU then return (ty, h)
  forallTelescope ty fun xs t => do
    let (``QThm, #[_, _, p]) := t.getAppFnArgs | throwError "{c}: no theorem"
    let (``QF.imp, #[_, a, r]) := p.getAppFnArgs | throwError "{c}: no implication"
    let pr ← if a == u then pure hU else if a == i then pure hI else if a == mkApp3 (mkConst ``QF.and) V u b then mkAppM ``PM.qandI #[hU, hB] else throwError "{c}: from {a}"
    return (← mkForallFVars xs (q r), ← mkLambdaFVars xs (← mkAppM ``QThm.mp #[pr, mkAppN h xs]))
def famT : Expr := mkForall `x .default (mkConst ``Ty) (mkSort 1)
def chapterCmd (n : Name) (cs : Array Name) (doc : String) : MetaM Unit := do
  let fn ← withLocalDecl `V .implicit famT fun V => withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => do
    withLocalDeclD `hS (mkApp3 (mkConst ``Presupposes) V (mkConst ``Apparent.presupposed) S) fun hS => do
      let q (p : Expr) := mkApp3 (mkConst ``QThm) V S p
      withLocalDeclD `hU (q (mkApp (mkConst ``PM.WithoutRed.HU) V)) fun hU => withLocalDeclD `hB (q (mkApp (mkConst ``PM.WithoutRed.HB) V)) fun hB =>
      withLocalDeclD `hI (q (mkApp (mkConst ``PM.WithoutRed.Identity) V)) fun hI => do
        let is ← cs.mapM fun c => item c V S hS hU hB hI
        let mut (t, p) := is.back!
        for (t1, p1) in is.pop.reverse do p := mkApp4 (mkConst ``And.intro) t1 t p1 p; t := mkAnd t1 t
        let hi := mkApp4 (mkConst ``QThm.mp) V S (mkApp (mkConst ``PM.WithoutRed.HU) V) (mkApp (mkConst ``PM.WithoutRed.Identity) V)
        let hi ← mkAppM ``QThm.mp #[hU, ← mkExpectedTypeHint (mkApp3 (mkConst ``PM.WithoutRed.identity_of_hu) V S hS)
          (q (mkApp3 (mkConst ``QF.imp) V (mkApp (mkConst ``PM.WithoutRed.HU) V) (mkApp (mkConst ``PM.WithoutRed.Identity) V)))]
        let p2 := p.replaceFVar hI hi
        -- only the premisses that the proof uses
        let hs := #[hS, hU, hB].filter fun h => p2.containsFVar h.fvarId!
        return (← mkLambdaFVars #[V, S] t, ← mkForallFVars #[V, S] (mkSort .zero), ← mkLambdaFVars (#[V, S] ++ hs) p2,
          ← mkForallFVars (#[V, S] ++ hs) (mkApp2 (mkConst n) V S))
  let (d, dt, p, pt) := fn
  let dt := match dt with | .forallE n a (.forallE m b r _) i => .forallE n a (.forallE m b r .default) i | t => t
  addDecl (.defnDecl { name := n, levelParams := [], type := dt, value := d, hints := .abbrev, safety := .safe })
  setReducibleAttribute n
  addDocStringCore n doc
  -- where they are written: at the command that makes them
  Elab.addDeclarationRangesFromSyntax n (← getRef)
  let g := n.appendAfter "_given"
  addDecl (.thmDecl { name := g, levelParams := [], type := pt, value := p })
  Elab.addDeclarationRangesFromSyntax g (← getRef)
  let ax ← collectAxioms g
  unless ax.isEmpty do throwError "{g} uses {ax}"
/-- `provable N "…" 40`: the theorems `pred_40_…`, which need nothing -/
elab "provable " n:ident d:str ch:num : command => liftTermElabM do
  let pre := s!"pred_{ch.getNat}_"
  let num (c : Name) := (c.getString!.drop pre.length).toString
  let cs := (← getEnv).constants.fold (init := #[]) fun cs c _ => match c with
    | .str p s => if p == `PM.WithoutRed && s.startsWith pre && s.length > pre.length && (s.drop pre.length).all Char.isDigit then cs.push c else cs
    | _ => cs
  let cs := cs.qsort fun a b => num a < num b
  chapterCmd (`PM.WithoutRed ++ n.getId) cs s!"{d.getString} ({cs.size})"
/-- `chapter N "…" : c …` -/
elab "chapter " n:ident d:str " : " cs:(ppSpace ident)+ : command => liftTermElabM do
  let cs ← cs.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
  chapterCmd (`PM.WithoutRed ++ n.getId) cs s!"{d.getString} ({cs.size})"
end SymbolReader

import PM.WithoutRed.Absent
import PM.WithoutRed.Tableau
import PM.WithoutRed.Limit
/-!
  Meta code that refutes a proposition where comprehension is granted for matrices only (docs/REDUCIBILITY_MAP_RELATIONS.md), by
  the structure of PM/WithoutRed/Entries.lean. It is not part of any argument: it builds a proof term, and Lean's kernel checks
  the term.

  `(∃φ) : ψ(α, R) . ≡ . φ!(α, R) : f(φ!)` stands in a proposition for f(α̂R̂ψ(α, R)), by ✱21·08. Where ψ(α, R) is an identity
  α = x̂(…), no φ will do in the structure (PM/WithoutRed/Absent.lean), and the whole is put false. The class and the relation of
  everything, or of nothing, are put for the letters. What is left is simplified, and its negation derived.

  `LimitR` does the same with the structure of PM/WithoutRed/Limit.lean, where functions of functions are all there, and
  `(∃y) . xRy` has the values of no predicative function of x for the relation `pairs`. A class or relation context whose
  defining function is true of every aₙ and not of c is put false.

  A failure means only that nothing was found.
-/
namespace SpareRed
open Lean Meta Elab PM PM.WithoutRed

namespace Absent
def den : Expr := mkConst ``Entries.den
def ind : Expr := mkConst ``Ty.ind
def P1 : Expr := mkApp (mkConst ``Ty.pred1) ind
def P2 : Expr := mkApp2 (mkConst ``Ty.pred2) ind ind
/-- the kinds of type met here -/
inductive Kind | I | C | R deriving BEq
def kind? (τ : Expr) : MetaM (Option Kind) := do
  let τ ← whnfR τ
  if τ.isConstOf ``Ty.ind then return some .I
  if let some a ← isPred1 τ then if (← whnfR a).isConstOf ``Ty.ind then return some .C
  if let some (a, b) ← isPred2 τ then if (← whnfR a).isConstOf ``Ty.ind && (← whnfR b).isConstOf ``Ty.ind then return some .R
  return none
/-- a value of the kind -/
def some_ : Kind → Expr
  | .I => mkConst ``Nat.zero
  | .C => mkConst ``Entries.false1
  | .R => mkConst ``Entries.false2

/-- a fact about the structure: a formula with the variables it depends on bound, and a proof that it is true -/
structure Fact where
  /-- `fun v⃗ => fun φ => A` -/
  key : Expr
  prop : Expr
  valid : Expr
deriving Inhabited
structure Facts where
  list : Array Fact := #[]
/-- a proof that no predicative function φ has Aφ -/
def absent? (τ A : Expr) : M (Option Expr) := do
  let S := (← read).S
  let normTo (l : Expr) : M (Expr × Expr) := do
    let (l', h) ← norm l
    return (l', ← match h with | some h => pure h | none => lem ``iff_refl' #[l])
  let two? ← isPred2 τ
  let one? ← isPred1 τ
  withLocalDeclD `φ (mkApp den τ) fun φ => do
    let a ← qf (beta1 A φ)
    let (``QF.all, #[_, σ, f]) := a.getAppFnArgs | return none
    let some k ← kind? σ | return none
    withLocalDeclD `χ (mkApp den σ) fun χ => do
      let b := beta1 f χ
      match one?, two? with
      | some _, _ =>
        let some (l, r) ← iffForm? b | return none
        if l.containsFVar φ.fvarId! || k == .I then return none
        let (l', h) ← normTo l
        let some K ← fiffRight? den χ l' (k == .R) | return none
        let hL ← mkLambdaFVars #[χ] h
        let (n, dep) := if k == .C then (``Entries.absent_clsCls, ``Entries.dep_C) else (``Entries.absent_relCls, ``Entries.dep_R)
        return some (mkAppN (mkConst n) #[← mkLambdaFVars #[χ] l, ← mkLambdaFVars #[φ, χ] r, mkConst dep, K, hL])
      | _, some _ =>
        let (``QF.all, #[_, σ', g]) := (← qf b).getAppFnArgs | return none
        let some k' ← kind? σ' | return none
        withLocalDeclD `θ (mkApp den σ') fun θ => do
          let some (l, r) ← iffForm? (beta1 g θ) | return none
          if l.containsFVar φ.fvarId! then return none
          let L ← mkLambdaFVars #[χ, θ] l
          let EL ← mkLambdaFVars #[φ, χ, θ] r
          let θ₀ := some_ k'
          if k == .I then
            unless k' == .R do return none
            -- `(∃y) : xRy . ∨ . yRx`
            let zero := some_ .I
            let l₀ := (mkApp2 L zero θ).headBeta
            let (_, h) ← normTo l₀
            let dep ← withLocalDeclD `φ (mkApp den τ) fun φ => mkLambdaFVars #[φ] (mkApp2 (mkConst ``Entries.dep_IR) φ zero)
            return some (mkAppN (mkConst ``Entries.absent_some) #[σ, L, EL, zero, zero, dep, ← mkLambdaFVars #[θ] h])
          let l₀ := (mkApp2 L χ θ₀).headBeta
          let (l', h) ← normTo l₀
          let some K ← fiffRight? den χ l' (k == .R) | return none
          let hL ← mkLambdaFVars #[χ] h
          let dep := match k, k' with
            | .C, .I => ``Entries.dep_CI | .C, .C => ``Entries.dep_CC | .C, .R => ``Entries.dep_CR
            | _, .I => ``Entries.dep_RI | _, .C => ``Entries.dep_RC | _, .R => ``Entries.dep_RR
          let dep ← withLocalDeclD `φ (mkApp den τ) fun φ => mkLambdaFVars #[φ] (mkApp2 (mkConst dep) φ θ₀)
          let _ := S
          return some (mkAppN (mkConst (if k == .C then ``Entries.absent_cls else ``Entries.absent_rel)) #[σ', L, EL, θ₀, dep, K, hL])
      | _, _ => return none

/-- the definite letters, with the fact about each -/
def definite : List (Name × Bool × Bool × Name) :=
  [(``Entries.true1, true, true, ``Entries.true1_all), (``Entries.false1, true, false, ``Entries.false1_all),
   (``Entries.true2, false, true, ``Entries.true2_all), (``Entries.false2, false, false, ``Entries.false2_all)]
/-- the class of 0 alone and the relation of 0 to 0 alone, with what each comes to -/
def single : List (Name × Name) := [(``Entries.one1, ``Entries.one1_all), (``Entries.one2, ``Entries.one2_all),
  (``Entries.from0, ``Entries.from0_all), (``Entries.to0, ``Entries.to0_all)]
abbrev W := StateRefT Facts M
/-- the facts that p calls for, bound being the variables bound on the way -/
partial def collect (bound : Array Expr) (p : Expr) : W Unit := do
  let p ← qf p
  if let some (τ, A, G) ← exForm? den p then
    if (← (clsForm? p : M _)).isNone then
      let vs := bound.filter fun v => A.containsFVar v.fvarId!
      let key ← mkLambdaFVars vs A
      if (← get).list.any (·.key == key) then return
      if let some pf ← (absent? τ A : M _) then
        let prop ← inferType pf
        -- the formula itself: Valid (eval f)
        let f := mkApp2 (mkConst ``QF.neg) den (← mkAppOptM ``QF.ex #[den, τ, A])
        let mut f := f; let mut pf ← mkExpectedTypeHint pf (← mkAppM ``PM.Cohen.TV.Valid #[mkApp (mkConst ``Entries.eval) f])
        let _ := prop
        for v in vs.reverse do
          let σ := (← inferType v).appArg!
          pf ← mkAppOptM ``PM.Cohen.TV.valid_all #[← inferType v, none, ← mkLambdaFVars #[v] pf]
          f := mkApp3 (mkConst ``QF.all) den σ (← mkLambdaFVars #[v] f)
        modify fun s => { list := s.list.push ⟨key, f, pf⟩ }
        return
      let _ := G
  for (n, _, _, th) in definite do
    if (p.find? (·.isConstOf n)).isSome && !(← get).list.any (·.key.isConstOf n) then
      let ty ← inferType (mkConst th)
      modify fun s => { list := s.list.push ⟨mkConst n, ty.appArg!.appArg!, mkConst th⟩ }
  for (n, th) in single do
    if (p.find? (·.isConstOf n)).isSome && !(← get).list.any (·.key.isConstOf n) then
      for (k, th) in [(n, th)] ++ if (← get).list.any (·.key.isConstOf ``Entries.one_zero) then [] else [(``Entries.one_zero, ``Entries.one_zero)] do
        let ty ← inferType (mkConst th)
        modify fun s => { list := s.list.push ⟨mkConst k, ty.appArg!.appArg!, mkConst th⟩ }
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => collect bound q
  | (``QF.or, #[_, q, r]) => collect bound q; collect bound r
  | (``QF.all, #[_, τ, f]) => withLocalDeclD `z (mkApp den τ) fun z => collect (bound.push z) (beta1 f z)
  | _ => return
/-- p, and p' with a proof of e ⊃ (p ≡ p'), by the facts; `hs` are proofs of e ⊃ fact -/
partial def rw_ (fs : Array Fact) (hs : Array Expr) (e : Expr) (bound : Array Expr) (p : Expr)
    (ones : Bool := false) : M (Expr × Option Expr) := do
  let p ← qf p
  if let some (_, A, G) ← exForm? den p then
    if (← clsForm? p).isNone then
      let vs := bound.filter fun v => A.containsFVar v.fvarId!
      let key ← mkLambdaFVars vs A
      if let some i := fs.findIdx? (·.key == key) then
        let mut h := hs[i]!
        for v in vs do
          h ← mkAppM ``at_all #[(← qf (← inferType h).appArg!.appArg!).appArg!, h, v]
        return (← mkQ ``QF.neg #[← Tm], some (← lem ``absent_ctx #[none, e, A, G, h]))
  let given (n : Name) (args : Array Expr) (yes : Bool) : M (Option (Expr × Option Expr)) := do
    let some i := fs.findIdx? (·.key.isConstOf n) | return none
    let mut h := hs[i]!
    for v in args do h ← mkAppM ``at_all #[(← qf (← inferType h).appArg!.appArg!).appArg!, h, v]
    if yes then return some (← Tm, some (← lem ``iff_T_of #[e, p, h])) else return some (← mkQ ``QF.neg #[← Tm], some (← lem ``iff_F_of #[e, p, h]))
  let refl (q : Expr) (h : Option Expr) : M Expr := match h with | some h => pure h | none => lem ``imp_refl' #[e, q]
  let inst (n : Name) (args : Array Expr) : M (Option Expr) := do
    let some i := fs.findIdx? (·.key.isConstOf n) | return none
    let mut h := hs[i]!
    for v in args do h ← mkAppM ``at_all #[(← qf (← inferType h).appArg!.appArg!).appArg!, h, v]
    return some h
  let comesTo (h : Expr) : M (Expr × Option Expr) := do
    let some (_, q) ← iffForm? (← inferType h).appArg!.appArg! | throwError "no equivalence"
    return (q, some h)
  match p.getAppFnArgs with
  | (``QF.app1, #[_, _, _, f, x]) =>
    if ones && f.isConstOf ``Entries.one1 then if let some h ← inst ``Entries.one1 #[x] then return ← comesTo h
    for (n, _, yes, _) in definite do if f.isConstOf n then if let some r ← given n #[x] yes then return r
    return (p, none)
  | (``QF.app2, #[_, _, _, _, f, x, y]) =>
    for n in [``Entries.one2, ``Entries.from0, ``Entries.to0] do
      if ones && f.isConstOf n then if let some h ← inst n #[x, y] then return ← comesTo h
    for (n, _, yes, _) in definite do if f.isConstOf n then if let some r ← given n #[x, y] yes then return r
    return (p, none)
  | (``QF.neg, #[_, q]) =>
    let (r, some h) ← rw_ fs hs e bound q ones | return (p, none)
    return (← mkQ ``QF.neg #[r], some (← lem ``impIff_neg #[e, q, r, h]))
  | (``QF.or, #[_, q, r]) =>
    let (a, h1) ← rw_ fs hs e bound q ones
    let (b, h2) ← rw_ fs hs e bound r ones
    if h1.isNone && h2.isNone then return (p, none)
    return (← mkQ ``QF.or #[a, b], some (← lem ``impIff_or #[e, q, a, r, b, ← refl q h1, ← refl r h2]))
  | (``QF.all, #[_, τ, f]) =>
    if let some h ← inst ``Entries.one_zero #[] then
      if ← withReducible (isDefEq p (← qf (← qf (← inferType h).appArg!.appArg!).appArg!)) then
        return (← mkQ ``QF.neg #[← Tm], some (← lem ``iff_F_of #[e, p, h]))
    withLocalDeclD `z (mkApp den τ) fun z => do
      let b := beta1 f z
      let (b', some h) ← rw_ fs hs e (bound.push z) b ones | return (p, none)
      let f' ← mkLambdaFVars #[z] b'
      return (← mkQ ``QF.all #[τ, f'], some (← lem ``impIff_all #[τ, e, ← mkLambdaFVars #[z] b, f', ← mkLambdaFVars #[z] h]))
  | _ => return (p, none)

mutual
/-- `e ⊃ p`, vars being the variables that may be put for a bound one -/
partial def yes (fs : Array Fact) (hs : Array Expr) (e : Expr) (vars : Array Expr) (p : Expr) (fuel : Nat) : M Expr := do
  let p ← qf p
  if isT p then return ← lem ``yes_T #[e, p, ← lem ``T_thm #[]]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => no fs hs e vars q fuel
  | (``QF.or, #[_, q, r]) =>
    if ← withReducible (isDefEq (← mkQ ``QF.neg #[r]) q) then return ← lem ``yes_T #[e, p, ← mkAppOptM ``QL.t2_08 #[den, (← read).S, r]]
    try return ← lem ``yes_left #[e, q, r, ← yes fs hs e vars q fuel] catch _ => lem ``yes_right #[e, q, r, ← yes fs hs e vars r fuel]
  | (``QF.all, #[_, τ, f]) =>
    withLocalDeclD `z (mkApp den τ) fun z => do
      let q := beta1 f z
      lem ``yes_all #[e, τ, ← mkLambdaFVars #[z] q, ← mkLambdaFVars #[z] (← yes fs hs e (vars.push z) q fuel)]
  | _ => throwError "open: {p}"
/-- `e ⊃ ∼p` -/
partial def no (fs : Array Fact) (hs : Array Expr) (e : Expr) (vars : Array Expr) (p : Expr) (fuel : Nat) : M Expr := do
  let p ← qf p
  if isF p then return ← lem ``yes_T #[e, ← mkQ ``QF.neg #[p], ← lem ``no_neg' #[]]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => lem ``no_neg #[e, q, ← yes fs hs e vars q fuel]
  | (``QF.or, #[_, q, r]) => lem ``no_or #[e, q, r, ← no fs hs e vars q fuel, ← no fs hs e vars r fuel]
  | (``QF.all, #[_, τ, f]) =>
    if fuel == 0 then throwError "open: {p}"
    let given := match ← kind? τ with
      | some .I => #[mkConst ``Nat.zero, mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero)]
      | some .C => #[mkConst ``Entries.false1, mkConst ``Entries.true1]
      | some .R => #[mkConst ``Entries.false2, mkConst ``Entries.true2]
      | none => #[]
    for d in vars.reverse ++ given do
      unless ← isDefEq (← inferType d) (mkApp den τ) do continue
      try
        let q := beta1 f d
        let (q0, h0) ← rw_ fs hs e #[] q true
        let (q', h) ← norm q0
        let k ← no fs hs e vars q' (fuel - 1)
        let h0 ← match h0 with | some h => pure h | none => lem ``imp_refl' #[e, q]
        let h ← match h with | some h => pure h | none => lem ``iff_refl' #[q0]
        return ← lem ``no_all #[e, τ, f, d, ← lem ``no_from #[e, q, q0, q', h0, h, k]]
      catch _ => pure ()
    throwError "open: {p}"
  | _ => throwError "open: {p}"
end
/-- for a formula p of the structure: a formula e, a proof that e is true, and one of e ⊃ ∼p -/
def refuteAt (p : Expr) : MetaM (Expr × Expr × Expr) := do
  let S := mkApp2 (mkConst ``sysBuilt) den (mkConst ``Bool.false)
  let hS := mkApp2 (mkConst ``low_built) den (mkConst ``Bool.false)
  let act : M (Expr × Expr × Expr) := do
    let (_, fs) ← (collect #[] p).run {}
    let fs := fs.list
    -- whether a definition is there does not depend on what the letters stand for
    unless fs.any (·.key.isLambda) do throwError "nothing absent"
    -- e is the conjunction of the facts
    let mut e := fs[0]!.prop
    let mut he := fs[0]!.valid
    let mut hs := #[← mkAppOptM ``QL.t2_08 #[den, S, e]]
    for f in fs.toList.drop 1 do
      let e' ← mkQ ``QF.and #[e, f.prop]
      he := mkAppN (mkConst ``TStruct.valid_and) #[mkConst ``Entries.struct, e, f.prop, he, f.valid]
      let id ← mkAppOptM ``QL.t2_08 #[den, S, e']
      let l ← lem ``left_of #[e', e, f.prop, id]
      let mut hs' := #[]
      for h in hs do hs' := hs'.push (← mkAppM ``qsyl #[l, h])
      hs := hs'.push (← lem ``right_of #[e', e, f.prop, id])
      e := e'
    let (p', h1) ← rw_ fs hs e #[] p
    let some h1 := h1 | throwError "nothing to put false"
    let tidily {α} (x : M α) : M α := withReader (fun c => { c with tidy := true }) x
    let (p'', h2) ← tidily (norm p')
    let h1 ← match h2 with | some h2 => mkAppM ``qimpIffTransR #[h1, h2] | none => pure h1
    -- the class of one individual, and the relation of one to one, only now: a context of them has been put aside by `norm`
    let (q, k1) ← rw_ fs hs e #[] p'' true
    let (p'', k2) ← tidily (norm q)
    let h1 ← match k1 with | some k1 => mkAppM ``qimpIffTrans #[h1, k1] | none => pure h1
    let h1 ← match k2 with | some k2 => mkAppM ``qimpIffTransR #[h1, k2] | none => pure h1
    let p' := p''
    let h2 ← lem ``iff_refl' #[p'']
    let k ← tidily (no fs hs e #[] p'' 3)
    return (e, he, ← lem ``no_from #[e, p, p', p'', h1, h2, k])
  let (r, _) ← (act.run { V := den, S := S, low := some hS, q := mkConst ``Bool.false, value := fun τ => return (← kind? τ).map some_ }).run {}
  return r
/-- a value of the structure of PM/WithoutRed/Entries.lean for a predicative letter, with a name -/
def candidates (t : Expr) : MetaM (List (String × Expr)) := do
  let V := den
  if t.isAppOf ``QF then
    let p := mkApp3 (mkConst ``QF.atom) V (toExpr "p") (mkApp (mkConst ``List.nil [.zero]) (mkApp V (mkConst ``Ty.ind)))
    return [("F", p), ("T", mkApp2 (mkConst ``QF.neg) V p)]
  if t.isApp && t.appFn! == V then
    match ← kind? t.appArg! with
    | some .I => return [("0", mkConst ``Nat.zero)]
    | some .C => return [("V", mkConst ``Entries.true1), ("Λ", mkConst ``Entries.false1), ("{0}", mkConst ``Entries.one1)]
    | some .R => return [("V", mkConst ``Entries.true2), ("Λ", mkConst ``Entries.false2), ("0 to 0", mkConst ``Entries.one2),
      ("0 to all", mkConst ``Entries.from0), ("all to 0", mkConst ``Entries.to0)]
    | none => throwError "a letter not treated: {t}"
  if ← isProp t then return [("", ← premiss t)]
  throwError "a letter not treated: {t}"
end Absent

namespace LimitR
def den : Expr := mkConst ``Limit.den
def S : Expr := mkApp2 (mkConst ``sysBuilt) den (mkConst ``Bool.false)
def ptC : Expr := mkConst ``Limit.c
def ptA (n : Expr) : Expr := mkApp (mkConst ``Limit.a) n
def ptB (n : Expr) : Expr := mkApp (mkConst ``Limit.b) n
/-- the values of the structure that the theorems on its facts are applied to -/
def names : Array Expr := #[den] ++ (#[``Limit.true1, ``Limit.false1, ``Limit.true2, ``Limit.false2, ``Limit.pairs, ``Limit.conv, ``Limit.oneA,
  ``Limit.oneB, ``Limit.onePair, ``Limit.c, ``Limit.a, ``Limit.b].map (mkConst ·))
/-- e, a proof of e ⊃ facts n, n; and functions with the values of no predicative one, with a proof of e ⊃ that -/
structure Hyps where
  e : Expr
  n : Expr
  facts : Expr
  /-- a proof of e ⊃ facts n, `facts` being one of e ⊃ facts0 n -/
  all : Expr
  nones : Array (Bool × Expr × Expr) := #[]
/-- an atom that the facts decide -/
def atom? (H : Hyps) (p : Expr) : M (Option (Bool × Expr)) := do
  let mk (l : Name) (args : Array Expr) : Expr := mkAppN (mkConst l) (names ++ #[S, H.n, H.e, H.facts] ++ args)
  match p.getAppFnArgs with
  | (``QF.app1, #[_, _, _, f, x]) =>
    if f.isConstOf ``Limit.true1 then return some (true, mk ``Limit.at_true1 #[x])
    if f.isConstOf ``Limit.false1 then return some (false, mk ``Limit.at_false1 #[x])
    let zero := mkConst ``Nat.zero
    let isC := x.isConstOf ``Limit.c
    if f.isConstOf ``Limit.oneA then
      if isC then return some (false, mk ``Limit.at_oneA_c #[])
      if x == ptA zero then return some (true, mk ``Limit.at_oneA #[])
      if x == ptB zero then return some (false, mk ``Limit.at_oneA_b #[])
    if f.isConstOf ``Limit.oneB then
      if isC then return some (false, mk ``Limit.at_oneB_c #[])
      if x == ptB zero then return some (true, mk ``Limit.at_oneB #[])
      if x == ptA zero then return some (false, mk ``Limit.at_oneB_a #[])
    return none
  | (``QF.app2, #[_, _, _, _, f, x, y]) =>
    if f.isConstOf ``Limit.true2 then return some (true, mk ``Limit.at_true2 #[x, y])
    if f.isConstOf ``Limit.false2 then return some (false, mk ``Limit.at_false2 #[x, y])
    let isC (x : Expr) := x.isConstOf ``Limit.c
    if f.isConstOf ``Limit.pairs then
      if isC x then return some (false, mk ``Limit.at_pairs_left #[y])
      if isC y then return some (false, mk ``Limit.at_pairs_right #[x])
      if x == ptA H.n && y == ptB H.n then return some (true, mk ``Limit.at_pairs #[])
    if f.isConstOf ``Limit.conv then
      if isC x then return some (false, mk ``Limit.at_conv_left #[y])
      if isC y then return some (false, mk ``Limit.at_conv_right #[x])
      if x == ptB H.n && y == ptA H.n then return some (true, mk ``Limit.at_conv #[])
    return none
  | _ => return none
/-- a proof of ∼Pz ⊃ p, if p is a disjunction with ∼Pz among its members, P being the class of one individual -/
partial def path (z p : Expr) : M (Option (Name × Expr)) := do
  let p ← qf p
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) =>
    let q ← qf q
    if q.isAppOf ``QF.app1 && q.getArg! 4 == z then
      for n in [``Limit.oneA, ``Limit.oneB] do
        if (q.getArg! 3).isConstOf n then return some (n, ← mkAppOptM ``QL.t2_08 #[den, S, p])
    return none
  | (``QF.or, #[_, q, r]) =>
    if let some (n, h) ← path z q then return some (n, ← lem ``yes_left #[none, q, r, h])
    if let some (n, h) ← path z r then return some (n, ← lem ``yes_right #[none, q, r, h])
    return none
  | _ => return none
partial def rw_ (H : Hyps) (p : Expr) : M (Expr × Option Expr) := do
  let p ← qf p
  if let some (one, _, ψ, G) ← clsForm? p then
    for (one', χ, h) in H.nones do
      if one == one' then if ← withReducible (isDefEq ψ χ) then
        return (← mkQ ``QF.neg #[← Tm], some (← lem (if one then ``none_ctx1 else ``none_ctx2)
          (if one then #[none, H.e, ψ, G, h] else #[none, none, H.e, ψ, G, h])))
  let refl (q : Expr) (h : Option Expr) : M Expr := match h with | some h => pure h | none => lem ``imp_refl' #[H.e, q]
  if let some (t, h) ← atom? H p then
    if t then return (← Tm, some (← lem ``iff_T_of #[H.e, p, h])) else return (← mkQ ``QF.neg #[← Tm], some (← lem ``iff_F_of #[H.e, p, h]))
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) =>
    let (r, some h) ← rw_ H q | return (p, none)
    return (← mkQ ``QF.neg #[r], some (← lem ``impIff_neg #[H.e, q, r, h]))
  | (``QF.or, #[_, q, r]) =>
    let (a, h1) ← rw_ H q
    let (b, h2) ← rw_ H r
    if h1.isNone && h2.isNone then return (p, none)
    return (← mkQ ``QF.or #[a, b], some (← lem ``impIff_or #[H.e, q, a, r, b, ← refl q h1, ← refl r h2]))
  | (``QF.app2, #[_, _, _, _, f, x, y]) =>
    let to (l : Name) (z w : Expr) : M (Expr × Option Expr) := do
      return (← mkAppM ``QF.ident #[z, w], some (mkAppN (mkConst l) (names ++ #[S, H.n, H.e, H.all, z])))
    if f.isConstOf ``Limit.pairs then
      if y == ptB H.n then return ← to ``Limit.at_pairs_b x (ptA H.n)
      if x == ptA H.n then return ← to ``Limit.at_pairs_a y (ptB H.n)
    if f.isConstOf ``Limit.conv then
      if y == ptA H.n then return ← to ``Limit.at_conv_a x (ptB H.n)
      if x == ptB H.n then return ← to ``Limit.at_conv_b y (ptA H.n)
    unless f.isConstOf ``Limit.onePair do return (p, none)
    let q ← mkAppM ``QF.and #[← mkAppM ``QF.app1 #[mkConst ``Limit.oneA, x], ← mkAppM ``QF.app1 #[mkConst ``Limit.oneB, y]]
    return (q, some (mkAppN (mkConst ``Limit.at_onePair) (names ++ #[S, H.n, H.e, H.facts, x, y])))
  | (``QF.all, #[_, τ, f]) =>
    withLocalDeclD `z (mkApp den τ) fun z => do
      let b := beta1 f z
      if (← whnfR τ).isConstOf ``Ty.ind then
        if let some (n, h) ← path z b then
          let d := if n == ``Limit.oneA then ptA (mkConst ``Nat.zero) else ptB (mkConst ``Nat.zero)
          let B ← mkLambdaFVars #[z] b
          let id := mkAppN (mkConst ``QF.ident) #[den, τ, z, d]
          let m ← withLocalDeclD `x (mkApp den τ) fun x => mono τ z d id false x (b.replaceFVar z x)
          let eq := mkAppN (mkConst (if n == ``Limit.oneA then ``Limit.at_oneA_eq else ``Limit.at_oneB_eq)) (names ++ #[S, H.n, H.e, H.facts])
          return ((mkApp B d).headBeta, some (mkAppN (mkConst ``Limit.one_point) #[den, S, H.e, ← withLocalDeclD `y (mkApp den τ) fun y => do
            mkLambdaFVars #[y] (← mkAppM ``QF.app1 #[mkConst n, y]), B, d, eq, ← mkLambdaFVars #[z] h, ← mkLambdaFVars #[z] m]))
      let (b', some h) ← rw_ H b | return (p, none)
      let f' ← mkLambdaFVars #[z] b'
      return (← mkQ ``QF.all #[τ, f'], some (← lem ``impIff_all #[τ, H.e, ← mkLambdaFVars #[z] b, f', ← mkLambdaFVars #[z] h]))
  | _ => return (p, none)
/-- p with `x ∈ {a₀}` for `x = a₀`, and the same for b₀: matrices, which `rw_` turns into identities -/
partial def classes (H : Hyps) (p : Expr) : M (Expr × Option Expr) := do
  let p ← qf p
  let refl (q : Expr) (h : Option Expr) : M Expr := match h with | some h => pure h | none => lem ``imp_refl' #[H.e, q]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) =>
    let (r, some h) ← classes H q | return (p, none)
    return (← mkQ ``QF.neg #[r], some (← lem ``impIff_neg #[H.e, q, r, h]))
  | (``QF.or, #[_, q, r]) =>
    let (q', h1) ← classes H q
    let (r', h2) ← classes H r
    if h1.isNone && h2.isNone then return (p, none)
    return (← mkQ ``QF.or #[q', r'], some (← lem ``impIff_or #[H.e, q, q', r, r', ← refl q h1, ← refl r h2]))
  | (``QF.all, #[_, τ, f]) =>
    let zero := mkConst ``Nat.zero
    if (← Absent.kind? τ) == some .C then
      let x? ← withLocalDeclD `φ (mkApp den τ) fun φ => do
        let (``QF.or, #[_, q, r]) := (← qf (beta1 f φ)).getAppFnArgs | return none
        let (``QF.neg, #[_, q]) := (← qf q).getAppFnArgs | return none
        let q ← qf q; let r ← qf r
        unless q.isAppOf ``QF.app1 && r.isAppOf ``QF.app1 && q.getArg! 3 == φ && r.getArg! 3 == φ do return none
        return some (q.getArg! 4, r.getArg! 4)
      if let some (x, y) := x? then
        for (d, n, l) in [(ptA zero, ``Limit.oneA, ``Limit.at_is_a), (ptB zero, ``Limit.oneB, ``Limit.at_is_b)] do
          if y == d then return (← mkAppM ``QF.app1 #[mkConst n, x],
            some (mkAppN (mkConst l) (names ++ #[S, H.n, H.e, H.facts, (← read).low.get!, x])))
    withLocalDeclD `z (mkApp den τ) fun z => do
      let b := beta1 f z
      let (b', some h) ← classes H b | return (p, none)
      let f' ← mkLambdaFVars #[z] b'
      return (← mkQ ``QF.all #[τ, f'], some (← lem ``impIff_all #[τ, H.e, ← mkLambdaFVars #[z] b, f', ← mkLambdaFVars #[z] h]))
  | _ => return (p, none)
/-- how many contexts of classes and relations are left in p -/
partial def contexts (p : Expr) : M Nat := do
  let p ← qf p
  let one := if (← clsForm? p).isSome then 1 else 0
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => return one + (← contexts q)
  | (``QF.or, #[_, q, r]) => return one + (← contexts q) + (← contexts r)
  | (``QF.all, #[_, τ, f]) => return one + (← withLocalDeclD `z (mkApp den τ) fun z => contexts (beta1 f z))
  | _ => return one
/-- p simplified by the facts and by `norm`, in turn: r with a proof of e ⊃ (p ≡ r) -/
partial def simp_ (H : Hyps) (p : Expr) (rounds : Nat := 4) : M (Expr × Expr) := do
  let (r, h) ← settle H p rounds
  let n ← contexts r
  if n == 0 then return (r, h)
  -- a function in which an individual is identified with a₀ or b₀ is given, but not as it is written
  let (q, some h1) ← classes H r | return (r, h)
  let (q, some h2) ← norm q | return (r, h)
  unless (← contexts q) < n do return (r, h)
  let (s, h3) ← simp_ H q rounds
  return (s, ← mkAppM ``qimpIffTrans #[← mkAppM ``qimpIffTrans #[h, ← mkAppM ``qimpIffTransR #[h1, h2]], h3])
where settle (H : Hyps) (p : Expr) (rounds : Nat) : M (Expr × Expr) := do
  let (q, h) ← rw_ H p
  let (r, k) ← norm q
  let h1 ← match h with | some h => pure h | none => lem ``imp_refl' #[H.e, p]
  let h2 ← match k with | some k => mkAppM ``qimpIffTransR #[h1, k] | none => pure h1
  if rounds == 0 || (h.isNone && k.isNone) then return (r, h2)
  let (s, h3) ← settle H r (rounds - 1)
  return (s, ← mkAppM ``qimpIffTrans #[h2, h3])
def refl_ (q : Expr) : M Expr := lem ``iff_refl' #[q]
def points (H : Hyps) : Array Expr := #[ptC, ptA H.n, ptB H.n]
mutual
partial def yes (H : Hyps) (vars : Array Expr) (p : Expr) (fuel : Nat) : M Expr := do
  let p ← qf p
  if isT p then return ← lem ``yes_T #[H.e, p, ← lem ``T_thm #[]]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => no H vars q fuel
  | (``QF.or, #[_, q, r]) =>
    if ← withReducible (isDefEq (← mkQ ``QF.neg #[r]) q) then return ← lem ``yes_T #[H.e, p, ← mkAppOptM ``QL.t2_08 #[den, S, r]]
    try return ← lem ``yes_left #[H.e, q, r, ← yes H vars q fuel] catch _ => lem ``yes_right #[H.e, q, r, ← yes H vars r fuel]
  | (``QF.all, #[_, τ, f]) =>
    withLocalDeclD `z (mkApp den τ) fun z => do
      let q := beta1 f z
      lem ``yes_all #[H.e, τ, ← mkLambdaFVars #[z] q, ← mkLambdaFVars #[z] (← yes H (vars.push z) q fuel)]
  | _ => throwError "open: {p}"
partial def no (H : Hyps) (vars : Array Expr) (p : Expr) (fuel : Nat) : M Expr := do
  let p ← qf p
  if isF p then return ← lem ``yes_T #[H.e, ← mkQ ``QF.neg #[p], ← lem ``no_neg' #[]]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => lem ``no_neg #[H.e, q, ← yes H vars q fuel]
  | (``QF.or, #[_, q, r]) => lem ``no_or #[H.e, q, r, ← no H vars q fuel, ← no H vars r fuel]
  | (``QF.all, #[_, τ, f]) =>
    if fuel == 0 then throwError "open: {p}"
    let given := match ← Absent.kind? τ with
      | some .I => points H
      | some .C => #[mkConst ``Limit.false1, mkConst ``Limit.true1]
      | some .R => #[mkConst ``Limit.false2, mkConst ``Limit.true2]
      | none => #[]
    for d in vars.reverse ++ given do
      unless ← isDefEq (← inferType d) (mkApp den τ) do continue
      try
        let q := beta1 f d
        let (r, h) ← simp_ H q
        let m ← no H vars r (fuel - 1)
        return ← lem ``no_all #[H.e, τ, f, d, ← lem ``no_from #[H.e, q, r, r, h, ← refl_ r, m]]
      catch _ => pure ()
    throwError "open: {p}"
  | _ => throwError "open: {p}"
end
/-- p simplified, and then `yes` or `no` -/
def decide_ (H : Hyps) (pos : Bool) (p : Expr) (fuel : Nat) : M Expr := do
  let (r, h) ← simp_ H p
  if pos then lem ``yes_from #[H.e, p, r, r, h, ← refl_ r, ← yes H #[] r fuel] else lem ``no_from #[H.e, p, r, r, h, ← refl_ r, ← no H #[] r fuel]
/-- `facts n` itself for e -/
def only (n : Expr) : M Hyps := do
  let e := mkApp (mkConst ``Limit.facts) n
  let h ← mkAppOptM ``QL.t2_08 #[den, S, e]
  return ⟨e, n, mkAppN (mkConst ``Limit.at_facts0) (names ++ #[S, n, e, h]), h, #[]⟩
/-- a proof that no predicative function has the values of ψ -/
def none? (one : Bool) (ψ : Expr) : M (Option Expr) := do
  let zero := mkConst ``Nat.zero
  let H0 ← only zero
  let try_ (f : Expr → Expr) : M (Option (Expr × Expr)) := do
    try
      let k ← decide_ H0 false (f ptC) 2
      let h ← withLocalDeclD `n (mkConst ``Nat) fun n => do mkLambdaFVars #[n] (← decide_ (← only n) true (f (ptA n)) 2)
      return some (h, k)
    catch _ => return none
  if one then
    let some (h, k) ← try_ fun x => (mkApp ψ x).headBeta | return none
    return some (mkAppN (mkConst ``Limit.none1) #[ψ, h, k])
  for w in points H0 do
    if let some (h, k) ← try_ fun x => (mkApp2 ψ x w).headBeta then return some (mkAppN (mkConst ``Limit.none2_left) #[ψ, w, h, k])
    if let some (h, k) ← try_ fun x => (mkApp2 ψ w x).headBeta then return some (mkAppN (mkConst ``Limit.none2_right) #[ψ, w, h, k])
  return none
/-- the defining functions met in p, no variable bound outside them occurring -/
partial def collect (acc : IO.Ref (Array (Bool × Expr))) (p : Expr) : M Unit := do
  let p ← qf p
  if let some (one, _, ψ, _) ← clsForm? p then
    unless ψ.hasFVar || (← acc.get).any (fun (o, χ) => o == one && χ == ψ) do acc.modify (·.push (one, ψ))
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => collect acc q
  | (``QF.or, #[_, q, r]) => collect acc q; collect acc r
  | (``QF.all, #[_, τ, f]) => withLocalDeclD `z (mkApp den τ) fun z => collect acc (beta1 f z)
  | _ => return
def refuteAt (p : Expr) : MetaM (Expr × Expr × Expr) := do
  let hS := mkApp2 (mkConst ``low_built) den (mkConst ``Bool.false)
  let act : M (Expr × Expr × Expr) := do
    let H0 ← only (mkConst ``Nat.zero)
    let (p2, h1) ← simp_ H0 p
    let acc ← IO.mkRef #[]
    collect acc p2
    let mut e := H0.e
    let mut he := mkApp (mkConst ``Limit.facts_true) (mkConst ``Nat.zero)
    let mut H := H0
    for (one, ψ) in ← acc.get do
      let some v ← none? one ψ | continue
      let f ← do
        let t ← inferType v
        pure t.appArg!.appArg!
      let e' ← mkQ ``QF.and #[e, f]
      he := mkAppN (mkConst ``TStruct.valid_and) #[mkConst ``Limit.struct, e, f, he, v]
      let id ← mkAppOptM ``QL.t2_08 #[den, S, e']
      let l ← lem ``left_of #[e', e, f, id]
      let nones ← H.nones.mapM fun (o, χ, h) => return (o, χ, ← mkAppM ``qsyl #[l, h])
      H := ⟨e', H.n, ← mkAppM ``qsyl #[l, H.facts], ← mkAppM ``qsyl #[l, H.all], nones.push (one, ψ, ← lem ``right_of #[e', e, f, id])⟩
      e := e'
    if H.nones.isEmpty then throwError "no function left out: {p2}"
    let k ← decide_ H false p2 3
    -- e ⊃ ∼p from e ⊃ ∼p2
    let toFacts (h : Expr) : M Expr := mkAppM ``qsyl #[H.all, h]
    return (e, he, ← lem ``no_from #[e, p, p2, p2, ← toFacts h1, ← refl_ p2, k])
  let (r, _) ← (act.run { V := den, S := S, low := some hS, q := mkConst ``Bool.false, tidy := true, value := fun τ => return (← Absent.kind? τ).map fun
    | .I => ptC | .C => mkConst ``Limit.false1 | .R => mkConst ``Limit.false2 }).run {}
  return r
def candidates (t : Expr) : MetaM (List (String × Expr)) := do
  if t.isAppOf ``QF then
    let p := mkApp3 (mkConst ``QF.atom) den (toExpr "p") (mkApp (mkConst ``List.nil [.zero]) (mkApp den (mkConst ``Ty.ind)))
    return [("F", p), ("T", mkApp2 (mkConst ``QF.neg) den p)]
  if t.isApp && t.appFn! == den then
    let z := mkConst ``Nat.zero
    match ← Absent.kind? t.appArg! with
    | some .I => return [("a", ptA z), ("b", ptB z), ("c", ptC)]
    | some .C => return [("V", mkConst ``Limit.true1), ("{b}", mkConst ``Limit.oneB), ("Λ", mkConst ``Limit.false1), ("{a}", mkConst ``Limit.oneA)]
    | some .R => return [("R", mkConst ``Limit.pairs), ("Cnv‘R", mkConst ``Limit.conv), ("V", mkConst ``Limit.true2), ("a to b", mkConst ``Limit.onePair), ("Λ", mkConst ``Limit.false2)]
    | none => throwError "a letter not treated: {t}"
  if ← isProp t then return [("", ← premiss t)]
  throwError "a letter not treated: {t}"
/-- the statement that the proposition fails for variables for predicative functions, in every system that meets `cond`, and its
    proof, from the program at_ for one choice of values; and that choice -/
partial def failsBy (c : Name) (den S : Expr) (cond refute : Name) (candidates : Expr → MetaM (List (String × Expr)))
    (at_ : Expr → MetaM (Expr × Expr × Expr)) (tries : Nat) : MetaM (String × Expr × Expr) :=
  -- the search counts its own steps, below: so many for one choice of values, and so many for all
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
  let tries ← IO.mkRef tries
  let stop ← IO.mkRef ((← IO.getNumHeartbeats) + 400000000)
  let first ← IO.mkRef ""
  let hopeless ← IO.mkRef false
  -- `free`: how many letters may have another value than the usual one, the universal class or relation; none: all of them
  let rec go (free : Option Nat) (ty : Expr) (names : List String) (vals : Array Expr) : MetaM (Option (List String × Array Expr × Expr × Expr × Expr)) := do
    if ty.isForall then
      let cs ← candidates ty.bindingDomain!
      let usual := if cs.any (·.1 == "V") then "V" else (cs.head?.map (·.1)).getD ""
      for (n, v) in cs do
        let some free ← pure (match free with
          | none => some none
          | some k => if n == usual then some (some k) else if k == 0 then none else some (some (k - 1))) | continue
        if let some r ← go free (ty.bindingBody!.instantiate1 v) (if n == "" then names else n :: names) (vals.push v) then return some r
      return none
    if (← hopeless.get) || (← tries.get) == 0 || (← IO.getNumHeartbeats) > (← stop.get) then return none
    tries.modify (· - 1)
    tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000000 }) <| withCurrHeartbeats do
        let (e, he, h) ← at_ ty.headBeta.appArg!
        return some (names.reverse, vals, e, he, h)) fun ex => do
      let why ← ex.toMessageData.toString
      if (← first.get) == "" then first.set why
      if why == "nothing absent" then hopeless.set true
      return none
  let ty ← statement c .pred den S
  -- the values in their order, as far as the steps go; and then, for propositions with many letters, those with one letter unusual
  let found ← match ← go none ty [] #[] with
    | some r => pure (some r)
    | none => do
      tries.set 40
      stop.set ((← IO.getNumHeartbeats) + 200000000)
      go (some 1) ty [] #[]
  let some (names, vals, e, he, h) := found | throwError "nothing found: {← first.get}"
  let famTy := mkForall `x .default (mkConst ``Ty) (mkSort 1)
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  let (ty, pf) ← withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp2 (mkConst cond) V (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => do mkForallFVars #[V] (← statement c .pred V (mkApp Sf V))
      withLocalDeclD `h all fun hh => do
        let mut t := all.bindingBody!.instantiate1 den
        let mut q := mkApp hh den
        for v in vals do
          let v ← if ← isProp t.bindingDomain! then premiss t.bindingDomain! else pure v
          q := mkApp q v
          t := t.bindingBody!.instantiate1 v
        let no := mkAppN (mkConst refute) #[mkApp Sf den, mkApp hS den, e, t.headBeta.appArg!, he, h, q]
        return (← mkForallFVars #[Sf, hS] (mkApp (mkConst ``Not) all), ← mkLambdaFVars #[Sf, hS, hh] no)
  return (", ".intercalate names, ty, pf)
end LimitR
/-- it fails where predicative functions of functions are matrices -/
def Absent.fails (c : Name) : MetaM (String × Expr × Expr) :=
  LimitR.failsBy c Absent.den (mkApp2 (mkConst ``sysBuilt) Absent.den (mkConst ``Bool.false)) ``MatricesOnly ``Entries.refute Absent.candidates Absent.refuteAt 400
/-- it fails where predicative functions of individuals are matrices -/
def LimitR.fails (c : Name) : MetaM (String × Expr × Expr) :=
  LimitR.failsBy c LimitR.den LimitR.S ``MatrixIndividuals ``Limit.refute LimitR.candidates LimitR.refuteAt 700
/-- the proof that a proposition fails for predicative letters where a predicative function of functions is a matrix -/
elab "failsWithMatrices% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, _, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| Absent.fails n
  return pf
/-- the proof that a proposition fails for predicative letters where a predicative function of individuals is a matrix -/
elab "failsForIndividuals% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, _, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| LimitR.fails n
  return pf
end SpareRed

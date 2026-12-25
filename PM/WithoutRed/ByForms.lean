import PM.WithoutRed.FormLemmas
import PM.WithoutRed.Guided
/-!
  Meta code: `byForms% hS [f₁, f₂, …] n` proves a theorem of a system S that is as the third reading asks, hS being the proof of `Presupposes .presupposed S`
  (docs/REDUCIBILITY_MAP_RELATIONS.md). It is not part of any argument: it builds a proof term, and Lean's kernel checks it.

  PM's signs for classes and relations, of any kind, are replaced one by one by what they come to for letters, with the lemmas of PM/WithoutRed/AnyKind.lean and
  PM/WithoutRed/FormLemmas.lean (`norm`). For a class or a relation given by a formula ψ, the program looks for the proof that some predicative function has the values of ψ
  (`given`): it finds one where the third reading grants the formula. Then ψ is put for the letter (`under`). If it finds none, the letter remains, as
  an apparent variable. What is left is a formula in which letters are applied to letters. It has to follow from the theorems f, and what is known of identity, by
  ✱1 to ✱11 (`tableau`, PM/WithoutRed/Tableau.lean, with at most n steps).
-/
namespace SpareRed
open Lean Meta Elab Term PM PM.WithoutRed PM.WithoutRed.AnyKind
namespace ByForms
structure Ctx where
  loud : Bool := false
  V : Expr
  S : Expr
  hS : Expr
  low : Expr
  /-- another way to the proof that a formula of one or two individuals is given, if there is one -/
  more : Option (Expr → Nat → MetaM Expr) := none
structure St where
  given : Std.HashMap Expr (Option Expr) := {}
abbrev FM := ReaderT Ctx (StateRefT St MetaM)
/-- a kind by its constructors -/
partial def kindForm (k : Expr) : MetaM Expr := do
  let k ← whnfR k
  match k.getAppFnArgs with
  | (``PM.Arg.ind, #[a]) => return mkApp (mkConst ``PM.Arg.ind) (← Tableau.tyForm a)
  | (``PM.Arg.cls, #[k]) => return mkApp (mkConst ``PM.Arg.cls) (← kindForm k)
  | (``PM.Arg.rel, #[k, l]) => return mkApp2 (mkConst ``PM.Arg.rel) (← kindForm k) (← kindForm l)
  | _ => throwError "not a kind: {k}"
def isInd (k : Expr) : Bool := k.isAppOf ``PM.Arg.ind
/-- the type of the letters of a kind -/
partial def tyOf (k : Expr) : Expr := match k.getAppFnArgs with
  | (``PM.Arg.ind, #[a]) => a
  | (``PM.Arg.cls, #[k]) => mkApp2 (mkConst ``Ty.fn1) (tyOf k) (mkRawNatLit 0)
  | (``PM.Arg.rel, #[k, l]) => mkApp3 (mkConst ``Ty.fn2) (tyOf k) (tyOf l) (mkRawNatLit 0)
  | _ => k
def funInst (k : Expr) : Expr := match k.getAppFnArgs with
  | (``PM.Arg.cls, #[k]) => mkApp (mkConst ``AnyKind.Fun.cls) k
  | (``PM.Arg.rel, #[k, l]) => mkApp2 (mkConst ``AnyKind.Fun.rel) k l
  | _ => k
def lem (n : Name) (args : Array Expr) : FM Expr := do
  let c ← read
  return mkAppN (mkConst n) (#[c.V, c.S] ++ args)
def lt (k θ : Expr) : FM Expr := do
  let c ← read
  return if isInd k then θ else mkApp3 (mkConst ``PM.Arg.app) c.V k θ
def withLetter {α} (k : Expr) (f : Expr → FM α) : FM α := do withLocalDeclD `t (mkApp (← read).V (tyOf k)) f
/-- an individual without the sign of its kind -/
partial def bareInd (X : Expr) : Expr := if X.isAppOfArity ``PM.Arg.app 3 then bareInd X.appArg! else X
/-- the letter that a symbol is -/
def letter? (k X : Expr) : MetaM (Option Expr) := do
  let X := X.headBeta
  if isInd k then return some (bareInd X)
  if X.isAppOfArity ``PM.Arg.app 3 then return some X.appArg!
  if isInd k then return some X
  let X := X.eta
  if X.isAppOfArity ``PM.Arg.app 3 then return some X.appArg! else return none
/-- a letter of the kind k applied to letters -/
def applied (k φ : Expr) (xs : Array Expr) : FM Expr := do
  let V := (← read).V
  match k.getAppFnArgs with
  | (``PM.Arg.cls, #[m]) => if isInd m then return mkAppN (mkConst ``QF.app1) #[V, tyOf m, mkRawNatLit 0, φ, xs[0]!]
  | (``PM.Arg.rel, #[m, n]) => if isInd m && isInd n then return mkAppN (mkConst ``QF.app2) #[V, tyOf m, tyOf n, mkRawNatLit 0, φ, xs[0]!, xs[1]!]
  | _ => pure ()
  let ks := k.getAppArgs
  return mkAppN (mkApp3 (mkConst ``PM.Arg.app) V k φ) (← (ks.zip xs).mapM fun (k, x) => lt k x)
def mkIff (p q : Expr) : FM Expr := return mkApp3 (mkConst ``QF.iff) (← read).V p q
def mkImp (p q : Expr) : FM Expr := return mkApp3 (mkConst ``QF.imp) (← read).V p q
def mkAll (k t b : Expr) : FM Expr := return mkApp3 (mkConst ``QF.all) (← read).V (tyOf k) (← mkLambdaFVars #[t] b)
def mkEx (k t b : Expr) : FM Expr := return mkApp3 (mkConst ``QF.ex) (← read).V (tyOf k) (← mkLambdaFVars #[t] b)
/-- `ψ ≡ b`, in letters, for a function ψ of letters and a letter b of the kind k -/
def values (k ψ b : Expr) : FM Expr := do
  match k.getAppFnArgs with
  | (``PM.Arg.cls, #[m]) => withLetter m fun t => do mkAll m t (← mkIff (beta1 ψ t) (← applied k b #[t]))
  | (``PM.Arg.rel, #[m, n]) => withLetter m fun t => withLetter n fun u => do mkAll m t (← mkAll n u (← mkIff (mkAppN ψ #[t, u]).headBeta (← applied k b #[t, u])))
  | _ => throwError "no function: {k}"
/-- the function whose letters are b' -/
def letterFn (k b : Expr) : FM Expr := do
  match k.getAppFnArgs with
  | (``PM.Arg.cls, #[m]) => withLetter m fun t => do mkLambdaFVars #[t] (← applied k b #[t])
  | (``PM.Arg.rel, #[m, n]) => withLetter m fun t => withLetter n fun u => do mkLambdaFVars #[t, u] (← applied k b #[t, u])
  | _ => throwError "no function: {k}"
/-- what a formula in letters is an application of -/
def atom? (p : Expr) : Option (Expr × Array Expr × Array Expr) := -- the letter applied, the kinds of its arguments, the letters they are
  let arg (k X : Expr) := if X.isAppOfArity ``PM.Arg.app 3 && !isInd k then X.appArg! else X
  match p.getAppFnArgs with
  | (``QF.app1, #[_, a, _, f, x]) => some (f, #[mkApp (mkConst ``PM.Arg.ind) a], #[x])
  | (``QF.app2, #[_, a, b, _, f, x, y]) => some (f, #[mkApp (mkConst ``PM.Arg.ind) a, mkApp (mkConst ``PM.Arg.ind) b], #[x, y])
  | (``PM.Arg.app, #[_, k, f, x]) => if k.isAppOf ``PM.Arg.cls then some (f, #[k.appArg!], #[arg k.appArg! x]) else none
  | (``PM.Arg.app, #[_, k, f, x, y]) => if k.isAppOf ``PM.Arg.rel then some (f, k.getAppArgs, #[arg (k.getArg! 0) x, arg (k.getArg! 1) y]) else none
  | _ => none

/-- whether z occurs in p only as an argument of a letter, under `(∃y)` and beside conditions without z -/
partial def argOnly (z p : Expr) : Bool :=
  match p.getAppFnArgs with
  | (``QF.ex, #[_, _, .lam _ _ q _]) => argOnly z q
  | (``QF.and, #[_, q, r]) => if !q.containsFVar z.fvarId! then argOnly z r else !r.containsFVar z.fvarId! && argOnly z q
  | _ => match atom? p with
    | some (f, _, xs) => f != z && xs.contains z
    | none => false
/-- H being `values k ψ b`, and ψ a function of letters: a formula p' without b, and a proof of `H ⊃ (p ≡ p')` -/
partial def under (k ψ b H p : Expr) : FM (Expr × Expr) := do
  let V := (← read).V
  if !p.containsFVar b.fvarId! then return (p, ← lem ``AnyKind.un_refl #[H, p])
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => let (q', h) ← under k ψ b H q; return (mkApp2 (mkConst ``QF.neg) V q', ← lem ``AnyKind.un_neg #[H, q, q', h])
  | (``QF.or, #[_, q, r]) => two ``QF.or ``AnyKind.un_or q r
  | (``QF.and, #[_, q, r]) => two ``QF.and ``AnyKind.un_and q r
  | (``QF.imp, #[_, q, r]) => two ``QF.imp ``AnyKind.un_imp q r
  | (``QF.iff, #[_, q, r]) => two ``QF.iff ``AnyKind.un_iff q r
  | (``QF.all, #[_, τ, f]) => bind ``QF.all ``AnyKind.un_all τ f
  | (``QF.ex, #[_, τ, f]) => bind ``QF.ex ``AnyKind.un_ex τ f
  | _ =>
    let some (f, ks, xs) := atom? p | throwError "under: {p}"
    if f == b then
      let p' := (mkAppN ψ xs).headBeta
      let g ← letterFn k b
      let h ← match xs with
        | #[x] => lem ``AnyKind.at1 #[tyOf ks[0]!, ψ, g, x]
        | _ => lem ``AnyKind.at2 #[tyOf ks[0]!, tyOf ks[1]!, ψ, g, xs[0]!, xs[1]!]
      return (p', h)
    -- b is an argument
    let i := if xs[0]! == b then 0 else 1
    unless xs[i]! == b do throwError "under: {p}"
    let fk := if ks.size == 1 then mkApp (mkConst ``PM.Arg.cls) ks[0]! else mkApp2 (mkConst ``PM.Arg.rel) ks[0]! ks[1]!
    -- p with another letter c for b here, and the proof of `Same k (app k c) b ⊃ (p(b) ≡ p(c))`
    let put (c : Expr) : FM Expr := applied fk f (xs.set! i c)
    let swap (c b : Expr) : FM Expr := do
      if ks.size == 1 then lem ``AnyKind.app_un1 #[k, funInst k, f, c, b]
      else if i == 0 then lem ``AnyKind.app2_un1 #[k, ks[1]!, funInst k, f, c, b, ← lt ks[1]! xs[1]!]
      else lem ``AnyKind.app2_un2 #[ks[0]!, k, funInst k, f, ← lt ks[0]! xs[0]!, c, b]
    let r ← match ← asLetter? k ψ with
      | some c => pure (← put c, ← swap c b)
      | none => withLetter k fun c => do
        let N ← mkLambdaFVars #[b] H
        let g ← mkLambdaFVars #[c] (← put c)
        let Hc := beta1 N c
        -- b and c both have the values ψ
        let e ← match k.getAppFnArgs with
          | (``PM.Arg.cls, #[m]) => lem ``AnyKind.both1 #[tyOf m, ψ, ← letterFn k b, ← letterFn k c]
          | (``PM.Arg.rel, #[m, n]) => lem ``AnyKind.both2 #[tyOf m, tyOf n, ψ, ← letterFn k b, ← letterFn k c]
          | _ => throwError "under"
        let E ← values k (← letterFn k b) c
        let h ← lem ``AnyKind.two_same #[H, Hc, E, p, ← put c, e, ← swap b c]
        pure (← mkEx k c (mkApp3 (mkConst ``QF.and) V Hc (← put c)), ← lem ``AnyKind.un_arg #[tyOf k, N, g, b, ← mkLambdaFVars #[c] h])
    if r.1.containsFVar b.fvarId! then
      let (p', h') ← under k ψ b H r.1
      return (p', ← lem ``AnyKind.un_trans #[H, p, r.1, p', r.2, h'])
    return r
where
  two (c l : Name) (q r : Expr) : FM (Expr × Expr) := do
    let (q', h) ← under k ψ b H q
    let (r', h') ← under k ψ b H r
    return (mkApp3 (mkConst c) (← read).V q' r', ← lem l #[H, q, q', r, r', h, h'])
  bind (c l : Name) (τ f : Expr) : FM (Expr × Expr) := do
    withLocalDeclD `z (mkApp (← read).V τ) fun z => do
      let (q, h) ← under k ψ b H (beta1 f z)
      let f' ← mkLambdaFVars #[z] q
      return (mkApp3 (mkConst c) (← read).V τ f', ← lem l #[τ, H, f, f', ← mkLambdaFVars #[z] h])
  asLetter? (k ψ : Expr) : FM (Option Expr) := do
    match k.getAppFnArgs, ψ with
    | (``PM.Arg.cls, #[_]), .lam _ _ q _ =>
      let some (f, _, #[x]) := atom? q | return none
      return if x == .bvar 0 && !f.hasLooseBVars then some f else none
    | (``PM.Arg.rel, #[_, _]), .lam _ _ (.lam _ _ q _) _ =>
      let some (f, _, #[x, y]) := atom? q | return none
      return if x == .bvar 1 && y == .bvar 0 && !f.hasLooseBVars then some f else none
    | _, _ => return none

/-- a formula as a `Frm`, the places being the variables Γ, the last one bound first -/
partial def reify (V : Expr) (Γ : List (Expr × Expr)) (p : Expr) : MetaM Expr := do
  let types ← mkListLit (mkConst ``Ty) (Γ.map (·.2))
  let rec place (Γ : List (Expr × Expr)) (x : Expr) : MetaM (Option Expr) := do
    match Γ with
    | [] => return none
    | (y, τ) :: Γ =>
      let rest ← mkListLit (mkConst ``Ty) (Γ.map (·.2))
      if x == y then return some (mkApp2 (mkConst ``PM.WithoutRed.Place.z) τ rest)
      let some e ← place Γ x | return none
      let a := (Γ.find? (·.1 == x)).get!.2
      return some (mkApp4 (mkConst ``PM.WithoutRed.Place.s) τ a rest e)
  let term (a x : Expr) : MetaM Expr := do
    let x ← whnfR x
    match ← place Γ x with
    | some e => return mkApp4 (mkConst ``PM.WithoutRed.Term.place) V types a e
    | none =>
      if Γ.any fun (y, _) => x.containsFVar y.fvarId! then throwError "no term: {x}"
      return mkApp4 (mkConst ``PM.WithoutRed.Term.var) V types a x
  let p ← qf p
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => return mkApp3 (mkConst ``Frm.neg) V types (← reify V Γ q)
  | (``QF.or, #[_, q, r]) => return mkApp4 (mkConst ``Frm.or) V types (← reify V Γ q) (← reify V Γ r)
  | (``QF.all, #[_, τ, f]) =>
    let τ ← Tableau.tyForm τ
    withLocalDeclD `z (mkApp V τ) fun z => do
      return mkApp4 (mkConst ``Frm.all) V types τ (← reify V ((z, τ) :: Γ) (beta1 f z))
  | (``QF.app1, #[_, a, n, f, x]) =>
    let a ← Tableau.tyForm a
    let F ← Tableau.tyForm (mkApp2 (mkConst ``Ty.fn1) a n)
    return mkAppN (mkConst ``Frm.app1) #[V, types, a, F.appArg!, ← term F f, ← term a x]
  | (``QF.app2, #[_, a, b, n, f, x, y]) =>
    let a ← Tableau.tyForm a; let b ← Tableau.tyForm b
    let F ← Tableau.tyForm (mkApp3 (mkConst ``Ty.fn2) a b n)
    return mkAppN (mkConst ``Frm.app2) #[V, types, a, b, F.appArg!, ← term F f, ← term a x, ← term b y]
  | (``QF.atom, #[_, P, xs]) =>
    unless (← whnfR xs).isAppOf ``List.nil do throwError "an elementary proposition with terms"
    return mkApp4 (mkConst ``Frm.atom) V types P (← mkListLit (← mkAppM ``PM.WithoutRed.Term #[V, types, mkConst ``Ty.ind]) [])
  | _ => throwError "reify: {p}"
/-- ψ given, by the formula written out: `none` where the third reading does not grant it -/
def repFrm (c : Ctx) (ψ : Expr) (two : Bool) (a b : Expr) : MetaM Expr := do
  let (A, thm) ← if two then withLocalDeclD `x (mkApp c.V a) fun x => withLocalDeclD `y (mkApp c.V b) fun y => do
      pure (← reify c.V [(x, a), (y, b)] (mkAppN ψ #[x, y]).headBeta, ``rep2_frm)
    else withLocalDeclD `x (mkApp c.V a) fun x => do pure (← reify c.V [(x, a)] (beta1 ψ x), ``rep1_frm)
  let w := Lean.mkConst ``Apparent.presupposed
  let pf := mkAppN (mkConst thm) (if two then #[c.V, c.S, a, b, w, c.hS, A] else #[c.V, c.S, a, w, c.hS, A])
  let .forallE _ d _ _ ← whnfR (← inferType pf) | throwError "repFrm"
  let ok := d.appFn!.appArg!
  unless (← withDefault (whnf ok)).isConstOf ``Bool.true do throwError "not granted: {ψ}"
  return mkApp pf (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))
/-- `Rep1 S ψ` or `Rep2 S ψ` for a function ψ of letters -/
partial def repOf (k ψ : Expr) : FM Expr := do
  let c ← read
  let run (ψ : Expr) (two : Bool) (a b : Expr) : MetaM Expr := repFrm c ψ two a b
  let rec direct (ψ : Expr) : MetaM Expr := do
    match k.getAppFnArgs with
    | (``PM.Arg.cls, #[m]) =>
      let a := tyOf m
      try run ψ false a a catch e =>
        if let some f := c.more then if a.isConstOf ``Ty.ind then return ← f ψ 1
        -- an idle letter whose type presupposes more
        let mut tried : Array Expr := #[]
        let types := (ψ.foldConsts () fun _ _ => ()) |> fun _ => ψ
        let mut cands : Array Expr := #[]
        for t in (collectTypes types #[]) do unless cands.contains t do cands := cands.push t
        for t in cands do
          let t ← Tableau.tyForm t
          if tried.contains t || t.isConstOf ``Ty.ind then continue
          tried := tried.push t
          let some r ← observing? (do
            let two ← withLocalDeclD `x (mkApp c.V a) fun x => withLocalDeclD `w (mkApp c.V t) fun w => mkLambdaFVars #[x, w] (beta1 ψ x)
            let r ← run two true a t
            let (n, args) := match t.getAppFnArgs with
              | (``Ty.fn1, #[b, _]) => (``AnyKind.rep_idle1, #[b])
              | (_, xs) => (``AnyKind.rep_idle2, #[xs[0]!, xs[1]!])
            let ho ← mkDecideProof (← mkAppM ``LE.le #[mkApp (mkConst ``Ty.ord) t, mkApp (mkConst ``Ty.ord) a])
            let pf := mkAppN (mkConst n) (#[c.V, c.S, c.low, a] ++ args ++ #[ho, ψ, r])
            check pf
            return pf) | continue
          return r
        -- each part by itself
        let parts (q : Expr) : MetaM (Option (Name × Array Expr)) := do
          match q.getAppFnArgs with
          | (``QF.and, #[_, q, r]) => return some (``AnyKind.rep_and1, #[q, r])
          | (``QF.or, #[_, q, r]) => return some (``AnyKind.rep_or1, #[q, r])
          | (``QF.imp, #[_, q, r]) => return some (``AnyKind.rep_imp1, #[q, r])
          | (``QF.iff, #[_, q, r]) => return some (``AnyKind.rep_iff1, #[q, r])
          | (``QF.neg, #[_, q]) => return some (``AnyKind.rep_neg1, #[q])
          | _ => return none
        let split ← withLocalDeclD `x (mkApp c.V a) fun x => do
          let some (n, qs) ← parts (beta1 ψ x) | return none
          return some (n, ← qs.mapM fun q => mkLambdaFVars #[x] q)
        if let some (n, ψs) := split then
          let rs ← ψs.mapM direct
          return mkAppN (mkConst n) (#[c.V, c.S, c.low, a] ++ ψs ++ rs)
        throw e
    | (``PM.Arg.rel, #[m, n]) => try run ψ true (tyOf m) (tyOf n) catch e =>
        if let some f := c.more then if (tyOf m).isConstOf ``Ty.ind && (tyOf n).isConstOf ``Ty.ind then return ← f ψ 2
        throw e
    | _ => throwError "no function"
  -- identity of individuals: a letter is put for it
  if (ψ.find? (·.isConstOf ``AnyKind.EqI)).isSome then
    let I := mkApp3 (mkConst ``Ty.fn2) (mkConst ``Ty.ind) (mkConst ``Ty.ind) (mkRawNatLit 0)
    let ki := mkApp2 (mkConst ``PM.Arg.rel) (mkApp (mkConst ``PM.Arg.ind) (mkConst ``Ty.ind)) (mkApp (mkConst ``PM.Arg.ind) (mkConst ``Ty.ind))
    withLocalDeclD `i (mkApp c.V I) fun i => do
      let ψi := ψ.replace fun e => if e.isAppOfArity ``AnyKind.EqI 3 then
        some (mkAppN (mkConst ``QF.app2) #[c.V, mkConst ``Ty.ind, mkConst ``Ty.ind, mkRawNatLit 0, i, e.getArg! 1, e.getArg! 2]) else none
      let r ← direct ψi
      let eq := mkApp (mkConst ``AnyKind.EqI) c.V
      let eq ← withLocalDeclD `x (mkApp c.V (mkConst ``Ty.ind)) fun x => withLocalDeclD `y (mkApp c.V (mkConst ``Ty.ind)) fun y => mkLambdaFVars #[x, y] (mkApp2 eq x y)
      let H ← values ki eq i
      match k.getAppFnArgs with
      | (``PM.Arg.cls, #[m]) => withLetter m fun x => do
        let (_, h) ← under ki eq i H (beta1 ψi x)
        lem ``AnyKind.rep_eqI1 #[c.low, tyOf m, ψ, ← mkLambdaFVars #[i] ψi, ← mkLambdaFVars #[i] r, ← mkLambdaFVars #[i, x] h]
      | (_, xs) => withLetter xs[0]! fun x => withLetter xs[1]! fun y => do
        let (_, h) ← under ki eq i H (mkAppN ψi #[x, y]).headBeta
        lem ``AnyKind.rep_eqI2 #[c.low, tyOf xs[0]!, tyOf xs[1]!, ψ, ← mkLambdaFVars #[i] ψi, ← mkLambdaFVars #[i] r, ← mkLambdaFVars #[i, x, y] h]
  else direct ψ
where
  collectTypes (e : Expr) (acc : Array Expr) : Array Expr := match e with
    | .lam _ t b _ => collectTypes b (match t with | .app _ τ => acc.push τ | _ => acc)
    | .app f x => collectTypes x (collectTypes f acc)
    | .mdata _ b => collectTypes b acc
    | _ => acc

/-- that some letter of the kind k has the values ψ: `(∃b) . ψ ≡ b`; none if no proof is found -/
def given (k ψ : Expr) : FM (Option Expr) := do
  if let some r := (← get).given[ψ]? then return r
  let c ← read
  let r ← tryCatchRuntimeEx (do
    let r ← repOf k ψ
    -- ψ says the same of letters with the same values; `x`: the other argument, if there is one, comes first
    let regards (m : Expr) (at_ : Expr → Expr) : FM Expr :=
      withLetter m fun θ => withLetter m fun χ => do
        let H ← values m (← letterFn m θ) χ
        let (_, h) ← under m (← letterFn m θ) χ H (at_ χ)
        mkLambdaFVars #[θ, χ] h
    match k.getAppFnArgs with
    | (``PM.Arg.cls, #[m]) =>
      if isInd m then return some r
      return some (← lem ``AnyKind.given_c1 #[m, funInst m, ψ, r, ← regards m fun χ => beta1 ψ χ])
    | (``PM.Arg.rel, #[m, n]) =>
      let left := withLetter n fun η => do mkLambdaFVars #[η] (← regards m fun χ => (mkAppN ψ #[χ, η]).headBeta)
      let right := withLetter m fun η => do mkLambdaFVars #[η] (← regards n fun χ => (mkAppN ψ #[η, χ]).headBeta)
      match isInd m, isInd n with
      | true, true => return some r
      | false, true => return some (← lem ``AnyKind.given_r10 #[m, tyOf n, funInst m, ψ, r, ← left])
      | true, false => return some (← lem ``AnyKind.given_r01 #[n, tyOf m, funInst n, ψ, r, ← right])
      | false, false => return some (← lem ``AnyKind.given_r11 #[m, n, funInst m, funInst n, ψ, r, ← left, ← right])
    | _ => return none) fun e => do
    if (← read).loud then logInfo m!"not given: {ψ}\n{e.toMessageData}"
    return none
  discard <| pure c
  modify fun s => { s with given := s.given.insert ψ r }
  return r

/-- how a formula says that b has the values ψ: `ψt ≡ b!t`, the sides the other way round, `∼b!t`, or `b!t` -/
inductive Way where | straight | back | none_ | all_
deriving BEq
/-- `(t) . ψt ≡ b!t`, for the kind k of b and a formula p with a letter b: ψ, and how it is put -/
def valuesForm? (k b p : Expr) : FM (Option (Expr × Way)) := do
  let V := (← read).V
  let n := if k.isAppOf ``PM.Arg.cls then 1 else 2
  let rec go (p : Expr) (xs : Array Expr) (n : Nat) : FM (Option (Expr × Way)) := do
    match n with
    | 0 =>
      let is (q : Expr) : Bool := match atom? q with | some (f, _, ys) => f == b && ys == xs | none => false
      let Tm := mkApp (mkConst ``PM.WithoutRed.T) V
      if is p then return some (← mkLambdaFVars xs Tm, .all_)
      if p.isAppOf ``QF.neg && is p.appArg! then return some (← mkLambdaFVars xs (mkApp2 (mkConst ``QF.neg) V Tm), .none_)
      let (``QF.iff, #[_, l, r]) := p.getAppFnArgs | return none
      if is r && !l.containsFVar b.fvarId! then return some (← mkLambdaFVars xs l, .straight)
      if is l && !r.containsFVar b.fvarId! then return some (← mkLambdaFVars xs r, .back)
      return none
    | n + 1 =>
      let (``QF.all, #[_, τ, f]) := p.getAppFnArgs | return none
      withLocalDeclD `t (mkApp V τ) fun t => go (beta1 f t) (xs.push t) n
  go p #[] n
/-- the proof that `(t) . ψt ≡ b!t` is what such a formula H says -/
def valuesProof (k ψ b H : Expr) (w : Way) : FM Expr := do
  match w with
  | .straight => lem ``iff_refl' #[H]
  | .back =>
    let g ← letterFn k b
    match k.getAppFnArgs with
    | (``PM.Arg.cls, #[m]) => lem ``AnyKind.flip1 #[tyOf m, g, ψ]
    | (_, xs) => lem ``AnyKind.flip2 #[tyOf xs[0]!, tyOf xs[1]!, g, ψ]
  | _ =>
    let g ← letterFn k b
    let n := match w, args1 k with | .none_, true => ``AnyKind.none1 | .none_, false => ``AnyKind.none2 | _, true => ``AnyKind.every1 | _, false => ``AnyKind.every2
    match k.getAppFnArgs with
    | (``PM.Arg.cls, #[m]) => lem n #[tyOf m, g]
    | (_, xs) => lem n #[tyOf xs[0]!, tyOf xs[1]!, g]
where args1 (k : Expr) : Bool := k.isAppOf ``PM.Arg.cls
/-- the kind k of `Arg.el k` -/
def kindOfEl (el : Expr) : Option Expr := if el.isAppOfArity ``PM.Arg.el 2 then some el.appArg! else none
/-- the general forms of these signs, and `X is given`, by the signs -/
def general? (p : Expr) : FM (Option Expr) := do
  let V := (← read).V
  let xs := p.getAppArgs
  let given (k X : Expr) : FM Expr := do
    let k ← kindForm k
    withLetter k fun φ => do mkEx k φ (mkAppN (mkConst ``QF.symEq) #[V, k, X, ← lt k φ])
  if p.isAppOf ``QF.symGiven then return some (← given xs[1]! xs[2]!)
  if p.isAppOfArity ``Kind.eq 6 then if let some k := kindOfEl xs[3]! then return some (mkAppN (mkConst ``QF.symEq) #[V, k, xs[4]!, xs[5]!])
  if p.isAppOfArity ``Kind.mem 7 then if let some k := kindOfEl xs[3]! then return some (mkAppN (mkConst ``QF.symMem) #[V, k, xs[5]!, xs[6]!])
  if p.isAppOfArity ``Kind.holds 11 then if let (some k, some l) := (kindOfEl xs[5]!, kindOfEl xs[6]!) then return some (mkAppN (mkConst ``QF.symHolds) #[V, k, l, xs[8]!, xs[9]!, xs[10]!])
  if p.isAppOfArity ``Kind.red 6 then if let some k := kindOfEl xs[4]! then return some (← given k xs[5]!)
  return none
/-- the kind of the letters of a type -/
partial def kindOfTy (τ : Expr) : Expr := match τ.getAppFnArgs with
  | (``Ty.fn1, #[a, _]) => mkApp (mkConst ``PM.Arg.cls) (kindOfTy a)
  | (``Ty.fn2, #[a, b, _]) => mkApp2 (mkConst ``PM.Arg.rel) (kindOfTy a) (kindOfTy b)
  | _ => mkApp (mkConst ``PM.Arg.ind) τ

/-- r is `p . u . ∨ . ∼p . w` -/
def guarded? (p r : Expr) : Option (Expr × Expr) :=
  match r.getAppFnArgs with
  | (``QF.or, #[_, a, b]) => match a.getAppFnArgs, b.getAppFnArgs with
    | (``QF.and, #[_, p1, u]), (``QF.and, #[_, n, w]) => if p1 == p && n.isAppOf ``QF.neg && n.appArg! == p then some (u, w) else none
    | _, _ => none
  | _ => none
mutual
/-- a formula in letters, and the proof that it is equivalent to p -/
partial def norm (p : Expr) : FM (Expr × Expr) := do
  let V := (← read).V
  let p := p.headBeta
  if let some q ← general? p then return ← norm q
  let ind1 (X : Expr) := bareInd X.headBeta
  let refl (p : Expr) : FM (Expr × Expr) := return (p, ← lem ``iff_refl' #[p])
  /- what p is equivalent to by h, brought to a formula in letters -/
  let thenNorm (q h : Expr) : FM (Expr × Expr) := do
    let (q', h') ← norm q
    return (q', ← lem ``qiffTrans #[p, q, q', h, h'])
  let two (c l : Name) (q r : Expr) : FM (Expr × Expr) := do
    let (q', h) ← norm q
    let (r', h') ← norm r
    let e := mkApp3 (mkConst c) V q' r'
    let pf ← lem l #[q, q', r, r', h, h']
    let isT (e : Expr) := e.isAppOf ``PM.WithoutRed.T
    let isF (e : Expr) := e.isAppOf ``QF.neg && isT e.appArg!
    let Tm := mkApp (mkConst ``PM.WithoutRed.T) V
    let Fm := mkApp2 (mkConst ``QF.neg) V Tm
    let no (e : Expr) := mkApp2 (mkConst ``QF.neg) V e
    let some (e', n, x) := (if c == ``QF.and then
        if isT q' then some (r', ``AnyKind.T_and, r') else if isT r' then some (q', ``AnyKind.and_T, q') else none
      else if c == ``QF.imp then
        if isT q' then some (r', ``AnyKind.T_imp, r') else if isT r' then some (r', ``AnyKind.imp_T, q') else if q' == r' then some (mkApp (mkConst ``PM.WithoutRed.T) V, ``AnyKind.imp_self, q') else none
      else if c == ``QF.iff then
        if isT q' then some (r', ``AnyKind.T_iff, r') else if isT r' then some (q', ``AnyKind.iff_T, q') else if q' == r' then some (mkApp (mkConst ``PM.WithoutRed.T) V, ``AnyKind.iff_self, q') else none
      else none : Option (Expr × Name × Expr)).orElse fun _ =>
        if c == ``QF.and then if isF q' then some (Fm, ``AnyKind.F_and, r') else if isF r' then some (Fm, ``AnyKind.and_F, q') else none
        else if c == ``QF.or then if isF q' then some (r', ``AnyKind.F_or, r') else if isF r' then some (q', ``AnyKind.or_F, q')
          else if isT q' then some (Tm, ``AnyKind.T_or, r') else if isT r' then some (Tm, ``AnyKind.or_T, q') else none
        else if c == ``QF.imp then if let some (u, w) := guarded? q' r' then some (mkApp3 (mkConst ``QF.imp) V q' u, ``AnyKind.imp_guarded, mkApp2 (mkConst `pair) u w) else if isF q' then some (Tm, ``AnyKind.F_imp, r') else if isF r' then some (no q', ``AnyKind.imp_F, q') else none
        else if c == ``QF.iff then if isF q' then some (no r', ``AnyKind.F_iff, r') else if isF r' then some (no q', ``AnyKind.iff_F, q') else none
        else none | return (e, pf)
    let args := if x.isAppOf `pair then #[q', x.appFn!.appArg!, x.appArg!] else #[x]
    return (e', ← lem ``qiffTrans #[p, e, e', pf, ← lem n args])
  let kind (k : Expr) := kindForm k
  match p.getAppFnArgs with
  | (``PM.WithoutRed.T, _) => refl p
  | (``QF.neg, #[_, q]) =>
    let (q', h) ← norm q
    let e := mkApp2 (mkConst ``QF.neg) V q'
    let pf ← lem ``iff_neg' #[q, q', h]
    if q'.isAppOf ``QF.neg then return (q'.appArg!, ← lem ``qiffTrans #[p, e, q'.appArg!, pf, ← lem ``AnyKind.neg_neg #[q'.appArg!]])
    return (e, pf)
  | (``QF.or, #[_, q, r]) => two ``QF.or ``iff_or' q r
  | (``QF.and, #[_, q, r]) => two ``QF.and ``AnyKind.cg_and q r
  | (``QF.imp, #[_, q, r]) => two ``QF.imp ``AnyKind.cg_imp q r
  | (``QF.iff, #[_, q, r]) => two ``QF.iff ``AnyKind.cg_iff q r
  | (``QF.all, #[_, τ, f]) =>
    let τ ← Tableau.tyForm τ
    withLocalDeclD `z (mkApp V τ) fun z => do
      let (q, h) ← norm (beta1 f z)
      let f' ← mkLambdaFVars #[z] q
      let e := mkApp3 (mkConst ``QF.all) V τ f'
      let pf ← lem ``iff_all' #[τ, f, f', ← mkLambdaFVars #[z] h]
      if q.isAppOf ``PM.WithoutRed.T then return (q, ← lem ``qiffTrans #[p, e, q, pf, ← lem ``AnyKind.all_T #[τ]])
      if let some (r, h') ← allPoint τ z q then return (r, ← lem ``qiffTrans #[p, e, r, pf, h'])
      if let some (r, h') ← swapped? τ z q then return (r, ← lem ``qiffTrans #[p, e, r, pf, h'])
      return (e, pf)
  | (``QF.ex, #[_, τ, f]) =>
    let τ ← Tableau.tyForm τ
    withLocalDeclD `z (mkApp V τ) fun z => do
      let (q, h) ← norm (beta1 f z)
      let f' ← mkLambdaFVars #[z] q
      let ex := mkApp3 (mkConst ``QF.ex) V τ f'
      let pf ← lem ``AnyKind.cg_ex #[τ, f, f', ← mkLambdaFVars #[z] h]
      match ← onePoint τ z q with
      | some (q', h') => return (q', ← lem ``qiffTrans #[p, ex, q', pf, h'])
      | none =>
        match ← unitForm τ z q with
        | some (q', h') => return (q', ← lem ``qiffTrans #[p, ex, q', pf, h'])
        | none =>
          let some (r, h') ← oneWith τ z q | return (ex, pf)
          let (r', h'') ← norm r
          return (r', ← lem ``qiffTrans #[p, ex, r', pf, ← lem ``qiffTrans #[ex, r, r', h', h'']])
  | (``QF.symMem, #[_, k, X, A]) =>
    let k ← kind k
    let K := mkApp (mkConst ``PM.Arg.cls) k
    if isInd k then if let some κ ← letter? K A then
      return (← applied K κ #[ind1 X], ← lem ``AnyKind.mem_letter_ind #[tyOf k, X, κ])
    let (q, h) ← ofSym K A #[X] (← lem ``AnyKind.mem_ex #[k, X, A]) (fun g F => lem ``AnyKind.mem_let #[k, X, A, F.1, g, F.2])
    return (q, h)
  | (``QF.symHolds, #[_, k, l, X, R, Y]) =>
    let k ← kind k; let l ← kind l
    let K := mkApp2 (mkConst ``PM.Arg.rel) k l
    if R.isAppOf ``QF.symIdent && isInd k then return (mkApp3 (mkConst ``AnyKind.EqI) V (ind1 X) (ind1 Y), ← lem ``AnyKind.eqI_of #[X, Y])
    let (q, h) ← ofSym K R #[X, Y] (← lem ``AnyKind.holds_ex' #[k, l, X, R, Y]) (fun g F => lem ``AnyKind.holds_let #[k, l, X, R, Y, F.1, g, F.2])
    return (q, h)
  | (``QF.symEq, #[_, k, X, Y]) =>
    let k ← kind k
    if isInd k then
      let X := ind1 X; let Y := ind1 Y
      if X == Y then return (mkApp (mkConst ``PM.WithoutRed.T) V, ← lem ``AnyKind.is_T #[p, ← lem ``AnyKind.idn_refl #[X]])
      return (mkApp3 (mkConst ``AnyKind.Idn) V X Y, ← lem ``AnyKind.idn_of #[X, Y])
    let low := (← read).low
    let out (n : Name) (g : Expr) : FM (Expr × Expr) := do
      let args := k.getAppArgs
      let h ← lem n (args ++ #[low, X, Y, g])
      let q ← if args.size == 1 then withLetter args[0]! fun t => do
          let t' ← lt args[0]! t
          mkAll args[0]! t (← mkIff (mkApp X t').headBeta (mkApp Y t').headBeta)
        else withLetter args[0]! fun t => withLetter args[1]! fun u => do
          let t' ← lt args[0]! t; let u' ← lt args[1]! u
          mkAll args[0]! t (← mkAll args[1]! u (← mkIff (mkAppN X #[t', u']).headBeta (mkAppN Y #[t', u']).headBeta))
      thenNorm q h
    let (a, b) := if args1 k then (``AnyKind.eq_cls, ``AnyKind.eq_cls') else (``AnyKind.eq_rel, ``AnyKind.eq_rel')
    if let some g ← sameGiven k X then return ← out a g
    if let some g ← sameGiven k Y then return ← out b g
    withLetter k fun φ => do
      let q ← mkEx k φ (mkApp3 (mkConst ``QF.and) V (mkApp4 (mkConst ``AnyKind.Same) V k X φ) (mkApp4 (mkConst ``AnyKind.Same) V k Y φ))
      thenNorm q (← lem ``AnyKind.eq_any #[k, funInst k, low, X, Y])
  | (``QF.symDesc, #[_, k, Φ, G]) =>
    let k ← kind k
    if let some (ψ, h) ← described k Φ then
      withLetter k fun θ => do
        let q ← mkEx k θ (mkApp3 (mkConst ``QF.and) V (← values k ψ θ) (mkApp G (← lt k θ)).headBeta)
        return ← thenNorm q (← lem (if args1 k then ``AnyKind.desc_c else ``AnyKind.desc_r) (k.getAppArgs ++ #[(← read).low, Φ, G, ψ, h]))
    else unfold p
  | (``QF.symE, #[_, k, Φ]) =>
    let k ← kind k
    if let some (ψ, h) ← described k Φ then
      withLetter k fun θ => do
        let q ← mkEx k θ (← values k ψ θ)
        return ← thenNorm q (← lem (if args1 k then ``AnyKind.ex1_c else ``AnyKind.ex1_r) (k.getAppArgs ++ #[(← read).low, Φ, ψ, h]))
    else unfold p
  | (``AnyKind.Same, #[_, k, X, χ]) => norm (← values' k X χ)
  | (``PM.Arg.app, #[_, k, φ, X]) =>
    let k ← kind k
    let m := k.appArg!
    if isInd m then return (← applied k φ #[bareInd X.headBeta], ← lem ``iff_refl' #[p])
    if let some θ ← letter? m X then return ← refl (← applied k φ #[θ])
    withLetter m fun χ => do
      thenNorm (← mkEx m χ (mkApp3 (mkConst ``QF.and) V (mkApp4 (mkConst ``AnyKind.Same) V m X χ) (← applied k φ #[χ]))) (← lem ``AnyKind.app_ex #[m, funInst m, φ, X])
  | (``PM.Arg.app, #[_, k, ρ, X, Y]) =>
    let k ← kind k
    let m := k.getArg! 0; let n := k.getArg! 1
    match ← letter? m X, ← letter? n Y with
    | some θ, some η => refl (← applied k ρ #[θ, η])
    | none, _ => withLetter m fun χ => do
      thenNorm (← mkEx m χ (mkApp3 (mkConst ``QF.and) V (mkApp4 (mkConst ``AnyKind.Same) V m X χ) (mkAppN (mkConst ``PM.Arg.app) #[V, k, ρ, ← lt m χ, Y]))) (← lem ``AnyKind.app2_ex1 #[m, n, funInst m, ρ, X, Y])
    | some θ, none => withLetter n fun χ => do
      let h ← if isInd m then lem ``AnyKind.app2_ex2_ind #[n, tyOf m, funInst n, ρ, θ, Y] else lem ``AnyKind.app2_ex2 #[m, n, funInst m, funInst n, ρ, θ, Y]
      thenNorm (← mkEx n χ (mkApp3 (mkConst ``QF.and) V (mkApp4 (mkConst ``AnyKind.Same) V n Y χ) (← applied k ρ #[θ, χ]))) h
  | (``QF.app1, #[_, a, n, f, x]) => return (mkAppN (mkConst ``QF.app1) #[V, a, n, f, ind1 x], ← lem ``iff_refl' #[p])
  | (``QF.app2, #[_, a, b, n, f, x, y]) => return (mkAppN (mkConst ``QF.app2) #[V, a, b, n, f, ind1 x, ind1 y], ← lem ``iff_refl' #[p])
  | (``QF.atom, _) => refl p
  | (``AnyKind.Idn, _) => refl p
  | (``AnyKind.EqI, _) => refl p
  | (``AnyKind.IdG, _) => refl p
  | _ =>
    -- a function of individuals of which nothing more is known
    if p.isApp && p.appFn!.isFVar && (p.appArg!.isAppOfArity ``PM.Arg.app 3 || p.appArg!.isFVar) then return ← refl p
    unfold p
/-- the abbreviation at the head is written out -/
partial def unfold (p : Expr) : FM (Expr × Expr) := do
  let p' := p.headBeta
  if let some q ← unfoldDefinition? p' then return ← norm q.headBeta
  let q ← whnfCore p'
  if q != p' then return ← norm q
  throwError "no formula: {p}"
partial def args1 (k : Expr) : Bool := k.isAppOf ``PM.Arg.cls
/-- `Same k X χ` written out -/
partial def values' (k X χ : Expr) : FM Expr := do
  let k ← kindForm k
  match k.getAppFnArgs with
  | (``PM.Arg.cls, #[m]) => withLetter m fun t => do
    let t' ← lt m t
    mkAll m t (← mkIff (mkApp X t').headBeta (mkApp (mkApp3 (mkConst ``PM.Arg.app) (← read).V k χ) t'))
  | (``PM.Arg.rel, #[m, n]) => withLetter m fun t => withLetter n fun u => do
    let t' ← lt m t; let u' ← lt n u
    mkAll m t (← mkAll n u (← mkIff (mkAppN X #[t', u']).headBeta (mkAppN (mkConst ``PM.Arg.app) #[(← read).V, k, χ, t', u'])))
  | _ => throwError "Same: {k}"
/-- the values of a symbol for letters: a function ψ of letters, and the proofs that they are its values -/
partial def body (k X : Expr) : FM (Expr × Expr) := do
  match k.getAppFnArgs with
  | (``PM.Arg.cls, #[m]) => withLetter m fun t => do
    let (q, h) ← norm (mkApp X (← lt m t))
    return (← mkLambdaFVars #[t] q, ← mkLambdaFVars #[t] h)
  | (``PM.Arg.rel, #[m, n]) => withLetter m fun t => withLetter n fun u => do
    let (q, h) ← norm (mkAppN X #[← lt m t, ← lt n u])
    return (← mkLambdaFVars #[t, u] q, ← mkLambdaFVars #[t, u] h)
  | _ => throwError "body: {k}"
/-- `(∃φ) . Same k X φ`, if there is a proof -/
partial def sameGiven (k X : Expr) : FM (Option Expr) := do
  if let some κ ← letter? k X then return some (← lem ``AnyKind.same_letter #[k, funInst k, κ])
  let (ψ, h) ← body k X
  let some g ← given k ψ | return none
  return some (← lem (if args1 k then ``AnyKind.same_c else ``AnyKind.same_r) (k.getAppArgs ++ #[X, ψ, h, g]))
/-- X ∈ A and XRY: h0 is the proof that it is `(∃φ) . Same K A φ . φ(X)`; `lets` makes the proof from a proof that A is given -/
partial def ofSym (K A : Expr) (Xs : Array Expr) (h0 : Expr) (lets : Expr → Expr × Expr → FM Expr) : FM (Expr × Expr) := do
  let V := (← read).V
  let applyAt (φ : Expr) : Expr := mkAppN (mkApp3 (mkConst ``PM.Arg.app) V K φ) Xs
  if let some κ ← letter? K A then
    let g ← lem ``AnyKind.same_letter #[K, funInst K, κ]
    let (q, h) ← norm (applyAt κ)
    -- under `Same K κ φ`
    let r ← withLetter K fun φ => do
      let (q1, h1) ← norm (applyAt φ)
      let H ← values K (← letterFn K κ) φ
      let (q2, h2) ← underNorm K (← letterFn K κ) φ H q1
      return (q2, ← mkLambdaFVars #[φ] (← lem ``AnyKind.un_trans #[H, applyAt φ, q1, q2, ← lem ``Kind.qimpOf #[H, applyAt φ, q1, h1], h2]))
    discard <| pure (q, h)
    return (r.1, ← lets g r)
  let (ψ, hψ) ← body K A
  let some g ← given K ψ
    | withLetter K fun φ => do
        let q ← mkEx K φ (mkApp3 (mkConst ``QF.and) V (mkApp4 (mkConst ``AnyKind.Same) V K A φ) (applyAt φ))
        let (q', h') ← norm q
        return (q', ← lem ``qiffTrans #[← inferLeft h0, q, q', h0, h'])
  let g' ← lem (if args1 K then ``AnyKind.same_c else ``AnyKind.same_r) (K.getAppArgs ++ #[A, ψ, hψ, g])
  let r ← withLetter K fun φ => do
    let (q1, h1) ← norm (applyAt φ)
    let H ← values K ψ φ
    let (q2, h2) ← underNorm K ψ φ H q1
    -- from `Same K A φ` to H
    let HA := mkApp4 (mkConst ``AnyKind.Same) V K A φ
    let e ← hypOf K A ψ hψ φ
    let h12 ← lem ``AnyKind.un_trans #[H, applyAt φ, q1, q2, ← lem ``Kind.qimpOf #[H, applyAt φ, q1, h1], h2]
    let pf ← lem ``qsyl #[HA, H, ← mkIff (applyAt φ) q2, ← lem ``qiffMp #[HA, H, e], h12]
    return (q2, ← mkLambdaFVars #[φ] pf)
  return (r.1, ← lets g' r)
/-- `Same K A φ ≡ (t) . ψt ≡ φ!t` -/
partial def hypOf (K A ψ hψ φ : Expr) : FM Expr := do
  match K.getAppFnArgs with
  | (``PM.Arg.cls, #[m]) => withLetter m fun t => do
    let t' ← lt m t
    let r ← applied K φ #[t]
    let l := mkApp A t'
    let h ← lem ``AnyKind.cg_iff #[l, beta1 ψ t, r, r, (mkApp hψ t).headBeta, ← lem ``iff_refl' #[r]]
    lem ``iff_all' #[tyOf m, ← mkLambdaFVars #[t] (← mkIff l r), ← mkLambdaFVars #[t] (← mkIff (beta1 ψ t) r), ← mkLambdaFVars #[t] h]
  | (_, xs) => withLetter xs[0]! fun t => withLetter xs[1]! fun u => do
    let t' ← lt xs[0]! t; let u' ← lt xs[1]! u
    let r ← applied K φ #[t, u]
    let l := mkAppN A #[t', u']
    let q := (mkAppN ψ #[t, u]).headBeta
    let h ← lem ``AnyKind.cg_iff #[l, q, r, r, (mkAppN hψ #[t, u]).headBeta, ← lem ``iff_refl' #[r]]
    let f1 ← mkLambdaFVars #[u] (← mkIff l r)
    let f2 ← mkLambdaFVars #[u] (← mkIff q r)
    let h1 ← lem ``iff_all' #[tyOf xs[1]!, f1, f2, ← mkLambdaFVars #[u] h]
    lem ``iff_all' #[tyOf xs[0]!, ← mkLambdaFVars #[t] (← mkAll xs[1]! u (← mkIff l r)), ← mkLambdaFVars #[t] (← mkAll xs[1]! u (← mkIff q r)), ← mkLambdaFVars #[t] h1]
partial def inferLeft (h : Expr) : FM Expr := do
  let t ← instantiateMVars (← inferType h)
  let (``QF.iff, #[_, l, _]) := t.appArg!.getAppFnArgs | throwError "no equivalence: {t}"
  return l
/-- `under`, and what comes out brought to its form again -/
partial def underNorm (k ψ b H p : Expr) : FM (Expr × Expr) := do
  let (q, h) ← under k ψ b H p
  let (q', h') ← norm q
  if q' == q then return (q, h)
  return (q', ← lem ``AnyKind.un_trans #[H, p, q, q', h, ← lem ``Kind.qimpOf #[H, q, q', h']])
/-- whether p says what z is: the values of a function letter z, or `zIx`, `xIz`, `z = x`, `x = z` for an individual z -/
partial def says (k z p : Expr) : FM Bool := do
  if isInd k then return (identical? z p).isSome
  return (← valuesForm? k z p).isSome
/-- an identity with z on one side: the other, whether it is that of ✱50, and whether z comes second -/
partial def identical? (z p : Expr) : Option (Expr × Bool × Bool) :=
  if p.isAppOfArity ``AnyKind.EqI 3 || p.isAppOfArity ``AnyKind.Idn 3 then
    let (x, y) := (p.getArg! 1, p.getArg! 2)
    let e := p.isAppOf ``AnyKind.EqI
    if x == z && y != z then some (y, e, false) else if y == z && x != z then some (x, e, true) else none
  else none
/-- a with what it says of z first, after the apparent variables: `H`, `H . r`, or `(∃y)` of such a formula -/
partial def front (k z a : Expr) : FM (Option (Expr × Expr)) := do
  let V := (← read).V
  let and_ (a b : Expr) := mkApp3 (mkConst ``QF.and) V a b
  if ← says k z a then return some (a, ← lem ``iff_refl' #[a])
  match a.getAppFnArgs with
  | (``QF.ex, #[_, τ, f]) =>
    withLocalDeclD `y (mkApp V τ) fun y => do
      let some (b, h) ← front k z (beta1 f y) | return none
      let f' ← mkLambdaFVars #[y] b
      return some (mkApp3 (mkConst ``QF.ex) V τ f', ← lem ``AnyKind.cg_ex #[τ, f, f', ← mkLambdaFVars #[y] h])
  | (``QF.and, #[_, a1, b1]) =>
    -- p1 is in front form, and a ≡ p1 . q1 by h
    let rec join (p1 q1 : Expr) : FM (Expr × Expr) := do
      if ← says k z p1 then return (and_ p1 q1, ← lem ``iff_refl' #[and_ p1 q1])
      match p1.getAppFnArgs with
      | (``QF.and, #[_, H, r]) => return (and_ H (and_ r q1), ← lem ``AnyKind.pull_l #[p1, H, r, q1, ← lem ``iff_refl' #[p1]])
      | (``QF.ex, #[_, τ, f]) =>
        withLocalDeclD `y (mkApp V τ) fun y => do
          let (b, h) ← join (beta1 f y) q1
          let f1 ← mkLambdaFVars #[y] (and_ (beta1 f y) q1)
          let f' ← mkLambdaFVars #[y] b
          let e1 := mkApp3 (mkConst ``QF.ex) V τ f1
          let e2 := mkApp3 (mkConst ``QF.ex) V τ f'
          return (e2, ← lem ``qiffTrans #[and_ p1 q1, e1, e2, ← lem ``AnyKind.ex_and_l #[τ, f, q1], ← lem ``AnyKind.cg_ex #[τ, f1, f', ← mkLambdaFVars #[y] h]])
      | _ => throwError "front: {p1}"
    if let some (p1, h) ← front k z a1 then
      let (r, h') ← join p1 b1
      return some (r, ← lem ``qiffTrans #[a, and_ p1 b1, r, ← lem ``AnyKind.cg_and #[a1, p1, b1, b1, h, ← lem ``iff_refl' #[b1]], h'])
    if let some (p1, h) ← front k z b1 then
      let (r, h') ← join p1 a1
      let s ← lem ``qiffTrans #[a, and_ b1 a1, and_ p1 a1, ← lem ``AnyKind.pull_r #[a1, b1], ← lem ``AnyKind.cg_and #[b1, p1, a1, a1, h, ← lem ``iff_refl' #[a1]]]
      return some (r, ← lem ``qiffTrans #[a, and_ p1 a1, r, s, h'])
    return none
  | _ => return none
/-- `(∃z) . q`, where q says what z is: a formula without z -/
partial def onePoint (τ z q : Expr) : FM (Option (Expr × Expr)) := do
  let k := kindOfTy τ
  let V := (← read).V
  let ex (τ z q : Expr) : FM Expr := do return mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] q)
  let some (q', h) ← front k z q | return none
  let rec go (q : Expr) : FM (Option (Expr × Expr)) := do
    match q.getAppFnArgs with
    | (``QF.ex, #[_, σ, f]) =>
      withLocalDeclD `y (mkApp V σ) fun y => do
        let some (r, h) ← go (beta1 f y) | return none
        let e1 ← ex σ y (← ex τ z (beta1 f y))
        let e2 ← ex σ y r
        let s ← lem ``AnyKind.ex_swap #[τ, σ, ← mkLambdaFVars #[z, y] (beta1 f y)]
        return some (e2, ← lem ``qiffTrans #[← ex τ z q, e1, e2, s, ← lem ``AnyKind.cg_ex #[σ, ← mkLambdaFVars #[y] (← ex τ z (beta1 f y)), ← mkLambdaFVars #[y] r, ← mkLambdaFVars #[y] h]])
    | _ => onePoint0 τ z q
  let some (r, h') ← go q' | return none
  let h1 ← lem ``AnyKind.cg_ex #[τ, ← mkLambdaFVars #[z] q, ← mkLambdaFVars #[z] q', ← mkLambdaFVars #[z] h]
  return some (r, ← lem ``qiffTrans #[← ex τ z q, ← ex τ z q', r, h1, h'])
/-- `(∃z) : (t) : t has the values ψ . C . ≡ . t ≡ z`, for functions z and t: that ψ is given, and C -/
partial def oneWith (τ z q : Expr) : FM (Option (Expr × Expr)) := do
  let V := (← read).V
  if τ.isConstOf ``Ty.ind then return none
  let k := kindOfTy τ
  let (``QF.all, #[_, _, f]) := q.getAppFnArgs | return none
  let ex (z q : Expr) : FM Expr := do return mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] q)
  withLocalDeclD `t (mkApp V τ) fun t => do
    let (``QF.iff, #[_, A, B]) := (beta1 f t).getAppFnArgs | return none
    unless B == (← values k (← letterFn k t) z) do return none
    if A.containsFVar z.fvarId! then return none
    -- A ≡ (values of t . C), by h
    let some (ψ, C, h) ← (do
      if let some (ψ, w) ← valuesForm? k t A then
        if ψ.containsFVar t.fvarId! then return none
        return some (ψ, mkApp (mkConst ``PM.WithoutRed.T) V, ← lem ``AnyKind.and_all #[A, ← values k ψ t, ← valuesProof k ψ t A w])
      let (``QF.and, #[_, A1, C]) := A.getAppFnArgs | return none
      if C.containsFVar t.fvarId! then return none
      let some (ψ, w) ← valuesForm? k t A1 | return none
      if ψ.containsFVar t.fvarId! then return none
      return some (ψ, C, ← lem ``AnyKind.and_of #[A1, ← values k ψ t, C, ← valuesProof k ψ t A1 w]) : FM (Option (Expr × Expr × Expr))) | return none
    let and_ (a b : Expr) := mkApp3 (mkConst ``QF.and) V a b
    let A' := and_ (← values k ψ t) C
    let q' := mkApp3 (mkConst ``QF.all) V τ (← mkLambdaFVars #[t] (← mkIff A' B))
    let step ← lem ``iff_all' #[τ, f, q'.appArg!, ← mkLambdaFVars #[t] (← lem ``AnyKind.cg_iff #[A, A', B, B, h, ← lem ``iff_refl' #[B]])]
    let up ← lem ``AnyKind.cg_ex #[τ, ← mkLambdaFVars #[z] q, ← mkLambdaFVars #[z] q', ← mkLambdaFVars #[z] step]
    let r := and_ (← ex z (← values k ψ z)) C
    let types := (k.getAppArgs.map tyOf)
    let a ← withLocalDeclD `z (mkApp V τ) fun z => do mkLambdaFVars #[z] (← letterFn k z)
    let one ← lem (if types.size == 1 then ``AnyKind.one_with1 else ``AnyKind.one_with2) (#[τ] ++ types ++ #[a, ψ, C])
    return some (r, ← lem ``qiffTrans #[← ex z q, ← ex z q', r, up, one])
/-- `(∃z) : (u) . Pu ≡ uIz`, or with u = z: that there is a u with Pu, and that any two are identical; where identity is not given, that no u has it -/
partial def unitForm (τ z q : Expr) : FM (Option (Expr × Expr)) := do
  let V := (← read).V
  unless τ.isConstOf ``Ty.ind do return none
  let (``QF.all, #[_, σ, f]) := q.getAppFnArgs | return none
  unless σ.isConstOf ``Ty.ind do return none
  withLocalDeclD `u (mkApp V τ) fun u => do
    let (``QF.iff, #[_, l, r]) := (beta1 f u).getAppFnArgs | return none
    let isId (p : Expr) : Option Bool := match identical? u p with
      | some (y, e, false) => if y == z then some e else none
      | _ => none
    let some (P, e, back) := (match isId r, isId l with
      | some e, _ => if l.containsFVar z.fvarId! then none else some (l, e, false)
      | _, some e => if r.containsFVar z.fvarId! then none else some (r, e, true)
      | _, _ => none : Option (Expr × Bool × Bool)) | return none
    let P' ← mkLambdaFVars #[u] P
    let some c ← withLocalDeclD `v (mkApp V τ) fun v => do
        let H := mkApp3 (mkConst (if e then ``AnyKind.EqI else ``AnyKind.Idn)) V u v
        let some (p', h) ← try pure (some (← underId u v H e false P)) catch _ => return none | return none
        unless p' == beta1 P' v do return none
        return some (← mkLambdaFVars #[u, v] h)
      | return none
    let ex1 := mkApp3 (mkConst ``QF.ex) V τ P'
    let uniq ← withLocalDeclD `x (mkApp V τ) fun x => withLocalDeclD `y (mkApp V τ) fun y => do
      let I := mkApp3 (mkConst (if e then ``AnyKind.EqI else ``AnyKind.Idn)) V x y
      let imp_ (a b : Expr) := mkApp3 (mkConst ``QF.imp) V a b
      let all (x b : Expr) : FM Expr := do return mkApp3 (mkConst ``QF.all) V τ (← mkLambdaFVars #[x] b)
      all x (← all y (imp_ (beta1 P' x) (imp_ (beta1 P' y) I)))
    let main := mkApp3 (mkConst ``QF.and) V ex1 uniq
    let low := (← read).low
    let r ← if !e then pure main else do
      let no ← withLocalDeclD `z (mkApp V τ) fun z => do
        return mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] (mkApp2 (mkConst ``QF.neg) V (mkApp3 (mkConst ``AnyKind.EqI) V z z)))
      pure (mkApp3 (mkConst ``QF.or) V main (mkApp3 (mkConst ``QF.and) V (mkApp2 (mkConst ``QF.neg) V ex1) no))
    let n := match e, back with
      | true, false => ``AnyKind.unit_eqI | true, true => ``AnyKind.unit_eqI' | false, false => ``AnyKind.unit_idn | false, true => ``AnyKind.unit_idn'
    return some (r, ← lem n #[P', low, c])
/-- `(z, y) . b!(y, z) ≡ q` or `q ≡ b!(y, z)`, where b is a later letter than those in q: the quantifiers the other way round, so that b has its values -/
partial def swapped? (τ z q : Expr) : FM (Option (Expr × Expr)) := do
  let V := (← read).V
  let (``QF.all, #[_, σ, f]) := q.getAppFnArgs | return none
  withLocalDeclD `y (mkApp V σ) fun y => do
    let q := beta1 f y
    let (``QF.iff, #[_, l, r]) := q.getAppFnArgs | return none
    let back (a : Expr) : Option FVarId := match atom? a with
      | some (b, _, #[u, v]) => if u == y && v == z && b.isFVar then some b.fvarId! else none
      | _ => none
    let lctx ← getLCtx
    let latest (b : FVarId) (o : Expr) : Bool := !o.containsFVar b && match atom? o with
      | some (c, _, _) => !c.isFVar || (lctx.get! c.fvarId!).index < (lctx.get! b).index
      | none => true
    let ok := (match back r with | some b => latest b l | none => false) || (match back l with | some b => latest b r | none => false)
    unless ok do return none
    let all (τ x p : Expr) : FM Expr := do return mkApp3 (mkConst ``QF.all) V τ (← mkLambdaFVars #[x] p)
    return some (← all σ y (← all τ z q), ← lem ``AnyKind.all_swap #[τ, σ, ← mkLambdaFVars #[z, y] q])
/-- `(z) . a ⊃ g`, where a says what z is: a formula without z -/
partial def allPoint (τ z q : Expr) : FM (Option (Expr × Expr)) := do
  let k := kindOfTy τ
  let V := (← read).V
  let imp_ (a b : Expr) := mkApp3 (mkConst ``QF.imp) V a b
  let all (τ z q : Expr) : FM Expr := do return mkApp3 (mkConst ``QF.all) V τ (← mkLambdaFVars #[z] q)
  let (``QF.imp, #[_, a, g]) := q.getAppFnArgs | return none
  match ← front k z a with
  | none =>
    -- a ⊃ : b ⊃ g
    let (``QF.imp, #[_, b, g']) := g.getAppFnArgs | return none
    let ab := mkApp3 (mkConst ``QF.and) V a b
    let some (r, h) ← allPoint τ z (imp_ ab g') | return none
    let h1 ← lem ``iff_all' #[τ, ← mkLambdaFVars #[z] q, ← mkLambdaFVars #[z] (imp_ ab g'), ← mkLambdaFVars #[z] (← lem ``AnyKind.imp_imp #[a, b, g'])]
    return some (r, ← lem ``qiffTrans #[← all τ z q, ← all τ z (imp_ ab g'), r, h1, h])
  | some (a', h) =>
    let rec go (a : Expr) : FM (Option (Expr × Expr)) := do
      match a.getAppFnArgs with
      | (``QF.ex, #[_, σ, f]) =>
        withLocalDeclD `y (mkApp V σ) fun y => do
          let some (r, h) ← go (beta1 f y) | return none
          let inner ← all τ z (imp_ (beta1 f y) g)
          let e1 ← all σ y inner
          let e2 ← all σ y r
          let s ← lem ``AnyKind.all_ex #[τ, σ, ← mkLambdaFVars #[z, y] (beta1 f y), ← mkLambdaFVars #[z] g]
          return some (e2, ← lem ``qiffTrans #[← all τ z (imp_ a g), e1, e2, s, ← lem ``iff_all' #[σ, ← mkLambdaFVars #[y] inner, ← mkLambdaFVars #[y] r, ← mkLambdaFVars #[y] h]])
      | _ =>
        let (H, G, conv) ← match a.getAppFnArgs with
          | (``QF.and, #[_, H, r]) => pure (H, imp_ r g, some r)
          | _ => pure (a, g, none)
        let some (r, h) ← point τ z H G | return none
        let src ← all τ z (imp_ a g)
        match conv with
        | none => return some (r, h)
        | some r' =>
          let mid ← all τ z (imp_ H G)
          let h0 ← lem ``iff_all' #[τ, ← mkLambdaFVars #[z] (imp_ a g), ← mkLambdaFVars #[z] (imp_ H G), ← mkLambdaFVars #[z] (← lem ``AnyKind.and_imp #[H, r', g])]
          return some (r, ← lem ``qiffTrans #[src, mid, r, h0, h])
    let some (r, h') ← go a' | return none
    let h1 ← lem ``iff_all' #[τ, ← mkLambdaFVars #[z] q, ← mkLambdaFVars #[z] (imp_ a' g), ← mkLambdaFVars #[z] (← lem ``AnyKind.cg_imp #[a, a', g, g, h, ← lem ``iff_refl' #[g]])]
    return some (r, ← lem ``qiffTrans #[← all τ z q, ← all τ z (imp_ a' g), r, h1, h'])
where
  /-- `(z) . H ⊃ G` -/
  point (τ z H G : Expr) : FM (Option (Expr × Expr)) := do
    let k := kindOfTy τ
    if let some (f, _, xs) := atom? G then if f != z && xs.contains z && !isInd k then return none
    let N ← mkLambdaFVars #[z] H
    let G' ← mkLambdaFVars #[z] G
    if isInd k then
      let some (x, e, back) := identical? z H | return none
      let some (g, h) ← try pure (some (← underId z x H e back G)) catch _ => return none | return none
      let V := (← read).V
      if e then
        let r := mkApp3 (mkConst ``QF.imp) V (mkApp3 (mkConst ``AnyKind.EqI) V x x) g
        let pf ← lem (if back then ``AnyKind.all_eqI' else ``AnyKind.all_eqI) #[G', g, x, (← read).low, ← mkLambdaFVars #[z] h]
        let (r', h') ← norm r
        return some (r', ← lem ``qiffTrans #[← allOf τ N G', r, r', pf, h'])
      else
        let pf ← lem (if back then ``AnyKind.all_idn' else ``AnyKind.all_idn) #[G', g, x, ← mkLambdaFVars #[z] h]
        let (r', h') ← norm g
        return some (r', ← lem ``qiffTrans #[← allOf τ N G', g, r', pf, h'])
    let some (ψ, w) ← valuesForm? k z H | return none
    let some gv ← given k ψ | return none
    let H' ← values k ψ z
    let e ← valuesProof k ψ z H w
    let (g, h) ← underNorm k ψ z H' G
    let N' ← mkLambdaFVars #[z] H'
    return some (g, ← lem ``AnyKind.all_point #[τ, N, N', G', g, gv, ← mkLambdaFVars #[z] e, ← mkLambdaFVars #[z] h])
  allOf (τ N G : Expr) : FM Expr := do
    withLocalDeclD `z (mkApp (← read).V τ) fun z => do
      return mkApp3 (mkConst ``QF.all) (← read).V τ (← mkLambdaFVars #[z] (mkApp3 (mkConst ``QF.imp) (← read).V (beta1 N z) (beta1 G z)))
/-- H says that z is x (`identical?`): p with x for z, and the proof of `H ⊃ (p ≡ p')`. It fails where a letter of a higher order is applied to z. -/
partial def underId (z x H : Expr) (e back : Bool) (p : Expr) : FM (Expr × Expr) := do
  let V := (← read).V
  if !p.containsFVar z.fvarId! then return (p, ← lem ``AnyKind.un_refl #[H, p])
  let two (c l : Name) (q r : Expr) : FM (Expr × Expr) := do
    let (q', h) ← underId z x H e back q
    let (r', h') ← underId z x H e back r
    return (mkApp3 (mkConst c) V q' r', ← lem l #[H, q, q', r, r', h, h'])
  let bind (c l : Name) (τ f : Expr) : FM (Expr × Expr) := do
    withLocalDeclD `u (mkApp V τ) fun u => do
      let (q, h) ← underId z x H e back (beta1 f u)
      let f' ← mkLambdaFVars #[u] q
      return (mkApp3 (mkConst c) V τ f', ← lem l #[τ, H, f, f', ← mkLambdaFVars #[u] h])
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => let (q', h) ← underId z x H e back q; return (mkApp2 (mkConst ``QF.neg) V q', ← lem ``AnyKind.un_neg #[H, q, q', h])
  | (``QF.or, #[_, q, r]) => two ``QF.or ``AnyKind.un_or q r
  | (``QF.and, #[_, q, r]) => two ``QF.and ``AnyKind.un_and q r
  | (``QF.imp, #[_, q, r]) => two ``QF.imp ``AnyKind.un_imp q r
  | (``QF.iff, #[_, q, r]) => two ``QF.iff ``AnyKind.un_iff q r
  | (``QF.all, #[_, τ, f]) => bind ``QF.all ``AnyKind.un_all τ f
  | (``QF.ex, #[_, τ, f]) => bind ``QF.ex ``AnyKind.un_ex τ f
  | _ =>
    -- `H ⊃ z = x`
    let low := (← read).low
    let I := mkApp3 (mkConst ``AnyKind.Idn) V z x
    let toI ← match e, back with
      | false, false => lem ``QL.t2_08 #[H]
      | false, true => lem ``AnyKind.idn_symm #[low, x, z]
      | true, false => lem ``AnyKind.eqI_to #[z, x]
      | true, true => lem ``AnyKind.eqI_to' #[low, x, z]
    let step (n : Name) (args : Array Expr) (p p' : Expr) : FM (Expr × Expr) := do
      let pf ← lem ``qsyl #[H, I, ← mkIff p p', toI, ← lem n (#[low] ++ args ++ #[z, x])]
      if p'.containsFVar z.fvarId! then
        let (p'', h) ← underId z x H e back p'
        return (p'', ← lem ``AnyKind.un_trans #[H, p, p', p'', pf, h])
      return (p', pf)
    match p.getAppFnArgs with
    | (``QF.app1, #[_, a, n, f, _]) =>
      unless a.isConstOf ``Ty.ind do throwError "underId"
      step ``AnyKind.idn_at1 #[f] p (mkAppN (mkConst ``QF.app1) #[V, a, n, f, x])
    | (``QF.app2, #[_, a, b, n, f, u, v]) =>
      unless a.isConstOf ``Ty.ind && b.isConstOf ``Ty.ind do throwError "underId"
      if u == z then step ``AnyKind.idn_at2 #[f, v] p (mkAppN (mkConst ``QF.app2) #[V, a, b, n, f, x, v])
      else step ``AnyKind.idn_at2' #[f, u] p (mkAppN (mkConst ``QF.app2) #[V, a, b, n, f, u, x])
    | (``AnyKind.EqI, #[_, u, v]) =>
      if u == z then step ``AnyKind.idn_atE #[v] p (mkApp3 (mkConst ``AnyKind.EqI) V x v)
      else step ``AnyKind.idn_atE' #[u] p (mkApp3 (mkConst ``AnyKind.EqI) V u x)
    | (``AnyKind.Idn, #[_, u, v]) =>
      if u == z then step ``AnyKind.idn_atI #[v] p (mkApp3 (mkConst ``AnyKind.Idn) V x v)
      else step ``AnyKind.idn_atI' #[u] p (mkApp3 (mkConst ``AnyKind.Idn) V u x)
    | _ => throwError "underId"
partial def onePoint0 (τ z q : Expr) : FM (Option (Expr × Expr)) := do
  let k := kindOfTy τ
  let V := (← read).V
  let (H, G) := match q.getAppFnArgs with
    | (``QF.and, #[_, H, G]) => (H, some G)
    | _ => (q, none)
  if isInd k then
    let some (x, e, back) := identical? z H | return none
    let G' := G.getD (mkApp (mkConst ``PM.WithoutRed.T) V)
    let some (g, h) ← try pure (some (← underId z x H e back G')) catch _ => return none | return none
    let Gf ← mkLambdaFVars #[z] G'
    let r := if e then mkApp3 (mkConst ``QF.and) V (mkApp3 (mkConst ``AnyKind.EqI) V x x) g else g
    let hf ← mkLambdaFVars #[z] h
    let pf ← match e, back with
      | true, false => lem ``AnyKind.ex_eqI #[Gf, g, x, (← read).low, hf]
      | true, true => lem ``AnyKind.ex_eqI' #[Gf, g, x, (← read).low, hf]
      | false, false => lem ``AnyKind.ex_idn #[Gf, g, x, hf]
      | false, true => lem ``AnyKind.ex_idn' #[Gf, g, x, hf]
    let Hf ← mkLambdaFVars #[z] H
    let full := mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] (mkApp3 (mkConst ``QF.and) V H G'))
    let src := mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] q)
    let (r', h') ← norm r
    let pf ← lem ``qiffTrans #[full, r, r', pf, h']
    if G.isSome then return some (r', pf)
    return some (r', ← lem ``qiffTrans #[src, full, r', ← lem ``AnyKind.cg_ex #[τ, Hf, ← mkLambdaFVars #[z] (mkApp3 (mkConst ``QF.and) V H G'), ← mkLambdaFVars #[z] (← lem ``AnyKind.with_T #[H])], pf])
  let some (ψ, w) ← valuesForm? k z H | return none
  let g? ← given k ψ
  let H' ← values k ψ z
  let e ← valuesProof k ψ z H w
  match G with
  | none =>
    let some g := g? | return none
    let N' ← mkLambdaFVars #[z] H'
    let Tm := mkApp (mkConst ``PM.WithoutRed.T) V
    let ex' := mkApp3 (mkConst ``QF.ex) V τ N'
    let h1 ← lem ``AnyKind.cg_ex #[τ, ← mkLambdaFVars #[z] H, N', ← mkLambdaFVars #[z] e]
    return some (Tm, ← lem ``qiffTrans #[mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] q), ex', Tm, h1, ← lem ``AnyKind.is_T #[ex', g]])
  | some G =>
    -- nothing is gained where z is an argument of a letter
    if argOnly z G then return none
    let (G', h) ← underNorm k ψ z H' G
    let N' ← mkLambdaFVars #[z] H'
    let q' := mkApp3 (mkConst ``QF.and) V H' G
    let ex' := mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] q')
    let h1 ← lem ``AnyKind.cg_ex #[τ, ← mkLambdaFVars #[z] q, ← mkLambdaFVars #[z] q', ← mkLambdaFVars #[z] (← lem ``AnyKind.cg_and #[H, H', G, G, e, ← lem ``iff_refl' #[G]])]
    let some g := g? | do
      let r := mkApp3 (mkConst ``QF.and) V (mkApp3 (mkConst ``QF.ex) V τ N') G'
      return some (r, ← lem ``qiffTrans #[mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] q), ex', r, h1, ← lem ``AnyKind.one_point_if #[τ, N', ← mkLambdaFVars #[z] G, G', ← mkLambdaFVars #[z] h]])
    return some (G', ← lem ``qiffTrans #[mkApp3 (mkConst ``QF.ex) V τ (← mkLambdaFVars #[z] q), ex', G', h1, ← lem ``AnyKind.one_point #[τ, N', ← mkLambdaFVars #[z] G, G', g, ← mkLambdaFVars #[z] h]])
/-- the values of the class or relation that a description describes, if its condition is that a letter has certain values -/
partial def described (k Φ : Expr) : FM (Option (Expr × Expr)) := do
  if isInd k then return none
  withLetter k fun θ => do
    let (q, h) ← norm (mkApp Φ (← lt k θ))
    let some (ψ, w) ← valuesForm? k θ q | return none
    let q' ← values k ψ θ
    let h' ← if w == .straight then pure h else lem ``qiffTrans #[mkApp Φ (← lt k θ), q, q', h, ← valuesProof k ψ θ q w]
    return some (ψ, ← mkLambdaFVars #[θ] h')
end
end ByForms
open ByForms
def formsCtx (hS : Expr) : MetaM ByForms.Ctx := do
  let (``Presupposes, #[V, _, S]) := (← whnfR (← instantiateMVars (← inferType hS))).getAppFnArgs | throwError "not a proof of Presupposes: {hS}"
  let V ← instantiateMVars V
  let S ← instantiateMVars S
  return { V, S, hS, low := ← mkAppM ``Presupposes.low #[hS] }
/-- what is known of identity: at `level` 1 the laws of xIy and of x = y, at 2 also that classes and relations of individuals, letters at hand, say the same of what is identical -/
def identityFacts (V S low q : Expr) (level : Nat) : MetaM (Array Expr) := do
  if level == 0 then return #[]
  let has (n : Name) := (q.find? (·.isConstOf n)).isSome
  let mut out := #[]
  let c1 (n : Name) := mkAppN (Lean.mkConst n) #[V, S]
  if has ``AnyKind.EqI || has ``AnyKind.Idn then
    out := out ++ #[mkApp (c1 ``AnyKind.idn_symm_all) low, c1 ``AnyKind.idn_trans_all, c1 ``AnyKind.idn_refl_all]
  let C := mkApp2 (mkConst ``Ty.fn1) (mkConst ``Ty.ind) (mkRawNatLit 0)
  let B := mkApp3 (mkConst ``Ty.fn2) (mkConst ``Ty.ind) (mkConst ``Ty.ind) (mkRawNatLit 0)
  -- whether there are apparent variables of a type
  let bound (τ : Expr) : Bool := (q.find? fun e => (e.isAppOfArity ``QF.all 3 || e.isAppOfArity ``QF.ex 3) && e.getArg! 1 == τ).isSome
  let (c, b) := (bound C, bound B)
  if level ≥ 2 then
    if c then out := out.push (mkApp (c1 ``AnyKind.idn_cong1_every) low)
    if b then out := out ++ #[mkApp (c1 ``AnyKind.idn_cong2_every) low, mkApp (c1 ``AnyKind.idn_cong2'_every) low]
    for d in ← getLCtx do
      let t ← instantiateMVars d.type
      if t.isApp && t.appFn! == V && q.containsFVar d.fvarId then
        let τ ← Tableau.tyForm t.appArg!
        let (one, two) := (``AnyKind.idn_cong1, #[``AnyKind.idn_cong2, ``AnyKind.idn_cong2'])
        match τ.getAppFnArgs with
        | (``Ty.fn1, #[a, _]) => if a.isConstOf ``Ty.ind && !c then out := out.push (mkApp2 (c1 one) low d.toExpr)
        | (``Ty.fn2, #[a, a', _]) => if a.isConstOf ``Ty.ind && a'.isConstOf ``Ty.ind && !b then for n in two do out := out.push (mkApp2 (c1 n) low d.toExpr)
        | _ => pure ()
      else if (← whnfR t).isAppOf ``PM.Kind.Ext then
        if let some f ← observing? (mkAppM ``AnyKind.idn_ext #[d.toExpr]) then out := out.push f
  if level ≥ 3 then
    out := out ++ #[mkApp (c1 ``AnyKind.has_null) low, mkApp (c1 ``AnyKind.has_univ) low]
    if has ``AnyKind.EqI || has ``AnyKind.IdG then out := out.push (mkApp (c1 ``AnyKind.has_unit) low)
    if b then out := out ++ #[mkApp (c1 ``AnyKind.has_null2) low, mkApp (c1 ``AnyKind.has_univ2) low]
  return out
/-- that the functions of classes and relations in q say the same of two that agree -/
def letterFacts (q : Expr) : ByForms.FM (Array Expr) := do
  let c ← read
  -- the kinds of the letters applied to letters
  let mut kinds : Array Expr := #[]
  let rec collect (e : Expr) (acc : Array Expr) : Array Expr := match e with
    | .app f x =>
      let acc := collect x (collect f acc)
      let k := if e.getAppFn.isConstOf ``PM.Arg.app then e.getAppArgs[1]? else none
      match k with
      | some k => if (k.isAppOf ``PM.Arg.cls || k.isAppOf ``PM.Arg.rel) && e.getAppNumArgs > 3 && !acc.contains k then acc.push k else acc
      | none => acc
    | .lam _ t b _ => collect b (collect t acc)
    | .mdata _ b => collect b acc
    | _ => acc
  kinds := collect q #[]
  let mut out := #[]
  for K in kinds do
    let f := ByForms.tyOf K
    -- (f, c, b) : c ≡ b . ⊃ : f!b . ≡ . f!c
    let state (k : Expr) (at_ : Expr → Expr → ByForms.FM Expr) (more : Option Expr) : ByForms.FM Expr := do
      let all (τ x p : Expr) : ByForms.FM Expr := do return mkApp3 (mkConst ``QF.all) c.V τ (← mkLambdaFVars #[x] p)
      withLocalDeclD `f (mkApp c.V f) fun φ => ByForms.withLetter k fun θ => ByForms.withLetter k fun χ => do
        let H ← ByForms.values k (← ByForms.letterFn k θ) χ
        let body ← match more with
          | none => do pure (mkApp3 (mkConst ``QF.imp) c.V H (← ByForms.mkIff (← at_ φ χ) (← at_ φ θ)))
          | some l => ByForms.withLetter l fun y => do
            all (ByForms.tyOf l) y (mkApp3 (mkConst ``QF.imp) c.V H (← ByForms.mkIff ((← at_ φ χ).replaceFVar (mkFVar ⟨`y⟩) y) ((← at_ φ θ).replaceFVar (mkFVar ⟨`y⟩) y)))
        let p ← all f φ (← all (ByForms.tyOf k) θ (← all (ByForms.tyOf k) χ body))
        return mkApp3 (mkConst ``QThm) c.V c.S p
    match K.getAppFnArgs with
    | (``PM.Arg.cls, #[k]) => if !ByForms.isInd k then
        out := out.push (← mkExpectedTypeHint (mkAppN (mkConst ``AnyKind.cong_letter1) #[c.V, c.S, k, ByForms.funInst k]) (← state k (fun φ θ => ByForms.applied K φ #[θ]) none))
    | (_, #[k, l]) =>
      if !ByForms.isInd k then
        out := out.push (← mkExpectedTypeHint (mkAppN (mkConst ``AnyKind.cong_letterL) #[c.V, c.S, k, l, ByForms.funInst k]) (← state k (fun φ θ => ByForms.applied K φ #[θ, mkFVar ⟨`y⟩]) (some l)))
      if !ByForms.isInd l then
        out := out.push (← mkExpectedTypeHint (mkAppN (mkConst ``AnyKind.cong_letterR) #[c.V, c.S, k, l, ByForms.funInst l]) (← state l (fun φ θ => ByForms.applied K φ #[mkFVar ⟨`y⟩, θ]) (some k)))
    | _ => pure ()
  return out
/-- a proof of q by ✱1 to ✱11 from the facts -/
def fromFacts (V S q : Expr) (facts : Array Expr) (fuel million : Nat) (old : Bool := false) : MetaM Expr := do
  let mut goal := q
  let mut goals := #[]
  for f in facts.reverse do
    let (``QThm, #[_, _, e]) := (← whnfR (← instantiateMVars (← inferType f))).getAppFnArgs | throwError "no theorem of a system: {f}"
    goals := goals.push (e, goal)
    goal := mkApp3 (Lean.mkConst ``QF.imp) V e goal
  let mut pf ← try if old then tableau V S goal fuel million else guided V S goal fuel million catch e => throwError "{e.toMessageData}\nleft: {goal}"
  for f in facts, (e, g) in goals.reverse do pf := mkAppN (Lean.mkConst ``QThm.mp) #[V, S, e, g, f, pf]
  return pf
/-- p with xIy written as identity of individuals being given says, or not being given (`yes`), and the proof under that hypothesis H -/
partial def caseI (yes : Bool) (H p : Expr) : ByForms.FM (Expr × Expr) := do
  let V := (← read).V
  if (p.find? (·.isConstOf ``AnyKind.EqI)).isNone then return (p, ← ByForms.lem ``AnyKind.un_refl #[H, p])
  let two (c l : Name) (q r : Expr) : ByForms.FM (Expr × Expr) := do
    let (q', h) ← caseI yes H q
    let (r', h') ← caseI yes H r
    return (mkApp3 (mkConst c) V q' r', ← ByForms.lem l #[H, q, q', r, r', h, h'])
  let bind (c l : Name) (τ f : Expr) : ByForms.FM (Expr × Expr) := do
    withLocalDeclD `u (mkApp V τ) fun u => do
      let (q, h) ← caseI yes H (beta1 f u)
      let f' ← mkLambdaFVars #[u] q
      return (mkApp3 (mkConst c) V τ f', ← ByForms.lem l #[τ, H, f, f', ← mkLambdaFVars #[u] h])
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => let (q', h) ← caseI yes H q; return (mkApp2 (mkConst ``QF.neg) V q', ← ByForms.lem ``AnyKind.un_neg #[H, q, q', h])
  | (``QF.or, #[_, q, r]) => two ``QF.or ``AnyKind.un_or q r
  | (``QF.and, #[_, q, r]) => two ``QF.and ``AnyKind.un_and q r
  | (``QF.imp, #[_, q, r]) => two ``QF.imp ``AnyKind.un_imp q r
  | (``QF.iff, #[_, q, r]) => two ``QF.iff ``AnyKind.un_iff q r
  | (``QF.all, #[_, τ, f]) => bind ``QF.all ``AnyKind.un_all τ f
  | (``QF.ex, #[_, τ, f]) => bind ``QF.ex ``AnyKind.un_ex τ f
  | (``AnyKind.EqI, #[_, x, y]) =>
    if yes then return (mkApp3 (mkConst ``AnyKind.Idn) V x y, ← ByForms.lem ``AnyKind.eqI_case1 #[x, y])
    return (mkApp2 (mkConst ``QF.neg) V (mkApp (mkConst ``PM.WithoutRed.T) V), ← ByForms.lem ``AnyKind.eqI_case0 #[x, y])
  | _ => throwError "caseI: {p}"
/-- the classes and relations of individuals made in one step from the letters at hand, of the kind k: values for an apparent variable -/
def candidates (k : Expr) : ByForms.FM (Array Expr) := do
  let c ← read
  let V := c.V
  let I := Lean.mkConst ``Ty.ind
  let C := mkApp2 (Lean.mkConst ``Ty.fn1) I (mkRawNatLit 0)
  let B := mkApp3 (Lean.mkConst ``Ty.fn2) I I (mkRawNatLit 0)
  let kC := mkApp (Lean.mkConst ``PM.Arg.cls) (mkApp (Lean.mkConst ``PM.Arg.ind) I)
  let mut cs := #[]; let mut rs := #[]; let mut xs := #[]
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isApp && t.appFn! == V then
      let τ ← Tableau.tyForm t.appArg!
      if τ == I then xs := xs.push d.toExpr else if τ == C then cs := cs.push d.toExpr else if τ == B then rs := rs.push d.toExpr
  let a (f x : Expr) := mkAppN (Lean.mkConst ``QF.app1) #[V, I, mkRawNatLit 0, f, x]
  let r (f x y : Expr) := mkAppN (Lean.mkConst ``QF.app2) #[V, I, I, mkRawNatLit 0, f, x, y]
  let and_ (p q : Expr) := mkApp3 (Lean.mkConst ``QF.and) V p q
  let or_ (p q : Expr) := mkApp3 (Lean.mkConst ``QF.or) V p q
  let not_ (p : Expr) := mkApp2 (Lean.mkConst ``QF.neg) V p
  let eq (x y : Expr) := mkApp3 (Lean.mkConst ``AnyKind.EqI) V x y
  let Tm := mkApp (Lean.mkConst ``PM.WithoutRed.T) V
  let some_ (f : Expr → Expr) : MetaM Expr := withLocalDeclD `y (mkApp V I) fun y => do return mkApp3 (Lean.mkConst ``QF.ex) V I (← mkLambdaFVars #[y] (f y))
  let mut out := #[]
  if k == kC then
    withLocalDeclD `x (mkApp V I) fun x => do
      let put (p : Expr) : MetaM Expr := mkLambdaFVars #[x] p
      let mut out := #[]
      for f in rs do out := (out.push (← put (← some_ fun y => r f x y))).push (← put (← some_ fun y => r f y x))
      for f in rs do for g in cs do
        out := (out.push (← put (← some_ fun y => and_ (a g y) (r f x y)))).push (← put (← some_ fun y => and_ (a g y) (r f y x)))
      for f in cs do for g in cs do
        if f != g then
          if (cs.idxOf? f).getD 0 < (cs.idxOf? g).getD 0 then out := (out.push (← put (and_ (a f x) (a g x)))).push (← put (or_ (a f x) (a g x)))
          out := out.push (← put (and_ (a f x) (not_ (a g x))))
          for h in rs do out := (out.push (← put (and_ (a f x) (← some_ fun y => and_ (a g y) (r h x y))))).push (← put (and_ (a f x) (← some_ fun y => and_ (a g y) (r h y x))))
      for f in cs do for h in rs do out := (out.push (← put (and_ (a f x) (← some_ fun y => r h x y)))).push (← put (and_ (a f x) (← some_ fun y => r h y x)))
      for f in rs do for y in xs do out := (out.push (← put (r f x y))).push (← put (r f y x))
      for y in xs do out := out.push (← put (eq x y))
      for f in cs do for y in xs do out := (out.push (← put (and_ (a f x) (not_ (eq x y))))).push (← put (or_ (a f x) (eq x y)))
      out := (out.push (← put (not_ Tm))).push (← put Tm)
      return out
  else if k.isAppOf ``PM.Arg.rel && (k.getArg! 0).isAppOf ``PM.Arg.ind && (k.getArg! 1).isAppOf ``PM.Arg.ind then
    withLocalDeclD `x (mkApp V I) fun x => withLocalDeclD `y (mkApp V I) fun y => do
      let put (p : Expr) : MetaM Expr := mkLambdaFVars #[x, y] p
      let mut out := #[← put (eq x y)]
      for f in rs do out := out.push (← put (r f y x))
      for f in rs do for g in rs do out := out.push (← put (← some_ fun z => and_ (r f x z) (r g z y)))
      for f in rs do for g in rs do out := out.push (← put (← some_ fun z => and_ (r f x z) (r g y z)))
      for f in rs do for g in cs do out := (out.push (← put (and_ (r f x y) (a g y)))).push (← put (and_ (a g x) (r f x y)))
      for f in rs do for g in rs do if (rs.idxOf? f).getD 0 < (rs.idxOf? g).getD 0 then out := out.push (← put (or_ (r f x y) (r g x y)))
      for f in cs do for g in cs do out := out.push (← put (and_ (a f x) (a g y)))
      for f in cs do out := out.push (← put (and_ (a f x) (eq x y)))
      for u in xs do for v in xs do out := out.push (← put (and_ (eq x u) (eq y v)))
      out := (out.push (← put (not_ Tm))).push (← put Tm)
      return out
  else return out
/-- a proof of the formula g in letters from the facts and what is known of identity; if xIy occurs, one where identity is given and one where it is not -/
partial def fromCases (g : Expr) (facts : Array Expr) (level fuel million : Nat) : ByForms.FM Expr := do
  let c ← read
  -- level 9: with little of what is known of identity first, and then with more
  let prove (q : Expr) : MetaM Expr := do
    let agree ← ((letterFacts q).run c).run' {}
    let one (level fuel : Nat) := do fromFacts c.V c.S q (facts ++ (if level ≥ 2 then agree else #[]) ++ (← identityFacts c.V c.S c.low q level)) fuel million
    if level != 9 then return ← one level fuel
    try one 0 150 catch _ => try one 1 250 catch _ => try one 2 fuel catch _ => try one 3 fuel catch e =>
      try fromFacts c.V c.S q (facts ++ agree ++ (← identityFacts c.V c.S c.low q 2)) (3 * fuel) 60 true catch _ => throw e
  let quick (q : Expr) : MetaM Expr := do fromFacts c.V c.S q (facts ++ (← identityFacts c.V c.S c.low q 2)) 140 4
  -- what is to be proved in parts, `e ⊃ g`
  let rec parts (e g : Expr) (leaf quick : Expr → Expr → MetaM Expr) : MetaM Expr := do
    let g := g.headBeta
    let vs := #[c.V, c.S]
    match g.getAppFnArgs with
    | (``QF.and, #[_, p, q]) => return mkAppN (mkConst ``AnyKind.split_and) (vs ++ #[e, p, q, ← parts e p leaf quick, ← parts e q leaf quick])
    | (``QF.iff, #[_, p, q]) =>
      let i (p q : Expr) := mkApp3 (mkConst ``QF.imp) c.V p q
      return mkAppN (mkConst ``AnyKind.split_iff) (vs ++ #[e, p, q, ← parts e (i p q) leaf quick, ← parts e (i q p) leaf quick])
    | (``QF.imp, #[_, p, q]) =>
      match p.headBeta.getAppFnArgs with
      | (``QF.and, #[_, p1, p2]) =>
        let i (p q : Expr) := mkApp3 (mkConst ``QF.imp) c.V p q
        return mkAppN (mkConst ``AnyKind.split_curry) (vs ++ #[e, p1, p2, q, ← parts e (i p1 (i p2 q)) leaf quick])
      | (``QF.ex, #[_, τ, f]) => withLocalDeclD `z (mkApp c.V τ) fun z => do
        return mkAppN (mkConst ``AnyKind.split_ex) (vs ++ #[τ, e, q, f, ← mkLambdaFVars #[z] (← parts e (mkApp3 (mkConst ``QF.imp) c.V (beta1 f z) q) leaf quick)])
      | _ => return mkAppN (mkConst ``AnyKind.split_imp) (vs ++ #[e, p, q, ← parts (mkApp3 (mkConst ``QF.and) c.V e p) q leaf quick])
    | (``QF.all, #[_, τ, f]) => withLocalDeclD `z (mkApp c.V τ) fun z => do
      return mkAppN (mkConst ``AnyKind.split_all) (vs ++ #[τ, e, f, ← mkLambdaFVars #[z] (← parts e (beta1 f z) leaf quick)])
    | (``QF.ex, #[_, τ, f]) =>
      let τ ← Tableau.tyForm τ
      if τ.isConstOf ``Ty.ind then return ← leaf e g
      try quick e g catch _ =>
      let k := ByForms.kindOfTy τ
      let tries ← ((candidates k).run c).run' {}
      for ψ in tries do
        let r ← observing? do
          let (got, B', h, B'', n) ← ((do
            let some got ← ByForms.given k ψ | throwError "not given"
            ByForms.withLetter k fun z => do
              let (B', h) ← ByForms.under k ψ z (← ByForms.values k ψ z) (beta1 f z)
              let (B'', n) ← ByForms.norm B'
              return (got, B', ← mkLambdaFVars #[z] h, B'', n) : ByForms.FM (Expr × Expr × Expr × Expr × Expr)).run c).run' {}
          let H ← ((ByForms.withLetter k fun z => do mkLambdaFVars #[z] (← ByForms.values k ψ z) : ByForms.FM Expr).run c).run' {}
          let r ← parts e B'' quick quick
          return mkAppN (mkConst ``AnyKind.witness_by) (vs ++ #[τ, e, B', B'', H, f, got, h, n, r])
        if let some r := r then return r
      leaf e g
    | _ => leaf e g
  let prove (q : Expr) : MetaM Expr := do
    let whole := try some <$> fromFacts c.V c.S q facts 200 million catch _ => pure none
    if let some r ← whole then return r
    let Tm := mkApp (mkConst ``PM.WithoutRed.T) c.V
    let i (e g : Expr) := mkApp3 (mkConst ``QF.imp) c.V e g
    let r ← parts Tm q (fun e g => prove (i e g)) (fun e g => quick (i e g))
    return mkAppN (mkConst ``QThm.mp) #[c.V, c.S, Tm, q, mkAppN (mkConst ``PM.WithoutRed.T_thm) #[c.V, c.S], r]
  if (g.find? (·.isConstOf ``AnyKind.EqI)).isNone then return ← prove g
  let J := mkApp (mkConst ``AnyKind.IdG) c.V
  let nJ := mkApp2 (mkConst ``QF.neg) c.V J
  let (g0, h0) ← caseI false nJ g
  let (g0', n0) ← ByForms.norm g0
  let r0 ← prove (mkApp3 (mkConst ``QF.imp) c.V nJ g0')
  let (g1, h1) ← caseI true J g
  let (g1', n1) ← ByForms.norm g1
  let r1 ← prove (mkApp3 (mkConst ``QF.imp) c.V J g1')
  return mkAppN (mkConst ``AnyKind.by_idG) #[c.V, c.S, g, g0, g0', g1, g1', h0, n0, r0, h1, n1, r1]
/-- a theorem of a system S that is as the third reading asks -/
def provedByForms (hS p : Expr) (facts : Array Expr) (fuel million level : Nat) : MetaM Expr := do
  let c ← formsCtx hS
  let ((q, h, pf), _) ← ((do
    let (q, h) ← ByForms.norm p
    return (q, h, ← fromCases q facts level fuel million) : ByForms.FM (Expr × Expr × Expr)).run c).run {}
  return mkAppN (mkConst ``QThm.mp) #[c.V, c.S, q, p, pf, ← mkAppM ``qiffMpr #[h]]
/-- `byForms% hS [f₁, …] n`, or `byForms% hS 1 [f₁, …] n` and `byForms% hS 2 [f₁, …] n` with what is known of identity -/
elab "byForms% " hS:term:max l:(num)? "[" fs:term,* "]" n:num : term <= ty => do
  let ty ← instantiateMVars ty
  let (``QThm, #[_, _, p]) := (← whnfR ty).getAppFnArgs | throwError "no theorem of a system: {ty}"
  let get (h : Syntax) : TermElabM Expr := do
    let h ← elabTerm h none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars h
  let hS ← get hS
  let fs ← fs.getElems.mapM fun f => get f
  withOptions (fun o => maxRecDepth.set o 100000) <| provedByForms hS p fs n.getNat 600 (match l with | some l => l.getNat | none => 0)
/-- a proof of `p ⊃ (H ⊃ … G)`, where H says of a letter b in p what its values are: they are put for b, and so on -/
partial def heldFrom (c : ByForms.Ctx) (cur G : Expr) (facts : Array Expr) (fuel level : Nat) : ByForms.FM Expr := do
  if let (``QF.imp, #[_, H, R]) := G.headBeta.getAppFnArgs then
    let letters := (collectFVars {} cur).fvarIds
    for y in letters do
      let τ ← whnfR (← inferType (.fvar y))
      unless τ.isApp && τ.appFn! == c.V do continue
      let k := ByForms.kindOfTy (← Tableau.tyForm τ.appArg!)
      if ByForms.isInd k then continue
      let some (ψ, .straight) ← ByForms.valuesForm? k (.fvar y) (← plain H) | continue
      let H' ← ByForms.values k ψ (.fvar y)
      let (cur', h) ← ByForms.underNorm k ψ (.fvar y) H' cur
      let r ← heldFrom c cur' R facts fuel level
      return mkAppN (mkConst ``AnyKind.held_let) #[c.V, c.S, H', cur, cur', R, h, r]
  let (g, h) ← ByForms.norm G
  let q := mkApp3 (mkConst ``QF.imp) c.V cur g
  let r ← fromCases q facts level fuel 600
  return mkAppN (mkConst ``AnyKind.held_end) #[c.V, c.S, cur, G, g, h, r]
where
  /-- the quantifiers made plain -/
  plain (H : Expr) : MetaM Expr := do
    let H := H.headBeta
    let H ← if H.isAppOf ``QF.iff then pure H else whnfR H
    match H.getAppFnArgs with
    | (``QF.all, #[V, τ, f]) => withLocalDeclD `t (mkApp V τ) fun t => do return mkApp3 (mkConst ``QF.all) V τ (← mkLambdaFVars #[t] (← plain (beta1 f t)))
    | _ => return H
/-- `held% hS l [f₁, …] n` is a proof of `p ⊃ (H ⊃ … G)`, where p is a proposition with some letters and H, … say what they are -/
elab "held% " hS:term:max l:num "[" fs:term,* "]" n:num : term <= ty => do
  let ty ← instantiateMVars ty
  let (``QThm, #[_, _, pG]) := (← whnfR ty).getAppFnArgs | throwError "no theorem of a system: {ty}"
  let (``QF.imp, #[_, p, G]) := pG.headBeta.getAppFnArgs | throwError "no implication"
  let get (h : Syntax) : TermElabM Expr := do
    let h ← elabTerm h none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars h
  let c ← formsCtx (← get hS)
  let fs ← fs.getElems.mapM fun f => get f
  withOptions (fun o => maxRecDepth.set o 100000) do
    let (r, _) ← ((do
      let (q, h) ← ByForms.norm p
      let r ← heldFrom c q G fs n.getNat l.getNat
      return mkAppN (mkConst ``AnyKind.held_start) #[c.V, c.S, p, q, G, h, r] : ByForms.FM Expr).run c).run {}
    return r
/-- `proved% l n` is a proof of a proposition about every system that is as the third reading asks, found as by `byForms% hS l [] n` -/
elab "proved% " l:num n:num : term <= ty => do
  withOptions (fun o => maxRecDepth.set o 100000) <| forallTelescope (← instantiateMVars ty) fun xs p => do
    let some hS ← xs.findM? fun x => return (← whnfR (← inferType x)).isAppOf ``Presupposes | throwError "no premise about the system"
    let (``QThm, #[_, _, p]) := (← whnfR p).getAppFnArgs | throwError "no theorem of a system: {p}"
    mkLambdaFVars xs (← provedByForms hS p #[] n.getNat 600 l.getNat)
/-- that there is a letter with the values ψ, the formula written out -/
def givenFacts (c : ByForms.Ctx) (k ψ : Expr) : MetaM Expr := withOptions (fun o => maxRecDepth.set o 100000) do
  let ((r, p), _) ← ((do
    let r ← ByForms.given k ψ
    let p ← ByForms.withLetter k fun b => do ByForms.mkEx k b (← ByForms.values k ψ b)
    return (r, p) : ByForms.FM (Option Expr × Expr)).run { c with loud := true }).run {}
  let some r := r | throwError "not given: {ψ}"
  let ty := mkApp3 (mkConst ``QThm) c.V c.S p
  return ← mkExpectedTypeHint r ty
/-- `given% hS k ψ`: that there is a letter of the kind k with the values ψ -/
elab "given% " hS:term:max k:term:max ψ:term : term => do
  let get (h : Syntax) (ty : Option Expr) : TermElabM Expr := do
    let h ← elabTermEnsuringType h ty
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars h
  let hS ← get hS none
  let c ← formsCtx hS
  let k ← get k (some (mkConst ``PM.Arg))
  let k ← ByForms.kindForm k
  let ty ← match k.getAppFnArgs with
    | (``PM.Arg.cls, #[m]) => return ← givenFacts c k (← get ψ (some (← mkArrow (mkApp c.V (ByForms.tyOf m)) (mkApp (mkConst ``QF) c.V))))
    | (``PM.Arg.rel, #[m, n]) => mkArrow (mkApp c.V (ByForms.tyOf m)) (← mkArrow (mkApp c.V (ByForms.tyOf n)) (mkApp (mkConst ``QF) c.V))
    | _ => throwError "no class or relation"
  givenFacts c k (← get ψ (some ty))
end SpareRed

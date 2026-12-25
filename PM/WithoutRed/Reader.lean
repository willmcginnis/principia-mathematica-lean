import PM.WithoutRed.ReadTables
/-! The program described in PM/WithoutRed/ReadSymbols.lean. With `tables` it also puts away classes and relations of which it is said what they are (PM/WithoutRed/ReadTables.lean). -/
register_option pm.readTables : Bool := { defValue := false, descr := "PM/WithoutRed/Reader.lean: also put away the apparent classes and relations that are determined" }
namespace SymbolReader
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
structure Ctx where
  M : Expr
  g : Expr
  /-- a letter i with a proof of `∀ x y, Ho i x y ↔ Same x y`: identity is predicative -/
  idt : Option (Expr × Expr) := none
  /-- a proof that it is not -/
  no : Option Expr := none
  /-- also put away the apparent classes and relations that are determined, and look for comprehension with an idle argument -/
  tables : Bool := false
structure St where
  /-- which formulas have a predicative function, with the proof -/
  comps : Std.HashMap Expr (Option Expr) := {}
  /-- what has been read -/
  seen : Std.HashMap Expr (Expr × Expr) := {}
  /-- symbols and conditions that have been read at new letters: the letters are bound -/
  seenAt : Std.HashMap Expr (Expr × Expr) := {}
abbrev R := ReaderT Ctx (StateRefT St MetaM)
/-- a proposition, and a proof that the one at hand is equivalent to it -/
structure Rd where
  P : Expr
  pf : Expr
  /-- the proposition at hand, where it is known without asking for the type of `pf` -/
  L : Option Expr := none
deriving Inhabited
def T : Expr := mkConst ``True
def F : Expr := mkConst ``False
def isT (e : Expr) : Bool := e.isConstOf ``True
def isF (e : Expr) : Bool := e.isConstOf ``False
/-- the constant applied; the types are left to the kernel where every argument is given -/
def ap (n : Name) (as : Array (Option Expr)) : R Expr := do
  if as.all Option.isSome && (← getConstInfo n).levelParams.isEmpty then return mkAppN (mkConst n) (as.map Option.get!)
  mkAppOptM n as
def tidy (n : Name) (as : Array Expr) : R Expr := mkAppM (`PM.WithoutRed.Sem.Tidy ++ n) as
def den (τ : Expr) : R Expr := do return mkApp2 (mkConst ``PStruct.den) (← read).M τ
/-- one of the lemmas of `Tidy` with all its arguments, the implicit ones too: nothing has to be found by unification, which took most of the time of a long reading -/
def td (n : Name) (as : Array Expr) : Expr := mkAppN (mkConst (`PM.WithoutRed.Sem.Tidy ++ n)) as
def refl (P : Expr) : Rd := ⟨P, mkApp (mkConst ``Iff.refl) P, some P⟩
def trans (P0 : Expr) (h : Expr) (r : Rd) : Rd := ⟨r.P, mkApp5 (mkConst ``Iff.trans) P0 (r.pf.getAppArgs[0]?.getD r.P) r.P h r.pf, none⟩
def kindOf (k : Expr) : MetaM Expr := whnfR k
partial def tyOf (k : Expr) : MetaM Expr := do
  let k ← whnfR k
  match k.getAppFnArgs with
  | (``Arg.ind, #[a]) => return a
  | (``Arg.cls, #[j]) => return mkApp (mkConst ``Ty.pred1) (← tyOf j)
  | (``Arg.rel, #[i, j]) => return mkApp2 (mkConst ``Ty.pred2) (← tyOf i) (← tyOf j)
  | _ => throwError "no kind: {k}"
def isInd (k : Expr) : Bool := k.isAppOf ``Arg.ind
def appSym (k φ : Expr) : R Expr := do if isInd k then return φ else return mkApp3 (mkConst ``Arg.app) (← den' ) k φ
where den' : R Expr := do return mkApp (mkConst ``PStruct.den) (← read).M
/-- the letter that gives the symbol X, if it is one -/
partial def letter? (k X : Expr) : MetaM (Option Expr) := do
  let X := X.consumeMData.headBeta
  if isInd k then
    if let (``Arg.app, #[_, _, x]) := X.getAppFnArgs then return some x
    return some X
  match X.getAppFnArgs with
  | (``Arg.app, #[_, _, φ]) => return some φ
  | _ => if X.isLambda then
      let Y := X.eta
      if Y != X then return ← letter? k Y
    return none
/-! ### with the obvious simplifications -/
/-- the sides of the equivalence that h proves -/
def lhs (h : Expr) : MetaM Expr := do
  let t ← whnfR (← inferType h)
  let (``Iff, #[p, _]) := t.getAppFnArgs | throwError "no equivalence: {t}"
  return p
/-- the proposition that r is about -/
def Rd.left (r : Rd) : MetaM Expr := match r.L with | some p => return p | none => lhs r.pf
def sAnd (p q : Expr) (a b : Rd) : R Rd := do
  let L := some (mkAnd p q)
  if isF a.P then return ⟨F, td `andF #[p, q, a.pf], L⟩
  if isF b.P then return ⟨F, td `andF' #[q, p, b.pf], L⟩
  if isT a.P then return ⟨b.P, td `andT #[p, q, b.P, a.pf, b.pf], L⟩
  if isT b.P then return ⟨a.P, td `andT' #[p, q, a.P, a.pf, b.pf], L⟩
  return ⟨mkAnd a.P b.P, mkAppN (mkConst ``and_congr) #[p, a.P, q, b.P, a.pf, b.pf], L⟩
def sOr (p q : Expr) (a b : Rd) : R Rd := do
  let L := some (mkOr p q)
  if isT a.P then return ⟨T, td `orT #[p, q, a.pf], L⟩
  if isT b.P then return ⟨T, td `orT' #[q, p, b.pf], L⟩
  if isF a.P then return ⟨b.P, td `orF #[p, q, b.P, a.pf, b.pf], L⟩
  if isF b.P then return ⟨a.P, td `orF' #[p, q, a.P, a.pf, b.pf], L⟩
  return ⟨mkOr a.P b.P, mkAppN (mkConst ``or_congr) #[p, a.P, q, b.P, a.pf, b.pf], L⟩
def sNot (a : Rd) : R Rd := do
  let p ← a.left
  let L := some (mkNot p)
  if isT a.P then return ⟨F, td `notT #[p, a.pf], L⟩
  if isF a.P then return ⟨T, td `notF #[p, a.pf], L⟩
  return ⟨mkNot a.P, mkAppN (mkConst ``not_congr) #[p, a.P, a.pf], L⟩
def sImp (p q : Expr) (a b : Rd) : R Rd := do
  let L := some (← mkArrow p q)
  if isT b.P then return ⟨T, td `impT' #[q, p, b.pf], L⟩
  if isF a.P then return ⟨T, td `impF #[p, q, a.pf], L⟩
  if isT a.P then return ⟨b.P, td `impT #[p, q, b.P, a.pf, b.pf], L⟩
  if a.P == b.P then return ⟨T, td `impSelf #[p, q, a.P, a.pf, b.pf], L⟩
  if isF b.P then return ⟨mkNot a.P, td `impF' #[p, q, a.P, a.pf, b.pf], L⟩
  return ⟨← mkArrow a.P b.P, mkAppN (mkConst ``imp_congr) #[p, q, a.P, b.P, a.pf, b.pf], L⟩
def sIff (a b : Rd) : R Rd := do
  let p ← a.left; let q ← b.left
  let L := some (mkApp2 (mkConst ``Iff) p q)
  if a.P == b.P then return ⟨T, td `iffSelf #[p, q, a.P, a.pf, b.pf], L⟩
  if isT a.P then return ⟨b.P, td `iffT #[p, q, b.P, a.pf, b.pf], L⟩
  if isT b.P then return ⟨a.P, td `iffT' #[p, q, a.P, a.pf, b.pf], L⟩
  if isF a.P then return ⟨mkNot b.P, td `iffF #[p, q, b.P, a.pf, b.pf], L⟩
  if isF b.P then return ⟨mkNot a.P, td `iffF' #[p, q, a.P, a.pf, b.pf], L⟩
  return ⟨mkApp2 (mkConst ``Iff) a.P b.P, mkAppN (mkConst ``iff_congr) #[p, a.P, q, b.P, a.pf, b.pf], L⟩
def allCongr (d p q h : Expr) : Expr := mkApp4 (mkConst ``forall_congr' [1]) d p q h
def exCongr (d p q h : Expr) : Expr := mkApp4 (mkConst ``exists_congr [1]) d p q h
/-- under a quantifier; `f x` is the proposition at x and r what it comes to -/
def sAll (d : Expr) (f : Expr → R Rd) (n : Name := `x) : R Rd := withLocalDeclD n d fun x => do
  let r ← f x
  let h ← mkLambdaFVars #[x] r.pf
  let p ← r.left
  let L := some (← mkForallFVars #[x] p)
  let p ← mkLambdaFVars #[x] p
  if isT r.P then return ⟨T, td `allT #[d, p, h], L⟩
  return ⟨← mkForallFVars #[x] r.P, allCongr d p (← mkLambdaFVars #[x] r.P) h, L⟩
def sEx (d : Expr) (f : Expr → R Rd) (n : Name := `x) : R Rd := withLocalDeclD n d fun x => do
  let r ← f x
  let h ← mkLambdaFVars #[x] r.pf
  let p ← mkLambdaFVars #[x] (← r.left)
  let L := some (mkApp2 (mkConst ``Exists [1]) d p)
  if isF r.P then return ⟨F, td `exF #[d, p, h], L⟩
  let q ← mkLambdaFVars #[x] r.P
  return ⟨mkApp2 (mkConst ``Exists [1]) d q, exCongr d p q h, L⟩
/-- `Iff.trans h k`, k being about q and coming to r -/
def tr3 (h q r k : Expr) : MetaM Expr := do
  if k.isAppOfArity ``Iff.refl 1 then return h
  if h.isAppOfArity ``Iff.refl 1 then return k
  return mkAppN (mkConst ``Iff.trans) #[← lhs h, q, r, h, k]
def via (h : Expr) (r : Rd) : R Rd := do
  if r.pf.isAppOfArity ``Iff.refl 1 then return ⟨r.P, h, none⟩
  let p ← lhs h
  return ⟨r.P, mkAppN (mkConst ``Iff.trans) #[p, ← r.left, r.P, h, r.pf], some p⟩
/-! ### the atoms -/
def inP (k φ χ : Expr) : R Expr := do return mkApp4 (mkConst ``Sem.In) (← read).M k φ χ
def hoP (k l ρ χ ζ : Expr) : R Expr := do return mkAppN (mkConst ``Sem.Ho) #[(← read).M, k, l, ρ, χ, ζ]
def sameP (k χ ζ : Expr) : R Expr := do return mkApp4 (mkConst ``Sem.Same) (← read).M k χ ζ
/-- `Same k χ ζ`, written out down to individuals and the letters' own values -/
def sameRd (k χ ζ : Expr) : R Rd := do
  if χ == ζ then return ⟨T, ← tidy `isT #[← ap ``same_refl #[(← read).M, k, χ]], none⟩
  match k.getAppFnArgs with
  | (``Arg.cls, #[j]) =>
    let j ← kindOf j
    sAll (← den (← tyOf j)) (n := `u) fun u => do sIff (refl (← inP j χ u)) (refl (← inP j ζ u))
  | (``Arg.rel, #[i, j]) =>
    let i ← kindOf i; let j ← kindOf j
    sAll (← den (← tyOf i)) (n := `u) fun u => do sAll (← den (← tyOf j)) (n := `v) fun v => do sIff (refl (← hoP i j χ u v)) (refl (← hoP i j ζ u v))
  | _ => return refl (← sameP k χ ζ)
/-- what a letter of a kind has for values: `fun u => P u`, or for two -/
structure Table where
  k : Expr
  args : Array Expr
  P : Expr
deriving Inhabited
/-- the table of a letter φ, if P is one: φ -/
def Table.letter? (t : Table) : MetaM (Option Expr) := do
  lambdaBoundedTelescope t.P t.args.size fun us b => do
    let (n, as) := b.getAppFnArgs
    if t.args.size == 1 && n == ``Sem.In && as.size == 4 && as[3]! == us[0]! && !as[2]!.containsFVar us[0]!.fvarId! then return some as[2]!
    if t.args.size == 2 && n == ``Sem.Ho && as.size == 6 && as[4]! == us[0]! && as[5]! == us[1]! && !(us.any fun u => as[3]!.containsFVar u.fvarId!) then return some as[3]!
    return none
/-- `θ has the table` -/
def Table.at_ (t : Table) (θ : Expr) : R Expr := do
  match t.args with
  | #[j] => withLocalDeclD `u (← den (← tyOf j)) fun u => do mkForallFVars #[u] (mkApp2 (mkConst ``Iff) (← inP j θ u) (mkApp t.P u).headBeta)
  | #[i, j] => withLocalDeclD `u (← den (← tyOf i)) fun u => do withLocalDeclD `v (← den (← tyOf j)) fun v => do
      mkForallFVars #[u, v] (mkApp2 (mkConst ``Iff) (← hoP i j θ u v) (mkApp2 t.P u v).headBeta)
  | _ => throwError "table"
/-- something put for a letter θ: a table, with a proof h that θ has it; or another individual e, with a proof that θ is identical with it -/
inductive Put where
  | table (t : Table) (h : Expr)
  | point (e h : Expr)
mutual
/-- Q with θ put away -/
partial def put (θ : Expr) (s : Put) (Q : Expr) : R Rd := do
  let Q := Q.consumeMData.headBeta
  if !Q.containsFVar θ.fvarId! then return refl Q
  return { (← put' θ s Q) with L := some Q }
partial def put' (θ : Expr) (s : Put) (Q : Expr) : R Rd := do
  let M := (← read).M; let g := (← read).g
  match Q with
  | .forallE n d b _ =>
    if !b.hasLooseBVars then if (← inferType d).isProp then return ← sImp d b (← put θ s d) (← put θ s b)
    if d.containsFVar θ.fvarId! then throwError "a type"
    sAll d (fun x => put θ s (b.instantiate1 x)) n
  | _ =>
  match Q.getAppFnArgs with
  | (``And, #[p, q]) => sAnd p q (← put θ s p) (← put θ s q)
  | (``Or, #[p, q]) => sOr p q (← put θ s p) (← put θ s q)
  | (``Not, #[p]) => sNot (← put θ s p)
  | (``Iff, #[p, q]) => sIff (← put θ s p) (← put θ s q)
  | (``Exists, #[d, f]) => sEx d (fun x => put θ s (mkApp f x).headBeta) (if f.isLambda then f.bindingName! else `x)
  | (``Sem.Same, #[_, k, χ, ζ]) =>
    let .point e h := s | throwError "identity of functions"
    let χ' := χ.replaceFVar θ e; let ζ' := ζ.replaceFVar θ e
    -- `θ = ζ ≡ e = ζ`
    let P := mkApp4 (mkConst ``Sem.Same) M k χ' ζ'
    let hχ ← if χ == θ then pure h else ap ``same_refl #[M, k, χ]
    let hζ ← if ζ == θ then pure h else ap ``same_refl #[M, k, ζ]
    let sy (h : Expr) := mkAppM ``same_symm #[g, h]
    let tr (a b : Expr) := mkAppM ``same_trans #[a, b]
    let there ← withLocalDeclD `i Q fun i => do mkLambdaFVars #[i] (← tr (← tr (← sy hχ) i) hζ)
    let back ← withLocalDeclD `i P fun i => do mkLambdaFVars #[i] (← tr (← tr hχ i) (← sy hζ))
    let r := mkApp4 (mkConst ``Iff.intro) Q P there back
    if χ' == ζ' then return ← via r ⟨T, ← tidy `isT #[← ap ``same_refl #[M, k, χ']], none⟩
    return ⟨P, r, none⟩
  | (``Sem.In, #[_, k, κ, χ]) =>
    match s with
    | .point e h =>
      if κ == θ then throwError "a point"
      return ⟨← inP k κ e, ← mkAppOptM ``in_congr #[M, g, k, κ, χ, e, h], none⟩
    | .table t h =>
      if κ == θ then
        if χ.containsFVar θ.fvarId! then throwError "of itself"
        return ⟨(mkApp t.P χ).headBeta, mkApp h χ, none⟩
      if let some θ' ← t.letter? then return ⟨← inP k κ θ', ← mkAppOptM ``in_congr #[M, g, k, κ, χ, θ', ← sameOf t θ θ' h], none⟩
      let P ← exTable t fun ζ => inP k κ ζ
      let pf ← match t.args with
        | #[j] => mkAppOptM ``in_tab1 #[M, g, j, κ, t.P, θ, h]
        | #[i, j] => mkAppOptM ``in_tab2 #[M, g, i, j, κ, t.P, θ, h]
        | _ => throwError "table"
      return ⟨P, pf, none⟩
  | (``Sem.Ho, #[_, k, l, ρ, χ, ζ]) =>
    match s with
    | .point e h =>
      if ρ == θ then throwError "a point"
      let χ' := if χ == θ then e else χ; let ζ' := if ζ == θ then e else ζ
      if isInd k && isInd l then
        let hχ ← if χ == θ then pure h else ap ``same_refl #[M, k, χ]
        let hζ ← if ζ == θ then pure h else ap ``same_refl #[M, l, ζ]
        return ⟨← hoP k l ρ χ' ζ', ← mkAppOptM ``ho_id #[M, g, none, ρ, χ, χ', ζ, ζ', hχ, hζ], none⟩
      throwError "a relation of an individual to a function"
    | .table t h =>
      if ρ == θ then
        if χ.containsFVar θ.fvarId! || ζ.containsFVar θ.fvarId! then throwError "of itself"
        return ⟨(mkApp2 t.P χ ζ).headBeta, mkApp2 h χ ζ, none⟩
      if χ == θ && ζ == θ then
        -- first the one, then the other
        withLocalDeclD `z (← inferType ζ) fun z => do
          let hz ← t.at_ z
          withLocalDeclD `hz hz fun hz => do
            let r1 ← put θ s (← hoP k l ρ θ z)
            let r2 ← put z (.table t hz) r1.P
            let pf := (← mkLambdaFVars #[z, hz] (← via r1.pf r2).pf)
            return ⟨r2.P, (mkApp2 pf θ h).headBeta, none⟩
      else
        let left := χ == θ
        let mk (ζ' : Expr) := if left then hoP k l ρ ζ' ζ else hoP k l ρ χ ζ'
        if let some θ' ← t.letter? then
          let s ← sameOf t θ θ' h
          return ⟨← mk θ', ← if left then mkAppOptM ``ho_l #[M, g, k, l, mkConst ``trivial, ρ, θ, θ', ζ, s] else mkAppOptM ``ho_r #[M, g, k, l, mkConst ``trivial, ρ, χ, θ, θ', s], none⟩
        let P ← exTable t mk
        let C ← withLocalDeclD `z (← inferType θ) fun z => do mkLambdaFVars #[z] (← t.at_ z)
        let hC ← withLocalDeclD `z (← inferType θ) fun z => do withLocalDeclD `w (← inferType θ) fun w => do
          withLocalDeclD `h (← t.at_ z) fun h => do withLocalDeclD `h' (← t.at_ w) fun h' => do
            mkLambdaFVars #[z, w, h, h'] (← match t.args with
              | #[j] => mkAppOptM ``same1 #[M, j, t.P, z, w, h, h']
              | #[i, j] => mkAppOptM ``same2 #[M, i, j, t.P, z, w, h, h']
              | _ => throwError "table")
        let pf ← if left then mkAppOptM ``ho_tab_l #[M, g, k, l, mkConst ``trivial, C, hC, ρ, θ, h, ζ] else mkAppOptM ``ho_tab_r #[M, g, k, l, mkConst ``trivial, C, hC, ρ, θ, h, χ]
        return ⟨P, pf, none⟩
  | _ => throwError "put: {Q}"
/-- the table t being that of the letter θ', and h saying that θ has it: that they give the same -/
partial def sameOf (t : Table) (θ θ' h : Expr) : R Expr := do
  -- `Same θ θ'` is by its definition what h says
  let P ← sameP t.k θ θ'
  mkExpectedTypeHint h P
partial def exTable (t : Table) (f : Expr → R Expr) : R Expr := do
  let d ← den (← tyOf t.k)
  withLocalDeclD `z d fun z => do return mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[z] (mkAnd (← t.at_ z) (← f z)))
end
/-! ### one individual put for another under a quantifier -/
/-- P as `x ≈ e ∧ Q`, x not being in e -/
partial def pull (x P : Expr) : R (Option (Expr × Expr × Expr)) := do
  let c ← read
  match P.getAppFnArgs with
  | (``Sem.Same, #[_, k, a, b]) =>
    unless isInd k do return none
    if a == x && !b.containsFVar x.fvarId! then return some (b, T, ← mkAppOptM ``Tidy.pt #[c.M, none, x, b])
    if b == x && !a.containsFVar x.fvarId! then return some (a, T, ← mkAppOptM ``Tidy.pt' #[c.M, c.g, none, x, a])
    return none
  | (``And, #[p, q]) =>
    if let some (e, p', h) ← pull x p then return some (e, mkAnd p' q, ← mkAppOptM ``Tidy.ptL #[p, q, p', none, h])
    if let some (e, q', h) ← pull x q then return some (e, mkAnd p q', ← mkAppOptM ``Tidy.ptR #[p, q, q', none, h])
    return none
  | _ => return none
/-- `∃ x, Px` or `∀ x, Px → Qx`, where Px says that x is e -/
def point (r : Rd) : R Rd := do
  let c ← read
  match r.P with
  | .forallE _ d (.forallE _ p q _) _ =>
    unless d.isAppOfArity ``PStruct.den 2 && d.appArg!.isConstOf ``Ty.ind do return r
    if q.hasLooseBVar 0 then return r
    let go : R (Option Rd) := withLocalDeclD `x d fun x => do
      let p := p.instantiate1 x
      unless (← inferType p).isProp do return none
      let q := (q.lowerLooseBVars 1 1).instantiate1 x
      let some (e, p', h) ← pull x p | return none
      withLocalDeclD `hx (mkApp4 (mkConst ``Sem.Same) c.M ind0 x e) fun hx => do
        let P1 ← mkArrow p' q
        let s ← put x (.point e hx) P1
        let hf ← mkLambdaFVars #[x] h
        let hs ← mkLambdaFVars #[x, hx] s.pf
        let pf ← mkAppOptM ``Tidy.allPt #[c.M, none, e, ← mkLambdaFVars #[x] p, ← mkLambdaFVars #[x] p', ← mkLambdaFVars #[x] q, s.P, hf, hs]
        return some ⟨s.P, ← tr3 r.pf r.P s.P pf, r.L⟩
    try if let some r' ← go then return r' else return r
    catch e => do
      if (← IO.getEnv "WHY").isSome then logInfo m!"no point in {r.P}: {e.toMessageData}"
      return r
  | _ =>
    let (``Exists, #[d, f]) := r.P.getAppFnArgs | return r
    unless d.isAppOfArity ``PStruct.den 2 && d.appArg!.isConstOf ``Ty.ind do return r
    let go : R (Option Rd) := withLocalDeclD `x d fun x => do
      let p := (mkApp f x).headBeta
      let some (e, p', h) ← pull x p | return none
      withLocalDeclD `hx (mkApp4 (mkConst ``Sem.Same) c.M ind0 x e) fun hx => do
        let s ← put x (.point e hx) p'
        let hf ← mkLambdaFVars #[x] h
        let hs ← mkLambdaFVars #[x, hx] s.pf
        let pf ← mkAppOptM ``Tidy.exPt #[c.M, none, e, f, ← mkLambdaFVars #[x] p', s.P, hf, hs]
        return some ⟨s.P, ← tr3 r.pf r.P s.P pf, r.L⟩
    try if let some r' ← go then return r' else return r
    catch e => do
      if (← IO.getEnv "WHY").isSome then logInfo m!"no point in {r.P}: {e.toMessageData}"
      return r
where ind0 : Expr := mkApp (mkConst ``Arg.ind) (mkConst ``Ty.ind)
/-- a quantifier over individuals whose variable does not occur, where there are individuals -/
def idle (d : Expr) (r : Rd) (all : Bool) : R Rd := do
  let c ← read
  let some no := c.no | return r
  unless d.isAppOfArity ``PStruct.den 2 && d.appArg!.isConstOf ``Ty.ind do return r
  let p? ← if all then match r.P with
      | .forallE _ d' b _ => pure (if d' == d && !b.hasLooseBVars then some b else none)
      | _ => pure none
    else match r.P.getAppFnArgs with
      | (``Exists, #[d', .lam _ _ b _]) => pure (if d' == d && !b.hasLooseBVars then some b else none)
      | _ => pure none
  let some p := p? | return r
  let k := Expr.lam `x d (mkApp (mkConst ``Iff.refl) p) .default
  let f := Expr.lam `x d p .default
  let h ← mkAppOptM (if all then ``allIdle else ``exIdle) #[none, none, ← mkAppM ``two #[c.g, no], f, p, k]
  return ⟨p, ← tr3 r.pf r.P p h, r.L⟩
def qAll (d : Expr) (f : Expr → R Rd) (n : Name := `x) : R Rd := do idle d (← point (← sAll d f n)) true
def qEx (d : Expr) (f : Expr → R Rd) (n : Name := `x) : R Rd := do idle d (← point (← sEx d f n)) false
/-! ### comprehension -/
mutual
/-- P with the letter i put for identity between individuals -/
partial def putId (i hi : Expr) (P : Expr) : R Rd := do
  let P := P.consumeMData.headBeta
  return { (← putId' i hi P) with L := some P }
partial def putId' (i hi : Expr) (P : Expr) : R Rd := do
  match P with
  | .forallE n d b _ =>
    if !b.hasLooseBVars then if (← inferType d).isProp then return ← sImp d b (← putId i hi d) (← putId i hi b)
    sAll d (fun x => putId i hi (b.instantiate1 x)) n
  | _ =>
  match P.getAppFnArgs with
  | (``And, #[p, q]) => sAnd p q (← putId i hi p) (← putId i hi q)
  | (``Or, #[p, q]) => sOr p q (← putId i hi p) (← putId i hi q)
  | (``Not, #[p]) => sNot (← putId i hi p)
  | (``Iff, #[p, q]) => sIff (← putId i hi p) (← putId i hi q)
  | (``Exists, #[d, f]) => sEx d (fun x => putId i hi (mkApp f x).headBeta) (if f.isLambda then f.bindingName! else `x)
  | (``Sem.Same, #[_, k, χ, ζ]) =>
    if isInd k then return ⟨← hoP k k i χ ζ, ← mkAppM ``Iff.symm #[mkApp2 hi χ ζ], none⟩
    return refl P
  | _ => return refl P
end
/-- P as a formula, with a proof that the formula is true if and only if P -/
partial def formula (P : Expr) : R (Expr × Expr) := do
  let M := (← read).M
  let V := mkApp (mkConst ``PStruct.den) M
  let P := P.consumeMData.headBeta
  let lt (d : Expr) : R Expr := do
    let (``PStruct.den, #[_, τ]) := d.getAppFnArgs | throwError "no letter: {d}"
    return τ
  let bin (q rd : Name) (p r : Expr) : R (Expr × Expr) := do
    let (a, h) ← formula p; let (b, k) ← formula r
    let c ← mkAppM (match rd with | ``Read.and => ``and_congr | ``Read.or => ``or_congr | ``Read.imp => ``imp_congr | _ => ``iff_congr) #[h, k]
    return (mkApp3 (mkConst q) V a b, ← mkAppM ``Iff.trans #[← ap rd #[M, a, b], c])
  let quant (d : Expr) (b : Expr → Expr) (all : Bool) : R (Expr × Expr) := do
    let τ ← lt d
    withLocalDeclD `x d fun x => do
      let (a, h) ← formula (b x)
      let a ← mkLambdaFVars #[x] a; let h ← mkLambdaFVars #[x] h
      return (mkApp3 (mkConst (if all then ``QF.all else ``QF.ex)) V τ a, ← mkAppM ``Iff.trans #[← mkAppOptM (if all then ``Read.all else ``Read.ex) #[M, τ, a], ← mkAppM (if all then ``forall_congr' else ``exists_congr) #[h]])
  match P with
  | .forallE _ d b _ =>
    if !b.hasLooseBVars then if (← inferType d).isProp then return ← bin ``QF.imp ``Read.imp d b
    quant d (fun x => b.instantiate1 x) true
  | _ =>
  match P.getAppFnArgs with
  | (``And, #[p, q]) => bin ``QF.and ``Read.and p q
  | (``Or, #[p, q]) => bin ``QF.or ``Read.or p q
  | (``Iff, #[p, q]) => bin ``QF.iff ``Read.iff p q
  | (``Not, #[p]) => do let (a, h) ← formula p; return (mkApp2 (mkConst ``QF.neg) V a, ← mkAppM ``Iff.trans #[← mkAppOptM ``Read.neg #[M, a], ← mkAppM ``not_congr #[h]])
  | (``Exists, #[d, f]) => quant d (fun x => (mkApp f x).headBeta) false
  | (``True, _) => do
    let t := mkApp (mkConst ``PM.WithoutRed.T) V
    -- `p ∨ ∼p`
    let p := mkApp3 (mkConst ``QF.atom) V (toExpr "p") (mkApp (mkConst ``List.nil [.zero]) (mkApp V (mkConst ``Ty.ind)))
    let em := mkApp (mkConst ``Classical.em) (mkApp2 (mkConst ``PStruct.holds) M p)
    return (t, ← tidy `isT #[← mkAppM ``Iff.mpr #[← mkAppOptM ``Read.or #[M, p, mkApp2 (mkConst ``QF.neg) V p], em]])
  | (``False, _) => do let (t, h) ← formula (mkNot T); return (t, ← mkAppM ``Iff.trans #[h, ← tidy `notT #[mkApp (mkConst ``Iff.refl) T]])
  | (``PStruct.ap1, #[_, a, k, f, x]) => return (mkAppN (mkConst ``QF.app1) #[V, a, k, f, x], ← mkAppOptM ``Read.app1 #[M, a, k, f, x])
  | (``PStruct.ap2, #[_, a, b, k, f, x, y]) => return (mkAppN (mkConst ``QF.app2) #[V, a, b, k, f, x, y], ← mkAppOptM ``Read.app2 #[M, a, b, k, f, x, y])
  | (``PStruct.holds, #[_, q]) => return (q, mkApp (mkConst ``Iff.refl) P)
  | _ =>
    let P' ← whnfCore P
    if P' != P then return ← formula P'
    let some P' ← unfoldDefinition? P | throwError "no formula: {P}"
    formula P'
/-- one of the lemmas `comp…` with all its arguments; the first i are those before `ok`, and `ok` is computed by the kernel. That the rest fits is left to the kernel's check of the whole proof: here unification would unfold `Frm.den` and `Frm.ok` step by step, which took nine tenths of the time of a long reading. -/
def compAp (n : Name) (i : Nat) (as : Array Expr) : R Expr := do
  let ty ← instantiateForall (← getConstInfo n).type (as.extract 0 i)
  let .forallE _ d _ _ := ty | throwError "compAp"
  let (``Eq, #[_, b, _]) := d.getAppFnArgs | throwError "compAp"
  let b ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) b)
  unless b.isConstOf ``Bool.true do throwError "not granted"
  return mkAppN (mkConst n) as
/-- a proof that some predicative function has the table t, if the formula that says what it has is on the list granted -/
partial def comp? (t : Table) : R (Option Expr) := do
  let c ← read
  let tP ← instantiateMVars t.P
  if let some r := (← get).comps[tP]? then return r
  let go : R Expr := do
    let M := c.M; let V := mkApp (mkConst ``PStruct.den) M
    let ds ← t.args.mapM fun j => do den (← tyOf j)
    let τs ← t.args.mapM fun j => (tyOf j : MetaM Expr)
    let decl := (ds.toList.zipIdx.map fun (d, i) => (Name.mkSimple s!"u{i}", fun _ => pure d)).toArray
    withLocalDeclsD decl fun us => do
      let P0 := (mkAppN t.P us).headBeta
      let r ← match c.idt with
        | some (i, hi) => putId i hi P0
        | none => pure (refl P0)
      let (q, h) ← formula r.P
      let orders ← τs.mapM fun τ => (SpareRed.ordOf τ : MetaM Nat)
      let n := orders.foldl max 0
      let places := (us.zip τs).toList
      let ctx : SpareRed.Ctx := { V, S := V, low := none, q := mkConst ``Bool.false }
      let (A, _) ← ((SpareRed.frm true n τs.toList places q).run ctx).run {}
      -- `holds (A.den us) ↔ P us`
      let h ← mkLambdaFVars us (← mkAppM ``Iff.trans #[h, ← mkAppM ``Iff.symm #[r.pf]])
      let ok := SpareRed.reflT
      -- that P does not tell the names of a function apart
      let reg (i : Nat) : R Expr := do
        let j := t.args[i]!
        let others := us.eraseIdxIfInBounds i
        withLocalDeclD `z ds[i]! fun z => do
          let tz : Table := ⟨j, ← subs j, ← tableOfLetter j z⟩
          withLocalDeclD `s (← sameP j us[i]! z) fun s => do
            let r ← put us[i]! (.table tz s) P0
            let P1 := P0.replaceFVar us[i]! z
            unless r.P == P1 do
              unless ← withReducible (isDefEq r.P P1) do throwError "names: {r.P} and {P1}"
            mkLambdaFVars (others ++ #[us[i]!, z, s]) r.pf
      match t.args with
      | #[j] => if isInd j then compAp ``comp1i 4 #[M, c.g, τs[0]!, A, ok, t.P, h] else compAp ``comp1 4 #[M, c.g, j, A, ok, t.P, h, ← reg 0]
      | #[i, j] =>
        let tr := mkConst ``trivial
        if isInd i then
          if isInd j then compAp ``comp2ii 5 #[M, c.g, τs[0]!, τs[1]!, A, ok, t.P, h] else compAp ``comp2if 6 #[M, c.g, j, tr, τs[0]!, A, ok, t.P, h, ← reg 1]
        else if isInd j then compAp ``comp2fi 6 #[M, c.g, i, tr, τs[1]!, A, ok, t.P, h, ← reg 0]
        else compAp ``comp2ff 5 #[M, c.g, i, j, A, ok, t.P, h, ← reg 0, ← reg 1]
      | _ => throwError "table"
  let why (e : Exception) : R Unit := do if (← IO.getEnv "WHY").isSome then logInfo m!"no comprehension for {t.P}: {e.toMessageData}"
  let r ← try pure (some (← go)) catch e => do
    why e
    if !c.tables || t.args.size != 1 then pure none else
      -- with an idle argument of a type that P has a variable for
      let mut found := none
      for d in ← foreign t.args[0]! t.P do
        if found.isSome then break
        found ← try pure (some (← idleArg d)) catch e => do why e; pure none
      pure found
  if !tP.hasFVar || true then modify fun s => { s with comps := s.comps.insert tP r }
  return r
where
  /-- the kinds of the classes and relations that P has a variable for, other than j -/
  foreign (j P : Expr) : R (Array Expr) := do
    let mut out := #[]
    let mut todo := #[P]
    while !todo.isEmpty do
      let e := todo.back!.consumeMData; todo := todo.pop
      match e with
      | .lam _ d b _ | .forallE _ d b _ =>
        if let (``PStruct.den, #[_, τ]) := d.getAppFnArgs then
          let k ← kindOfTy τ
          unless isInd k || k == j || out.contains k do out := out.push k
        else todo := todo.push d
        todo := todo.push b
      | .app f a =>
        -- `Ho k l ρ χ ζ` and `In k κ χ` have a variable for what χ and ζ are, if these are classes or relations
        let ks := match e.getAppFnArgs with
          | (``Sem.Ho, #[_, k, l, _, _, _]) => #[k, l]
          | (``Sem.In, #[_, k, _, _]) => #[k]
          | _ => #[]
        for k in ks do unless isInd k || k == j || out.contains k do out := out.push k
        todo := (todo.push f).push a
      | _ => pure ()
    return out
  kindOfTy (τ : Expr) : MetaM Expr := do
    let τ ← whnfR τ
    match τ.getAppFnArgs with
    | (``Ty.fn1, #[a, _]) => return mkApp (mkConst ``Arg.cls) (← kindOfTy a)
    | (``Ty.fn2, #[a, b, _]) => return mkApp2 (mkConst ``Arg.rel) (← kindOfTy a) (← kindOfTy b)
    | _ => return mkApp (mkConst ``Arg.ind) τ
  idleArg (d : Expr) : R Expr := do
    let c ← read
    let M := c.M; let V := mkApp (mkConst ``PStruct.den) M
    let j := t.args[0]!
    let τj ← tyOf j; let τd ← tyOf d
    let dd ← den τd
    withLocalDeclD `u0 (← den τj) fun u => withLocalDeclD `w dd fun w => do
      let P0 := (mkApp t.P u).headBeta
      let r ← match c.idt with
        | some (i, hi) => putId i hi P0
        | none => pure (refl P0)
      let (q, h) ← formula r.P
      let n := Nat.max (← SpareRed.ordOf τj) (← SpareRed.ordOf τd)
      let ctx : SpareRed.Ctx := { V, S := V, low := none, q := mkConst ``Bool.false }
      let (A, _) ← ((SpareRed.frm true n [τj, τd] [(u, τj), (w, τd)] q).run ctx).run {}
      let h ← mkLambdaFVars #[u, w] (← mkAppM ``Iff.trans #[h, ← mkAppM ``Iff.symm #[r.pf]])
      let reg ← withLocalDeclD `z (← den τj) fun z => do
        withLocalDeclD `s (← sameP j u z) fun s => do
          let how : Put ← if isInd j then pure (.point z s) else pure (.table ⟨j, ← subs j, ← tableOfLetter j z⟩ s)
          let r ← put u how P0
          let P1 := P0.replaceFVar u z
          unless r.P == P1 do throwError "names: {r.P} and {P1}"
          mkLambdaFVars #[u, z, s] r.pf
      let hb ← match τd.getAppFnArgs with
        | (``Ty.fn1, #[a, _]) => mkAppOptM ``some1 #[M, c.g, a]
        | (``Ty.fn2, #[a, b, _]) => mkAppOptM ``some2 #[M, c.g, a, b]
        | (``Ty.pred1, #[a]) => mkAppOptM ``some1 #[M, c.g, a]
        | (``Ty.pred2, #[a, b]) => mkAppOptM ``some2 #[M, c.g, a, b]
        | _ => throwError "no letter of {τd}"
      let ok1 ← withLocalDeclD `f (← den (mkApp2 (mkConst ``Ty.pred2) τj τd)) fun f => withLocalDeclD `y dd fun y => mkLambdaFVars #[f, y] SpareRed.reflT
      mkAppOptM ``idle1 #[M, c.g, j, τd, hb, A, SpareRed.reflT, ok1, t.P, h, reg]
  subs (j : Expr) : R (Array Expr) := match j.getAppFnArgs with
    | (``Arg.cls, #[i]) => return #[← kindOf i]
    | (``Arg.rel, #[i, i']) => return #[← kindOf i, ← kindOf i']
    | _ => throwError "table"
  tableOfLetter (j z : Expr) : R Expr := do match j.getAppFnArgs with
    | (``Arg.cls, #[i]) =>
      let i ← kindOf i
      withLocalDeclD `u (← den (← tyOf i)) fun u => do mkLambdaFVars #[u] (← inP i z u)
    | (``Arg.rel, #[i, i']) =>
      let i ← kindOf i; let i' ← kindOf i'
      withLocalDeclD `u (← den (← tyOf i)) fun u => do withLocalDeclD `v (← den (← tyOf i')) fun v => do mkLambdaFVars #[u, v] (← hoP i i' z u v)
    | _ => throwError "table"
def exTab (t : Table) : R Expr := do
  let d ← den (← tyOf t.k)
  withLocalDeclD `z d fun z => do return mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[z] (← t.at_ z))
/-- `∃ θ, θ has the table`, which is true if comprehension gives it, and is what `no` denies if the table is that of identity -/
def there (t : Table) : R Rd := do
  let E ← exTab t
  if let some θ ← t.letter? then
    return ⟨T, ← tidy `isT #[← mkExpectedTypeHint (← ap ``gn_self' #[(← read).M, t.k, θ]) E], none⟩
  if let some h ← comp? t then return ⟨T, ← tidy `isT #[h], none⟩
  let isId ← lambdaBoundedTelescope t.P 2 fun us b => return us.size == 2 && b.isAppOf ``Sem.Same && b.appFn!.appArg! == us[0]! && b.appArg! == us[1]!
  let isId' ← lambdaBoundedTelescope t.P 2 fun us b => return us.size == 2 && b.isAppOf ``Sem.Same && b.appFn!.appArg! == us[1]! && b.appArg! == us[0]!
  if let some h := (← read).no then
    if isId then return ⟨F, ← tidy `isF #[← mkExpectedTypeHint h (mkNot E)], none⟩
    if isId' then return ⟨F, ← tidy `isF #[← mkExpectedTypeHint (← mkAppM ``no_flip #[(← read).g, h]) (mkNot E)], none⟩
  return refl E
/-! ### reading -/
/-- P as `A ∧ C`, C having the letter χ, and A not -/
partial def split (χ : Expr) (P : Expr) : R (Expr × Expr × Expr) := do
  let has (p : Expr) := p.containsFVar χ.fvarId!
  if let (``And, #[p, q]) := P.getAppFnArgs then
    if !has p then
      let (A, C, h) ← split χ q
      return (mkAnd p A, C, td `assoc #[p, q, A, C, h])
    if !has q then
      let (A, C, h) ← split χ p
      return (mkAnd A q, C, td `assoc' #[p, q, A, C, h])
  return (T, P, td `one #[P])
/-- C as `χ has the table t`, with a proof that C comes to that -/
def table? (k χ C : Expr) (args : Array Expr) : MetaM (Option (Table × Expr)) :=
  forallBoundedTelescope C args.size fun us b => do
    unless us.size == args.size && args.size > 0 do return none
    let own (p : Expr) : Bool :=
      let (n, as) := p.getAppFnArgs
      if args.size == 1 then n == ``Sem.In && as.size == 4 && as[2]! == χ && as[3]! == us[0]!
      else n == ``Sem.Ho && as.size == 6 && as[3]! == χ && as[4]! == us[0]! && as[5]! == us[1]!
    let has (q : Expr) := q.containsFVar χ.fvarId!
    let lem (one two : Name) (f : Expr) (p? : Option Expr) : MetaM Expr := do
      let f ← mkLambdaFVars us f
      let ds ← us.mapM inferType
      let types := ds.map some
      let ps ← match p? with | some p => pure #[some f, some (← mkLambdaFVars us p)] | none => pure #[some f]
      mkAppOptM (if args.size == 1 then one else two) (types ++ ps)
    if own b then return some (⟨k, args, ← mkLambdaFVars us T⟩, ← lem ``tabT1 ``tabT2 b none)
    match b.getAppFnArgs with
    | (``Not, #[p]) => if own p then return some (⟨k, args, ← mkLambdaFVars us F⟩, ← lem ``tabF1 ``tabF2 p none) else return none
    | (``Iff, #[p, q]) =>
      if own p && !has q then return some (⟨k, args, ← mkLambdaFVars us q⟩, mkApp (mkConst ``Iff.refl) C)
      if own q && !has p then return some (⟨k, args, ← mkLambdaFVars us p⟩, ← lem ``tabS1 ``tabS2 q (some p))
      return none
    | _ => return none
def subKinds (k : Expr) : MetaM (Array Expr) := match k.getAppFnArgs with
  | (``Arg.cls, #[i]) => return #[← kindOf i]
  | (``Arg.rel, #[i, i']) => return #[← kindOf i, ← kindOf i']
  | _ => return #[]
/-- the kind of the letters of a type -/
partial def kindOfTy (τ : Expr) : MetaM Expr := do
  let τ ← whnfR τ
  match τ.getAppFnArgs with
  | (``Ty.fn1, #[a, _]) => return mkApp (mkConst ``Arg.cls) (← kindOfTy a)
  | (``Ty.fn2, #[a, b, _]) => return mkApp2 (mkConst ``Arg.rel) (← kindOfTy a) (← kindOfTy b)
  | _ => return mkApp (mkConst ``Arg.ind) τ
/-- a conjunction whose parts are what they are -/
def andRd (a b : Rd) (p q : Expr) : R Rd := sAnd p q a b
mutual
partial def rd (q : Expr) : R Rd := do
  let q := q.consumeMData.headBeta
  let L := some (mkApp2 (mkConst ``PStruct.holds) (← read).M q)
  if let some (P, pf) := (← get).seen[q]? then return ⟨P, pf, L⟩
  let r := { (← rd' q) with L }
  if (← read).tables then modify fun s => { s with seen := s.seen.insert q (r.P, r.pf) }
  return r
partial def rd' (q : Expr) : R Rd := do
  checkSystem "rd"
  let c ← read
  let M := c.M; let g := c.g
  let hol (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
  match q.getAppFnArgs with
  | (``QF.neg, #[_, p]) => do let a ← rd p; via (← ap ``Read.neg #[M, p]) (← sNot a)
  | (``QF.or, #[_, p, r]) => do via (← ap ``Read.or #[M, p, r]) (← sOr (hol p) (hol r) (← rd p) (← rd r))
  | (``QF.and, #[_, p, r]) => do via (← ap ``Read.and #[M, p, r]) (← sAnd (hol p) (hol r) (← rd p) (← rd r))
  | (``QF.imp, #[_, p, r]) => do via (← ap ``Read.imp #[M, p, r]) (← sImpT (hol p) (hol r) (← rd p) (← rd r))
  | (``QF.iff, #[_, p, r]) => do via (← ap ``Read.iff #[M, p, r]) (← sIff (← rd p) (← rd r))
  | (``QF.all, #[_, τ, f]) => do via (← ap ``Read.all #[M, τ, f]) (← qAllT (← den τ) fun x => rd (mkApp f x))
  | (``QF.ex, #[_, τ, f]) => do via (← ap ``Read.ex #[M, τ, f]) (← qExT (← den τ) fun x => rd (mkApp f x))
  | (``QF.app1, #[_, a, k, f, x]) => return ⟨mkAppN (mkConst ``PStruct.ap1) #[M, a, k, f, x], ← ap ``Read.app1 #[M, a, k, f, x], none⟩
  | (``QF.app2, #[_, a, b, k, f, x, y]) => return ⟨mkAppN (mkConst ``PStruct.ap2) #[M, a, b, k, f, x, y], ← ap ``Read.app2 #[M, a, b, k, f, x, y], none⟩
  | (``QF.symAll, #[_, k, f]) => do
    let k ← kindOf k; let τ ← tyOf k; let d ← den τ
    let f' ← withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (mkApp f (← appSym k x)).headBeta
    via (← ap ``Read.all #[M, τ, f']) (← qAllT d fun x => do let s ← appSym k x; rd (mkApp f s))
  | (``QF.symEx, #[_, k, f]) => do
    let k ← kindOf k; let τ ← tyOf k; let d ← den τ
    let f' ← withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (mkApp f (← appSym k x)).headBeta
    via (← ap ``Read.ex #[M, τ, f']) (← qExT d fun x => do let s ← appSym k x; rd (mkApp f s))
  | (``QF.symEq, #[_, k, X, Y]) => do
    let k ← kindOf k
    match ← letter? k X, ← letter? k Y with
    | some χ, some ζ => via (← ap ``eq_app #[M, g, k, χ, ζ]) (← sameRd k χ ζ)
    | some χ, none => via (← ap ``eq_left #[M, g, k, X, ← ap ``gn_self #[M, k, χ], Y]) (← eqv k X Y false)
    | none, some ζ => via (← ap ``eq_right #[M, g, k, X, Y, ← ap ``gn_self #[M, k, ζ]]) (← eqv k X Y true)
    | none, none => do
      let p ← gnP k X; let e := mkApp4 (mkConst ``Sem.Eqv) M k X Y
      let a ← gn k X
      if isF a.P then return ← via (← ap ``eq_sym #[M, g, k, X, Y]) ⟨F, ← tidy `andF #[e, a.pf], none⟩
      via (← ap ``eq_sym #[M, g, k, X, Y]) (← sAnd p e a (← eqv k X Y false))
  | (``QF.symGiven, #[_, k, X]) => do let k ← kindOf k; via (← ap ``given_iff #[M, g, k, X]) (← gn k X)
  | (``QF.symMem, #[_, k, X, α]) => do
    let k ← kindOf k; let K := mkApp (mkConst ``Arg.cls) k
    match ← letter? k X, ← letter? K α with
    | some χ, some φ => return ⟨← inP k φ χ, ← ap ``mem_both #[M, g, k, χ, φ], none⟩
    | some χ, none => do
      let r := mkApp α (← appSym k χ)
      let p ← gnP K α; let a ← gn K α
      let h ← ap ``mem_app #[M, g, k, χ, α]
      if isF a.P then return ← via h ⟨F, ← tidy `andF #[hol r, a.pf], none⟩
      via h (← sAnd p (hol r) a (← rd r))
    | none, some φ => do
      let h ← ap ``mem_let #[M, g, k, X, φ]
      via h (← elimEx k X fun χ => return refl (← inP k φ χ))
    | none, none => do
      let p ← gnP K α; let a ← gn K α
      let h ← ap ``mem_ex #[M, g, k, X, α]
      let E := (← lhsR h).appArg!
      if isF a.P then return ← via h ⟨F, ← tidy `andF #[E, a.pf], none⟩
      via h (← sAnd p E a (← elimEx k X fun χ => do rd (mkApp α (← appSym k χ))))
  | (``QF.symHolds, #[_, k, l, X, B, Y]) => do
    let k ← kindOf k; let l ← kindOf l; let K := mkApp2 (mkConst ``Arg.rel) k l
    let ρ? ← letter? K B
    let a ← gn K B
    let p ← gnP K B
    let tr := mkConst ``trivial
    let h ← match ← letter? k X, ← letter? l Y with
      | some χ, some ζ => ap ``hol_app #[M, k, l, χ, B, ζ]
      | none, some ζ => ap ``hol_l #[M, k, l, tr, X, B, ζ]
      | some χ, none => ap ``hol_r #[M, k, l, tr, χ, B, Y]
      | none, none => ap ``hol_lr #[M, k, l, tr, tr, X, B, Y]
    let E := (← lhsR h).appArg!
    if isF a.P then return ← via h ⟨F, ← tidy `andF #[E, a.pf], none⟩
    let atR (χ ζ : Expr) : R Rd := do
      if let some ρ := ρ? then return ⟨← hoP k l ρ χ ζ, ← ap ``app_rel #[M, k, l, ρ, χ, ζ], none⟩
      rd (mkApp2 B (← appSym k χ) (← appSym l ζ))
    let b ← match ← letter? k X, ← letter? l Y with
      | some χ, some ζ => atR χ ζ
      | none, some ζ => elimEx k X fun χ => atR χ ζ
      | some χ, none => elimEx l Y fun ζ => atR χ ζ
      | none, none => elimEx k X fun χ => elimEx l Y fun ζ => atR χ ζ
    via h (← sAnd p E a b)
  | (``QF.symImg, #[_, k, l, B, β, X]) => do
    -- ✱37·01
    let V := mkApp (mkConst ``PStruct.den) M
    let S := mkApp2 (mkConst ``Arg.Sym) V l
    let f ← withLocalDeclD `Y S fun Y => do
      mkLambdaFVars #[Y] (mkApp3 (mkConst ``QF.and) V (mkApp4 (mkConst ``QF.symMem) V l Y β) (mkAppN (mkConst ``QF.symHolds) #[V, k, l, X, B, Y]))
    rd (mkApp3 (mkConst ``QF.symEx) V l f)
  | (``QF.symImgE, #[_, k, l, B, β]) => do
    let V := mkApp (mkConst ``PStruct.den) M
    let S := mkApp2 (mkConst ``Arg.Sym) V l
    let f ← withLocalDeclD `Y S fun Y => do
      mkLambdaFVars #[Y] (mkApp3 (mkConst ``QF.imp) V (mkApp4 (mkConst ``QF.symMem) V l Y β) (mkApp3 (mkConst ``QF.symE) V k (mkAppN (mkConst ``QF.symFn) #[V, k, l, B, Y])))
    rd (mkApp3 (mkConst ``QF.symAll) V l f)
  | (``QF.symDesc, #[_, k, Φ, G]) => do desc (← kindOf k) Φ (some G)
  | (``QF.symE, #[_, k, Φ]) => do desc (← kindOf k) Φ none
  | (``Arg.app, #[_, K, φ, X]) => do
    let K ← kindOf K
    let (``Arg.cls, #[k]) := K.getAppFnArgs | throwError "app: {q}"
    let k ← kindOf k
    let some χ ← letter? k X | throwError "app: {q}"
    return ⟨← inP k φ χ, ← ap ``app_cls #[M, k, φ, χ], none⟩
  | (``Arg.app, #[_, K, ρ, X, Y]) => do
    let K ← kindOf K
    let (``Arg.rel, #[k, l]) := K.getAppFnArgs | throwError "app: {q}"
    let k ← kindOf k; let l ← kindOf l
    let some χ ← letter? k X | throwError "app: {q}"
    let some ζ ← letter? l Y | throwError "app: {q}"
    return ⟨← hoP k l ρ χ ζ, ← ap ``app_rel #[M, k, l, ρ, χ, ζ], none⟩
  | _ =>
    let q' ← whnfCore q
    if q' != q then return ← rd q'
    let some q' ← unfoldDefinition? q | throwError "rd: {q}"
    rd q'
partial def lhsR (h : Expr) : R Expr := do
  let t ← whnfR (← inferType h)
  let (``Iff, #[_, r]) := t.getAppFnArgs | throwError "no equivalence: {t}"
  return r
partial def gnP (k X : Expr) : R Expr := do return mkApp3 (mkConst ``Sem.Gn) (← read).M k X
/-- the values of the symbol X, with the proof for each -/
partial def values (k X : Expr) : R (Table × Expr) := do
  let args ← subKinds k
  if let some (P, h) := (← get).seenAt[X]? then return (⟨k, args, P⟩, h)
  let r ← values' k X args
  if (← read).tables then modify fun s => { s with seenAt := s.seenAt.insert X (r.1.P, r.2) }
  return r
partial def values' (k X : Expr) (args : Array Expr) : R (Table × Expr) := do
  let ds ← args.mapM fun j => do den (← tyOf j)
  let decl := (ds.toList.zipIdx.map fun (d, i) => (Name.mkSimple s!"u{i}", fun _ => pure d)).toArray
  withLocalDeclsD decl fun us => do
    let q := mkAppN X (← (args.zip us).mapM fun (j, u) => appSym j u)
    let r ← rd q
    return (⟨k, args, ← mkLambdaFVars us r.P⟩, ← mkLambdaFVars us r.pf)
/-- `Gn k X` -/
partial def gn (k X : Expr) : R Rd := do
  let M := (← read).M
  if let some χ ← letter? k X then return ⟨T, ← tidy `isT #[← ap ``gn_self #[M, k, χ]], none⟩
  let (t, h) ← values k X
  let e ← match t.args with
    | #[j] => ap ``gn1 #[M, j, X, t.P, h]
    | #[i, j] => ap ``gn2 #[M, i, j, X, t.P, h]
    | _ => throwError "table"
  via e (← there t)
partial def eqv (k X Y : Expr) (turn : Bool) : R Rd := do
  let M := (← read).M
  let one (us : Array Expr) (args : Array Expr) : R Rd := do
    let ss ← (args.zip us).mapM fun (j, u) => appSym j u
    let a ← rd (mkAppN X ss); let b ← rd (mkAppN Y ss)
    if turn then let r ← sIff b a; let p ← a.left; let q ← b.left; return ⟨r.P, td `flip #[q, p, r.P, r.pf], some (mkApp2 (mkConst ``Iff) p q)⟩ else sIff a b
  match ← subKinds k with
  | #[j] => qAllT (← den (← tyOf j)) (n := `u) fun u => one #[u] #[j]
  | #[i, j] => qAllT (← den (← tyOf i)) (n := `u) fun u => do qAllT (← den (← tyOf j)) (n := `v) fun v => one #[u, v] #[i, j]
  | _ => return refl (mkApp4 (mkConst ``Sem.Eqv) M k X Y)
/-- `∃ χ, Gv k X χ ∧ Qχ`, for an X that is no letter -/
partial def elimEx (k X : Expr) (f : Expr → R Rd) : R Rd := do
  let M := (← read).M
  let (t, h) ← values k X
  let d ← den (← tyOf k)
  -- `Gv k X χ` is `χ has the table`
  let gvh ← match t.args with
    | #[j] => ap ``gv1 #[M, j, X, t.P, h]
    | #[i, j] => ap ``gv2 #[M, i, j, X, t.P, h]
    | _ => throwError "table"
  withLocalDeclD `z d fun z => do
    let q ← f z
    let hz := mkApp gvh z
    let G ← lhs hz; let tz ← t.at_ z; let ql ← q.left
    let c1 ← mkLambdaFVars #[z] (mkAppN (mkConst ``and_congr) #[G, tz, ql, q.P, hz, q.pf])
    let h1 := exCongr d (← mkLambdaFVars #[z] (mkAnd G ql)) (← mkLambdaFVars #[z] (mkAnd tz q.P)) c1
    withLocalDeclD `hz (← t.at_ z) fun hz => do
      let r ← put z (.table t hz) q.P
      let e ← there t
      let C ← mkLambdaFVars #[z] (← t.at_ z)
      let h2 ← mkAppOptM ``ex_tab #[none, C, ← mkLambdaFVars #[z] q.P, r.P, ← mkLambdaFVars #[z, hz] r.pf]
      via h1 (← via h2 (← sAnd (← exTab t) r.P e (refl r.P)))
/-- a description, or that there is what it describes -/
partial def desc (k Φ : Expr) (G? : Option Expr) : R Rd := do
  let c ← read
  let M := c.M; let g := c.g
  let args ← subKinds k
  let d ← den (← tyOf k)
  withLocalDeclD `z d fun z => do
    let r : Rd ← match (← get).seenAt[Φ]? with
      | some (P, h) => pure ⟨(mkApp P z).headBeta, (mkApp h z).headBeta, none⟩
      | none => do
        let r ← rd (mkApp Φ (← appSym k z))
        if c.tables then
          let e := (← mkLambdaFVars #[z] r.P, ← mkLambdaFVars #[z] r.pf)
          modify fun s => { s with seenAt := s.seenAt.insert Φ e }
        pure r
    let (A, C, hs) ← split z r.P
    let a := refl A
    -- `T ∧ …` as it stands, with the T's taken away
    let aT ← tidyT A
    let hΦ ← mkLambdaFVars #[z] (← mkAppM ``Iff.trans #[r.pf, hs])
    if isF r.P then
      let h0 ← mkLambdaFVars #[z] r.pf
      return ⟨F, ← match G? with | none => mkAppOptM ``eF #[M, g, k, Φ, h0] | some G => mkAppOptM ``descF #[M, g, k, Φ, G, h0], none⟩
    if isInd k then
      if C.isAppOf ``Sem.Same && C.appFn!.appArg! == z && !C.appArg!.containsFVar z.fvarId! then
        let e := C.appArg!
        match G? with
        | none => return ← via (← mkAppOptM ``ePt #[M, g, none, Φ, A, e, hΦ]) aT
        | some G =>
          let q ← rd (mkApp G z)
          let ok ← withLocalDeclD `hz (← sameP k z e) fun hz => do
            try let r ← put z (.point e hz) q.P; return some (← mkLambdaFVars #[z, hz] (← fixTo r (q.P.replaceFVar z e)))
            catch _ => return none
          if let some hr := ok then
            let Qe := q.P.replaceFVar z e
            let h ← mkAppOptM ``descPt #[M, g, none, Φ, G, A, ← mkLambdaFVars #[z] q.P, e, hΦ, ← mkLambdaFVars #[z] q.pf, hr]
            return ← via h (← sAnd A Qe aT (← again Qe))
    else if let some (t, hC) ← table? k z C args then
      let C' ← t.at_ z
      let hΦ ← mkLambdaFVars #[z] (← mkAppM ``Iff.trans #[← mkAppM ``Iff.trans #[r.pf, hs], ← mkAppM ``and_congr #[mkApp (mkConst ``Iff.refl) A, ← mkExpectedTypeHint hC (mkApp2 (mkConst ``Iff) C C')]])
      let e ← there t
      let E ← exTab t
      match G? with
      | none =>
        let h ← match args with
          | #[j] => mkAppOptM ``eTab1 #[M, g, j, Φ, A, t.P, hΦ]
          | #[i, j] => mkAppOptM ``eTab2 #[M, g, i, j, Φ, A, t.P, hΦ]
          | _ => throwError "table"
        return ← via h (← sAnd A E aT e)
      | some G =>
        let q ← rd (mkApp G (← appSym k z))
        let (Q, hq) ← withLocalDeclD `hz (← t.at_ z) fun hz => do
          let r ← put z (.table t hz) q.P
          return (r.P, ← mkLambdaFVars #[z, hz] (← mkAppM ``Iff.trans #[q.pf, r.pf]))
        let h ← match args with
          | #[j] => mkAppOptM ``descTab1 #[M, g, j, Φ, G, A, Q, t.P, hΦ, hq]
          | #[i, j] => mkAppOptM ``descTab2 #[M, g, i, j, Φ, G, A, Q, t.P, hΦ, hq]
          | _ => throwError "table"
        return ← via h (← sAnd A (mkAnd E Q) aT (← sAnd E Q e (refl Q)))
    let _ := a
    -- as it stands
    let (E, he) ← withLocalDeclD `w d fun w => do
      let s ← sameRd k z w
      return (← mkLambdaFVars #[z, w] s.P, ← mkLambdaFVars #[z, w] s.pf)
    let P ← mkLambdaFVars #[z] r.P; let hP ← mkLambdaFVars #[z] r.pf
    let body (θ : Expr) := withLocalDeclD `x d fun x => do mkForallFVars #[x] (mkApp2 (mkConst ``Iff) (mkApp P x).headBeta (mkApp2 E x θ).headBeta)
    match G? with
    | none =>
      let h ← mkAppOptM ``eAny #[M, g, k, Φ, P, E, hP, he]
      return ⟨mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[z] (← body z)), h, none⟩
    | some G =>
      let q ← rd (mkApp G (← appSym k z))
      let h ← mkAppOptM ``descAny #[M, g, k, Φ, G, P, ← mkLambdaFVars #[z] q.P, E, hP, he, ← mkLambdaFVars #[z] q.pf]
      if isF q.P then return ← via h ⟨F, ← tidy `exF #[← withLocalDeclD `θ d fun θ => do mkLambdaFVars #[θ] (← tidy `andF' #[← body θ, mkApp (mkConst ``Iff.refl) F])], none⟩
      return ⟨mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[z] (mkAnd (← body z) q.P)), h, none⟩
where
  tidyT (A : Expr) : R Rd := do
    if let (``And, #[p, q]) := A.getAppFnArgs then return ← sAnd p q (← tidyT p) (← tidyT q)
    return refl A
  fixTo (r : Rd) (P : Expr) : R Expr := do
    if r.P == P then return r.pf
    -- r.P is P with trivial parts taken away
    let r' ← again P
    unless r'.P == r.P do throwError "point"
    mkAppM ``Iff.trans #[r.pf, ← mkAppM ``Iff.symm #[r'.pf]]
/-- `sImp`, and `(∃x) . Px . ⊃ . x̂Px ∈ 1` as `Px . Py . ⊃ . x = y` -/
partial def sImpT (p q : Expr) (a b : Rd) : R Rd := do
  let r ← sImp p q a b
  unless (← read).tables do return r
  let .forallE _ a b _ := r.P | return r
  if b.hasLooseBVars then return r
  let (``Exists, #[d, f]) := a.getAppFnArgs | return r
  let (``PStruct.den, #[_, τ]) := d.getAppFnArgs | return r
  match b.getAppFnArgs with
  | (``Exists, #[d', f']) => do
    if d' != d then return r
    let k ← kindOfTy τ
    let ok ← withLocalDeclD `y d fun y => do
      match (mkApp f' y).headBeta with
      | .forallE _ d2 b2 _ => if d2 != d then pure false else withLocalDeclD `x d fun x => do
          let (``Iff, #[p, s]) := (b2.instantiate1 x).getAppFnArgs | return false
          return p == (mkApp f x).headBeta && s == (← sameRd k x y).P
      | _ => pure false
    unless ok do return r
    let h ← names k f
    let pf ← mkAppOptM ``unit #[(← read).M, (← read).g, k, f, h]
    let P ← withLocalDeclD `x d fun x => withLocalDeclD `y d fun y => do
      mkForallFVars #[x, y] (← mkArrow (mkApp f x).headBeta (← mkArrow (mkApp f y).headBeta (← sameRd k x y).P))
    via r.pf ⟨P, ← mkExpectedTypeHint pf (mkApp2 (mkConst ``Iff) r.P P), none⟩
  | _ =>
    let .forallE _ d' b' _ := b | return r
    if d' != d then return r
    let ok ← withLocalDeclD `x d fun x => return b'.instantiate1 x == mkNot (mkApp f x).headBeta
    if ok then via r.pf ⟨b, ← mkExpectedTypeHint (← mkAppOptM ``Tidy.emptyU #[d, f]) (mkApp2 (mkConst ``Iff) r.P b), none⟩ else return r
/-- that P does not tell the names of a function apart, or identical individuals: `∀ x y, Same k x y → (P x ↔ P y)` -/
partial def names (k P : Expr) : R Expr := do
  let d ← den (← tyOf k)
  withLocalDeclD `x d fun x => withLocalDeclD `y d fun y => do
    withLocalDeclD `s (← sameP k x y) fun s => do
      let how : Put ← if isInd k then pure (.point y s) else do
        let args ← subKinds k
        let ds ← args.mapM fun i => do den (← tyOf i)
        let P ← withLocalDeclsD (ds.zipIdx.map fun (e, i) => (Name.mkSimple s!"u{i}", fun _ => pure e)) fun us => do
          mkLambdaFVars us (← match args with | #[i] => inP i y us[0]! | _ => hoP args[0]! args[1]! y us[0]! us[1]!)
        pure (.table ⟨k, args, P⟩ s)
      let q := (mkApp P x).headBeta
      let r ← put x how q
      unless r.P == (mkApp P y).headBeta do throwError "names: {r.P}"
      mkLambdaFVars #[x, y, s] r.pf
/-- `qAll`, with the determined classes and relations put away -/
partial def qAllT (d : Expr) (f : Expr → R Rd) (n : Name := `x) : R Rd := do tab (← qAll d f n)
partial def qExT (d : Expr) (f : Expr → R Rd) (n : Name := `x) : R Rd := do tab (← qEx d f n)
partial def tab (r : Rd) : R Rd := do
  unless (← read).tables do return r
  try
    match r.P with
    | .forallE _ d (.forallE _ p q _) _ =>
      unless functional d && !q.hasLooseBVar 0 do return r
      if ← withLocalDeclD `x d fun x => return !(← inferType (p.instantiate1 x)).isProp then return r
      let some s ← tabAll d (.lam `a d p .default) (.lam `a d (q.lowerLooseBVars 1 1) .default) | return r
      let s ← via s.pf (← again s.P)
      via r.pf s
    | _ =>
      let (``Exists, #[d, f]) := r.P.getAppFnArgs | return r
      unless functional d do return r
      let some s ← tabEx d f | return r
      let s ← via s.pf (← again s.P)
      via r.pf s
  catch e => do
    if (← IO.getEnv "WHY").isSome then logInfo m!"no table in {r.P}: {e.toMessageData}"
    return r
partial def functional (d : Expr) : Bool := d.isAppOfArity ``PStruct.den 2 && !d.appArg!.isConstOf ``Ty.ind
/-- `Pa` as `Ba ∧ a has the table t`: B and t, with the proof -/
partial def pullTab (k a P : Expr) (args : Array Expr) : R (Option (Expr × Table × Expr)) := do
  if let some (t, h) ← table? k a P args then
    if !t.P.containsFVar a.fvarId! then
      let C ← t.at_ a
      return some (T, t, ← mkAppM ``Iff.trans #[← mkExpectedTypeHint h (mkApp2 (mkConst ``Iff) P C), ← mkAppM ``Tidy.one #[C]])
  let (``And, #[p, q]) := P.getAppFnArgs | return none
  if let some (B, t, h) ← pullTab k a p args then return some (mkAnd B q, t, ← mkAppM ``Tidy.partL #[q, h])
  if let some (B, t, h) ← pullTab k a q args then return some (mkAnd p B, t, ← mkAppM ``Tidy.partR #[p, h])
  return none
/-- the ways to see `Pa` as `∃ z, Rza`, a being in R: the type of z and R, with the proof -/
partial def pullEx (a P : Expr) : R (Array (Expr × Expr × Expr)) := do
  if !P.containsFVar a.fvarId! then return #[]
  match P.getAppFnArgs with
  | (``Exists, #[d, f]) => return #[(d, f, mkApp (mkConst ``Iff.refl) P)]
  | (``And, #[p, q]) => do
    let l ← (← pullEx a p).mapM fun (d, f, h) => withLocalDeclD `z d fun z => do
      return (d, ← mkLambdaFVars #[z] (mkAnd (mkApp f z).headBeta q), ← mkAppM ``Tidy.exL #[q, h])
    let r ← (← pullEx a q).mapM fun (d, f, h) => withLocalDeclD `z d fun z => do
      return (d, ← mkLambdaFVars #[z] (mkAnd p (mkApp f z).headBeta), ← mkAppM ``Tidy.exR #[p, h])
    return l ++ r
  | _ => return #[]
partial def tabAll (d p q : Expr) : R (Option Rd) := do
  let k ← kindOfTy d.appArg!
  let args ← subKinds k
  let whole ← withLocalDeclD `a d fun a => do mkForallFVars #[a] (← mkArrow (mkApp p a).headBeta (mkApp q a).headBeta)
  withLocalDeclD `a d fun a => do
    let pa := (mkApp p a).headBeta; let qa := (mkApp q a).headBeta
    if let some (B, t, h) ← pullTab k a pa args then
      let e ← there t
      if isT e.P then
        let C ← t.at_ a
        return ← withLocalDeclD `ha C fun ha => do
          let b ← put a (.table t ha) B
          let q' ← put a (.table t ha) qa
          let lam (x : Expr) := mkLambdaFVars #[a] x
          let pf ← mkAppOptM ``Tidy.allTab #[d, p, ← lam C, ← lam B, q, b.P, q'.P, ← lam h, ← mkAppM ``of_iff_true #[e.pf], ← mkLambdaFVars #[a, ha] b.pf, ← mkLambdaFVars #[a, ha] q'.pf]
          let P ← mkArrow b.P q'.P
          return some ⟨P, ← mkExpectedTypeHint pf (mkApp2 (mkConst ``Iff) whole P), some whole⟩
    for (dz, f, h) in ← pullEx a pa do
      let r? ← withLocalDeclD `z dz fun z => do
        let p' ← mkLambdaFVars #[a] (mkApp f z).headBeta
        let some r ← tabAll d p' q | return none
        let l ← r.left
        return some (⟨← mkForallFVars #[z] r.P, allCongr dz (← mkLambdaFVars #[z] l) (← mkLambdaFVars #[z] r.P) (← mkLambdaFVars #[z] r.pf), some (← mkForallFVars #[z] l)⟩ : Rd)
      if let some r := r? then
        let R ← withLocalDeclD `z dz fun z => do mkLambdaFVars #[z, a] (mkApp f z).headBeta
        let pf ← mkAppOptM ``Tidy.allEx #[d, dz, p, R, q, ← mkLambdaFVars #[a] h]
        return some ⟨r.P, mkAppN (mkConst ``Iff.trans) #[whole, ← r.left, r.P, pf, r.pf], some whole⟩
    return none
partial def tabEx (d p : Expr) : R (Option Rd) := do
  let k ← kindOfTy d.appArg!
  let args ← subKinds k
  let whole := mkApp2 (mkConst ``Exists [1]) d p
  withLocalDeclD `a d fun a => do
    let pa := (mkApp p a).headBeta
    if let some (B, t, h) ← pullTab k a pa args then
      let e ← there t
      if isT e.P then
        let C ← t.at_ a
        return ← withLocalDeclD `ha C fun ha => do
          let b ← put a (.table t ha) B
          let lam (x : Expr) := mkLambdaFVars #[a] x
          let pf ← mkAppOptM ``Tidy.exTab #[d, p, ← lam C, ← lam B, b.P, ← lam h, ← mkAppM ``of_iff_true #[e.pf], ← mkLambdaFVars #[a, ha] b.pf]
          return some ⟨b.P, ← mkExpectedTypeHint pf (mkApp2 (mkConst ``Iff) whole b.P), some whole⟩
    for (dz, f, h) in ← pullEx a pa do
      let r? ← withLocalDeclD `z dz fun z => do
        let p' ← mkLambdaFVars #[a] (mkApp f z).headBeta
        let some r ← tabEx d p' | return none
        let l ← mkLambdaFVars #[z] (← r.left); let q ← mkLambdaFVars #[z] r.P
        return some (⟨mkApp2 (mkConst ``Exists [1]) dz q, exCongr dz l q (← mkLambdaFVars #[z] r.pf), some (mkApp2 (mkConst ``Exists [1]) dz l)⟩ : Rd)
      if let some r := r? then
        let R ← withLocalDeclD `z dz fun z => do mkLambdaFVars #[z, a] (mkApp f z).headBeta
        let pf ← mkAppOptM ``Tidy.exEx #[d, dz, p, R, ← mkLambdaFVars #[a] h]
        return some ⟨r.P, mkAppN (mkConst ``Iff.trans) #[whole, ← r.left, r.P, pf, r.pf], some whole⟩
    return none
/-- the obvious simplifications once more -/
partial def again (P : Expr) : R Rd := do
  let P := P.consumeMData.headBeta
  return { (← again' P) with L := some P }
partial def again' (P : Expr) : R Rd := do
  match P with
  | .forallE n d b _ =>
    if !b.hasLooseBVars then if (← inferType d).isProp then return ← sImpT d b (← again d) (← again b)
    qAllT d (fun x => again (b.instantiate1 x)) n
  | _ =>
  match P.getAppFnArgs with
  | (``And, #[p, q]) => sAnd p q (← again p) (← again q)
  | (``Or, #[p, q]) => sOr p q (← again p) (← again q)
  | (``Not, #[p]) => sNot (← again p)
  | (``Iff, #[p, q]) => sIff (← again p) (← again q)
  | (``Exists, #[d, f]) => do
    let r ← qExT d (fun x => again (mkApp f x).headBeta) (if f.isLambda then f.bindingName! else `x)
    unless (← read).tables && functional d do return r
    -- `∃ z, z has the table`: once more, the table being simpler now
    let (``Exists, #[d, f]) := r.P.getAppFnArgs | return r
    let k ← kindOfTy d.appArg!
    withLocalDeclD `z d fun z => do
      let some (t, _) ← table? k z (mkApp f z).headBeta (← subKinds k) | return r
      if t.P.containsFVar z.fvarId! then return r
      let e ← there t
      if e.P == r.P || !(isT e.P || isF e.P) then return r
      let E ← exTab t
      if E != r.P then return r
      via r.pf e
  | (``Sem.Same, #[_, k, χ, ζ]) => if χ == ζ then return ⟨T, ← tidy `isT #[← ap ``same_refl #[(← read).M, k, χ]], none⟩ else return refl P
  | _ => return refl P
end
/-- what the formula q comes to -/
def readAll (q : Expr) : R Rd := do
  let r ← rd q
  via r.pf (← again r.P)
/-! ## The library's propositions, for predicative letters and individuals -/
/-- the kind of the individuals -/
def ind : Expr := mkApp (mkConst ``Arg.ind) (mkConst ``Ty.ind)
/-- The letters of the library's statement ty, of which V, S and the class are given: a letter for a class or a relation, or for a function, is one for a predicative function; kinds and types are those of
    individuals. k has the letters, the values put for the statement's own, and the statement. -/
partial def letters {α : Type} (V S inst ty : Expr) (xs vals : Array Expr) (k : Array Expr → Array Expr → Expr → MetaM α) : MetaM α := do
  let .forallE n d b _ := ty | k xs vals ty.headBeta
  let go (v : Expr) (x : Option Expr := none) := letters V S inst (b.instantiate1 v) (match x with | some x => xs.push x | none => xs) (vals.push v) k
  if d.isAppOf ``PM.Reducibility then return ← go inst
  if d.isConstOf ``Arg then return ← go ind
  if d.isConstOf ``Ty then return ← go (mkConst ``Ty.ind)
  let den (kk : Expr) : MetaM Expr := do return mkApp V (← tyOf kk)
  if let (``Arg.Sym, #[_, kk]) := d.getAppFnArgs then
    let kk ← whnfR kk
    if !isInd kk then return ← withLocalDeclD n (← den kk) fun φ => go (mkApp3 (mkConst ``Arg.app) V kk φ) φ
    return ← withLocalDeclD n (← den kk) fun x => go x x
  if d.isArrow && d.bindingBody!.isAppOf ``QF then if let (``Arg.Sym, #[_, kk]) := d.bindingDomain!.getAppFnArgs then
    let kc := mkApp (mkConst ``Arg.cls) kk
    return ← withLocalDeclD n (← den kc) fun φ => go (mkApp3 (mkConst ``Arg.app) V kc φ) φ
  -- a function of two individuals
  if d.isArrow && d.bindingBody!.isArrow && d.bindingBody!.bindingBody!.isAppOf ``QF then
    if let (``Arg.Sym, #[_, k1]) := d.bindingDomain!.getAppFnArgs then if let (``Arg.Sym, #[_, k2]) := d.bindingBody!.bindingDomain!.getAppFnArgs then
      let kr := mkApp2 (mkConst ``Arg.rel) k1 k2
      return ← withLocalDeclD n (← den kr) fun φ => go (mkApp3 (mkConst ``Arg.app) V kr φ) φ
  if ← Meta.isProp d then
    -- a premiss: that a letter is given, or that a function of an individual is extensional
    return ← go (mkApp2 (mkConst ``lcProof) d (mkConst ``True))
  if d.isApp && d.appFn! == V then return ← withLocalDeclD n (mkApp V (← tyOf' d.appArg!)) fun x => go x x
  throwError "a letter not treated: {d}"
where tyOf' (τ : Expr) : MetaM Expr := do
  match (← whnfR τ).getAppFnArgs with
  | (``Ty.fn1, #[a, k]) => return mkApp2 (mkConst ``Ty.fn1) (← tyOf' a) k
  | (``Ty.fn2, #[a, b, k]) => return mkApp3 (mkConst ``Ty.fn2) (← tyOf' a) (← tyOf' b) k
  | _ => whnfR τ
/-- the proposition of the library with these letters: the formula p in `QThm S p` -/
def propositionOf {α : Type} (c : Name) (V : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  withLocalDeclD `S (mkApp (mkConst ``Sys) V) fun S => withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
    let ty ← instantiateForall (← getConstInfo c).type #[V, S]
    letters V S inst ty #[] #[] fun xs _ p => do
      unless p.isAppOf ``QThm do throwError "no assertion: {p}"
      k xs p.appArg!.headBeta
end SymbolReader

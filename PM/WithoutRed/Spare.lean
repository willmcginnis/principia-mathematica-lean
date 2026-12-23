import Lean
import PM.WithoutRed.Steps
import PM.WithoutRed.Constant
import PM.WithoutRed.Presupposed
/-!
  Meta code that turns a proof using ✱12·1 or ✱12·11 into one that does not, where it can, and that finds a written
  formula at which a proposition fails without them (docs/REDUCIBILITY_MAP.md). It is not part of any argument: it
  builds a proof term, and Lean's kernel checks the term. It lives outside the `PM` namespace, as the check programs do.

  `elim` takes the library's proof of a proposition at given letters and unfolds every lemma that uses the axiom,
  until it meets ✱12·1, ✱12·11 or ✱13·101 at a definite function.
  - ✱12·1 at ψ (`rep1`, `rep2`): ψ is brought to a simpler formula (`norm`): x ∈ ẑ(χz) becomes χx where χ is itself
    equivalent to a predicative function, and an identity of two such classes becomes formal equivalence. If the
    result is f!x, then f is the predicative function wanted and nothing more is used. If it is built as `Built` says,
    comprehension gives one. Otherwise the attempt fails.
  - ✱13·101 at ψ (`mono`): by the same, or part by part through ψ, down to the places where x stands.
  - ẑ(ψz) = ẑ(χz) from ψx ≡ₓ χx (✱20·13, ✱20·15): by a predicative function of either.
  `byCases` does this for letters of any order: with a predicative function of the letter's values, or with the letter
  replaced by a null function where no such function exists. `equivOf` proves a proposition equivalent to ✱12·1 or
  ✱12·11 at its letter.

  `contradict` looks the other way: from the hypothesis that no predicative function has the values of ψ, which holds
  of a and not of b, it derives the negation of a proposition, ψ and matrices being put for its letters. `writtenAt` then
  puts `x = a` for ψ, of which that is true in PM/WithoutRed/Periodic.lean, and `ownAt` a formula of which it is true in
  `ownS` (PM/WithoutRed/Constant.lean). `ownEval` evaluates a proposition at such formulas.

  A failure means only that nothing was found.
-/
namespace SpareRed
open Lean Meta Elab PM PM.WithoutRed

structure Ctx where
  V : Expr
  S : Expr
  /-- proof of `Low q S`, if comprehension may be used -/
  low : Option Expr
  /-- q -/
  q : Expr
  /-- proof of `Matrices S`, for letters that stand for written formulas -/
  matrices : Option Expr := none
  /-- whether apparent functions are granted, and a proof of `Presupposes w S`, if formulas with apparent variables are granted too: w is
      `extent lo` -/
  more : Option (Bool × Expr) := none
  /-- a proof of `ForIndividuals S`, if formulas with apparent variables are granted in functions of individuals only -/
  ind : Option Expr := none
  /-- whether `norm` also uses what a description supplies, and that one side of an identity is given (PM/WithoutRed/Supplied.lean) -/
  supplied : Bool := false
  /-- whether `norm` takes off every `∼∼` -/
  tidy : Bool := false
  /-- a value of the type, in a structure where one is at hand: `norm` then takes off a quantifier whose variable does not occur -/
  value : Expr → MetaM (Option Expr) := fun _ => return none
structure St where
  memo : Std.HashMap Expr Expr := {}
abbrev M := ReaderT Ctx (StateRefT St MetaM)

def lem (n : Name) (args : Array (Option Expr)) : M Expr := do
  let c ← read
  mkAppOptM n (#[some c.V, some c.S] ++ args)

/-- the constructor form of a formula -/
def qf (p : Expr) : MetaM Expr := do whnfR p.headBeta
def mkQ (n : Name) (args : Array Expr) : M Expr := do return mkAppN (mkConst n) (#[(← read).V] ++ args)
def beta1 (f x : Expr) : Expr := (mkApp f x).headBeta
def Tm : M Expr := do return mkApp (mkConst ``PM.WithoutRed.T) (← read).V
def isT (p : Expr) : Bool := p.isAppOf ``PM.WithoutRed.T
def typeOfVar (t : Expr) : Expr := t.appArg!

/-- a type `fn1 a 0` -/
def isPred1 (τ : Expr) : MetaM (Option Expr) := do
  let τ ← whnfR τ
  match τ.getAppFnArgs with
  | (``Ty.fn1, #[a, k]) => if ← isDefEq k (mkNatLit 0) then return some a else return none
  | _ => return none
def isPred2 (τ : Expr) : MetaM (Option (Expr × Expr)) := do
  let τ ← whnfR τ
  match τ.getAppFnArgs with
  | (``Ty.fn2, #[a, b, k]) => if ← isDefEq k (mkNatLit 0) then return some (a, b) else return none
  | _ => return none

/-- a proof of `m ≤ n` by computation, or an error -/
def leDecide (m n : Expr) : MetaM Expr := do
  let p := mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst ``instLENat) m n
  let d := mkApp2 (mkConst ``Decidable.decide) p (mkApp2 (mkConst ``Nat.decLe) m n)
  unless (← whnfD d).isConstOf ``Bool.true do throwError "order: {m} ≤ {n} does not hold by computation"
  return mkApp3 (mkConst ``of_decide_eq_true) p (mkApp2 (mkConst ``Nat.decLe) m n)
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
/-- `b.ord ≤ a.ord` where it holds by computation -/
def ordLe (b a : Expr) : MetaM Expr := do
  let oa := mkApp (mkConst ``Ty.ord) a
  let ob := mkApp (mkConst ``Ty.ord) b
  if ← isDefEq a b then return mkApp (mkConst ``Nat.le_refl) oa
  leDecide ob oa

def natLe (m n : Expr) : MetaM Expr := do
  if ← withReducible <| isDefEq m n then return mkApp (mkConst ``Nat.le_refl) m
  if ← isDefEq m n then return mkApp (mkConst ``Nat.le_refl) m
  leDecide m n

/-- `Lvl p n` and `IsMatrix p` -/
partial def lvl (p n : Expr) : M Expr := do
  let p ← qf p
  match p.getAppFnArgs with
  | (``QF.atom, #[V, P, xs]) => return mkAppN (mkConst ``Lvl.atom) #[V, P, xs, n, ← natLe (mkNatLit 1) n]
  | (``QF.app1, #[V, a, k, f, x]) =>
    return mkAppN (mkConst ``Lvl.app1) #[V, a, k, n, f, x, ← natLe (mkApp (mkConst ``Ty.ord) (mkApp2 (mkConst ``Ty.fn1) a k)) n]
  | (``QF.app2, #[V, a, b, k, f, x, y]) =>
    return mkAppN (mkConst ``Lvl.app2) #[V, a, b, k, n, f, x, y, ← natLe (mkApp (mkConst ``Ty.ord) (mkApp3 (mkConst ``Ty.fn2) a b k)) n]
  | (``QF.neg, #[V, q]) => return mkAppN (mkConst ``Lvl.neg) #[V, q, n, ← lvl q n]
  | (``QF.or, #[V, q, r]) => return mkAppN (mkConst ``Lvl.or) #[V, q, r, n, ← lvl q n, ← lvl r n]
  | (``QF.all, #[V, τ, f]) =>
    let ot := mkApp (mkConst ``Ty.ord) τ
    let h1 ← natLe (mkNatAdd ot (mkNatLit 1)) n
    let h2 ← withLocalDeclD `z (mkApp V τ) fun z => do mkLambdaFVars #[z] (← lvl (beta1 f z) n)
    return mkAppN (mkConst ``Lvl.all) #[V, τ, n, f, h1, h2]
  | _ => throwError "not a matrix: {p}"
partial def mat (p : Expr) : M Expr := do
  let p ← qf p
  match p.getAppFnArgs with
  | (``QF.atom, #[V, P, xs]) => return mkAppN (mkConst ``IsMatrix.atom) #[V, P, xs]
  | (``QF.app1, #[V, a, k, f, x]) => return mkAppN (mkConst ``IsMatrix.app1) #[V, a, k, f, x]
  | (``QF.app2, #[V, a, b, k, f, x, y]) => return mkAppN (mkConst ``IsMatrix.app2) #[V, a, b, k, f, x, y]
  | (``QF.neg, #[V, q]) => return mkAppN (mkConst ``IsMatrix.neg) #[V, q, ← mat q]
  | (``QF.or, #[V, q, r]) => return mkAppN (mkConst ``IsMatrix.or) #[V, q, r, ← mat q, ← mat r]
  | _ => throwError "not a matrix: {p}"

def ordLeMax (τ a b mx : Expr) : MetaM Expr := do
  let o (t : Expr) := mkApp (mkConst ``Ty.ord) t
  if ← isDefEq τ a then return mkApp2 (mkConst ``le_max_left') (o a) (o b)
  if ← isDefEq τ b then return mkApp2 (mkConst ``le_max_right') (o a) (o b)
  leDecide (o τ) mx
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
/-- `q = false → IsMatrix p` -/
def matIf (qq p : Expr) : M Expr := do
  let eq := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) qq (mkConst ``Bool.false)
  if qq.isConstOf ``Bool.true then
    withLocalDeclD `h eq fun h => do
      mkLambdaFVars #[h] (← mkAppOptM ``Bool.noConfusion #[mkApp2 (mkConst ``IsMatrix) (← read).V p, none, none, h])
  else return .lam `h eq (← mat p) .default
/-- `Built fun x => p` for x : V a -/
partial def built (a x p : Expr) : M Expr := do
  let p ← qf p
  let V := (← read).V
  let qq := (← read).q
  let isQ := qq.isConstOf ``Bool.true
  let lam (q : Expr) := mkLambdaFVars #[x] q
  if !p.containsFVar x.fvarId! then
    let n := mkNatAdd (mkApp (mkConst ``Ty.ord) a) (mkNatLit 1)
    return mkAppN (mkConst ``Built.const) #[V, qq, a, p, ← lvl p n, ← matIf qq p]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => return mkAppN (mkConst ``Built.neg) #[V, qq, a, ← lam q, ← built a x q]
  | (``QF.or, #[_, q, r]) => return mkAppN (mkConst ``Built.or) #[V, qq, a, ← lam q, ← lam r, ← built a x q, ← built a x r]
  | (``QF.app1, #[_, b, k, f, y]) =>
    if y == x && !f.containsFVar x.fvarId! then
      unless ← isDefEq k (mkNatLit 0) do throwError "a letter of higher order: {p}"
      return mkAppN (mkConst ``Built.app1) #[V, qq, a, f]
    if f == x && !y.containsFVar x.fvarId! then return mkAppN (mkConst ``Built.arg1) #[V, qq, b, k, y]
    throwError "not built: {p}"
  | (``QF.app2, #[_, b, c, k, f, y, z]) =>
    if f == x then return mkAppN (mkConst ``Built.arg2) #[V, qq, b, c, k, y, z]
    unless ← isDefEq k (mkNatLit 0) do throwError "a letter of higher order: {p}"
    if y == x && z == x then return mkAppN (mkConst ``Built.both) #[V, qq, a, f]
    if y == x then return mkAppN (mkConst ``Built.left) #[V, qq, a, c, f, z, ← ordLe c a]
    return mkAppN (mkConst ``Built.right) #[V, qq, a, b, f, y, ← ordLe b a]
  | (``QF.all, #[_, τ, f]) =>
    unless isQ do throwError "not a matrix: {p}"
    withLocalDeclD `z (mkApp V τ) fun z => do
      let b := beta1 f z
      let h ← built a x b
      return mkAppN (mkConst ``Built.all) #[V, qq, a, τ, ← mkLambdaFVars #[x, z] b, reflTrue, ← ordLe τ a, ← mkLambdaFVars #[z] h]
  | _ => throwError "not built: {p}"
partial def built2 (a b x y p : Expr) : M Expr := do
  let p ← qf p
  let V := (← read).V
  let qq := (← read).q
  let isQ := qq.isConstOf ``Bool.true
  let lam (q : Expr) := mkLambdaFVars #[x, y] q
  let has (e v : Expr) := e.containsFVar v.fvarId!
  if !has p x && !has p y then
    let n := mkNatAdd (← mkAppM ``Max.max #[mkApp (mkConst ``Ty.ord) a, mkApp (mkConst ``Ty.ord) b]) (mkNatLit 1)
    return mkAppN (mkConst ``Built2.const) #[V, qq, a, b, p, ← lvl p n, ← matIf qq p]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => return mkAppN (mkConst ``Built2.neg) #[V, qq, a, b, ← lam q, ← built2 a b x y q]
  | (``QF.or, #[_, q, r]) => return mkAppN (mkConst ``Built2.or) #[V, qq, a, b, ← lam q, ← lam r, ← built2 a b x y q, ← built2 a b x y r]
  | (``QF.app1, #[_, _, k, f, z]) =>
    unless ← isDefEq k (mkNatLit 0) do throwError "a letter of higher order: {p}"
    if z == x then return mkAppN (mkConst ``Built2.fst) #[V, qq, a, b, f]
    if z == y then return mkAppN (mkConst ``Built2.snd) #[V, qq, a, b, f]
    throwError "not built: {p}"
  | (``QF.app2, #[_, _, _, k, f, z, w]) =>
    unless ← isDefEq k (mkNatLit 0) do throwError "a letter of higher order: {p}"
    if z == x && w == y then return mkAppN (mkConst ``Built2.app2) #[V, qq, a, b, f]
    if z == y && w == x then return mkAppN (mkConst ``Built2.swap) #[V, qq, a, b, f]
    throwError "not built: {p}"
  | (``QF.all, #[_, τ, f]) =>
    unless isQ do throwError "not a matrix: {p}"
    withLocalDeclD `z (mkApp V τ) fun z => do
      let c := beta1 f z
      let h ← built2 a b x y c
      let mx ← mkAppM ``Max.max #[mkApp (mkConst ``Ty.ord) a, mkApp (mkConst ``Ty.ord) b]
      return mkAppN (mkConst ``Built2.all) #[V, qq, a, b, τ, ← mkLambdaFVars #[x, y, z] c, reflTrue, ← ordLeMax τ a b mx, ← mkLambdaFVars #[z] h]
  | _ => throwError "not built: {p}"

/-! Formulas with apparent variables (PM/WithoutRed/Presupposed.lean), at types that are given in full -/
/-- the apparent variables granted: individuals only, or those too that an argument presupposes -/
def extent (lo : Bool) : Expr := mkConst (if lo then ``Apparent.presupposed else ``Apparent.individuals)
/-- the order of a type, if it is given in full -/
partial def ordOf (τ : Expr) : MetaM Nat := do
  let τ ← whnfR τ
  let num (k : Expr) : MetaM Nat := do
    let some n ← getNatValue? (← whnfD k) | throwError "order: {k}"
    return n
  match τ.getAppFnArgs with
  | (``Ty.ind, _) => return 0
  | (``Ty.fn1, #[a, k]) => return (← ordOf a) + 1 + (← num k)
  | (``Ty.fn2, #[a, b, k]) => return max (← ordOf a) (← ordOf b) + 1 + (← num k)
  | _ => throwError "order: {τ}"
/-- does an argument of type a bring the totality τ (`PM.WithoutRed.brings`)? -/
partial def brings (a τ : Expr) : MetaM Bool := do
  let a ← whnfR a
  if ← isDefEq a τ then return true
  match a.getAppFnArgs with
  | (``Ty.fn1, #[b, _]) => brings b τ
  | (``Ty.fn2, #[b, c, _]) => return (← brings b τ) || (← brings c τ)
  | _ => return false
/-- p as a `Frm`, the places being these variables, the first innermost, each with its type; n is the highest order of an
    argument, and args are the types of the arguments -/
partial def frm (lo : Bool) (n : Nat) (args : List Expr) (places : List (Expr × Expr)) (p : Expr) : M Expr := do
  let V := (← read).V
  let ty := mkConst ``Ty
  let Γ := places.foldr (fun (_, τ) l => mkApp3 (mkConst ``List.cons [.zero]) ty τ l) (mkApp (mkConst ``List.nil [.zero]) ty)
  let place? (t : Expr) : Option (Expr × Expr) := Id.run do
    let some i := places.findIdx? (·.1 == t) | return none
    let τ := places[i]!.2
    let ctx (j : Nat) := (places.drop j).foldr (fun (_, τ) l => mkApp3 (mkConst ``List.cons [.zero]) ty τ l) (mkApp (mkConst ``List.nil [.zero]) ty)
    let mut e := mkApp2 (mkConst ``Place.z) τ (ctx (i + 1))
    for j in (List.range i).reverse do e := mkAppN (mkConst ``Place.s) #[places[j]!.2, τ, ctx (j + 1), e]
    return some (e, τ)
  let term (a t : Expr) : M (Expr × Bool) := do
    let t ← whnfR t
    if let some (e, _) := place? t then return (mkAppN (mkConst ``Term.place) #[V, Γ, a, e], true)
    if places.any fun (x, _) => t.containsFVar x.fvarId! then throwError "not written: {t}"
    return (mkAppN (mkConst ``Term.var) #[V, Γ, a, t], false)
  let p ← qf p
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => return mkApp3 (mkConst ``Frm.neg) V Γ (← frm lo n args places q)
  | (``QF.or, #[_, q, r]) => return mkApp4 (mkConst ``Frm.or) V Γ (← frm lo n args places q) (← frm lo n args places r)
  | (``QF.app1, #[_, a, k, f, x]) =>
    let τ := mkApp2 (mkConst ``Ty.fn1) a k
    let (f', _) ← term τ f
    let (x', i) ← term a x
    unless (← ordOf τ) ≤ n + 1 do throwError "a letter of higher order: {p}"
    if i then unless ← isDefEq k (mkNatLit 0) do throwError "a letter of higher order: {p}"
    return mkAppN (mkConst ``Frm.app1) #[V, Γ, a, k, f', x']
  | (``QF.app2, #[_, a, b, k, f, x, y]) =>
    let τ := mkApp3 (mkConst ``Ty.fn2) a b k
    let (f', _) ← term τ f
    let (x', i) ← term a x
    let (y', j) ← term b y
    unless (← ordOf τ) ≤ n + 1 do throwError "a letter of higher order: {p}"
    if i || j then unless ← isDefEq k (mkNatLit 0) do throwError "a letter of higher order: {p}"
    return mkAppN (mkConst ``Frm.app2) #[V, Γ, a, b, k, f', x', y']
  | (``QF.all, #[_, τ, f]) =>
    unless (← ordOf τ) == 0 || (lo && (← args.anyM (brings · τ))) do throwError "an apparent variable not granted: {τ}"
    withLocalDeclD `z (mkApp V τ) fun z => do
      return mkApp4 (mkConst ``Frm.all) V Γ τ (← frm lo n args ((z, τ) :: places) (beta1 f z))
  | (``QF.atom, #[_, P, xs]) =>
    if places.any fun (x, _) => xs.containsFVar x.fvarId! then throwError "not written: {p}"
    let ind := mkConst ``Ty.ind
    let f := .lam `x (mkApp V ind) (mkAppN (mkConst ``Term.var) #[V, Γ, ind, .bvar 0]) .default
    return mkAppN (mkConst ``Frm.atom) #[V, Γ, P, ← mkAppM ``List.map #[f, xs]]
  | _ => throwError "not written: {p}"
def reflT : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- `neg (all fun φ => neg (and (A φ) (G φ)))` with A the definition of a class or relation -/
def clsForm? (p : Expr) : M (Option (Bool × Expr × Expr × Expr)) := do
  let (``QF.neg, #[_, q]) := p.getAppFnArgs | return none
  let q ← qf q
  let (``QF.all, #[_, τ, f]) := q.getAppFnArgs | return none
  let V := (← read).V
  let one ← isPred1 τ
  let two ← isPred2 τ
  if one.isNone && two.isNone then return none
  withLocalDeclD `φ (mkApp V τ) fun φ => do
    let b ← qf (beta1 f φ)
    let (``QF.neg, #[_, c]) := b.getAppFnArgs | return none
    let c ← qf c
    let (``QF.neg, #[_, d]) := c.getAppFnArgs | return none
    let d ← qf d
    let (``QF.or, #[_, nA, nG]) := d.getAppFnArgs | return none
    let nA ← qf nA; let nG ← qf nG
    let (``QF.neg, #[_, A]) := nA.getAppFnArgs | return none
    let (``QF.neg, #[_, G]) := nG.getAppFnArgs | return none
    -- A = all x, neg (or (neg (φ x ⊃ ψ x)) (neg (ψ x ⊃ φ x)))
    let iffRight (r : Expr) (lhsOk : Expr → MetaM Bool) : MetaM (Option Expr) := do
      let r ← qf r
      let (``QF.neg, #[_, r]) := r.getAppFnArgs | return none
      let r ← qf r
      let (``QF.or, #[_, l, _]) := r.getAppFnArgs | return none
      let l ← qf l
      let (``QF.neg, #[_, l]) := l.getAppFnArgs | return none
      let l ← qf l
      let (``QF.or, #[_, nl, rr]) := l.getAppFnArgs | return none
      let nl ← qf nl
      let (``QF.neg, #[_, ll]) := nl.getAppFnArgs | return none
      if ← lhsOk (← qf ll) then return some rr.headBeta else return none
    let A ← qf A
    let (``QF.all, #[_, a', g]) := A.getAppFnArgs | return none
    match one, two with
    | some a, _ =>
      withLocalDeclD `x (mkApp V a') fun x => do
        let some r ← iffRight (beta1 g x) (fun l => return l.isAppOf ``QF.app1 && l.getArg! 3 == φ && l.getArg! 4 == x) | return none
        if r.containsFVar φ.fvarId! then return none
        return some (true, a, ← mkLambdaFVars #[x] r, ← mkLambdaFVars #[φ] G)
    | _, some (a, b) =>
      withLocalDeclD `x (mkApp V a') fun x => do
        let g ← qf (beta1 g x)
        let (``QF.all, #[_, b', g]) := g.getAppFnArgs | return none
        withLocalDeclD `y (mkApp V b') fun y => do
          let some r ← iffRight (beta1 g y) (fun l => return l.isAppOf ``QF.app2 && l.getArg! 4 == φ && l.getArg! 5 == x && l.getArg! 6 == y) | return none
          if r.containsFVar φ.fvarId! then return none
          return some (false, mkApp2 (mkConst ``Prod.mk) a b, ← mkLambdaFVars #[x, y] r, ← mkLambdaFVars #[φ] G)
    | _, _ => return none

def isF (p : Expr) : Bool := p.isAppOf ``QF.neg && isT p.appArg!
def fold (base : Option Expr) (t : Expr) (p : Expr) : M (Expr × Option Expr) := do
  match base with
  | none => return (p, some t)
  | some b => return (p, some (← mkAppM ``qiffTrans #[b, t]))
/-- `(∃φ) : ψx . ≡ₓ . φ!x`, or for two arguments -/
def repForm? (p : Expr) : M (Option (Bool × Expr × Expr)) := do
  let (``QF.neg, #[_, q]) := p.getAppFnArgs | return none
  let q ← qf q
  let (``QF.all, #[_, τ, f]) := q.getAppFnArgs | return none
  let V := (← read).V
  let one ← isPred1 τ
  let two ← isPred2 τ
  if one.isNone && two.isNone then return none
  withLocalDeclD `φ (mkApp V τ) fun φ => do
    let b ← qf (beta1 f φ)
    let (``QF.neg, #[_, A]) := b.getAppFnArgs | return none
    let A ← qf A
    let (``QF.all, #[_, a', g]) := A.getAppFnArgs | return none
    let left (r : Expr) : MetaM (Option (Expr × Expr)) := do
      let r ← qf r
      let (``QF.neg, #[_, r]) := r.getAppFnArgs | return none
      let r ← qf r
      let (``QF.or, #[_, l, _]) := r.getAppFnArgs | return none
      let l ← qf l
      let (``QF.neg, #[_, l]) := l.getAppFnArgs | return none
      let l ← qf l
      let (``QF.or, #[_, nl, rr]) := l.getAppFnArgs | return none
      let nl ← qf nl
      let (``QF.neg, #[_, ll]) := nl.getAppFnArgs | return none
      return some (← qf ll, ← qf rr)
    match one, two with
    | some a, _ => withLocalDeclD `x (mkApp V a') fun x => do
        let some (l, r) ← left (beta1 g x) | return none
        if l.containsFVar φ.fvarId! then return none
        unless r.isAppOf ``QF.app1 && r.getArg! 3 == φ && r.getArg! 4 == x do return none
        return some (true, a, ← mkLambdaFVars #[x] l)
    | _, some (a, b) => withLocalDeclD `x (mkApp V a') fun x => do
        let g ← qf (beta1 g x)
        let (``QF.all, #[_, b', g]) := g.getAppFnArgs | return none
        withLocalDeclD `y (mkApp V b') fun y => do
          let some (l, r) ← left (beta1 g y) | return none
          if l.containsFVar φ.fvarId! then return none
          unless r.isAppOf ``QF.app2 && r.getArg! 4 == φ && r.getArg! 5 == x && r.getArg! 6 == y do return none
          return some (false, mkApp2 (mkConst ``Prod.mk) a b, ← mkLambdaFVars #[x, y] l)
    | _, _ => return none

/-- `(∃φ) . Aφ . Gφ` with φ of a type τ: τ, and A and G as functions of φ -/
def exForm? (V p : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let (``QF.neg, #[_, q]) := p.getAppFnArgs | return none
  let (``QF.all, #[_, τ, f]) := (← qf q).getAppFnArgs | return none
  withLocalDeclD `φ (mkApp V τ) fun φ => do
    let (``QF.neg, #[_, c]) := (← qf (beta1 f φ)).getAppFnArgs | return none
    let (``QF.neg, #[_, d]) := (← qf c).getAppFnArgs | return none
    let (``QF.or, #[_, nA, nG]) := (← qf d).getAppFnArgs | return none
    let (``QF.neg, #[_, A]) := (← qf nA).getAppFnArgs | return none
    let (``QF.neg, #[_, G]) := (← qf nG).getAppFnArgs | return none
    return some (τ, ← mkLambdaFVars #[φ] A, ← mkLambdaFVars #[φ] G)
/-- the sides of p ≡ q -/
def iffForm? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``QF.neg, #[_, r]) := (← qf p).getAppFnArgs | return none
  let (``QF.or, #[_, l, _]) := (← qf r).getAppFnArgs | return none
  let (``QF.neg, #[_, l]) := (← qf l).getAppFnArgs | return none
  let (``QF.or, #[_, nl, rr]) := (← qf l).getAppFnArgs | return none
  let (``QF.neg, #[_, ll]) := (← qf nl).getAppFnArgs | return none
  return some (ll, rr)

/-- the parts of p . q -/
def andForm? (p : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``QF.neg, #[_, d]) := (← qf p).getAppFnArgs | return none
  let (``QF.or, #[_, nA, nG]) := (← qf d).getAppFnArgs | return none
  let (``QF.neg, #[_, A]) := (← qf nA).getAppFnArgs | return none
  let (``QF.neg, #[_, G]) := (← qf nG).getAppFnArgs | return none
  return some (A, G)
/-- `χ!z ≡_z Kz`, or for two: K -/
def fiffRight? (V χ p : Expr) (two : Bool) : MetaM (Option Expr) := do
  let (``QF.all, #[_, τ, f]) := (← qf p).getAppFnArgs | return none
  withLocalDeclD `z (mkApp V τ) fun z => do
    if two then
      let (``QF.all, #[_, σ, g]) := (← qf (beta1 f z)).getAppFnArgs | return none
      withLocalDeclD `w (mkApp V σ) fun w => do
        let some (l, r) ← iffForm? (beta1 g w) | return none
        let l ← qf l
        unless l.isAppOf ``QF.app2 && l.getArg! 4 == χ && l.getArg! 5 == z && l.getArg! 6 == w && !r.containsFVar χ.fvarId! do return none
        return some (← mkLambdaFVars #[z, w] r)
    else
      let some (l, r) ← iffForm? (beta1 f z) | return none
      let l ← qf l
      unless l.isAppOf ``QF.app1 && l.getArg! 3 == χ && l.getArg! 4 == z && !r.containsFVar χ.fvarId! do return none
      return some (← mkLambdaFVars #[z] r)
/-- propositions that say what a relation between classes, relations and individuals comes to, `αDR . ≡ . α = x̂{(∃y) . xRy}` and
    the like. The program that uses them proves them first, under these names, for predicative letters and with quantifiers over
    individuals granted. -/
def rules : List Name := [`PM.q31_1, `PM.q32_1, `PM.q32_101, `PM.q33_1, `PM.q33_101, `PM.q33_102, `PM.q33_103, `PM.q37_101]
def ruleName (n : Name) : Name := `RedMapRule ++ .mkSimple n.getString!
/-- the theorems of PM/WithoutRed/Supplied.lean on what `αDR` and the like come to -/
def suppliedRules : List Name := [`PM.WithoutRed.holds_D, `PM.WithoutRed.holds_convD, `PM.WithoutRed.holds_C, `PM.WithoutRed.holds_F, `PM.WithoutRed.holds_to,
  `PM.WithoutRed.holds_from, `PM.WithoutRed.holds_epsilon]
mutual
/-- `norm`, and `∼∼` taken off -/
partial def norm' (p : Expr) : M (Expr × Option Expr) := do
  let (q, h) ← norm p
  let (``QF.neg, #[_, r]) := q.getAppFnArgs | return (q, h)
  let (``QF.neg, #[_, r]) := (← qf r).getAppFnArgs | return (q, h)
  let t ← lem ``not_not_iff #[r]
  let t ← match h with | none => pure t | some h => mkAppM ``qiffTrans #[h, t]
  return (← qf r, some t)
/-- p, and p' with a proof of p ≡ p' (none: p' is p) -/
partial def norm (p : Expr) : M (Expr × Option Expr) := do
  let p ← qf p
  if isT p then return (p, none)
  if let some r ← normCls p then return r
  if (← read).supplied then if let some r ← normSupplied p then return r
  if (← read).more.isSome || (← read).ind.isSome || (← read).supplied then
    if let some r ← normMix p then return r
    if let some r ← normRule p then return r
    if let some r ← normDesc p then return r
  if (← read).tidy then
    -- a context that stays keeps its form, so that it can be recognized
    if let some (one, a, ψ, G) ← clsForm? p then
      let V := (← read).V
      let normIn (q : Expr) : M (Expr × Expr) := do
        let (q', h) ← norm q
        return (q', ← match h with | some h => pure h | none => lem ``iff_refl' #[q])
      let (G', k) ← withLocalDeclD `φ (← inferType G).bindingDomain! fun φ => do
        let (g, k) ← normIn (beta1 G φ)
        return (← mkLambdaFVars #[φ] g, ← mkLambdaFVars #[φ] k)
      if one then
        return ← withLocalDeclD `x (mkApp V a) fun x => do
          let (q, h) ← normIn (beta1 ψ x)
          let ψ' ← mkLambdaFVars #[x] q
          return (← mkAppOptM ``QF.cls #[V, a, ψ', G'], some (← lem ``cls_congr #[a, ψ, ψ', G, G', ← mkLambdaFVars #[x] h, k]))
      let a₁ := a.getArg! 0; let b := a.getArg! 1
      return ← withLocalDeclD `x (mkApp V a₁) fun x => withLocalDeclD `y (mkApp V b) fun y => do
        let (q, h) ← normIn (mkApp2 ψ x y).headBeta
        let ψ' ← mkLambdaFVars #[x, y] q
        return (← mkAppOptM ``QF.rel #[V, a₁, b, ψ', G'], some (← lem ``rel_congr #[a₁, b, ψ, ψ', G, G', ← mkLambdaFVars #[x, y] h, k]))
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) =>
    let (q', h) ← norm q
    let p' ← mkQ ``QF.neg #[q']
    let base ← match h with
      | none => pure none
      | some h => pure (some (← lem ``iff_neg' #[q, q', h]))
    if (← read).tidy then
      if let (``QF.neg, #[_, r]) := q'.getAppFnArgs then return ← fold base (← lem ``not_not_iff #[r]) r
    if isF q' then return ← fold base (← lem ``iff_T #[p', ← lem ``Fm_thm #[]]) (← Tm)
    if let some (one, a, ψ) ← repForm? p' then
      try
        let hr ← if one then rep1 a ψ else rep2 (a.getArg! 0) (a.getArg! 1) ψ
        return ← fold base (← lem ``iff_T #[p', hr]) (← Tm)
      catch _ => pure ()
    return (p', base)
  | (``QF.or, #[_, q, r]) =>
    let (q', h1) ← norm q
    let (r', h2) ← norm r
    let p' ← mkQ ``QF.or #[q', r']
    let base ← match h1, h2 with
      | none, none => pure none
      | _, _ =>
        let h1 ← match h1 with | some h => pure h | none => lem ``iff_refl' #[q]
        let h2 ← match h2 with | some h => pure h | none => lem ``iff_refl' #[r]
        pure (some (← lem ``iff_or' #[q, q', r, r', h1, h2]))
    if isT q' then return ← fold base (← lem ``PM.WithoutRed.or_T_left #[q', r', ← lem ``T_thm #[]]) (← Tm)
    if isT r' then return ← fold base (← lem ``PM.WithoutRed.or_T_right #[q', r', ← lem ``T_thm #[]]) (← Tm)
    if isF q' then return ← fold base (← lem ``PM.WithoutRed.or_F_left #[q', r', ← lem ``Fm_thm #[]]) r'
    if isF r' then return ← fold base (← lem ``PM.WithoutRed.or_F_right #[q', r', ← lem ``Fm_thm #[]]) q'
    if ← withReducible (isDefEq q' r') then return ← fold base (← lem ``or_same #[q']) q'
    if let (``QF.neg, #[_, s]) := q'.getAppFnArgs then
      if ← withReducible (isDefEq s r') then
        let t ← lem ``iff_T #[p', ← mkAppOptM ``QL.t2_08 #[(← read).V, (← read).S, r']]
        let t' ← match base with | none => pure t | some b => mkAppM ``qiffTrans #[b, t]
        return (← Tm, some t')
    if let (``QF.neg, #[_, s]) := r'.getAppFnArgs then
      if ← withReducible (isDefEq s q') then
        let t ← lem ``iff_T #[p', ← lem ``lem_right #[q']]
        let t' ← match base with | none => pure t | some b => mkAppM ``qiffTrans #[b, t]
        return (← Tm, some t')
    return (p', base)
  | (``QF.all, #[_, τ, f]) =>
    withLocalDeclD `z (mkApp (← read).V τ) fun z => do
      let b := beta1 f z
      let (b', h) ← norm b
      if !b'.containsFVar z.fvarId! then
        if let some v ← (← read).value τ then
          let t ← lem ``all_idle #[τ, v, b']
          let some h := h | return (b', some t)
          let h ← lem ``iff_all' #[τ, ← mkLambdaFVars #[z] b, ← mkLambdaFVars #[z] b', ← mkLambdaFVars #[z] h]
          return ← fold (some h) t b'
      match h with
      | none => return (p, none)
      | some h =>
        let f' ← mkLambdaFVars #[z] b'
        let h ← lem ``iff_all' #[τ, ← mkLambdaFVars #[z] b, f', ← mkLambdaFVars #[z] h]
        if isT b' then
          let t ← lem ``iff_T #[← mkQ ``QF.all #[τ, f'], ← lem ``all_T #[τ]]
          return (← Tm, some (← mkAppM ``qiffTrans #[h, t]))
        return (← mkQ ``QF.all #[τ, f'], some h)
  | _ => return (p, none)
/-- an equivalence in the list of `rules` whose left side is p -/
partial def normRule (p : Expr) : M (Option (Expr × Option Expr)) := do
  let c ← read
  let some (lo, hM) := c.more | return none
  let some (τ, _, _) ← exForm? c.V p | return none
  -- the relations of the rules hold between classes or relations, or one of these and an individual
  let some (a, b) ← isPred2 τ | return none
  if (← whnfR a).isConstOf ``Ty.ind && (← whnfR b).isConstOf ``Ty.ind then return none
  let hM := if lo then mkAppN (mkConst ``Presupposes.individuals) #[c.V, c.S, extent true, hM] else hM
  for n in rules do
    let r := ruleName n
    let some ci := (← getEnv).find? r | continue
    let ty ← instantiateForall ci.type #[c.V, c.S, hM]
    let (xs, _, t) ← forallMetaTelescope ty
    let t := t.headBeta.appArg!
    let some (l, _) ← pure (some (t.getAppArgs[1]!, ())) | continue
    if ← withReducible (isDefEq (← qf l) p) then
      let xs ← xs.mapM instantiateMVars
      if xs.any (·.hasExprMVar) then continue
      let q ← instantiateMVars t.getAppArgs[2]!
      let h := mkAppN (mkConst r) (#[c.V, c.S, hM] ++ xs)
      let (q', h') ← norm q
      match h' with
      | none => return some (q', some h)
      | some h' => return some (q', some (← mkAppM ``qiffTrans #[h, h']))
  return none
/-- an equivalence in the list of `suppliedRules` whose left side is p -/
partial def normSupplied (p : Expr) : M (Option (Expr × Option Expr)) := do
  let c ← read
  let some (τ, _, _) ← exForm? c.V p | return none
  let some (a, b) ← isPred2 τ | return none
  if (← whnfR a).isConstOf ``Ty.ind && (← whnfR b).isConstOf ``Ty.ind then return none
  for r in suppliedRules do
    let some ci := (← getEnv).find? r | continue
    let (xs, _, t) ← forallMetaTelescope (← instantiateForall ci.type #[c.V, c.S])
    let t := t.headBeta.appArg!
    let l := t.getAppArgs[1]!
    if ← withReducible (isDefEq (← qf l) p) then
      let xs ← xs.mapM instantiateMVars
      if xs.any (·.hasExprMVar) then continue
      let q ← instantiateMVars t.getAppArgs[2]!
      let h := mkAppN (mkConst r) (#[c.V, c.S] ++ xs)
      let (q', h') ← norm q
      match h' with
      | none => return some (q', some h)
      | some h' => return some (q', some (← mkAppM ``qiffTrans #[h, h']))
  return none
/-- `[(ια)(Φα)] . f(ια)(Φα)` and `E!(ια)(Φα)` for a class or a relation, where Φα comes to α = K -/
partial def normDesc (p : Expr) : M (Option (Expr × Option Expr)) := do
  let c ← read
  let V := c.V
  let some low := c.low | return none
  let (``QF.neg, #[_, q]) := p.getAppFnArgs | return none
  let (``QF.all, #[_, τ, f]) := (← qf q).getAppFnArgs | return none
  let one ← isPred1 τ
  let two ← isPred2 τ
  if one.isNone && two.isNone then return none
  let r? : Option (Expr × Expr × Option Expr × Expr × Option Expr) ← withLocalDeclD `θ (mkApp V τ) fun θ => do
    let (``QF.neg, #[_, body]) := (← qf (beta1 f θ)).getAppFnArgs | return none
    let body ← qf body
    let (A, G) ← match ← exForm? V p with
      | some (_, A, G) => pure (beta1 A θ, some G)
      | none => pure (body, none)
    let (``QF.all, #[_, σ, g]) := (← qf A).getAppFnArgs | return none
    unless ← withReducible (isDefEq σ τ) do return none
    withLocalDeclD `χ (mkApp V τ) fun χ => do
      let some (l, r) ← iffForm? (beta1 g χ) | return none
      if l.containsFVar θ.fvarId! then return none
      let idn ← if one.isSome then
          mkAppM ``QF.clsEq #[← mkAppM ``QF.pf #[χ], ← mkAppM ``QF.pf #[θ]]
        else mkAppM ``QF.relEq #[← mkAppM ``QF.pf2 #[χ], ← mkAppM ``QF.pf2 #[θ]]
      unless ← withReducible (isDefEq r (← qf idn)) do return none
      let (l', h) ← norm l
      let (g, K) ← match ← fiffRight? V χ l' two.isSome with
        | some K => pure (none, K)
        | none =>
          unless (← read).supplied && one.isSome do return none
          let some (g, A) ← andForm? l' | return none
          if g.containsFVar χ.fvarId! then return none
          let some K ← fiffRight? V χ A false | return none
          pure (some g, K)
      let h ← match h with | some h => pure h | none => lem ``iff_refl' #[l]
      return some (← mkLambdaFVars #[χ] l, K, G, ← mkLambdaFVars #[χ] h, g)
  let some (Φ, K, G, h, g) := r? | return none
  let mk (n : Name) (args : Array Expr) : M Expr := do
    mkAppOptM n (#[some V, some c.S] ++ (if one.isSome then #[none] else #[none, none]) ++ #[some low, some Φ, some K] ++ args.map some)
  let e ← match g, G with
    | some g, some G => mk `PM.WithoutRed.desc_cls_supplied #[g, G, h]
    | some g, none => mk `PM.WithoutRed.desc_cls_supplied_exists #[g, h]
    | none, some G => mk (if one.isSome then `PM.WithoutRed.desc_cls else `PM.WithoutRed.desc_rel) #[G, h]
    | none, none => mk (if one.isSome then `PM.WithoutRed.desc_cls_exists else `PM.WithoutRed.desc_rel_exists) #[h]
  let q := (← instantiateMVars (← inferType e)).appArg!.appArg!
  let (q', h') ← norm q
  match h' with
  | none => return some (q', some e)
  | some h' => return some (q', some (← mkAppM ``qiffTrans #[e, h']))
/-- an identity of classes of classes, or of relations of classes, the first of them given by a predicative function: formal
    equivalence -/
partial def normMix (p : Expr) : M (Option (Expr × Option Expr)) := do
  let V := (← read).V
  let some (τ, A, G) ← exForm? V p | return none
  let r? : Option (Name × Array Expr) ← withLocalDeclD `φ (mkApp V τ) fun φ => do
    let some (τ', A', G') ← exForm? V (← qf (beta1 G φ)) | return none
    unless ← withReducible (isDefEq τ τ') do return none
    unless ← withLocalDeclD `θ (mkApp V τ) (fun θ => do withReducible (isDefEq (beta1 G' θ) (mkAppN (mkConst ``QF.ident) #[V, τ, φ, θ]))) do return none
    let (``QF.all, #[_, σ, f]) := (← qf (beta1 A φ)).getAppFnArgs | return none
    let (``QF.all, #[_, _, f']) := (← qf (beta1 A' φ)).getAppFnArgs | return none
    withLocalDeclD `χ (mkApp V σ) fun χ => do
      let monoAt (el : Expr) (vs : Array Expr) : M Expr := withLocalDeclD `θ (mkApp V τ) fun θ => do
        let e := mkAppN (mkConst ``QF.ident) #[V, τ, φ, θ]
        let x := φ
        -- el with x for φ, from φ to θ
        let h ← withLocalDeclD `x (mkApp V τ) fun y => do
          let p := el.replaceFVar x y
          let h1 ← mono τ φ θ e true y p
          let h2 ← mono τ φ θ e false y p
          mkAppM ``iff_of_imp #[h1, h2]
        mkLambdaFVars (#[φ, θ] ++ vs) h
      let b ← qf (beta1 f χ); let b' ← qf (beta1 f' χ)
      if let some (l, el) ← iffForm? b then
        let some (l', el') ← iffForm? b' | return none
        if l.containsFVar φ.fvarId! || l'.containsFVar φ.fvarId! then return none
        unless ← withReducible (isDefEq el el') do return none
        let EL ← mkLambdaFVars #[φ, χ] el
        let m ← mkFreshExprMVar (mkApp V τ)
        unless ← isDefEq l (mkApp2 EL m χ).headBeta do return none
        let hr ← lem ``given1 #[none, none, EL, ← instantiateMVars m]
        return some (``mixEq1, #[τ, σ, EL, ← mkLambdaFVars #[χ] l, ← mkLambdaFVars #[χ] l', ← monoAt el #[χ], hr])
      let (``QF.all, #[_, ρ, g]) := b.getAppFnArgs | return none
      let (``QF.all, #[_, _, g']) := b'.getAppFnArgs | return none
      withLocalDeclD `ζ (mkApp V ρ) fun ζ => do
        let some (l, el) ← iffForm? (← qf (beta1 g ζ)) | return none
        let some (l', el') ← iffForm? (← qf (beta1 g' ζ)) | return none
        if l.containsFVar φ.fvarId! || l'.containsFVar φ.fvarId! then return none
        unless ← withReducible (isDefEq el el') do return none
        let EL ← mkLambdaFVars #[φ, χ, ζ] el
        let m ← mkFreshExprMVar (mkApp V τ)
        unless ← isDefEq l (mkApp3 EL m χ ζ).headBeta do return none
        let hr ← lem ``given2 #[none, none, none, EL, ← instantiateMVars m]
        return some (``mixEq2, #[τ, σ, ρ, EL, ← mkLambdaFVars #[χ, ζ] l, ← mkLambdaFVars #[χ, ζ] l', ← monoAt el #[χ, ζ], hr])
  let some (n, args) := r? | return none
  let h ← lem n (args.map some)
  let q := (← instantiateMVars (← inferType h)).appArg!.appArg!
  let (q', h') ← norm q
  match h' with
  | none => return some (q', some h)
  | some h' => return some (q', some (← mkAppM ``qiffTrans #[h, h']))
partial def normCls (p : Expr) : M (Option (Expr × Option Expr)) := do
  let some (one, a, ψ, G) ← clsForm? p | return none
  let V := (← read).V
  if let some hS := (← read).low then
    let some χ ← (withLocalDeclD `φ (← inferType G).bindingDomain! fun φ => do
      let some (one', _, χ, H) ← clsForm? (← qf (beta1 G φ)) | return none
      if one' != one || χ.containsFVar φ.fvarId! then return none
      withLocalDeclD `θ (← inferType H).bindingDomain! fun θ => do
        if ← withReducible (isDefEq (beta1 H θ) (← mkAppM ``QF.ident #[φ, θ])) then return some χ else return none) | normCls1 one a ψ G
    try
      let rep (θ : Expr) := if one then rep1 a θ else rep2 (a.getArg! 0) (a.getArg! 1) θ
      let (right, hr) ← try pure (false, ← rep ψ) catch e => if (← read).supplied then pure (true, ← rep χ) else throw e
      let c ← if one then lem (if right then `PM.WithoutRed.clsEq_rep_right else `PM.WithoutRed.clsEq_rep) #[a, (← read).q, hS, ψ, χ, hr]
        else lem (if right then `PM.WithoutRed.relEq_rep_right else `PM.WithoutRed.relEq_rep) #[a.getArg! 0, a.getArg! 1, (← read).q, hS, ψ, χ, hr]
      let q ← if one then mkAppOptM ``QF.fiff #[V, a, ψ, χ] else mkAppOptM ``QF.fiff2 #[V, a.getArg! 0, a.getArg! 1, ψ, χ]
      let (q', h3) ← norm q
      match h3 with
      | none => return some (q', some c)
      | some h3 => return some (q', some (← mkAppM ``qiffTrans #[c, h3]))
    catch _ => return none
  else normCls1 one a ψ G
partial def normCls1 (one : Bool) (a ψ G : Expr) : M (Option (Expr × Option Expr)) := do
  let V := (← read).V
  try
    let hr ← if one then rep1 a ψ else rep2 (a.getArg! 0) (a.getArg! 1) ψ
    let τ := (← inferType G).bindingDomain!
    withLocalDeclD `φ τ fun φ => do
      let g := beta1 G φ
      let (g', h1) ← norm g
      let e ← if one then
          withLocalDeclD `x (mkApp V a) fun x => do
            mkAppOptM ``QF.fiff #[V, a, ← mkLambdaFVars #[x] (← mkAppM ``QF.app1 #[φ, x]), ψ]
        else
          withLocalDeclD `x (mkApp V (a.getArg! 0)) fun x => withLocalDeclD `y (mkApp V (a.getArg! 1)) fun y => do
            mkAppOptM ``QF.fiff2 #[V, a.getArg! 0, a.getArg! 1, ← mkLambdaFVars #[x, y] (← mkAppM ``QF.app2 #[φ, x, y]), ψ]
      let (q, h2) ← ext one φ ψ e g'
      -- e ⊃ (g ≡ q)
      let h ← match h1 with
        | none => pure h2
        | some h1 => mkAppM ``qimpIffTransL #[h1, h2]
      let (q', h3) ← norm q
      let c ← lem (if one then ``cls_elim else ``rel_elim)
        ((if one then #[some a] else #[some (a.getArg! 0), some (a.getArg! 1)]) ++ #[some ψ, some G, some q, some (← mkLambdaFVars #[φ] h), some hr])
      match h3 with
      | none => return some (q', some c)
      | some h3 => return some (q', some (← mkAppM ``qiffTrans #[c, h3]))
  catch _ => return none
/-- e ⊃ (g ≡ q), q being g with φ!z replaced by ψ z -/
partial def ext (one : Bool) (φ ψ e g : Expr) : M (Expr × Expr) := do
  let g ← qf g
  if !g.containsFVar φ.fvarId! then return (g, ← lem ``imp_refl' #[e, g])
  match g.getAppFnArgs with
  | (``QF.app1, #[_, _, _, f, z]) =>
    if f == φ then return (beta1 ψ z, ← lem ``ext_atom1 #[none, φ, ψ, z])
    throwError "not extensional: {g}"
  | (``QF.app2, #[_, _, _, _, f, z, w]) =>
    if f == φ then return ((mkApp2 ψ z w).headBeta, ← lem ``ext_atom2 #[none, none, φ, ψ, z, w])
    throwError "not extensional: {g}"
  | (``QF.neg, #[_, q]) =>
    let (q', h) ← ext one φ ψ e q
    return (← mkQ ``QF.neg #[q'], ← lem ``impIff_neg #[e, q, q', h])
  | (``QF.or, #[_, q, r]) =>
    let (q', h1) ← ext one φ ψ e q
    let (r', h2) ← ext one φ ψ e r
    return (← mkQ ``QF.or #[q', r'], ← lem ``impIff_or #[e, q, q', r, r', h1, h2])
  | (``QF.all, #[_, τ, f]) =>
    withLocalDeclD `z (mkApp (← read).V τ) fun z => do
      let b := beta1 f z
      let (b', h) ← ext one φ ψ e b
      let f' ← mkLambdaFVars #[z] b'
      return (← mkQ ``QF.all #[τ, f'], ← lem ``impIff_all #[τ, e, ← mkLambdaFVars #[z] b, f', ← mkLambdaFVars #[z] h])
  | _ => throwError "ext: {g}"
partial def rep1 (a ψ : Expr) : M Expr := do
  withLocalDeclD `x (mkApp (← read).V a) fun x => do
    let p := beta1 ψ x
    let (p', h) ← norm' p
    let ψ' ← mkLambdaFVars #[x] p'
    let isVar ← match p'.getAppFnArgs with
      | (``QF.app1, #[_, _, k, f, y]) => pure (y == x && !f.containsFVar x.fvarId! && (← isDefEq k (mkNatLit 0)))
      | _ => pure false
    let r ← if isVar then lem ``rep1_var #[a, p'.getArg! 3]
      else match (← read).low with
        | none => throwError "no predicative function without comprehension: {ψ'}"
        | some hS =>
          let some (lo, hM) := (← read).more | try lem ``rep1_built #[a, (← read).q, hS, ψ', ← built a x p'] catch e =>
            let some hI := (← read).ind | throw e
            unless (← whnfR a).isConstOf ``Ty.ind do throw e
            let A ← frm false 0 [a] [(x, a)] p'
            mkExpectedTypeHint (mkAppN (mkConst ``rep1_ind) #[(← read).V, (← read).S, hI, A, reflT]) (mkAppN (mkConst ``Rep1) #[(← read).V, a, (← read).S, ψ'])
          try lem ``rep1_built #[a, (← read).q, hS, ψ', ← built a x p'] catch _ =>
            let A ← frm lo (← ordOf a) [a] [(x, a)] p'
            mkExpectedTypeHint (mkAppN (mkConst ``rep1_frm) #[(← read).V, (← read).S, a, extent lo, hM, A, reflT])
              (mkAppN (mkConst ``Rep1) #[(← read).V, a, (← read).S, ψ'])
    match h with
    | none => return r
    | some h => lem ``rep1_congr #[a, ψ, ψ', ← mkLambdaFVars #[x] h, r]
partial def rep2 (a b ψ : Expr) : M Expr := do
  let V := (← read).V
  withLocalDeclD `x (mkApp V a) fun x => withLocalDeclD `y (mkApp V b) fun y => do
    let p := (mkApp2 ψ x y).headBeta
    let (p', h) ← norm' p
    let ψ' ← mkLambdaFVars #[x, y] p'
    let isVar ← match p'.getAppFnArgs with
      | (``QF.app2, #[_, _, _, k, f, z, w]) => pure (z == x && w == y && !f.containsFVar x.fvarId! && !f.containsFVar y.fvarId! && (← isDefEq k (mkNatLit 0)))
      | _ => pure false
    let r ← if isVar then lem ``rep2_var #[a, b, p'.getArg! 4]
      else match (← read).low with
        | none => throwError "no predicative function without comprehension: {ψ'}"
        | some hS =>
          let some (lo, hM) := (← read).more | try lem ``rep2_built #[a, b, (← read).q, hS, ψ', ← built2 a b x y p'] catch e =>
            let some hI := (← read).ind | throw e
            unless (← whnfR a).isConstOf ``Ty.ind && (← whnfR b).isConstOf ``Ty.ind do throw e
            let A ← frm false 0 [a, b] [(x, a), (y, b)] p'
            mkExpectedTypeHint (mkAppN (mkConst ``rep2_ind) #[V, (← read).S, hI, A, reflT]) (mkAppN (mkConst ``Rep2) #[V, a, b, (← read).S, ψ'])
          try lem ``rep2_built #[a, b, (← read).q, hS, ψ', ← built2 a b x y p'] catch _ =>
            let A ← frm lo (max (← ordOf a) (← ordOf b)) [a, b] [(x, a), (y, b)] p'
            mkExpectedTypeHint (mkAppN (mkConst ``rep2_frm) #[V, (← read).S, a, b, extent lo, hM, A, reflT])
              (mkAppN (mkConst ``Rep2) #[V, a, b, (← read).S, ψ'])
    match h with
    | none => return r
    | some h => lem ``rep2_congr #[a, b, ψ, ψ', ← mkLambdaFVars #[x, y] h, r]
/-- `ident u v ⊃ (ψ u ⊃ ψ v)` (pos) or `ident u v ⊃ (ψ v ⊃ ψ u)`, by the form of ψ -/
partial def mono (a u v e : Expr) (pos : Bool) (x p : Expr) : M Expr := do
  let p ← qf p
  let at_ (q w : Expr) : Expr := q.replaceFVar x w
  let s := if pos then u else v
  let t := if pos then v else u
  if !p.containsFVar x.fvarId! then return ← lem ``mono_const #[e, p]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) =>
    return ← lem ``mono_neg #[e, at_ q s, at_ q t, ← mono a u v e (!pos) x q]
  | (``QF.or, #[_, q, r]) =>
    return ← lem ``mono_or #[e, at_ q s, at_ q t, at_ r s, at_ r t, ← mono a u v e pos x q, ← mono a u v e pos x r]
  | (``QF.all, #[_, τ, f]) =>
    return ← withLocalDeclD `z (mkApp (← read).V τ) fun z => do
      let b := beta1 f z
      let h ← mono a u v e pos x b
      lem ``mono_all #[τ, e, ← mkLambdaFVars #[z] (at_ b s), ← mkLambdaFVars #[z] (at_ b t), ← mkLambdaFVars #[z] h]
  | _ =>
    if p.isApp && p.getAppFn.isFVar && p.getAppNumArgs == 1 then
      let f := p.getAppFn
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some hf ← (do try let h ← mkAppOptM ``mono_fn #[(← read).V, (← read).S, none, none, none, f, d.toExpr]; return some h catch _ => return none) | continue
        let _ := hf
        let q := p.appArg!
        return ← lem ``mono_fn #[e, at_ q s, at_ q t, f, d.toExpr, ← mono a u v e pos x q, ← mono a u v e (!pos) x q]
    if p.isApp && p.getAppFn.isFVar && (← read).matrices.isSome then
      let g := p.getAppFn; let as := p.getAppArgs
      if !(as.back!.containsFVar g.fvarId!) then
        for d in ← getLCtx do
          let some h ← (do
            let ty ← instantiateMVars d.type
            if ty.isAppOf ``Written && ty.appArg! == g && as.size == 1 then return some d.toExpr
            if ty.isAppOf ``And && as.size == 2 && (ty.find? (· == g)).isSome && (ty.find? (·.isConstOf ``Written)).isSome then
              if as[1]! == x && !as[0]!.containsFVar x.fvarId! then return some (mkApp (← mkAppM ``And.left #[d.toExpr]) as[0]!)
              if as[0]! == x && !as[1]!.containsFVar x.fvarId! then return some (mkApp (← mkAppM ``And.right #[d.toExpr]) as[1]!)
            return none) | continue
          return ← lem (if pos then ``mono_written else ``mono_written') #[none, (← read).matrices.get!, ← mkLambdaFVars #[x] p, h, u, v]
    if pos then
      let ψ ← mkLambdaFVars #[x] p
      lem ``mono_rep #[a, ψ, ← rep1 a ψ, u, v]
    else
      let ψ ← mkLambdaFVars #[x] p
      lem ``mono_rep_neg #[a, ψ, ← rep1 a (← mkLambdaFVars #[x] (← mkQ ``QF.neg #[p])), u, v]
end

/-- a local lemma that quantifies over formulas with holes is used at its instances -/
def overLetters (t : Expr) : MetaM Bool :=
  forallTelescopeReducing t fun xs _ => do
    for x in xs do
      let d ← whnfR (← inferType x)
      if d.isArrow || d.isForall then
        if !(← isProp d) then return true
      if d.isAppOf ``QF then return true
    return false

/-- the name under which scripts/reducibility_map/Map.lean keeps a proof of c with comprehension for matrices, for
    letters of any order and at every type -/
def knownName (c : Name) : Name := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_L1"

/-- the same where formulas with apparent variables are granted: proved for individuals -/
def knownMoreName (c : Name) (lo : Bool) : Name := `RedMapThm ++ .mkSimple s!"spared_{c.getString!}_L3{if lo then "f" else ""}"
def knownMore (c : Name) (lo : Bool) (hM : Expr) (args : Array Expr) : M (Option Expr) := do
  let env ← getEnv
  for l in if lo then [true, false] else [false] do
    let n := knownMoreName c l
    unless env.contains n do continue
    let ci ← getConstInfo c
    let mut t := ci.type
    let mut keep := #[]
    let mut ok := true
    for a in args do
      let .forallE _ d b _ := t | return none
      if d.isConstOf ``Ty then
        unless (← whnfR a).isConstOf ``Ty.ind do ok := false
      else unless d.isAppOf ``PM.Reducibility do keep := keep.push a
      t := b.instantiate1 a
    -- the types V and S and the class are not among the arguments
    unless ok do continue
    let c ← read
    let hM := if lo && !l then mkAppN (mkConst ``Presupposes.individuals) #[c.V, c.S, extent true, hM] else hM
    return some (mkAppN (mkConst n) (#[(← read).V, (← read).S, hM] ++ keep.extract 2 keep.size))
  return none

/-- a proof of a conjunction or the like as its constructor applied, theorems being unfolded -/
partial def toCtor (s : Expr) (fuel : Nat) : MetaM Expr := do
  let s ← whnfCore s
  let .const c us := s.getAppFn | throwError "stuck: {s}"
  let env ← getEnv
  if env.isConstructor c then return s
  if fuel == 0 then throwError "stuck: {s}"
  if let some info ← getProjectionFnInfo? c then
    let args := s.getAppArgs
    if args.size ≤ info.numParams then throwError "stuck: {s}"
    let t ← toCtor args[info.numParams]! (fuel - 1)
    return ← toCtor (mkAppN t.getAppArgs[info.numParams + info.i]! (args.extract (info.numParams + 1) args.size)) (fuel - 1)
  let some ci := env.find? c | throwError "stuck: {s}"
  let some v := ci.value? (allowOpaque := true) | throwError "stuck: {s}"
  toCtor ((v.instantiateLevelParams ci.levelParams us).beta s.getAppArgs) (fuel - 1)

partial def elim (inst : FVarId) (e : Expr) : M Expr := do
  if !e.containsFVar inst then return e
  if let some r := (← get).memo.get? e then return r
  let r ← go e
  modify fun s => { s with memo := s.memo.insert e r }
  return r
where
  go (e : Expr) : M Expr := do
    checkSystem "spare"
    match e with
    | .mdata _ e => elim inst e
    | .lam n t b bi => withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← elim inst (b.instantiate1 x))
    | .letE n t v b _ =>
      if (← isProof v) && !(v.containsFVar inst && (← overLetters t)) then
        let v' ← elim inst v
        withLocalDeclD n t fun x => do
          let b' ← elim inst (b.instantiate1 x)
          return mkApp (← mkLambdaFVars #[x] b') v'
      else elim inst (b.instantiate1 v)
    | .proj .. =>
      let e' ← whnfCore e
      if e' == e then throwError "stuck projection {e}"
      elim inst e'
    | .app .. | .const .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      match f with
      | .const c _ =>
        if c == ``PM.q12_1 && args.size == 5 then return ← rep1 (← argOf c args `a) args.back!
        if c == ``PM.q12_11 && args.size == 6 then return ← rep2 (← argOf c args `a) (← argOf c args `b) args.back!
        if (c == ``PM.q20_13 && args.size == 6) || (c == ``PM.q21_13 && args.size == 7) then
          return ← eqOfFiff (c == ``PM.q20_13) args[args.size - 2]! args.back!
        if c == ``PM.qiffMp && args.size == 5 then
          let h := args.back!.headBeta
          if (h.isAppOf ``PM.q20_15 && h.getAppNumArgs == 6) || (h.isAppOf ``PM.q21_15 && h.getAppNumArgs == 7) then
            let as := h.getAppArgs
            return ← eqOfFiff (h.isAppOf ``PM.q20_15) as[as.size - 2]! as.back!
        if c == ``PM.q13_101 && args.size == 7 then
          let a ← argOf c args `a
          let ψ := args[4]!; let u := args[5]!; let v := args[6]!
          -- the proof by a predicative function first, then by the form of ψ
          let e0 ← mkAppOptM ``QF.ident #[(← read).V, a, u, v]
          try return ← lem ``mono_rep #[a, ψ, ← rep1 a ψ, u, v]
          catch _ =>
            let V := (← read).V
            return ← withLocalDeclD `x (mkApp V a) fun x => mono a u v e0 true x (beta1 ψ x)
        if (c == ``PM.q14_17 || c == ``PM.q14_171) && args.size == 6 && (← read).low.isSome then
          let V := (← read).V; let S := (← read).S
          let a ← argOf c args `α
          let φ := args[4]!; let b := args[5]!
          let h ← withLocalDeclD `ψ (mkApp V (mkApp (mkConst ``Ty.pred1) a)) fun ψ => do
            let v ← withLocalDeclD `z (mkApp V a) fun z => do mkLambdaFVars #[z] (← mkAppM ``QF.app1 #[ψ, z])
            mkLambdaFVars #[ψ] (← elim inst (mkAppN (mkConst ``PM.q14_15) #[V, S, a, .fvar inst, φ, v, b]))
          let s ← withLocalDeclD `x (mkApp V a) fun x => withLocalDeclD `y (mkApp V a) fun y => do
            mkLambdaFVars #[x, y] (← mkAppM ``qiffMp #[← elim inst (mkAppN (mkConst ``PM.q13_16) #[V, S, a, .fvar inst, x, y])])
          return ← lem (if c == ``PM.q14_17 then `PM.WithoutRed.s14_17 else `PM.WithoutRed.s14_171) #[a, (← read).q, (← read).low.get!, φ, b, h, s]
        let env ← getEnv
        -- a proposition already proved for letters of any order, at every type, is used as it is
        if let some hS := (← read).low then
          let known := knownName c
          if (← read).q.isConstOf ``Bool.false && env.contains known then
            return mkAppN (mkConst known) (#[(← read).V, (← read).S, hS] ++ (args.extract 2 args.size).filter (· != .fvar inst))
        if let some (lo, hM) := (← read).more then
          if let some r ← knownMore c lo hM args then return r
        match env.find? c with
        | some (.ctorInfo _) => return mkAppN f (← args.mapM (elim inst))
        | some (.recInfo _) =>
          let e' ← whnfCore e
          if e' == e then throwError "stuck recursor {c}"
          elim inst e'
        | some ci =>
          if ← isProjectionFn c then
            if let some e₁ ← unfoldDefinition? e then return ← elim inst (← whnfCore e₁)
            let some info ← getProjectionFnInfo? c | throwError "no value: {c}"
            if args.size ≤ info.numParams then throwError "no value: {c}"
            let s ← toCtor args[info.numParams]! 50
            return ← elim inst (mkAppN s.getAppArgs[info.numParams + info.i]! (args.extract (info.numParams + 1) args.size))
          let some val := ci.value? (allowOpaque := true) | throwError "no value: {c}"
          let val := val.instantiateLevelParams ci.levelParams f.constLevels!
          elim inst (val.beta args)
        | none => throwError "unknown {c}"
      | .lam n t b _ =>
        let a := args[0]!
        let rest := args.extract 1 args.size
        if (← isProof a) && !(a.containsFVar inst && (← overLetters t)) then
          let a' ← elim inst a
          let r ← withLocalDeclD n t fun x => do
            let b' ← elim inst (mkAppN (b.instantiate1 x) rest)
            return mkApp (← mkLambdaFVars #[x] b') a'
          return r
        else elim inst ((mkAppN (b.instantiate1 a) rest))
      | .fvar _ => return mkAppN f (← args.mapM (elim inst))
      | .proj .. =>
        let e' ← whnfCore e
        if e' == e then throwError "stuck {e}"
        elim inst e'
      | .mdata _ f => elim inst (mkAppN f args)
      | .letE .. => elim inst (← whnfCore (mkAppN f args))
      | _ => throwError "head {f}"
    | _ => throwError "unexpected {e}"
  /-- `ψx ≡ₓ χx . ⊃ . ẑ(ψz) = ẑ(χz)`, from a predicative function of either -/
  eqOfFiff (one : Bool) (ψ χ : Expr) : M Expr := do
    let dom ← whnfR (← inferType ψ)
    let a := dom.bindingDomain!.appArg!
    let rep (θ : Expr) : M Expr := if one then rep1 a θ else rep2 a dom.bindingBody!.bindingDomain!.appArg! θ
    try return ← lem (if one then ``clsEq_of_left else ``relEq_of_left) ((if one then #[some a] else #[none, none]) ++ #[some ψ, some χ, some (← rep ψ)])
    catch _ => return ← lem (if one then ``clsEq_of_right else ``relEq_of_right) ((if one then #[some a] else #[none, none]) ++ #[some ψ, some χ, some (← rep χ)])
  argOf (c : Name) (args : Array Expr) (n : Name) : M Expr := do
    let ci ← getConstInfo c
    let rec find (t : Expr) (i : Nat) : MetaM Expr :=
      match t with
      | .forallE m _ b _ => if m.eraseMacroScopes == n then return args[i]! else find b (i+1)
      | _ => throwError "argOf"
    find ci.type 0

/-- how the letters of a proposition are read: any function; a variable for a predicative function; a variable for a
    function of the next order; any formula written with predicative function variables (`Written true`) -/
inductive Letters | any | pred | second | built deriving BEq

/-- the type of a relation of an individual to a class, of a class to an individual, or of a class to a class: the macro for the one that a
    predicative function gives (PM/MixedRelations.lean, PM/Star37.lean), and the types of the individuals -/
def mixed? (d : Expr) (vArg : Expr → Option Expr) : Option (Name × Expr × Expr) := do
  let cls? (t : Expr) : Option Expr := if t.isArrow && t.bindingBody!.isAppOf ``QF then vArg t.bindingDomain! else none
  guard d.isArrow
  let r := d.bindingBody!
  guard (r.isArrow && r.bindingBody!.isAppOf ``QF)
  match vArg d.bindingDomain!, cls? d.bindingDomain!, vArg r.bindingDomain!, cls? r.bindingDomain! with
  | some a, _, _, some c => return (`PM.QF.relICApp, a, c)
  | _, some a, some c, _ => return (`PM.QF.relCIApp, a, c)
  | _, some a, _, some c => return (`PM.QF.relCCApp, a, c)
  | _, _, _, _ => none
partial def withLetters {α} [Inhabited α] (V : Expr) (m : Letters) (indOnly : Bool) (ty : Expr) (skipInst : Expr → MetaM Expr)
    (k : Array Expr → Array Expr → MetaM α) : MetaM α := go ty #[] #[]
where
  go (ty : Expr) (xs vals : Array Expr) : MetaM α := do
    match ty with
    | .forallE n d b bi =>
      if d.isAppOf ``PM.Reducibility then
        let i ← skipInst d
        return ← go (b.instantiate1 i) xs (vals.push i)
      if d.isConstOf ``Ty && indOnly then
        return ← go (b.instantiate1 (mkConst ``Ty.ind)) xs (vals.push (mkConst ``Ty.ind))
      let vArg (t : Expr) : Option Expr := if t.isApp && t.appFn! == V then some t.appArg! else none
      if m == .pred || m == .second then
        let k := mkNatLit (if m == .pred then 0 else 1)
        let fn1 (a : Expr) := if m == .pred then mkApp (mkConst ``Ty.pred1) a else mkApp2 (mkConst ``Ty.fn1) a k
        let fn2 (a b : Expr) := if m == .pred then mkApp2 (mkConst ``Ty.pred2) a b else mkApp3 (mkConst ``Ty.fn2) a b k
        if d.isArrow then
          let r := d.bindingBody!
          if let some a := vArg d.bindingDomain! then
            if r.isAppOf ``QF then
              return ← withLocalDeclD n (mkApp V (fn1 a)) fun φ => do
                let v ← withLocalDeclD `x (mkApp V a) fun x => do mkLambdaFVars #[x] (← mkAppOptM ``QF.app1 #[V, a, k, φ, x])
                go (b.instantiate1 v) (xs.push φ) (vals.push v)
            if r.isArrow then if let some c := vArg r.bindingDomain! then if r.bindingBody!.isAppOf ``QF then
              return ← withLocalDeclD n (mkApp V (fn2 a c)) fun φ => do
                let v ← withLocalDeclD `x (mkApp V a) fun x => withLocalDeclD `y (mkApp V c) fun y => do
                  mkLambdaFVars #[x, y] (← mkAppOptM ``QF.app2 #[V, a, c, k, φ, x, y])
                go (b.instantiate1 v) (xs.push φ) (vals.push v)
          if m == .pred then
            -- a relation between a class and an individual, or between classes
            if let some (n1, a, c) := mixed? d vArg then
              return ← withLocalDeclD n (mkApp V (fn2 (if n1 == `PM.QF.relICApp then a else mkApp (mkConst ``Ty.pred1) a)
                  (if n1 == `PM.QF.relCIApp then c else mkApp (mkConst ``Ty.pred1) c))) fun φ => do
                let v := mkApp4 (mkConst n1) V a c φ
                go (b.instantiate1 v) (xs.push φ) (vals.push v)
          let dd := d.bindingDomain!
          if dd.isArrow && r.isAppOf ``QF then if let some a := vArg dd.bindingDomain! then
            if dd.bindingBody!.isAppOf ``QF then
              return ← withLocalDeclD n (mkApp V (fn1 (mkApp (mkConst ``Ty.pred1) a))) fun F => do
                let v ← withLocalDeclD `α dd fun α => do
                  let c ← withLocalDeclD `φ (mkApp V (mkApp (mkConst ``Ty.pred1) a)) fun φ => do mkLambdaFVars #[φ] (← mkAppOptM ``QF.app1 #[V, mkApp (mkConst ``Ty.pred1) a, k, F, φ])
                  mkLambdaFVars #[α] (← mkAppOptM ``QF.cls #[V, a, α, c])
                go (b.instantiate1 v) (xs.push F) (vals.push v)
            if dd.bindingBody!.isArrow then if let some c := vArg dd.bindingBody!.bindingDomain! then
              let p2 := mkApp2 (mkConst ``Ty.pred2) a c
              return ← withLocalDeclD n (mkApp V (fn1 p2)) fun F => do
                let v ← withLocalDeclD `R dd fun α => do
                  let c' ← withLocalDeclD `φ (mkApp V p2) fun φ => do mkLambdaFVars #[φ] (← mkAppOptM ``QF.app1 #[V, p2, k, F, φ])
                  mkLambdaFVars #[α] (← mkAppOptM ``QF.rel #[V, a, c, α, c'])
                go (b.instantiate1 v) (xs.push F) (vals.push v)
      if m == .built && d.isArrow then
        let r := d.bindingBody!
        let written (ψ : Expr) : MetaM Expr := mkAppOptM ``Written #[V, mkConst ``Bool.true, none, ψ]
        if (vArg d.bindingDomain!).isSome && r.isAppOf ``QF then
          return ← withLocalDecl n bi d fun x => do
            withLocalDeclD (n.appendAfter "_written") (← written x) fun h => go (b.instantiate1 x) (xs ++ #[x, h]) (vals.push x)
        if (vArg d.bindingDomain!).isSome && r.isArrow then if (vArg r.bindingDomain!).isSome && r.bindingBody!.isAppOf ``QF then
          return ← withLocalDecl n bi d fun x => do
            let t1 ← withLocalDeclD `z d.bindingDomain! fun z => do mkForallFVars #[z] (← written (mkApp x z))
            let t2 ← withLocalDeclD `z r.bindingDomain! fun z => do
              mkForallFVars #[z] (← written (← withLocalDeclD `y d.bindingDomain! fun y => mkLambdaFVars #[y] (mkApp2 x y z)))
            withLocalDeclD (n.appendAfter "_written") (mkApp2 (mkConst ``And) t1 t2) fun h => go (b.instantiate1 x) (xs ++ #[x, h]) (vals.push x)
      withLocalDecl n bi d fun x => go (b.instantiate1 x) (xs.push x) (vals.push x)
    | _ => k xs vals

/-- the condition on S: comprehension for all matrices (`strong`), for these formulas with apparent variables (`more`), or for
    `Built q` -/
def condOf (V S : Expr) (strong : Bool) (q : Expr) (more : Option Bool) : Expr :=
  if strong then mkApp2 (mkConst ``Matrices) V S else match more with
    | some lo => mkApp3 (mkConst ``Presupposes) V (extent lo) S
    | none => mkApp3 (mkConst ``Low) V q S
/-- the statement without its reducibility class, and its proof if one is found; as closed terms over V, S (and `Low S`) -/
def spare (c : Name) (m : Letters) (low : Option Bool) (indOnly : Bool) (more : Option Bool := none) (ind : Bool := false) : MetaM (Expr × Expr) := do
  let ci ← getConstInfo c
  withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
  withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S =>
  let q := toExpr (low.getD false)
  let strong := m == .built
  withLocalDeclD `hS (if ind then mkApp2 (mkConst ``ForIndividuals) V S else condOf V S strong q more) fun hS =>
  withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
    let ty ← instantiateForall ci.type #[V, S]
    withLetters V m indOnly ty (fun _ => return inst) fun xs vals => do
      let e := mkAppN (mkConst c) (#[V, S] ++ vals)
      let stmt ← inferType e
      let hl ← if ind then mkAppM ``ForIndividuals.low #[hS] else if strong then mkAppM ``Matrices.low #[hS] else
        if more.isSome then mkAppM ``Presupposes.low #[hS] else pure hS
      let ctx : Ctx := { V, S, q, low := if low.isSome then some hl else none, matrices := if strong then some hS else none, more := more.map (·, hS) }
      let ctx := if ind then { ctx with ind := some hS } else ctx
      let (r, _) ← ((elim inst.fvarId! e).run ctx).run {}
      let outer := if low.isSome then #[V, S, hS] ++ xs else #[V, S] ++ xs
      return (← mkForallFVars outer stmt.headBeta, ← mkLambdaFVars outer r)

/-- under e, "no predicative function has the values of the letter ψ": p with each `x ∈ ẑ(ψz)` replaced by
    `x ∈ ẑ(∼(p ∨ ∼p))`, and a proof of the equivalence under e -/
partial def rwN (one : Bool) (ψ e hS q : Expr) (p : Expr) (any : Bool := false) : M (Expr × Expr) := do
  let p ← qf p
  if !p.containsFVar ψ.fvarId! then return (p, ← lem ``imp_refl' #[e, p])
  let V := (← read).V
  if let some (one', _, ψ', G) ← clsForm? p then
    if one' == one && ψ'.eta == ψ then
      let r ← withLocalDeclD `φ G.bindingDomain! fun φ => do
        let g ← qf (beta1 G φ)
        let fm := mkApp (mkConst ``Fm) V
        if one && g.isAppOf ``QF.app1 && g.getArg! 3 == φ then
          let a := g.getArg! 1
          let L := Expr.lam `x (mkApp V a) fm .default
          return some (← mkAppOptM ``QF.cls #[some V, some a, some L, some (← mkLambdaFVars #[φ] g)], ← lem ``nonrep1 #[none, q, hS, ψ, g.getArg! 4])
        if !one && g.isAppOf ``QF.app2 && g.getArg! 4 == φ then
          let a := g.getArg! 1; let b := g.getArg! 2
          let L := Expr.lam `x (mkApp V a) (.lam `y (mkApp V b) fm .default) .default
          return some (← mkAppOptM ``QF.rel #[some V, some a, some b, some L, some (← mkLambdaFVars #[φ] g)], ← lem ``nonrep2 #[none, none, q, hS, ψ, g.getArg! 5, g.getArg! 6])
        return none
      if let some r := r then return r
      if any then return (← mkQ ``QF.neg #[← Tm], ← lem (if one then ``PM.WithoutRed.nonrepAny1 else ``PM.WithoutRed.nonrepAny2) (if one then #[none, ψ, G] else #[none, none, ψ, G]))
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q']) =>
    let (r, h) ← rwN one ψ e hS q q' any
    return (← mkQ ``QF.neg #[r], ← lem ``impIff_neg #[e, q', r, h])
  | (``QF.or, #[_, q', r']) =>
    let (a, h1) ← rwN one ψ e hS q q' any
    let (b, h2) ← rwN one ψ e hS q r' any
    return (← mkQ ``QF.or #[a, b], ← lem ``impIff_or #[e, q', a, r', b, h1, h2])
  | (``QF.all, #[_, τ, f]) =>
    withLocalDeclD `z (mkApp V τ) fun z => do
      let b := beta1 f z
      let (b', h) ← rwN one ψ e hS q b any
      let f' ← mkLambdaFVars #[z] b'
      return (← mkQ ``QF.all #[τ, f'], ← lem ``impIff_all #[τ, e, ← mkLambdaFVars #[z] b, f', ← mkLambdaFVars #[z] h])
  | _ => if any then return (p, ← lem ``imp_refl' #[e, p]) else throwError "the letter {ψ} occurs outside a class or relation: {p}"

/-- what is known under a hypothesis e: no predicative function has the values of ψ (`none`, a proof of `e ⊃ None1 ψ` or
    `e ⊃ None2 ψ`), and perhaps that ψ holds of a and not of b (`Bad1`, `Bad2`) -/
structure Facts where
  one : Bool
  ψ : Expr
  e : Expr
  none : Expr
  pts : Option (Expr × Expr)
/-- the implicit types of the lemmas about ψ, left to unification -/
def Facts.tys (F : Facts) : Array (Option Expr) := if F.one then #[Option.none] else #[Option.none, Option.none]
mutual
/-- `e ⊃ p` -/
partial def yes (F : Facts) (p : Expr) (fuel : Nat) : M Expr := do
  let p ← qf p
  if isT p then return ← lem ``yes_T #[F.e, p, ← lem ``T_thm #[]]
  if let some (a, b) := F.pts then
    if p.getAppFn == F.ψ && p.getAppArgs.all (· == a) then return ← lem (if F.one then ``bad1_a else ``bad2_a) #[F.ψ, a, b]
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => no F q fuel
  | (``QF.or, #[_, q, r]) =>
    try return ← lem ``yes_left #[F.e, q, r, ← yes F q fuel] catch _ =>
      return ← lem ``yes_right #[F.e, q, r, ← yes F r fuel]
  | (``QF.all, #[_, τ, f]) =>
    withLocalDeclD `z (mkApp (← read).V τ) fun z => do
      let q := beta1 f z
      lem ``yes_all #[F.e, τ, ← mkLambdaFVars #[z] q, ← mkLambdaFVars #[z] (← yes F q fuel)]
  | _ => throwError "open: {p}"
/-- `e ⊃ ∼p` -/
partial def no (F : Facts) (p : Expr) (fuel : Nat) : M Expr := do
  let p ← qf p
  if isF p then return ← lem ``yes_T #[F.e, ← mkQ ``QF.neg #[p], ← lem ``no_neg' #[]]
  if let some (a, b) := F.pts then
    if p.getAppFn == F.ψ && p.getAppArgs.all (· == b) then return ← lem (if F.one then ``bad1_b else ``bad2_b) #[F.ψ, a, b]
  if let some (one', _, ψ') ← repForm? p then
    if one' == F.one && ψ'.eta == F.ψ then return ← lem (if F.one then ``none1_rep else ``none2_rep) (F.tys ++ #[some F.ψ, some F.e, some F.none])
  let V := (← read).V
  if p.isAppOf ``QF.all then
    -- h, if it is a proof of `e ⊃ ∼p`
    let fits (h : Expr) : M Bool := do
      let q ← qf (← inferType h).appArg!.appArg!
      withReducible (isDefEq q.appArg! p)
    if let some hS := (← read).low then
      for l in if F.one then [``none1_all, ``none1_none, ``none1_some] else [``none2_all, ``none2_none, ``none2_some] do
        let h ← mkAppOptM l (#[some V, some (← read).S] ++ F.tys ++ #[none, some hS, some F.ψ, some F.e, some F.none])
        if ← fits h then return h
    if p.containsFVar F.ψ.fvarId! then
      -- a predicative function met on the way has not the values of ψ
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        unless t.isApp && t.appFn! == V do continue
        let isP ← if F.one then Option.isSome <$> isPred1 t.appArg! else Option.isSome <$> isPred2 t.appArg!
        unless isP do continue
        let h? ← try pure (some (← lem (if F.one then ``none1_at else ``none2_at) (F.tys ++ #[some F.ψ, some F.e, some F.none, some d.toExpr]))) catch _ => pure none
        if let some h := h? then if ← fits h then return h
  match p.getAppFnArgs with
  | (``QF.neg, #[_, q]) => return ← lem ``no_neg #[F.e, q, ← yes F q fuel]
  | (``QF.or, #[_, q, r]) => return ← lem ``no_or #[F.e, q, r, ← no F q fuel, ← no F r fuel]
  | (``QF.all, #[_, τ, f]) =>
    if fuel == 0 then throwError "open: {p}"
    -- the individuals, and the variables bound on the way
    for d in (← getLCtx).decls.toList.filterMap id |>.reverse do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless t.isApp && t.appFn! == V do continue
      unless ← isDefEq t.appArg! τ do continue
      try
        let q := beta1 f d.toExpr
        let (q', h) ← norm q
        let k ← no F q' (fuel - 1)
        return ← lem ``no_all #[F.e, τ, f, d.toExpr, ← match h with | none => pure k | some h => lem ``no_iff #[F.e, q, q', h, k]]
      catch _ => pure ()
    throwError "open: {p}"
  | _ => throwError "open: {p}"
end

/-- the proposition at args, letters from the i-th on being of any order -/
partial def byCases (inst : FVarId) (c : Expr) (args : Array Expr) (todo : List Nat) : M Expr := do
  match todo with
  | [] => elim inst (mkAppN c args)
  | i :: todo => do
    let some hS := (← read).low | throwError "no comprehension"
    let V := (← read).V
    let ψ := args[i]!
    let goal ← inferType (mkAppN c args)
    let F := goal.headBeta.appArg!
    let dom ← whnfR (← inferType ψ)
    let one := !(dom.bindingBody!.isForall)
    let a := dom.bindingDomain!.appArg!
    let τ := if one then mkApp (mkConst ``Ty.pred1) a else mkApp2 (mkConst ``Ty.pred2) a dom.bindingBody!.bindingDomain!.appArg!
    let b := if one then a else dom.bindingBody!.bindingDomain!.appArg!
    let mkE (α : Expr) : MetaM (Expr × Expr) := do
      if one then
        let v ← withLocalDeclD `x (mkApp V a) fun x => do mkLambdaFVars #[x] (← mkAppM ``QF.app1 #[α, x])
        return (v, ← mkAppOptM ``QF.fiff #[V, a, v, ψ])
      else
        let v ← withLocalDeclD `x (mkApp V a) fun x => withLocalDeclD `y (mkApp V b) fun y => do mkLambdaFVars #[x, y] (← mkAppM ``QF.app2 #[α, x, y])
        return (v, ← mkAppOptM ``QF.fiff2 #[V, a, b, v, ψ])
    withLocalDeclD `α (mkApp V τ) fun α => do
      let (v, e) ← mkE α
      let args1 := args.set! i v
      let h ← byCases inst c args1 todo
      let F1 := (← inferType (mkAppN c args1)).headBeta.appArg!
      let (_, hx) ← ext one α ψ e F1
      let A ← mkLambdaFVars #[α] e
      let h1 ← lem ``of_impIff #[e, F1, F, hx, h]
      let h1 ← mkLambdaFVars #[α] h1
      let n ← mkQ ``QF.neg #[← mkAppOptM ``QF.ex #[V, τ, A]]
      let L := if one then .lam `x (mkApp V a) (mkApp (mkConst ``Fm) V) .default
        else .lam `x (mkApp V a) (.lam `y (mkApp V b) (mkApp (mkConst ``Fm) V) .default) .default
      let args2 := args.set! i L
      let h2 ← try
          let (_, hy) ← rwN one ψ n hS (← read).q F
          let h' ← byCases inst c args2 todo
          let F2 := (← inferType (mkAppN c args2)).headBeta.appArg!
          lem ``of_impIff' #[n, F, F2, hy, h']
        catch ex =>
          let (F', hy) ← rwN one ψ n hS (← read).q F true
          let (F'', hz) ← norm F'
          if isT F'' then
            let h' ← match hz with
              | none => lem ``T_thm #[]
              | some hz => lem ``PM.WithoutRed.of_iff_T #[F', hz]
            lem ``of_impIff' #[n, F, F', hy, h']
          else
            let k ← try yes ⟨one, ψ, n, ← mkAppOptM ``QL.t2_08 #[V, (← read).S, n], none⟩ F'' 1
              catch _ => throwError "{ex.toMessageData} / left: {F''}"
            let hz ← match hz with | some h => pure h | none => lem ``iff_refl' #[F']
            lem ``yes_of #[n, F, F', F'', hy, hz, k]
      lem ``by_rep #[τ, A, F, h1, h2]

def spareCases (c : Name) (low : Bool) (indOnly : Bool) (more : Option Bool := none) : MetaM (Expr × Expr) := do
  let ci ← getConstInfo c
  withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
  withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => do
  let q := toExpr low
  withLocalDeclD `hS (condOf V S false q more) fun hS =>
  withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
    let ty ← instantiateForall ci.type #[V, S]
    withLetters V .any indOnly ty (fun _ => return inst) fun xs vals => do
      let args := #[V, S] ++ vals
      let mut todo := []
      for i in [2:args.size] do
        let t ← whnfR (← inferType args[i]!)
        if t.isArrow && t.bindingDomain!.isApp && t.bindingDomain!.appFn! == V then
          let r := t.bindingBody!
          -- a letter of an individual (or of any argument but a predicative function read as a context)
          let ctx := !(← isPred1 t.bindingDomain!.appArg!).isNone || !(← isPred2 t.bindingDomain!.appArg!).isNone
          if !ctx && (r.isAppOf ``QF || (r.isArrow && r.bindingBody!.isAppOf ``QF)) then todo := todo ++ [i]
      if todo.isEmpty then throwError "no letters"
      if todo.length > 4 then throwError "too many letters for a search by cases"
      let e := mkAppN (mkConst c) args
      let stmt ← inferType e
      let (r, _) ← ((byCases inst.fvarId! (mkConst c) args todo).run
        ({ V, S, low := some (← if more.isSome then mkAppM ``Presupposes.low #[hS] else pure hS), q, more := more.map (·, hS) } : Ctx)).run {}
      let outer := #[V, S, hS] ++ xs
      return (← mkForallFVars outer stmt.headBeta, ← mkLambdaFVars outer r)

/-- the proposition is equivalent to ✱12·1 or ✱12·11 at its one letter -/
def equivOf (c : Name) (low indOnly : Bool) : MetaM (Expr × Expr) := do
  let ci ← getConstInfo c
  withLocalDecl `V .implicit (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V =>
  withLocalDecl `S .implicit (mkApp (mkConst ``Sys) V) fun S => do
  let q := toExpr low
  withLocalDeclD `hS (mkApp3 (mkConst ``Low) V q S) fun hS =>
  withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
    let ty ← instantiateForall ci.type #[V, S]
    withLetters V .any indOnly ty (fun _ => return inst) fun xs vals => do
      let c' := mkConst c
      let args := #[V, S] ++ vals
      let mut todo := []
      for i in [2:args.size] do
        let t ← whnfR (← inferType args[i]!)
        if t.isArrow && t.bindingDomain!.isApp && t.bindingDomain!.appFn! == V then todo := todo ++ [i]
      let [i] := todo | throwError "not one letter"
      let ψ := args[i]!
      let dom ← whnfR (← inferType ψ)
      let one := !(dom.bindingBody!.isForall)
      let a := dom.bindingDomain!.appArg!
      let b := if one then a else dom.bindingBody!.bindingDomain!.appArg!
      let τ := if one then mkApp (mkConst ``Ty.pred1) a else mkApp2 (mkConst ``Ty.pred2) a b
      let F := (← inferType (mkAppN c' args)).headBeta.appArg!
      let act : M Expr := do
        let mkE (α : Expr) : MetaM (Expr × Expr) := do
          if one then
            let v ← withLocalDeclD `x (mkApp V a) fun x => do mkLambdaFVars #[x] (← mkAppM ``QF.app1 #[α, x])
            return (v, ← mkAppOptM ``QF.fiff #[V, a, v, ψ])
          else
            let v ← withLocalDeclD `x (mkApp V a) fun x => withLocalDeclD `y (mkApp V b) fun y => do
              mkLambdaFVars #[x, y] (← mkAppM ``QF.app2 #[α, x, y])
            return (v, ← mkAppOptM ``QF.fiff2 #[V, a, b, v, ψ])
        withLocalDeclD `α (mkApp V τ) fun α => do
          let (v, e) ← mkE α
          let args1 := args.set! i v
          let h ← elim inst.fvarId! (mkAppN c' args1)
          let F1 := (← inferType (mkAppN c' args1)).headBeta.appArg!
          let (_, hx) ← ext one α ψ e F1
          let h1 ← mkLambdaFVars #[α] (← lem ``of_impIff #[e, F1, F, hx, h])
          let A ← mkLambdaFVars #[α] e
          let n ← mkQ ``QF.neg #[← mkAppOptM ``QF.ex #[V, τ, A]]
          let (F', hy) ← rwN one ψ n hS q F true
          let (F'', hz) ← norm F'
          unless isF F'' do throwError "not refuted: {F''}"
          let h3 ← match hz with | some h => pure h | none => lem ``iff_refl' #[F']
          if one then lem ``equiv_rep1 #[a, ψ, F, F', h1, hy, h3] else lem ``equiv_rep2 #[a, b, ψ, F, F', h1, hy, h3]
      let (r, _) ← (act.run ({ V, S, low := some hS, q } : Ctx)).run {}
      let stmt := (← instantiateMVars (← inferType r)).headBeta
      let outer := #[V, S, hS] ++ xs
      return (← mkForallFVars outer stmt, ← mkLambdaFVars outer r)

/-! ## A written formula at which a proposition fails

  `writtenAt` puts `x = a`, or a true or a false matrix, for each letter, and looks for a derivation of the proposition's
  negation from `Bad1` or `Bad2` of that formula, which hold in the structure of PM/WithoutRed/Periodic.lean. -/
/-- the values tried for a letter, with a name for each; ψ, called W, is the letter that the formula will replace -/
def choices (V ψ a b : Expr) (one : Bool) (t : Expr) : MetaM (List (String × Expr)) := do
  let ind := mkApp V (mkConst ``Ty.ind)
  let T := mkApp (mkConst ``PM.WithoutRed.T) V
  let F := mkApp (mkConst ``PM.WithoutRed.Fm) V
  if t == ind then return [("a", a), ("b", b)]
  if t.isAppOf ``QF then return [("T", T), ("F", F)]
  unless t.isArrow do throwError "a letter not treated: {t}"
  let d := t.bindingDomain!; let r := t.bindingBody!
  if d == ind && r.isAppOf ``QF then
    return (if one then [("W", ψ)] else []) ++ [("T", .lam `x d T .default), ("F", .lam `x d F .default),
      ("x = a", ← withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (← mkAppM ``QF.ident #[x, a]))]
  if d == ind && r.isArrow && r.bindingDomain! == ind && r.bindingBody!.isAppOf ``QF then
    return (if one then [] else [("W", ψ)]) ++
      [("T", .lam `x d (.lam `y ind T .default) .default), ("F", .lam `x d (.lam `y ind F .default) .default)]
  -- a function of a class or of a relation, or of the function that defines it: membership of a, or not
  let at_ (φ : Expr) : MetaM Expr := do
    let τ ← whnfR (← inferType φ).appArg!
    if τ.isAppOf ``Ty.fn1 then mkAppM ``QF.app1 #[φ, a] else mkAppM ``QF.app2 #[φ, a, a]
  if d.isApp && d.appFn! == V && r.isAppOf ``QF then
    withLocalDeclD `φ d fun φ => do
      let m ← at_ φ
      return [("a ∈", ← mkLambdaFVars #[φ] m), ("a ∼∈", ← mkLambdaFVars #[φ] (← mkAppM ``QF.neg #[m])), ("T", ← mkLambdaFVars #[φ] T),
        ("F", ← mkLambdaFVars #[φ] F)]
  else if d.isArrow && r.isAppOf ``QF then
    withLocalDeclD `α d fun α => do
      let two := d.bindingBody!.isArrow
      let i := mkConst ``Ty.ind
      let τ := if two then mkApp2 (mkConst ``Ty.pred2) i i else mkApp (mkConst ``Ty.pred1) i
      let ctx ← withLocalDeclD `φ (mkApp V τ) fun φ => do mkLambdaFVars #[φ] (← at_ φ)
      let m ← if two then mkAppOptM ``QF.rel #[V, i, i, α, ctx] else mkAppOptM ``QF.cls #[V, i, α, ctx]
      return [("a ∈", ← mkLambdaFVars #[α] m), ("a ∼∈", ← mkLambdaFVars #[α] (← mkAppM ``QF.neg #[m])), ("T", ← mkLambdaFVars #[α] T),
        ("F", ← mkLambdaFVars #[α] F)]
  else throwError "a letter not treated: {t}"

/-- The proposition fails where ψ, of which `Bad1` or `Bad2` is true, and matrices stand for its letters: what stands for
    them; whether ψ is a function of one individual; `fun V S hS ψ a b => (Bad ψ a b ⊃ ∼p)`; and `fun V ψ a b => p`. -/
partial def contradict (c : Name) (tries : Nat) : MetaM (String × Bool × Expr × Expr) := do
  let ci ← getConstInfo c
  let ind := mkConst ``Ty.ind
  let famTy := mkForall `x .default (mkConst ``Ty) (mkSort 1)
  let two := (ci.type.find? (·.isConstOf ``QF.rel)).isSome || (ci.type.find? (·.isConstOf ``QF.fiff2)).isSome
  let left ← IO.mkRef tries
  for one in if two then [false, true] else [true, false] do
    let found ← withLocalDecl `V .default famTy fun V => withLocalDecl `S .default (mkApp (mkConst ``Sys) V) fun S => do
      let vi := mkApp V ind
      let ψTy ← if one then mkArrow vi (← mkAppM ``QF #[V]) else do mkArrow vi (← mkArrow vi (← mkAppM ``QF #[V]))
      withLocalDeclD `hS (mkApp3 (mkConst ``Low) V (toExpr false) S) fun hS =>
      withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst =>
      withLocalDeclD `ψ ψTy fun ψ => withLocalDeclD `a vi fun a => withLocalDeclD `b vi fun b => do
        let e := mkAppN (mkConst (if one then ``Bad1 else ``Bad2)) #[V, ψ, a, b]
        let n ← if one then do
            mkQ' V ``QF.neg #[← mkEx V (mkApp (mkConst ``Ty.pred1) ind) fun φ => do
              mkAppOptM ``QF.fiff #[V, ind, ← withLocalDeclD `x vi fun x => do mkLambdaFVars #[x] (← mkAppM ``QF.app1 #[φ, x]), ψ]]
          else do
            mkQ' V ``QF.neg #[← mkEx V (mkApp2 (mkConst ``Ty.pred2) ind ind) fun φ => do
              mkAppOptM ``QF.fiff2 #[V, ind, ind, ← withLocalDeclD `x vi fun x => withLocalDeclD `y vi fun y => do
                mkLambdaFVars #[x, y] (← mkAppM ``QF.app2 #[φ, x, y]), ψ]]
        let rec go (ty : Expr) (names : List String) : MetaM (Option (List String × Expr × Expr)) := do
          match ty with
          | .forallE _ d body _ =>
            if d.isAppOf ``PM.Reducibility then return ← go (body.instantiate1 inst) names
            if d.isConstOf ``Ty then return ← go (body.instantiate1 ind) names
            for (nm, v) in ← choices V ψ a b one d do
              if let some r ← go (body.instantiate1 v) (nm :: names) then return some r
            return none
          | _ =>
            if !names.contains "W" || (← left.get) == 0 then return none
            left.modify (· - 1)
            let F := (← instantiateMVars ty).headBeta.appArg!
            let act : M Expr := do
              let hn ← lem (if one then ``bad1_n else ``bad2_n) #[ψ, a, b]
              let (F', h1) ← rwN one ψ n hS (toExpr false) F true
              let (F'', h2) ← norm F'
              let h2 ← match h2 with | some h => pure h | none => lem ``iff_refl' #[F']
              lem ``no_of #[n, e, F, F', F'', hn, h1, h2, ← no ⟨one, ψ, e, hn, some (a, b)⟩ F'' 2]
            try
              let (r, _) ← (act.run ({ V, S, low := some hS, q := toExpr false } : Ctx)).run {}
              return some (names.reverse, ← mkLambdaFVars #[V, S, hS, ψ, a, b] r, ← mkLambdaFVars #[V, ψ, a, b] F)
            catch _ => return none
        go (← instantiateForall ci.type #[V, S]) []
    let some (names, H, P) := found | continue
    return (", ".intercalate names, one, H, P)
  throwError "no written formula found"
where
  mkQ' (V : Expr) (n : Name) (args : Array Expr) : MetaM Expr := return mkAppN (mkConst n) (#[V] ++ args)
  mkEx (V τ : Expr) (f : Expr → MetaM Expr) : MetaM Expr := do
    withLocalDeclD `φ (mkApp V τ) fun φ => do mkAppOptM ``QF.ex #[V, τ, ← mkLambdaFVars #[φ] (← f φ)]

/-- `∀ Sf, (∀ V, cond V (Sf V)) → ¬ ∀ V xs, QThm (Sf V) p`, where `letters V k` binds xs and gives p, and its proof from
    `no Sf hS h` for a proof h of the universal statement -/
def fails (cond : Expr → Expr → Expr) (letters : Expr → (Array Expr → Expr → MetaM Expr) → MetaM Expr) (no : Expr → Expr → Expr → MetaM Expr) :
    MetaM (Expr × Expr) := do
  let famTy := mkForall `x .default (mkConst ``Ty) (mkSort 1)
  let sfTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (mkApp (mkConst ``Sys) V)
  withLocalDeclD `Sf sfTy fun Sf => do
    let hTy ← withLocalDecl `V .default famTy fun V => mkForallFVars #[V] (cond V (mkApp Sf V))
    withLocalDeclD `hS hTy fun hS => do
      let all ← withLocalDecl `V .default famTy fun V => letters V fun xs p =>
        mkForallFVars (#[V] ++ xs) (mkApp3 (mkConst ``QThm) V (mkApp Sf V) p)
      withLocalDeclD `h all fun h => do
        return (← mkForallFVars #[Sf, hS] (mkApp (mkConst ``Not) all), ← mkLambdaFVars #[Sf, hS, h] (← no Sf hS h))
/-- a function of one individual, or of two with the second idle -/
def idle (V : Expr) (one : Bool) (W : Expr) : MetaM Expr := do
  if one then return W
  let vi := mkApp V (mkConst ``Ty.ind)
  withLocalDeclD `x vi fun x => withLocalDeclD `y vi fun y => mkLambdaFVars #[x, y] (mkApp W x).headBeta
/-- the variables a, b that p has, bound -/
def bindUsed (vi : Expr) (k : Expr → Expr → MetaM (Array Expr × Expr)) (r : Array Expr → Expr → MetaM Expr) : MetaM Expr :=
  withLocalDeclD `a vi fun a => withLocalDeclD `b vi fun b => do
    let (xs, p) ← k a b
    r (xs ++ [a, b].filter fun v => p.containsFVar v.fvarId!) p
/-- P is `fun … a b => p`, a being its i-th variable: the values u, v for those of a and b that p has -/
def valuesUsed (P : Expr) (i : Nat) (u v : Expr) : MetaM (Array Expr) :=
  lambdaTelescope P fun ys p => do
    let has (y : Expr) : Bool := p.containsFVar y.fvarId!
    return (if has ys[i]! then #[u] else #[]) ++ (if has ys[i + 1]! then #[v] else #[])
/-- the statement that the proposition fails at `x = a`, for `FirstOrderOnly` on either reading, and its proof -/
def writtenAt (c : Name) (tries : Nat) : MetaM (String × Expr × Expr) := do
  let (names, one, H, P) ← contradict c tries
  let ind := mkConst ``Ty.ind
  let W (V a : Expr) : MetaM Expr := do idle V one (← withLocalDeclD `x (mkApp V ind) fun x =>
    mkLambdaFVars #[x] (mkAppN (mkConst ``QF.ident) #[V, ind, x, a]))
  withLocalDeclD `r (mkConst ``Reading) fun r => do
    let (ty, pf) ← fails (fun V S => mkApp3 (mkConst ``FirstOrderOnly) V r S)
      (fun V k => bindUsed (mkApp V ind) (fun a b => return (#[], P.beta #[V, ← W V a, a, b])) k)
      fun Sf hS h => do
        let den := mkApp (mkConst ``Periodic.den) r
        let zero := mkConst ``Nat.zero; let one' := mkApp (mkConst ``Nat.succ) zero; let f := mkConst ``Bool.false
        let w ← W den zero
        let e := mkAppN (mkConst (if one then ``Bad1 else ``Bad2)) #[den, w, zero, one']
        -- the values of a and b, where the statement has them
        let used ← valuesUsed (← withLocalDecl `V .default (mkForall `x .default (mkConst ``Ty) (mkSort 1)) fun V => do
          withLocalDeclD `a (mkApp V ind) fun a => withLocalDeclD `b (mkApp V ind) fun b => do
            mkLambdaFVars #[V, a, b] (P.beta #[V, ← W V a, a, b])) 1 zero one'
        return mkAppN (mkConst ``Periodic.refute) #[r, mkApp Sf den, mkApp hS den, e, P.beta #[den, w, zero, one'],
          mkApp (mkConst (if one then ``Periodic.bad1 else ``Periodic.bad2)) r,
          mkAppN H #[den, mkApp2 (mkConst ``sysBuilt) den f, mkApp2 (mkConst ``low_built) den f, w, zero, one'], mkAppN h (#[den] ++ used)]
    return (names.replace "W" "x = a", ← mkForallFVars #[r] ty, ← mkLambdaFVars #[r] pf)
/-- the same at `(φ, F) : F!(φ!ẑ, x) . ⊃ . F!(φ!ẑ, a)`, for `OwnOrder` -/
def ownAt (c : Name) (tries : Nat) : MetaM (String × Expr × Expr) := do
  let (names, one, H, P) ← contradict c tries
  let ind := mkConst ``Ty.ind
  let W (V a : Expr) := idle V one (mkApp2 (mkConst ``sameAs) V a)
  let famTy' := mkForall `x .default (mkConst ``Ty) (mkSort 1)
  let (ty, pf) ← fails (mkApp2 (mkConst ``OwnOrder))
    (fun V k => bindUsed (mkApp V ind) (fun a b => return (#[], P.beta #[V, ← W V a, a, b])) k)
    fun Sf hS h => do
      let den ← mkAppM ``QStruct.den #[mkConst ``ownS]
      let t := mkConst ``Bool.true; let f := mkConst ``Bool.false
      let w ← W den t
      let hl := mkApp2 (mkConst ``low_built) den f
      let e := mkAppN (mkConst (if one then ``Bad1 else ``Bad2)) #[den, w, t, f]
      return mkAppN (mkConst ``refute_own_of) #[mkApp Sf den, mkApp hS den, e, P.beta #[den, w, t, f],
        mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) t,
        mkAppN H #[den, mkApp2 (mkConst ``sysBuilt) den f, hl, w, t, f], mkAppN h (#[den] ++ (← valuesUsed (← withLocalDecl `V .default famTy' fun V => do
          withLocalDeclD `a (mkApp V ind) fun a => withLocalDeclD `b (mkApp V ind) fun b => do
            mkLambdaFVars #[V, a, b] (P.beta #[V, ← W V a, a, b])) 1 t f))]
  return (names, ty, pf)
/-- the proposition's statement with the values of these names for its letters -/
partial def pick (V S a b ψ : Expr) (one : Bool) (names : List String) (ty : Expr) : MetaM Expr := do
  match ty with
  | .forallE _ d body _ =>
    if d.isAppOf ``PM.Reducibility then
      return ← withLocalDeclD `inst d fun i => pick V S a b ψ one names (body.instantiate1 i)
    if d.isConstOf ``Ty then return ← pick V S a b ψ one names (body.instantiate1 (mkConst ``Ty.ind))
    match names with
    | [] => throwError "too few names"
    | nm :: rest =>
      let some v := (← choices V ψ a b one d).find? (·.1 == nm) | throwError "no such value"
      pick V S a b ψ one rest (body.instantiate1 v.2)
  | _ => return ty.headBeta.appArg!
/-- the same for `OwnOrder`, by evaluating the statement in `ownS` -/
partial def ownEval (c : Name) (tries : Nat) : MetaM (String × Expr × Expr) := do
  let ci ← getConstInfo c
  let ind := mkConst ``Ty.ind
  let left ← IO.mkRef tries
  -- the statement with the values taken in turn
  let rec go (V ψ a b S : Expr) (one : Bool) (ty : Expr) (names : List String) (test : Expr → MetaM Bool) :
      MetaM (Option (List String × Expr)) := do
    match ty with
    | .forallE _ d body _ =>
      if d.isAppOf ``PM.Reducibility then
        return ← withLocalDeclD `inst d fun i => go V ψ a b S one (body.instantiate1 i) names test
      if d.isConstOf ``Ty then return ← go V ψ a b S one (body.instantiate1 ind) names test
      for (nm, v) in ← choices V ψ a b one d do
        if let some r ← go V ψ a b S one (body.instantiate1 v) (nm :: names) test then return some r
      return none
    | _ =>
      if !names.contains "W" || (← left.get) == 0 then return none
      left.modify (· - 1)
      let F := ty.headBeta.appArg!
      if ← test F then return some (names.reverse, F) else return none
  let den := mkApp (mkConst ``QStruct.den) (mkApp (mkConst ``SmData.struct) (mkConst ``ownD))
  let t := mkConst ``Bool.true; let f := mkConst ``Bool.false
  for one in [true, false] do
    left.set tries
    let Sd := mkApp2 (mkConst ``sysBuilt) den f
    let some (names, _) ← go den (← idle den one (mkApp2 (mkConst ``sameAs) den t)) t f Sd one (← instantiateForall ci.type #[den, Sd]) []
      (fun F => do
        let r ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkApp2 (mkConst ``QF.evalS) (mkConst ``ownS) F))
        return r.isConstOf ``Bool.false) | continue
    let famTy := mkForall `x .default (mkConst ``Ty) (mkSort 1)
    let P ← withLocalDecl `V .default famTy fun V => withLocalDeclD `a (mkApp V ind) fun a => withLocalDeclD `b (mkApp V ind) fun b => do
      let S := mkApp2 (mkConst ``sysBuilt) V f
      mkLambdaFVars #[V, a, b] (← pick V S a b (← idle V one (mkApp2 (mkConst ``sameAs) V a)) one names (← instantiateForall ci.type #[V, S]))
    let (ty, pf) ← fails (mkApp2 (mkConst ``OwnOrder))
      (fun V k => bindUsed (mkApp V ind) (fun a b => return (#[], P.beta #[V, a, b])) k)
      fun Sf hS h => do
        let used ← valuesUsed P 1 t f
        return mkAppN (mkConst ``refute_own) #[mkApp Sf den, mkApp hS den, P.beta #[den, t, f],
          mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) f, mkAppN h (#[den] ++ used)]
    return (", ".intercalate names, ty, pf)
  throwError "no written formula found"

/-- the premiss of ✱22·94, ✱22·95 and the like, that fα is extensional: for the f's that stand for the letter, ✱20·11 and ✱21·11 -/
def premiss (t : Expr) : MetaM Expr := do
  let some n := if t.isAppOf ``ClsExt then some ``clsExt_cls else if t.isAppOf ``RelExt then some ``relExt_rel else none
    | throwError "a premiss: {t}"
  let c ← mkConstWithFreshMVarLevels n
  let (xs, _, r) ← forallMetaTelescope (← inferType c)
  unless ← isDefEq r t do throwError "a premiss: {t}"
  instantiateMVars (mkAppN c xs)

/-- the proposition's statement for the family V and system S, at individuals, without the class -/
def statement (c : Name) (m : Letters) (V S : Expr) (indOnly : Bool := true) : MetaM Expr := do
  let ci ← getConstInfo c
  withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
    let ty ← instantiateForall ci.type #[V, S]
    withLetters V m indOnly ty (fun _ => return inst) fun xs vals => do
      let stmt := (← inferType (mkAppN (mkConst c) (#[V, S] ++ vals))).headBeta
      mkForallFVars xs stmt

syntax spareLetters := &"any" <|> &"pred"
syntax spareSys := &"bare" <|> &"matrix" <|> &"lowest"
def readSys : TSyntax ``spareSys → Option Bool
  | `(spareSys| matrix) => some false
  | `(spareSys| lowest) => some true
  | _ => none
def readLetters : TSyntax ``spareLetters → Letters
  | `(spareLetters| pred) => .pred
  | _ => .any
/-- the proof of a proposition of PM with each use of ✱12·1 and ✱12·11 replaced, for its letters of `any` order or
    `pred`icative, in every system (`bare`), or with comprehension for `matrix` or `lowest` -/
elab "spared% " c:ident l:spareLetters s:spareSys : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| spare n (readLetters l) (readSys s) false
  return pf
/-- the proof where formulas with apparent variables for individuals are granted (`Presupposes .individuals`), for individuals and with
    letters of any order or predicative -/
elab "sparedMore% " c:ident l:spareLetters : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| spare n (readLetters l) (some false) true (some false)
  return pf
/-- the same with letters of any order, by cases -/
elab "sparedMoreByCases% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| spareCases n false true (some false)
  return pf
/-- the proof with letters of any order, by cases -/
elab "sparedByCases% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| spareCases n false false
  return pf
/-- the proof that a proposition is equivalent to ✱12·1 or ✱12·11 at its letter -/
elab "equivalentToRed% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| equivOf n false false
  return pf
/-- the proof that a proposition fails where `x = a` stands for a letter, on either reading -/
elab "failsWritten% " c:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let (_, _, pf) ← withOptions (fun o => maxRecDepth.set o 100000) <| writtenAt n 200
  return pf
/-- the proof that a function is given, `Rep1 S ψ` or `Rep2 S ψ` with ψ written out in the type expected, from a proof of `Presupposes w S`,
    w being `.individuals` or `.presupposed` -/
elab "given% " h:term:max : term <= ty => do
  let h ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let h ← instantiateMVars h
  let ctx : Ctx ← match (← whnfR (← inferType h)).getAppFnArgs with
    | (``Presupposes, #[V, w, S]) =>
      let w ← whnfR w
      let lo := w.isConstOf ``Apparent.presupposed
      unless lo || w.isConstOf ``Apparent.individuals do throwError "not treated: {w}"
      pure { V, S, q := mkConst ``Bool.false, low := some (← mkAppM ``Presupposes.low #[h]), more := some (lo, h) }
    | (``ForIndividuals, #[V, S]) => pure { V, S, q := mkConst ``Bool.false, low := some (← mkAppM ``ForIndividuals.low #[h]), ind := some h }
    | _ => throwError "not a proof of Presupposes or ForIndividuals: {h}"
  withOptions (fun o => maxRecDepth.set o 100000) do
    match (← instantiateMVars ty).getAppFnArgs with
    | (``Rep1, #[_, a, _, ψ]) => return (← ((rep1 a ψ).run ctx).run {}).1
    | (``Rep2, #[_, a, b, _, ψ]) => return (← ((rep2 a b ψ).run ctx).run {}).1
    | _ => throwError "neither Rep1 nor Rep2: {ty}"
end SpareRed

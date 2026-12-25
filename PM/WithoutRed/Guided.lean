import PM.WithoutRed.Tableau
/-!
  Proofs by ✱1 to ✱11 alone, found by a program, as in PM/WithoutRed/Tableau.lean, with another choice of the values that are put for apparent variables
  (docs/REDUCIBILITY_MAP_RELATIONS.md). It is not part of any argument: the proof found is put together from the same steps, and Lean's kernel checks it.

  A branch has formulas of which one is to be proved; so each may be supposed false, and `∼(x) . φx` gives (x) . φx to use. Which x? φx is read as a product of sums of
  elementary parts. A value is put for x where all parts of such a sum but one at most are already supposed false (`best`). Only where there is no such value is a
  new variable brought in, or a branch divided, or the value taken that has waited longest.
-/
namespace SpareRed
open Lean Meta Elab PM PM.WithoutRed
namespace Guided
/-- a variable: bound, standing for a value sought, or a number for one at hand -/
inductive T where | bv (n : Nat) | mv (n : Nat) | fv (n : Nat)
deriving BEq, Hashable, Inhabited, Repr
/-- a formula: an elementary part is the number of its form and the variables in it -/
inductive F where
  | at_ (h : Nat) (xs : Array T)
  | neg (p : F)
  | or (p q : F)
  | all (τ : Nat) (p : F)
deriving BEq, Hashable, Inhabited, Repr
partial def F.inst (p : F) (y : T) (d : Nat := 0) : F := match p with
  | .at_ h xs => .at_ h (xs.map fun | .bv n => if n == d then y else if n > d then .bv (n - 1) else .bv n | t => t)
  | .neg p => .neg (p.inst y d)
  | .or p q => .or (p.inst y d) (q.inst y d)
  | .all τ p => .all τ (p.inst y (d + 1))
structure Table where
  heads : Array Expr := #[]
  types : Array Expr := #[]
  vars : Array (Expr × Nat) := #[]
abbrev ReadM := StateT Table MetaM
def typeNo (τ : Expr) : ReadM Nat := do
  let s ← get
  match s.types.idxOf? τ with
  | some i => return i
  | none => set { s with types := s.types.push τ }; return s.types.size
def hole (i : Nat) : Expr := .app (.const `hole []) (mkRawNatLit i)
/-- the form of an elementary part, with holes for the variables, and these -/
partial def skeleton (V p : Expr) : StateT (Array T) ReadM Expr := do
  match p with
  | .bvar n => modify (·.push (.bv n)); return hole ((← get).size - 1)
  | .fvar _ =>
    match (← getThe Table).vars.findIdx? (·.1 == p) with
    | some i => modify (·.push (.fv i)); return hole ((← get).size - 1)
    | none => return p
  | .app f x => return .app (← skeleton V f) (← skeleton V x)
  | .lam n t b i => if p.hasLooseBVars then throwError "guided: {p}" else return .lam n t b i
  | .mdata _ e => skeleton V e
  | _ => return p
/-- the number of an order, by itself -/
def order (k : Expr) : MetaM Expr := do
  match (← Tableau.tyForm (mkApp2 (mkConst ``Ty.fn1) (mkConst ``Ty.ind) k)).getAppFnArgs with
  | (``Ty.fn1, #[_, k]) => return k
  | _ => return k
partial def read (V p : Expr) : ReadM F := do
  -- under binders, so the variables stay as they are
  let p := p.headBeta
  let opaque_ (p : Expr) : ReadM F := do
    let p ← match p.getAppFnArgs with
      | (``QF.app1, #[_, a, k, f, x]) => pure <| mkAppN (mkConst ``QF.app1) #[V, ← Tableau.tyForm a, ← order k, f, x]
      | (``QF.app2, #[_, a, b, k, f, x, y]) => pure <| mkAppN (mkConst ``QF.app2) #[V, ← Tableau.tyForm a, ← Tableau.tyForm b, ← order k, f, x, y]
      | _ => pure p
    -- the symbol for an individual is that individual
    let p := p.replace fun e => if e.isAppOfArity `PM.Arg.app 3 && (e.getArg! 1).isAppOf `PM.Arg.ind then some e.appArg! else none
    let (h, xs) ← (skeleton V p).run #[]
    let s ← get
    match s.heads.idxOf? h with
    | some i => return .at_ i xs
    | none => set { s with heads := s.heads.push h }; return .at_ s.heads.size xs
  match p.getAppFnArgs with
  | (``PM.WithoutRed.T, _) =>
    let q ← opaque_ (mkApp3 (mkConst ``QF.atom) V (toExpr "p") (mkApp (mkConst ``List.nil [.zero]) (.app V (mkConst ``Ty.ind))))
    return .or q (.neg q)
  -- `xIy` is that identity is given and that x = y
  | (`PM.WithoutRed.AnyKind.EqI, #[_, x, y]) =>
    let g ← opaque_ (mkApp (mkConst `PM.WithoutRed.AnyKind.IdG) V)
    let i ← opaque_ (mkApp3 (mkConst `PM.WithoutRed.AnyKind.Idn) V x y)
    return .neg (.or (.neg g) (.neg i))
  | (``QF.neg, #[_, q]) => return .neg (← read V q)
  | (``QF.or, #[_, q, r]) => return .or (← read V q) (← read V r)
  | (``QF.imp, #[_, q, r]) => return .or (.neg (← read V q)) (← read V r)
  | (``QF.and, #[_, q, r]) => return .neg (.or (.neg (← read V q)) (.neg (← read V r)))
  | (``QF.iff, #[_, q, r]) =>
    let q ← read V q; let r ← read V r
    return .neg (.or (.neg (.or (.neg q) r)) (.neg (.or (.neg r) q)))
  | (``QF.all, #[_, τ, f]) => return .all (← typeNo (← Tableau.tyForm τ)) (← body f)
  | (``QF.ex, #[_, τ, f]) => return .neg (.all (← typeNo (← Tableau.tyForm τ)) (.neg (← body f)))
  | _ => opaque_ p
where body (f : Expr) : ReadM F := do
  match f with
  | .lam _ _ b _ => read V b
  | _ => read V (.app (f.liftLooseBVars 0 1) (.bvar 0))
/-- an elementary part of a sum: supposed to be true or not, or an existence -/
inductive Lit where | pos (h : Nat) (xs : Array T) | neg (h : Nat) (xs : Array T) | ex (τ : Nat) (p : F)
deriving Inhabited
/-- the types of the variables, the parts, and how many variables there are -/
abbrev Sum := Array Nat × Array Lit × Nat
/-- the sums of which the formula p is a product, the variables of its quantifiers replaced by `mv` -/
partial def sums (p : F) (n : Nat) : Array (Array Nat × Array Lit × Nat) := -- the types of the variables, the parts, and the next number
  let one (l : Lit) := #[(#[], #[l], n)]
  let cross (p q : F) := Id.run do
    let mut out := #[]
    for (t, l, m) in sums p n do
      for (t', l', m') in sums q m do
        if out.size < 40 then out := out.push (t ++ t', l ++ l', m')
    return out
  match p with
  | .at_ h xs => one (.pos h xs)
  | .neg (.at_ h xs) => one (.neg h xs)
  | .neg (.neg p) => sums p n
  | .or p q => cross p q
  | .neg (.or p q) => sums (.neg p) n ++ sums (.neg q) n
  | .all τ p => (sums (p.inst (.mv n)) (n + 1)).map fun (t, l, m) => (#[τ] ++ t, l, m)
  | .neg (.all τ p) => one (.ex τ p)
structure Branch where
  known : Std.HashMap F Nat := {}
  plain : List (Nat × F) := []
  gens : List (Nat × F) := []
  forks : List (Nat × F × Array Sum × Array Sum) := []
  rest : List (Nat × F × List Nat × Array Sum × Bool) := []
  /-- the elementary parts supposed true, and those supposed false -/
  yes : Std.HashMap Nat (Array (Array T)) := {}
  no : Std.HashMap Nat (Array (Array T)) := {}
  /-- the variables at hand, with their types -/
  vars : Array (Nat × Nat) := #[]
/-- what a formula (x, y, …) . φ says of identity, if it is one of its laws: that it holds of x and x, from x, y to y, x, from x, y and y, z to x, z, or that something true of
    x is true of what is identical with x (the variables a, b that are identical, and the elementary part in front) -/
inductive Law where | refl | symm | trans | cong (a b : Nat) (h : Nat) (xs : Array T)
deriving Inhabited
structure State where
  /-- the elementary form `x = y`, and the laws of it that are at hand, with their numbers and the number of their variables -/
  idn : Option Nat := none
  laws : Array (Nat × F × Nat × Law) := #[]
  forms : Array F := #[]
  fuel : Nat
  stop : Nat := 0
  next : Nat
  tab : Table
  brought : List (Nat × Nat) := []
abbrev SearchM := StateT State MetaM
abbrev Found := Tableau.Proof × List Nat
/-- the law that the formula (x)φ is, if it is one; `cs` are the sums of which it is a product -/
def lawOf (idn : Nat) (cs : Array Sum) : Option (Nat × Law) := Id.run do
  for (_, ls, n) in cs do
    match ls.toList with
    | [.pos h #[.mv 0, .mv 0]] => if h == idn then return some (n, .refl)
    | [.neg h #[.mv 0, .mv 1], .pos h' #[.mv 1, .mv 0]] => if h == idn && h' == idn then return some (n, .symm)
    | [.neg h #[.mv 0, .mv 1], .neg h1 #[.mv 1, .mv 2], .pos h2 #[.mv 0, .mv 2]] => if h == idn && h1 == idn && h2 == idn then return some (n, .trans)
    | [.neg h #[.mv a, .mv b], .neg h1 xs, .pos h2 ys] =>
      if h == idn && h1 == h2 && h1 != idn && xs.contains (.mv a) && ys == xs.map (fun x => if x == .mv a then .mv b else x) then return some (n, .cong a b h1 xs)
    | _ => pure ()
  return none
def flip : F → F | .neg p => p | p => .neg p
/-- two sides of a formula with ∼ in front, counted as the same -/
def add (b : Branch) (p : F) : SearchM (Nat × Branch × Option Found) := do
  let n := (← get).forms.size
  modify fun s => { s with forms := s.forms.push p }
  let opp := match p with | .neg q => b.known[q]?.map (·, false) | q => b.known[F.neg q]?.map (·, true)
  if let some (m, pos) := opp then
    let (i, j) := if pos then (n, m) else (m, n)
    return (n, b, some (.close i j, [i, j]))
  if b.known.contains p then return (n, b, none)
  let b := { b with known := b.known.insert p n }
  -- a formula of which every part is about identity is used last
  let heads := (← get).tab.heads
  if (← get).idn.isNone then if let .neg (.all _ _) := p then
    let i := heads.findIdx? fun h => h.getAppFn.isConstOf `PM.WithoutRed.AnyKind.Idn
    modify fun s => { s with idn := some (i.getD heads.size) }
  if let (some idn, .neg (.all τ f)) := ((← get).idn, p) then
    if idn < heads.size then if let some (m, law) := lawOf idn (sums (.all τ f) 0) then
      modify fun s => { s with laws := s.laws.push (n, f, m, law) }
      return (n, b, none)
  let late (cs : Array Sum) := cs.all fun (_, ls, _) => ls.all fun
    | .pos h _ | .neg h _ => ((heads[h]!.find? (·.isConst)).map fun c => (`PM.WithoutRed.AnyKind).isPrefixOf c.constName!).getD false
    | .ex _ _ => false
  let b := match p with
    | .or _ _ => { b with plain := b.plain ++ [(n, p)] }
    | .all _ _ => { b with gens := b.gens ++ [(n, p)] }
    | .at_ h xs => { b with no := b.no.insert h ((b.no.getD h #[]).push xs) }
    | .neg (.at_ h xs) => { b with yes := b.yes.insert h ((b.yes.getD h #[]).push xs) }
    | .neg (.neg _) => { b with plain := b.plain ++ [(n, p)] }
    | .neg (.or q r) => { b with forks := b.forks ++ [(n, p, sums q 0, sums r 0)] }
    | .neg (.all τ f) => let cs := sums (.all τ f) 0; { b with rest := b.rest ++ [(n, p, [], cs, late cs)] }
  return (n, b, none)
abbrev Sub := Array (Option Nat)
def T.under (s : Sub) (t : T) : T := match t with
  | .mv n => (match s[n]? with | some (some v) => .fv v | _ => t)
  | _ => t
def fit (xs ys : Array T) (s : Sub) : Option Sub := Id.run do
  let mut s := s
  for x in xs, y in ys do
    match x.under s, y with
    | .fv a, .fv b => if a != b then return none
    | .mv n, .fv b => s := s.set! n (some b)
    | _, _ => return none
  return some s
/-- for the sum of the parts ls, the values at which all of them but one at most are supposed false: how many are not, and the value of the first variable -/
partial def join (b : Branch) (ls : Array Lit) (i : Nat) (s : Sub) (open_ : Nat) (cap : Nat) : Array (Nat × Sub) := Id.run do
  if h : i < ls.size then
    let l := ls[i]
    let (facts, xs) := match l with
      | .pos h xs => (b.no.getD h #[], xs)
      | .neg h xs => (b.yes.getD h #[], xs)
      | .ex _ _ => (#[], #[])
    let mut out := #[]
    for ys in facts do
      if let some s' := fit xs ys s then out := out ++ join b ls (i + 1) s' open_ cap
      if out.size > 60 then return out
    if open_ < cap then out := out ++ join b ls (i + 1) s (open_ + 1) cap
    return out
  else return #[(open_, s)]
/-- How near a formula is to being true by what is supposed, from 0 (false) to 1000 (true): the apparent variables, `deep` of them at most, range over the variables at hand. -/
partial def near (b : Branch) (idn : Option Nat) (p : F) (env : List Nat) (deep : Nat) : Nat := match p with
  | .at_ h xs =>
    let xs := xs.map fun | .bv n => (match env[n]? with | some v => .fv v | none => .bv n) | x => x
    if b.known.contains (.neg (.at_ h xs)) then 1000 else if b.known.contains (.at_ h xs) then 0
    else if idn == some h && xs[0]? == xs[1]? then 1000 else 500
  | .neg p => 1000 - near b idn p env deep
  | .or p q => max (near b idn p env deep) (near b idn q env deep)
  | .all τ p => match deep with
    | 0 => 500
    | deep + 1 => Id.run do
      let mut least := 1000
      let mut sum := 0
      let mut n := 0
      for (v, σ) in b.vars do
        if σ == τ then
          let s := near b idn p (v :: env) deep
          least := min least s; sum := sum + s; n := n + 1
      return if n == 0 then 500 else (15 * least + sum / n) / 16
/-- a value for the first variable of a formula (x)φx that is supposed true: the number of open parts, whether the open part is an existence -/
def best (b : Branch) (p : Array Sum) (used : List Nat) (cap : Nat) (new : Bool) (idn : Option Nat := none) (f : Option F := none) : Option (Nat × Nat) := Id.run do
  let mut r : Option (Nat × Nat) := none
  let mut nearest : Option Nat := none
  for (types, ls, n) in p do
    -- the parts with the most variables of their own last
    let atoms := ls.filter fun | .ex _ _ => false | _ => true
    let exs := ls.size - atoms.size
    if exs > 4 || (exs > 0 && !new) then continue
    -- one part alone is of use at once only if it is supposed false already
    let cap := if ls.size == 1 && !new then 0 else cap
    for (o, s) in join b atoms 0 (Array.replicate n none) exs cap do
      let val (l : Lit) : Bool := match l with -- already supposed true
        | .pos h xs => b.known.contains (.neg (.at_ h (xs.map (T.under s))))
        | .neg h xs => b.known.contains (.at_ h (xs.map (T.under s)))
        | .ex _ _ => false
      if atoms.any val then continue
      let score := 4 * o + (if exs > 0 then 2 else 0) + (if s.any (·.isNone) then 1 else 0)
      let cands := match s[0]? with
        | some (some v) => if used.contains v then #[] else #[v]
        | _ => (b.vars.reverse.filter fun (w : Nat × Nat) => w.2 == types[0]! && !used.contains w.1).map fun (w : Nat × Nat) => w.1
      let mut v? := cands[0]?
      if !(s[0]? matches some (some _)) then if let some f := f then
        if nearest.isNone then
          let mut m := 1001
          for v in cands do
            let e := near b idn f [v] 2
            if e < m then m := e; nearest := some v
        v? := nearest
      if let some v := v? then
        match r with
        | some (m, _) => if score < m then r := some (score, v)
        | none => r := some (score, v)
  return r
/-- whether p, supposed true, contradicts at once what is supposed -/
def quick (b : Branch) (p : Array Sum) : Bool :=
  p.any fun (_, ls, n) => !(ls.any fun | .ex _ _ => true | _ => false) && !(join b ls 0 (Array.replicate n none) 0 0).isEmpty
/-- What is known of identity brings together the variables that are identical. One of each such lot stands for the others, and what is supposed of another is said of it, by
    the laws: the next instance of a law that is wanted, with the values of its variables. -/
def identical (b : Branch) : SearchM (Option (Nat × F × List Nat)) := do
  let s ← get
  let some idn := s.idn | return none
  if s.laws.isEmpty then return none
  let law (is : Law → Bool) := s.laws.find? fun (_, _, _, l) => is l
  let yes (x y : Nat) : Bool := b.known.contains (.neg (.at_ idn #[.fv x, .fv y]))
  let known (pos : Bool) (h : Nat) (xs : Array T) : Bool := b.known.contains (if pos then .neg (.at_ h xs) else .at_ h xs)
  let vars := (b.vars.filter fun (_, τ) => s.tab.types[τ]!.isConstOf ``Ty.ind).map (·.1)
  -- x = x
  if let some (i, f, _, _) := law (· matches .refl) then
    for v in vars do unless yes v v do return some (i, f, [v])
  -- the lots
  let edges := ((b.yes.getD idn #[]).filterMap fun | #[.fv x, .fv y] => if x == y then none else some (x, y) | _ => none)
  if edges.isEmpty then return none
  let mut rep : Std.HashMap Nat Nat := {}
  for v in vars do
    if rep.contains v then continue
    rep := rep.insert v v
    let mut lot := #[v]
    let mut go := true
    while go do
      go := false
      for (x, y) in edges do
        for (x, y) in [(x, y), (y, x)] do
          if lot.contains x && !lot.contains y then
            -- y = v, by x
            if !yes y x then if let some (i, f, _, _) := law (· matches .symm) then return some (i, f, [x, y])
            if x != v && !yes y v then if let some (i, f, _, _) := law (· matches .trans) then return some (i, f, [y, x, v])
            if !yes v y then if let some (i, f, _, _) := law (· matches .symm) then return some (i, f, [y, v])
            lot := lot.push y
            rep := rep.insert y v
            go := true
  let of (x : Nat) : Nat := rep.getD x x
  -- what is not identical
  if let some (i, f, _, _) := law (· matches .trans) then
    for xs in b.no.getD idn #[] do
      if let #[.fv x, .fv y] := xs then
        if of x != x && !known false idn #[.fv (of x), .fv y] then return some (i, f, [x, of x, y])
        if of y != y && !known false idn #[.fv x, .fv (of y)] then return some (i, f, [x, of y, y])
  -- the other elementary parts
  for (pos, facts) in [(true, b.yes), (false, b.no)] do
    for (h, xss) in facts.toList do
      if h == idn then continue
      for xs in xss do
        for j in [0:xs.size] do
          let .fv x := xs[j]! | continue
          if of x == x then continue
          let ys := xs.set! j (.fv (of x))
          if known pos h ys then continue
          for (i, f, n, l) in s.laws do
            let .cong a c h' zs := l | continue
            if h' != h || zs[j]? != some (.mv a) then continue
            if (zs.filter (· == .mv a)).size != 1 then continue
            if let some sub := fit (zs.set! j (.fv x)) xs (Array.replicate n none) then
              let sub := (sub.set! a (some x)).set! c (some (of x))
              if sub.all (·.isSome) then return some (i, f, sub.toList.filterMap id)
  return none
partial def search (b : Branch) : SearchM (Option Found) := do
  let s ← get
  if s.fuel == 0 then return none
  if s.stop != 0 then if (← IO.getNumHeartbeats) > s.stop then return none
  set { s with fuel := s.fuel - 1 }
  let has (p : F) := b.known.contains p
  let one (b : Branch) (p : F) (also : List Nat) (mk : Nat → Tableau.Proof → Tableau.Proof) : SearchM (Option Found) := do
    let (a, b, c) ← add b p
    let some k ← (match c with | some c => pure (some c) | none => search b) | return none
    return some (Tableau.using_ [a] also k (mk a))
  /- the formula ∼(x, y, …)φ of number i with the values vs for its variables -/
  let rec instance_ (b : Branch) (i : Nat) (f : F) (vs : List Nat) : SearchM (Option Found) := do
    let v :: vs := vs | return none
    let y := (← get).tab.vars[v]!.1
    let p := F.neg (f.inst (.fv v))
    let also := i :: ((← get).brought.lookup v).toList
    match vs, p with
    | _ :: _, .neg (.all _ f') =>
      let a := (← get).forms.size
      modify fun s => { s with forms := s.forms.push p }
      let some k ← instance_ b a f' vs | return none
      return some (Tableau.using_ [a] also k (.negAll i y a))
    | [], _ => one b p also (.negAll i y)
    | _, _ => return none
  let varE (v : Nat) : SearchM Expr := return (← get).tab.vars[v]!.1
  match b.plain with
  | (i, p) :: plain =>
    let b := { b with plain }
    match p with
    | .or q r =>
      let (a1, b, c1) ← add b q
      let (a2, b, c2) ← (match c1 with | some _ => do let n := (← get).forms.size; modify fun s => { s with forms := s.forms.push r }; pure (n, b, none) | none => add b r)
      let some k ← (match c1.orElse fun _ => c2 with | some c => pure (some c) | none => search b) | return none
      return some (Tableau.using_ [a1, a2] [i] k (.or_ i a1 a2))
    | .neg (.neg q) => if has q then return ← search b else one b q [i] (.negNeg i)
    | _ => return none
  | [] =>
  -- a branch of which one side closes, or is there
  let forks := b.forks.filter fun (_, p, _) => match p with | .neg (.or q r) => !(has (flipN q) || has (flipN r)) | _ => false
  let divide (i : Nat) (q r : F) : SearchM (Option Found) := do
    let b := { b with forks := forks.filter (·.1 != i) }
    let branch (b : Branch) (p : F) : SearchM (Option (Nat × Found)) := do
      let (a, b, c) ← add b p
      let some k ← (match c with | some c => pure (some c) | none => search b) | return none
      return some (a, k)
    let some (a1, k1) ← branch b (.neg q) | return none
    if !k1.2.contains a1 then return some k1
    let some (a2, k2) ← branch b (.neg r) | return none
    if !k2.2.contains a2 then return some k2
    return some (.negOr i a1 a2 k1.1 k2.1, ((k1.2.erase a1) ++ (k2.2.erase a2) ++ [i]).eraseDups)
  let closes (q : F) (cq : Array Sum) : Bool := quick b cq || match q with | .neg q' => has q' || has (.neg (.neg q)) | q => has q
  if let some (i, .neg (.or q r), _) := forks.find? fun (_, p, cq, cr) => match p with | .neg (.or q r) => closes q cq || closes r cr | _ => false then
    return ← divide i q r
  -- values
  let mut pick : Option (Nat × Nat × Nat × F) := none
  for (i, p, used, cs, late) in b.rest do
    let .neg (.all _ f) := p | continue
    if let some (m, v) := best b cs used 1 false then
      let m := if late then 2 * m + 1 else 2 * m
      match pick with
      | some (m', _) => if m < m' then pick := some (m, i, v, f)
      | none => pick := some (m, i, v, f)
      if m ≤ 8 then break
  let put (i v : Nat) (f : F) (b : Branch) : SearchM (Option Found) := do
    let b := { b with rest := b.rest.map fun (j, p, used, cs) => if j == i then (j, p, v :: used, cs) else (j, p, used, cs) }
    let p := F.neg (f.inst (.fv v))
    if has p then return ← search b
    let y ← varE v
    one b p (i :: ((← get).brought.lookup v).toList) (.negAll i y)
  let b := { b with forks }
  if let some (_, i, v, f) := pick then return ← put i v f b
  -- identity
  if let some (i, f, vs) := (← identical b) then return ← instance_ b i f vs
  -- a new variable
  match b.gens with
  | (i, .all τ f) :: gens =>
    let b := { b with gens }
    if b.vars.any fun (v, σ) => σ == τ && has (f.inst (.fv v)) then return ← search b
    let y ← mkFreshFVarId
    let v := (← get).next
    modify fun s => { s with next := v + 1, tab := { s.tab with vars := s.tab.vars.push (.fvar y, τ) }, brought := (v, s.forms.size) :: s.brought }
    return ← one { b with vars := b.vars.push (v, τ) } (f.inst (.fv v)) [i] (.all_ i (.fvar y))
  | _ =>
  let idn? := (← get).idn
  -- a value that brings a new variable, or any value, the older formulas and those of which less was used first; or a division
  let mut due : Option (Nat × Nat × Nat × F) := none
  for (i, p, used, cs, _) in b.rest do
    let .neg (.all τ f) := p | continue
    let key := i + 30 * used.length
    if due.any (·.1 ≤ key) then continue
    if let some (_, v) := best b cs used 1 true idn? (some f) then due := some (key, i, v, f)
    else
      let key := key + 45
      if due.any (·.1 ≤ key) then continue
      let mut nearest : Option Nat := none
      let mut least := 1001
      for (v, σ) in b.vars.reverse do
        if σ == τ && !used.contains v then
          let e := near b idn? f [v] 2
          if e < least then least := e; nearest := some v
      if let some v := nearest then due := some (key, i, v, f)
  let fork := b.forks.head?.map (·.1 + 60)
  if let some (key, i, v, f) := due then if fork.all (key < ·) then return ← put i v f b
  if let (i, .neg (.or q r), _) :: _ := b.forks then return ← divide i q r
  return none
where flipN (q : F) : F := .neg q
/-- the formula with its variables -/
partial def F.expr (V : Expr) (tab : Table) (p : F) : Expr := match p with
  | .at_ h xs => fill xs tab.heads[h]!
  | .neg p => mkApp2 (mkConst ``QF.neg) V (p.expr V tab)
  | .or p q => mkApp3 (mkConst ``QF.or) V (p.expr V tab) (q.expr V tab)
  | .all τ p => mkApp3 (mkConst ``QF.all) V tab.types[τ]! (.lam `x (mkApp V tab.types[τ]!) (p.expr V tab) .default)
where fill (xs : Array T) (e : Expr) : Expr := match e with
  | .app (.const `hole _) (.lit (.natVal i)) => match xs[i]! with
    | .bv n => .bvar n
    | .fv v => tab.vars[v]!.1
    | .mv _ => e
  | .app f x => .app (fill xs f) (fill xs x)
  | e => e
end Guided
/-- a proof of the formula p, in any system S, from ✱1 to ✱11 -/
def guided (V S p : Expr) (fuel : Nat) (million : Nat := 0) : MetaM Expr := do
  let V ← instantiateMVars V
  let S ← instantiateMVars S
  let p ← instantiateMVars p
  let prep : Guided.ReadM (Guided.F × Array (Nat × Nat)) := do
    let mut vars := #[]
    for d in ← getLCtx do
      let t ← instantiateMVars d.type
      let t ← if t.isApp && t.appFn! == V then pure t else whnf t
      if t.isApp && t.appFn! == V then
        let τ ← Guided.typeNo (← Tableau.tyForm t.appArg!)
        let v := (← get).vars.size
        modify fun s => { s with vars := s.vars.push (d.toExpr, τ) }
        vars := vars.push (v, τ)
    return (← Guided.read V p, vars)
  let ((g, vars), tab) ← prep.run {}
  let go : Guided.SearchM (Option Guided.Found) := do
    let (_, b, _) ← Guided.add { vars } g
    Guided.search b
  let now ← IO.getNumHeartbeats
  let (r, s) ← go.run { fuel, stop := if million == 0 then 0 else now + 1000000 * million, tab, next := tab.vars.size }
  let some (P, _) := r | throwError "guided: nothing found, {s.fuel} steps left"
  let mut lctx ← getLCtx
  for (y, τ) in s.tab.vars do
    unless lctx.contains y.fvarId! do lctx := lctx.mkLocalDecl y.fvarId! `y (mkApp V s.tab.types[τ]!)
  let forms := s.forms.map (·.expr V s.tab)
  let goal := forms[0]!
  withLCtx lctx (← getLocalInstances) <| Tableau.term V S forms goal [] P
/-- a proof by ✱1 to ✱11 of the formula expected, whose variables are those at hand -/
elab "byGuided% " n:num : term <= ty => do
  let ty ← instantiateMVars ty
  let (``QThm, #[V, S, p]) := (← whnfR ty).getAppFnArgs | throwError "no theorem of a system: {ty}"
  withOptions (fun o => maxRecDepth.set o 100000) <| guided V S p n.getNat
end SpareRed

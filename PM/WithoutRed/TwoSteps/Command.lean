import PM.WithoutRed.TwoSteps.Tall
import Std.Data.HashMap
import Std.Data.HashSet
/-!
  The command `by_two_sums c by t`: `both_c`, the implication from `HU` and `HB` (PM/WithoutRed/TwoSteps/Sums.lean) to the library's proposition c, for individuals and
  predicative letters, in every system that grants what the third reading grants. The proof t is of what c comes to in a structure of letters
  (PM/WithoutRed/Reader.lean). There are at hand `i` and `hi`, that identity between individuals is predicative, `hU` and `hB`, that sums of relations are given, and `sc`, `pc`,
  `pr`, that the sums and products of classes of classes and the products of relations are. `by_sums c by t` is the same from `HU` alone, without `hB`.
-/
namespace SymbolReader
/-! ### One class, or relation, that is described, put away: the steps -/
namespace Put
variable {p q r : Prop}
theorem tabL (h : p ↔ (q ∧ r)) (s : Prop) : (p ∧ s) ↔ (q ∧ (r ∧ s)) := ⟨fun x => ⟨(h.mp x.1).1, (h.mp x.1).2, x.2⟩, fun x => ⟨h.mpr ⟨x.1, x.2.1⟩, x.2.2⟩⟩
theorem tabR (h : p ↔ (q ∧ r)) (s : Prop) : (s ∧ p) ↔ (q ∧ (s ∧ r)) := ⟨fun x => ⟨(h.mp x.2).1, x.1, (h.mp x.2).2⟩, fun x => ⟨x.2.1, h.mpr ⟨x.1, x.2.2⟩⟩⟩
theorem tab0 (h : p ↔ q) : p ↔ (q ∧ True) := ⟨fun x => ⟨h.mp x, trivial⟩, fun x => h.mpr x.1⟩
variable {A B : Type}
theorem exL {f : A → Prop} (h : p ↔ ∃ w, f w) (s : Prop) : (p ∧ s) ↔ ∃ w, f w ∧ s := ⟨fun x => have ⟨w, k⟩ := h.mp x.1; ⟨w, k, x.2⟩, fun ⟨w, k, l⟩ => ⟨h.mpr ⟨w, k⟩, l⟩⟩
theorem exR {f : A → Prop} (h : p ↔ ∃ w, f w) (s : Prop) : (s ∧ p) ↔ ∃ w, s ∧ f w := ⟨fun x => have ⟨w, k⟩ := h.mp x.2; ⟨w, x.1, k⟩, fun ⟨w, k, l⟩ => ⟨k, h.mpr ⟨w, l⟩⟩⟩
theorem swapEx {P : A → Prop} {F : A → B → Prop} (h : ∀ z, P z ↔ ∃ w, F z w) : (∃ z, P z) ↔ ∃ w, ∃ z, F z w :=
  ⟨fun ⟨z, k⟩ => have ⟨w, k⟩ := (h z).mp k; ⟨w, z, k⟩, fun ⟨w, z, k⟩ => ⟨z, (h z).mpr ⟨w, k⟩⟩⟩
theorem swapAll {P G : A → Prop} {F : A → B → Prop} (h : ∀ z, P z ↔ ∃ w, F z w) : (∀ z, P z → G z) ↔ ∀ w, ∀ z, F z w → G z :=
  ⟨fun k w z l => k z ((h z).mpr ⟨w, l⟩), fun k z l => have ⟨w, l⟩ := (h z).mp l; k w z l⟩
theorem exTab {P C R : A → Prop} {R' : Prop} (e : ∀ z, P z ↔ (C z ∧ R z)) (k : ∀ z, C z → (R z ↔ R')) (h : ∃ z, C z) : (∃ z, P z) ↔ R' :=
  ⟨fun ⟨z, l⟩ => have ⟨a, b⟩ := (e z).mp l; (k z a).mp b, fun l => have ⟨z, a⟩ := h; ⟨z, (e z).mpr ⟨a, (k z a).mpr l⟩⟩⟩
theorem allTab {P C R G : A → Prop} {R' : Prop} (e : ∀ z, P z ↔ (C z ∧ R z)) (k : ∀ z, C z → ((R z → G z) ↔ R')) (h : ∃ z, C z) : (∀ z, P z → G z) ↔ R' :=
  ⟨fun l => have ⟨z, a⟩ := h; (k z a).mp fun b => l z ((e z).mpr ⟨a, b⟩), fun l z b => have ⟨a, b⟩ := (e z).mp b; (k z a).mpr l b⟩
theorem orL {a b : Prop} (h : p ↔ (a ∨ b)) (s : Prop) : (p ∧ s) ↔ ((a ∧ s) ∨ (b ∧ s)) := ⟨fun x => (h.mp x.1).imp (⟨·, x.2⟩) (⟨·, x.2⟩), fun x => x.elim (fun x => ⟨h.mpr (.inl x.1), x.2⟩) fun x => ⟨h.mpr (.inr x.1), x.2⟩⟩
theorem orR {a b : Prop} (h : p ↔ (a ∨ b)) (s : Prop) : (s ∧ p) ↔ ((s ∧ a) ∨ (s ∧ b)) := ⟨fun x => (h.mp x.2).imp (⟨x.1, ·⟩) (⟨x.1, ·⟩), fun x => x.elim (fun x => ⟨x.1, h.mpr (.inl x.2)⟩) fun x => ⟨x.1, h.mpr (.inr x.2)⟩⟩
theorem orEx {P a b : A → Prop} (h : ∀ z, P z ↔ (a z ∨ b z)) : (∃ z, P z) ↔ ((∃ z, a z) ∨ ∃ z, b z) :=
  ⟨fun ⟨z, k⟩ => ((h z).mp k).imp (⟨z, ·⟩) (⟨z, ·⟩), fun k => k.elim (fun ⟨z, k⟩ => ⟨z, (h z).mpr (.inl k)⟩) fun ⟨z, k⟩ => ⟨z, (h z).mpr (.inr k)⟩⟩
theorem orAll {P G a b : A → Prop} (h : ∀ z, P z ↔ (a z ∨ b z)) : (∀ z, P z → G z) ↔ ((∀ z, a z → G z) ∧ ∀ z, b z → G z) :=
  ⟨fun k => ⟨fun z l => k z ((h z).mpr (.inl l)), fun z l => k z ((h z).mpr (.inr l))⟩, fun k z l => ((h z).mp l).elim (k.1 z) (k.2 z)⟩
theorem conv1 {F : A → B → Prop} {P P' : B → Prop} (e : ∀ u, P u ↔ P' u) (h : ∃ z, ∀ u, F z u ↔ P' u) : ∃ z, ∀ u, F z u ↔ P u :=
  have ⟨z, k⟩ := h; ⟨z, fun u => (k u).trans (e u).symm⟩
theorem conv2 {C : Type} {F : A → B → C → Prop} {P P' : B → C → Prop} (e : ∀ u v, P u v ↔ P' u v) (h : ∃ z, ∀ u v, F z u v ↔ P' u v) : ∃ z, ∀ u v, F z u v ↔ P u v :=
  have ⟨z, k⟩ := h; ⟨z, fun u v => (k u v).trans (e u v).symm⟩
end Put
open Lean Meta Elab PM PM.WithoutRed PM.WithoutRed.Sem
/-! ### When a function of individuals is given
  `strong?` proves that some predicative function has the table t: by comprehension; or, for a class of individuals or a relation between them, by `Sem.big1`, `Sem.big2`; or, for a class of
  classes or of relations, by `Sem.wide1` and, from `HB`, by `Sem.tall_fam`, `Sem.tall_rels`. `pass` puts True for each part of a proposition that says no more than that. -/
/-- the proof that the sums are given, and what `pass` and `strongN` have found, for each proposition with its letters taken as bound -/
structure PassEnv where
  hU : Expr
  hB : Option Expr
  seen : IO.Ref (Std.HashMap Expr (Expr × Expr))
  given : IO.Ref (Std.HashMap Expr (Option Expr))
  /-- the propositions that `pass` is at: it does not begin on one of them again -/
  now : IO.Ref (Std.HashSet Expr)
/-- the letters in P, in the order in which they come -/
def lettersIn (P : Expr) : MetaM (Array Expr) := do
  let mut r := #[]
  for f in (collectFVars {} P).fvarIds do
    if (← f.getType).isAppOfArity ``PStruct.den 2 then r := r.push (mkFVar f)
  return r
/-- `u ≈ v` with the class w beside it, `x ≈ e ∨ x ε w` -/
def nearP (x e w : Expr) : R Expr := do return mkOr (← sameP ind x e) (← inP ind w x)
/-- the kinds of the further argument that may be taken beside one of the kind j, whose order may not be less -/
def extras (j : Expr) : Array Expr :=
  let kL := FoSearch.kL; let kC := FoSearch.kC; let c (k : Expr) := mkApp (mkConst ``Arg.cls) k
  if j == kL || j == kC then #[kL, kC] else #[kL, kC, FoSearch.kM, c kC, c kL]
/-- that x, of the kind W, is not null -/
def someP (W : Expr) : R Expr := do
  let ks ← subKinds W
  withLocalDeclD `x (← den (← tyOf W)) fun x => do
    let d ← den (← tyOf ks[0]!)
    let b ← withLocalDeclD `u d fun u => do
      let b ← if ks.size == 1 then inP ks[0]! x u else do
        let d ← den (← tyOf ks[1]!)
        withLocalDeclD `v d fun v => do return mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[v] (← hoP ks[0]! ks[1]! x u v))
      return mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[u] b)
    mkLambdaFVars #[x] b
/-- and that some x is -/
def nullOf (W : Expr) : R Expr := do
  let ks ← subKinds W
  let ds ← ks.mapIdxM fun i k => do let d ← den (← tyOf k); return (Name.mkSimple s!"u{i}", fun (_ : Array Expr) => (pure d : R Expr))
  let P ← withLocalDeclsD ds fun us => mkLambdaFVars us (mkConst ``False)
  let some h ← comp? ⟨W, ks, P⟩ | throwError "null"
  mkAppM (if ks.size == 1 then ``Sem.null1 else ``Sem.null2) #[h]
partial def strong? (e : PassEnv) (t : Table) : R (Option Expr) := do
  if let some h ← comp? t then return some h
  let c ← read
  let g := c.g
  let kL := FoSearch.kL; let kC := FoSearch.kC
  let dL ← den (← tyOf kL); let dC ← den (← tyOf kC); let dI ← den (mkConst ``Ty.ind)
  let kLC := mkApp2 (mkConst ``Arg.rel) kL kC
  let raw (P : Expr) : R Expr := do FoSearch.rawIn c kLC P
  let regI (P : Expr → R Expr) : R Expr := withLocalDeclD `x dI fun x => withLocalDeclD `y dI fun y => do
    withLocalDeclD `h (← sameP ind x y) fun h => do
      let r ← put x (.point y h) (← P x)
      let P1 := (← P x).replaceFVar x y
      unless r.P == P1 do unless ← withReducible (isDefEq r.P P1) do throwError "names"
      mkLambdaFVars #[x, y, h] r.pf
  let regF (j : Expr) (P : Expr) : R Expr := do
    let d ← den (← tyOf j)
    withLocalDeclD `c d fun x => withLocalDeclD `d d fun y => do
      withLocalDeclD `h (← sameP j x y) fun h => do
        let ks ← subKinds j
        let T ← withLocalDeclsD (← ks.mapIdxM fun i k => do let ty ← den (← tyOf k); return (Name.mkSimple s!"u{i}", fun _ => pure ty)) fun us => do
          mkLambdaFVars us (← if us.size == 1 then inP ks[0]! y us[0]! else hoP ks[0]! ks[1]! y us[0]! us[1]!)
        let r ← put x (.table ⟨j, ks, T⟩ h) (mkApp P x).headBeta
        let P1 := (mkApp P y).headBeta
        unless r.P == P1 do unless ← withReducible (isDefEq r.P P1) do throwError "names"
        mkLambdaFVars #[x, y, h] r.pf
  let go : R (Option Expr) := do
    match t.args with
    | #[j] =>
      if isInd j then
        let P ← withLocalDeclD `R dL fun Rr => withLocalDeclD `w dC fun w => do
          let b ← withLocalDeclD `x dI fun x => do
            let tab ← withLocalDeclD `u dI fun u => withLocalDeclD `v dI fun v => do
              mkForallFVars #[u, v] (mkApp2 (mkConst ``Iff) (← hoP ind ind Rr u v) (mkAnd (← nearP u x w) (← nearP v x w)))
            return mkApp2 (mkConst ``Exists [1]) dI (← mkLambdaFVars #[x] (mkAnd (mkApp t.P x).headBeta tab))
          mkLambdaFVars #[Rr, w] b
        let hP ← regI fun x => pure (mkApp t.P x).headBeta
        try
          let hf ← raw P
          return some (← mkAppOptM ``Sem.big1 #[c.M, g, e.hU, t.P, hP, hf])
        catch x =>
          if e.hB.isNone then throw x
          let Q ← withLocalDeclD `R dL fun Rr => do
            let b ← withLocalDeclD `x dI fun x => do
              let tab ← withLocalDeclD `u dI fun u => withLocalDeclD `v dI fun v => do
                mkForallFVars #[u, v] (mkApp2 (mkConst ``Iff) (← hoP ind ind Rr u v) (mkAnd (← sameP ind u x) (← sameP ind v x)))
              return mkApp2 (mkConst ``Exists [1]) dI (← mkLambdaFVars #[x] (mkAnd (mkApp t.P x).headBeta tab))
            mkLambdaFVars #[Rr] b
          let some hl ← strong? e ⟨mkApp (mkConst ``Arg.cls) kL, #[kL], Q⟩ | throw x
          return some (← mkAppOptM ``Sem.big1' #[c.M, g, e.hU, t.P, hP, hl])
      else
        let hP ← regF j t.P
        for W in extras j do
          let N ← someP W
          let P ← withLocalDeclD `x (← den (← tyOf W)) fun x => do withLocalDeclD `c (← den (← tyOf j)) fun c => mkLambdaFVars #[x, c] (mkOr (mkApp t.P c).headBeta (mkApp N x).headBeta)
          try
            let hf ← FoSearch.rawIn c (mkApp2 (mkConst ``Arg.rel) W j) P
            return some (← mkAppOptM ``Sem.wide1 #[c.M, g, j, ← tyOf W, N, ← nullOf W, FoSearch.trueRfl, t.P, hP, hf])
          catch x => if (← IO.getEnv "WHY") == some "1" then logInfo m!"wide {W}: {x.toMessageData}"
        let some hB := e.hB | throwError "no further argument serves"
        let isC := j == kC
        unless isC || j == kL do throwError "no further argument serves"
        let k2 := FoSearch.kM
        for W in #[mkApp (mkConst ``Arg.cls) kC, mkApp (mkConst ``Arg.cls) kL] do
          let N ← someP W
          let P ← withLocalDeclD `n (← den (← tyOf k2)) fun n => do withLocalDeclD `x (← den (← tyOf W)) fun x => do
            let b ← withLocalDeclD `c (← den (← tyOf j)) fun c => do
              let like (u : Expr) : R Expr := withLocalDeclD `s dI fun s => withLocalDeclD `t dI fun t => do
                
                let r ← if isC then pure (mkAnd (← inP ind c s) (← inP ind c t)) else hoP ind ind c s t
                mkForallFVars #[s, t] (mkApp2 (mkConst ``Iff) (← hoP ind ind u s t) r)
              let tab ← withLocalDeclD `u dL fun u => withLocalDeclD `v dL fun v => do
                mkForallFVars #[u, v] (mkApp2 (mkConst ``Iff) (← hoP kL kL n u v) (mkAnd (← like u) (← like v)))
              return mkApp2 (mkConst ``Exists [1]) (← den (← tyOf j)) (← mkLambdaFVars #[c] (mkAnd (mkApp t.P c).headBeta tab))
            mkLambdaFVars #[n, x] (mkOr b (mkApp N x).headBeta)
          try
            let hf ← FoSearch.rawIn c (mkApp2 (mkConst ``Arg.rel) k2 W) P
            return some (← mkAppOptM (if isC then ``Sem.tall_fam else ``Sem.tall_rels) #[c.M, g, hB, ← tyOf W, N, ← nullOf W, FoSearch.trueRfl, t.P, hP, hf])
          catch x => if (← IO.getEnv "WHY") == some "1" then logInfo m!"tall {W}: {x.toMessageData}"
        throwError "no further argument serves"
    | #[a, b] =>
      if a == kL && b == kL then
        let some hB := e.hB | return none
        let side (left : Bool) : R Expr := withLocalDeclD `z dL fun z => do
          let P ← withLocalDeclD `x dL fun x => mkLambdaFVars #[x] (if left then mkApp2 t.P x z else mkApp2 t.P z x).headBeta
          lambdaBoundedTelescope (← regF kL P) 3 fun xs b => mkLambdaFVars (xs.push z) b
        let hP ← side true; let hQ ← side false
        let like (u c : Expr) : R Expr := withLocalDeclD `s dI fun s => withLocalDeclD `t dI fun t => do
          mkForallFVars #[s, t] (mkApp2 (mkConst ``Iff) (← hoP ind ind u s t) (← hoP ind ind c s t))
        let k2 := FoSearch.kM
        let Q ← withLocalDeclD `n (← den (← tyOf k2)) fun n => do
          let b ← withLocalDeclD `x dL fun x => do
            let inner ← withLocalDeclD `y dL fun y => do
              let tab ← withLocalDeclD `u dL fun u => withLocalDeclD `v dL fun v => do
                mkForallFVars #[u, v] (mkApp2 (mkConst ``Iff) (← hoP kL kL n u v) (mkAnd (← like u x) (← like v y)))
              return mkApp2 (mkConst ``Exists [1]) dL (← mkLambdaFVars #[y] (mkAnd (mkApp2 t.P x y).headBeta tab))
            return mkApp2 (mkConst ``Exists [1]) dL (← mkLambdaFVars #[x] inner)
          mkLambdaFVars #[n] b
        let some hl ← strong? e ⟨mkApp (mkConst ``Arg.cls) k2, #[k2], Q⟩ | throwError "no class of couples"
        return some (← mkAppOptM ``Sem.tall_rel2 #[c.M, g, hB, t.P, hP, hQ, hl])
      unless isInd a && isInd b do return none
      let P ← withLocalDeclD `R dL fun Rr => withLocalDeclD `w dC fun w => do
        let b ← withLocalDeclD `x dI fun x => do
          let inner ← withLocalDeclD `y dI fun y => do
            let tab ← withLocalDeclD `u dI fun u => withLocalDeclD `v dI fun v => do
              mkForallFVars #[u, v] (mkApp2 (mkConst ``Iff) (← hoP ind ind Rr u v) (mkAnd (← nearP u x w) (← nearP v y w)))
            return mkApp2 (mkConst ``Exists [1]) dI (← mkLambdaFVars #[y] (mkAnd (mkApp2 t.P x y).headBeta tab))
          return mkApp2 (mkConst ``Exists [1]) dI (← mkLambdaFVars #[x] inner)
        mkLambdaFVars #[Rr, w] b
      let side (left : Bool) : R Expr := withLocalDeclD `z dI fun z => do
        let h ← regI fun x => pure (if left then mkApp2 t.P x z else mkApp2 t.P z x).headBeta
        let r ← lambdaBoundedTelescope h 3 fun xs b => mkLambdaFVars (xs.push z) b
        return r
      let hP ← side true; let hQ ← side false
      try
        let hf ← raw P
        return some (← mkAppOptM ``Sem.big2 #[c.M, g, e.hU, t.P, hP, hQ, hf])
      catch x =>
        if e.hB.isNone then throw x
        let Q ← withLocalDeclD `R dL fun Rr => do
          let b ← withLocalDeclD `x dI fun x => do
            let inner ← withLocalDeclD `y dI fun y => do
              let tab ← withLocalDeclD `u dI fun u => withLocalDeclD `v dI fun v => do
                mkForallFVars #[u, v] (mkApp2 (mkConst ``Iff) (← hoP ind ind Rr u v) (mkAnd (← sameP ind u x) (← sameP ind v y)))
              return mkApp2 (mkConst ``Exists [1]) dI (← mkLambdaFVars #[y] (mkAnd (mkApp2 t.P x y).headBeta tab))
            return mkApp2 (mkConst ``Exists [1]) dI (← mkLambdaFVars #[x] inner)
          mkLambdaFVars #[Rr] b
        let some hl ← strong? e ⟨mkApp (mkConst ``Arg.cls) kL, #[kL], Q⟩ | throw x
        return some (← mkAppOptM ``Sem.big2' #[c.M, g, e.hU, t.P, hP, hQ, hl])
    | _ => return none
  try go catch e => do
    if (← IO.getEnv "WHY") == some "1" then logInfo m!"no function for {t.P}: {e.toMessageData}"
    return none
/-- what is said of z in P: that it has a table, and more; or that something w is such that … -/
inductive Said where
  | tab (t : Table) (C R h : Expr)
  | ex (d f h : Expr)
  | or (a b h : Expr)
partial def said (k z : Expr) (args : Array Expr) (P : Expr) : R (Option Said) := do
  let P := P.consumeMData.headBeta
  unless P.containsFVar z.fvarId! do return none
  if P.isForall then
    let some (t, hC) ← table? k z P args | return none
    let C ← t.at_ z
    return some (.tab t C T (← mkAppM ``Put.tab0 #[← mkExpectedTypeHint hC (mkApp2 (mkConst ``Iff) P C)]))
  match P.getAppFnArgs with
  | (``And, #[p, q]) =>
    if let some s ← said k z args p then match s with
      | .tab t C r h => return some (.tab t C (mkAnd r q) (← mkAppM ``Put.tabL #[h, q]))
      | .ex d f h => return some (.ex d (← withLocalDeclD `w d fun w => mkLambdaFVars #[w] (mkAnd (mkApp f w).headBeta q)) (← mkAppM ``Put.exL #[h, q]))
      | .or a b h => return some (.or (mkAnd a q) (mkAnd b q) (← mkAppM ``Put.orL #[h, q]))
    if let some s ← said k z args q then match s with
      | .tab t C r h => return some (.tab t C (mkAnd p r) (← mkAppM ``Put.tabR #[h, p]))
      | .ex d f h => return some (.ex d (← withLocalDeclD `w d fun w => mkLambdaFVars #[w] (mkAnd p (mkApp f w).headBeta)) (← mkAppM ``Put.exR #[h, p]))
      | .or a b h => return some (.or (mkAnd p a) (mkAnd p b) (← mkAppM ``Put.orR #[h, p]))
    return none
  | (``Or, #[p, q]) =>
    if (← said k z args p).isSome && (← said k z args q).isSome then return some (.or p q (mkApp (mkConst ``Iff.refl) P)) else return none
  | (``Exists, #[d, f]) =>
    let ok ← withLocalDeclD `w d fun w => do return (← said k z args (mkApp f w).headBeta).isSome
    if ok then return some (.ex d f (mkApp (mkConst ``Iff.refl) P)) else return none
  | _ => return none
mutual
/-- the same, the values of the table being first simplified by `pass` -/
partial def strongN (e : PassEnv) (t : Table) : R (Option Expr) := do
  let fs ← lettersIn t.P
  let key ← mkLambdaFVars fs t.P
  if let some r := (← e.given.get)[key]? then return r.map fun h => (mkAppN h fs).headBeta
  let r ← strongN' e t
  let r' ← r.mapM fun h => mkLambdaFVars fs h
  e.given.modify (·.insert key r')
  return r
partial def strongN' (e : PassEnv) (t : Table) : R (Option Expr) := do
  if let some h ← comp? t then return some h
  let ds ← t.args.mapM fun j => do den (← tyOf j)
  withLocalDeclsD (ds.mapIdx fun i d => (Name.mkSimple s!"u{i}", fun _ => pure d)) fun us => do
    let P := (mkAppN t.P us).headBeta
    let r ← pass e P
    if r.P == P then return ← strong? e t
    let some h ← strong? e { t with P := ← mkLambdaFVars us r.P } | return none
    let eq ← mkLambdaFVars us r.pf
    let h ← mkAppM (if us.size == 1 then ``Put.conv1 else ``Put.conv2) #[eq, h]
    return some (← mkExpectedTypeHint h (← exTab t))
partial def pass (e : PassEnv) (P : Expr) : R Rd := do
  let P := P.consumeMData.headBeta
  let fs ← lettersIn P
  let key ← mkLambdaFVars fs P
  if let some (Q, h) := (← e.seen.get)[key]? then return ⟨(mkAppN Q fs).headBeta, (mkAppN h fs).headBeta, none⟩
  if (← e.now.get).contains key then return refl P
  e.now.modify (·.insert key)
  let r ← pass' e P
  e.now.modify (·.erase key)
  e.seen.modify (·.insert key (← mkLambdaFVars fs r.P, ← mkLambdaFVars fs r.pf))
  return r
partial def pass' (e : PassEnv) (P : Expr) : R Rd := do
  match P with
  | .forallE n d b _ =>
    if !b.hasLooseBVars then if (← inferType d).isProp then return ← sImp d b (← pass e d) (← pass e b)
    -- `∀ z, H z → G z`
    if d.isAppOfArity ``PStruct.den 2 then
      let k ← FoSearch.kindOfTy d.appArg!
      let args ← subKinds k
      if args.size > 0 then
        let r? ← withLocalDeclD n d fun z => do
          let b := b.instantiate1 z
          unless b.isArrow do return none
          let H := b.bindingDomain!; let G := b.bindingBody!
          unless (← inferType H).isProp do return none
          match ← said k z args H with
          | some (.or a b h) =>
            let lam (x : Expr) := mkLambdaFVars #[z] x
            return some (mkAnd (← mkForallFVars #[z] (← mkArrow a G)) (← mkForallFVars #[z] (← mkArrow b G)),
              ← mkAppOptM ``Put.orAll #[none, ← lam H, ← lam G, ← lam a, ← lam b, ← lam h])
          | some (.ex d' f h) =>
            let F ← withLocalDeclD `w d' fun w => mkLambdaFVars #[z, w] (mkApp f w).headBeta
            let Q ← withLocalDeclD `w d' fun w => do mkForallFVars #[w, z] (← mkArrow (mkApp f w).headBeta G)
            return some (Q, ← mkAppOptM ``Put.swapAll #[none, none, ← mkLambdaFVars #[z] H, ← mkLambdaFVars #[z] G, F, ← mkLambdaFVars #[z] h])
          | some (.tab t C r h) =>
            let some ht ← strongN e t | return none
            try
              let (R', hk) ← withLocalDeclD `hz C fun hz => do
                let s ← put z (.table t hz) (← mkArrow r G)
                return (s.P, ← mkLambdaFVars #[z, hz] s.pf)
              if R'.containsFVar z.fvarId! then return none
              return some (R', ← mkAppOptM ``Put.allTab #[none, ← mkLambdaFVars #[z] H, ← mkLambdaFVars #[z] C, ← mkLambdaFVars #[z] r, ← mkLambdaFVars #[z] G, R', ← mkLambdaFVars #[z] h, hk, ht])
            catch _ => return none
          | none => return none
        if let some (Q, h) := r? then return ← via h (← pass e Q)
    let r ← sAll d (fun x => pass e (b.instantiate1 x)) n
    if r.P == P then return r else let r ← point r; via r.pf (← pass e r.P)
  | _ =>
  match P.getAppFnArgs with
  | (``And, #[p, q]) => sAnd p q (← pass e p) (← pass e q)
  | (``Or, #[p, q]) => sOr p q (← pass e p) (← pass e q)
  | (``Not, #[p]) => sNot (← pass e p)
  | (``Iff, #[p, q]) => sIff (← pass e p) (← pass e q)
  | (``Exists, #[d, f]) =>
    if d.isAppOfArity ``PStruct.den 2 then
      let k ← FoSearch.kindOfTy d.appArg!
      let args ← subKinds k
      if args.size > 0 then
        let r? ← withLocalDeclD `z d fun z => do
          let B := (mkApp f z).headBeta
          if B.isAppOf ``Exists then
            let r ← pass e B
            if r.P != B then
              return some (mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[z] r.P), ← mkAppM ``exists_congr #[← mkLambdaFVars #[z] r.pf])
          match ← said k z args B with
          | some (.or a b h) =>
            let ex (x : Expr) : R Expr := do return mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[z] x)
            return some (mkOr (← ex a) (← ex b), ← mkAppOptM ``Put.orEx #[none, f, ← mkLambdaFVars #[z] a, ← mkLambdaFVars #[z] b, ← mkLambdaFVars #[z] h])
          | some (.ex d' f' h) =>
            let F ← withLocalDeclD `w d' fun w => mkLambdaFVars #[z, w] (mkApp f' w).headBeta
            let Q ← withLocalDeclD `w d' fun w => do
              return mkApp2 (mkConst ``Exists [1]) d' (← mkLambdaFVars #[w] (mkApp2 (mkConst ``Exists [1]) d (← mkLambdaFVars #[z] (mkApp f' w).headBeta)))
            return some (Q, ← mkAppOptM ``Put.swapEx #[none, none, f, F, ← mkLambdaFVars #[z] h])
          | some (.tab t C r h) =>
            let some ht ← strongN e t | return none
            try
              let (R', hk) ← withLocalDeclD `hz C fun hz => do
                let s ← put z (.table t hz) r
                return (s.P, ← mkLambdaFVars #[z, hz] s.pf)
              if R'.containsFVar z.fvarId! then return none
              return some (R', ← mkAppOptM ``Put.exTab #[none, f, ← mkLambdaFVars #[z] C, ← mkLambdaFVars #[z] r, R', ← mkLambdaFVars #[z] h, hk, ht])
            catch _ => return none
          | none => return none
        if let some (Q, h) := r? then return ← via h (← pass e Q)
    let r ← sEx d (fun x => pass e (mkApp f x).headBeta) (if f.isLambda then f.bindingName! else `x)
    if r.P == P then return r else let r ← point r; via r.pf (← pass e r.P)
  | _ => return refl P
end
/-- `holds q` by the tactics t, from what q comes to when the parts that say that something is given are put away -/
def solveS (M g hU : Expr) (hB : Option Expr) (c : Case) (q : Expr) (t : Tacs) : TermElabM Expr := do
  let r ← readIn M g c q
  let env : PassEnv := { hU, hB, seen := ← IO.mkRef {}, given := ← IO.mkRef {}, now := ← IO.mkRef {} }
  let (r', _) ← ((do via r.pf (← pass env r.P) : R Rd).run (c.ctx M g)).run {}
  let h ← if r'.P.isConstOf ``True then pure (mkConst ``trivial) else byTactics r'.P t
  mkAppM ``Iff.mpr #[r'.pf, h]
/-! ### The propositions of ✱37 and ✱38
  ✱38 is about any double function x ♀ y. Here x ♀ y is taken to be x, then y, then one individual c; `op` says which. That there are no other cases is proved
  only under the hypotheses of `shape_thm` (PM/WithoutRed/Renaming.lean) on the letters and on putting one for another. In ✱37 the letters of the library are for functions, and predicative ones are put for them. -/
partial def lettersA {α : Type} (op : Nat) (V S inst ty : Expr) (xs vals : Array Expr) (k : Array Expr → Array Expr → Expr → MetaM α) : MetaM α := do
  let .forallE n d b _ := ty | letters V S inst ty xs vals k
  let go (v : Expr) (xs : Array Expr) := do lettersA op V S inst (← Core.betaReduce (b.instantiate1 v)) xs (vals.push v) k
  if d.isAppOf ``PM.Reducibility then return ← go inst xs
  if d.isConstOf ``Arg then return ← go ind xs
  if d.isConstOf ``Ty then return ← go (mkConst ``Ty.ind) xs
  let vi := mkApp V (mkConst ``Ty.ind); let qf := mkApp (mkConst ``QF) V
  let I := mkConst ``Ty.ind; let K := mkApp (mkConst ``Ty.pred1) I
  let two (τ : Expr) (f : Name) : MetaM α := withLocalDeclD n (mkApp V τ) fun φ => do go (← mkAppM f #[φ]) (xs.push φ)
  if d.isArrow then
    let a := d.bindingDomain!; let r := d.bindingBody!
    if a.isAppOf ``Arg.Sym && r.isArrow && r.bindingBody!.isAppOf ``Arg.Sym then
      let D := a
      let f (z : Expr → Expr → Expr) : MetaM Expr := withLocalDeclD `x D fun x => withLocalDeclD `y D fun y => mkLambdaFVars #[x, y] (z x y)
      match op with
      | 1 => return ← go (← f fun x _ => x) xs
      | 2 => return ← go (← f fun _ y => y) xs
      | _ => return ← withLocalDeclD `c vi fun c => do go (← f fun _ _ => c) (xs.push c)
    let cl := Expr.forallE `x vi qf .default
    if a == vi && r == qf then return ← two K ``PM.QF.pf
    if a == vi && r.isArrow then
      if r.bindingDomain! == vi && r.bindingBody! == qf then return ← two (mkApp2 (mkConst ``Ty.pred2) I I) ``PM.QF.pf2
      if r.bindingDomain! == cl && r.bindingBody! == qf then return ← two (mkApp2 (mkConst ``Ty.pred2) I K) ``PM.QF.relICApp
    if a == cl && r == qf then return ← two (mkApp (mkConst ``Ty.pred1) K) ``PM.QF.clsApp
  if ← Meta.isProp d then return ← go (mkApp2 (mkConst ``lcProof) d (mkConst ``True)) xs
  letters V S inst ty xs vals k
def propositionA {α : Type} (op : Nat) (c : Name) (V : Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  if op == 0 then return ← propositionOf c V k
  if op == 5 then
    -- a formula of ours, with letters for predicative functions
    return ← forallTelescope (← instantiateForall (← getConstInfo c).type #[V]) fun xs _ => do
      let some p ← unfoldDefinition? (mkAppN (mkConst c) (#[V] ++ xs)) | throwError "{c}"
      k xs p.headBeta
  withLocalDeclD `S (mkApp (mkConst ``Sys) V) fun S => withLocalDeclD `inst (mkApp2 (mkConst ``Reducibility) V S) fun inst => do
    let ty ← instantiateForall (← getConstInfo c).type #[V, S]
    lettersA op V S inst ty #[] #[] fun xs _ p => do
      unless p.isAppOf ``QThm do throwError "no assertion: {p}"
      k xs p.appArg!.headBeta
def propositionAT {α : Type} (op : Nat) (c : Name) (V : Expr) (k : Array Expr → Expr → TermElabM α) : TermElabM α := map2MetaM (fun k => propositionA op c V k) k
/-- the part of a proposition to which a path leads: l and r say which of two joined by "and"; d, that of a description only that there is what it describes is meant -/
def linkP : List Char → Expr → MetaM Expr
  | [], p => return p
  | 'd' :: cs, p => do
    let (``QF.symDesc, #[V, k, f, _]) := p.getAppFnArgs | throwError "no description"
    linkP cs (mkApp3 (mkConst ``QF.symE) V k f)
  | c :: cs, p => do
    let (``QF.and, #[_, a, b]) := p.getAppFnArgs | throwError "no conjunction"
    if c == 'l' then linkP cs a else linkP cs b
def bothProof (c : Name) (two : Bool) (t : Tacs) (op : Nat := 0) (path : List Char := []) : TermElabM (Expr × Expr) := withSystem fun V S hS =>
  propositionAT op c V fun xs p => do
    let p ← linkP path p
    let prem (V : Expr) := let u := mkApp (mkConst ``PM.WithoutRed.HU) V; if two then mkApp3 (mkConst ``QF.and) V u (mkApp (mkConst ``PM.WithoutRed.HB) V) else u
    let p' := mkApp3 (mkConst ``QF.imp) V (prem V) p
    let pf ← FromModels.deriveAt V S hS p' fun M g => do
      let q ← propositionA op c (mkApp (mkConst ``PStruct.den) M) fun ys p => return (← linkP path p).replaceFVars ys xs
      let V' := mkApp (mkConst ``PStruct.den) M
      let hol (q : Expr) := mkApp2 (mkConst ``PStruct.holds) M q
      let f ← withLocalDeclD `h (hol (prem V')) fun h => do
        let u := mkApp (mkConst ``PM.WithoutRed.HU) V'; let b := mkApp (mkConst ``PM.WithoutRed.HB) V'
        let (h1, h2?) ← if two then do
            let a ← mkAppM ``Iff.mp #[← mkAppOptM ``Read.and #[M, u, b], h]
            pure (← mkAppM ``And.left #[a], some (← mkAppM ``And.right #[a]))
          else pure (h, none)
        let read (q h ty : Expr) : TermElabM Expr := do let r ← readIn M g (.no (mkConst ``True)) q; mkExpectedTypeHint (← mkAppM ``Iff.mp #[r.pf, h]) ty
        let tU := mkApp (mkConst ``Sem.sumU) M; let tB := mkApp (mkConst ``Sem.sumB) M
        let pU ← read u h1 tU
        let body (hU : Expr) (extra : Array Expr) : TermElabM Expr := do
          let idt ← mkAppM ``Sem.idt_of_sums #[g, hU]
          withLocalDeclD `i (mkApp2 (mkConst ``PStruct.den) M (mkApp2 (mkConst ``Ty.pred2) letterI letterI)) fun i => do
            withLocalDeclD `hi (← hiType M i) fun hi => do
              let b ← mkLambdaFVars #[i, hi] (← solveS M g hU extra[1]? (.yes i hi) q t)
              mkLambdaFVars extra (← exElim M (hol q) idt b)
        let inner ← withLocalDeclD `hU tU fun hU => do
          match h2? with
          | none => return mkApp (← body hU #[hU]) pU
          | some h2 => withLocalDeclD `hB tB fun hB => do return mkApp2 (← body hU #[hU, hB]) pU (← read b h2 tB)
        mkLambdaFVars #[h] inner
      mkAppM ``Iff.mpr #[← mkAppOptM ``Read.imp #[M, prem V', q], f]
    return (← mkForallFVars xs (← thm S p'), ← mkLambdaFVars xs pf)
end SymbolReader
set_option hygiene false in
/-- the sums and products at hand, and what is known of identity -/
macro "sums!" : tactic => `(tactic| (
  have sc := PM.WithoutRed.Sem.sum_cls ‹PM.WithoutRed.Good _› ‹PM.WithoutRed.Sem.sumU _›
  have pc := PM.WithoutRed.Sem.prod_cls ‹PM.WithoutRed.Good _› ‹PM.WithoutRed.Sem.sumU _›
  have pr := PM.WithoutRed.Sem.prod_rel ‹PM.WithoutRed.Good _› ‹PM.WithoutRed.Sem.sumU _›))
/-- the sums and products, and then first-order logic -/
macro "fos" : tactic => `(tactic| (facts; first | grind | fo_search 2))
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed SymbolReader
def bothCmd (cs : Array (TSyntax `ident)) (two : Bool) (t : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq)) : CommandElabM Unit := do
  let d ← `(tacticSeq| fos)
  for c in cs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
    let nn := Name.mkStr `PM.WithoutRed s!"{if two then "both" else "sum"}_{number n}"
    big do
      try record nn (← bothProof n two (t.getD d)) s!"{star n} follows if the sums of classes of relations between individuals {if two then "and of relations between those " else ""}are given."
      catch e => logErrorAt c m!"{n}: {e.toMessageData}"
/-- `by_link c n i t`: equation i of the n alone -/
elab "by_link " c:ident n:num i:num t:(byProof)? : command => do
  let d ← match t with | some s => pure (⟨s.raw[1]⟩ : TSyntax ``Lean.Parser.Tactic.tacticSeq) | none => `(tacticSeq| fos)
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let n := n.getNat; let i := i.getNat
  let path := List.replicate (n - i) 'l' ++ (if i == 1 then [] else ['r'])
  big do
    try record (Name.mkStr `PM.WithoutRed s!"both_{number k}_link_{i}") (← bothProof k true d 0 path) s!"Equation {i} of {star k} follows if the sums of classes of relations between individuals and of relations between those are given."
    catch e => logErrorAt c m!"{k}, {i}: {e.toMessageData}"
/-- `join_links c n`: the proposition c from its n equations, `((A and B) and C) and …` -/
elab "join_links " c:ident n:num : command => do
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let nm (i : Nat) := Name.mkStr `PM.WithoutRed s!"both_{number k}_link_{i}"
  let n := n.getNat
  big do
    let r ← withSystem fun V S hS => propositionAT 0 k V fun xs p => do
      let a := mkApp3 (mkConst ``QF.and) V (mkApp (mkConst ``PM.WithoutRed.HU) V) (mkApp (mkConst ``PM.WithoutRed.HB) V)
      let mut pf := mkAppN (mkConst (nm 1)) (#[V, S, hS] ++ xs)
      for i in [2:n+1] do pf ← mkAppM ``PM.qcomp #[pf, mkAppN (mkConst (nm i)) (#[V, S, hS] ++ xs)]
      return (← mkForallFVars xs (← thm S (mkApp3 (mkConst ``QF.imp) V a p)), ← mkLambdaFVars xs pf)
    record (Name.mkStr `PM.WithoutRed s!"both_{number k}") r s!"{star k} follows if the sums of classes of relations between individuals and of relations between those are given."
/-- `by_sums_op c n`: the same for a proposition of ✱38, x ♀ y being x (1), or y (2), or an individual c (3); and for one of ✱37 (4) -/
elab "by_sums_op " c:ident n:num t:(byProof)? : command => do
  let d ← match t with | some s => pure (⟨s.raw[1]⟩ : TSyntax ``Lean.Parser.Tactic.tacticSeq) | none => `(tacticSeq| fos)
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let suffix := match n.getNat with | 1 => "_x" | 2 => "_y" | 3 => "_c" | _ => ""
  big do
    try record (Name.mkStr `PM.WithoutRed s!"sum_{number k}{suffix}") (← bothProof k false d n.getNat) s!"{star k} follows if the sums of classes of relations between individuals are given."
    catch e => logErrorAt c m!"{k}: {e.toMessageData}"
/-- `given_by_sums c by t`: the formula c, a definition, from `HU` and `HB` -/
elab "given_by_sums " c:ident t:(byProof)? : command => do
  let d ← match t with | some s => pure (⟨s.raw[1]⟩ : TSyntax ``Lean.Parser.Tactic.tacticSeq) | none => `(tacticSeq| fos)
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  big do
    try record (k.appendAfter "_of_sums") (← bothProof k true d 5) "If the sums of classes of relations between individuals and of relations between those are given, it holds."
    catch e => logErrorAt c m!"{k}: {e.toMessageData}"
elab "by_two_sums " cs:(ppSpace ident)+ t:(byProof)? : command => bothCmd cs true (t.map fun s => ⟨s.raw[1]⟩)
elab "by_sums " cs:(ppSpace ident)+ t:(byProof)? : command => bothCmd cs false (t.map fun s => ⟨s.raw[1]⟩)
end FoSearch

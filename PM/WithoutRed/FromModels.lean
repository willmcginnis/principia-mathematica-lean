import PM.WithoutRed.Tableau
import PM.Star38
/-!
  Meta code that turns a proof about structures into a derivation (docs/REDUCIBILITY_MAP_RELATIONS.md).

  A structure whose functions have propositions of Lean for values (`PStruct`, PM/WithoutRed/Struct.lean) may have the letters V themselves for its values. Let `Good M` say that
  each formula that the third reading grants has in M a predicative function with its values. Suppose that p is proved to be true in every such M, by a proof of
  predicate logic: with the connectives, the quantifiers over letters, the excluded middle and what `Good` says, and nothing else. Then the steps of that proof are steps
  that ✱1 to ✱11 allow, one by one, and `derive` makes of the proof term a term of `QThm S p`, for any system S that grants as much. Nothing is asked of the program: what it returns is
  a derivation, and Lean's kernel checks it. A proof about structures may use the excluded middle of Lean; the derivation has ✱2·11 in its place, and no axiom of Lean.
-/
namespace PM
namespace WithoutRed
open QF
/-! ## The steps, under a hypothesis G -/
namespace Step
variable {V : Ty → Type} {S : Sys V}
theorem weak {p : QF V} (G : QF V) (h : QThm S p) : QThm S (imp G p) := QThm.mp h (QL.t2_02 _ _)
theorem hyp (G p : QF V) : QThm S (imp (QF.and p G) p) := QL.t3_26 _ _
theorem skip (p : QF V) {G q : QF V} (h : QThm S (imp G q)) : QThm S (imp (QF.and p G) q) := qsyl (QL.t3_27 _ _) h
theorem abs {G p q : QF V} (h : QThm S (imp (QF.and p G) q)) : QThm S (imp G (imp p q)) :=
  QThm.mp (QThm.mp h (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)
theorem app {G p q : QF V} (h : QThm S (imp G (imp p q))) (k : QThm S (imp G p)) : QThm S (imp G q) := QThm.mp k (QThm.mp h (QL.t2_77 _ _ _))
theorem absN {G p : QF V} (h : QThm S (imp (QF.and p G) Fm)) : QThm S (imp G (.neg p)) :=
  qsyl (abs h) (byLogic% 1000 : QThm S (imp (imp p Fm) (.neg p)))
theorem appN {G p : QF V} (h : QThm S (imp G (.neg p))) (k : QThm S (imp G p)) : QThm S (imp G Fm) :=
  app (qsyl h (byLogic% 1000 : QThm S (imp (.neg p) (imp p Fm)))) k
theorem andI {G p q : QF V} (h : QThm S (imp G p)) (k : QThm S (imp G q)) : QThm S (imp G (QF.and p q)) := qcomp h k
theorem andL {G p q : QF V} (h : QThm S (imp G (QF.and p q))) : QThm S (imp G p) := qsyl h (QL.t3_26 _ _)
theorem andR {G p q : QF V} (h : QThm S (imp G (QF.and p q))) : QThm S (imp G q) := qsyl h (QL.t3_27 _ _)
theorem orL {G p : QF V} (q : QF V) (h : QThm S (imp G p)) : QThm S (imp G (.or p q)) := qsyl h (QL.t2_2 _ _)
theorem orR {G q : QF V} (p : QF V) (h : QThm S (imp G q)) : QThm S (imp G (.or p q)) := qsyl h (QThm.add _ _)
theorem orE {G p q r : QF V} (h : QThm S (imp G (.or p q))) (k1 : QThm S (imp G (imp p r))) (k2 : QThm S (imp G (imp q r))) : QThm S (imp G r) :=
  app (app (app (weak G (byLogic% 1000 : QThm S (imp (.or p q) (imp (imp p r) (imp (imp q r) r))))) h) k1) k2
theorem falseE {G : QF V} (r : QF V) (h : QThm S (imp G Fm)) : QThm S (imp G r) := qsyl h (byLogic% 1000 : QThm S (imp Fm r))
theorem trueI (G : QF V) : QThm S (imp G T) := weak G T_thm
theorem em (G p : QF V) : QThm S (imp G (.or p (.neg p))) := weak G (QL.t2_11 p)
theorem allI {G : QF V} {τ : Ty} {q : V τ → QF V} (h : ∀ x, QThm S (imp G (q x))) : QThm S (imp G (.all q)) := q10_11_21 h
theorem allE {G : QF V} {τ : Ty} {q : V τ → QF V} (h : QThm S (imp G (.all q))) (x : V τ) : QThm S (imp G (q x)) := qsyl h (q10_1 q x)
theorem exI {G : QF V} {τ : Ty} (q : V τ → QF V) (x : V τ) (h : QThm S (imp G (q x))) : QThm S (imp G (ex q)) := qsyl h (q10_24 q x)
theorem exE {G : QF V} {τ : Ty} {q : V τ → QF V} {r : QF V} (h : QThm S (imp G (ex q))) (k : QThm S (imp G (.all fun x => imp (q x) r))) : QThm S (imp G r) :=
  app (qsyl k (qiffMp (q10_23 q r))) h
theorem stable {G p : QF V} (h : QThm S (imp G (.neg (.neg p)))) : QThm S (imp G p) := qsyl h (QL.t2_14 _)
theorem contra {G p : QF V} (h : QThm S (imp G (imp (.neg p) Fm))) : QThm S (imp G p) := qsyl h (byLogic% 1000 : QThm S (imp (imp (.neg p) Fm) p))
/-! equivalences -/
theorem eRefl (G p : QF V) : QThm S (imp G (iff p p)) := weak G (QL.t4_2 p)
theorem eSymm {G p q : QF V} (h : QThm S (imp G (iff p q))) : QThm S (imp G (iff q p)) := andI (andR h) (andL h)
theorem eTrans {G p q r : QF V} (h : QThm S (imp G (iff p q))) (k : QThm S (imp G (iff q r))) : QThm S (imp G (iff p r)) :=
  app (app (weak G (byLogic% 1000 : QThm S (imp (iff p q) (imp (iff q r) (iff p r))))) h) k
theorem eNeg {G p q : QF V} (h : QThm S (imp G (iff p q))) : QThm S (imp G (iff (.neg p) (.neg q))) :=
  qsyl h (byLogic% 1000 : QThm S (imp (iff p q) (iff (.neg p) (.neg q))))
theorem eOr {G p q p' q' : QF V} (h : QThm S (imp G (iff p p'))) (k : QThm S (imp G (iff q q'))) : QThm S (imp G (iff (.or p q) (.or p' q'))) :=
  app (app (weak G (byLogic% 1000 : QThm S (imp (iff p p') (imp (iff q q') (iff (.or p q) (.or p' q')))))) h) k
theorem eImp {G p q p' q' : QF V} (h : QThm S (imp G (iff p p'))) (k : QThm S (imp G (iff q q'))) : QThm S (imp G (iff (imp p q) (imp p' q'))) := eOr (eNeg h) k
theorem eAnd {G p q p' q' : QF V} (h : QThm S (imp G (iff p p'))) (k : QThm S (imp G (iff q q'))) : QThm S (imp G (iff (QF.and p q) (QF.and p' q'))) :=
  eNeg (eOr (eNeg h) (eNeg k))
theorem eIff {G p q p' q' : QF V} (h : QThm S (imp G (iff p p'))) (k : QThm S (imp G (iff q q'))) : QThm S (imp G (iff (iff p q) (iff p' q'))) :=
  eAnd (eImp h k) (eImp k h)
theorem eAll {G : QF V} {τ : Ty} {q q' : V τ → QF V} (h : ∀ x, QThm S (imp G (iff (q x) (q' x)))) : QThm S (imp G (iff (.all q) (.all q'))) :=
  qsyl (q10_11_21 h) (q10_271 q q')
theorem eEx {G : QF V} {τ : Ty} {q q' : V τ → QF V} (h : ∀ x, QThm S (imp G (iff (q x) (q' x)))) : QThm S (imp G (iff (ex q) (ex q'))) :=
  qsyl (q10_11_21 h) (q10_281 q q')
theorem eMp {G p q : QF V} (h : QThm S (imp G (iff p q))) (k : QThm S (imp G p)) : QThm S (imp G q) := app (andL h) k
/-- a negation, written `∼p`, and as `p ⊃ F` -/
theorem negImp (G p : QF V) : QThm S (imp G (iff (.neg p) (imp p Fm))) := weak G (byLogic% 1000)
theorem impNeg (G p : QF V) : QThm S (imp G (iff (imp p Fm) (.neg p))) := weak G (byLogic% 1000)
theorem close {p : QF V} (h : QThm S (imp T p)) : QThm S p := QThm.mp T_thm h
/-- the hypothesis H put for T -/
theorem closeH {H p : QF V} (h : QThm S (imp (QF.and H T) p)) : QThm S (imp H p) := qsyl (qcomp (QL.t2_08 _) (weak H T_thm)) h
end Step

/-- Each formula that the third reading grants has the values of a predicative function in M. -/
structure Good (M : PStruct) : Prop where
  c1 : ∀ {a : Ty} (A : Frm M.den [a]), A.ok (Apparent.presupposed.at_ a) a.ord = true → M.holds (ex fun f : M.den (Ty.pred1 a) => fiff (fun x => A.den (x, ())) fun x => .app1 f x)
  c2 : ∀ {a b : Ty} (A : Frm M.den [a, b]), A.ok (fun τ => Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ b τ) (max a.ord b.ord) = true →
    M.holds (ex fun f : M.den (Ty.pred2 a b) => .all fun x => .all fun y => iff (A.den (x, y, ())) (.app2 f x y))
theorem rep1_good {V : Ty → Type} {S : Sys V} {a : Ty} (hS : Presupposes .presupposed S) (A : Frm V [a]) (h : A.ok (Apparent.presupposed.at_ a) a.ord = true) :
    QThm S (ex fun f : V (Ty.pred1 a) => fiff (fun x => A.den (x, ())) fun x => .app1 f x) := rep1_frm hS A h
theorem rep2_good {V : Ty → Type} {S : Sys V} {a b : Ty} (hS : Presupposes .presupposed S) (A : Frm V [a, b])
    (h : A.ok (fun τ => Apparent.presupposed.at_ a τ || Apparent.presupposed.at_ b τ) (max a.ord b.ord) = true) :
    QThm S (ex fun f : V (Ty.pred2 a b) => .all fun x => .all fun y => iff (A.den (x, y, ())) (.app2 f x y)) := rep2_frm hS A h
/-! What a formula comes to in a structure, with the excluded middle of Lean. Both sides of each are read as one formula. -/
namespace Read
variable {M : PStruct}
theorem imp {p q : QF M.den} : M.holds (QF.imp p q) ↔ (M.holds p → M.holds q) := M.holds_imp
theorem and {p q : QF M.den} : M.holds (QF.and p q) ↔ (M.holds p ∧ M.holds q) := M.holds_and
theorem iff {p q : QF M.den} : M.holds (QF.iff p q) ↔ (M.holds p ↔ M.holds q) := M.holds_iff
theorem neg {p : QF M.den} : M.holds (.neg p) ↔ ¬ M.holds p := Iff.rfl
theorem or {p q : QF M.den} : M.holds (.or p q) ↔ (M.holds p ∨ M.holds q) :=
  ⟨fun h => Classical.byContradiction fun c => h ⟨fun x => c (.inl x), fun x => c (.inr x)⟩, fun h c => h.elim c.1 c.2⟩
theorem all {τ : Ty} {φ : M.den τ → QF M.den} : M.holds (.all φ) ↔ ∀ x, M.holds (φ x) := Iff.rfl
theorem ex {τ : Ty} {φ : M.den τ → QF M.den} : M.holds (QF.ex φ) ↔ ∃ x, M.holds (φ x) := M.holds_ex.trans Classical.not_not
theorem app1 {a : Ty} {k : Nat} {f : M.den (.fn1 a k)} {x : M.den a} : M.holds (.app1 f x) ↔ M.ap1 f x := Classical.not_not
theorem app2 {a b : Ty} {k : Nat} {f : M.den (.fn2 a b k)} {x : M.den a} {y : M.den b} : M.holds (.app2 f x y) ↔ M.ap2 f x y := Classical.not_not
end Read
/-- the structure whose values are letters -/
@[reducible] def ofLetters (V : Ty → Type) (ap1 : {a : Ty} → {k : Nat} → V (.fn1 a k) → V a → Prop) (ap2 : {a b : Ty} → {k : Nat} → V (.fn2 a b k) → V a → V b → Prop) : PStruct :=
  ⟨V, ap1, ap2⟩
end WithoutRed
end PM

namespace FromModels
open Lean Meta Elab PM PM.WithoutRed
structure Ctx where
  V : Expr
  S : Expr
  /-- the structure, and the proof that it is good, which stand for S and for `hS : Presupposes .presupposed S` -/
  M : Expr
  g : Expr
  ap1 : Expr
  ap2 : Expr
  hS : Expr
  /-- hypotheses, the last first -/
  hyps : List (FVarId × Expr) := []
  G : Expr
  /-- variables for propositions, or for functions with propositions for values, and the variables for formulas that stand for them -/
  preds : List (FVarId × Expr) := []
structure St where
  memo : Std.HashMap (Expr × Expr) Expr := {}
  /-- propositions that have been read, with their formulas -/
  read : Std.HashMap Expr Expr := {}
  /-- lemmas of Lean for which no derivation was found at once -/
  hard : NameSet := {}
abbrev M := ReaderT Ctx (StateRefT St MetaM)
def con (n : Name) (as : Array Expr) : M Expr := do return mkAppN (mkConst n) (#[(← read).V] ++ as)
def stp (n : Name) (as : Array Expr) : M Expr := do let c ← read; return mkAppN (mkConst (`PM.WithoutRed.Step ++ n)) (#[c.V, c.S] ++ as)
def tT : M Expr := con ``PM.WithoutRed.T #[]
def tF : M Expr := con ``PM.WithoutRed.Fm #[]
/-- τ, if t is the type of the letters of τ -/
def letter? (t : Expr) : M (Option Expr) := do
  let V := (← read).V
  let rec go (t : Expr) (n : Nat) : MetaM (Option Expr) := do
    let t := t.consumeMData.headBeta
    if t.isApp && t.appFn! == V then return some t.appArg!
    match n with
    | 0 => return none
    | n + 1 => if let some t' ← (do let t' ← whnfCore t; if t' != t then return some t' else unfoldDefinition? t) then go t' n else return none
  go t 20
def isProp' (t : Expr) : MetaM Bool := do return (← whnfR (← inferType t)).isProp
/-- the conclusion b of `d → b`, or `∀ h : d, b` where b does not depend on h, if d is a proposition -/
def arrow? (n : Name) (d b : Expr) : MetaM (Option Expr) := do
  unless ← isProp' d do return none
  unless b.hasLooseBVars do return some b
  withLocalDeclD n d fun h => do
    let b ← Core.betaReduce (b.instantiate1 h)
    if b.containsFVar h.fvarId! then throwError "a proposition on a proof: {b}"
    return some b
mutual
/-- the formula that a proposition of Lean is read as; the same proposition stands at many steps of a proof, and is read once -/
partial def fm (P : Expr) : M Expr := do
  let P := P.consumeMData.headBeta
  if let some q := (← get).read[P]? then return q
  let q ← fm' P
  modify fun s => { s with read := s.read.insert P q }
  return q
partial def fm' (P : Expr) : M Expr := do
  match P with
  | .forallE n d b bi =>
    if d.isAppOf ``Good then return ← fm (b.instantiate1 (← read).g)
    if let some b ← arrow? n d b then
      let p ← fm d
      if b.consumeMData.isConstOf ``False then return ← con ``QF.neg #[p]
      return ← con ``QF.imp #[p, ← fm b]
    let some τ ← letter? d | throwError "not a letter: {d}"
    withLocalDecl n bi d fun x => do
      if (← read).V == (← read).V then
        return ← con ``QF.all #[τ, ← mkLambdaFVars #[x] (← fm (b.instantiate1 x))]
      throwError ""
  | _ =>
  if let .fvar x := P.getAppFn then if let some p := (← read).preds.lookup x then return (mkAppN p P.getAppArgs).headBeta
  if P.getAppFn == (← read).ap1 && P.getAppNumArgs == 4 then return ← con ``QF.app1 P.getAppArgs
  if P.getAppFn == (← read).ap2 && P.getAppNumArgs == 6 then return ← con ``QF.app2 P.getAppArgs
  match P.getAppFnArgs with
  | (``And, #[p, q]) => con ``QF.and #[← fm p, ← fm q]
  | (``Or, #[p, q]) => con ``QF.or #[← fm p, ← fm q]
  | (``Iff, #[p, q]) => con ``QF.iff #[← fm p, ← fm q]
  | (``Not, #[p]) => con ``QF.neg #[← fm p]
  | (``True, _) => tT
  | (``Nonempty, #[p]) => if ← isProp' p then fm p else throwError "no formula: {P}"
  | (``False, _) => tF
  | (``Exists, #[d, f]) =>
    let some τ ← letter? d | throwError "not a letter: {d}"
    withLocalDeclD `x d fun x => do con ``QF.ex #[τ, ← mkLambdaFVars #[x] (← fm (mkApp f x))]
  | (``PM.WithoutRed.PStruct.holds, #[_, q]) => return q
  | (``PM.WithoutRed.PStruct.ap1, #[_, a, k, f, x]) => con ``QF.app1 #[a, k, f, x]
  | (``PM.WithoutRed.PStruct.ap2, #[_, a, b, k, f, x, y]) => con ``QF.app2 #[a, b, k, f, x, y]
  | (``Eq, #[α, p, q]) =>
    if α.isProp then return ← con ``QF.iff #[← fm p, ← fm q]
    let α ← whnfR α
    if α.isForall then
      return ← fm (← withLocalDeclD `x α.bindingDomain! fun x => do mkForallFVars #[x] (← mkEq (mkApp p x).headBeta (mkApp q x).headBeta))
    if ← isDefEq p q then return ← tT
    throwError "an equation: {P}"
  | _ =>
    let P' ← whnfCore P
    if P' != P then return ← fm P'
    let some P' ← unfoldDefinition? P | throwError "no formula: {P}"
    fm P'
end
def withHyp {α} (h : Expr) (p : Expr) (k : M α) : M α := do
  let G ← con ``QF.and #[p, (← read).G]
  withReader (fun c => { c with hyps := (h.fvarId!, p) :: c.hyps, G }) k
/-- `imp G p` for a hypothesis -/
def fromHyp (h : FVarId) : M (Option Expr) := do
  let c ← read
  let rec go : List (FVarId × Expr) → Expr → M (Option Expr)
    | [], _ => return none
    | (h', p) :: hs, G => do
      let G' := G.appArg!
      if h' == h then return some (← stp `hyp #[G', p])
      let some k ← go hs G' | return none
      let some (_, q) := hs.find? (·.1 == h) | return none
      return some (← stp `skip #[p, G', q, k])
  go c.hyps c.G
/-- something put for a hole in a context: the hole, the two sides, and a proof that they are equivalent where they are propositions; for functions the proof takes the arguments -/
structure Hole where
  x : Expr
  a : Expr
  b : Expr
  pf : List (Expr × Expr × Option Expr) → M Expr
def sides (hs : List Hole) (P : Expr) : MetaM (Expr × Expr) := do
  let xs := hs.toArray.map (·.x)
  let P ← instantiateMVars P
  return ((P.replaceFVars xs (hs.toArray.map (·.a))).headBeta, (P.replaceFVars xs (hs.toArray.map (·.b))).headBeta)
/-- a proposition brought to the form of a conjunction or an equivalence -/
partial def toStruct (P : Expr) : MetaM Expr := do
  let P := P.consumeMData.headBeta
  if P.isAppOf ``And || P.isAppOf ``Iff then return P
  let P' ← whnfCore P
  if P' != P then return ← toStruct P'
  let some P' ← unfoldDefinition? P | throwError "no conjunction: {P}"
  toStruct P'
def propExt? (h : Expr) : Option (Expr × Expr) := match h.getAppFnArgs with
  | (``Eq, #[α, p, q]) => if α.isProp then some (p, q) else none
  | (``Iff, #[p, q]) => some (p, q)
  | _ => none
/-- e with the letters for the types of the structure of the letters, so that the derivation does not name a structure -/
def lettersOf (V e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  Core.transform e (post := fun e => do
    let f := e.getAppFn; let as := e.getAppArgs
    if f.isConstOf ``PStruct.den && as.size > 0 && (as[0]!.isAppOf ``ofLetters || as[0]!.isAppOf ``PStruct.mk) then return .done (mkAppN V (as.extract 1 as.size)) else return .continue)
mutual
/-- `G ⊃ : P[a] ≡ P[b]` -/
partial def cg (hs : List Hole) (P : Expr) : M Expr := do
  let P := P.consumeMData.headBeta
  let G := (← read).G
  if !(hs.any fun h => P.containsFVar h.x.fvarId!) then return ← stp `eRefl #[G, ← fm P]
  let two (n : Name) (p q : Expr) : M Expr := do
    let (p1, p2) ← sides hs p; let (q1, q2) ← sides hs q
    stp n #[G, ← fm p1, ← fm q1, ← fm p2, ← fm q2, ← cg hs p, ← cg hs q]
  let quant (n : Name) (d : Expr) (b : Expr → Expr) : M Expr := do
    let some τ ← letter? d | throwError "not a letter: {d}"
    withLocalDeclD `x d fun x => do
      let (p1, p2) ← sides hs (b x)
      stp n #[G, τ, ← mkLambdaFVars #[x] (← fm p1), ← mkLambdaFVars #[x] (← fm p2), ← mkLambdaFVars #[x] (← cg hs (b x))]
  match P with
  | .forallE n d b _ =>
    if let some b ← arrow? n d b then
      -- `p ⊃ False` is read as `∼p`
      let (d1, d2) ← sides hs d; let (b1, b2) ← sides hs b
      let r ← two `eImp d b
      let f1 := b1.consumeMData.isConstOf ``False; let f2 := b2.consumeMData.isConstOf ``False
      if !f1 && !f2 then return r
      let p1 ← fm d1; let p2 ← fm d2; let q1 ← fm b1; let q2 ← fm b2
      let l0 ← con ``QF.imp #[p1, q1]; let r0 ← con ``QF.imp #[p2, q2]
      let l1 ← fm (← mkArrow d1 b1); let r1 ← fm (← mkArrow d2 b2)
      let r ← if f1 then stp `eTrans #[G, l1, l0, r0, ← stp `negImp #[G, p1], r] else pure r
      return ← if f2 then stp `eTrans #[G, l1, r0, r1, r, ← stp `impNeg #[G, p2]] else pure r
    quant `eAll d fun x => b.instantiate1 x
  | _ =>
  let f := P.getAppFn
  if let some h := hs.find? (·.x == f) then
    let args ← P.getAppArgs.toList.mapM fun t => do
      let (t1, t2) ← sides hs t
      if ← isProp' t then return (t1, t2, some (← cg hs t)) else return (t1, t2, none)
    return ← h.pf args
  match P.getAppFnArgs with
  | (``And, #[p, q]) => two `eAnd p q
  | (``Or, #[p, q]) => two `eOr p q
  | (``Iff, #[p, q]) => two `eIff p q
  | (``Not, #[p]) => do let (p1, p2) ← sides hs p; stp `eNeg #[G, ← fm p1, ← fm p2, ← cg hs p]
  | (``Exists, #[d, f]) => quant `eEx d fun x => (mkApp f x).headBeta
  | (``Eq, #[α, p, q]) => if α.isProp then two `eIff p q else throwError "an equation with a hole: {P}"
  | _ =>
    let P' ← whnfCore P
    if P' != P then return ← cg hs P'
    let some P' ← unfoldDefinition? P | throwError "no context: {P}"
    cg hs P'
/-- from a proof e of `f = g`, and arguments: `f x ≡ g y` -/
partial def eqv (e : Expr) (args : List (Expr × Expr × Option Expr)) : M Expr := do
  try eqvCore e args catch ex =>
    if (← IO.getEnv "WHY").getD "" == "3" then logInfo m!"in {e.getAppFn} : {← inferType e}\n args {args.length}: {ex.toMessageData}"
    throw ex
partial def eqvCore (e : Expr) (args : List (Expr × Expr × Option Expr)) : M Expr := do
  let e := e.consumeMData.headBeta
  let G := (← read).G
  let hole (a b : Expr) (pf : List (Expr × Expr × Option Expr) → M Expr) (k : Hole → M Expr) : M Expr := do
    withLocalDeclD `z (← inferType a) fun z => do
      let r ← k ⟨z, a, b, pf⟩
      return r
  let rec withArgs (F : Expr) (args : List (Expr × Expr × Option Expr)) (hs : List Hole) (k : Expr → List Hole → M Expr) : M Expr := match args with
    | [] => k F hs
    | (a, b, none) :: rest => if a == b then withArgs (mkApp F a).headBeta rest hs k else do
        if ← isDefEq a b then withArgs (mkApp F a).headBeta rest hs k else throwError "arguments that differ: {a}, {b}"
    | (a, b, some h) :: rest => hole a b (fun _ => return h) fun z => withArgs (mkApp F z.x).headBeta rest (z :: hs) k
  let ap (f : Expr) (right : Bool) : Expr := (mkAppN f (args.toArray.map fun (a, b, _) => if right then b else a)).headBeta
  let some (_, l, r) := (← whnfR (← inferType e)).eq? | throwError "not an equation: {← inferType e}"
  match e.getAppFnArgs with
  | (``Eq.refl, #[_, f]) => withArgs f args [] fun P hs => cg hs P
  | (``rfl, #[_, f]) => withArgs f args [] fun P hs => cg hs P
  | (``Eq.symm, #[_, a, b, h]) =>
    let args' ← args.mapM fun (x, y, k) => do
      return (y, x, ← k.mapM fun k => do stp `eSymm #[G, ← fm x, ← fm y, k])
    stp `eSymm #[G, ← fm (ap a true), ← fm (ap b false), ← eqv h args']
  | (``Eq.trans, #[_, a, b, c, h1, h2]) =>
    let refl ← args.mapM fun (_, y, k) => do return (y, y, ← k.mapM fun _ => do stp `eRefl #[G, ← fm y])
    let m := (mkAppN b (args.toArray.map (·.2.1))).headBeta
    stp `eTrans #[G, ← fm (ap a false), ← fm m, ← fm (ap c true), ← eqv h1 args, ← eqv h2 refl]
  | (``congrArg, #[_, _, a, b, F, h]) => hole a b (fun as => eqv h as) fun z => withArgs (mkApp F z.x).headBeta args [z] fun P hs => cg hs P
  | (``congrFun, #[_, _, _, _, h, x]) => do
    if ← isProp' x then eqv h ((x, x, some (← stp `eRefl #[G, ← fm x])) :: args) else eqv h ((x, x, none) :: args)
  | (``congrFun', #[_, _, _, _, h, x]) => do
    if ← isProp' x then eqv h ((x, x, some (← stp `eRefl #[G, ← fm x])) :: args) else eqv h ((x, x, none) :: args)
  | (``congr, #[_, _, _, _, a, b, h1, h2]) => do
    if ← isProp' a then eqv h1 ((a, b, some (← eqv h2 [])) :: args) else eqv h1 ((a, b, none) :: args)
  | (``funext, #[_, _, _, _, h]) => match args with
    | (x, _, _) :: rest => eqv (mkApp h x).headBeta rest
    | [] => throwError "functions"
  | (``propext, #[_, _, h]) => tr h
  | (``implies_congr, #[p₁, p₂, q₁, q₂, h1, h2]) =>
    hole p₁ p₂ (fun as => eqv h1 as) fun z => hole q₁ q₂ (fun as => eqv h2 as) fun w => do cg [z, w] (← mkArrow z.x w.x)
  | (``implies_dep_congr_ctx, _) | (``implies_congr_ctx, _) => throwError "implies_congr_ctx"
  | (``forall_congr, #[α, p, q, h]) => withLocalDeclD `x α fun x => do
      let some τ ← letter? α | throwError "not a letter: {α}"
      stp `eAll #[G, τ, ← mkLambdaFVars #[x] (← fm (mkApp p x)), ← mkLambdaFVars #[x] (← fm (mkApp q x)), ← mkLambdaFVars #[x] (← eqv (mkApp h x).headBeta [])]
  | (``eq_true, #[p, h]) => do
      let h ← tr h; let p ← fm p; let t ← tT
      stp `andI #[G, ← con ``QF.imp #[p, t], ← con ``QF.imp #[t, p], ← stp `abs #[G, p, t, ← stp `trueI #[← con ``QF.and #[p, G]]],
        ← stp `abs #[G, t, p, ← stp `skip #[t, G, p, h]]]
  | (``eq_false, #[p, h]) => do
      let h ← tr h; let p ← fm p; let f ← tF
      stp `andI #[G, ← con ``QF.imp #[p, f], ← con ``QF.imp #[f, p], ← stp `eMp #[G, ← con ``QF.neg #[p], ← con ``QF.imp #[p, f], ← stp `negImp #[G, p], h],
        ← stp `abs #[G, f, p, ← stp `falseE #[← con ``QF.and #[f, G], p, ← stp `hyp #[G, f]]]]
  | (``id, #[_, h]) => eqv h args
  | _ =>
    if args.isEmpty then return ← tr e
    if let .fvar h := e then if let some k ← fromHyp h then
      -- an equation of functions as a hypothesis: `(x) . fx ≡ gx`
      let mut k := k
      let mut l := l; let mut r := r
      for (a, _, _) in args do
        let α ← whnfR (← inferType l)
        let some τ ← letter? α.bindingDomain! | throwError "functions of propositions"
        let q ← withLocalDeclD `x α.bindingDomain! fun x => do mkLambdaFVars #[x] (← fm (← mkEq (mkApp l x).headBeta (mkApp r x).headBeta))
        k ← stp `allE #[G, τ, q, k, a]; l := (mkApp l a).headBeta; r := (mkApp r a).headBeta
      return k
    let e' ← whnfCore e
    if e' != e then return ← eqv e' args
    let .const c us := e.getAppFn | throwError "an equation by {e}"
    if args.isEmpty then return ← tr e
    let some v := (← getConstInfo c).value? (allowOpaque := true) | throwError "an equation by {c}"
    eqv ((v.instantiateLevelParams (← getConstInfo c).levelParams us).beta e.getAppArgs) args
/-- the parts of a proof of a conjunction whose type is no formula: the proof is unfolded until it is made by the constructor -/
partial def parts (t : Expr) (fuel : Nat := 60) : MetaM (Expr × Expr) := do
  let t ← whnfCore t
  if t.isAppOfArity ``And.intro 4 then return (t.appFn!.appArg!, t.appArg!)
  if fuel == 0 then throwError "stuck: {t}"
  match t.getAppFn with
  | .const c us =>
    let args := t.getAppArgs
    if c == ``And.left && args.size ≥ 3 then return ← parts (mkAppN (← parts args[2]!).1 (args.extract 3 args.size)) (fuel - 1)
    if c == ``And.right && args.size ≥ 3 then return ← parts (mkAppN (← parts args[2]!).2 (args.extract 3 args.size)) (fuel - 1)
    let ci ← getConstInfo c
    let some v := ci.value? (allowOpaque := true) | throwError "stuck: {t}"
    parts ((v.instantiateLevelParams ci.levelParams us).beta args) (fuel - 1)
  | .proj _ i s =>
    let (a, b) ← parts s (fuel - 1)
    parts (mkAppN (if i == 0 then a else b) t.getAppArgs) (fuel - 1)
  | _ => throwError "stuck: {t}"
/-- a proof term about the structure as a derivation of `G ⊃ ⌜P⌝` -/
partial def tr (e : Expr) : M Expr := do
  let e := e.consumeMData.headBeta
  let key := (e, (← read).G)
  if let some r := (← get).memo.get? key then return r
  let r ← trCore e
  modify fun s => { s with memo := s.memo.insert key r }
  return r
/-- a proof k of the formula of P, applied to arguments -/
partial def apply (k P : Expr) (args : List Expr) : M Expr := do
  match args with
  | [] => return k
  | a :: rest =>
    let G := (← read).G
    let mut P := P.consumeMData.headBeta
    let mut n := 0
    while !P.isForall && n < 30 do
      n := n + 1
      let P' ← whnfCore P
      if P' != P then P := P'
      else match ← unfoldDefinition? P with
        | some P' => P := P'.headBeta
        | none => throwError "not a function: {P}"
    let .forallE m d b _ := P | throwError "not a function: {P}"
    let Q := (b.instantiate1 a).headBeta
    if d.isAppOf ``Good then return ← apply k Q rest
    if let some b ← arrow? m d b then
      let p ← fm d
      let k' ← tr a
      let r ← if b.consumeMData.isConstOf ``False then stp `appN #[G, p, k, k'] else stp `app #[G, p, ← fm b, k, k']
      apply r Q rest
    else
      let some τ ← letter? d | throwError "not a letter: {d}"
      let q ← withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (← fm (b.instantiate1 x))
      apply (← stp `allE #[G, τ, q, k, a]) Q rest
partial def trCore (e : Expr) : M Expr := do
  checkSystem "derive"
  let G := (← read).G
  match e with
  | .lam n d b bi =>
    if d.isAppOf ``Good then return ← tr (b.instantiate1 (← read).g)
    if ← isProp' d then
      withLocalDecl n bi d fun h => do
        let p ← fm d
        let body := (b.instantiate1 h).headBeta
        let Q ← inferType body
        let k ← withHyp h p (tr body)
        if Q.consumeMData.headBeta.isConstOf ``False then stp `absN #[G, p, k] else stp `abs #[G, p, ← fm Q, k]
    else
      let some τ ← letter? d | throwError "not a letter: {d}"
      withLocalDecl n bi d fun x => do
        let body := (b.instantiate1 x).headBeta
        stp `allI #[G, τ, ← mkLambdaFVars #[x] (← fm (← inferType body)), ← mkLambdaFVars #[x] (← tr body)]
  | .letE _ _ v b _ => tr (b.instantiate1 v)
  | .fvar h =>
    let some k ← fromHyp h | throwError "no hypothesis: {e}"
    return k
  | .proj s i t =>
    let P ← toStruct (← inferType t)
    match P.getAppFnArgs with
    | (``And, #[p, q]) => stp (if i == 0 then `andL else `andR) #[G, ← fm p, ← fm q, ← tr t]
    | (``Iff, #[p, q]) => stp (if i == 0 then `andL else `andR) #[G, ← con ``QF.imp #[← fm p, ← fm q], ← con ``QF.imp #[← fm q, ← fm p], ← tr t]
    | _ => throwError "a projection of {s}"
  | _ =>
  let f := e.getAppFn
  let args := e.getAppArgs
  -- the first n arguments make a proof k of P, and the others are what it is applied to
  let more (n : Nat) (k : Expr) : M Expr := do
    if args.size == n then return k
    apply k (← inferType (mkAppN f (args.extract 0 n))) (args.extract n args.size).toList
  match f with
  | .fvar h =>
    let some k ← fromHyp h | throwError "no hypothesis: {f}"
    apply k (← inferType f) args.toList
  | .lam .. | .letE .. | .mdata .. | .proj .. => do
    if let .proj ``And i t := f then
      if (← try let _ ← fm (← inferType f); pure false catch _ => pure true) then
        let (x, y) ← parts t
        return ← tr (mkAppN (if i == 0 then x else y) args)
    if f.isProj then
      let k ← tr f
      return ← apply k (← inferType f) args.toList
    let e' ← whnfCore e
    if e' == e then throwError "stuck: {e}"
    tr e'
  | .const c us =>
    let a (i : Nat) := args[i]!
    let imp' (p q : Expr) := con ``QF.imp #[p, q]
    if (`PM.WithoutRed.Read).isPrefixOf c then
      let (l, _) ← (match (← inferType e).getAppFnArgs with
        | (``Iff, #[p, q]) => return (p, q)
        | _ => throwError "read: {e}" : M (Expr × Expr))
      return ← stp `eRefl #[G, ← fm l]
    match c with
    | ``And.intro => if args.size ≥ 4 then return ← more 4 (← stp `andI #[G, ← fm (a 0), ← fm (a 1), ← tr (a 2), ← tr (a 3)])
    | ``And.left | ``And.right => if args.size ≥ 3 then
        let left := c == ``And.left
        let ps ← try pure (some (← fm (a 0), ← fm (a 1))) catch _ => pure none
        let some (p, q) := ps | do
          let (x, y) ← parts (a 2)
          return ← tr (mkAppN (if left then x else y) (args.extract 3 args.size))
        return ← more 3 (← stp (if left then `andL else `andR) #[G, p, q, ← tr (a 2)])
    | ``Iff.intro => if args.size ≥ 4 then
        let p ← fm (a 0); let q ← fm (a 1)
        return ← more 4 (← stp `andI #[G, ← imp' p q, ← imp' q p, ← trImp (a 2) (a 0) (a 1), ← trImp (a 3) (a 1) (a 0)])
    | ``Iff.mp => if args.size ≥ 3 then
        let p ← fm (a 0); let q ← fm (a 1)
        if args.size == 3 then return ← asFn (a 0) (a 1) (← stp `andL #[G, ← imp' p q, ← imp' q p, ← tr (a 2)])
        return ← more 4 (← stp `eMp #[G, p, q, ← tr (a 2), ← tr (a 3)])
    | ``Iff.mpr => if args.size ≥ 3 then
        let p ← fm (a 0); let q ← fm (a 1)
        if args.size == 3 then return ← asFn (a 1) (a 0) (← stp `andR #[G, ← imp' p q, ← imp' q p, ← tr (a 2)])
        return ← more 4 (← stp `eMp #[G, q, p, ← stp `eSymm #[G, p, q, ← tr (a 2)], ← tr (a 3)])
    | ``and_congr | ``or_congr | ``iff_congr | ``imp_congr => if args.size == 6 then
        let side (h : Expr) : M (Expr × Expr) := do
          let (``Iff, #[p, q]) := (← whnfR (← inferType h)).getAppFnArgs | throwError "no equivalence"
          return (p, q)
        let (p, p') ← side (a 4); let (q, q') ← side (a 5)
        unless c == ``imp_congr && (q.consumeMData.isConstOf ``False || q'.consumeMData.isConstOf ``False) do
          return ← stp (match c with | ``and_congr => `eAnd | ``or_congr => `eOr | ``iff_congr => `eIff | _ => `eImp) #[G, ← fm p, ← fm q, ← fm p', ← fm q', ← tr (a 4), ← tr (a 5)]
    | ``not_congr => if args.size == 3 then return ← stp `eNeg #[G, ← fm (a 0), ← fm (a 1), ← tr (a 2)]
    | ``forall_congr' | ``exists_congr => if args.size == 4 then
        let some τ ← letter? (a 0) | throwError "not a letter: {a 0}"
        let f (p : Expr) := withLocalDeclD `x (a 0) fun x => do mkLambdaFVars #[x] (← fm (mkApp p x).headBeta)
        return ← stp (if c == ``exists_congr then `eEx else `eAll) #[G, τ, ← f (a 1), ← f (a 2), ← withLocalDeclD `x (a 0) fun x => do mkLambdaFVars #[x] (← tr (mkApp (a 3) x).headBeta)]
    | ``Iff.refl => if args.size == 1 then return ← stp `eRefl #[G, ← fm (a 0)]
    | ``Iff.rfl => if args.size == 1 then return ← stp `eRefl #[G, ← fm (a 0)]
    | ``Iff.symm => if args.size == 3 then return ← stp `eSymm #[G, ← fm (a 0), ← fm (a 1), ← tr (a 2)]
    | ``Iff.trans => if args.size == 5 then return ← stp `eTrans #[G, ← fm (a 0), ← fm (a 1), ← fm (a 2), ← tr (a 3), ← tr (a 4)]
    | ``Or.inl => if args.size == 3 then return ← stp `orL #[G, ← fm (a 0), ← fm (a 1), ← tr (a 2)]
    | ``Or.inr => if args.size == 3 then return ← stp `orR #[G, ← fm (a 1), ← fm (a 0), ← tr (a 2)]
    | ``Or.elim => if args.size ≥ 6 then return ← more 6 (← orE' (a 0) (a 1) (a 2) (← tr (a 3)) (a 4) (a 5))
    | ``Or.rec => if args.size ≥ 6 then
        let r := (mkApp (a 2) (a 5)).headBeta
        return ← more 6 (← orE' (a 0) (a 1) r (← tr (a 5)) (a 3) (a 4))
    | ``Exists.intro => if args.size == 4 then
        let some τ ← letter? (a 0) | throwError "not a letter: {a 0}"
        let q ← withLocalDeclD `x (a 0) fun x => do mkLambdaFVars #[x] (← fm (mkApp (a 1) x))
        return ← stp `exI #[G, τ, q, a 2, ← tr (a 3)]
    | ``Exists.elim => if args.size ≥ 5 then return ← more 5 (← exE' (a 0) (a 1) (a 2) (a 3) (a 4))
    | ``Exists.rec => if args.size ≥ 5 then return ← more 5 (← exE' (a 0) (a 1) (mkApp (a 2) (a 4)).headBeta (a 4) (a 3))
    | ``And.rec => if args.size ≥ 5 then
        let t := a 4
        return ← tr (mkAppN (a 3) (#[mkApp3 (mkConst ``And.left) (a 0) (a 1) t, mkApp3 (mkConst ``And.right) (a 0) (a 1) t] ++ args.extract 5 args.size))
    | ``Iff.rec => if args.size ≥ 5 then
        let t := a 4
        return ← tr (mkAppN (a 3) (#[mkApp3 (mkConst ``Iff.mp) (a 0) (a 1) t, mkApp3 (mkConst ``Iff.mpr) (a 0) (a 1) t] ++ args.extract 5 args.size))
    | ``False.elim => if args.size ≥ 2 then return ← more 2 (← stp `falseE #[G, ← fm (a 0), ← tr (a 1)])
    | ``False.rec => if args.size ≥ 2 then return ← more 2 (← stp `falseE #[G, ← fm (mkApp (a 0) (a 1)).headBeta, ← tr (a 1)])
    | ``True.intro => return ← stp `trueI #[G]
    | ``trivial => return ← stp `trueI #[G]
    | ``Classical.em | ``Decidable.em => return ← stp `em #[G, ← fm (a 0)]
    | ``Classical.byContradiction => if args.size ≥ 2 then
        let p ← fm (a 0); return ← more 2 (← stp `contra #[G, p, ← trImp (a 1) (mkNot (a 0)) (mkConst ``False)])
    | ``Decidable.byContradiction => if args.size ≥ 3 then
        let p ← fm (a 0); return ← more 3 (← stp `contra #[G, p, ← trImp (a 2) (mkNot (a 0)) (mkConst ``False)])
    | ``Classical.not_not => if args.size == 1 then
        let p ← fm (a 0); let nn ← con ``QF.neg #[← con ``QF.neg #[p]]
        return ← stp `andI #[G, ← imp' nn p, ← imp' p nn, ← stp `weak #[← imp' nn p, G, mkAppN (mkConst ``QL.t2_14) #[(← read).V, (← read).S, p]],
          ← stp `weak #[← imp' p nn, G, mkAppN (mkConst ``QL.t2_12) #[(← read).V, (← read).S, p]]]
    | ``Classical.byCases => if args.size ≥ 4 then return ← more 4 (← orE' (a 0) (mkNot (a 0)) (a 1) (← stp `em #[G, ← fm (a 0)]) (a 2) (a 3))
    | ``Decidable.byCases => if args.size ≥ 5 then return ← more 5 (← orE' (a 0) (mkNot (a 0)) (a 1) (← stp `em #[G, ← fm (a 0)]) (a 3) (a 4))
    | ``dite => if args.size ≥ 5 then return ← more 5 (← orE' (a 1) (mkNot (a 1)) (a 0) (← stp `em #[G, ← fm (a 1)]) (a 3) (a 4))
    | ``Decidable.rec => if args.size ≥ 5 then return ← more 5 (← orE' (a 0) (mkNot (a 0)) (mkApp (a 1) (a 4)).headBeta (← stp `em #[G, ← fm (a 0)]) (a 3) (a 2))
    | ``Eq.rec => if args.size ≥ 6 then
        -- motive a ≡ motive b
        let α := a 0; let x := a 1; let m := a 2; let y := a 4; let h := a 5
        let l := (mkApp2 m x (← mkEqRefl x)).headBeta; let r := (mkApp2 m y h).headBeta
        if ← withReducible (isDefEq x y) then return ← more 6 (← tr (a 3))
        let k ← withLocalDeclD `z α fun z => do
          let P ← lambdaTelescope m fun xs b => do
            unless xs.size == 2 do throwError "a motive: {m}"
            if b.containsFVar xs[1]!.fvarId! then throwError "a motive: {m}"
            return b.replaceFVar xs[0]! z
          cg [⟨z, x, y, fun as => eqv h as⟩] P
        return ← more 6 (← stp `eMp #[G, ← fm l, ← fm r, k, ← tr (a 3)])
    | ``Eq.mpr => if args.size ≥ 4 then return ← more 4 (← stp `eMp #[G, ← fm (a 1), ← fm (a 0), ← stp `eSymm #[G, ← fm (a 0), ← fm (a 1), ← eqv (a 2) []], ← tr (a 3)])
    | ``Eq.mp => if args.size ≥ 4 then return ← more 4 (← stp `eMp #[G, ← fm (a 0), ← fm (a 1), ← eqv (a 2) [], ← tr (a 3)])
    | ``of_eq_true => if args.size ≥ 2 then
        let p ← fm (a 0); let t ← tT
        return ← more 2 (← stp `eMp #[G, t, p, ← stp `eSymm #[G, p, t, ← eqv (a 1) []], ← stp `trueI #[G]])
    | ``of_eq_false => if args.size == 2 then
        let p ← fm (a 0); let t ← tF
        return ← stp `eMp #[G, ← imp' p t, ← con ``QF.neg #[p], ← stp `impNeg #[G, p], ← stp `andL #[G, ← imp' p t, ← imp' t p, ← eqv (a 1) []]]
    | ``id => if args.size ≥ 2 then return ← tr (mkAppN (a 1) (args.extract 2 args.size))
    | ``PM.WithoutRed.Good.c1 | ``PM.WithoutRed.Good.c2 =>
        let two := c == ``PM.WithoutRed.Good.c2
        let n := if two then 6 else 5
        let cx ← read
        let ts := if two then #[a 2, a 3] else #[a 2]
        let A := a (n - 2)
        let k := mkAppN (mkConst (if two then ``PM.WithoutRed.rep2_good else ``PM.WithoutRed.rep1_good)) (#[cx.V, cx.S] ++ ts ++ #[cx.hS, A, a (n - 1)])
        let p := (← whnfR (← inferType k)).appArg!
        return ← more n (← stp `weak #[p, G, k])
    | _ => pure ()
    if (`PM.WithoutRed.Sem).isPrefixOf c then
      if let some r ← once? c us args false then return r
    if c == ``Eq.refl || c == ``rfl then
      return ← stp `eRefl #[G, ← fm (a 1)]
    if [``Eq.symm, ``Eq.trans, ``congrArg, ``congrFun, ``congr, ``propext, ``implies_congr, ``forall_congr, ``eq_true, ``eq_false].contains c then
      if (← whnfR (← inferType e)).isForall then
        let t ← whnfR (← inferType e)
        return ← tr (.lam t.bindingName! t.bindingDomain! (mkApp e (.bvar 0)) t.bindingInfo!)
      return ← eqv e []
    if c == ``instNonemptyOfInhabited then return ← stp `trueI #[G]
    if (← getConstInfo c).isTheorem && !(`PM).isPrefixOf c && !(← get).hard.contains c then
      if let some r ← once? c us args true then return r
      -- as a formula of logic at these arguments
      if !(← args.anyM fun a => isProof a) then
        let r ← try pure (some (← SpareRed.tableau (← read).V (← read).S (← fm (← inferType e)) 1500)) catch _ => pure none
        if let some r := r then return ← stp `weak #[← fm (← inferType e), G, r]
      modify fun s => { s with hard := s.hard.insert c }
    let e' ← whnfCore e
    if e' != e then return ← tr e'
    -- a theorem whose two sides are read as the same formula
    let some v := (← getConstInfo c).value? (allowOpaque := true) | do
      -- a constructor with too few arguments
      let t ← whnfCore (← inferType e)
      unless t.isForall do throwError "nothing is known of {c}"
      return ← tr (.lam t.bindingName! t.bindingDomain! (mkApp e (.bvar 0)) t.bindingInfo!)
    tr ((v.instantiateLevelParams (← getConstInfo c).levelParams us).beta args)
  | _ => throwError "head {f}"
/-- A theorem on structures at definite kinds is made into a derivation once, for all letters and symbols and with its premisses as hypotheses, and then used. -/
partial def once? (c : Name) (us : List Level) (args : Array Expr) (search : Bool) : M (Option Expr) := do
  let cx ← read
  let ci ← getConstInfo c
  let .thmInfo _ := ci | return none
  go cx args.toList
where
  go (cx : Ctx) (rest : List Expr) : M (Option Expr) := do
    -- how many arguments the statement has before it is a formula
    let ci ← getConstInfo c
    let n ← forallTelescope ci.type fun xs _ => return xs.size
    if rest.length < n then return none
    let as := (rest.toArray).extract 0 n
    let more := (rest.toArray).extract n rest.length
    let kinds ← as.mapM fun a => do
      let t ← whnfR (← inferType a)
      if t.isConstOf ``PStruct || a == cx.g then return 0
      if t.isConstOf ``Arg || t.isConstOf ``Ty || t.isSort && !t.isProp then return 1  -- a kind, a type
      if t.isProp then return 2
      if ← isProof a then return if t.isAppOfArity ``Eq 3 && t.getAppArgs[0]!.isConstOf ``Bool then 2 else 3
      return 2
    -- the types must be definite
    for (a, k) in as.zip kinds do
      if k == 1 then
        let a ← instantiateMVars a
        if a.isFVar || (a.hasFVar && !(← inferType a).isSort) then return none
        if (← inferType a).isSort then unless (← letter? a).isSome do return none
    let key := (as.zip kinds).filterMap fun (a, k) => if k == 1 then some a else none
    let env ← getEnv
    let closed ← key.mapM fun a => do return a.replaceFVar cx.ap1 (mkConst `ap1) |>.replaceFVar cx.ap2 (mkConst `ap2) |>.replaceFVar cx.V (mkConst `V)
    let h := closed.foldl (fun h (e : Expr) => mixHash h e.hash) 7
    let name := `PM.WithoutRed.Derived ++ .mkSimple s!"{"_".intercalate (c.components.map toString)}_{h}"
    if (← get).hard.contains name then return none
    unless env.contains name do
      let ok ← make cx name (ci.type.instantiateLevelParams ci.levelParams us) as kinds
      unless ok do
        modify fun s => { s with hard := s.hard.insert name }
        return none
    let G := cx.G
    -- the derivation at these letters
    let mut f := mkAppN (mkConst name) #[cx.V, cx.S, cx.hS]
    let mut ps := #[]
    for (a, k) in as.zip kinds do
      if k == 2 then f := mkApp f (← asData a)
      if k == 3 then ps := ps.push a
    let concl := (← inferType (mkAppN (mkConst c us) as)).headBeta
    let mut goals := #[← fm concl]
    let fs ← ps.mapM fun p => do fm (← inferType p)
    for q in fs.reverse do goals := goals.push (← con ``QF.imp #[q, goals.back!])
    -- goals: the conclusion, … , the whole
    let mut k ← stp `weak #[goals.back!, G, f]
    let mut i := goals.size - 1
    for (p, q) in ps.zip fs do
      k ← stp `app #[G, q, goals[i-1]!, k, ← tr p]
      i := i - 1
    if more.isEmpty then return some k
    return some (← apply k concl more.toList)
  /-- letters and symbols as they are; a proposition, or a function with propositions for values, as formulas -/
  asData (a : Expr) : M Expr := do
    let t ← whnfR (← inferType a)
    if ← predicate? t then
      return ← forallTelescope t fun xs _ => do mkLambdaFVars xs (← fm (mkAppN a xs).headBeta)
    return a
  predicate? (t : Expr) : MetaM Bool := forallTelescopeReducing t fun _ b => return b.isProp
  make (cx : Ctx) (name : Name) (type : Expr) (as : Array Expr) (kinds : Array Nat) : M Bool := do
    let V := cx.V; let S := cx.S
    let rec vars (ty : Expr) (i : Nat) (xs : Array Expr) (qs : Array Expr) (preds : List (FVarId × Expr)) (hyps : Array Expr) : M Bool := do
      if i == as.size then
        let run : M Unit := do
          let t ← tT
          withReader (fun c => { c with hyps := [], G := t, preds }) do
            -- the premisses, the first last
            let rec under (hs : List Expr) (k : M Expr) : M Expr := match hs with
              | [] => k
              | h :: hs => do
                let G := (← read).G
                let p ← fm (← inferType h)
                let (b, q) ← withHyp h p do return (← under hs k, ← target xs hs)
                stp `abs #[G, p, q, b]
            let ty ← target xs hyps.toList
            let pf ← if search then
                let ty ← dummies cx (← clean cx ty)
                try SpareRed.tableau V S ty 1500 catch e => throwError "{e.toMessageData} for {ty}"
              else
                let pf ← under hyps.toList (trBody xs)
                stp `close #[ty, pf]
            let pf ← clean cx pf; let ty ← clean cx ty
            let pf ← dummies cx pf; let ty ← dummies cx ty
            let binders := #[V, S, cx.hS] ++ qs
            let ty ← mkForallFVars binders (← mkAppM ``QThm #[S, ty]); let pf ← mkLambdaFVars binders pf
            let ty ← instantiateMVars ty; let pf ← instantiateMVars pf
            if pf.hasFVar || ty.hasFVar then
              let l := ((collectFVars (collectFVars {} pf) ty).fvarIds.toList).map mkFVar
              if (← IO.getEnv "WHY").getD "" == "2" then logInfo m!"{ty}" 
              throwError "variables left: {l}"
            let env ← ofExceptKernelException ((← getEnv).addDeclCore 0 0 (.thmDecl { name, levelParams := [], type := ty, value := pf }) none)
            setEnv env
        try
          let t0 ← IO.monoMsNow
          run
          let t1 ← IO.monoMsNow
          if (← IO.getEnv "WHY").isSome && t1 - t0 > 300 then logInfo m!"time {t1 - t0} {name} {as}"
          return true
        catch e => do
          if (← IO.getEnv "WHY").isSome then logInfo m!"{c}: {e.toMessageData}"
          return false
      else
        let .forallE n d b _ := ← whnfCore ty | throwError "arguments"
        match kinds[i]! with
        | 0 | 1 => vars (b.instantiate1 as[i]!) (i + 1) (xs.push as[i]!) qs preds hyps
        | 3 => withLocalDeclD n d fun h => vars (b.instantiate1 h) (i + 1) (xs.push h) qs preds (hyps.push h)
        | _ =>
          let d ← clean cx d
          withLocalDeclD n d fun x => do
            if ← predicate? (← whnfR d) then
              let qt ← forallTelescopeReducing d fun ys _ => do mkForallFVars ys (mkApp (mkConst ``QF) V)
              withLocalDeclD n qt fun q => vars (b.instantiate1 x) (i + 1) (xs.push x) (qs.push q) ((x.fvarId!, q) :: preds) hyps
            else vars (b.instantiate1 x) (i + 1) (xs.push x) (qs.push x) preds hyps
    vars type 0 #[] #[] [] #[]
  trBody (xs : Array Expr) : M Expr := do
    let ci ← getConstInfo c
    let some v := ci.value? (allowOpaque := true) | throwError "nothing is known of {c}"
    tr ((v.instantiateLevelParams ci.levelParams us).beta xs)
  target (xs : Array Expr) (hs : List Expr) : M Expr := do
    match hs with
    | [] => fm (← inferType (mkAppN (mkConst c us) xs)).headBeta
    | h :: hs => do con ``QF.imp #[← fm (← inferType h), ← target xs hs]
  clean (cx : Ctx) (e : Expr) : MetaM Expr := do
    let e ← instantiateMVars e
    let V := cx.V
    let e ← lettersOf V e
    dummies cx e
  dummies (cx : Ctx) (e : Expr) : MetaM Expr := do
    let f (x : Expr) : MetaM Expr := do forallTelescope (← inferType x) fun xs _ => mkLambdaFVars xs (mkConst ``False)
    return e.replaceFVars #[cx.ap1, cx.ap2] #[← f cx.ap1, ← f cx.ap2]
/-- a proof of `P → Q`, as `⌜P⌝ ⊃ ⌜Q⌝` -/
partial def trImp (h P Q : Expr) : M Expr := do
  let h := h.consumeMData
  let G := (← read).G
  let p ← fm P; let q ← fm Q
  if h.isLambda then
    withLocalDeclD h.bindingName! P fun x => do
      stp `abs #[G, p, q, ← withHyp x p (tr (h.bindingBody!.instantiate1 x).headBeta)]
  else
    let k ← tr h
    if Q.consumeMData.isConstOf ``False then stp `eMp #[G, ← con ``QF.neg #[p], ← con ``QF.imp #[p, q], ← stp `negImp #[G, p], k] else return k
/-- `⌜P⌝ ⊃ ⌜Q⌝` as the formula of `P → Q` -/
partial def asFn (P Q k : Expr) : M Expr := do
  let G := (← read).G
  if Q.consumeMData.isConstOf ``False then
    let p ← fm P
    stp `eMp #[G, ← con ``QF.imp #[p, ← tF], ← con ``QF.neg #[p], ← stp `impNeg #[G, p], k]
  else return k
partial def orE' (P Q R k h1 h2 : Expr) : M Expr := do
  stp `orE #[(← read).G, ← fm P, ← fm Q, ← fm R, k, ← trImp h1 P R, ← trImp h2 Q R]
/-- the hypothesis `(∃x) . fx`, and h a proof of R from x and fx -/
partial def exE' (d f R ex h : Expr) : M Expr := do
  let G := (← read).G
  let some τ ← letter? d | throwError "not a letter: {d}"
  let r ← fm R
  let (q, body) ← withLocalDeclD `x d fun x => do
    let P := (mkApp f x).headBeta
    return (← mkLambdaFVars #[x] (← fm P), ← mkLambdaFVars #[x] (← trImp (mkApp h x).headBeta P R))
  let all ← withLocalDeclD `x d fun x => do mkLambdaFVars #[x] (← con ``QF.imp #[(mkApp q x).headBeta, r])
  stp `exE #[G, τ, q, r, ← tr ex, ← stp `allI #[G, τ, all, body]]
end
/-- A derivation of p in S from a proof t that p is true in the structure of the letters, that being good; t is made by k, from the structure and the proof that it is good. -/
def deriveAt (V S hS p : Expr) (k : Expr → Expr → TermElabM Expr) : TermElabM Expr := do
  let ty := mkConst ``Ty; let nat := mkConst ``Nat; let prop := mkSort .zero
  let t1 ← withLocalDecl `a .implicit ty fun a => withLocalDecl `k .implicit nat fun k => do
    mkForallFVars #[a, k] (← mkArrow (mkApp V (mkApp2 (mkConst ``Ty.fn1) a k)) (← mkArrow (mkApp V a) prop))
  let t2 ← withLocalDecl `a .implicit ty fun a => withLocalDecl `b .implicit ty fun b => withLocalDecl `k .implicit nat fun k => do
    mkForallFVars #[a, b, k] (← mkArrow (mkApp V (mkApp3 (mkConst ``Ty.fn2) a b k)) (← mkArrow (mkApp V a) (← mkArrow (mkApp V b) prop)))
  withLocalDeclD `ap1 t1 fun ap1 => withLocalDeclD `ap2 t2 fun ap2 => do
    let M := mkApp3 (mkConst ``ofLetters) V ap1 ap2
    withLocalDeclD `good (mkApp (mkConst ``Good) M) fun g => do
      let t ← instantiateMVars (← k M g)
      let G := mkApp (mkConst ``PM.WithoutRed.T) V
      let (r, _) ← ((tr t).run { V, S, M, g, ap1, ap2, hS, G }).run {}
      let r ← instantiateMVars r
      if r.containsFVar g.fvarId! then throwError "something is left of the structure"
      let r ← lettersOf V r
      let f1 ← forallTelescope t1 fun xs _ => mkLambdaFVars xs (mkConst ``False)
      let f2 ← forallTelescope t2 fun xs _ => mkLambdaFVars xs (mkConst ``False)
      let r := r.replaceFVars #[ap1, ap2] #[f1, f2]
      return mkAppN (mkConst ``PM.WithoutRed.Step.close) #[V, S, p, r]
/-- `derive% hS t`: the derivation of the proposition expected, `QThm S p`, from a proof t that it is true in a good structure, `hS` being a proof of `Presupposes .presupposed S` -/
elab "derive% " h:term:max t:term : term <= ty => do
  let ty ← whnfR (← instantiateMVars ty)
  let (``QThm, #[V, S, p]) := ty.getAppFnArgs | throwError "no theorem of a system: {ty}"
  let h ← Term.elabTermEnsuringType h (← mkAppM ``Presupposes #[mkConst ``Apparent.presupposed, S])
  Term.synthesizeSyntheticMVarsNoPostponing
  let h ← instantiateMVars h
  withOptions (fun o => maxRecDepth.set o 100000) <| deriveAt V S h p fun M _ => do
    let t ← Term.elabTermEnsuringType t (mkApp2 (mkConst ``PStruct.holds) M p)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
end FromModels

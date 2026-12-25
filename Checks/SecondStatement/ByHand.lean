import SecondStatement.Compare
import SecondStatement.Theirs.Star30to35
import SecondStatement.Theirs.Star36to43
import SecondStatement.Theirs.Star54to56
import SecondStatement.Theirs.Star70to71
import SecondStatement.Theirs.Star72to73
/-!
  The equivalences that are proved by hand, for the comparison of Compare.lean: where the two statements give a
  description another scope, 15 propositions; ✱42·22, where theirs has F³ as F ❘ F² and ours, by ✱34·03, as F² ❘ F;
  ✱71·2, where the three links stand at other types; ✱40·69, which theirs has at the converse of P. After them the program for ✱73, where s̄m̄ and sm have another scope
  in theirs. No proof uses the proposition itself: each puts equals for equals.
-/
set_option maxHeartbeats 1000000
open PM QF
open PM.Arg (Sym)
namespace PM.SecondLemmas
variable {V : Ty → Type} {S : Sys V} {k l m : Arg} {a b c : Ty}
/-- R ❘ T, as a function of R and as one of T: identical relations have identical products. -/
theorem mapProdR [Reducibility S] (T : Sym V (.rel l m)) : KMap S fun R : Sym V (.rel k l) => R ❘ₖ T := fun R R' =>
  Double.symRProd.2.1 R R' T
theorem mapProdL [Reducibility S] (R : Sym V (.rel k l)) : KMap S fun T : Sym V (.rel l m) => R ❘ₖ T := fun T T' =>
  Double.symRProd.2.2 R T T'
theorem exAll {τ : Ty} {D : V τ → QF V} {C : QF V} (h : ∀ x, QThm S (imp (D x) C)) : QThm S (imp (ex D) C) :=
  QThm.mp (q10_11 h) (qiffMp (q10_23 _ _))
theorem corrMem [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (iff (b73Corr α β fun ρ => R ∈ₖ ρ) (R ∈ₖ symCorr α β)) := qiffSymm (check_star73_01_scope R α β)
theorem descSwap {τ : Ty} (Φ : Sym V k → QF V) (F : V τ → Sym V k → QF V) :
    QThm S (iff (symDesc Φ fun X => ex fun R => F R X) (ex fun R => symDesc Φ (F R))) :=
  qiffTrans (q10_11_281 fun θ => qiffSymm (q10_35 (fun R => F R (Arg.app k θ)) _))
    (q11_23 fun θ R => QF.and (symAll fun X => iff (Φ X) (X =ₖ Arg.app k θ)) (F R (Arg.app k θ)))
theorem descCongr (Φ : Sym V k → QF V) {G G' : Sym V k → QF V} (h : ∀ X, QThm S (iff (G X) (G' X))) :
    QThm S (iff (symDesc Φ G) (symDesc Φ G')) := q10_11_281 fun _ => qandCongrR _ (h _)
theorem corrSome [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (iff (b73Corr α β fun ρ => ∃!ₖ ρ) (∃!ₖ symCorr α β)) :=
  qiffTrans (descCongr _ fun μ => descSwap _ fun θ ν => Arg.app (.rel k l) θ ∈ₖ (𝟏ₖ ⟶ₖ 𝟏ₖ) ∩ₖ μ ∩ₖ ν)
    (qiffTrans (descSwap _ _) (q10_11_281 fun θ => corrMem (Arg.app (.rel k l) θ) α β))
end PM.SecondLemmas
section
open Lean Meta Elab Term
/-! ## ✱73: α s̄m̄ β and sm, whose two descriptions have the whole proposition as their scope in theirs, and in ours that
  inside the class. The program puts the one for the other wherever they stand in the formula. -/
namespace Repl
structure Ctx where
  marks : List Name := [``PM.b73Corr, ``PM.b73Sm]   -- what theirs has and ours has not
  stop : Name := ``PM.b73Corr                       -- where a lemma is to be used
  lemmas : List Name := [``PM.SecondLemmas.corrMem, ``PM.SecondLemmas.corrSome]
abbrev M := ReaderT Ctx MetaM
def marked (c : Ctx) (e : Expr) : Bool := (e.find? fun x => c.marks.any x.isConstOf).isSome
/-- Unfold the head of a formula until a constructor, `b73Corr`, or an elimination at a kind that is a letter. -/
partial def head (e : Expr) : M Expr := do
  let e ← whnfCore (← instantiateMVars e)
  let f := e.getAppFn
  if f.isConst then
    let n := f.constName!
    if n == (← read).stop || (← getEnv).isConstructor n then return e
    if n == ``PM.Arg.el then
      let k ← whnfR (e.getArg! 1)
      if k.getAppFn.isFVar then return e
  match ← unfoldDefinition? e with
  | some e' =>
    let r ← head e'
    if f.isConstOf ``PM.Arg.el then
      if let .const n _ := r.getAppFn then if (← getMatcherInfo? n).isSome then return e
    return r
  | none => return e
/-- A proof of QThm S (iff a b), where b is a with the scopes changed. -/
partial def go (S a b : Expr) : M Expr := do
  let Q (a b : Expr) : MetaM Expr := do mkAppM ``PM.QThm #[S, ← mkAppM ``PM.QF.iff #[a, b]]
  unless marked (← read) a do
    unless ← isDefEq a b do throwError "not the same: {a}\n---\n{b}"
    return ← mkExpectedTypeHint (← mkAppOptM ``PM.QL.t4_2 #[none, S, a]) (← Q a b)
  let a ← head a
  if a.getAppFn.isConstOf (← read).stop then
    for L in (← read).lemmas do
      let c ← mkConstWithFreshMVarLevels L
      let (ms, _, t) ← forallMetaTelescope (← inferType c)
      if ← isDefEq t (← Q a b) then
        for m in ms do
          unless ← m.mvarId!.isAssigned do m.mvarId!.assign (← synthInstance (← inferType m))
        return ← instantiateMVars (mkAppN c ms)
    throwError "no lemma for {a}\n---\n{b}"
  let b ← head b
  let ca := a.getAppFn; let as := a.getAppArgs; let bs := b.getAppArgs
  unless ca.isConst && b.getAppFn.isConst && ca.constName! == b.getAppFn.constName! do throwError "heads differ: {a}\n---\n{b}"
  let n := ca.constName!
  let under (f g : Expr) : M Expr := do
    let ty := (← whnf (← inferType f)).bindingDomain!
    withLocalDeclD `x ty fun x => do mkLambdaFVars #[x] (← go S (mkApp f x).headBeta (mkApp g x).headBeta)
  if n == ``PM.QF.neg then return ← mkAppM ``PM.qiffNeg #[← go S as.back! bs.back!]
  if n == ``PM.QF.or then
    let h1 ← go S as[as.size-2]! bs[bs.size-2]!; let h2 ← go S as.back! bs.back!
    return ← mkAppM ``PM.QThm.mp #[← mkAppM ``PM.qandI #[h1, h2],
      ← mkAppOptM ``PM.QL.t4_39 #[none, S, as[as.size-2]!, as.back!, bs[bs.size-2]!, bs.back!]]
  if n == ``PM.QF.all then
    let h ← under as.back! bs.back!
    return ← mkExpectedTypeHint (← mkAppOptM ``PM.q10_11_271 #[none, S, none, as.back!, bs.back!, h]) (← Q a b)
  if n == ``PM.Arg.el then
    if marked (← read) as[as.size-2]! then
      -- a relation or class put for a letter: ✱21·08, ✱20·08, then the two at the values of the apparent letters
      let kd ← whnfR as[1]!
      let h ← if kd.isAppOf ``PM.Arg.rel then mkAppOptM ``PM.Arg.isRel #[none, S, kd.appFn!.appArg!, kd.appArg!]
        else mkAppOptM ``PM.Arg.isCls #[none, S, kd.appArg!]
      let ha := mkApp2 h as[as.size-2]! as.back!; let hb := mkApp2 h bs[bs.size-2]! bs.back!
      let side (x : Expr) : MetaM Expr := do return (((← whnfR (← inferType x)).getArg! 2).getArg! 2)
      let mid ← go S (← side ha) (← side hb)
      return ← mkExpectedTypeHint (← mkAppM ``PM.qiffTrans #[ha, ← mkAppM ``PM.qiffTrans #[mid, ← mkAppM ``PM.qiffSymm #[hb]]]) (← Q a b)
    let h ← under as.back! bs.back!
    let kd ← mkAppOptM ``PM.Arg.isKind #[none, S, none, as[1]!]
    return ← mkExpectedTypeHint (← mkAppM ``PM.Kind.IsKind.el_congr #[kd, as[as.size-2]!, h]) (← Q a b)
  throwError "no rule for {n}"
end Repl
/-- `repl% stop lemma…`: a proof of an expected `QThm S (iff a b)`, by congruence and the lemmas. -/
elab "repl%" stop:ident ls:ident* ";" : term <= ty => do
  let ty ← instantiateMVars ty
  let st ← realizeGlobalConstNoOverload stop
  let ls ← ls.mapM (realizeGlobalConstNoOverload ·)
  let t ← whnfR ty
  let ab := t.getArg! 2
  unless ab.isAppOf ``PM.QF.iff do throwError "expected an equivalence"
  let c : Repl.Ctx := if st == ``PM.b73Corr then {} else { marks := [st], stop := st, lemmas := ls.toList }
  (Repl.go (t.getArg! 1) (ab.getArg! 1) (ab.getArg! 2)).run c
end

namespace PM.SecondLemmas
variable {V : Ty → Type} {S : Sys V} {k l m : Arg} {a b c : Ty}
theorem descUnder {H : QF V} {Φ Ψ G : Sym V k → QF V} (h : ∀ θ, QThm S (imp H (iff (Φ (Arg.app k θ)) (Ψ (Arg.app k θ))))) :
    QThm S (imp H (iff (symDesc Φ G) (symDesc Ψ G))) :=
  Kind.qimpEx fun _ => Kind.qimpAndIffCongr (Kind.qimpAll fun χ => qimpIffIffCongr (h χ) (qput (QL.t4_2 _))) (qput (QL.t4_2 _))
theorem descCongrApp (Φ : Sym V k → QF V) {G G' : Sym V k → QF V}
    (h : ∀ θ, QThm S (iff (G (Arg.app k θ)) (G' (Arg.app k θ)))) : QThm S (iff (symDesc Φ G) (symDesc Φ G')) :=
  q10_11_281 fun θ => qandCongrR _ (h θ)
theorem descAnd (Φ : Sym V k → QF V) (W : QF V) (F : Sym V k → QF V) :
    QThm S (iff (symDesc Φ fun X => QF.and W (F X)) (QF.and W (symDesc Φ F))) :=
  qiffTrans (q10_11_281 fun _ => qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qiffTrans (qandCongrL _ (QL.t4_3 _ _)) (QL.t4_32 _ _ _)))
    (q10_35 _ _)
theorem descDesc (Φ : Sym V k → QF V) (Ψ : Sym V l → QF V) (F : Sym V k → Sym V l → QF V) :
    QThm S (iff (symDesc Φ fun X => symDesc Ψ (F X)) (symDesc Ψ fun Y => symDesc Φ fun X => F X Y)) :=
  qiffTrans (descSwap Φ fun θ X => QF.and (symAll fun Y => iff (Ψ Y) (Y =ₖ Arg.app l θ)) (F X (Arg.app l θ)))
    (q10_11_281 fun _ => descAnd _ _ _)
theorem iotaVia [Reducibility S] (Φ : Sym V k → QF V) {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G) :
    QThm S (iff (symDesc (symFnVia ιₖ (fun u => u) Φ) G) (symDesc Φ fun u => G (symUnit u))) :=
  qiffOfBoth (r := symE Φ)
    (qsyl (Kind.descE (p := Arg.app (.cls k)) (el := Arg.el (.cls k)) (Φ := symFnVia ιₖ (fun u => u) Φ) G)
      (qsyl ((Arg.isKind (.cls k)).exOf (Φ := symFnVia ιₖ (fun u => u) Φ))
        (QThm.mp (q10_11 fun _ => Kind.descE _) (qiffMp (q10_23 _ _)))))
    (Kind.descE _)
    (qEOut (QL.t2_08 _) fun φ => qsyl (QL.t3_27 _ _) (qimpIffTrans (qrelIota.viaUnder Φ φ hG)
      (qimpIffSymm ((Arg.isKind k).descUnder (G := fun u => G (symUnit u)) (qkfunUnit.ext hG) φ))))
theorem arrowL [Reducibility S] {G : Sym V (.rel k l) → QF V} (hG : Kind.Ext S (Arg.el (.rel k l)) G) (β : Sym V (.cls l)) :
    Kind.Ext S (Arg.el (.cls k)) fun α => G (α ⇡ₖ β) := KMap.ext (fun α α' => Double.symArrow.2.1 α α' _) hG
theorem arrowR [Reducibility S] {G : Sym V (.rel k l) → QF V} (hG : Kind.Ext S (Arg.el (.rel k l)) G) (α : Sym V (.cls k)) :
    Kind.Ext S (Arg.el (.cls l)) fun β => G (α ⇡ₖ β) := KMap.ext (fun β β' => Double.symArrow.2.2 _ β β') hG
theorem coreL [Reducibility S] (Φ : Sym V k → QF V) (y : Sym V l) {G : Sym V (.rel k l) → QF V}
    (hG : Kind.Ext S (Arg.el (.rel k l)) G) : QThm S (iff (symDesc Φ fun u => symCouple u y G)
      (symCoupleOf (symFnVia ιₖ (fun u => u) Φ) (ιₖ ʻₖ y) G)) :=
  qiffTrans (descCongrApp _ fun θ => (qrelIota.is ((Arg.isKind k).red_p θ)).at (G := fun α => symDesc (ιₖ ʻₖ y) fun β => G (α ⇡ₖ β))
      (Kind.ext_desc _ fun _ => arrowL hG _))
    (qiffSymm (iotaVia Φ (G := fun α => symDesc (ιₖ ʻₖ y) fun β => G (α ⇡ₖ β)) (Kind.ext_desc _ fun _ => arrowL hG _)))
theorem coreR [Reducibility S] (x : Sym V k) (Ψ : Sym V l → QF V) {G : Sym V (.rel k l) → QF V}
    (hG : Kind.Ext S (Arg.el (.rel k l)) G) : QThm S (iff (symDesc Ψ fun v => symCouple x v G)
      (symCoupleOf (ιₖ ʻₖ x) (symFnVia ιₖ (fun u => u) Ψ) G)) :=
  have h : QThm S (iff (symDesc Ψ fun v => symCouple x v G) (symDesc Ψ fun v => symDesc (ιₖ ʻₖ x) fun α => G (α ⇡ₖ symUnit v))) :=
    descCongrApp Ψ fun θ => descCongrApp (k := .cls k) (ιₖ ʻₖ x) (G := fun α => symDesc (ιₖ ʻₖ Arg.app l θ) fun β => G (α ⇡ₖ β))
      (G' := fun α => G (α ⇡ₖ symUnit (Arg.app l θ))) fun φ => (qrelIota.is ((Arg.isKind l).red_p θ)).at
        (G := fun β => G (Arg.app (.cls k) φ ⇡ₖ β)) (arrowR hG _)
  qiffTrans h (qiffTrans (descDesc Ψ (ιₖ ʻₖ x) fun v α => G (α ⇡ₖ symUnit v))
    (descCongrApp _ fun φ => qiffSymm (iotaVia Ψ (G := fun β => G (Arg.app (.cls k) φ ⇡ₖ β)) (arrowR hG _))))
theorem coreB [Reducibility S] (Φ : Sym V k → QF V) (Ψ : Sym V l → QF V) {G : Sym V (.rel k l) → QF V}
    (hG : Kind.Ext S (Arg.el (.rel k l)) G) : QThm S (iff (symDesc Φ fun u => symDesc Ψ fun v => symCouple u v G)
      (symCoupleOf (symFnVia ιₖ (fun u => u) Φ) (symFnVia ιₖ (fun u => u) Ψ) G)) :=
  qiffTrans (descCongrApp _ fun θ => qiffTrans (coreR _ Ψ hG)
      ((qrelIota.is ((Arg.isKind k).red_p θ)).at
        (G := fun α => symDesc (symFnVia ιₖ (fun u => u) Ψ) fun β => G (α ⇡ₖ β)) (Kind.ext_desc _ fun _ => arrowL hG _)))
    (qiffSymm (iotaVia Φ (G := fun α => symDesc (symFnVia ιₖ (fun u => u) Ψ) fun β => G (α ⇡ₖ β))
      (Kind.ext_desc _ fun _ => arrowL hG _)))
/-- P = Q is extensional in Q. -/
theorem eqExt [Reducibility S] (P : Sym V k) : Kind.Ext S (Arg.el k) fun Q => P =ₖ Q := Kind.ext_eqR (Arg.isKind _) P
theorem scope34_63 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) : QThm S (iff
    (symDesc (𝐂𝐧𝐯ₖ ʻₖ (R ❘ₖ R)) fun a => symDesc (𝐂𝐧𝐯ₖ ʻₖ R) fun u => symDesc (𝐂𝐧𝐯ₖ ʻₖ R) fun v => a =ₖ u ❘ₖ v)
    (symDesc (𝐂𝐧𝐯ₖ ʻₖ (R ❘ₖ R)) fun a => symDesc (𝐂𝐧𝐯ₖ ʻₖ R) fun u => a =ₖ u ❘ₖ u)) :=
  have h := qrelCnv.is hR
  descCongr _ fun a => qiffTrans (h.at2 h (G := fun u v => a =ₖ u ❘ₖ v) (fun v => (mapProdR v).ext (Kind.ext_eqR (Arg.isKind _) a))
    (fun u => (mapProdL u).ext (Kind.ext_eqR (Arg.isKind _) a))) (qiffSymm (h.at (G := fun u => a =ₖ u ❘ₖ u)
      fun u u' => qimpIffTrans ((mapProdR u).ext (Kind.ext_eqR (Arg.isKind _) a) u u')
        ((mapProdL u').ext (Kind.ext_eqR (Arg.isKind _) a) u u')))
theorem scope37_3 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (z : Sym V m) : QThm S (iff
    (symDesc (𝐬𝐠ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => symDesc (δ₁ ʻₖ z) fun δ₂ => symDesc (Q⃗ₖ ʻₖ z) fun δ₃ => δ₂ =ₖ P ʻʻₖ δ₃)
    (symDesc (fun Z => symDesc (𝐬𝐠ₖ ʻₖ (P ❘ₖ Q)) fun T => symHolds Z T z) fun γ => symDesc (Q⃗ₖ ʻₖ z) fun δ => γ =ₖ P ʻʻₖ δ)) :=
  have hg := qgivenRProd (S := S) P Q
  have hs := qrelSagitta.is hg
  qiffTrans (hs.at (G := fun δ₁ => symDesc (δ₁ ʻₖ z) fun δ₂ => symDesc (Q⃗ₖ ʻₖ z) fun δ₃ => δ₂ =ₖ P ʻʻₖ δ₃)
    (qextDescCond (fun Z T => symHolds Z T z) (fun Z => qextHoldsAny Z z) _))
    (qiffSymm (QThm.mp hg (descUnder fun _ => qput (hs.at (qextHoldsAny _ z)))))
theorem scope37_301 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (x : Sym V k) : QThm S (iff
    (symDesc (𝐠𝐬ₖ ʻₖ (P ❘ₖ Q)) fun δ₁ => symDesc (δ₁ ʻₖ x) fun δ₂ => symDesc (P⃖ₖ ʻₖ x) fun δ₃ => δ₂ =ₖ Q̆ₖ ʻʻₖ δ₃)
    (symDesc (fun Z => symDesc (𝐠𝐬ₖ ʻₖ (P ❘ₖ Q)) fun T => symHolds Z T x) fun γ => symDesc (P⃖ₖ ʻₖ x) fun δ => γ =ₖ Q̆ₖ ʻʻₖ δ)) :=
  have hg := qgivenRProd (S := S) P Q
  have hs := qrelRelataOf.is hg
  qiffTrans (hs.at (G := fun δ₁ => symDesc (δ₁ ʻₖ x) fun δ₂ => symDesc (P⃖ₖ ʻₖ x) fun δ₃ => δ₂ =ₖ Q̆ₖ ʻʻₖ δ₃)
    (qextDescCond (fun Z T => symHolds Z T x) (fun Z => qextHoldsAny Z x) _))
    (qiffSymm (QThm.mp hg (descUnder fun _ => qput (hs.at (qextHoldsAny _ x)))))
/-- ✱71·6, inside: P = (R'y) ↓ y with R'y in the scope of ✱30·02 inside ι'(R'y), and with the scope P = (R'y) ↓ y. -/
theorem core71_6 [Reducibility S] (R : Sym V (.rel k l)) (θ : V l.ty) (P : Sym V (.rel k l)) :
    QThm S (iff
      (symCoupleOf (symFnVia ιₖ (fun u => u) (R ʻₖ Arg.app l θ)) (ιₖ ʻₖ Arg.app l θ) fun Q => P =ₖ Q)
      (symDesc (R ʻₖ Arg.app l θ) fun x => symCouple x (Arg.app l θ) fun Q => P =ₖ Q)) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel k l)
  have gy := (Arg.isKind (S := S) (V := V) l).red_p θ
  qiffOfBoth (r := symE (R ʻₖ Arg.app l θ))
    (qsyl (Kind.descE (p := Arg.app (.cls k)) (el := Arg.el (.cls k)) (Φ := symFnVia ιₖ (fun u => u) (R ʻₖ Arg.app l θ))
        fun α => symDesc (ιₖ ʻₖ Arg.app l θ) fun β => P =ₖ α ⇡ₖ β)
      (qsyl ((Arg.isKind (.cls k)).exOf (Φ := symFnVia ιₖ (fun u => u) (R ʻₖ Arg.app l θ))) (QThm.mp (q10_11 fun _ => Kind.descE _) (qiffMp (q10_23 _ _)))))
    (Kind.descE _)
    (qEOut (QL.t2_08 _) fun φ => qsyl (QL.t3_27 _ _) (qimpIffTrans
      (qcoupleOfUnder (fun hG => qrelIota.viaUnder (R ʻₖ Arg.app l θ) φ hG) (fun hG => qiotaUnder (qput gy) hG)
        (Kind.ext_eqR hK P))
      (qimpIffSymm (qimpIffTransR ((Arg.isKind k).descUnder
          (G := fun x => symCouple x (Arg.app l θ) fun Q => P =ₖ Q)
          (qextDescCond (fun α x => symHolds α ιₖ x) (fun α => qextHoldsR ιₖ α)
            fun α => symDesc (ιₖ ʻₖ Arg.app l θ) fun β => P =ₖ α ⇡ₖ β) φ)
        (qcouple ((Arg.isKind (S := S) k).red_p φ) gy (Kind.ext_eqR hK P))))))
/-- ✱73·43, the second factor: (ι'x) s̄m̄ (ι'y) with ι'x and ι'y in the scope of ✱30·02 inside D⃖'(ι'x) and ᗡ⃖'(ι'y), and
with each the scope P ∈ (ι'x) s̄m̄ (ι'y). -/
theorem core73_43 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y))
    (P : Sym V (.rel k l)) : QThm S (iff
      (symDesc (symFnVia 𝐃ₖ⃖ₖ (fun w => w) (ιₖ ʻₖ x)) fun μ =>
          symDesc (symFnVia ᗡₖ⃖ₖ (fun w => w) (ιₖ ʻₖ y)) fun ν => P ∈ₖ (𝟏ₖ ⟶ₖ 𝟏ₖ) ∩ₖ μ ∩ₖ ν)
      (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => P ∈ₖ α 𝐬𝐦̄ₖ β)) :=
  have ix := qrelIota.is (S := S) hx
  have iy := qrelIota.is (S := S) hy
  have e1 := fun ν : Sym V (.cls (.rel k l)) => ((qmapInterL (S := S) ν).comp (qmapInterR (𝟏ₖ ⟶ₖ 𝟏ₖ))).ext (qextMemCls P)
  have e2 := fun μ : Sym V (.cls (.rel k l)) => (qmapInterR (S := S) ((𝟏ₖ ⟶ₖ 𝟏ₖ) ∩ₖ μ)).ext (qextMemCls P)
  have f1 : ∀ β, Kind.Ext S (Arg.el (.cls k)) fun α => P ∈ₖ α 𝐬𝐦̄ₖ β := fun β =>
    Kind.ext_of_iff (fun α => qcorrAt P α β) (Kind.ext_and (Kind.ext_and (Kind.ext_const _)
      (Kind.ext_eqL (Arg.isKind _) _)) (Kind.ext_const _))
  have f2 : ∀ α, Kind.Ext S (Arg.el (.cls l)) fun β => P ∈ₖ α 𝐬𝐦̄ₖ β := fun α =>
    Kind.ext_of_iff (fun β => qcorrAt P α β) (Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind _) _))
  qiffTrans (((qrelRelata 𝐃ₖ).via1 ix).at2 ((qrelRelata ᗡₖ).via1 iy) e1 e2)
    (qiffTrans (qiffSymm (((qrelRelata 𝐃ₖ).is (ix.given)).at2 ((qrelRelata ᗡₖ).is (iy.given)) e1 e2))
      (qiffTrans (corrMem P _ _) (qiffSymm (ix.at2 iy f1 f2))))
end PM.SecondLemmas

namespace Second
open PM.SecondLemmas
variable {V : Ty → Type} {S : Sys V} {k l m : Arg} {a b c : Ty}
/-- "x, y ∈ R⃗'z" with one scope or with two -/
theorem iff_32_4 [Reducibility S] (R : V a → V b → QF V) (z : V b) :
    QThm S (iff (theirs% "32_4" S R z) (ours% "32_4" S R z)) :=
  qiffIffCongr (QL.t4_2 _) (qandCongrR _ (q10_11_271 fun x => q10_11_271 fun y =>
    qimpIffCongr (qiffSymm (qdescMem2 (q32_13 R z) x y)) (QL.t4_2 _)))
/-- "x, y ∈ C'R", the same -/
theorem iff_33_17 [Reducibility S] (R : V a → V a → QF V) (x y : V a) :
    QThm S (iff (theirs% "33_17" S R x y) (ours% "33_17" S R x y)) :=
  qimpIffCongr (QL.t4_2 _) (qiffSymm (qdescMem2 (q33_112 R) x y))
/-- Cnv'(R²) = (Cnv'R)², the second Cnv'R read once or twice -/
theorem iff_34_63 [Reducibility S] (R : V a → V a → QF V) :
    QThm S (iff (theirs% "34_63" S R) (ours% "34_63" S R)) := scope34_63 (k := .ind a) (Arg.given_rel R)
/-- {sg'(P ❘ Q)}'z: sg'(P ❘ Q) with the whole identity as its scope, or with that of ✱30·01 -/
theorem iff_37_3 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (z : V c) :
    QThm S (iff (theirs% "37_3" S P Q z) (ours% "37_3" S P Q z)) :=
  scope37_3 (k := .ind a) (l := .ind b) (m := .ind c) P Q z
theorem iff_37_301 [Reducibility S] (P : V a → V b → QF V) (Q : V b → V c → QF V) (x : V a) :
    QThm S (iff (theirs% "37_301" S P Q x) (ours% "37_301" S P Q x)) :=
  scope37_301 (k := .ind a) (l := .ind b) (m := .ind c) P Q x
/-- F³: ✱34·21 -/
theorem iff_42_22 [Reducibility S] {P : Sym V (.rel (.rel (.rel k k) (.rel k k)) (.rel (.rel k k) (.rel k k)))}
    (hP : QThm S (symGiven P)) : QThm S (iff (theirs% "42_22" S P) (ours% "42_22" S P)) :=
  qandCongrR _ (descCongr _ fun γ =>
    have G := Kind.ext_eqR (S := S) (Arg.isKind _) (𝐅ₖ ʻʻₖ γ)
    qiffTrans (((qrelReferents _).is hP).at G) (qiffTrans (QThm.mp (qreferentsPut (qsymEqSymm (qsym34_21 _ _ _)) P) (G _ _))
      (qiffSymm (((qrelReferents _).is hP).at G))))
/-- (R'x) ↓ y: R'x with the whole identity as its scope, or with that of ✱30·02 inside ι'(R'x) -/
theorem iff_55_58 [Reducibility S] (R : Sym V (.rel m k)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (theirs% "55_58" S R x y) (ours% "55_58" S R x y)) :=
  qimpIffCongr (QL.t4_2 _) (descCongr _ fun _ => descCongr _ fun _ => coreL _ _ (eqExt _))
theorem iff_55_581 [Reducibility S] (T : Sym V (.rel l m)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (theirs% "55_581" S T x y) (ours% "55_581" S x y T)) :=
  qimpIffCongr (QL.t4_2 _) (descCongr _ fun _ => descCongr _ fun _ => coreR _ _ (eqExt _))
theorem iff_55_582 [Reducibility S] {n : Arg} (R : Sym V (.rel m k)) (T : Sym V (.rel l n)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (theirs% "55_582" S R T x y) (ours% "55_582" S R x y T)) :=
  qimpIffCongr (QL.t4_2 _) (descCongr _ fun _ => descCongr _ fun _ => coreB _ _ (eqExt _))
theorem iff_55_583 [Reducibility S] {n : Arg} (R : Sym V (.rel m k)) (T : Sym V (.rel n l)) (x : Sym V k) (y : Sym V l) :
    QThm S (iff (theirs% "55_583" S R T x y) (ours% "55_583" S R x y T)) :=
  qimpIffCongr (QL.t4_2 _) (descCongr _ fun _ => descCongr _ fun _ => coreB _ _ (eqExt _))
theorem iff_55_61 [Reducibility S] {n : Arg} (R : Sym V (.rel m k)) (T : Sym V (.rel n l)) (z : Sym V k) (w : Sym V l) :
    QThm S (iff (theirs% "55_61" S R T z w) (ours% "55_61" S R T z w)) :=
  qimpIffCongr (QL.t4_2 _) (descCongr _ fun _ => coreB _ _ (eqExt _))
/-- R̆_∈ as the description Cnv'R_∈, or as the relation that it is -/
theorem iff_72_504 [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.cls k))) :
    QThm S (iff (theirs% "72_504" S R lam) (ours% "72_504" S R lam)) :=
  qimpIffCongr (QL.t4_2 _) ((qrelCnv.is (qkfunEps.1 R)).at
    (((qmapImg (symEps R)).comp (qmapImgRel lam)).ext (Kind.ext_eqL (Arg.isKind _) lam)))
/-- ✱71·6, P = (R'y) ↓ y: as in ✱55·58. -/
theorem iff_71_6 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (theirs% "71_6" S R) (ours% "71_6" S R)) :=
  qimpIffCongr (QL.t4_2 _) (repl% symCoupleOf core71_6;)
/-- ✱73·43: (ι'x) s̄m̄ (ι'y) with the scopes of ✱73·01 and of ✱30·02 -/
theorem iff_73_43 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (iff (theirs% "73_43" S x y) (ours% "73_43" S x y)) :=
  qandIffCongr (repl% b73Corr corrMem corrSome;) (descCongr _ fun _ => descCongr _ fun _ => core73_43 hx hy _)
/-- ✱71·2: the links stand at (l, k) all three in ours, and at (l, k), (k, l), (l, k) in theirs. Each statement, at all
    types, gives the other. -/
theorem iff_71_2 : whole_theirs% "71_2" ↔ type_of% @PM.q71_2 :=
  ⟨fun h V S k l _ => qandI (qandI (QThm.mp (QThm.mp (@h V k l S _) (QL.t3_26 _ _)) (QL.t3_26 _ _))
      (QThm.mp (QThm.mp (@h V l k S _) (QL.t3_26 _ _)) (QL.t3_27 _ _))) (QThm.mp (@h V k l S _) (QL.t3_27 _ _)),
    fun h V k l S _ => qandI (qandI (QThm.mp (QThm.mp (@h V S k l _) (QL.t3_26 _ _)) (QL.t3_26 _ _))
      (QThm.mp (QThm.mp (@h V S l k _) (QL.t3_26 _ _)) (QL.t3_27 _ _))) (QThm.mp (@h V S k l _) (QL.t3_27 _ _))⟩
/-- ✱40·69: theirs has P⃗ where the print and ours have P⃖; it is ours at the converse of P. -/
theorem theirs_40_69 : @b40_69 V k := fun S _ P α =>
  have mP : KMap S fun Q : Sym V (.rel (.cls k) k) => pʻQ ʻʻₖ α := KMap.comp qproductCongr (qmapImgRel α)
  have s1 : QThm S (iff (symDesc (𝐂ₖ ʻₖ P̆ₖ) fun γ => ∃!ₖ γ ∩ₖ pʻP⃗ₖ ʻʻₖ α) (QF.and (∃̇!ₖ P̆ₖ) (∃!ₖ pʻP⃗ₖ ʻʻₖ α))) :=
    QThm.mp (q40_69 P̆ₖ α) (qiffMp (QThm.mp (qrelataOfConv P) ((show Kind.Ext S (Arg.el _) fun Q : Sym V (.rel (.cls k) k) =>
      iff (symDesc (𝐂ₖ ʻₖ P̆ₖ) fun γ => ∃!ₖ γ ∩ₖ pʻQ ʻʻₖ α) (QF.and (∃̇!ₖ P̆ₖ) (∃!ₖ pʻQ ʻʻₖ α)) from
      Kind.ext_iff (Kind.ext_desc _ fun _ => mP.ext ((qmapInterR _).ext qextNonempty)) (Kind.ext_and (Kind.ext_const _) (mP.ext qextNonempty))) _ _)))
  have e : QThm S (symFldCls P̆ₖ =ₖ symFldCls P) :=
    qsymEqI (qkfunField.1 _) (qkfunField.1 _) fun _ => qiffTrans (qsym33_132 _ _)
      (qiffTrans (q10_11_281 fun _ => qiffTrans (qorIffCongr (qsym31_11 P _ _) (qsym31_11 P _ _)) (QL.t4_31 _ _))
        (qiffSymm (qsym33_132 P _)))
  have x : Kind.Ext S (Arg.el (.cls k)) fun γ : Sym V (.cls k) => ∃!ₖ γ ∩ₖ pʻP⃗ₖ ʻʻₖ α := (qmapInterL _).ext qextNonempty
  have hA : QThm S (imp (symGiven P) (iff (symDesc (𝐂ₖ ʻₖ P) fun γ => ∃!ₖ γ ∩ₖ pʻP⃗ₖ ʻʻₖ α) (symDesc (𝐂ₖ ʻₖ P̆ₖ) fun γ => ∃!ₖ γ ∩ₖ pʻP⃗ₖ ʻʻₖ α))) :=
    qimpIffTrans (qrelField.atUnder (QL.t2_08 _) x) (qimpIffSymm (qimpIffTrans (qrelField.atUnder (qput (qkfunConv.1 P)) x) (qput (QThm.mp e (x _ _)))))
  have hB : QThm S (iff (∃̇!ₖ P̆ₖ) (∃̇!ₖ P)) := qiffTrans (q11_23 _) (q10_11_281 fun _ => q10_11_281 fun _ => qsym31_11 P _ _)
  qiffOfBoth (qfieldGiven P _) (qsyl (QL.t3_26 _ _) (exAll fun _ => exAll fun _ => qholdsGivenM _ _ _))
    (qimpIffTrans hA (qput (qiffTrans s1 (qandCongrL _ hB))))
end Second

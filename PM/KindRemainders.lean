import PM.KindLimitSums
/-!
  Remainders of classes and relations, for ✱80·7 to ✱80·94 (PM/Star80.lean) and ✱81 (PM/Star81.lean): what the proofs
  there use beside the propositions of ✱22 to ✱74 and PM/KindLimitSums.lean.

  For things of any kind and under a hypothesis: ✱24·4 and ✱25·491 on sums less a term, the members of −α, and relations
  whose converse domains have no common member. No sign of the system, no rule and no primitive is added, and the sign
  P_Δ does not occur.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H C : QF V}

section Classes
variable {α β : Sym V (.cls k)}
/-- A value of the variable is a −α under H, if H implies that it is no α; -/
theorem qcomplIn [Reducibility S] {φ : V k.ty} (h : QThm S (imp H (Arg.app k φ ∼∈ₖ α))) :
    QThm S (imp H (Arg.app k φ ∈ₖ −ₖα)) := qsyl h (qiffMpr (qsym22_35 α ((Arg.isKind k).red_p φ)))
/-- and is no α, if H implies that it is a −α. -/
theorem qcomplOut [Reducibility S] {φ : V k.ty} (h : QThm S (imp H (Arg.app k φ ∈ₖ −ₖα))) :
    QThm S (imp H (Arg.app k φ ∼∈ₖ α)) := qsyl h (qiffMp (qsym22_35 α ((Arg.isKind k).red_p φ)))
/-- `β ∩ α = Λ` under H, from `α ∩ β = Λ` under H. -/
theorem qmeetTurn [Reducibility S] (h : QThm S (imp H (α ∩ₖ β =ₖ Λₖ))) : QThm S (imp H (β ∩ₖ α =ₖ Λₖ)) :=
  qeqTransUnder (qput (qsym22_51 β α)) h
/-- α ∩ β = Λ under H, if H implies γ ∩ δ = Λ, α ⊂ γ and β ⊂ δ: at each value, where PM has
    ✱22·48 or ✱22·49, and ✱24·13. -/
theorem qapartSub [Reducibility S] {γ δ : Sym V (.cls k)} (h : QThm S (imp H (γ ∩ₖ δ =ₖ Λₖ)))
    (h1 : QThm S (imp H (α ⊂ₖ γ))) (h2 : QThm S (imp H (β ⊂ₖ δ))) : QThm S (imp H (α ∩ₖ β =ₖ Λₖ)) :=
  qapartUnder fun _ => qabsurd (qapart (qweak (qweak h)) (qsubTake (qweak (qweak h1)) (qweak (QL.t3_27 _ _)))
    (qsubTake (qweak (qweak h2)) (QL.t3_27 _ _)))
/-- `(α ∪ β) − α = β` under H, if H implies α ∩ β = Λ and that a predicative function gives β (✱24·4). -/
theorem qsumLess [Reducibility S] (hβ : QThm S (imp H (symGiven β))) (h : QThm S (imp H (α ∩ₖ β =ₖ Λₖ))) :
    QThm S (imp H ((α ∪ₖ β) −ₖ α =ₖ β)) :=
  qclsEqUnder (qput (qgivenInter _ _)) hβ fun _ => qiffIn
    (qjoinOut (qmeetL (QL.t3_27 _ _)) (qclash (QL.t3_27 _ _) (qweak (qlessNot (QL.t3_27 _ _)))) (QL.t3_27 _ _))
    (qlessIn (qjoinR (QL.t3_27 _ _)) (qabsurd (qapart (qweak (qweak h)) (QL.t3_27 _ _) (qweak (QL.t3_27 _ _)))))
/-- ι'x ∩ ι'y = Λ under H, for the classes that the two are, if H implies x ≠ y (✱51·231). -/
theorem qunitsApart [Reducibility S] {x y : Sym V k} (h : QThm S (imp H (x ≠ₖ y))) :
    QThm S (imp H (symUnit x ∩ₖ symUnit y =ₖ Λₖ)) :=
  qapartUnder fun _ => qabsurd (qclash (qeqTransUnder (qturnUnder (qsyl (qweak (QL.t3_27 _ _)) (qiffMp (qmemUnit _ _))))
    (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ _)))) (qweak (qweak h)))
end Classes

/-- E(X, δ, β) with descriptions for δ and β, that for δ having the larger scope, is extensional in X if E is. -/
theorem qextDesc2 {Φ Ψ : Sym V (.cls k) → QF V} {E : Sym V m → Sym V (.cls k) → Sym V (.cls k) → QF V}
    (h : ∀ δ β, Kind.Ext S (Arg.el m) fun X => E X δ β) :
    Kind.Ext S (Arg.el m) fun X => symDesc Φ fun δ => symDesc Ψ fun β => E X δ β :=
  Kind.ext_desc (F := fun δ X => symDesc Ψ fun β => E X δ β) Φ fun φ =>
    Kind.ext_desc (F := fun β X => E X (Arg.app (.cls k) φ) β) Ψ fun θ => h _ (Arg.app (.cls k) θ)
/-- E(X, Y) with a description for each of the two, that for X having the larger scope, is E of two classes under H, if
    under H each description is that class and E is extensional. -/
theorem qdescPut2 {Φ Ψ : Sym V (.cls k) → QF V} {a b : Sym V (.cls k)}
    {E : Sym V (.cls k) → Sym V (.cls k) → QF V}
    (h : ∀ {G : Sym V (.cls k) → QF V}, Kind.Ext S (Arg.el (.cls k)) G → QThm S (imp H (iff (symDesc Φ G) (G a))))
    (h' : ∀ {G : Sym V (.cls k) → QF V}, Kind.Ext S (Arg.el (.cls k)) G → QThm S (imp H (iff (symDesc Ψ G) (G b))))
    (e : ∀ Y, Kind.Ext S (Arg.el (.cls k)) fun X => E X Y) (e' : ∀ X, Kind.Ext S (Arg.el (.cls k)) (E X)) :
    QThm S (imp H (iff (symDesc Φ fun X => symDesc Ψ (E X)) (E a b))) :=
  qimpIffTrans (h (Kind.ext_desc (F := fun Y X => E X Y) Ψ fun φ => e (Arg.app (.cls k) φ))) (h' (e' a))
/-- `γ − α = δ − β` with four descriptions of classes for γ, α, δ and β, that for γ having the largest scope, is under H
    the same of four classes, if under H each description is that class. -/
theorem qdescLess [Reducibility S] {Φ₁ Φ₂ Φ₃ Φ₄ : Sym V (.cls k) → QF V} {a b c d : Sym V (.cls k)}
    (h₁ : ∀ {G : Sym V (.cls k) → QF V}, Kind.Ext S (Arg.el (.cls k)) G → QThm S (imp H (iff (symDesc Φ₁ G) (G a))))
    (h₂ : ∀ {G : Sym V (.cls k) → QF V}, Kind.Ext S (Arg.el (.cls k)) G → QThm S (imp H (iff (symDesc Φ₂ G) (G b))))
    (h₃ : ∀ {G : Sym V (.cls k) → QF V}, Kind.Ext S (Arg.el (.cls k)) G → QThm S (imp H (iff (symDesc Φ₃ G) (G c))))
    (h₄ : ∀ {G : Sym V (.cls k) → QF V}, Kind.Ext S (Arg.el (.cls k)) G → QThm S (imp H (iff (symDesc Φ₄ G) (G d)))) :
    QThm S (imp H (iff (symDesc Φ₁ fun γ => symDesc Φ₂ fun α => symDesc Φ₃ fun δ => symDesc Φ₄ fun β =>
      γ −ₖ α =ₖ δ −ₖ β) (a −ₖ b =ₖ c −ₖ d))) :=
  qimpIffTrans (qdescPut2 (E := fun γ α => symDesc Φ₃ fun δ => symDesc Φ₄ fun β => γ −ₖ α =ₖ δ −ₖ β) h₁ h₂
      (fun α => qextDesc2 fun _ _ => (qmapDiffL α).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun γ => qextDesc2 fun _ _ => (qmapDiffR γ).ext (Kind.ext_eqL (Arg.isKind _) _))
    (qdescPut2 (E := fun δ β => a −ₖ b =ₖ δ −ₖ β) h₃ h₄ (fun β => (qmapDiffL β).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun δ => (qmapDiffR δ).ext (Kind.ext_eqR (Arg.isKind _) _))

section Relations
variable {P Q M : Sym V (.rel k l)}
/-- `M ∸ Q = M ∩̇ P` under H, if H implies M ⪽ P ⊍ Q and ᗡ'P ∩ ᗡ'Q = Λ, for the classes that ᗡ'P and ᗡ'Q are, at each
    pair of values; PM has it from ✱25·491 and ✱33·33. -/
theorem qlessOther [Reducibility S] (s : QThm S (imp H (M ⪽ₖ P ⊍ₖ Q)))
    (d : QThm S (imp H (symCdomCls P ∩ₖ symCdomCls Q =ₖ Λₖ))) : QThm S (imp H (M ∩̇ₖ ∸ₖQ =ₖ M ∩̇ₖ P)) :=
  qrelEqUnder (qput (qgivenRInter _ _)) (qput (qgivenRInter _ _)) fun φ θ => qiffIn
    (have m := qrMeetL (QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (M ∩̇ₖ ∸ₖQ) (Arg.app l θ)))
     qrMeetIn m (qrJoinOut (qrSubTake (qweak s) m) (QL.t3_27 _ _)
       (qclash (QL.t3_27 _ _) (qweak (qrLessNot (QL.t3_27 _ _))))))
    (qrLessIn (qrMeetL (QL.t3_27 _ _)) (qabsurd (qapart (qweak (qweak d)) (qcdomHas (qweak (qrMeetR (QL.t3_27 _ _))))
      (qcdomHas (QL.t3_27 _ _)))))
/-- `M = (M ∸ Q) ⊍ (M ∸ P)` under H, if H implies ᗡ'P ∩ ᗡ'Q = Λ, for the classes that the two are, and that a
    predicative function gives M, at each pair of values; PM has it from ✱25·493 and ✱33·33. -/
theorem qlessSum [Reducibility S] (hM : QThm S (imp H (symGiven M)))
    (d : QThm S (imp H (symCdomCls P ∩ₖ symCdomCls Q =ₖ Λₖ))) :
    QThm S (imp H (M =ₖ (M ∩̇ₖ ∸ₖQ) ⊍ₖ (M ∩̇ₖ ∸ₖP))) :=
  qrelEqUnder hM (qput (qgivenRUnion _ _)) fun φ θ => qiffIn
    (qcases (symHolds (Arg.app k φ) Q (Arg.app l θ)) (qrJoinR (qrLessIn (qweak (QL.t3_27 _ _)) (qabsurd (qapart
        (qweak (qweak (qweak d))) (qcdomHas (QL.t3_27 _ _)) (qcdomHas (qweak (QL.t3_27 _ _)))))))
      (qrJoinL (qrLessIn (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))))
    (qrJoinOut (QL.t3_27 _ _) (qrMeetL (QL.t3_27 _ _)) (qrMeetL (QL.t3_27 _ _)))
/-- `M ↾ κ = M ↾ −λ` under H, if H implies κ ∩ λ = Λ and ᗡ'M = κ ∪ λ, for the class that ᗡ'M is; -/
theorem qlimOther [Reducibility S] {κ lam : Sym V (.cls l)} (c : QThm S (imp H (symCdomCls M =ₖ κ ∪ₖ lam)))
    (d : QThm S (imp H (κ ∩ₖ lam =ₖ Λₖ))) : QThm S (imp H (M ↾ₖ κ =ₖ M ↾ₖ −ₖlam)) :=
  qrelEqUnder (qput (qgivenLimCdom _ _)) (qput (qgivenLimCdom _ _)) fun φ θ => qiffIn
    (qlimIn (qlimL (QL.t3_27 _ _)) (qcomplIn (qabsurd (qapart (qweak (qweak d)) (qweak (qlimR (QL.t3_27 _ _)))
      (QL.t3_27 _ _)))))
    (have m := qlimL (QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (M ↾ₖ −ₖlam) (Arg.app l θ)))
     qlimIn m (qjoinOut (qeqTake (qweak c) (qcdomHas m)) (QL.t3_27 _ _)
       (qclash (QL.t3_27 _ _) (qweak (qcomplOut (qlimR (QL.t3_27 _ _)))))))
/-- and `M ↾ −λ = M ∸ P ↾ λ` under H, if H implies M ⪽ P. -/
theorem qlimLess [Reducibility S] (lam : Sym V (.cls l)) (s : QThm S (imp H (M ⪽ₖ P))) :
    QThm S (imp H (M ↾ₖ −ₖlam =ₖ M ∩̇ₖ ∸ₖ(P ↾ₖ lam))) :=
  qrelEqUnder (qput (qgivenLimCdom _ _)) (qput (qgivenRInter _ _)) fun _ _ => qiffIn
    (qrLessIn (qlimL (QL.t3_27 _ _)) (qrefute (qlimR (QL.t3_27 _ _)) (qweak (qcomplOut (qlimR (QL.t3_27 _ _))))))
    (qlimIn (qrMeetL (QL.t3_27 _ _)) (qcomplIn (qrefute (qlimIn (qrSubTake (qweak (qweak s))
      (qweak (qrMeetL (QL.t3_27 _ _)))) (QL.t3_27 _ _)) (qweak (qrLessNot (QL.t3_27 _ _))))))
/-- `ᗡ'P ∩ ᗡ'Q = Λ` for the classes that the two are, from the same with the descriptions. -/
theorem qcdomsMeet [Reducibility S] (P Q : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
      (symCdomCls P ∩ₖ symCdomCls Q =ₖ Λₖ)) :=
  qsyl (qrelCdom.imp P (G := fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ) (Kind.ext_desc
    (F := fun δ γ => γ ∩ₖ δ =ₖ Λₖ) _ fun δ => (qmapInterL (Arg.app _ δ)).ext (Kind.ext_eqL (Arg.isKind _) _)))
    (qcdomMeet _ Q)
/-- x ∈ D'M under H, for the class that D'M is, from xMy under H, -/
theorem qdomHas [Reducibility S] {x : Sym V k} {y : Sym V l} (h : QThm S (imp H (symHolds x M y))) :
    QThm S (imp H (x ∈ₖ symDomCls M)) := qsyl (qexIn (qextHoldsR M x) (qsyl h (qholdsRight x M y)) h)
  (qiffMpr (qsym33_13 M x))
/-- and from it, what follows from xMy at each value of y. -/
theorem qdomOut [Reducibility S] {x : Sym V k} (h : QThm S (imp H (x ∈ₖ symDomCls M)))
    (h1 : ∀ θ, QThm S (imp (QF.and H (symHolds x M (Arg.app l θ))) C)) : QThm S (imp H C) :=
  qexOut (qsyl h (qiffMp (qsym33_13 M x))) h1
/-- y = z under H, for any x, y and z, from M ∈ Cls → 1, xMy and xMz under H (✱71·171). -/
theorem qmanyOut [Reducibility S] {x : Sym V k} {y z : Sym V l} (h : QThm S (imp H (M ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (h1 : QThm S (imp H (symHolds x M y))) (h2 : QThm S (imp H (symHolds x M z))) : QThm S (imp H (y =ₖ z)) :=
  qimpMpH (qcomp h1 h2) (qsyl h (qmanyAny M x y z))
/-- μ ∈ D''(ιν)(Φν) under H, for any Φ, from R ∈ (ιν)(Φν) and μ = D'R under H, for the class that D'R is, -/
theorem qdomsIn [Reducibility S] {Φ : Sym V (.cls (.rel k l)) → QF V} {R : Sym V (.rel k l)} {μ : Sym V (.cls k)}
    (h : QThm S (imp H (symDesc Φ fun ν => R ∈ₖ ν))) (e : QThm S (imp H (μ =ₖ symDomCls R))) :
    QThm S (imp H (symDesc Φ fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)) :=
  qsyl (qexIn (G := fun R => QF.and (symDesc Φ fun ν => R ∈ₖ ν) (μ =ₖ symDomCls R)) (Kind.ext_and (qextMemDesc Φ)
      (qkfunDom.ext (Kind.ext_eqR (Arg.isKind _) μ))) (qsyl h (qdescOut Φ fun _ => qmemGiven R _)) (qcomp h e))
    (qiffMpr (qdescDoms Φ μ))
/-- and from it, what follows from the two at each value of R. -/
theorem qdomsOut [Reducibility S] {Φ : Sym V (.cls (.rel k l)) → QF V} {μ : Sym V (.cls k)}
    (h : QThm S (imp H (symDesc Φ fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)))
    (h1 : ∀ ρ, QThm S (imp (QF.and H (QF.and (symDesc Φ fun ν => Arg.app (.rel k l) ρ ∈ₖ ν)
      (μ =ₖ symDomCls (Arg.app (.rel k l) ρ)))) C)) : QThm S (imp H C) := qexOut (qsyl h (qiffMp (qdescDoms Φ μ))) h1
end Relations
end PM

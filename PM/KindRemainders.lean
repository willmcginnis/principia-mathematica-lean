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
/-- α ∩ β = Λ under H, if H implies γ ∩ δ = Λ, α ⊂ γ and β ⊂ δ (✱22·49, ✱24·13). -/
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

section Relations
variable {P Q M : Sym V (.rel k l)}
/-- `M ∸ Q = M ∩̇ P` under H, if H implies M ⪽ P ⊍ Q and ᗡ'P ∩ ᗡ'Q = Λ, for the classes that ᗡ'P and ᗡ'Q are (✱25·491,
    ✱33·33). -/
theorem qlessOther [Reducibility S] (s : QThm S (imp H (M ⪽ₖ P ⊍ₖ Q)))
    (d : QThm S (imp H (symCdomCls P ∩ₖ symCdomCls Q =ₖ Λₖ))) : QThm S (imp H (M ∩̇ₖ ∸ₖQ =ₖ M ∩̇ₖ P)) :=
  qrelEqUnder (qput (qgivenRInter _ _)) (qput (qgivenRInter _ _)) fun φ θ => qiffIn
    (have m := qrMeetL (QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (M ∩̇ₖ ∸ₖQ) (Arg.app l θ)))
     qrMeetIn m (qrJoinOut (qrSubTake (qweak s) m) (QL.t3_27 _ _)
       (qclash (QL.t3_27 _ _) (qweak (qrLessNot (QL.t3_27 _ _))))))
    (qrLessIn (qrMeetL (QL.t3_27 _ _)) (qabsurd (qapart (qweak (qweak d)) (qcdomHas (qweak (qrMeetR (QL.t3_27 _ _))))
      (qcdomHas (QL.t3_27 _ _)))))
/-- `M = (M ∸ Q) ⊍ (M ∸ P)` under H, if H implies ᗡ'P ∩ ᗡ'Q = Λ, for the classes that the two are, and that a
    predicative function gives M (✱25·493, ✱33·33). -/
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
end Relations
end PM

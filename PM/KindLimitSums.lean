import PM.KindSubrelations
/-!
  Steps under a hypothesis, and limited relations and sums, for ✱80·1 to ✱80·69 (PM/Star80.lean): what the proofs there
    use beside the propositions of ✱22 to ✱74 and PM/KindSubrelations.lean.

  Inference under a hypothesis H: products, cases, refutation and existence, each from propositions of ✱2 to ✱4 and ✱10.
    For things of any kind: ✱35·31, ✱35·412 and ✱35·644 on R ↾ β, ✱23·72, and ✱33·241. No sign of the system, no rule
    and no primitive is added, and the sign P_Δ does not occur.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## Steps under a hypothesis -/
section Steps
variable {H A B C : QF V}
/-- What H implies, H . A implies (✱3·41). -/
theorem qweak (h : QThm S (imp H C)) : QThm S (imp (QF.and H A) C) := qsyl (QL.t3_26 _ _) h
/-- `A ⊃ C` under H, from C under H . A (✱3·3). -/
theorem qded (h : QThm S (imp (QF.and H A) C)) : QThm S (imp H (imp A C)) := QThm.mp h (QL.t3_3 _ _ _)
/-- ∼A under H, if H . A implies it (✱2·01). -/
theorem qabsurd (h : QThm S (imp (QF.and H A) (.neg A))) : QThm S (imp H (.neg A)) := qsyl (qded h) (QL.t2_01 _)
/-- `A . ≡ . B` under H, from B under H . A and A under H . B. -/
theorem qiffIn (h1 : QThm S (imp (QF.and H A) B)) (h2 : QThm S (imp (QF.and H B) A)) : QThm S (imp H (iff A B)) :=
  qiffUnder (qded h1) (qded h2)
/-- C under H, if H implies A ∨ B, and C follows under H . A and under H . B (✱3·44). -/
theorem qorOut (h : QThm S (imp H (.or A B))) (h1 : QThm S (imp (QF.and H A) C)) (h2 : QThm S (imp (QF.and H B) C)) :
    QThm S (imp H C) := qimpMpH h (qsyl (qcomp (qded h1) (qded h2)) (QL.t3_44 _ _ _))
/-- Anything under H, if H implies A and ∼A (✱2·24). -/
theorem qclash (h1 : QThm S (imp H A)) (h2 : QThm S (imp H (.neg A))) : QThm S (imp H C) :=
  qimpMpH h2 (qsyl h1 (QL.t2_24 _ _))
/-- ∼A under H, if H . A implies B and ∼B (✱2·01). -/
theorem qrefute (h1 : QThm S (imp (QF.and H A) B)) (h2 : QThm S (imp (QF.and H A) (.neg B))) :
    QThm S (imp H (.neg A)) := qsyl (qded (qclash h1 h2)) (QL.t2_01 _)
/-- C under H, if H implies (∃x) . Dx, and C follows under H . Dx for every x (✱10·23). -/
theorem qexOut {τ : Ty} {D : V τ → QF V} (h : QThm S (imp H (ex D))) (h1 : ∀ x, QThm S (imp (QF.and H (D x)) C)) :
    QThm S (imp H C) := qsyl (qcomp (QL.t2_08 _) h) (qexR h1)
end Steps

/-! ## Membership and relations under a hypothesis -/
section Members
variable {H C : QF V} {α β : Sym V (.cls k)} {X Y : Sym V k} {P Q R T : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
/-- GX under H, if H implies GY and X = Y, for an extensional G (✱13·12). -/
theorem qextPut [Reducibility S] {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) (e : QThm S (imp H (X =ₖ Y)))
    (h : QThm S (imp H (G Y))) : QThm S (imp H (G X)) := qmprIff h (qsyl e (hG X Y))
/-- GY under H, if H implies GX and X = Y, for an extensional G (✱13·12). -/
theorem qextGet [Reducibility S] {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) (e : QThm S (imp H (X =ₖ Y)))
    (h : QThm S (imp H (G X))) : QThm S (imp H (G Y)) := qmpIff h (qsyl e (hG X Y))
/-- (∃Y) . GY under H, if H implies GX and that a predicative function gives X, for an extensional G (✱10·24). -/
theorem qexIn [Reducibility S] {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) (hX : QThm S (imp H (symGiven X)))
    (h : QThm S (imp H (G X))) : QThm S (imp H (symEx G)) := qimpMpH h (qexUnder hG hX)
/-- X ∈ α ∩ β under H, from X ∈ α and X ∈ β under H; -/
theorem qmeetIn [Reducibility S] (h1 : QThm S (imp H (X ∈ₖ α))) (h2 : QThm S (imp H (X ∈ₖ β))) :
    QThm S (imp H (X ∈ₖ α ∩ₖ β)) := qsyl (qcomp h1 h2) (qiffMpr (qsym22_33 _ _ _))
/-- from it, X ∈ α -/
theorem qmeetL [Reducibility S] (h : QThm S (imp H (X ∈ₖ α ∩ₖ β))) : QThm S (imp H (X ∈ₖ α)) :=
  qsyl (qsyl h (qiffMp (qsym22_33 _ _ _))) (QL.t3_26 _ _)
/-- and X ∈ β. -/
theorem qmeetR [Reducibility S] (h : QThm S (imp H (X ∈ₖ α ∩ₖ β))) : QThm S (imp H (X ∈ₖ β)) :=
  qsyl (qsyl h (qiffMp (qsym22_33 _ _ _))) (QL.t3_27 _ _)
/-- X ∈ α − β under H, from X ∈ α and X ∼∈ β under H; -/
theorem qlessIn [Reducibility S] (h1 : QThm S (imp H (X ∈ₖ α))) (h2 : QThm S (imp H (X ∼∈ₖ β))) :
    QThm S (imp H (X ∈ₖ α −ₖ β)) := qsyl (qcomp h1 h2) (qiffMpr (qsym22_32 _ _ _))
/-- from it, X ∼∈ β. (X ∈ α is `qmeetL`.) -/
theorem qlessNot [Reducibility S] (h : QThm S (imp H (X ∈ₖ α −ₖ β))) : QThm S (imp H (X ∼∈ₖ β)) :=
  qsyl (qsyl h (qiffMp (qsym22_32 _ _ _))) (QL.t3_27 _ _)
/-- X ∈ α ∪ β under H, from X ∈ α under H, -/
theorem qjoinL [Reducibility S] (h : QThm S (imp H (X ∈ₖ α))) : QThm S (imp H (X ∈ₖ α ∪ₖ β)) :=
  qsyl (qsyl h (QL.t2_2 _ _)) (qiffMpr (qsym22_34 _ _ _))
/-- or from X ∈ β under H; -/
theorem qjoinR [Reducibility S] (h : QThm S (imp H (X ∈ₖ β))) : QThm S (imp H (X ∈ₖ α ∪ₖ β)) :=
  qsyl (qsyl h (qorIn _ _)) (qiffMpr (qsym22_34 _ _ _))
/-- and from it, what follows from each of the two. -/
theorem qjoinOut [Reducibility S] (h : QThm S (imp H (X ∈ₖ α ∪ₖ β))) (h1 : QThm S (imp (QF.and H (X ∈ₖ α)) C))
    (h2 : QThm S (imp (QF.and H (X ∈ₖ β)) C)) : QThm S (imp H C) := qorOut (qsyl h (qiffMp (qsym22_34 _ _ _))) h1 h2
/-- X ∈ β under H, from X ∈ α and α ⊂ β under H, -/
theorem qsubTake [Reducibility S] (h : QThm S (imp H (α ⊂ₖ β))) (m : QThm S (imp H (X ∈ₖ α))) :
    QThm S (imp H (X ∈ₖ β)) := qsyl (qcomp m h) (qsym22_46 _ _ _)
/-- from X ∈ α and α = β under H, -/
theorem qeqTake [Reducibility S] (h : QThm S (imp H (α =ₖ β))) (m : QThm S (imp H (X ∈ₖ α))) :
    QThm S (imp H (X ∈ₖ β)) := qextGet (G := fun α => X ∈ₖ α) (qextMemCls X) h m
/-- or from X ∈ α and β = α under H. -/
theorem qeqTakeR [Reducibility S] (h : QThm S (imp H (β =ₖ α))) (m : QThm S (imp H (X ∈ₖ α))) :
    QThm S (imp H (X ∈ₖ β)) := qextPut (G := fun α => X ∈ₖ α) (qextMemCls X) h m
/-- Anything under H, from X ∈ α, X ∈ β and α ∩ β = Λ under H (✱24·39). -/
theorem qapart [Reducibility S] (h : QThm S (imp H (α ∩ₖ β =ₖ Λₖ))) (h1 : QThm S (imp H (X ∈ₖ α)))
    (h2 : QThm S (imp H (X ∈ₖ β))) : QThm S (imp H C) :=
  qclash (qeqTake h (qmeetIn h1 h2)) (qput (qsym24_105 X))
/-- α ∩ β = Λ under H, if H implies, at each value of the variable, that an α is no β (✱24·39). -/
theorem qapartUnder [Reducibility S] (h : ∀ φ, QThm S (imp (QF.and H (Arg.app k φ ∈ₖ α)) (Arg.app k φ ∼∈ₖ β))) :
    QThm S (imp H (α ∩ₖ β =ₖ Λₖ)) := qsyl (q10_11_21 fun φ => qded (h φ)) (qiffMpr (qsym24_39 _ _))
/-- x(R ∩̇ T)y under H, from xRy and xTy under H; -/
theorem qrMeetIn [Reducibility S] (h1 : QThm S (imp H (symHolds x R y))) (h2 : QThm S (imp H (symHolds x T y))) :
    QThm S (imp H (symHolds x (R ∩̇ₖ T) y)) := qsyl (qcomp h1 h2) (qiffMpr (qsym23_33 _ _ _ _))
/-- from it, xRy -/
theorem qrMeetL [Reducibility S] (h : QThm S (imp H (symHolds x (R ∩̇ₖ T) y))) : QThm S (imp H (symHolds x R y)) :=
  qsyl (qsyl h (qiffMp (qsym23_33 _ _ _ _))) (QL.t3_26 _ _)
/-- and xTy. -/
theorem qrMeetR [Reducibility S] (h : QThm S (imp H (symHolds x (R ∩̇ₖ T) y))) : QThm S (imp H (symHolds x T y)) :=
  qsyl (qsyl h (qiffMp (qsym23_33 _ _ _ _))) (QL.t3_27 _ _)
/-- The same for R ∸ T, at values of the variables: x(R ∸ T)y under H, from xRy and ∼(xTy) under H; -/
theorem qrLessIn [Reducibility S] {φ : V k.ty} {θ : V l.ty} (h1 : QThm S
    (imp H (symHolds (Arg.app k φ) R (Arg.app l θ))))
    (h2 : QThm S (imp H (.neg (symHolds (Arg.app k φ) T (Arg.app l θ))))) :
    QThm S (imp H (symHolds (Arg.app k φ) (R ∩̇ₖ ∸ₖT) (Arg.app l θ))) := qrMeetIn h1
        (qsyl h2 (qiffMpr (qcomplRAt T φ θ)))
/-- and from it, ∼(xTy). -/
theorem qrLessNot [Reducibility S] {φ : V k.ty} {θ : V l.ty}
    (h : QThm S (imp H (symHolds (Arg.app k φ) (R ∩̇ₖ ∸ₖT) (Arg.app l θ)))) :
    QThm S (imp H (.neg (symHolds (Arg.app k φ) T (Arg.app l θ)))) := qsyl (qrMeetR h) (qiffMp (qcomplRAt T φ θ))
/-- x(R ⊍ T)y under H, from xRy under H, -/
theorem qrJoinL [Reducibility S] (h : QThm S (imp H (symHolds x R y))) : QThm S (imp H (symHolds x (R ⊍ₖ T) y)) :=
  qsyl (qsyl h (QL.t2_2 _ _)) (qiffMpr (qsym23_34 _ _ _ _))
/-- or from xTy under H; -/
theorem qrJoinR [Reducibility S] (h : QThm S (imp H (symHolds x T y))) : QThm S (imp H (symHolds x (R ⊍ₖ T) y)) :=
  qsyl (qsyl h (qorIn _ _)) (qiffMpr (qsym23_34 _ _ _ _))
/-- and from it, what follows from each of the two. -/
theorem qrJoinOut [Reducibility S] (h : QThm S (imp H (symHolds x (R ⊍ₖ T) y)))
    (h1 : QThm S (imp (QF.and H (symHolds x R y)) C)) (h2 : QThm S (imp (QF.and H (symHolds x T y)) C)) :
    QThm S (imp H C) := qorOut (qsyl h (qiffMp (qsym23_34 _ _ _ _))) h1 h2
/-- x(R ↾ γ)y under H, from xRy and y ∈ γ under H; -/
theorem qlimIn [Reducibility S] {γ : Sym V (.cls l)} (h1 : QThm S (imp H (symHolds x R y)))
    (h2 : QThm S (imp H (y ∈ₖ γ))) : QThm S (imp H (symHolds x (R ↾ₖ γ) y)) :=
  qsyl (qcomp h1 h2) (qiffMpr (qsym35_101 R γ x y))
/-- from it, xRy -/
theorem qlimL [Reducibility S] {γ : Sym V (.cls l)} (h : QThm S (imp H (symHolds x (R ↾ₖ γ) y))) :
    QThm S (imp H (symHolds x R y)) := qsyl (qsyl h (qiffMp (qsym35_101 R γ x y))) (QL.t3_26 _ _)
/-- and y ∈ γ. -/
theorem qlimR [Reducibility S] {γ : Sym V (.cls l)} (h : QThm S (imp H (symHolds x (R ↾ₖ γ) y))) :
    QThm S (imp H (y ∈ₖ γ)) := qsyl (qsyl h (qiffMp (qsym35_101 R γ x y))) (QL.t3_27 _ _)
/-- xTy under H, from xRy and R ⪽ T under H, -/
theorem qrSubTake [Reducibility S] (h : QThm S (imp H (R ⪽ₖ T))) (m : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (symHolds x T y)) := qsyl (qcomp m h) (qsym23_46 _ _ _ _)
/-- or from xRy and R = T under H. -/
theorem qrEqTake [Reducibility S] (h : QThm S (imp H (R =ₖ T))) (m : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (symHolds x T y)) := qextGet (G := fun R => symHolds x R y) (qextHoldsAny x y) h m  
/-- xRy asserts that a predicative function gives x. -/
theorem qholdsLeft [Reducibility S] (x : Sym V k) (R : Sym V (.rel k l)) (y : Sym V l) :
    QThm S (imp (symHolds x R y) (symGiven x)) := qsyl (qholdsGivenAll x R y) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
/-- xRy asserts that a predicative function gives y. -/
theorem qholdsRight [Reducibility S] (x : Sym V k) (R : Sym V (.rel k l)) (y : Sym V l) :
    QThm S (imp (symHolds x R y) (symGiven y)) := qsyl (qholdsGivenAll x R y) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
/-- y ∈ ᗡ'R under H, for the class that ᗡ'R is, from xRy under H, -/
theorem qcdomHas [Reducibility S] (h : QThm S (imp H (symHolds x R y))) : QThm S (imp H (y ∈ₖ symCdomCls R)) :=
  qsyl (qexIn (qextHoldsL R y) (qsyl h (qholdsLeft x R y)) h) (qiffMpr (qsym33_131 R y))
/-- and from it, what follows from xRy at each value of x. -/
theorem qcdomOut [Reducibility S] (h : QThm S (imp H (y ∈ₖ symCdomCls R)))
    (h1 : ∀ φ, QThm S (imp (QF.and H (symHolds (Arg.app k φ) R y)) C)) : QThm S (imp H C) :=
  qexOut (qsyl h (qiffMp (qsym33_131 R y))) h1
/-- X = X under H, if H implies that a predicative function gives X (✱13·15). -/
theorem qeqSelf [Reducibility S] (h : QThm S (imp H (symGiven X))) : QThm S (imp H (X =ₖ X)) :=
  qsyl h (qgivenImp (G := fun X => X =ₖ X) (KMap.extEq .id .id) (fun φ => (Arg.isKind k).reflX
      ((Arg.isKind k).red_p φ)) X)
/-- x(x ↓ y)y under H, for the relation that x ↓ y is, if H implies that predicative functions give x and y; -/
theorem qpairHas [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (symHolds x (symPair x y) y)) := qsyl (qcomp (qeqSelf hx) (qeqSelf hy)) (qiffMpr (qpairAt x x y y))
/-- and at values of the variables. -/
theorem qpairHasAt [Reducibility S] (φ : V k.ty) (θ : V l.ty) :
    QThm S (symHolds (Arg.app k φ) (symPair (Arg.app k φ) (Arg.app l θ)) (Arg.app l θ)) :=
  QThm.mp (QL.t2_08 (symGiven (Λₖ : Sym V (.cls k)))) (qpairHas (qput ((Arg.isKind k).red_p φ))
    (qput ((Arg.isKind l).red_p θ)))
/-- y ∈ ι'y under H, for the class that ι'y is, if H implies that a predicative function gives y (✱51·16). -/
theorem qunitHas [Reducibility S] (h : QThm S (imp H (symGiven X))) : QThm S (imp H (X ∈ₖ symUnit X)) :=
  qsyl (qeqSelf h) (qiffMpr (qmemUnit X X))
/-- x = z under H, for any x, y and z, from R ∈ 1 → Cls, xRy and zRy under H (✱71·17). -/
theorem qoneOut [Reducibility S] {z : Sym V k} (h : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (h1 : QThm S (imp H (symHolds x R y)))
    (h2 : QThm S (imp H (symHolds z R y))) : QThm S (imp H (x =ₖ z)) :=
  qimpMpH (qcomp h1 h2) (qsyl (qoneGives h) (quniqAny R x z y))
/-- P ⪽ Q under H, from the same at values of the variables. -/
theorem qrSubOf [Reducibility S] (h : ∀ φ θ, QThm S (imp (QF.and H (symHolds (Arg.app k φ) P (Arg.app l θ)))
    (symHolds (Arg.app k φ) Q (Arg.app l θ)))) : QThm S (imp H (P ⪽ₖ Q)) :=
  q10_11_21 fun φ => q10_11_21 fun θ => qded (h φ θ)
/-- R ⪽ P ⊍ T under H, if H implies R ⪽ P, -/
theorem qrSubL [Reducibility S] (h : QThm S (imp H (R ⪽ₖ P))) (T : Sym V (.rel k l)) : QThm S (imp H (R ⪽ₖ P ⊍ₖ T)) :=
  qrSubOf fun _ _ => qrJoinL (qrSubTake (qweak h) (QL.t3_27 _ _))
/-- and R ⪽ T ⊍ P. -/
theorem qrSubR [Reducibility S] (h : QThm S (imp H (R ⪽ₖ P))) (T : Sym V (.rel k l)) : QThm S (imp H (R ⪽ₖ T ⊍ₖ P)) :=
  qrSubOf fun _ _ => qrJoinR (qrSubTake (qweak h) (QL.t3_27 _ _))
/-- R ⪽ U under H, if H implies R ⪽ P and P ⪽ U (✱23·44). -/
theorem qrSubTrans [Reducibility S] {U : Sym V (.rel k l)} (h : QThm S (imp H (R ⪽ₖ P))) (h' : QThm S (imp H (P ⪽ₖ U)))
    :
    QThm S (imp H (R ⪽ₖ U)) := qsyl (qcomp h h') (qsym23_44 _ _ _)
/-- `∃!(ιμ)(Φμ)` under H, from X ∈ (ιμ)(Φμ) under H, for any Φ and X; -/
theorem qdescHas [Reducibility S] {Φ : Sym V (.cls k) → QF V} (h : QThm S (imp H (symDesc Φ fun μ => X ∈ₖ μ))) :
    QThm S (imp H (symDesc Φ fun μ => ∃!ₖ μ)) := qsyl h (qdescMono Φ fun _ => qexOfMem X _)
/-- and from it, what follows from X ∈ (ιμ)(Φμ) at each value of X. -/
theorem qdescHasOut [Reducibility S] {Φ : Sym V (.cls k) → QF V} (h : QThm S (imp H (symDesc Φ fun μ => ∃!ₖ μ)))
    (h1 : ∀ φ, QThm S (imp (QF.and H (symDesc Φ fun μ => Arg.app k φ ∈ₖ μ)) C)) : QThm S (imp H C) :=
  qexOut (qsyl h (qiffMp (qdescSome Φ))) h1
/-- `κ ∩ ᗡ'Q = Λ`, for the class that ᗡ'Q is, from the same with the description ᗡ'Q. -/
theorem qcdomMeet [Reducibility S] (β : Sym V (.cls l)) (Q : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ Q) fun γ => β ∩ₖ γ =ₖ Λₖ) (β ∩ₖ symCdomCls Q =ₖ Λₖ)) :=
  qrelCdom.imp Q ((qmapInterR β).ext (Kind.ext_eqL (Arg.isKind _) _))
end Members

/-! ## Classes less a class, and with it again -/
section Remainders
variable {H : QF V} {α β : Sym V (.cls k)}
/-- `(α − β) ∩ β = Λ`. -/
theorem qremApart [Reducibility S] (α β : Sym V (.cls k)) : QThm S (imp H ((α −ₖ β) ∩ₖ β =ₖ Λₖ)) :=
  qapartUnder fun _ => qlessNot (QL.t3_27 _ _)
/-- `α ∩ (β − α) = Λ` (✱24·21). -/
theorem qremApartR [Reducibility S] (α β : Sym V (.cls k)) : QThm S (imp H (α ∩ₖ (β −ₖ α) =ₖ Λₖ)) :=
  qapartUnder fun _ => qrefute (qweak (QL.t3_27 _ _)) (qlessNot (QL.t3_27 _ _))
/-- `(α ∩ β) ∩ (α − β) = Λ`. -/
theorem qsplitApart [Reducibility S] (α β : Sym V (.cls k)) : QThm S (imp H ((α ∩ₖ β) ∩ₖ (α −ₖ β) =ₖ Λₖ)) :=
  qapartUnder fun _ => qrefute (qmeetR (qweak (QL.t3_27 _ _))) (qlessNot (QL.t3_27 _ _))
/-- ✱24·41 `(α ∩ β) ∪ (α − β) = α` under H, if H implies that a predicative function gives α. -/
theorem qsym24_41 [Reducibility S] (hα : QThm S (imp H (symGiven α))) (β : Sym V (.cls k)) :
    QThm S (imp H ((α ∩ₖ β) ∪ₖ (α −ₖ β) =ₖ α)) :=
  qclsEqUnder (qput (qgivenUnion _ _)) hα fun φ => qiffIn
    (qjoinOut (QL.t3_27 _ _) (qmeetL (QL.t3_27 _ _)) (qmeetL (QL.t3_27 _ _)))
    (qcases (Arg.app k φ ∈ₖ β) (qjoinL (qmeetIn (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)))
      (qjoinR (qlessIn (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))))
/-- `(α − β) ∪ β = α` under H, if H implies β ⊂ α and that a predicative function gives α (✱24·411). -/
theorem qlessBack [Reducibility S] (hα : QThm S (imp H (symGiven α))) (h : QThm S (imp H (β ⊂ₖ α))) :
    QThm S (imp H ((α −ₖ β) ∪ₖ β =ₖ α)) :=
  qclsEqUnder (qput (qgivenUnion _ _)) hα fun φ => qiffIn
    (qjoinOut (QL.t3_27 _ _) (qmeetL (QL.t3_27 _ _)) (qsubTake (qweak (qweak h)) (QL.t3_27 _ _)))
    (qcases (Arg.app k φ ∈ₖ β) (qjoinR (QL.t3_27 _ _)) (qjoinL (qlessIn (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))))
/-- ι'x ⊂ α under H, for the class that ι'x is, if H implies x ∈ α (✱51·2). -/
theorem qiotaSubUnder [Reducibility S] {x : Sym V k} (h : QThm S (imp H (x ∈ₖ α))) : QThm S (imp H (symUnit x ⊂ₖ α)) :=
  q10_11_21 fun _ => qded (qextPut (G := fun X => X ∈ₖ α) (qextMem α) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ _)))
      (qweak h))
end Remainders

/-! ## Sums of relations, and limited relations -/
section Sums
variable (R T P Q : Sym V (.rel k l)) (β γ : Sym V (.cls l))
/-- ✱23·72 for things of any kind: `R ⪽ P . S ⪽ Q . ⊃ . R ⊍ S ⪽ P ⊍ Q`. -/
theorem qsubSum [Reducibility S] : QThm S (imp (QF.and (R ⪽ₖ P) (T ⪽ₖ Q)) (R ⊍ₖ T ⪽ₖ P ⊍ₖ Q)) :=
  q10_11_21 fun φ => q10_11_21 fun θ => qsyl (qandMono
      (q11_1 (fun φ θ => imp (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) P (Arg.app l θ))) φ θ)
      (q11_1 (fun φ θ => imp (symHolds (Arg.app k φ) T (Arg.app l θ)) (symHolds (Arg.app k φ) Q (Arg.app l θ))) φ θ))
    (qsyl (QL.t3_48 _ _ _ _) (qimpCongr (qiffMp (qsym23_34 R T _ _)) (qiffMpr (qsym23_34 P Q _ _))))
/-- ✱35·412 for things of any kind: `R ↾ (β ∪ γ) = R ↾ β ⊍ R ↾ γ`. -/
theorem qlimUnion [Reducibility S] : QThm S (R ↾ₖ (β ∪ₖ γ) =ₖ (R ↾ₖ β) ⊍ₖ (R ↾ₖ γ)) :=
  qsymEqRI (qgivenLimCdom _ _) (qgivenRUnion _ _) fun _ _ => qiffTrans (qsym35_101 R _ _ _) (qiffTrans
    (qandCongrR _ (qsym22_34 β γ _)) (qiffTrans (QL.t4_4 _ _ _) (qiffSymm (qiffTrans (qsym23_34 _ _ _ _)
      (qorIffCongr (qsym35_101 R β _ _) (qsym35_101 R γ _ _))))))
/-- ✱35·31 for things of any kind: `(R ↾ β) ↾ γ = R ↾ (β ∩ γ)`; -/
theorem qlimTwice [Reducibility S] : QThm S ((R ↾ₖ β) ↾ₖ γ =ₖ R ↾ₖ (β ∩ₖ γ)) :=
  qsymEqRI (qgivenLimCdom _ _) (qgivenLimCdom _ _) fun _ _ => qiffTrans (qsym35_101 _ γ _ _) (qiffTrans
    (qandCongrL _ (qsym35_101 R β _ _)) (qiffTrans (QL.t4_32 _ _ _) (qiffSymm (qiffTrans (qsym35_101 R _ _ _)
      (qandCongrR _ (qsym22_33 β γ _))))))
/-- so `(R ↾ β) ↾ β = R ↾ β`. -/
theorem qlimSelf [Reducibility S] : QThm S ((R ↾ₖ β) ↾ₖ β =ₖ R ↾ₖ β) :=
  qsymEqRI (qgivenLimCdom _ _) (qgivenLimCdom _ _) fun _ _ => qiffTrans (qsym35_101 _ β _ _) (qiffTrans
    (qandCongrL _ (qsym35_101 R β _ _)) (qiffTrans (QL.t4_32 _ _ _) (qiffTrans (qandCongrR _ (qiffSymm (QL.t4_24 _)))
      (qiffSymm (qsym35_101 R β _ _)))))
/-- β = γ gives R ↾ β = R ↾ γ, -/
theorem qmapLim [Reducibility S] : KMap S fun β => R ↾ₖ β := fun β γ => Double.symLimCdom.2.2 R β γ
/-- and R = S gives R ↾ β = S ↾ β. -/
theorem qmapLimL [Reducibility S] : KMap S fun R : Sym V (.rel k l) => R ↾ₖ β := fun R T => Double.symLimCdom.2.1 R T β
end Sums
section Under
variable {H : QF V}
/-- If H implies that ᗡ'S and β have no common member, for the class that ᗡ'S is, then `(R ⊍ S) ↾ β = R ↾ β` under H,
    for any R and S (✱35·644); -/
theorem qlimSum [Reducibility S] (R T : Sym V (.rel k l)) (β : Sym V (.cls l))
    (h : QThm S (imp H (symCdomCls T ∩ₖ β =ₖ Λₖ))) : QThm S (imp H ((R ⊍ₖ T) ↾ₖ β =ₖ R ↾ₖ β)) :=
  qsymEqRH (qgivenLimCdom _ _) (qgivenLimCdom _ _) fun φ θ => qimpIffTransL (qiffTrans (qsym35_101 _ β _ _)
      (qandCongrL _ (qsym23_34 R T _ _))) (qimpIffTransR (qiffIn
    (qorOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qcomp (QL.t3_27 _ _) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
      (qclash (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (qsym33_14 T φ θ)
        (QL.t3_27 _ _))) (qweak (qweak (qsyl (qsyl h (qiffMp (qsym24_39 _ _)))
          (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ symCdomCls T) (Arg.app l θ ∼∈ₖ β)) θ)))))))
    (qcomp (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t2_2 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
      (qiffSymm (qsym35_101 R β _ _)))
/-- and R ⊍ S is S ⊍ R (✱23·57). -/
theorem qsumTurn [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (R ⊍ₖ T =ₖ T ⊍ₖ R) :=
  qsymEqRI (qgivenRUnion _ _) (qgivenRUnion _ _) fun _ _ => qiffTrans (qsym23_34 R T _ _) (qiffTrans (QL.t4_31 _ _)
    (qiffSymm (qsym23_34 T R _ _)))
/-- ✱33·241 for things of any kind: `ᗡ'R = Λ . ≡ . R = Λ̇` under H, for the class that ᗡ'R is, if H implies that a
    predicative function gives R. -/
theorem qcdomNone [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (imp H (symGiven R))) :
    QThm S (imp H (iff (symCdomCls R =ₖ Λₖ) (R =ₖ Λ̇ₖ))) :=
  qsyl hR (qgivenImp (G := fun R => iff (symCdomCls R =ₖ Λₖ) (R =ₖ Λ̇ₖ)) (Kind.ext_iff
    (qkfunCdom.ext (Kind.ext_eqL (Arg.isKind _) _)) (Kind.ext_eqL (Arg.isKind _) _)) (fun φ => qiffTrans
      (qiffSymm (qsym24_51n (qkfunCdom.1 _))) (qiffTrans (qiffNeg (qiffTrans (q10_11_281 fun _ => qsym33_131 _ _)
        (q11_23 _))) (qsym25_51 ((Arg.isKind _).red_p φ)))) R)
/-- M ↾ γ = (M ↾ δ) ↾ γ under H, if H implies γ ⊂ δ. -/
theorem qlimShort [Reducibility S] {γ δ : Sym V (.cls l)} (M : Sym V (.rel k l)) (h : QThm S (imp H (γ ⊂ₖ δ))) :
    QThm S (imp H (M ↾ₖ γ =ₖ (M ↾ₖ δ) ↾ₖ γ)) :=
  qrelEqUnder (qput (qgivenLimCdom M γ)) (qput (qgivenLimCdom _ γ)) fun _ _ => qiffIn
    (qlimIn (qlimIn (qlimL (QL.t3_27 _ _)) (qsubTake (qweak h) (qlimR (QL.t3_27 _ _)))) (qlimR (QL.t3_27 _ _)))
    (qlimIn (qlimL (qlimL (QL.t3_27 _ _))) (qlimR (QL.t3_27 _ _)))
/-- `ᗡ'(R ↾ β) = β` under H, for the class that ᗡ'(R ↾ β) is, if H implies β ⊂ ᗡ'R, for the class, and that a
    predicative function gives β (✱35·65). -/
theorem qlimCdom [Reducibility S] {R : Sym V (.rel k l)} {β : Sym V (.cls l)} (hβ : QThm S (imp H (symGiven β)))
    (h : QThm S (imp H (β ⊂ₖ symCdomCls R))) : QThm S (imp H (symCdomCls (R ↾ₖ β) =ₖ β)) :=
  qeqTransUnder (qput (qsym35_64 R β)) (qmpIff h (qsym22_621 _ hβ))
end Under
end PM

import PM.KindGenerations
/-!
  Steps that the proofs of ✱95·4 to ✱95·71 use, for things of any kinds. No sign that ✱88 to ✱97 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- P | (T | R | U) | Q = (P | T) | R | (U | Q), for any P, Q, T, R and U. -/
theorem qfactorAssoc [Reducibility S] (P T : Sym V (.rel k k)) (R : Sym V (.rel k l)) (U Q : Sym V (.rel l l)) :
    QThm S (P ❘ₖ (T ❘ₖ R ❘ₖ U) ❘ₖ Q =ₖ P ❘ₖ T ❘ₖ R ❘ₖ (U ❘ₖ Q)) :=
  qsymEqTrans (KMap.put (qrelProdR Q).1.2 (qsymEqSymm (qsym34_21 P (T ❘ₖ R) U)))
    (qsymEqTrans (qsym34_21 (P ❘ₖ (T ❘ₖ R)) U Q) (KMap.put (qrelProdR (U ❘ₖ Q)).1.2 (qsymEqSymm (qsym34_21 P T R))))
/-- If H gives R, then I | R = R and R | I = R under H. -/
theorem qfactorIdent [Reducibility S] {R : Sym V (.rel k l)} (g : QThm S (imp H (symGiven R))) :
    QThm S (imp H (𝐈ₖ ❘ₖ R =ₖ R)) ∧ QThm S (imp H (R ❘ₖ 𝐈ₖ =ₖ R)) :=
  ⟨qsyl g (qgivenImp (qextProdSelfR _) (fun φ => qprodIdentLEq ((Arg.isKind _).red_p φ)) R),
   qsyl g (qgivenImp (qextProdSelfL _) (fun φ => qprodIdentREq ((Arg.isKind _).red_p φ)) R)⟩
/-- The converse domain of R | T is included in that of T for relations of any three kinds. -/
theorem qfactorCdom [Reducibility S] (R : Sym V (.rel j k)) (T : Sym V (.rel k l)) :
    QThm S (symCdomCls (R ❘ₖ T) ⊂ₖ symCdomCls T) :=
  QThm.mp (qsym37_16 T _) (qiffMpr (QThm.mp (qsym37_32c R T) (qextSubL _ _ _)))
/-- From ᗡ'R ⊂ D'Q under H, the same inclusion for the classes under H. -/
theorem qfactorCdomSub [Reducibility S] {R : Sym V (.rel j k)} {Q : Sym V (.rel k l)}
    (h : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symCdomCls R ⊂ₖ symDomCls Q)) :=
  qmpIff h (qrelCdom.at2Under qrelDom (qsyl h (qcdomGiven R _)) (qsyl h (qdescOut _ fun _ => qdomGiven Q _))
    (G := symSub) qextSubL qextSubR)
/-- From D'R ⊂ ᗡ'P under H, the same inclusion for the classes under H. -/
theorem qfactorDomSub [Reducibility S] {R : Sym V (.rel k l)} {P : Sym V (.rel j k)}
    (h : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDomCls R ⊂ₖ symCdomCls P)) :=
  qmpIff h (qrelDom.at2Under qrelCdom (qsyl h (qdomGiven R _)) (qsyl h (qdescOut _ fun _ => qcdomGiven P _))
    (G := symSub) qextSubL qextSubR)
/-- For any T, R and U, D'(T | R | U) = ᗡ'(Ŭ | R̆ | T̆) for the classes. -/
theorem qfactorReverse [Reducibility S] (T : Sym V (.rel k k)) (R : Sym V (.rel k l)) (U : Sym V (.rel l l)) :
    QThm S (symDomCls (T ❘ₖ R ❘ₖ U) =ₖ symCdomCls (Ŭₖ ❘ₖ R̆ₖ ❘ₖ T̆ₖ)) :=
  qsymEqTrans (qsym33_21 _) (KMap.put qkfunCdom.2 (qsymEqTrans (qsym34_2 (T ❘ₖ R) U)
    (qsymEqTrans (qprodPutR Ŭₖ (qsym34_2 T R)) (qsymEqSymm (qsym34_21 Ŭₖ R̆ₖ T̆ₖ)))))
/-- If H gives T, then T̆̆ = T under H. -/
theorem qfactorTwice [Reducibility S] {T : Sym V (.rel k l)} (g : QThm S (imp H (symGiven T))) :
    QThm S (imp H (T̆ₖ̆ₖ =ₖ T)) :=
  qsyl g (qgivenImp (G := fun X => X̆ₖ̆ₖ =ₖ X) (KMap.extEq (KMap.comp qkfunConv.2 qkfunConv.2) .id)
    (fun φ => qconvTwice ((Arg.isKind _).red_p φ)) T)
/-- Under H, if γ is nonempty and included in both α and β, then α ∩ β is nonempty. -/
theorem qfactorMeet [Reducibility S] {α β γ : Sym V (.cls k)} (n : QThm S (imp H (∃!ₖ γ)))
    (a : QThm S (imp H (γ ⊂ₖ α))) (b : QThm S (imp H (γ ⊂ₖ β))) : QThm S (imp H (∃!ₖ (α ∩ₖ β))) :=
  qexOut n fun φ => qsyl (qmeetIn (qsubTake (qweak a) (QL.t3_27 _ _)) (qsubTake (qweak b) (QL.t3_27 _ _)))
    (q10_24 (fun θ => Arg.app k θ ∈ₖ α ∩ₖ β) φ)
end PM

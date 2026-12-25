import PM.KindHereditary
/-!
  Steps that the proofs of ✱90 use, for things of any kinds. No sign that ✱88 to ✱92 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- From α ⊂ C'R under H, α is contained under H in the class that C'R describes. -/
theorem qsubFieldClass [Reducibility S] {R : Sym V (.rel k k)} {α : Sym V (.cls k)}
    (h : QThm S (imp H (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ))) : QThm S (imp H (α ⊂ₖ symFldCls R)) :=
  qmpIff h (qrelField.atUnder (qsyl h (qfieldGiven R _)) (qextSubR α))
/-- If T is the sum of I ↾ γ and P | Q, then T''α is the union of α ∩ γ and P''Q''α. -/
theorem qimgSplit [Reducibility S] {T P Q : Sym V (.rel k k)} {γ : Sym V (.cls k)} (α : Sym V (.cls k))
    (e : QThm S (T =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ P ❘ₖ Q)) :
    QThm S (T ʻʻₖ α =ₖ α ∩ₖ γ ∪ₖ P ʻʻₖ Q ʻʻₖ α) :=
  have i := qsymEqTrans (qsym37_412 (S := S) 𝐈ₖ γ α)
    (qsymEqTrans (q50_16 (qgivenInter _ _)) (qsym22_51 γ α))
  qsymEqTrans ((qmapImgRel α).put e) (qsymEqTrans (qimgSum _ _ _)
    (qsymEqTrans ((qmapUnionL _).put i) ((qmapUnionR _).put (qsym37_33 P Q α))))
/-- If T is the sum of I ↾ γ and P | Q, then T̆ is the sum of I ↾ γ and Q̆ | P̆. -/
theorem qconvSplit [Reducibility S] {T P Q : Sym V (.rel k k)} {γ : Sym V (.cls k)}
    (e : QThm S (T =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ P ❘ₖ Q)) :
    QThm S (T̆ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ Q̆ₖ ❘ₖ P̆ₖ) :=
  have i := qsymEqTrans (KMap.put qkfunConv.2 (qsymEqSymm (qlimIdent (S := S) γ)))
    (qsymEqTrans (qconvLimIdent γ) (qlimIdent γ))
  qsymEqTrans (KMap.put qkfunConv.2 e) (qsymEqTrans (qsym31_15 _ _)
    (qsymEqTrans ((qmapRUnionL _).put i) ((qmapRUnionR _).put (qsym34_2 P Q))))
/-- If δ equals both (α ∩ γ) ∪ β and (α ∩ γ) ∪ ε, then α ⊂ γ gives δ = α ∪ β = α ∪ ε. -/
theorem qsplitSub [Reducibility S] {α β γ δ ε : Sym V (.cls k)}
    (a : QThm S (δ =ₖ α ∩ₖ γ ∪ₖ β)) (b : QThm S (δ =ₖ α ∩ₖ γ ∪ₖ ε)) :
    QThm S (imp (α ⊂ₖ γ) (QF.and (δ =ₖ α ∪ₖ β) (α ∪ₖ β =ₖ α ∪ₖ ε))) :=
  have f : ∀ μ : Sym V (.cls k), QThm S (imp (α ⊂ₖ γ) (α ∩ₖ γ ∪ₖ μ =ₖ α ∪ₖ μ)) := fun _ =>
    qsymEqH (qgivenUnion _ _) (qgivenUnion _ _) fun _ =>
      qimpIffTransL (qsym22_34 _ _ _) (qimpIffTransR (qorUnder
        (qiffUnder (qded (qmeetL (QL.t3_27 _ _)))
          (qded (qmeetIn (QL.t3_27 _ _) (qsubTake (QL.t3_26 _ _) (QL.t3_27 _ _)))))
        (qput (QL.t4_2 _))) (qiffSymm (qsym22_34 _ _ _)))
  have first := qeqTransUnder (qput a) (f β)
  qcomp first (qeqTransUnder (qsyl first (qiffMp (qsym13_16 _ _))) (qeqTransUnder (qput b) (f ε)))
end PM

import PM.KindHereditary
/-!
  Steps that the proofs of ✱91·502 to ✱91·75 use, for things of any kinds. No sign that ✱88 to ✱92 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- The converse of the identity on the field of R is the identity on the field of the converse of R. -/
theorem qconvIdField [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S ((𝐈ₖ ↾ₖ symFldCls R)̆ₖ =ₖ 𝐈ₖ ↾ₖ symFldCls R̆ₖ) :=
  have e : QThm S (symFldCls R̆ₖ =ₖ symFldCls R) :=
    qsymEqI (qkfunField.1 _) (qkfunField.1 _) fun _ => qiffTrans (qsym33_132 _ _)
      (qiffTrans (q10_11_281 fun _ => qiffTrans (qorIffCongr (qsym31_11 R _ _) (qsym31_11 R _ _)) (QL.t4_31 _ _))
        (qiffSymm (qsym33_132 R _)))
  qsymEqTrans (KMap.put qkfunConv.2 (qsymEqSymm (qlimIdent (symFldCls R))))
    (qsymEqTrans (qconvLimIdent _) (qsymEqTrans (qlimIdent _) ((qmapLim 𝐈ₖ).put (qsymEqSymm e))))
/-- If T is the sum of I ↾ γ and P, then T''β is the union of β ∩ γ and P''β. -/
theorem qimgIdSum [Reducibility S] {T P : Sym V (.rel k k)} {γ : Sym V (.cls k)} (β : Sym V (.cls k))
    (e : QThm S (T =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ P)) : QThm S (T ʻʻₖ β =ₖ β ∩ₖ γ ∪ₖ P ʻʻₖ β) :=
  qsymEqTrans ((qmapImgRel β).put e) (qsymEqTrans (qimgSum _ _ _)
    ((qmapUnionL _).put (qsymEqTrans (q50_59 _ _) (qsym22_51 _ _))))
end PM

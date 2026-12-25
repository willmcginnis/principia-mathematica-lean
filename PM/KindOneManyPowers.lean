import PM.KindHereditary
/-!
  Steps that the proofs of ✱92 use, for things of any kinds. No sign that ✱88 to ✱92 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- P | Q̆ = Cnv'(Q | P̆), for any P and Q. -/
theorem qprodTurn [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel j l)) :
    QThm S (P ❘ₖ Q̆ₖ =ₖ (Q ❘ₖ P̆ₖ)̆ₖ) :=
  qsymEqRI (qgivenRProd _ _) (qkfunConv.1 _) fun _ _ => qiffI
    (qconvIn (qprodOut (QL.t2_08 _) fun _ => qprodIn (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
    (qprodOut (qconvOut (QL.t2_08 _)) fun _ => qprodIn (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- P̆ | Q = Cnv'(Q̆ | P), for any P and Q. -/
theorem qprodTurnL [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k j)) :
    QThm S (P̆ₖ ❘ₖ Q =ₖ (Q̆ₖ ❘ₖ P)̆ₖ) :=
  qsymEqRI (qgivenRProd _ _) (qkfunConv.1 _) fun _ _ => qiffI
    (qconvIn (qprodOut (QL.t2_08 _) fun _ => qprodIn (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
    (qprodOut (qconvOut (QL.t2_08 _)) fun _ => qprodIn (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- If R ∈ 1 → Cls under H then T | R | R̆ = T ↾ D'R under H, for the class D'R and any T. -/
theorem qprodOneLim [Reducibility S] {R : Sym V (.rel k l)} (h : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (T : Sym V (.rel j k)) : QThm S (imp H (T ❘ₖ R ❘ₖ R̆ₖ =ₖ T ↾ₖ symDomCls R)) :=
  have e := qmpIff (qsyl h (qiffMp (q71_19 R))) (qrelDom.atUnder (qsyl h (qmemGiven R _)) (qextProdIdent _))
  qeqTransUnder (qput (qsym34_21 T R R̆ₖ)) (qeqTransUnder (qsyl e ((qrelProdL T).1.2 _ _)) (qput (q50_6 T _)))
/-- If R ∈ Cls → 1 under H then R̆ | R | T = (ᗡ'R) ↿ T under H, for the class ᗡ'R and any T. -/
theorem qprodManyLim [Reducibility S] {R : Sym V (.rel k l)} (h : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (T : Sym V (.rel l j)) : QThm S (imp H (R̆ₖ ❘ₖ R ❘ₖ T =ₖ symCdomCls R ↿ₖ T)) :=
  have e := qmpIff (qsyl h (qiffMp (q71_191 R))) (qrelCdom.atUnder (qsyl h (qmemGiven R _)) (qextProdIdent _))
  qeqTransUnder (qsyl e ((qrelProdR T).1.2 _ _)) (qput (q50_61 _ T))
/-- If ᗡ'R ⊂ 𝐃'R under H then C'R = 𝐃'R under H, for the classes. -/
theorem qfieldDomEq [Reducibility S] {R : Sym V (.rel k k)}
    (h : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α))) :
    QThm S (imp H (symFldCls R =ₖ symDomCls R)) :=
  have g := qsyl h (qcdomGiven R _)
  have s := qmpIff h (qrelCdom.at2Under qrelDom g g (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _) fun _ => qextSubR _)
  have u := qsyl (qcomp (qput (qsym22_42 _)) s) (qiffMp (qsym22_59 _ _ _))
  qmpIff (qcomp (qsubTrans (qsubOfEq (qput (qsym33_16 R))) u) (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))))
    (qsym22_41 (qput (qkfunField.1 _)) (qput (qkfunDom.1 _)))
/-- If 𝐃'R ⊂ ᗡ'R under H then C'R = ᗡ'R under H, for the classes. -/
theorem qfieldCdomEq [Reducibility S] {R : Sym V (.rel k k)}
    (h : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ R) fun α => β ⊂ₖ α))) :
    QThm S (imp H (symFldCls R =ₖ symCdomCls R)) :=
  have g := qsyl h (qdomGiven R _)
  have s := qmpIff h (qrelDom.at2Under qrelCdom g g (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _) fun _ => qextSubR _)
  have u := qsyl (qcomp s (qput (qsym22_42 _))) (qiffMp (qsym22_59 _ _ _))
  qmpIff (qcomp (qsubTrans (qsubOfEq (qput (qsym33_16 R))) u) (qput (QThm.mp (qsym33_161 R) (QL.t3_27 _ _))))
    (qsym22_41 (qput (qkfunField.1 _)) (qput (qkfunCdom.1 _)))
end PM

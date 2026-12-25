import PM.KindProductSteps
/-!
  Classes that are hereditary with respect to a relation, for things of any kind: R̆''μ ⊂ μ, "if successors of μ's (with
  respect to R) are μ's" (p. 570), and the like with R for R̆. The proofs of ✱90 and of the later numbers of Section E
  use them. At the end stand propositions of ✱33, ✱34 and ✱37 that these numbers cite and that the earlier files have
  for terms only. No sign of ✱90 to ✱97 occurs, and no proposition of PM has its number here.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg} {H : QF V}
/-- x ∈ C'R . ≡ . x ∈ the class that C'R is, for any x and R: each member asserts that a predicative function gives
    R. -/
theorem qinField [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (x ∈ₖ symFldCls R)) :=
  qiffOfBoth (qfieldGiven R _) (qsyl (qiffMp (qsym33_132 R x)) (QThm.mp (q10_11 fun θ =>
      QThm.mp (qandI (qholdsGivenM x R (Arg.app k θ)) (qholdsGivenM (Arg.app k θ) R x)) (qiffMp (QL.t4_77 _ _ _)))
        (qiffMp (q10_23 _ _)))) (qrelField.atUnder (QL.t2_08 _) (qextMemCls x))
/-- xRy under H gives x ∈ C'R, for the class, -/
theorem qfieldLeft [Reducibility S] {R : Sym V (.rel k k)} {x y : Sym V k} (h : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (x ∈ₖ symFldCls R)) := qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qdomHas h)
/-- and y ∈ C'R. -/
theorem qfieldRight [Reducibility S] {R : Sym V (.rel k k)} {x y : Sym V k} (h : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (y ∈ₖ symFldCls R)) := qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_27 _ _))) (qcdomHas h)
/-- For an extensional ψ, X ∈ X̂(ψX) . ≡ . ψX if some φ! gives X (✱20·3). -/
theorem qmemOfGiven [Reducibility S] {ψ : Sym V (.cls k)} (hψ : Kind.Ext S (Arg.el k) ψ) (X : Sym V k) :
    QThm S (imp (symGiven X) (iff (X ∈ₖ ψ) (ψ X))) :=
  qgivenImp (G := fun X => iff (X ∈ₖ ψ) (ψ X)) (Kind.ext_iff (qextMem ψ) hψ)
    (fun φ => qsym20_3 hψ ((Arg.isKind k).red_p φ)) X
/-- X ∈ V under H, if H implies that some φ! gives X. -/
theorem qinUniv [Reducibility S] {X : Sym V k} (h : QThm S (imp H (symGiven X))) : QThm S (imp H (X ∈ₖ 𝐕ₖ)) :=
  qsyl h (qgivenImp (G := fun X => X ∈ₖ 𝐕ₖ) (qextMem _) (fun φ => qsym24_104 ((Arg.isKind k).red_p φ)) X)
/-- Every class of things of the kind k is contained in V. -/
theorem qsubUniv [Reducibility S] (α : Sym V (.cls k)) : QThm S (α ⊂ₖ 𝐕ₖ) :=
  q10_11 fun φ => qput (qsym24_104 ((Arg.isKind k).red_p φ))
/-- R''μ ⊂ μ is extensional in μ. -/
theorem qextHereditary [Reducibility S] (R : Sym V (.rel k k)) :
    Kind.Ext S (Arg.el (.cls k)) fun μ => R ʻʻₖ μ ⊂ₖ μ :=
  Kind.ext_all fun _ => Kind.ext_imp ((qmapImg R).ext (qextMemCls _)) (qextMemCls _)
/-- From R''μ ⊂ μ, y ∈ μ and xRy under H: x ∈ μ under H. -/
theorem qbackTake [Reducibility S] {R : Sym V (.rel k k)} {μ : Sym V (.cls k)} {x y : Sym V k}
    (h : QThm S (imp H (R ʻʻₖ μ ⊂ₖ μ))) (m : QThm S (imp H (y ∈ₖ μ))) (r : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (x ∈ₖ μ)) :=
  qsubTake h (qsyl (qexIn (G := fun Y => QF.and (Y ∈ₖ μ) (symHolds x R Y)) (Kind.ext_and (qextMem μ) (qextHoldsR R x))
    (qsyl m (qmemGiven y μ)) (qcomp m r)) (qiffMpr (qsym37_1 R μ x)))
/-- R''μ ⊂ μ under H, if y ∈ μ and xRy imply x ∈ μ under H at all values of x and y. -/
theorem qbackMake [Reducibility S] {R : Sym V (.rel k k)} {μ : Sym V (.cls k)}
    (h : ∀ φ θ, QThm S (imp (QF.and H (QF.and (Arg.app k θ ∈ₖ μ) (symHolds (Arg.app k φ) R (Arg.app k θ))))
      (Arg.app k φ ∈ₖ μ))) : QThm S (imp H (R ʻʻₖ μ ⊂ₖ μ)) :=
  q10_11_21 fun φ => qded (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_1 R μ _)))
    fun θ => qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (h φ θ))
/-- From R̆''μ ⊂ μ, x ∈ μ and xRy under H: y ∈ μ under H. -/
theorem qherTake [Reducibility S] {R : Sym V (.rel k k)} {μ : Sym V (.cls k)} {x y : Sym V k}
    (h : QThm S (imp H (R̆ₖ ʻʻₖ μ ⊂ₖ μ))) (m : QThm S (imp H (x ∈ₖ μ))) (r : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (y ∈ₖ μ)) := qbackTake h m (qconvIn r)
/-- R̆''μ ⊂ μ under H, if x ∈ μ and xRy imply y ∈ μ under H at all values of x and y. -/
theorem qherMake [Reducibility S] {R : Sym V (.rel k k)} {μ : Sym V (.cls k)}
    (h : ∀ φ θ, QThm S (imp (QF.and H (QF.and (Arg.app k φ ∈ₖ μ) (symHolds (Arg.app k φ) R (Arg.app k θ))))
      (Arg.app k θ ∈ₖ μ))) : QThm S (imp H (R̆ₖ ʻʻₖ μ ⊂ₖ μ)) :=
  qbackMake fun θ φ => qsyl (qandMono (QL.t2_08 _) (qandMono (QL.t2_08 _) (qiffMp (qsym31_11 R _ _)))) (h φ θ)
/-- X ∈ −μ under H, from X ∼∈ μ under H, if H implies that some φ! gives X; -/
theorem qoutMake [Reducibility S] {X : Sym V k} {μ : Sym V (.cls k)} (g : QThm S (imp H (symGiven X)))
    (h : QThm S (imp H (X ∼∈ₖ μ))) : QThm S (imp H (X ∈ₖ −ₖμ)) := qmprIff h (qsyl g (qmemOfGiven (qextCompl μ) X))
/-- and X ∼∈ μ from X ∈ −μ. -/
theorem qoutTake [Reducibility S] {X : Sym V k} {μ : Sym V (.cls k)} (h : QThm S (imp H (X ∈ₖ −ₖμ))) :
    QThm S (imp H (X ∼∈ₖ μ)) := qmpIff h (qsyl (qsyl h (qmemGiven X _)) (qmemOfGiven (qextCompl μ) X))
/-- If R̆''μ ⊂ μ under H then R''−μ ⊂ −μ under H (✱90·101), -/
theorem qherCompl [Reducibility S] {R : Sym V (.rel k k)} {μ : Sym V (.cls k)} (h : QThm S (imp H (R̆ₖ ʻʻₖ μ ⊂ₖ μ))) :
    QThm S (imp H (R ʻʻₖ −ₖμ ⊂ₖ −ₖμ)) :=
  qbackMake fun φ _ => qoutMake (qput ((Arg.isKind k).red_p φ)) (qrefute
    (qherTake (qweak (qweak h)) (QL.t3_27 _ _) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
    (qweak (qoutTake (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
/-- and if R''μ ⊂ μ under H then R̆''−μ ⊂ −μ under H. -/
theorem qbackCompl [Reducibility S] {R : Sym V (.rel k k)} {μ : Sym V (.cls k)} (h : QThm S (imp H (R ʻʻₖ μ ⊂ₖ μ))) :
    QThm S (imp H (R̆ₖ ʻʻₖ −ₖμ ⊂ₖ −ₖμ)) :=
  qherMake fun _ θ => qoutMake (qput ((Arg.isKind k).red_p θ)) (qrefute
    (qbackTake (qweak (qweak h)) (QL.t3_27 _ _) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
    (qweak (qoutTake (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
/-- R''μ ⊂ μ . ≡ : T ∈ μ . ⊃_T . FT ∈ μ, for a relation R that belongs to a function F, as | Q and Q | do (✱37·61). -/
theorem qherFun [Reducibility S] {R : Sym V (.rel k k)} {F : Sym V k → Sym V k} (h : KRel S R F) (μ : Sym V (.cls k)) :
    QThm S (iff (R ʻʻₖ μ ⊂ₖ μ) (symAll fun T => imp (T ∈ₖ μ) (F T ∈ₖ μ))) := h.allImg μ (qextMem μ)
/-- If R belongs to a function, every X that some φ! gives is in C'R, for the class that C'R is (✱33·431): so C'(| Q)
    and C'(Q |) are V (✱43·3·311). -/
theorem qfieldAll [Reducibility S] {R : Sym V (.rel k k)} {F : Sym V k → Sym V k} (h : KRel S R F) (X : Sym V k) :
    QThm S (imp (symGiven X) (X ∈ₖ symFldCls R)) :=
  qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_27 _ _))) (qsyl (qiffMpr (h.existsIff X)) (qsym33_43 R X))
/-- (FX)RX for every X that some φ! gives, if R belongs to F. -/
theorem KRel.here [Reducibility S] {R : Sym V (.rel l k)} {F : Sym V k → Sym V l} (h : KRel S R F) (X : Sym V k) :
    QThm S (QF.imp (symGiven X) (symHolds (F X) R X)) :=
  qgivenImp (G := fun X => symHolds (F X) R X) (fun X Y => qimpIffTrans (qsyl (h.1.2 X Y) (qextHoldsL R X _ _))
    (qextHoldsR R (F Y) X Y)) (fun φ => QThm.mp ((Arg.isKind l).reflX (h.1.1 _))
      (qiffMpr (h.val _ ((Arg.isKind k).red_p φ)))) X

/-! ## Propositions of ✱33, ✱34 and ✱37 for things of any kind, for the classes and relations that the signs are -/
/-- D'(R | T) ⊂ D'R (✱34·36). For ᗡ' it is `qprodCdomIn`. -/
theorem qprodDomIn [Reducibility S] {j : Arg} (R : Sym V (.rel j k)) (T : Sym V (.rel k l)) :
    QThm S (symDomCls (R ❘ₖ T) ⊂ₖ symDomCls R) :=
  q10_11 fun _ => qexOut (qiffMp (qsym33_13 _ _)) fun _ =>
    qprodOut (QL.t3_27 _ _) fun _ => qdomHas (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
/-- C'P ⊂ C'Q under H, if P ⪽ Q under H (✱33·265). -/
theorem qfieldMono [Reducibility S] {P Q : Sym V (.rel k k)} (h : QThm S (imp H (P ⪽ₖ Q))) :
    QThm S (imp H (symFldCls P ⊂ₖ symFldCls Q)) :=
  q10_11_21 fun _ => qded (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym33_132 P _))) fun _ =>
    qorOut (QL.t3_27 _ _) (qfieldLeft (qrSubTake (qweak (qweak (qweak h))) (QL.t3_27 _ _)))
      (qfieldRight (qrSubTake (qweak (qweak (qweak h))) (QL.t3_27 _ _))))
/-- R | (P ⊍ Q) = R | P ⊍ R | Q (✱34·25), -/
theorem qprodSumR [Reducibility S] {j : Arg} (R : Sym V (.rel j k)) (P Q : Sym V (.rel k l)) :
    QThm S (R ❘ₖ (P ⊍ₖ Q) =ₖ R ❘ₖ P ⊍ₖ R ❘ₖ Q) :=
  qsymEqRI (qgivenRProd _ _) (qgivenRUnion _ _) fun _ _ => qiffTrans (qiffTrans (qsym34_1 _ _ _ _)
    (qiffTrans (q10_11_281 fun _ => qiffTrans (qandCongrR _ (qsym23_34 P Q _ _)) (QL.t4_4 _ _ _))
      (qiffSymm (q10_42 _ _))))
    (qiffSymm (qiffTrans (qsym23_34 _ _ _ _) (qorIffCongr (qsym34_1 _ _ _ _) (qsym34_1 _ _ _ _))))
/-- and (P ⊍ Q) | R = P | R ⊍ Q | R (✱34·26). -/
theorem qprodSumL [Reducibility S] {j : Arg} (P Q : Sym V (.rel j k)) (R : Sym V (.rel k l)) :
    QThm S ((P ⊍ₖ Q) ❘ₖ R =ₖ P ❘ₖ R ⊍ₖ Q ❘ₖ R) :=
  qsymEqRI (qgivenRProd _ _) (qgivenRUnion _ _) fun _ _ => qiffTrans (qiffTrans (qsym34_1 _ _ _ _)
    (qiffTrans (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qsym23_34 P Q _ _)) (qiffTrans (QL.t4_3 _ _)
      (qiffTrans (QL.t4_4 _ _ _) (qorIffCongr (QL.t4_3 _ _) (QL.t4_3 _ _))))) (qiffSymm (q10_42 _ _))))
    (qiffSymm (qiffTrans (qsym23_34 _ _ _ _) (qorIffCongr (qsym34_1 _ _ _ _) (qsym34_1 _ _ _ _))))
/-- (P ⊍ Q)''α = P''α ∪ Q''α (✱37·221). -/
theorem qimgSum [Reducibility S] (P Q : Sym V (.rel k l)) (α : Sym V (.cls l)) :
    QThm S ((P ⊍ₖ Q) ʻʻₖ α =ₖ P ʻʻₖ α ∪ₖ Q ʻʻₖ α) :=
  qsymEqI (qsymGivenImg _ _) (qgivenUnion _ _) fun _ => qiffTrans (qiffTrans (qsym37_1 _ _ _)
    (qiffTrans (q10_11_281 fun _ => qiffTrans (qandCongrR _ (qsym23_34 P Q _ _)) (QL.t4_4 _ _ _))
      (qiffSymm (q10_42 _ _))))
    (qiffSymm (qiffTrans (qsym22_34 _ _ _) (qorIffCongr (qsym37_1 _ _ _) (qsym37_1 _ _ _))))
/-- The things that have P | Q to z are P''Q⃗'z, for the classes (✱37·302). -/
theorem qreferentsProd [Reducibility S] {j : Arg} (P : Sym V (.rel j k)) (Q : Sym V (.rel k l)) (z : Sym V l) :
    QThm S (symRefCls (P ❘ₖ Q) z =ₖ P ʻʻₖ symRefCls Q z) :=
  qsymEqI ((qkfunReferents _).1 z) (qsymGivenImg _ _) fun _ => qiffTrans (qmemReferents _ _ z) (qiffTrans
    (qsym34_1 P Q _ z) (qiffSymm (qiffTrans (qsym37_1 P _ _) (q10_11_281 fun _ => qiffTrans
      (qandCongrL _ (qmemReferents Q _ z)) (QL.t4_3 _ _)))))
end PM

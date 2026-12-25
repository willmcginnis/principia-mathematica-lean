import PM.Star62
/-!
  For ✱70 and ✱71: some propositions of ✱22 to ✱37, for things of any kind of the list `Arg` (PM/Star38.lean). PM's
  demonstrations or hints of the two numbers cite them, or the proofs given here use them, and they were proved for
  terms and classes of terms, or not for every kind. No sign of the system, no rule and no primitive is added.

  - classes and relations: ✱22·45·65, ✱24·34·36, ✱51·236 for ι'Λ, ✱35·44·441·442, and `R ∩̇ T ⪽ T`;
  - R⃗, R⃖ and R̆: ✱31·33, ✱32·3·31·32·33, ✱33·2, ✱37·301, and that R̆⃗ is R⃖ and R̆⃖ is R⃗. A description R⃗'y or D'R
    is here the class that it is;
  - ᗡ'R and D'R as descriptions: `y ∈ ᗡ'R` and `x ∈ D'R` with no condition on R (✱33·131·13);
  - R''β as a function of R (✱37·13);
  - a proposition that gives R through its apparent variables (`qgivenAll`);
  - descriptions: ✱30·32, from left to right, and ✱30·4 for any kind, and when G(R'y) is extensional in y and in R.
  R, T, P and Q are any Lean functions of their types, and α, β and γ too, unless the description says that a
  predicative function gives the letter. Names: `qsym32_3` is the analogue of ✱32·3, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}
/-- R = T gives R''β = T''β (✱37·13), -/
theorem qmapImgRel [Reducibility S] (β : Sym V (.cls l)) : KMap S fun R : Sym V (.rel k l) => R ʻʻₖ β := fun R T =>
  Kind.s37_13 (Arg.isKind _) (Arg.isCls _) (Arg.isRel _ _) R T β
/-- G(Y, A'Y) is extensional in Y, if G(Y, X) is so at every value of the apparent variable X. -/
theorem qextDescArg [Reducibility S] (A : Sym V (.rel m l)) {G : Sym V l → Sym V m → QF V}
    (h : ∀ φ, Kind.Ext S (Arg.el l) fun Y => G Y (Arg.app m φ)) :
    Kind.Ext S (Arg.el l) fun Y => symDesc (A ʻₖ Y) (G Y) :=
  Kind.ext_ex fun φ => Kind.ext_and
    (Kind.ext_all fun χ => Kind.ext_iff (qextHoldsR A (Arg.app m χ)) (Kind.ext_const _)) (h φ)
/-- ✱22·45: `α ⊂ β . α ⊂ γ . ≡ . α ⊂ β ∩ γ` -/
theorem qsym22_45 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (iff (QF.and (α ⊂ₖ β) (α ⊂ₖ γ)) (α ⊂ₖ β ∩ₖ γ)) :=
  qiffTrans (q10_29 _ _ _) (q10_11_271 fun φ => QThm.mp (qiffSymm (qsym22_33 β γ (Arg.app k φ))) (QL.t4_85 _ _ _))
/-- ✱22·65: `α ⊂ β . ∨ . α ⊂ γ : ⊃ . α ⊂ β ∪ γ` -/
theorem qsym22_65 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (imp (.or (α ⊂ₖ β) (α ⊂ₖ γ)) (α ⊂ₖ β ∪ₖ γ)) :=
  have h := qsym22_58 (S := S) β γ
  have t := fun {δ : Sym V (.cls k)} (i : QThm S (δ ⊂ₖ β ∪ₖ γ)) =>
    qsyl (qcomp (QL.t2_08 _) (qput i)) (qsym22_44 α δ (β ∪ₖ γ))
  QThm.mp (qandI (t (QThm.mp h (QL.t3_26 _ _))) (t (QThm.mp h (QL.t3_27 _ _)))) (QL.t3_44 _ _ _)
/-- ✱32·3 for the classes: `x̂{x(R ∩̇ T)y} = x̂(xRy) ∩ x̂(xTy)` -/
theorem qsym32_3 [Reducibility S] (R T : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (symRefCls (R ∩̇ₖ T) Y =ₖ symRefCls R Y ∩ₖ symRefCls T Y) :=
  qsymEqI ((qkfunReferents _).1 Y) (qgivenInter _ _) fun _ => qiffTrans (qmemReferents _ _ Y)
      (qiffTrans (qsym23_33 R T _ Y)
    (qiffSymm (qiffTrans (qsym22_33 _ _ _) (qandIffCongr (qmemReferents R _ Y) (qmemReferents T _ Y)))))
/-- ✱32·31 likewise: `ŷ{x(R ∩̇ T)y} = ŷ(xRy) ∩ ŷ(xTy)` -/
theorem qsym32_31 [Reducibility S] (R T : Sym V (.rel k l)) (X : Sym V k) :
    QThm S (symRelCls (R ∩̇ₖ T) X =ₖ symRelCls R X ∩ₖ symRelCls T X) :=
  qsymEqI ((qkfunRelata _).1 X) (qgivenInter _ _) fun _ => qiffTrans (qmemRelata _ X _) (qiffTrans (qsym23_33 R T X _)
    (qiffSymm (qiffTrans (qsym22_33 _ _ _) (qandIffCongr (qmemRelata R X _) (qmemRelata T X _)))))
/-- ✱32·32 likewise: `x̂{x(R ⊍ T)y} = x̂(xRy) ∪ x̂(xTy)` -/
theorem qsym32_32 [Reducibility S] (R T : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (symRefCls (R ⊍ₖ T) Y =ₖ symRefCls R Y ∪ₖ symRefCls T Y) :=
  qsymEqI ((qkfunReferents _).1 Y) (qgivenUnion _ _) fun _ => qiffTrans (qmemReferents _ _ Y)
      (qiffTrans (qsym23_34 R T _ Y)
    (qiffSymm (qiffTrans (qsym22_34 _ _ _) (QThm.mp (qandI (qmemReferents R _ Y) (qmemReferents T _ Y))
        (QL.t4_39 _ _ _ _)))))
/-- ✱32·33 likewise: `ŷ{x(R ⊍ T)y} = ŷ(xRy) ∪ ŷ(xTy)` -/
theorem qsym32_33 [Reducibility S] (R T : Sym V (.rel k l)) (X : Sym V k) :
    QThm S (symRelCls (R ⊍ₖ T) X =ₖ symRelCls R X ∪ₖ symRelCls T X) :=
  qsymEqI ((qkfunRelata _).1 X) (qgivenUnion _ _) fun _ => qiffTrans (qmemRelata _ X _) (qiffTrans (qsym23_34 R T X _)
    (qiffSymm (qiffTrans (qsym22_34 _ _ _) (QThm.mp (qandI (qmemRelata R X _) (qmemRelata T X _))
        (QL.t4_39 _ _ _ _)))))
/-- `ŷ(yR̆x) = ŷ(xRy)`: R̆⃗'x and R⃖'x are one class (✱32·24). -/
theorem qrefConv [Reducibility S] (R : Sym V (.rel k l)) (X : Sym V k) :
    QThm S (symRefCls R̆ₖ X =ₖ symRelCls R X) :=
  qsymEqI ((qkfunReferents _).1 X) ((qkfunRelata _).1 X) fun _ => qiffTrans (qmemReferents _ _ X)
    (qiffTrans (qsym31_11 R X _) (qiffSymm (qmemRelata R X _)))
/-- ✱37·301 for the classes: the things to which X has P | Q are Q̆''P⃖'X. -/
theorem qsym37_301 [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) (X : Sym V k) :
    QThm S (symRelCls (P ❘ₖ Q) X =ₖ Q̆ₖ ʻʻₖ symRelCls P X) :=
  qsymEqI ((qkfunRelata _).1 X) (qsymGivenImg _ _) fun _ => qiffTrans (qmemRelata _ X _) (qiffTrans (qsym34_1 P Q X _)
    (qiffSymm (qiffTrans (qsym37_105 Q _ _) (q10_11_281 fun _ => qandCongrL _ (qmemRelata P X _)))))
section Domains
variable (R : Sym V (.rel k l))
/-- `Y ∈ ᗡ'R . ≡ . (∃X) . XRY`, with ᗡ'R the description, for any R and Y (✱33·131): each member asserts that some φ!
    gives R. -/
theorem qinCdom [Reducibility S] (Y : Sym V l) :
    QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun γ => Y ∈ₖ γ) (Y ∈ₖ symCdomCls R)) :=
  qiffOfBoth (qcdomGiven R _) (qsyl (qiffMp (qsym33_131 R Y))
      (QThm.mp (q10_11 fun φ => qholdsGivenM (Arg.app k φ) R Y)
    (qiffMp (q10_23 _ _)))) (qrelCdom.atUnder (QL.t2_08 _) (qextMemCls Y))
/-- The same for D'R (✱33·13). -/
theorem qinDom [Reducibility S] (X : Sym V k) :
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun γ => X ∈ₖ γ) (X ∈ₖ symDomCls R)) :=
  qiffOfBoth (qdomGiven R _) (qsyl (qiffMp (qsym33_13 R X)) (QThm.mp (q10_11 fun φ => qholdsGivenM X R (Arg.app l φ))
    (qiffMp (q10_23 _ _)))) (qrelDom.atUnder (QL.t2_08 _) (qextMemCls X))
end Domains
/-- ✱31·33: the converse of the converse of R is R, for an R that a predicative function gives. -/
theorem qconvTwice [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (R̆ₖ̆ₖ =ₖ R) :=
  qsymEqRI (qkfunConv.1 _) hR fun _ _ => qiffTrans (qsym31_11 R̆ₖ _ _) (qsym31_11 R _ _)
/-- ✱33·2, with its members exchanged, for the classes that D'R̆ and ᗡ'R are: `D'R̆ = ᗡ'R`, for any R. -/
theorem qsym33_2 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (symDomCls R̆ₖ =ₖ symCdomCls R) :=
  qsymEqI (qkfunDom.1 R̆ₖ) (qkfunCdom.1 R) fun φ => qiffTrans (qsym33_13 R̆ₖ (Arg.app l φ))
    (qiffTrans (q10_11_281 fun _ => qsym31_11 R _ (Arg.app l φ)) (qiffSymm (qsym33_131 R (Arg.app l φ))))
/-- R̆⃗ = R⃖ -/
theorem qreferentsOfConv [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R̆ₖ⃗ₖ =ₖ R⃖ₖ) :=
  KRel.eqOf (qrelReferents R̆ₖ) (qrelRelata R) (qkfunReferents _).given (qkfunRelata R).given fun _ => qrefConv R _
/-- R̆⃖ = R⃗ -/
theorem qrelataOfConv [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R̆ₖ⃖ₖ =ₖ R⃗ₖ) :=
  KRel.eqOf (qrelRelata R̆ₖ) (qrelReferents R) (qkfunRelata _).given (qkfunReferents R).given fun _ => qrelClsConv R _
/-- `q . ⊃ . p ∨ q` (✱1·3) -/
theorem qorIn (p q : QF V) : QThm S (imp q (.or p q)) := qsyl (QL.t2_2 q p) (qiffMp (QL.t4_31 q p))
/-- `α = Λ . ⊃ . α ∩ β = Λ` (✱24·34) -/
theorem qsym24_34 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (imp (α =ₖ Λₖ) (α ∩ₖ β =ₖ Λₖ)) :=
  qmprIff (qput (QThm.mp (qsym24_12 β) (qiffMp (QThm.mp qgivenNull (qsym22_621 β (QL.t2_08 _))))))
    ((qmapInterL β).ext (Kind.ext_eqL (Arg.isKind _) Λₖ) α Λₖ)
/-- `α = Λ . ⊃ . α ∪ β = β`, for a β that a predicative function gives (✱24·36). -/
theorem qunionNull [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (α =ₖ Λₖ) (α ∪ₖ β =ₖ β)) :=
  qmprIff (qput (QThm.mp (qsym24_12 β) (qiffMp (QThm.mp hβ (qsym22_62 Λₖ (QL.t2_08 _))))))
    ((qmapUnionL β).ext (Kind.ext_eqL (Arg.isKind _) β) α Λₖ)
/-- α ∈ κ ∪ ι'Λ . ≡ : α ∈ κ . ∨ . α = Λ, for the class that ι'Λ is (✱51·236, which has ι'x ∪ β, with the two in the
    other order). -/
theorem qmemUnitNull [Reducibility S] (κ : Sym V (.cls (.cls k))) (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ κ ∪ₖ symUnit Λₖ) (.or (α ∈ₖ κ) (α =ₖ Λₖ))) :=
  qiffTrans (qsym22_34 κ _ α) (QThm.mp (qandI (QL.t4_2 _) (qmemUnit α Λₖ)) (QL.t4_39 _ _ _ _))
/-- H implies that a predicative function gives R, if this can be proved from any x and y of the types of the things
    that R relates; so neither type need be known to have an element. -/
theorem qgivenAll [Reducibility S] {H : QF V} (R : Sym V (.rel k l))
    (h : V k.ty → V l.ty → QThm S (imp H (symGiven R))) :
    QThm S (imp H (symGiven R)) :=
  let T : Sym V (.rel k l) := fun X Y => symHolds X R Y
  have t : QThm S (symGiven T) := qgivenRel (qextHoldsL R) (qextHoldsR R)
  qsyl (qsyl (q10_11_21 fun φ => q10_11_21 fun θ => qsyl (h φ θ)
    ((Arg.isRel k l).holdsRed (Arg.isKind k) (Arg.isKind l) R φ θ))
    ((Arg.isRel k l).eqOf t R)) (qeqGivenR T R)
/-- `R ∩̇ T ⪽ T` -/
theorem qinterSubR [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (R ∩̇ₖ T ⪽ₖ T) :=
  q10_11 fun _ => q10_11 fun _ => qsyl (qiffMp (qsym23_33 R T _ _)) (QL.t3_27 _ _)
/-- ✱35·44: `α ↿ R ⪽ R` -/
theorem qsym35_44 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) : QThm S (α ↿ₖ R ⪽ₖ R) :=
  q10_11 fun _ => q10_11 fun _ => qsyl (qiffMp (qsym35_1 α R _ _)) (QL.t3_27 _ _)
/-- ✱35·441: `R ↾ β ⪽ R` -/
theorem qsym35_441 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : QThm S (R ↾ₖ β ⪽ₖ R) :=
  q10_11 fun _ => q10_11 fun _ => qsyl (qiffMp (qsym35_101 R β _ _)) (QL.t3_26 _ _)
/-- ✱35·442: `α ↿ R ↾ β ⪽ R` -/
theorem qsym35_442 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (symLimBoth α R β ⪽ₖ R) :=
  q10_11 fun _ => q10_11 fun _ => qsyl (qiffMp (qsym35_102 α R β _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
/-! descriptions -/
section Values
variable (Φ : Sym V k → QF V)
/-- G(ιX)(ΦX) implies `(∃X) . ΦX . GX`, for any Φ and G. -/
theorem qdescTake [Reducibility S] (G : Sym V k → QF V) :
    QThm S (imp (symDesc Φ G) (symEx fun X => QF.and (Φ X) (G X))) :=
  qimpOfUnder (Kind.descE _) ((Arg.isKind k).d30_33 G)
/-- ✱30·32, from left to right, for any Φ: `E!(ιX)(ΦX) . ⊃ . Φ{(ιX)(ΦX)}` -/
theorem qsym30_32 [Reducibility S] : QThm S (imp (symE Φ) (symDesc Φ Φ)) :=
  qmprIff (Arg.isKind k).exOf (qimpIffTransR ((Arg.isKind k).d30_33 Φ) (q10_11_281 fun _ => qiffSymm (QL.t4_24 _)))
/-- ✱30·4 at any X, for an extensional Φ of which ΦX implies that a predicative function gives X: `E!(ιX)(ΦX) . ⊃ : X
    = (ιX)(ΦX) . ≡ . ΦX` -/
theorem qsym30_4 [Reducibility S] {Φ : Sym V k → QF V} (hΦ : Kind.Ext S (Arg.el k) Φ) {X : Sym V k}
    (h : QThm S (imp (Φ X) (symGiven X))) : QThm S (imp (symE Φ) (iff (symDesc Φ fun Y => X =ₖ Y) (Φ X))) :=
  qiffOfBothH (qeqDescGiven Φ X) h (qgivenImp (G := fun X => imp (symE Φ) (iff (symDesc Φ fun Y => X =ₖ Y) (Φ X)))
    (Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (qextEqDesc Φ) hΦ))
    (fun φ => (Arg.isKind k).d30_4 hΦ ((Arg.isKind k).red_p φ)) X)
/-- So `X = (ιX)(ΦX) . ⊃ . ΦX`, for the same Φ and X. -/
theorem qeqDescTake [Reducibility S] {Φ : Sym V k → QF V} (hΦ : Kind.Ext S (Arg.el k) Φ) {X : Sym V k}
    (h : QThm S (imp (Φ X) (symGiven X))) : QThm S (imp (symDesc Φ fun Y => X =ₖ Y) (Φ X)) :=
  qimpOfUnder (Kind.descE _) (qsym30_4 hΦ h)
/-- G(A'Y) is extensional in Y, for any A and G, -/
theorem qextValue [Reducibility S] (A : Sym V (.rel m l)) (G : Sym V m → QF V) :
    Kind.Ext S (Arg.el l) fun Y => symDesc (A ʻₖ Y) G := qextDescArg A fun _ => Kind.ext_const _
/-- and in A. -/
theorem qextValueRel [Reducibility S] (Y : Sym V l) (G : Sym V m → QF V) :
    Kind.Ext S (Arg.el (.rel m l)) fun A => symDesc (A ʻₖ Y) G :=
  Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_all fun χ => Kind.ext_iff (qextHoldsAny (Arg.app m χ) Y)
      (Kind.ext_const _))
    (Kind.ext_const _)
/-- E!R'Y asserts that a predicative function gives R. -/
theorem qvalueGivenRel [Reducibility S] (A : Sym V (.rel m l)) (Y : Sym V l) : QThm S
    (imp (symE (A ʻₖ Y)) (symGiven A)) :=
  qsyl (Arg.isKind m).exOf (QThm.mp (q10_11 fun φ => qholdsGivenM (Arg.app m φ) A Y) (qiffMp (q10_23 _ _)))
/-- That (ιX)(ΦX) is G and not G' is equivalent to `G(ιX)(ΦX) . ∼{G'(ιX)(ΦX)}`, for extensional G and G': the step of
    ✱71·38 by ✱14·21. -/
theorem qdescButNot [Reducibility S] {G G' : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G)
    (hG' : Kind.Ext S (Arg.el k) G') :
    QThm S (iff (symDesc Φ fun X => QF.and (G X) (.neg (G' X))) (QF.and (symDesc Φ G) (.neg (symDesc Φ G')))) :=
  qiffOfUnder (E := symE Φ) (QThm.mp (q10_11 fun θ =>
      have u := fun {G : Sym V k → QF V} (h : Kind.Ext S (Arg.el k) G) => (Arg.isKind (S := S) k).descUnder (Φ := Φ)
          h θ
      have hn : Kind.Ext S (Arg.el k) fun X => .neg (G' X) := fun X Y => qsyl (hG' X Y) (qiffMp (QL.t4_11 _ _))
      qimpIffTrans (u (Kind.ext_and hG hn)) (qimpIffSymm (Kind.qimpAndIffCongr (u hG) (qnegUnder (u hG')))))
    (qiffMp (q10_23 _ _))) (Kind.descE _) (qsyl (QL.t3_26 _ _) (Kind.descE _))
end Values
end PM

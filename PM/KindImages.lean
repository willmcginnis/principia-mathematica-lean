import PM.Star71
/-!
  For ✱72 and ✱73: some propositions of ✱14 to ✱37, for things of any kind of the list `Arg` (PM/Star38.lean). PM's
  demonstrations or hints of the two numbers cite them, or the proofs given here use them, and they were proved for
  terms and classes of terms, or not for every kind. No sign of the system, no rule and no primitive is added.

  - gs of ✱32·04, for relations of things of any kinds (`QF.symRelataOf`, `𝐠𝐬ₖ`), which ✱72·121 needs; sg is in
    PM/KindReferents.lean. For relations between terms it is the gs of PM/Star32.lean (`check_kind_images`);
  - descriptions: ✱14·15; a proposition about two descriptions at once; when two descriptions exist together; and a
    description put into a relation A that belongs to a function;
  - classes and relations: ✱22·7, ✱24·51, ✱32·14·15, ✱33·26·261·6·61, ✱34·2·7·81·85, ✱35·431·452·52 and
    ✱37·2·25·26·27·4·401. A description D'R, ᗡ'R or R̆'y is here the class or relation that it is.
  R, S, α and β are any Lean functions of their types, unless the description says that a predicative function gives
  the letter; PM's S is `T` in Lean, where S names the system. Names: `qsym37_4` is the analogue of ✱37·4, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k l : Arg}
/-- ✱32·04 `gs = ÂR̂(A = R⃖)`, for relations of things of any kinds. -/
@[reducible] def symRelataOf : Sym V (.rel (.rel (.cls l) k) (.rel k l)) := fun A R => symEq A (symRelata R)
end QF
/-- gs -/
scoped notation "𝐠𝐬ₖ" => QF.symRelataOf
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m n : Arg}
/-- For relations between terms this is the gs of PM/Star32.lean. -/
theorem check_kind_images (a b : Ty) : @symRelataOf V (.ind a) (.ind b) = gs := rfl
/-- R⃖, as a function of R, preserves identity (✱32·15, from right to left), and each of its values is one that a
    predicative function gives, -/
theorem qkfunRelataOf [Reducibility S] : KFun S (symRelata : Sym V (.rel k l) → Sym V (.rel (.cls l) k)) :=
  ⟨fun R => (qkfunRelata R).given, fun R R' => qsymEqRH (qkfunRelata R).given (qkfunRelata R').given
    fun φ θ =>
      have hY := (Arg.isKind (S := S) k).red_p θ
      qimpIffTransL ((qrelRelata R).val (Arg.app (.cls l) φ) hY) (qimpIffTransR
        (qsyl ((Arg.isCls l).eqH (Arg.isKind l) (qextHoldsR R (Arg.app k θ)) fun χ =>
          qextHoldsAny (Arg.app k θ) (Arg.app l χ) R R') ((Arg.isKind (.cls l)).congrR _ _ (Arg.app (.cls l) φ)))
        (qiffSymm ((qrelRelata R').val (Arg.app (.cls l) φ) hY)))⟩
/-- gs belongs to R⃖ as a function of R (✱32·221). -/
theorem qrelRelataOf [Reducibility S] : KRel S (𝐠𝐬ₖ : Sym V (.rel (.rel (.cls l) k) (.rel k l))) symRelata :=
  qkfunRelataOf.toRel

/-! ## Descriptions -/
section Desc
variable {H : QF V}
/-- `G(A'Y, B'Z) . ≡ . G(FY, EZ)` under H, for relations A and B that belong to F and E, if H implies that predicative
    functions give Y and Z, and G is extensional in each argument. -/
theorem KRel.at2Under [Reducibility S] {A : Sym V (.rel m j)} {F : Sym V j → Sym V m} (h : KRel S A F)
    {B : Sym V (.rel n l)} {E : Sym V l → Sym V n} (h' : KRel S B E) {Y : Sym V j} {Z : Sym V l}
    (hY : QThm S (QF.imp H (symGiven Y))) (hZ : QThm S (QF.imp H (symGiven Z))) {G : Sym V m → Sym V n → QF V}
    (h1 : ∀ δ, Kind.Ext S (Arg.el m) fun γ => G γ δ) (h2 : ∀ γ, Kind.Ext S (Arg.el n) (G γ)) :
    QThm S (QF.imp H (iff (symDesc (A ʻₖ Y) fun γ => symDesc (B ʻₖ Z) (G γ)) (G (F Y) (E Z)))) :=
  qimpIffTrans (h.atUnder hY (Kind.ext_desc _ fun δ => h1 (Arg.app n δ))) (h'.atUnder hZ (h2 (F Y)))
/-- ✱14·15 for a description of any kind: `x = (ιX)(ΦX) . ⊃ : ψ(ιX)(ΦX) . ≡ . ψx`, for any x and an extensional ψ. -/
theorem qdescWhere [Reducibility S] (Φ : Sym V k → QF V) {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ)
    (x : Sym V k) : QThm S (imp (symDesc Φ fun z => x =ₖ z) (iff (symDesc Φ ψ) (ψ x))) :=
  QThm.mp (q10_11 fun θ => qimpIffTrans (qsyl (QL.t3_26 _ _) ((Arg.isKind k).descUnder hψ θ))
    (qsyl (QL.t3_27 _ _) (qimpIffSymm (hψ x (Arg.app k θ))))) (qiffMp (q10_23 _ _))
/-- `G(ιX)(ΦX) . G'(ιX)(ΦX)` is the same as the one proposition about (ιX)(ΦX), for any G and an extensional G'. -/
theorem qdescBoth [Reducibility S] (Φ G : Sym V k → QF V) {G' : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G') :
    QThm S (iff (symDesc Φ fun X => QF.and (G X) (G' X)) (QF.and (symDesc Φ G) (symDesc Φ G'))) :=
  qiffI (qcomp (qdescMono Φ fun _ => QL.t3_26 _ _) (qdescMono Φ fun _ => QL.t3_27 _ _)) (qdescJoin Φ G hG)
/-- `E!(ιX)(ΦX) . ≡ . E!(ιX)(Φ'X)` under H, if H implies that ΦX and Φ'X agree at every value of the apparent variable
    X. -/
theorem qexistsUnder {Φ Φ' : Sym V k → QF V}
    (h : ∀ χ, QThm S (imp H (iff (Φ (Arg.app k χ)) (Φ' (Arg.app k χ))))) :
    QThm S (imp H (iff (symE Φ) (symE Φ'))) :=
  Kind.qimpEx fun _ => Kind.qimpAll fun χ => qimpIffIffCongr (h χ) (qput (QL.t4_2 _))
end Desc

/-! ## Classes and relations -/
/-- ✱24·51 for things of any kind: `∼∃!α . ≡ . α = Λ`, for an α that a predicative function gives. -/
theorem qsym24_51n [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (.neg (∃!ₖ α)) (α =ₖ Λₖ)) := QThm.mp hα (qsym24_51Under (QL.t2_08 _))
/-- ✱34·2 for things of any kind, as an identity of relations: the converse of R | S is S̆ | R̆. -/
theorem qsym34_2 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) :
    QThm S ((R ❘ₖ T)̆ₖ =ₖ T̆ₖ ❘ₖ R̆ₖ) :=
  qsymEqRI (qkfunConv.1 _) (qgivenRProd _ _) fun _ _ => qiffTrans (qsym31_11 _ _ _) (qiffTrans (qsym34_1 R T _ _)
    (qiffSymm (qiffTrans (qsym34_1 _ _ _ _) (q10_11_281 fun _ => qiffTrans (qandIffCongr (qsym31_11 T _ _)
      (qsym31_11 R _ _)) (QL.t4_3 _ _)))))
/-- ✱33·26 for things of any kind, for the classes: `D'(R ⊍ S) = D'R ∪ D'S`, -/
theorem qsym33_26 [Reducibility S] (R T : Sym V (.rel k l)) :
    QThm S (symDomCls (R ⊍ₖ T) =ₖ symDomCls R ∪ₖ symDomCls T) :=
  qsymEqI (qkfunDom.1 _) (qgivenUnion _ _) fun _ => qiffTrans (qsym33_13 _ _) (qiffTrans
    (q10_11_281 fun _ => qsym23_34 R T _ _) (qiffTrans (qiffSymm (q10_42 _ _)) (qiffSymm (qiffTrans (qsym22_34 _ _ _)
      (QThm.mp (qandI (qsym33_13 R _) (qsym33_13 T _)) (QL.t4_39 _ _ _ _))))))
/-- ✱33·261 for things of any kind, for the classes: `ᗡ'(R ⊍ S) = ᗡ'R ∪ ᗡ'S`. -/
theorem qsym33_261 [Reducibility S] (R T : Sym V (.rel k l)) :
    QThm S (symCdomCls (R ⊍ₖ T) =ₖ symCdomCls R ∪ₖ symCdomCls T) :=
  qsymEqI (qkfunCdom.1 _) (qgivenUnion _ _) fun _ => qiffTrans (qsym33_131 _ _) (qiffTrans
    (q10_11_281 fun _ => qsym23_34 R T _ _) (qiffTrans (qiffSymm (q10_42 _ _)) (qiffSymm (qiffTrans (qsym22_34 _ _ _)
      (QThm.mp (qandI (qsym33_131 R _) (qsym33_131 T _)) (QL.t4_39 _ _ _ _))))))
/-- ✱37·4 for things of any kind, for the class: `ᗡ'(α ↿ R) = R̆''α`, -/
theorem qsym37_4 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) :
    QThm S (symCdomCls (α ↿ₖ R) =ₖ R̆ₖ ʻʻₖ α) :=
  qsymEqI (qkfunCdom.1 _) (qsymGivenImg _ _) fun _ => qiffTrans (qsym33_131 _ _) (qiffTrans
    (q10_11_281 fun _ => qsym35_1 α R _ _) (qiffSymm (qsym37_105 R α _)))
/-- ✱37·401 for things of any kind, for the class: `D'(R ↾ β) = R''β`. -/
theorem qsym37_401 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (symDomCls (R ↾ₖ β) =ₖ R ʻʻₖ β) :=
  qsymEqI (qkfunDom.1 _) (qsymGivenImg _ _) fun _ => qiffTrans (qsym33_13 _ _) (qiffTrans
    (q10_11_281 fun _ => qiffTrans (qsym35_101 R β _ _) (QL.t4_3 _ _)) (qiffSymm (qsym37_1 R β _)))
/-- The first part of ✱37·25 for things of any kind, for the classes: `R''ᗡ'R = D'R`, -/
theorem qsym37_25 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R ʻʻₖ symCdomCls R =ₖ symDomCls R) :=
  qsymEqI (qsymGivenImg _ _) (qkfunDom.1 _) fun φ => qiffTrans (qsym37_1 R _ _) (qiffTrans (q10_11_281 fun θ =>
    qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp (qsyl (qsym33_14 R φ θ) (QL.t3_27 _ _)) (qiffMp (QL.t4_71 _ _)))))
      (qiffSymm (qsym33_13 R _)))
/-- and the second: `R̆''D'R = ᗡ'R`. -/
theorem qsym37_25c [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R̆ₖ ʻʻₖ symDomCls R =ₖ symCdomCls R) :=
  qsymEqTrans (qsymEqTrans ((qmapImg R̆ₖ).put (qsym33_21 R)) (qsym37_25 R̆ₖ)) (qsym33_2 R)
/-- ✱37·26 for things of any kind, for the class: `R''(β ∩ ᗡ'R) = R''β`. -/
theorem qsym37_26 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (R ʻʻₖ (β ∩ₖ symCdomCls R) =ₖ R ʻʻₖ β) :=
  qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun φ => qiffTrans (qsym37_1 R _ _) (qiffTrans (q10_11_281 fun θ =>
    qiffTrans (qandCongrL _ (qsym22_33 _ _ _)) (qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (qiffTrans (QL.t4_3 _ _)
      (qiffSymm (QThm.mp (qsyl (qsym33_14 R φ θ) (QL.t3_27 _ _)) (qiffMp (QL.t4_71 _ _))))))))
          (qiffSymm (qsym37_1 R _ _)))
/-- ✱37·2 for things of any kind: `α ⊂ β . ⊃ . R''α ⊂ R''β`. -/
theorem qsym37_2 [Reducibility S] (R : Sym V (.rel k l)) (α β : Sym V (.cls l)) :
    QThm S (imp (α ⊂ₖ β) (R ʻʻₖ α ⊂ₖ R ʻʻₖ β)) :=
  q10_11_21 fun φ => qsyl (qsyl (q10_11_27 fun _ => QL.t3_45 _ _ _) (q10_28 _ _))
    (qimpCongr (qiffMp (qsym37_1 R α (Arg.app k φ))) (qiffMpr (qsym37_1 R β (Arg.app k φ))))
/-- The implication of ✱32·14 from left to right, for values of the apparent variables R and S that relate things of
    any kinds: `R⃗ = S⃗ . ⊃ . R = S`, -/
theorem qsym32_14 [Reducibility S] (φ θ : V (Arg.rel k l).ty) :
    QThm S (imp ((Arg.app (.rel k l) φ)⃗ₖ =ₖ (Arg.app (.rel k l) θ)⃗ₖ)
        (Arg.app (.rel k l) φ =ₖ Arg.app (.rel k l) θ)) :=
  have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p
  qrelEqUnder (qput (g φ)) (qput (g θ)) fun ξ η =>
    let R := Arg.app (V := V) (.rel k l) φ
    let T := Arg.app (V := V) (.rel k l) θ
    let y := Arg.app (V := V) l η
    have hy := (Arg.isKind (S := S) (V := V) l).red_p η
    have e : QThm S (imp (R⃗ₖ =ₖ T⃗ₖ) (symRefCls R y =ₖ symRefCls T y)) :=
      qsyl (qmpIff (qput (QThm.mp ((Arg.isKind (.cls k)).reflX ((qkfunReferents R).1 y))
        (qiffMpr ((qrelReferents R).val _ hy)))) (qextHoldsAny (symRefCls R y) y _ _)) ((qrelReferents T).half _ y)
    qimpIffTransL (qiffSymm (qmemReferents R _ y)) (qimpIffTransR (qsyl e (qextMemCls (Arg.app k ξ) _ _))
      (qmemReferents T _ y))
/-- and that of ✱32·15, for values of the apparent variables R and S: `R⃖ = S⃖ . ⊃ . R = S`. -/
theorem qsym32_15 [Reducibility S] (φ θ : V (Arg.rel k l).ty) :
    QThm S (imp ((Arg.app (.rel k l) φ)⃖ₖ =ₖ (Arg.app (.rel k l) θ)⃖ₖ)
        (Arg.app (.rel k l) φ =ₖ Arg.app (.rel k l) θ)) :=
  have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p
  qrelEqUnder (qput (g φ)) (qput (g θ)) fun ξ η =>
    let R := Arg.app (V := V) (.rel k l) φ
    let T := Arg.app (V := V) (.rel k l) θ
    let x := Arg.app (V := V) k ξ
    have hx := (Arg.isKind (S := S) (V := V) k).red_p ξ
    have e : QThm S (imp (R⃖ₖ =ₖ T⃖ₖ) (symRelCls R x =ₖ symRelCls T x)) :=
      qsyl (qmpIff (qput (QThm.mp ((Arg.isKind (.cls l)).reflX ((qkfunRelata R).1 x))
        (qiffMpr ((qrelRelata R).val _ hx)))) (qextHoldsAny (symRelCls R x) x _ _)) ((qrelRelata T).half _ x)
    qimpIffTransL (qiffSymm (qmemRelata R x _)) (qimpIffTransR (qsyl e (qextMemCls (Arg.app l η) _ _))
      (qmemRelata T x _))
/-- R̆̆''γ = R''γ, for any R, given by a predicative function or not. -/
theorem qimgConvTwice [Reducibility S] (R : Sym V (.rel k l)) (γ : Sym V (.cls l)) :
    QThm S (R̆ₖ̆ₖ ʻʻₖ γ =ₖ R ʻʻₖ γ) :=
  qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ => qiffTrans (qsym37_105 R̆ₖ γ _) (qiffTrans
    (q10_11_281 fun _ => qandCongrR _ (qsym31_11 R _ _)) (qiffSymm (qsym37_1 R γ _)))
/-- `z(S̆ | R̆)x . ≡ . x(R | S)z`, for any x and z (✱34·2). -/
theorem qprodConv [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (x : Sym V k) (z : Sym V m) :
    QThm S (iff (symHolds z (T̆ₖ ❘ₖ R̆ₖ) x) (symHolds x (R ❘ₖ T) z)) :=
  qiffTrans (qiffSymm (QThm.mp (qsym34_2 R T) (qextHoldsAny z x _ _))) (qsym31_11 _ x z)
/-- ✱34·7 for things of any kind, as an identity of relations: R | R̆ is its own converse. -/
theorem qsym34_7 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R ❘ₖ R̆ₖ =ₖ (R ❘ₖ R̆ₖ)̆ₖ) :=
  qsymEqRI (qgivenRProd _ _) (qkfunConv.1 _) fun φ θ => qiffTrans (qsym34_1 R R̆ₖ _ _) (qiffSymm (qiffTrans
    (qsym31_11 _ (Arg.app k θ) (Arg.app k φ)) (qiffTrans (qsym34_1 R R̆ₖ _ _) (q10_11_281 fun _ => qiffTrans
      (qandIffCongr (qiffSymm (qsym31_11 R _ _)) (qsym31_11 R _ _)) (QL.t4_3 _ _)))))
/-- `R² ⪽ R . ⊃ : xRy . yRz . ⊃ . xRz`, for values of the apparent variables x, y and z (✱34·55). -/
theorem qtransAt [Reducibility S] (R : Sym V (.rel k k)) (φ θ ζ : V k.ty) : QThm S (imp (R ❘ₖ R ⪽ₖ R)
    (imp (QF.and (symHolds (Arg.app k φ) R (Arg.app k θ)) (symHolds (Arg.app k θ) R (Arg.app k ζ)))
      (symHolds (Arg.app k φ) R (Arg.app k ζ)))) :=
  qimpImpTrans (qput (qsyl (q10_24 (fun θ => QF.and (symHolds (Arg.app k φ) R (Arg.app k θ))
    (symHolds (Arg.app k θ) R (Arg.app k ζ))) θ) (qiffMpr (qsym34_1 R R _ _)))) (qsyl (q10_1 _ φ) (q10_1 (fun ζ =>
      imp (symHolds (Arg.app k φ) (R ❘ₖ R) (Arg.app k ζ)) (symHolds (Arg.app k φ) R (Arg.app k ζ))) ζ))
/-- `R = R̆ . ⊃ : xRy . ≡ . yRx`, for values of the apparent variables x and y. -/
theorem qturnAt [Reducibility S] (R : Sym V (.rel k k)) (φ θ : V k.ty) : QThm S (imp (R =ₖ R̆ₖ)
    (iff (symHolds (Arg.app k φ) R (Arg.app k θ)) (symHolds (Arg.app k θ) R (Arg.app k φ)))) :=
  qimpIffTransR (qextHoldsAny (Arg.app k φ) (Arg.app k θ) R R̆ₖ) (qsym31_11 R _ _)
/-- `R = S . ⊃ . R ⪽ S`. -/
theorem qeqSubR [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (imp (R =ₖ T) (R ⪽ₖ T)) :=
  q10_11_21 fun φ => q10_11_21 fun θ => qsyl (qextHoldsAny (Arg.app k φ) (Arg.app l θ) R T) (QL.t3_26 _ _)
/-- ✱34·81 for things of any kind, with the factors in the order of ✱72·66: `R² ⪽ R . R = R̆ . ≡ . R² = R . R = R̆`.
    -/
theorem qsym34_81 [Reducibility S] (R : Sym V (.rel k k)) : QThm S
    (iff (QF.and (R ❘ₖ R ⪽ₖ R) (R =ₖ R̆ₖ)) (QF.and (R ❘ₖ R =ₖ R) (R =ₖ R̆ₖ))) :=
  qiffI (qcomp (qrelEqUnder (qput (qgivenRProd R R)) (qsyl (QL.t3_27 _ _) (qeqGivenL R R̆ₖ)) fun φ θ =>
      qiffUnder (qsyl (QL.t3_26 _ _) (qsyl (q10_1 _ φ)
          (q10_1 (fun θ => imp (symHolds (Arg.app k φ) (R ❘ₖ R) (Arg.app k θ))
        (symHolds (Arg.app k φ) R (Arg.app k θ))) θ)))
        -- xRy . yRx . ⊃ . xRx, and xRx . xRy
        (QThm.mp (qsyl (qsyl (qcomp (qimpMpH (qcomp (QL.t3_27 _ _) (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _)
            (qsyl (QL.t3_27 _ _) (qsyl (qturnAt R φ θ) (QL.t3_26 _ _)))))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
              (qtransAt R φ θ φ)))) (QL.t3_27 _ _)) (q10_24 (fun η => QF.and (symHolds (Arg.app k φ) R (Arg.app k η))
                (symHolds (Arg.app k η) R (Arg.app k θ))) φ)) (qiffMpr (qsym34_1 R R _ _))) (QL.t3_3 _ _ _)))
      (QL.t3_27 _ _))
    (qandMono (qeqSubR _ _) (QL.t2_08 _))
/-- ✱34·85 for things of any kind and values of the apparent variables x and y, with y ∈ D'R beside x ∈ D'R, for the
    classes: `R² ⪽ R . R = R̆ . ⊃ : xRy . ≡ . x, y ∈ D'R . R⃖'x = R⃖'y`. -/
theorem qsym34_85 [Reducibility S] (R : Sym V (.rel k k)) (φ θ : V k.ty) : QThm S
    (imp (QF.and (R ❘ₖ R ⪽ₖ R) (R =ₖ R̆ₖ)) (iff (symHolds (Arg.app k φ) R (Arg.app k θ))
      (QF.and (QF.and (Arg.app k φ ∈ₖ symDomCls R) (Arg.app k θ ∈ₖ symDomCls R))
        (symRelCls R (Arg.app k φ) =ₖ symRelCls R (Arg.app k θ))))) :=
  let x := Arg.app (V := V) k φ
  let y := Arg.app (V := V) k θ
  let H := QF.and (R ❘ₖ R ⪽ₖ R) (R =ₖ R̆ₖ)
  have turn := fun φ θ => qsyl (QL.t3_27 _ _) (qturnAt (S := S) R φ θ) (a := H)
  have tr := fun φ θ ζ => qsyl (QL.t3_26 _ _) (qtransAt (S := S) R φ θ ζ) (a := H)
  have back : QThm S (imp (QF.and H (symHolds x R y)) (symHolds y R x)) :=
    qmpIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (turn φ θ))
  have one : ∀ φ θ ζ, QThm S (imp (QF.and H (symHolds (Arg.app k φ) R (Arg.app k θ)))
      (imp (symHolds (Arg.app k θ) R (Arg.app k ζ)) (symHolds (Arg.app k φ) R (Arg.app k ζ)))) := fun φ θ ζ =>
    QThm.mp (qsyl (tr φ θ ζ) (QL.t3_3 _ _ _)) (QL.t3_31 _ _ _)
  qiffUnder (QThm.mp (qcomp (qcomp (qsyl (QL.t3_27 _ _) (qsyl (qsym33_14 R φ θ) (QL.t3_26 _ _)))
      (qsyl back (qsyl (qsym33_14 R θ φ) (QL.t3_26 _ _))))
      (qclsEqUnder (qput ((qkfunRelata R).1 x)) (qput ((qkfunRelata R).1 y)) fun ζ => qimpIffTransL (qmemRelata R x _)
        (qimpIffTransR (qiffUnder (qsyl (qcomp (QL.t3_26 _ _) back) (one θ φ ζ)) (one φ θ ζ))
            (qiffSymm (qmemRelata R y _)))))
        (QL.t3_3 _ _ _))
    (QThm.mp (qsyl (qcomp (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qsym33_13 R y)))))) (qexR fun ζ =>
        let w := Arg.app (V := V) k ζ
        have b : QThm S (imp (QF.and (QF.and H (symRelCls R x =ₖ symRelCls R y)) (symHolds y R w))
            (symHolds x R w)) :=
          qsyl (qmprIff (qsyl (QL.t3_27 _ _) (qiffMpr (qmemRelata R y w))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _)
            (qextMemCls w _ _)))) (qiffMp (qmemRelata R x w))
        qimpMpH (qcomp b (qmpIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (turn θ ζ)))))
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (tr φ ζ θ))))) (QL.t3_3 _ _ _))
/-- ✱35·452 for things of any kind: R ↾ β = R under H, if H implies that a predicative function gives R, and ᗡ'R ⊂ β,
    for the class. -/
theorem qlimAll [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {β : Sym V (.cls l)}
    (hR : QThm S (imp H (symGiven R))) (h : QThm S (imp H (symCdomCls R ⊂ₖ β))) : QThm S (imp H (R ↾ₖ β =ₖ R)) :=
  qrelEqUnder (qput (qgivenLimCdom R β)) hR fun φ θ => qimpIffTransL (qsym35_101 R β _ _)
    (qimpIffSymm (qsyl h (qsymCdomIn R β φ θ)))
/-- `G{A'F(ιY)(ΦY)} . ≡ . G{F'(FX)}` under H, if H implies (ιY)(ΦY) = X, for a relation A that belongs to F', a
    function F that preserves identity and each value of which a predicative function gives, and an extensional G. The
    description has the scope of ✱30·02. -/
theorem qviaPut [Reducibility S] {H : QF V} {A : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S A F)
    {E : Sym V j → Sym V l} (hE : KFun S E) {Φ : Sym V j → QF V} {X : Sym V j}
    (hX : QThm S (imp H (symDesc Φ fun T => T =ₖ X))) {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) :
    QThm S (imp H (iff (symDesc (symFnVia A E Φ) G) (G (F (E X))))) :=
  qsyl hX (QThm.mp (q10_11 fun θ => qimpIffTrans (qsyl (QL.t3_26 _ _) (qdescPutUnder hG (qput (h.1.1 _)) fun χ =>
      qimpIffTransR ((Arg.isKind j).descUnder (hE.ext (qextHoldsR A (Arg.app m χ))) θ)
        (h.val (Arg.app m χ) (hE.1 _)))) (qsyl (QL.t3_27 _ _) (hE.ext (h.1.ext hG) _ _))) (qiffMp (q10_23 _ _)))
/-- α − β, as a function of α, preserves identity. -/
theorem qmapDiffL [Reducibility S] (β : Sym V (.cls k)) : KMap S fun α : Sym V (.cls k) => α −ₖ β := fun α α' =>
  qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun φ => qimpIffTransL (qsym22_32 α β _) (qimpIffTransR
    (qsyl (qextMemCls (Arg.app k φ) α α') (QL.t4_36 _ _ _)) (qiffSymm (qsym22_32 α' β _)))
/-- ✱22·7 for things of any kind: `(α ∪ β) ∪ γ = α ∪ (β ∪ γ)`. -/
theorem qsym22_7 [Reducibility S] (α β γ : Sym V (.cls k)) : QThm S ((α ∪ₖ β) ∪ₖ γ =ₖ α ∪ₖ (β ∪ₖ γ)) :=
  qsymEqI (qgivenUnion _ _) (qgivenUnion _ _) fun _ => qiffTrans (qsym22_34 _ _ _)
      (qiffTrans (qorIffCongr (qsym22_34 α β _) (QL.t4_2 _))
    (qiffTrans (QL.t4_33 _ _ _) (qiffTrans (qorIffCongr (QL.t4_2 _) (qiffSymm (qsym22_34 β γ _)))
        (qiffSymm (qsym22_34 _ _ _)))))
/-- ✱35·431 for things of any kind: `β ⊂ γ . ⊃ . R ↾ β ⪽ R ↾ γ`. -/
theorem qsym35_431 [Reducibility S] (R : Sym V (.rel k l)) (β γ : Sym V (.cls l)) :
    QThm S (imp (β ⊂ₖ γ) (R ↾ₖ β ⪽ₖ R ↾ₖ γ)) :=
  q10_11_21 fun φ => q10_11_21 fun θ => qsyl (q10_1 _ θ) (qsyl (qsyl (QL.t3_45 _ _ (symHolds (Arg.app k φ) R
    (Arg.app l θ))) (qimpCongr (QL.t3_22 _ _) (QL.t3_22 _ _)))
        (qimpCongr (qiffMp (qsym35_101 R β _ _)) (qiffMpr (qsym35_101 R γ _ _))))
/-- ✱35·52 for things of any kind, as an identity of relations: the converse of R ↾ β is β ↿ R̆. -/
theorem qsym35_52 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : QThm S ((R ↾ₖ β)̆ₖ =ₖ β ↿ₖ R̆ₖ) :=
  qsymEqRI (qkfunConv.1 _) (qgivenLimDom _ _) fun _ _ => qiffTrans (qsym31_11 _ _ _) (qiffTrans (qsym35_101 R β _ _)
    (qiffTrans (QL.t4_3 _ _) (qiffSymm (qiffTrans (qsym35_1 β _ _ _) (qandCongrR _ (qsym31_11 R _ _))))))
/-- ✱37·27 for things of any kind: R''γ = D'R under H, if H implies ᗡ'R ⊂ γ, for the classes. -/
theorem qsym37_27 [Reducibility S] {H : QF V} (T : Sym V (.rel k l)) {γ : Sym V (.cls l)}
    (h : QThm S (imp H (symCdomCls T ⊂ₖ γ))) : QThm S (imp H (T ʻʻₖ γ =ₖ symDomCls T)) :=
  qeqTransUnder (qput (qsymEqSymm (qsym37_26 T γ))) (qeqTransUnder (qeqTransUnder (qput (QThm.mp (qsym22_51 γ _)
    (qmapImg T _ _))) (qsyl (qmpIff h (qsym22_621 γ (qput (qkfunCdom.1 T)))) (qmapImg T _ _))) (qput (qsym37_25 T)))
/-- ✱33·6 and ✱33·61 at once: `Y ∈ A⃖'X . ≡ . X = A'Y`, for a relation A that belongs to a function, and any X and Y.
    -/
theorem qsym33_6 [Reducibility S] {A : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S A F) (X : Sym V m)
    (Y : Sym V l) :
    QThm S (iff (symDesc (A⃖ₖ ʻₖ X) fun μ => Y ∈ₖ μ) (symDesc (A ʻₖ Y) fun γ => X =ₖ γ)) :=
  qiffOfUnder (E := QF.and (symGiven X) (symGiven Y))
    (qimpIffTrans (qimpIffTransR ((qrelRelata A).atUnder (QL.t3_26 _ _) (qextMemCls Y)) (qmemRelata A X Y))
      (qimpIffSymm (qsyl (qsyl (QL.t3_27 _ _) (qiffMpr (h.existsIff Y))) (qsym30_4 (qextHoldsL A Y)
        (qsyl (qholdsGiven X A Y) (QL.t3_26 _ _))))))
    (qcomp (qsyl (Kind.descE _) (qfnGiven _ X)) (qdescOut _ fun _ => qmemGiven Y _))
    (qcomp (qdescOut _ fun _ => qeqGivenL X _) (qsyl (Kind.descE _) (qfnGiven _ Y)))
end PM

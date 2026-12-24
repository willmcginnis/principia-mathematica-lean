import PM.Star54
/-!
  What ✱55 uses of the earlier chapters for things of any kind, beside what PM/KindCouples.lean and the files it
  imports have.

  What was missing. The Dem.s and hints of ✱55, or our proofs, need besides, for relations between things of any kind,
  ✱23·57, ·58, ·59, ·62, ·621, ·7 and ·91, ✱25·12, ·43, ·47 and ·49, ✱31·15, ✱33·262, ✱35·85, ·86, ·413 and ·91, ✱37·8
  and ·81; and that α ↑ β is identical for identical α and identical β, and is given by a predicative function
  (`Double.symArrow`, `qgivenArrow`). They are here, once for the kinds that `Arg` lists (PM/Star38.lean).

  Two apparent variables. ✱13·21, ✱13·22 and ✱14·123 are here for a pair of things of any two kinds, under a
  hypothesis H which implies that predicative functions give them. ✱13·21 and ✱13·22 are about any function of two
  variables, as is ✱55·41; the condition that they ask of a Lean function here is `PairExt`: that it has equivalent
  values at identical pairs, at the pair in question.

  Names are as in PM/KindUnits.lean: `qsym23_57` is the analogue of ✱23·57, `…Under` a step under H. None is a
  numbered proposition of PM.
-/
namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## Steps with two apparent variables, and with a description under (∃y) -/

/-- (∃y) : G(y, (ιX)(ΦX)) : ≡ : [(ιX)(ΦX)] : (∃y) . G(y, (ιX)(ΦX)), y not occurring in Φ. -/
theorem qdescEx {τ : Ty} (Φ : Sym V k → QF V) (G : V τ → Sym V k → QF V) :
    QThm S (iff (ex fun y => symDesc Φ (G y)) (symDesc Φ fun X => ex fun y => G y X)) :=
  qiffTrans (q11_23 _) (q10_11_281 fun _ => q10_35 _ _)

/-- Identical pairs give equivalent propositions, at x and y: z = x . w = y . ⊃ : ψ(z, w) . ≡ . ψ(x, y), for z and w of
    the forms `Arg.app k ξ` and `Arg.app l η`, the values of the apparent variables. -/
def PairExt (S : Sys V) (ψ : Sym V k → Sym V l → QF V) (x : Sym V k) (y : Sym V l) : Prop :=
  ∀ φ θ, QThm S (QF.imp (QF.and (Arg.app k φ =ₖ x) (Arg.app l θ =ₖ y)) (iff (ψ (Arg.app k φ) (Arg.app l θ)) (ψ x y)))
/-- It holds if identical z have equivalent ψ(z, y) and, for every z, identical w have equivalent ψ(z, w). -/
theorem PairExt.ofExt {ψ : Sym V k → Sym V l → QF V} {x : Sym V k} {y : Sym V l}
    (h1 : Kind.Ext S (Arg.el k) fun z => ψ z y) (h2 : ∀ z, Kind.Ext S (Arg.el l) (ψ z)) : PairExt S ψ x y := fun φ θ =>
  qimpIffTrans (qsyl (QL.t3_27 _ _) (h2 (Arg.app k φ) (Arg.app l θ) y)) (qsyl (QL.t3_26 _ _) (h1 (Arg.app k φ) x))
/-- XRY has the property at any X and Y. -/
theorem qpairHolds [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    PairExt S (fun z w => symHolds z R w) x y := .ofExt (qextHoldsL R y) (qextHoldsR R)

section Under
variable {H : QF V} {ψ : Sym V k → Sym V l → QF V} {x : Sym V k} {y : Sym V l}
/-- (∃z, w) . z = x . w = y, if H implies that predicative functions give x and y. -/
theorem qexPair [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (symEx fun z => symEx fun w => QF.and (z =ₖ x) (w =ₖ y))) :=
  qsyl (qcomp (qsyl hx (q10_11_28 fun _ => (Arg.isKind k).symm _ _)) (qsyl hy (q10_11_28 fun _ => (Arg.isKind l).symm _ _)))
    (qiffMpr (qiffTrans (q10_11_281 fun _ => q10_35 _ _) (qex_and_perm _ _)))
/-- ✱13·22: `(∃z, w) . z = x . w = y . ψ(z, w) . ≡ . ψ(x, y)`, for a ψ as in `PairExt`, if H implies that predicative
    functions give x and y. -/
theorem qsym13_22Under [Reducibility S] (e : PairExt S ψ x y) (hx : QThm S (imp H (symGiven x)))
    (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symEx fun z => symEx fun w => QF.and (QF.and (z =ₖ x) (w =ₖ y)) (ψ z w)) (ψ x y))) :=
  calc symEx (fun z => symEx fun w => QF.and (QF.and (z =ₖ x) (w =ₖ y)) (ψ z w))
      ≡ symEx (fun z => symEx fun w => QF.and (QF.and (z =ₖ x) (w =ₖ y)) (ψ x y)) :=
        q10_11_281 fun φ => q10_11_281 fun θ => QThm.mp (e φ θ) (qiffMp (QL.t5_32 _ _ _))
    _ ≡ QF.and (symEx fun z => symEx fun w => QF.and (z =ₖ x) (w =ₖ y)) (ψ x y) :=
        qiffTrans (q10_11_281 fun _ => qex_and_perm _ _) (qex_and_perm _ _)
    _ ≡ QF.and (ψ x y) (symEx fun z => symEx fun w => QF.and (z =ₖ x) (w =ₖ y)) := QL.t4_3 _ _
    _ ≡[H] ψ x y := qimpIffSymm (qsyl (qexPair hx hy) (QL.t4_73 _ _))
/-- ✱13·21: `z = x . w = y . ⊃_{z,w} . ψ(z, w) : ≡ . ψ(x, y)`, likewise. -/
theorem qsym13_21Under [Reducibility S] (e : PairExt S ψ x y) (hx : QThm S (imp H (symGiven x)))
    (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symAll fun z => symAll fun w => imp (QF.and (z =ₖ x) (w =ₖ y)) (ψ z w)) (ψ x y))) :=
  calc symAll (fun z => symAll fun w => imp (QF.and (z =ₖ x) (w =ₖ y)) (ψ z w))
      ≡ symAll (fun z => symAll fun w => imp (QF.and (z =ₖ x) (w =ₖ y)) (ψ x y)) :=
        q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (e φ θ) (qiffMp (QL.t5_74 _ _ _))
    _ ≡ imp (symEx fun z => symEx fun w => QF.and (z =ₖ x) (w =ₖ y)) (ψ x y) := q11_35 _ _
    _ ≡[H] ψ x y := qsyl (qexPair hx hy) (QL.t5_5 _ _)
/-- XRY gives ∃̇!R, for any X and Y. -/
theorem qexHolds [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (symHolds x R y) (∃̇!ₖ R)) :=
  qofHolds (G := fun _ _ => ∃̇!ₖ R) (fun _ => Kind.ext_const _) (fun _ => Kind.ext_const _) R
    (fun φ θ => q11_36 (fun φ θ => symHolds (Arg.app k φ) R (Arg.app l θ)) φ θ) x y
/-- ✱14·123, the last member equivalent to the first, for zRw: `zRw . ≡_{z,w} . z = x . w = y : ≡ : (∃z, w) . zRw :
    zRw . ⊃_{z,w} . z = x . w = y`, if H implies that predicative functions give x and y. -/
theorem qsym14_123Under [Reducibility S] (R : Sym V (.rel k l)) (hx : QThm S (imp H (symGiven x)))
    (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symAll fun z => symAll fun w => iff (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y)))
      (QF.and (∃̇!ₖ R) (symAll fun z => symAll fun w => imp (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y)))))) :=
  let F : QF V := symAll fun z => symAll fun w => imp (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y))
  let P : QF V := QF.and (∃̇!ₖ R) F
  have a : QThm S (imp P (symEx fun z => symEx fun w => QF.and (QF.and (z =ₖ x) (w =ₖ y)) (symHolds z R w))) :=
    qsyl (QL.t3_22 _ _) (qexR fun φ => qexR fun θ => qsyl (qcomp (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q11_1
        (fun φ θ => imp (symHolds (Arg.app k φ) R (Arg.app l θ)) (QF.and (Arg.app k φ =ₖ x) (Arg.app l θ =ₖ y))) φ θ)))
        (QL.t3_27 _ _))
      (q11_36 (fun φ θ => QF.and (QF.and (Arg.app k φ =ₖ x) (Arg.app l θ =ₖ y)) (symHolds (Arg.app k φ) R (Arg.app l θ)))
        φ θ))
  have b : QThm S (imp H (imp P (symHolds x R y))) :=
    qimpImpTrans (qput a) (qsyl (qsym13_22Under (qpairHolds R x y) hx hy) (QL.t3_26 _ _))
  calc symAll (fun z => symAll fun w => iff (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y)))
      ≡ QF.and F (symAll fun z => symAll fun w => imp (QF.and (z =ₖ x) (w =ₖ y)) (symHolds z R w)) :=
        qiffTrans (q10_11_271 fun _ => q10_22 _ _) (q10_22 _ _)
    _ ≡[H] QF.and F (symHolds x R y) := Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qsym13_21Under (qpairHolds R x y) hx hy)
    _ ≡[H] P := qiffUnder (qput (qcomp (qsyl (QL.t3_27 _ _) (qexHolds R x y)) (QL.t3_26 _ _)))
        (QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (QThm.mp b (QL.t3_31 _ _ _))) (QL.t3_3 _ _ _))
end Under

/-! ## ✱23, ✱25: relations -/

section UnderR
variable {H : QF V}
/-- ✱23·621: `P ⪽ T . ≡ . P ∩̇ T = P`, if H implies that a predicative function gives P. -/
theorem qsym23_621 [Reducibility S] {P : Sym V (.rel k l)} (T : Sym V (.rel k l)) (hP : QThm S (imp H (symGiven P))) :
    QThm S (imp H (iff (P ⪽ₖ T) (P ∩̇ₖ T =ₖ P))) :=
  qimpIffTrans (qput (q10_11_271 fun _ => q10_11_271 fun _ => qiffTrans (QL.t4_71 _ _) (qiffTrans (QL.t4_21 _ _)
      (qiffIffCongr (qiffSymm (qsym23_33 P T _ _)) (QL.t4_2 _)))))
    (qimpIffSymm (qmembersRUnder (qput (qgivenRInter P T)) hP))
/-- ✱23·62: `P ⪽ T . ≡ . P ⊍ T = T`, if H implies that a predicative function gives T. -/
theorem qsym23_62 [Reducibility S] (P : Sym V (.rel k l)) {T : Sym V (.rel k l)} (hT : QThm S (imp H (symGiven T))) :
    QThm S (imp H (iff (P ⪽ₖ T) (P ⊍ₖ T =ₖ T))) :=
  qimpIffTrans (qput (q10_11_271 fun _ => q10_11_271 fun _ => qiffTrans (QL.t4_72 _ _) (qiffTrans (QL.t4_21 _ _)
      (qiffIffCongr (qiffSymm (qsym23_34 P T _ _)) (QL.t4_2 _)))))
    (qimpIffSymm (qmembersRUnder (qput (qgivenRUnion P T)) hT))
/-- ✱25·47: `R ∩̇ T = Λ̇ . R ⊍ T = U . ≡ . T ⪽ U . R = U ∸ T`, if H implies that predicative functions give R and U. -/
theorem qsym25_47 [Reducibility S] {R U : Sym V (.rel k l)} (T : Sym V (.rel k l)) (hR : QThm S (imp H (symGiven R)))
    (hU : QThm S (imp H (symGiven U))) :
    QThm S (imp H (iff (QF.and (R ∩̇ₖ T =ₖ Λ̇ₖ) (R ⊍ₖ T =ₖ U)) (QF.and (T ⪽ₖ U) (R =ₖ U ∩̇ₖ ∸ₖT)))) :=
  have a : QThm S (imp H (iff (R ⊍ₖ T =ₖ U) (symAll fun X => symAll fun Y =>
      iff (.or (symHolds X R Y) (symHolds X T Y)) (symHolds X U Y)))) :=
    qimpIffTransR (qmembersRUnder (qput (qgivenRUnion R T)) hU)
      (q10_11_271 fun _ => q10_11_271 fun _ => qiffIffCongr (qsym23_34 R T _ _) (QL.t4_2 _))
  have b : QThm S (imp H (iff (R =ₖ U ∩̇ₖ ∸ₖT) (symAll fun X => symAll fun Y =>
      iff (symHolds X R Y) (QF.and (symHolds X U Y) (.neg (symHolds X T Y)))))) :=
    qimpIffTransR (qmembersRUnder hR (qput (qgivenRInter U (∸ₖT))))
      (q10_11_271 fun φ => q10_11_271 fun θ => qiffIffCongr (QL.t4_2 _) (qiffTrans (qsym23_33 U (∸ₖT) _ _)
        (qandCongrR _ (qcomplRAt T φ θ))))
  qimpIffTrans (Kind.qimpAndIffCongr (qput (qsym25_39 R T)) a) (qimpIffTransL
    (qiffTrans (q11_31 _ _) (qiffTrans (q10_11_271 fun _ => q10_11_271 fun _ => qdisjoinedSum _ _ _)
      (qiffSymm (q11_31 _ _)))) (qimpIffSymm (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) b)))
end UnderR

/-- ✱23·58: `R ⪽ R ⊍ T . T ⪽ R ⊍ T` -/
theorem qsym23_58 [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (QF.and (R ⪽ₖ R ⊍ₖ T) (T ⪽ₖ R ⊍ₖ T)) :=
  qandI (q10_11 fun _ => q10_11 fun _ => qsyl (QL.t2_2 _ _) (qiffMpr (qsym23_34 R T _ _)))
    (q10_11 fun _ => q10_11 fun _ => qsyl (QThm.add _ _) (qiffMpr (qsym23_34 R T _ _)))
/-- ✱23·59: `R ⪽ U . T ⪽ U . ≡ . R ⊍ T ⪽ U` -/
theorem qsym23_59 [Reducibility S] (R T U : Sym V (.rel k l)) :
    QThm S (iff (QF.and (R ⪽ₖ U) (T ⪽ₖ U)) (R ⊍ₖ T ⪽ₖ U)) :=
  qiffTrans (q11_31 _ _) (q10_11_271 fun _ => q10_11_271 fun _ =>
    qiffTrans (QL.t4_77 _ _ _) (qiffSymm (QThm.mp (qsym23_34 R T _ _) (QL.t4_84 _ _ _))))
/-- ✱23·57: `R ⊍ T = T ⊍ R` -/
theorem qsym23_57 [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (R ⊍ₖ T =ₖ T ⊍ₖ R) :=
  qsymEqRI (qgivenRUnion _ _) (qgivenRUnion _ _) fun _ _ =>
    qiffTrans (qsym23_34 R T _ _) (qiffTrans (QL.t4_31 _ _) (qiffSymm (qsym23_34 T R _ _)))
/-- ✱23·7: `(R ⊍ T) ⊍ U = R ⊍ (T ⊍ U)` -/
theorem qsym23_7 [Reducibility S] (R T U : Sym V (.rel k l)) : QThm S (R ⊍ₖ T ⊍ₖ U =ₖ R ⊍ₖ (T ⊍ₖ U)) :=
  qsymEqRI (qgivenRUnion _ _) (qgivenRUnion _ _) fun _ _ => qiffTrans (qsym23_34 _ U _ _) (qiffTrans
    (qorIffCongr (qsym23_34 R T _ _) (QL.t4_2 _)) (qiffTrans (QL.t4_33 _ _ _) (qiffSymm (qiffTrans (qsym23_34 R _ _ _)
      (qorIffCongr (QL.t4_2 _) (qsym23_34 T U _ _))))))
/-- ✱23·91: `R ⊍ T = R ⊍ (T ∸ R)` -/
theorem qsym23_91 [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (R ⊍ₖ T =ₖ R ⊍ₖ (T ∩̇ₖ ∸ₖR)) :=
  qsymEqRI (qgivenRUnion _ _) (qgivenRUnion _ _) fun φ θ => qiffTrans (qsym23_34 R T _ _) (qiffTrans (QL.t5_63 _ _)
    (qiffSymm (qiffTrans (qsym23_34 R (T ∩̇ₖ ∸ₖR) _ _) (qorIffCongr (QL.t4_2 _)
      (qiffTrans (qsym23_33 T (∸ₖR) _ _) (qiffTrans (qandCongrR _ (qcomplRAt R φ θ)) (QL.t4_3 _ _)))))))
/-- ✱25·12: Λ̇ ⪽ R -/
theorem qsym25_12 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (Λ̇ₖ ⪽ₖ R) :=
  q10_11 fun φ => q10_11 fun θ => QThm.mp (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) (QL.t2_21 _ _)
/-- ✱25·43: `R ∸ T ⪽ U . ≡ . R ⪽ T ⊍ U` -/
theorem qsym25_43 [Reducibility S] (R T U : Sym V (.rel k l)) : QThm S (iff (R ∩̇ₖ ∸ₖT ⪽ₖ U) (R ⪽ₖ T ⊍ₖ U)) :=
  q10_11_271 fun φ => q10_11_271 fun θ => qiffTrans (QThm.mp (qiffTrans (qsym23_33 R (∸ₖT) _ _)
      (qandCongrR _ (qcomplRAt T φ θ))) (QL.t4_84 _ _ _)) (qiffTrans (QL.t5_6 _ _ _)
    (qiffSymm (QThm.mp (qsym23_34 T U _ _) (QL.t4_85 _ _ _))))
/-- ✱25·49: `R ∩̇ T = Λ̇ . ⊃ : R ⪽ T ⊍ U . ≡ . R ⪽ U` -/
theorem qsym25_49 [Reducibility S] (R T U : Sym V (.rel k l)) :
    QThm S (imp (R ∩̇ₖ T =ₖ Λ̇ₖ) (iff (R ⪽ₖ T ⊍ₖ U) (R ⪽ₖ U))) :=
  qsyl (qiffMp (qsym25_39 R T)) (qsyl (q10_11_27 fun _ => q10_11_27 fun _ => qimpIffTransL
      (QThm.mp (qsym23_34 T U _ _) (QL.t4_85 _ _ _))
      (qsyl (QThm.mp (qsyl (QL.t4_74 _ _) (qiffMp (QL.t4_21 _ _))) (QL.t2_05 _ _ _)) (qiffMp (QL.t5_74 _ _ _))))
    (q11_33 _ _))

/-! ## ✱31, ✱33, ✱35 and ✱37 -/

/-- ✱31·15 as an identity of relations: the converse of P ⊍ Q is P̆ ⊍ Q̆. -/
theorem qsym31_15 [Reducibility S] (P Q : Sym V (.rel k l)) : QThm S ((P ⊍ₖ Q)̆ₖ =ₖ P̆ₖ ⊍ₖ Q̆ₖ) :=
  qsymEqRI (qkfunConv.1 _) (qgivenRUnion _ _) fun _ _ => qiffTrans (qsym31_11 _ _ _) (qiffTrans (qsym23_34 P Q _ _)
    (qiffSymm (qiffTrans (qsym23_34 P̆ₖ Q̆ₖ _ _) (qorIffCongr (qsym31_11 P _ _) (qsym31_11 Q _ _)))))
/-- `p ∨ q . ∨ . r ∨ s : ≡ : p ∨ r . ∨ . q ∨ s` (✱4·31·33) -/
theorem qorSwap (p q r s : QF V) : QThm S (iff (.or (.or p q) (.or r s)) (.or (.or p r) (.or q s))) :=
  qiffTrans (QL.t4_33 _ _ _) (qiffTrans (qorIffCongr (QL.t4_2 _) (qiffTrans (qiffSymm (QL.t4_33 _ _ _))
    (qiffTrans (qorIffCongr (QL.t4_31 _ _) (QL.t4_2 _)) (QL.t4_33 _ _ _)))) (qiffSymm (QL.t4_33 _ _ _)))
/-- ✱33·262 for the classes: `C'(R ⊍ T) = C'R ∪ C'T` -/
theorem qsym33_262 [Reducibility S] (R T : Sym V (.rel k k)) :
    QThm S (symFldCls (R ⊍ₖ T) =ₖ symFldCls R ∪ₖ symFldCls T) :=
  qsymEqI (qkfunField.1 _) (qgivenUnion _ _) fun φ =>
    let x := Arg.app (V := V) k φ
    calc (x ∈ₖ symFldCls (R ⊍ₖ T))
        ≡ symEx (fun y => .or (.or (symHolds x R y) (symHolds x T y)) (.or (symHolds y R x) (symHolds y T x))) :=
          qiffTrans (qsym33_132 _ x) (q10_11_281 fun _ => qorIffCongr (qsym23_34 R T _ _) (qsym23_34 R T _ _))
      _ ≡ symEx (fun y => .or (.or (symHolds x R y) (symHolds y R x)) (.or (symHolds x T y) (symHolds y T x))) :=
          q10_11_281 fun _ => qorSwap _ _ _ _
      _ ≡ (x ∈ₖ symFldCls R ∪ₖ symFldCls T) := qiffTrans (qiffSymm (q10_42 _ _)) (qiffSymm (qiffTrans (qsym22_34 _ _ x)
          (qorIffCongr (qsym33_132 R x) (qsym33_132 T x))))

/-- The condition on ♀ for ↑. -/
theorem Double.symArrow [Reducibility S] :
    Double (k := .cls k) (l := .cls l) (m := .rel k l) S QF.symArrow :=
  .ofRel (fun α β => ⟨fun _ => Kind.ext_and (qextMem α) (Kind.ext_const _),
    fun _ => Kind.ext_and (Kind.ext_const _) (qextMem β)⟩)
    (fun _ z _ => Kind.ext_and (qextMemCls (Arg.app k z)) (Kind.ext_const _))
    fun _ _ w => Kind.ext_and (Kind.ext_const _) (qextMemCls (Arg.app l w))
/-- α ↑ β is given by a predicative function. -/
theorem qgivenArrow [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) : QThm S (symGiven (α ⇡ₖ β)) :=
  Double.symArrow.given α β
/-- ✱35·85 for the classes: `∃!β . ⊃ . D'(α ↑ β) = α`, with ∃!β under H, for an α that a predicative function gives; -/
theorem qsym35_85 [Reducibility S] {H : QF V} {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {β : Sym V (.cls l)}
    (h : QThm S (imp H (∃!ₖ β))) : QThm S (imp H (symDomCls (α ⇡ₖ β) =ₖ α)) :=
  qsymEqH (qkfunDom.1 _) hα fun _ => qimpIffTransL (qiffTrans (qsym33_13 _ _) (qiffTrans
    (q10_11_281 fun _ => qsym35_103 α β _ _) (q10_35 _ _))) (qimpIffSymm (qsyl h (QL.t4_73 _ _)))
/-- and ✱35·86: `∃!α . ⊃ . ᗡ'(α ↑ β) = β`, with ∃!α under H, for a β that a predicative function gives. -/
theorem qsym35_86 [Reducibility S] {H : QF V} {α : Sym V (.cls k)} {β : Sym V (.cls l)} (hβ : QThm S (symGiven β))
    (h : QThm S (imp H (∃!ₖ α))) : QThm S (imp H (symCdomCls (α ⇡ₖ β) =ₖ β)) :=
  qsymEqH (qkfunCdom.1 _) hβ fun _ => qimpIffTransL (qiffTrans (qsym33_131 _ _) (qiffTrans
    (q10_11_281 fun _ => qsym35_103 α β _ _) (qiffTrans (qex_and_perm _ _) (QL.t4_3 _ _))))
      (qimpIffSymm (qsyl h (QL.t4_73 _ _)))
/-- ✱35·413 for ↑, as ✱35·82 gives it: `(α ∪ α') ↑ (β ∪ β') = α ↑ β ⊍ α ↑ β' ⊍ α' ↑ β ⊍ α' ↑ β'` -/
theorem qsym35_413 [Reducibility S] (α α' : Sym V (.cls k)) (β β' : Sym V (.cls l)) :
    QThm S ((α ∪ₖ α') ⇡ₖ (β ∪ₖ β') =ₖ α ⇡ₖ β ⊍ₖ α ⇡ₖ β' ⊍ₖ α' ⇡ₖ β ⊍ₖ α' ⇡ₖ β') :=
  qsymEqRI (qgivenArrow _ _) (qgivenRUnion _ _) fun φ θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) l θ
    calc symHolds x ((α ∪ₖ α') ⇡ₖ (β ∪ₖ β')) y
        ≡ QF.and (.or (x ∈ₖ α) (x ∈ₖ α')) (.or (y ∈ₖ β) (y ∈ₖ β')) :=
          qiffTrans (qsym35_103 _ _ x y) (qandIffCongr (qsym22_34 α α' x) (qsym22_34 β β' y))
      _ ≡ .or (.or (QF.and (x ∈ₖ α) (y ∈ₖ β)) (QF.and (x ∈ₖ α) (y ∈ₖ β')))
            (.or (QF.and (x ∈ₖ α') (y ∈ₖ β)) (QF.and (x ∈ₖ α') (y ∈ₖ β'))) :=
          qiffTrans (qandOrL _ _ _) (qorIffCongr (QL.t4_4 _ _ _) (QL.t4_4 _ _ _))
      _ ≡ .or (.or (.or (QF.and (x ∈ₖ α) (y ∈ₖ β)) (QF.and (x ∈ₖ α) (y ∈ₖ β'))) (QF.and (x ∈ₖ α') (y ∈ₖ β)))
            (QF.and (x ∈ₖ α') (y ∈ₖ β')) := qiffSymm (QL.t4_33 _ _ _)
      _ ≡ symHolds x (α ⇡ₖ β ⊍ₖ α ⇡ₖ β' ⊍ₖ α' ⇡ₖ β ⊍ₖ α' ⇡ₖ β') y := qiffSymm (qiffTrans (qsym23_34 _ _ x y)
          (qorIffCongr (qiffTrans (qsym23_34 _ _ x y) (qorIffCongr (qiffTrans (qsym23_34 _ _ x y)
            (qorIffCongr (qsym35_103 α β x y) (qsym35_103 α β' x y))) (qsym35_103 α' β x y))) (qsym35_103 α' β' x y)))
/-- ✱35·91 for the class: `R ⪽ α ↑ α . ≡ . C'R ⊂ α` -/
theorem qsym35_91 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (R ⪽ₖ α ⇡ₖ α) (symFldCls R ⊂ₖ α)) :=
  calc (R ⪽ₖ α ⇡ₖ α)
      ≡ symAll (fun x => symAll fun y => QF.and (imp (symHolds x R y) (x ∈ₖ α)) (imp (symHolds x R y) (y ∈ₖ α))) :=
        q10_11_271 fun _ => q10_11_271 fun _ => qiffTrans (QThm.mp (qsym35_103 α α _ _) (QL.t4_85 _ _ _))
          (qiffSymm (QL.t4_76 _ _ _))
    _ ≡ QF.and (symAll fun x => symAll fun y => imp (symHolds x R y) (x ∈ₖ α))
          (symAll fun x => symAll fun y => imp (symHolds y R x) (x ∈ₖ α)) :=
        qiffTrans (qiffSymm (q11_31 _ _)) (qandCongrR _ (q11_2 _))
    _ ≡ symAll (fun x => symAll fun y => imp (.or (symHolds x R y) (symHolds y R x)) (x ∈ₖ α)) :=
        qiffTrans (q11_31 _ _) (q10_11_271 fun _ => q10_11_271 fun _ => QL.t4_77 _ _ _)
    _ ≡ (symFldCls R ⊂ₖ α) := q10_11_271 fun _ => qiffTrans (q10_23 _ _)
        (qiffSymm (QThm.mp (qsym33_132 R _) (QL.t4_84 _ _ _)))
/-- ✱37·81: `R | (α ↑ β) = (R''α) ↑ β`, -/
theorem qsym37_81 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (β : Sym V (.cls m)) :
    QThm S (R ❘ₖ α ⇡ₖ β =ₖ (R ʻʻₖ α) ⇡ₖ β) :=
  qsymEqRI (qgivenRProd _ _) (qgivenArrow _ _) fun φ θ =>
    let x := Arg.app (V := V) k φ
    let z := Arg.app (V := V) m θ
    calc symHolds x (R ❘ₖ α ⇡ₖ β) z
        ≡ symEx (fun y => QF.and (QF.and (y ∈ₖ α) (symHolds x R y)) (z ∈ₖ β)) :=
          qiffTrans (qsym34_1 R _ x z) (q10_11_281 fun _ => qiffTrans (qandCongrR _ (qsym35_103 α β _ z))
            (qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qandCongrL _ (QL.t4_3 _ _))))
      _ ≡ QF.and (x ∈ₖ R ʻʻₖ α) (z ∈ₖ β) := qiffTrans (qex_and_perm _ _) (qandCongrL _ (qiffSymm (qsym37_1 R α x)))
      _ ≡ symHolds x ((R ʻʻₖ α) ⇡ₖ β) z := qiffSymm (qsym35_103 _ β x z)
/-- and ✱37·8: `(α ↑ β) | T = α ↑ (T̆''β)`. -/
theorem qsym37_8 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (T : Sym V (.rel l m)) :
    QThm S (α ⇡ₖ β ❘ₖ T =ₖ α ⇡ₖ (T̆ₖ ʻʻₖ β)) :=
  qsymEqRI (qgivenRProd _ _) (qgivenArrow _ _) fun φ θ =>
    let x := Arg.app (V := V) k φ
    let z := Arg.app (V := V) m θ
    calc symHolds x (α ⇡ₖ β ❘ₖ T) z
        ≡ symEx (fun y => QF.and (x ∈ₖ α) (QF.and (y ∈ₖ β) (symHolds y T z))) :=
          qiffTrans (qsym34_1 _ T x z) (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qsym35_103 α β x _)) (QL.t4_32 _ _ _))
      _ ≡ QF.and (x ∈ₖ α) (z ∈ₖ T̆ₖ ʻʻₖ β) := qiffTrans (q10_35 _ _) (qandCongrR _ (qiffSymm (qsym37_105 T β z)))
      _ ≡ symHolds x (α ⇡ₖ (T̆ₖ ʻʻₖ β)) z := qiffSymm (qsym35_103 α _ x z)
end PM

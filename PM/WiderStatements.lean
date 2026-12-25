import PM.KindPairs
/-!
  ✱50·76, ✱50·761 and ✱54·44 to ✱54·452 (without ✱54·46) in a wider form than in PM/Star50.lean and PM/Star54.lean.

  ✱50·76, ·761: P❘ and R❘ relate P | Q to Q, and the things that Q relates to need not be of the type of ᗡ'P. PM's Dem.
  takes I for Q, and `q50_76` has the type that I has there. Here it is any type of which there is something, `z`: if
  there were nothing of the type, every P❘ would be one and the same. For the type of ᗡ'P no such thing is wanted
  (`q50_76`), so neither form has the other for a case.

  ✱54·44 to ✱54·452: of a Lean function φ of two things PM/Star54.lean asks three properties, two of them for x and y
  and one for every z. It is enough that φ has equivalent values at identical pairs at the pairs that the proposition
  names (`PairExt`, PM/KindPairs.lean), as ✱55·41 and ✱55·42 have it: (x, x), (x, y), (y, x) and (y, y), or in ✱54·441
  to ✱54·443, where z ≠ w, (x, y) and (y, x) alone. Each proposition of PM/Star54.lean follows, by `PairExt.ofExt`.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-! ## ✱50·76 and ✱50·761 -/
/-- `a{Q | (ι'b ↑ V)}z . ≡ . aQb`, for the classes, at values of the apparent variables. -/
theorem qcolumn [Reducibility S] (Q : Sym V (.rel k l)) (a : Sym V k) (θ : V l.ty) (z : V m.ty) :
    QThm S (iff (symHolds a (Q ❘ₖ (symUnit (Arg.app l θ) ⇡ₖ 𝐕ₖ)) (Arg.app m z)) (symHolds a Q (Arg.app l θ))) :=
  have g := (Arg.isKind (S := S) (V := V) l).red_p θ
  qiffTrans (qsym34_1 _ _ _ _) (qiffTrans (q10_11_281 fun _ => qiffTrans (qandCongrR _ (qiffTrans (qsym35_103 _ _ _ _)
      (qiffTrans (QL.t4_3 _ _) (qiffTrans (qand_true_left (qsym24_104 ((Arg.isKind m).red_p z))) (qmemUnit _ _)))))
        (QL.t4_3 _ _))
    (QThm.mp g (qsym13_195Under (ψ := fun Y => symHolds a Q Y) (qextHoldsR Q a) (QL.t2_08 _))))
/-- `z{(V ↑ ι'a) | Q}b . ≡ . aQb`, likewise. -/
theorem qrow [Reducibility S] (Q : Sym V (.rel k l)) (φ : V k.ty) (b : Sym V l) (z : V m.ty) :
    QThm S (iff (symHolds (Arg.app m z) ((𝐕ₖ ⇡ₖ symUnit (Arg.app k φ)) ❘ₖ Q) b) (symHolds (Arg.app k φ) Q b)) :=
  have g := (Arg.isKind (S := S) (V := V) k).red_p φ
  qiffTrans (qsym34_1 _ _ _ _) (qiffTrans (q10_11_281 fun _ => qandCongrL _ (qiffTrans (qsym35_103 _ _ _ _)
      (qiffTrans (qand_true_left (qsym24_104 ((Arg.isKind m).red_p z))) (qmemUnit _ _))))
    (QThm.mp g (qsym13_195Under (ψ := fun Y => symHolds Y Q b) (qextHoldsL Q b) (QL.t2_08 _))))
/-- ✱50·76 `⊢ : P❘ = R❘ . ≡ . P = R`, P❘ and R❘ being relations to relations of things of the type l to things of any
    type of which there is something, z. -/
theorem check_star50_76_any_type [Reducibility S] {P R : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    (hR : QThm S (symGiven R)) (z : V m.ty) : QThm S (iff (symProdL (m := m) P =ₖ symProdL R) (P =ₖ R)) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel k m)
  qiffI
    (qsymEqRH hP hR fun _ θ =>
      let T : Sym V (.rel l m) := symUnit (Arg.app l θ) ⇡ₖ 𝐕ₖ
      have gT : QThm S (symGiven T) := qgivenArrow _ _
      have a : QThm S (symHolds (P ❘ₖ T) (symProdL (m := m) P) T) :=
        QThm.mp (hK.reflX (qgivenRProd P T)) (qiffMpr (q43_1 _ P gT))
      have e : QThm S (imp (symProdL (m := m) P =ₖ symProdL R) (P ❘ₖ T =ₖ R ❘ₖ T)) :=
        qsyl (qextHoldsAny (P ❘ₖ T) T _ _) (qsyl (QL.t3_26 _ _) (qsyl (QThm.mp a (QL.t2_27 _ _))
            (qiffMp (q43_1 _ R gT))))
      qimpIffTransL (qiffSymm (qcolumn P _ θ z)) (qimpIffTransR (qsyl e (qextHoldsAny _ (Arg.app m z) _ _))
          (qcolumn R _ θ z)))
    (qsymEqRH (qgivenProdL P) (qgivenProdL R) fun _ θ =>
      have g := (Arg.isKind (S := S) (V := V) (.rel l m)).red_p θ
      qimpIffTransL (q43_1 _ P g) (qimpIffTransR (qsyl (Double.symRProd.2.1 P R (Arg.app (.rel l m) θ))
        (hK.congrR _ _ _)) (qiffSymm (q43_1 _ R g))))
/-- ✱50·761 `⊢ : ❘P = ❘R . ≡ . P = R`, in the same way. -/
theorem check_star50_761_any_type [Reducibility S] {P R : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    (hR : QThm S (symGiven R)) (z : V m.ty) : QThm S (iff (symProdR (k := m) P =ₖ symProdR R) (P =ₖ R)) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel m l)
  qiffI
    (qsymEqRH hP hR fun φ _ =>
      let T : Sym V (.rel m k) := 𝐕ₖ ⇡ₖ symUnit (Arg.app k φ)
      have gT : QThm S (symGiven T) := qgivenArrow _ _
      have a : QThm S (symHolds (T ❘ₖ P) (symProdR (k := m) P) T) :=
        QThm.mp (hK.reflX (qgivenRProd T P)) (qiffMpr (q43_101 _ P gT))
      have e : QThm S (imp (symProdR (k := m) P =ₖ symProdR R) (T ❘ₖ P =ₖ T ❘ₖ R)) :=
        qsyl (qextHoldsAny (T ❘ₖ P) T _ _) (qsyl (QL.t3_26 _ _) (qsyl (QThm.mp a (QL.t2_27 _ _))
            (qiffMp (q43_101 _ R gT))))
      qimpIffTransL (qiffSymm (qrow P φ _ z)) (qimpIffTransR (qsyl e (qextHoldsAny (Arg.app m z) _ _ _))
          (qrow R φ _ z)))
    (qsymEqRH (qgivenProdR P) (qgivenProdR R) fun _ θ =>
      have g := (Arg.isKind (S := S) (V := V) (.rel m k)).red_p θ
      qimpIffTransL (q43_101 _ P g) (qimpIffTransR (qsyl (Double.symRProd.2.2 (Arg.app (.rel m k) θ) P R)
        (hK.congrR _ _ _)) (qiffSymm (q43_101 _ R g))))

/-! ## ✱54·44 to ✱54·452 -/
/-- `(a, b) : a = z . b = w . ⊃ . ψ(a, b)`: a function that is extensional in z and in w, whatever ψ is. -/
@[reducible] def symClosed (ψ : Sym V k → Sym V k → QF V) (z w : Sym V k) : QF V :=
  symAll fun a => symAll fun b => imp (QF.and (a =ₖ z) (b =ₖ w)) (ψ a b)
/-- With members z and w of a class ẑ(Mz), M extensional, ψ and the function `symClosed ψ` say the same. -/
theorem qclosedAll [Reducibility S] {M : Sym V k → QF V} (hM : Kind.Ext S (Arg.el k) M) (ψ : Sym V k → Sym V k → QF V) :
    QThm S (iff (symAll fun z => symAll fun w => imp (QF.and (M z) (M w)) (ψ z w))
      (symAll fun z => symAll fun w => imp (QF.and (M z) (M w)) (symClosed ψ z w))) :=
  let X := symAll fun z => symAll fun w => imp (QF.and (M z) (M w)) (ψ z w)
  have inst : ∀ (F : Sym V k → Sym V k → QF V) φ θ, QThm S (imp (symAll fun z => symAll fun w => F z w)
      (F (Arg.app k φ) (Arg.app k θ))) := fun F φ θ =>
    qsyl (q10_1 (fun φ => symAll fun w => F (Arg.app k φ) w) φ) (q10_1 (fun θ => F (Arg.app k φ) (Arg.app k θ)) θ)
  have refl := fun φ => (Arg.isKind (S := S) (V := V) k).refl φ
  qiffI
    (q10_11_21 fun φ => q10_11_21 fun θ => QThm.mp (q10_11_21 fun α => q10_11_21 fun β =>
        let Y := QF.and (M (Arg.app k φ)) (M (Arg.app k θ))
        let Z := QF.and (Arg.app k α =ₖ Arg.app k φ) (Arg.app k β =ₖ Arg.app k θ)
        have z : QThm S (imp (QF.and (QF.and X Y) Z) Z) := QL.t3_27 _ _
        have y : QThm S (imp (QF.and (QF.and X Y) Z) Y) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
        have x : QThm S (imp (QF.and (QF.and X Y) Z) X) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
        have ma := qmprIff (qsyl y (QL.t3_26 _ _)) (qsyl (qsyl z (QL.t3_26 _ _)) (hM (Arg.app k α) (Arg.app k φ)))
        have mb := qmprIff (qsyl y (QL.t3_27 _ _)) (qsyl (qsyl z (QL.t3_27 _ _)) (hM (Arg.app k β) (Arg.app k θ)))
        QThm.mp (qimpMpH (qcomp ma mb) (qsyl x (inst (fun z w => imp (QF.and (M z) (M w)) (ψ z w)) α β)))
            (QL.t3_3 _ _ _))
      (QL.t3_3 _ _ _))
    (q10_11_21 fun φ => q10_11_21 fun θ => qsyl (inst (fun z w => imp (QF.and (M z) (M w)) (symClosed ψ z w)) φ θ)
      (QThm.mp (qsyl (inst (fun a b => imp (QF.and (a =ₖ Arg.app k φ) (b =ₖ Arg.app k θ)) (ψ a b)) φ θ)
        (QThm.mp (qandI (refl φ) (refl θ)) (QL.t2_27 _ _))) (QL.t2_05 _ _ _)))

section Pairs
variable {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) {ψ : Sym V k → Sym V k → QF V}
include hx hy
/-- ✱54·44 for a φ that has equivalent values at identical pairs at the four pairs. -/
theorem check_star54_44_at_pairs [Reducibility S] (exx : PairExt S ψ x x) (exy : PairExt S ψ x y)
    (eyx : PairExt S ψ y x)
    (eyy : PairExt S ψ y y) : QThm S (iff
    (symAll fun z => symAll fun w => imp
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (QF.and (QF.and (QF.and (ψ x x) (ψ x y)) (ψ y x)) (ψ y y))) :=
  have hK := Arg.isKind (S := S) (V := V) k
  have at' : ∀ {a b : Sym V k}, QThm S (symGiven a) → QThm S (symGiven b) → PairExt S ψ a b →
      QThm S (iff (symClosed ψ a b) (ψ a b)) := fun ga gb e => QThm.mp ga (qsym13_21Under e (QL.t2_08 _) (qput gb))
  have h1 : ∀ w, Kind.Ext S (Arg.el k) fun z => symClosed ψ z w := fun _ => Kind.ext_all fun _ => Kind.ext_all fun _ =>
    Kind.ext_imp (Kind.ext_and (Kind.ext_eqR hK _) (Kind.ext_const _)) (Kind.ext_const _)
  have h2 : ∀ z, Kind.Ext S (Arg.el k) (symClosed ψ z) := fun _ => Kind.ext_all fun _ => Kind.ext_all fun _ =>
    Kind.ext_imp (Kind.ext_and (Kind.ext_const _) (Kind.ext_eqR hK _)) (Kind.ext_const _)
  qiffTrans (qclosedAll (M := fun z => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => qextMem _) ψ)
    (qiffTrans (q54_44 hx hy (h1 x) (h1 y) h2) (qandIffCongr (qandIffCongr (qandIffCongr (at' hx hx exx)
        (at' hx hy exy))
      (at' hy hx eyx)) (at' hy hy eyy)))
/-- ✱54·441, likewise at the two pairs (x, y) and (y, x). -/
theorem check_star54_441_at_pairs [Reducibility S] (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x) : QThm S (iff
    (symAll fun z => symAll fun w => imp (QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (z ≠ₖ w)) (ψ z w))
    (.or (x =ₖ y) (QF.and (ψ x y) (ψ y x)))) :=
  have hK := Arg.isKind (S := S) (V := V) k
  have r : ∀ {z : Sym V k}, QThm S (symGiven z) → QThm S (.or (z =ₖ z) (ψ z z)) := fun g =>
    QThm.mp (hK.reflX g) (QL.t2_2 _ _)
  have same : ∀ {a : Sym V k}, QThm S (symGiven a) → PairExt S (fun z w => .or (z =ₖ w) (ψ z w)) a a := fun g _ _ =>
    qsyl (qcomp (qsyl (qsyl (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (hK.symm _ _))) (hK.trans _ _ _)) (QL.t2_2 _ _))
      (qput (r g))) (QL.t5_1 _ _)
  have other : ∀ {a b : Sym V k}, PairExt S ψ a b → PairExt S (fun z w => .or (z =ₖ w) (ψ z w)) a b :=
      fun {a b} e φ θ =>
    qorUnder (qimpIffTrans (qsyl (QL.t3_26 _ _) (hK.congrL (Arg.app k φ) a (Arg.app k θ)))
      (qsyl (QL.t3_27 _ _) (hK.congrR (Arg.app k θ) b a))) (e φ θ)
  qiffTrans (q10_11_271 fun _ => q10_11_271 fun _ => QL.t5_6 _ _ _)
    (qiffTrans (check_star54_44_at_pairs hx hy (ψ := fun z w => .or (z =ₖ w) (ψ z w))
        (same hx) (other exy) (other eyx) (same hy))
      (qiffTrans (qiffTrans (qiffTrans (QL.t4_3 _ _) (qand_true_left (r hy))) (qandCongrL _ (qand_true_left (r hx))))
        (qiffTrans (qandCongrR _ (qorIffCongr (qsym13_16 y x) (QL.t4_2 _))) (qiffSymm (QL.t4_41 _ _ _)))))
/-- ✱54·442, likewise. -/
theorem check_star54_442_at_pairs [Reducibility S] (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x) :
    QThm S (imp (x ≠ₖ y) (iff
    (symAll fun z => symAll fun w => imp (QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (z ≠ₖ w)) (ψ z w))
    (QF.and (ψ x y) (ψ y x)))) :=
  qimpIffTransL (check_star54_441_at_pairs hx hy exy eyx) (qimpIffSymm (QL.t4_74 _ _))
/-- ✱54·443, likewise. -/
theorem check_star54_443_at_pairs [Reducibility S] (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x) :
    QThm S (imp (QF.and (x ≠ₖ y) (iff (ψ x y) (ψ y x))) (iff
    (symAll fun z => symAll fun w => imp (QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (z ≠ₖ w)) (ψ z w))
    (ψ x y))) :=
  qimpIffTrans (qsyl (QL.t3_26 _ _) (check_star54_442_at_pairs hx hy exy eyx))
    (qimpIffSymm (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qiffMp (QL.t4_71 _ _)))))
/-- ✱54·45, likewise at the four pairs: from ✱54·44 for ∼φ, by ✱11·52. -/
theorem check_star54_45_at_pairs [Reducibility S] (exx : PairExt S ψ x x) (exy : PairExt S ψ x y)
    (eyx : PairExt S ψ y x)
    (eyy : PairExt S ψ y y) : QThm S (iff
    (symEx fun z => symEx fun w => QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (.or (.or (.or (ψ x x) (ψ x y)) (ψ y x)) (ψ y y))) :=
  have no : ∀ {a b : Sym V k}, PairExt S ψ a b → PairExt S (fun z w => .neg (ψ z w)) a b := fun e φ θ =>
    qsyl (e φ θ) (qiffMp (QL.t4_11 _ _))
  have dm : ∀ {X p d : QF V}, QThm S (iff (.neg X) p) → QThm S (iff (.neg (QF.and X (.neg d))) (.or p d)) := fun h =>
    qiffTrans (QL.t4_51 _ _) (qorIffCongr h (qiffSymm (QL.t4_13 _)))
  qiffTrans (q11_52 (fun φ θ => QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => Arg.app k φ ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => Arg.app k θ ∈ₖ β ∪ₖ γ))
            fun φ θ => ψ (Arg.app k φ) (Arg.app k θ))
    (qiffTrans (qiffNeg (check_star54_44_at_pairs hx hy (ψ := fun z w => .neg (ψ z w))
        (no exx) (no exy) (no eyx) (no eyy)))
      (dm (dm (dm (qiffSymm (QL.t4_13 _))))))
/-- ✱54·451, likewise. -/
theorem check_star54_451_at_pairs [Reducibility S] (exx : PairExt S ψ x x) (exy : PairExt S ψ x y)
    (eyx : PairExt S ψ y x)
    (eyy : PairExt S ψ y y) : QThm S (imp (QF.and (.neg (ψ x x)) (.neg (ψ y y))) (iff
    (symEx fun z => symEx fun w => QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (.or (ψ x y) (ψ y x)))) :=
  qimpIffTransL (qiffTrans (check_star54_45_at_pairs hx hy exx exy eyx eyy) (qiffTrans (QL.t4_31 _ _)
      (qorIffCongr (QL.t4_2 _) (QL.t4_33 _ _ _))))
    (qimpIffTrans (qimpIffSymm (qsyl (QL.t3_27 _ _) (QL.t4_74 _ _)))
      (qimpIffSymm (qsyl (QL.t3_26 _ _) (QL.t4_74 _ _))))
/-- ✱54·452, likewise. -/
theorem check_star54_452_at_pairs [Reducibility S] (exx : PairExt S ψ x x) (exy : PairExt S ψ x y)
    (eyx : PairExt S ψ y x)
    (eyy : PairExt S ψ y y) : QThm S (imp
    (QF.and (QF.and (.neg (ψ x x)) (.neg (ψ y y))) (iff (ψ x y) (ψ y x))) (iff
    (symEx fun z => symEx fun w => QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (ψ x y))) :=
  qimpIffTrans (qsyl (QL.t3_26 _ _) (check_star54_451_at_pairs hx hy exx exy eyx eyy))
    (qimpIffTransL (QL.t4_31 _ _) (qimpIffSymm (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qiffMp (QL.t4_72 _ _))))))
end Pairs
end PM

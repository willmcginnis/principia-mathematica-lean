import PM.KindPairs
/-!
  ✱50·76, ✱50·761 and ✱37·71 to ✱37·713 in a wider form than in PM/Star50.lean and PM/Star37.lean, which has need of
  later files. The wider forms of ✱33·28 (`check_star33_28_three_types`), of ✱35·93, ·931, ·94 and ·941
  (`check_star35_93_two_types` and the three after it) and of ✱38·31 (`check_star38_31_any_operation`) stand in their
  chapters.

  ✱50·76, ·761: P❘ and R❘ relate P | Q to Q, and the things that Q relates to need not be of the type of ᗡ'P. PM's Dem.
  takes I for Q, and `q50_76` has the type that I has there. Here it is any type of which there is something, `z`: if
  there were nothing of the type, every P❘ would be one and the same. For the type of ᗡ'P no such thing is wanted
  (`q50_76`), so neither form has the other for a case.

  ✱37·71 to ·713: PM/Star37.lean asks of the class of classes κ that identical classes α have equivalent α ∈ κ. It is
  enough that some φ! gives κ, as ✱38 and the later chapters ask it of such a letter, and as each of the four asserts
  itself, or its second member (`qredOfIncl`, `qredOfEq`). The four of PM/Star37.lean follow, by `qgivenOfClsExt`.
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

/-! ## ✱37·71 to ✱37·713 -/
/-- `κ ⊂ Q''β . ⊃ . κ = Q''(T''κ ∩ β)`, T a description, is extensional in κ, -/
theorem qextBack [Reducibility S] (Q : Sym V (.rel k l)) (β : Sym V (.cls l)) (Φ : Sym V (.rel l k) → QF V) :
    Kind.Ext S (Arg.el (.cls k)) fun κ : Sym V (.cls k) =>
      imp (symSub κ (symImg Q β)) (symDesc Φ fun T => symEq κ (symImg Q (symInter (symImg T κ) β))) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls k)
  Kind.ext_imp (qextSubL _) (Kind.ext_desc Φ fun θ => fun κ κ' =>
    have F := (qmapImg Q).comp ((qmapInterL (S := S) β).comp (qmapImg (Arg.app (.rel l k) θ)))
    qimpIffTrans (hK.congrL κ κ' _) (qsyl (F κ κ') (hK.congrR _ _ κ')))
/-- and so is `κ ⊂ Q''β . ≡ . (∃γ) . γ ⊂ β . κ = Q''γ`. -/
theorem qextFrom [Reducibility S] (Q : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    Kind.Ext S (Arg.el (.cls k)) fun κ : Sym V (.cls k) =>
      iff (symSub κ (symImg Q β)) (symEx fun γ : Sym V (.cls l) => QF.and (symSub γ β) (symEq κ (symImg Q γ))) :=
  Kind.ext_iff (qextSubL _)
    (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind (.cls k)) _))

section Star37
variable {a b : Ty}
/-- An extensional κ is given by some φ!, for a class of classes of terms. -/
theorem qgivenOfClsExt [Reducibility S] {κ : (V a → QF V) → QF V} (h : ClsExt S κ) :
    QThm S (symGiven (k := .cls (.cls (.ind a))) κ) := Arg.given_of_ext (k := .cls (.ind a)) (Kind.ext_cls h)
/-- ✱37·71 `⊢ : κ ⊂ R⃗''β . ⊃ . κ = R⃗''{(Cnv'R⃗)''κ ∩ β}` for every κ that some φ! gives; -/
theorem check_star37_71_given [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (κ : (V a → QF V) → QF V)
    (hκ : QThm S (symGiven (k := .cls (.cls (.ind a))) κ)) :
    QThm S (imp (κ ⊂ R⃗ ʻʻ β) (descIC (relDescFunCI R⃗) fun T => clsClsEq κ (R⃗ ʻʻ (T ʻʻ κ ∩ β)))) :=
  QThm.mp hκ (qgivenImp (k := .cls (.cls (.ind a))) (qextBack (k := .cls (.ind a)) (l := .ind b)
      (symReferents (k := .ind a) (l := .ind b) R) β _)
    (fun φ => q37_71 R β (clsApp φ) (clsExt_cls _)) κ)
/-- ✱37·711 `⊢ : κ ⊂ R⃖''β . ⊃ . κ = R⃖''{(Cnv'R⃖)''κ ∩ β}`, -/
theorem check_star37_711_given [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) (κ : (V b → QF V) → QF V)
    (hκ : QThm S (symGiven (k := .cls (.cls (.ind b))) κ)) :
    QThm S (imp (κ ⊂ R⃖ ʻʻ β) (descIC (relDescFunCI R⃖) fun T => clsClsEq κ (R⃖ ʻʻ (T ʻʻ κ ∩ β)))) :=
  QThm.mp hκ (qgivenImp (k := .cls (.cls (.ind b))) (qextBack (k := .cls (.ind b)) (l := .ind a)
      (symRelata (k := .ind a) (l := .ind b) R) β _)
    (fun φ => q37_711 R β (clsApp φ) (clsExt_cls _)) κ)
/-- ✱37·712 `⊢ : κ ⊂ R⃗''β . ≡ . (∃γ) . γ ⊂ β . κ = R⃗''γ` -/
theorem check_star37_712_given [Reducibility S] (R : V a → V b → QF V) (β : V b → QF V) (κ : (V a → QF V) → QF V)
    (hκ : QThm S (symGiven (k := .cls (.cls (.ind a))) κ)) :
    QThm S (iff (κ ⊂ R⃗ ʻʻ β) (clsEx fun γ => QF.and (γ ⊂ β) (clsClsEq κ (R⃗ ʻʻ γ)))) :=
  QThm.mp hκ (qgivenImp (k := .cls (.cls (.ind a))) (qextFrom (k := .cls (.ind a)) (l := .ind b)
      (symReferents (k := .ind a) (l := .ind b) R) β)
    (fun φ => q37_712 R β (clsApp φ) (clsExt_cls _)) κ)
/-- and ✱37·713 `⊢ : κ ⊂ R⃖''β . ≡ . (∃γ) . γ ⊂ β . κ = R⃖''γ`, in the same way. -/
theorem check_star37_713_given [Reducibility S] (R : V a → V b → QF V) (β : V a → QF V) (κ : (V b → QF V) → QF V)
    (hκ : QThm S (symGiven (k := .cls (.cls (.ind b))) κ)) :
    QThm S (iff (κ ⊂ R⃖ ʻʻ β) (clsEx fun γ => QF.and (γ ⊂ β) (clsClsEq κ (R⃖ ʻʻ γ)))) :=
  QThm.mp hκ (qgivenImp (k := .cls (.cls (.ind b))) (qextFrom (k := .cls (.ind b)) (l := .ind a)
      (symRelata (k := .ind a) (l := .ind b) R) β)
    (fun φ => q37_713 R β (clsApp φ) (clsExt_cls _)) κ)
end Star37
end PM

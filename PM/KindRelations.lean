import PM.KindCalculus
/-!
  The notions of ✱31, ✱32, ✱33 and ✱37 for things of any kind: R̆, R⃗, R⃖, D, ᗡ, C, F and E!!R''β, with the
  propositions on them that the Dem.s and hints of ✱40 name or the proofs of PM/Star40.lean need.

  PM uses these notions in ✱40 to ✱43 for relations of classes to terms (✱40·4), of classes of classes to terms
  (✱42·3), between relations (✱42·2, ✱43·1) and so on, and proves them for relations between terms. As in
  PM/KindCalculus.lean, each is stated here once for the kinds that `Arg` lists. R''β, R_∈ and R'''κ for any kinds are
  in PM/Star38.lean, and the analogues of ✱37·6, ✱37·62, ✱37·63 and ✱37·45 in PM/Kinds.lean.

  R⃗'y, D'R and the like are descriptions, (ια)(αR⃗y) and (ια)(αDR), as in PM/Star32.lean and PM/Star33.lean. R⃗, R⃖, D,
  ᗡ and C are relations of the form X̂Ŷ(X = FY), where FY is a class (`KFun`), and a proposition about such a
  description is one about the class FY. For an extensional G, G(R'Y) . ≡ . G(FY) if Y is given by a predicative
  function (`KFun.at`; `KFun.atH`, with that as a hypothesis), and G(R'Y) . ⊃ . G(FY) for any Y (`KFun.imp`). For D'R
  the Y is R itself. A relation between terms is so given (`Arg.given_rel`).

  Signs: those of the earlier files with a k, as in PM/KindCalculus.lean. Names: `qsym33_16` is the analogue of ✱33·16
  and so on; where PM's proposition has D'R, ᗡ'R or C'R, the analogue has the class, X̂{(∃Y) . XRY} and the like.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l m : Arg}
/-- ✱31·02 for any kinds: R̆. -/
@[reducible] def symConv (R : Sym V (.rel k l)) : Sym V (.rel l k) := fun Y X => symHolds X R Y
/-- The class X̂(XRY), which R⃗'Y is. -/
@[reducible] def symRefCls (R : Sym V (.rel k l)) (Y : Sym V l) : Sym V (.cls k) := fun X => symHolds X R Y
/-- The class Ŷ(XRY), which R⃖'X is. -/
@[reducible] def symRelCls (R : Sym V (.rel k l)) (X : Sym V k) : Sym V (.cls l) := fun Y => symHolds X R Y
/-- ✱32·01: R⃗ = α̂Ŷ{α = X̂(XRY)}. -/
@[reducible] def symReferents (R : Sym V (.rel k l)) : Sym V (.rel (.cls k) l) := fun α Y => symEq α (symRefCls R Y)
/-- ✱32·02: R⃖ = β̂X̂{β = Ŷ(XRY)}. -/
@[reducible] def symRelata (R : Sym V (.rel k l)) : Sym V (.rel (.cls l) k) := fun β X => symEq β (symRelCls R X)
/-- The class X̂{(∃Y) . XRY}, which D'R is. -/
@[reducible] def symDomCls (R : Sym V (.rel k l)) : Sym V (.cls k) := fun X => symEx fun Y => symHolds X R Y
/-- The class Ŷ{(∃X) . XRY}, which ᗡ'R is. -/
@[reducible] def symCdomCls (R : Sym V (.rel k l)) : Sym V (.cls l) := fun Y => symEx fun X => symHolds X R Y
/-- The class X̂{(∃Y) : XRY . ∨ . YRX}, which C'R is. -/
@[reducible] def symFldCls (R : Sym V (.rel k k)) : Sym V (.cls k) := fun X =>
  symEx fun Y => .or (symHolds X R Y) (symHolds Y R X)
/-- ✱33·01: D. -/
@[reducible] def symDom : Sym V (.rel (.cls k) (.rel k l)) := fun α R => symEq α (symDomCls R)
/-- ✱33·02: ᗡ. -/
@[reducible] def symCdom : Sym V (.rel (.cls l) (.rel k l)) := fun β R => symEq β (symCdomCls R)
/-- ✱33·03: C. -/
@[reducible] def symField : Sym V (.rel (.cls k) (.rel k k)) := fun γ R => symEq γ (symFldCls R)
/-- ✱33·04: F = X̂R̂{(∃Y) : XRY . ∨ . YRX}. -/
@[reducible] def symFieldOf : Sym V (.rel k (.rel k k)) := fun X R => symFldCls R X
/-- ✱37·05: E!!R''β. -/
@[reducible] def symImgE (R : Sym V (.rel k l)) (β : Sym V (.cls l)) : QF V :=
  symAll fun Y => imp (symMem Y β) (symE (symFn R Y))
end QF

/-! The signs for things of any kind (scoped to `PM`). -/
/-- `R̆ₖ` -/
scoped postfix:max "̆ₖ" => QF.symConv
/-- `R⃗ₖ` -/
scoped postfix:max "⃗ₖ" => QF.symReferents
/-- `R⃖ₖ` -/
scoped postfix:max "⃖ₖ" => QF.symRelata
/-- `R ʻₖ Y`, the condition of the description R'Y -/
scoped infixr:80 " ʻₖ " => QF.symFn
/-- `R ʻʻₖ β` -/
scoped infixr:80 " ʻʻₖ " => QF.symImg
/-- `R ʻʻʻₖ κ` -/
scoped infixr:80 " ʻʻʻₖ " => QF.symImgEps
/-- `E‼ₖ R ʻʻ β` -/
scoped notation:50 "E‼ₖ " R:81 " ʻʻ " β:80 => QF.symImgE R β
/-- D -/
scoped notation "𝐃ₖ" => QF.symDom
/-- ᗡ -/
scoped notation "ᗡₖ" => QF.symCdom
/-- C -/
scoped notation "𝐂ₖ" => QF.symField
/-- F -/
scoped notation "𝐅ₖ" => QF.symFieldOf

variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-- For terms these are the macros of ✱31, ✱32, ✱33 and ✱37. -/
theorem check_kind_relations (a b : Ty) (R : V a → V b → QF V) (T : V a → V a → QF V) (y : V b) (β : V b → QF V) :
    @symConv V (.ind a) (.ind b) R = relConv R ∧ @symReferents V (.ind a) (.ind b) R = relReferents R ∧
    @symRelata V (.ind a) (.ind b) R = relRelata R ∧ @symDomCls V (.ind a) (.ind b) R = domCls R ∧
    @symCdomCls V (.ind a) (.ind b) R = cdomCls R ∧ @symFldCls V (.ind a) T = fldCls T ∧
    @symDom V (.ind a) (.ind b) = Dom ∧ @symCdom V (.ind a) (.ind b) = ConvDom ∧ @symField V (.ind a) = Field ∧
    @symFieldOf V (.ind a) = FieldOf ∧ @symFn V (.ind a) (.ind b) R y = descFun R y ∧
    @symImg V (.ind a) (.ind b) R β = relImg R β ∧ @symImgEps V (.ind a) (.ind b) R = relImgEps R ∧
    @symImgE V (.ind a) (.ind b) R β = imgExists R β :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Relations of the form X̂Ŷ(X = FY) -/

/-- FY is given by a predicative function for every Y, and identical Y have identical FY. -/
def KFun (S : Sys V) (F : Sym V l → Sym V m) : Prop :=
  (∀ Y, QThm S (symGiven (F Y))) ∧ ∀ Y Y', QThm S (imp (Y =ₖ Y') (F Y =ₖ F Y'))

section Function
variable {F : Sym V l → Sym V m}
/-- G(FY) is extensional in Y if G is extensional. -/
theorem KFun.ext (h : KFun S F) {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) :
    Kind.Ext S (Arg.el l) fun Y => G (F Y) := fun Y Y' => qsyl (h.2 Y Y') (hG _ _)
/-- X̂Ŷ(X = FY) is given by a predicative function. -/
theorem KFun.given [Reducibility S] (h : KFun S F) : QThm S (symGiven (k := .rel m l) fun X Y => X =ₖ F Y) :=
  qgivenRel (fun Y => Kind.ext_eqL (Arg.isKind m) (F Y)) fun X => h.ext (Kind.ext_eqR (Arg.isKind m) X)
/-- X{X̂Ŷ(X = FY)}Y . ≡ . X = FY, for any X and for a Y that a predicative function gives. -/
theorem KFun.holds [Reducibility S] (h : KFun S F) (X : Sym V m) {Y : Sym V l} (hY : QThm S (symGiven Y)) :
    QThm S (iff (symHolds X (fun X Y => X =ₖ F Y) Y) (X =ₖ F Y)) :=
  qsymHolds (R := fun X Y => X =ₖ F Y) (fun Y => Kind.ext_eqL (Arg.isKind m) (F Y))
    (fun X => h.ext (Kind.ext_eqR (Arg.isKind m) X)) ((Arg.isKind m).el_red X _) hY
/-- G(R'Y) . ≡ . G(FY), where R = X̂Ŷ(X = FY), for an extensional G and a Y that a predicative function gives. -/
theorem KFun.at [Reducibility S] (h : KFun S F) {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) {Y : Sym V l}
    (hY : QThm S (symGiven Y)) : QThm S (iff (symDesc (symFn (fun X Y => X =ₖ F Y) Y) G) (G (F Y))) :=
  (Arg.isKind m).descAt (h.1 Y) (fun χ => h.holds (Arg.app m χ) hY) hG
/-- E!R'Y, where R = X̂Ŷ(X = FY), for a Y that a predicative function gives. -/
theorem KFun.exists1 [Reducibility S] (h : KFun S F) {Y : Sym V l} (hY : QThm S (symGiven Y)) :
    QThm S (symE (symFn (fun X Y => X =ₖ F Y) Y)) :=
  QThm.mp ((Arg.isKind m).descIs (h.1 Y) fun χ => h.holds (Arg.app m χ) hY) (Kind.descE _)
/-- `KFun.at` with (∃φ) . Y = φ! as a hypothesis: for an extensional G and any Y, that hypothesis implies
    G(R'Y) . ≡ . G(FY), where R = X̂Ŷ(X = FY). -/
theorem KFun.atH [Reducibility S] (h : KFun S F) {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) (Y : Sym V l) :
    QThm S (QF.imp (symGiven Y) (iff (symDesc (symFn (fun X Y => X =ₖ F Y) Y) G) (G (F Y)))) :=
  qgivenImp (G := fun Y => iff (symDesc (symFn (fun X Y => X =ₖ F Y) Y) G) (G (F Y)))
    (Kind.ext_iff (qextDescCond (fun X Y => symHolds X (fun X Y => X =ₖ F Y) Y)
      (fun X => qextHoldsR (fun X Y => X =ₖ F Y) X) G) (h.ext hG)) (fun φ => h.at hG ((Arg.isKind l).red_p φ)) Y
/-- G(R'Y) . ⊃ . G(FY), where R = X̂Ŷ(X = FY), for an extensional G and any Y. -/
theorem KFun.imp [Reducibility S] (h : KFun S F) {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) (Y : Sym V l) :
    QThm S (QF.imp (symDesc (symFn (fun X Y => X =ₖ F Y) Y) G) (G (F Y))) :=
  qimpMpH (QL.t2_08 _) (qsyl (qsyl (Kind.descE _) (qfnGiven _ Y)) (qsyl (h.atH hG Y) (QL.t3_26 _ _)))
/-- E!!R''β for such a relation, for any β. -/
theorem KFun.imgE [Reducibility S] (h : KFun S F) (β : Sym V (.cls l)) :
    QThm S (symImgE (fun X Y => X =ₖ F Y) β) :=
  q10_11 fun φ => QThm.mp (h.exists1 ((Arg.isKind l).red_p φ)) (QL.t2_02 _ _)
end Function

/-- X̂{C(X, Y)} as a function of Y, for a C extensional in both. -/
theorem KFun.ofCls [Reducibility S] {C : Sym V l → Sym V (.cls k)} (h1 : ∀ Y, Kind.Ext S (Arg.el k) (C Y))
    (h2 : ∀ X, Kind.Ext S (Arg.el l) fun Y => C Y X) : KFun S C :=
  ⟨fun Y => Arg.given_of_ext (h1 Y), fun Y Y' => (Arg.isCls k).eqH (Arg.isKind k) (h1 Y) fun φ => h2 (Arg.app k φ) Y Y'⟩
/-- R⃗ -/
theorem qkfunReferents [Reducibility S] (R : Sym V (.rel k l)) : KFun S (symRefCls R) :=
  .ofCls (qextHoldsL R) (qextHoldsR R)
/-- R⃖ -/
theorem qkfunRelata [Reducibility S] (R : Sym V (.rel k l)) : KFun S (symRelCls R) :=
  .ofCls (qextHoldsR R) (qextHoldsL R)
/-- D -/
theorem qkfunDom [Reducibility S] : KFun S (symDomCls : Sym V (.rel k l) → Sym V (.cls k)) :=
  .ofCls (fun R => Kind.ext_ex fun θ => qextHoldsL R (Arg.app l θ))
    fun X => Kind.ext_ex fun θ => qextHoldsAny X (Arg.app l θ)
/-- ᗡ -/
theorem qkfunCdom [Reducibility S] : KFun S (symCdomCls : Sym V (.rel k l) → Sym V (.cls l)) :=
  .ofCls (fun R => Kind.ext_ex fun θ => qextHoldsR R (Arg.app k θ))
    fun Y => Kind.ext_ex fun θ => qextHoldsAny (Arg.app k θ) Y
/-- C -/
theorem qkfunField [Reducibility S] : KFun S (symFldCls : Sym V (.rel k k) → Sym V (.cls k)) :=
  .ofCls (fun R => Kind.ext_ex fun θ => qextOr (qextHoldsL R (Arg.app k θ)) (qextHoldsR R (Arg.app k θ)))
    fun X => Kind.ext_ex fun θ => qextOr (qextHoldsAny X (Arg.app k θ)) (qextHoldsAny (Arg.app k θ) X)

/-! ## The analogues that ✱40 uses -/

/-- ✱31·11: `YR̆X . ≡ . XRY` -/
theorem qsym31_11 [Reducibility S] (R : Sym V (.rel k l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (symHolds Y R̆ₖ X) (symHolds X R Y)) :=
  qsymHoldsAny (ψ := R̆ₖ) (fun X => qextHoldsR R X) (fun Y => qextHoldsL R Y) (qsyl (qholdsGiven X R Y) (QL.t3_22 _ _))
/-- ✱32·12: `E!R⃗'Y`, for a Y that a predicative function gives. -/
theorem qsym32_12 [Reducibility S] (R : Sym V (.rel k l)) {Y : Sym V l} (hY : QThm S (symGiven Y)) :
    QThm S (symE (R⃗ₖ ʻₖ Y)) := (qkfunReferents R).exists1 hY
/-- ✱32·121: `E!R⃖'X`, likewise. -/
theorem qsym32_121 [Reducibility S] (R : Sym V (.rel k l)) {X : Sym V k} (hX : QThm S (symGiven X)) :
    QThm S (symE (R⃖ₖ ʻₖ X)) := (qkfunRelata R).exists1 hX
/-- `X ∈ X̂(XRY) . ≡ . XRY`, for any X and Y. -/
theorem qmemReferents [Reducibility S] (R : Sym V (.rel k l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (X ∈ₖ symRefCls R Y) (symHolds X R Y)) :=
  qsymMem (qextHoldsL R Y) (qsyl (qholdsGiven X R Y) (QL.t3_26 _ _))
/-- `Y ∈ Ŷ(XRY) . ≡ . XRY`, for any X and Y. -/
theorem qmemRelata [Reducibility S] (R : Sym V (.rel k l)) (X : Sym V k) (Y : Sym V l) :
    QThm S (iff (Y ∈ₖ symRelCls R X) (symHolds X R Y)) :=
  qsymMem (qextHoldsR R X) (qsyl (qholdsGiven X R Y) (QL.t3_27 _ _))
/-- ✱32·18: `X ∈ R⃗'Y . ≡ . XRY`, for a Y that a predicative function gives. -/
theorem qsym32_18 [Reducibility S] (R : Sym V (.rel k l)) (X : Sym V k) {Y : Sym V l} (hY : QThm S (symGiven Y)) :
    QThm S (iff (symDesc (R⃗ₖ ʻₖ Y) fun α => X ∈ₖ α) (symHolds X R Y)) :=
  qiffTrans ((qkfunReferents R).at (qextMemCls X) hY) (qmemReferents R X Y)
/-- ✱32·181: `Y ∈ R⃖'X . ≡ . XRY`, for an X that a predicative function gives. -/
theorem qsym32_181 [Reducibility S] (R : Sym V (.rel k l)) {X : Sym V k} (hX : QThm S (symGiven X)) (Y : Sym V l) :
    QThm S (iff (symDesc (R⃖ₖ ʻₖ X) fun β => Y ∈ₖ β) (symHolds X R Y)) :=
  qiffTrans ((qkfunRelata R).at (qextMemCls Y) hX) (qmemRelata R X Y)

/-- ✱33·13: `X ∈ D'R . ≡ . (∃Y) . XRY` -/
theorem qsym33_13 [Reducibility S] (R : Sym V (.rel k l)) (X : Sym V k) :
    QThm S (iff (X ∈ₖ symDomCls R) (symEx fun Y => symHolds X R Y)) :=
  qsymMem (Kind.ext_ex fun θ => qextHoldsL R (Arg.app l θ)) (QThm.mp (q10_11 fun θ =>
    qsyl (qholdsGiven X R (Arg.app l θ)) (QL.t3_26 _ _)) (qiffMp (q10_23 _ _)))
/-- ✱33·131: `Y ∈ ᗡ'R . ≡ . (∃X) . XRY` -/
theorem qsym33_131 [Reducibility S] (R : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (iff (Y ∈ₖ symCdomCls R) (symEx fun X => symHolds X R Y)) :=
  qsymMem (Kind.ext_ex fun θ => qextHoldsR R (Arg.app k θ)) (QThm.mp (q10_11 fun θ =>
    qsyl (qholdsGiven (Arg.app k θ) R Y) (QL.t3_27 _ _)) (qiffMp (q10_23 _ _)))
/-- ✱33·132: `X ∈ C'R . ≡ : (∃Y) : XRY . ∨ . YRX` -/
theorem qsym33_132 [Reducibility S] (R : Sym V (.rel k k)) (X : Sym V k) :
    QThm S (iff (X ∈ₖ symFldCls R) (symEx fun Y => .or (symHolds X R Y) (symHolds Y R X))) :=
  qsymMem (Kind.ext_ex fun θ => qextOr (qextHoldsL R (Arg.app k θ)) (qextHoldsR R (Arg.app k θ)))
    (QThm.mp (q10_11 fun θ => QThm.mp (qandI (qsyl (qholdsGiven X R (Arg.app k θ)) (QL.t3_26 _ _))
      (qsyl (qholdsGiven (Arg.app k θ) R X) (QL.t3_27 _ _))) (qiffMp (QL.t4_77 _ _ _))) (qiffMp (q10_23 _ _)))
/-- ✱33·16: `C'R = D'R ∪ ᗡ'R` -/
theorem qsym33_16 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (symFldCls R =ₖ symDomCls R ∪ₖ symCdomCls R) :=
  qsymEqI (qkfunField.1 R) (qgivenUnion _ _) fun φ => qiffTrans (qsym33_132 R (Arg.app k φ))
    (qiffTrans (qiffSymm (q10_42 _ _)) (qiffSymm (qiffTrans (qsym22_34 _ _ (Arg.app k φ))
      (qorIffCongr (qsym33_13 R (Arg.app k φ)) (qsym33_131 R (Arg.app k φ))))))
/-- ✱33·161: `D'R ⊂ C'R . ᗡ'R ⊂ C'R` -/
theorem qsym33_161 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (symDomCls R ⊂ₖ symFldCls R) (symCdomCls R ⊂ₖ symFldCls R)) :=
  have h := fun φ => qiffMpr (qiffTrans (qsym33_132 (S := S) R (Arg.app k φ)) (qiffSymm (q10_42 _ _)))
  qandI (q10_11 fun φ => qsyl (qiffMp (qsym33_13 R (Arg.app k φ))) (qsyl (QL.t2_2 _ _) (h φ)))
    (q10_11 fun φ => qsyl (qiffMp (qsym33_131 R (Arg.app k φ))) (qsyl (QThm.add _ _) (h φ)))
/-- ✱33·24, the last member: `∃!C'R . ≡ . ∃̇!R` -/
theorem qsym33_24 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (iff (∃!ₖ symFldCls R) (∃̇!ₖ R)) :=
  qiffTrans (q10_11_281 fun φ => qsym33_132 R (Arg.app k φ))
    (q11_7 fun φ θ => symHolds (Arg.app k φ) R (Arg.app k θ))
/-- `C'R = F⃗'R`, as an identity of classes, for an R that a predicative function gives: in substance ✱33·51, `x ∈ C'R
    . ≡ . xFR`. -/
theorem qfieldReferents [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symFldCls R =ₖ symRefCls 𝐅ₖ R) :=
  qsymEqI (qkfunField.1 R) ((qkfunReferents 𝐅ₖ).1 R) fun φ => qiffTrans (qsym33_132 R (Arg.app k φ))
    (qiffSymm (qiffTrans (qmemReferents 𝐅ₖ (Arg.app k φ) R) (qsym21_3 (ψ := 𝐅ₖ)
      (fun R => Kind.ext_ex fun θ => qextOr (qextHoldsL R (Arg.app k θ)) (qextHoldsR R (Arg.app k θ)))
      (fun X => Kind.ext_ex fun θ => qextOr (qextHoldsAny X (Arg.app k θ)) (qextHoldsAny (Arg.app k θ) X))
      ((Arg.isKind k).red_p φ) hR)))
/-- ✱33·5: `C = F⃗` -/
theorem qsym33_5 [Reducibility S] : QThm S ((𝐂ₖ : Sym V (.rel (.cls k) (.rel k k))) =ₖ 𝐅ₖ⃗ₖ) :=
  have hF := qkfunReferents (S := S) (𝐅ₖ : Sym V (.rel k (.rel k k)))
  QThm.mp (q10_11 fun φ => q10_11 fun θ =>
    have g := (Arg.isKind (S := S) (.rel k k)).red_p θ
    qiffTrans (qkfunField.holds (Arg.app (.cls k) φ) g) (qiffTrans
      (QThm.mp (qfieldReferents g) ((Arg.isKind (.cls k)).congrR _ _ (Arg.app (.cls k) φ)))
      (qiffSymm (hF.holds (Arg.app (.cls k) φ) g)))) (qiffMpr (qsym21_43 qkfunField.given hF.given))

/-- ✱37·105: `X ∈ R̆''β . ≡ . (∃Y) . Y ∈ β . YRX` -/
theorem qsym37_105 [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls k)) (X : Sym V l) :
    QThm S (iff (X ∈ₖ R̆ₖ ʻʻₖ β) (symEx fun Y => QF.and (Y ∈ₖ β) (symHolds Y R X))) :=
  qiffTrans (qsym37_1 R̆ₖ β X) (q10_11_281 fun θ => qandCongrR _ (qsym31_11 R (Arg.app k θ) X))
/-- ✱37·15: `R''α ⊂ D'R` -/
theorem qsym37_15 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) : QThm S (R ʻʻₖ α ⊂ₖ symDomCls R) :=
  q10_11 fun φ => qsyl (qiffMp (qsym37_1 R α (Arg.app k φ))) (qsyl (qsyl (q10_5 _ _) (QL.t3_27 _ _))
    (qiffMpr (qsym33_13 R (Arg.app k φ))))
/-- ✱37·16: `R̆''α ⊂ ᗡ'R` -/
theorem qsym37_16 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) :
    QThm S (R̆ₖ ʻʻₖ α ⊂ₖ symCdomCls R) :=
  q10_11 fun φ => qsyl (qiffMp (qsym37_105 R α (Arg.app l φ))) (qsyl (qsyl (q10_5 _ _) (QL.t3_27 _ _))
    (qiffMpr (qsym33_131 R (Arg.app l φ))))
/-- ✱37·171: `R̆''α ⊂ β . ≡ : X ∈ α . XRY . ⊃_{X,Y} . Y ∈ β` -/
theorem qsym37_171 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (iff (R̆ₖ ʻʻₖ α ⊂ₖ β) (symAll fun X => symAll fun Y => imp (QF.and (X ∈ₖ α) (symHolds X R Y)) (Y ∈ₖ β))) :=
  qiffTrans (q10_11_271 fun φ => qiffTrans (QThm.mp (qsym37_105 R α (Arg.app l φ)) (QL.t4_84 _ _ _))
    (qiffSymm (q10_23 _ _))) (q11_2 _)
/-- ✱37·21: `R''(α ∩ β) ⊂ R''α ∩ R''β` -/
theorem qsym37_21 [Reducibility S] (R : Sym V (.rel k l)) (α β : Sym V (.cls l)) :
    QThm S (R ʻʻₖ (α ∩ₖ β) ⊂ₖ R ʻʻₖ α ∩ₖ R ʻʻₖ β) :=
  q10_11 fun φ =>
    qsyl (qiffMp (qiffTrans (qsym37_1 R (α ∩ₖ β) (Arg.app k φ))
        (q10_11_281 fun θ => qandCongrL _ (qsym22_33 α β (Arg.app l θ)))))
      (qsyl (qsyl (q10_11_28 fun _ => qcomp (QThm.mp (QL.t3_26 _ _) (QL.t3_45 _ _ _))
          (QThm.mp (QL.t3_27 _ _) (QL.t3_45 _ _ _))) (q10_5 _ _))
        (qiffMpr (qiffTrans (qsym22_33 _ _ (Arg.app k φ))
          (qandIffCongr (qsym37_1 R α (Arg.app k φ)) (qsym37_1 R β (Arg.app k φ))))))
/-- ✱37·22: `R''(α ∪ β) = R''α ∪ R''β` -/
theorem qsym37_22 [Reducibility S] (R : Sym V (.rel k l)) (α β : Sym V (.cls l)) :
    QThm S (R ʻʻₖ (α ∪ₖ β) =ₖ R ʻʻₖ α ∪ₖ R ʻʻₖ β) :=
  qsymEqI (qsymGivenImg R _) (qgivenUnion _ _) fun φ =>
    qiffTrans (qiffTrans (qsym37_1 R (α ∪ₖ β) (Arg.app k φ))
        (q10_11_281 fun θ => qiffTrans (qandCongrL _ (qsym22_34 α β (Arg.app l θ))) (qandOrL _ _ _)))
      (qiffTrans (qiffSymm (q10_42 _ _)) (qiffSymm (qiffTrans (qsym22_34 _ _ (Arg.app k φ))
        (qorIffCongr (qsym37_1 R α (Arg.app k φ)) (qsym37_1 R β (Arg.app k φ))))))
/-- ✱37·29, first part: `R''Λ = Λ` -/
theorem qsym37_29 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R ʻʻₖ Λₖ =ₖ Λₖ) :=
  QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp (q10_11 fun θ => qsym24_105 (Arg.app l θ)) (qiffMpr (q10_252 _)))
      (QThm.mp (qsyl (qiffMp (qsym37_1 R Λₖ (Arg.app k φ))) (qsyl (q10_5 _ _) (QL.t3_26 _ _))) (QL.t2_16 _ _)))
    (qiffMp (qsym24_15 (qsymGivenImg R Λₖ)))
/-- ✱37·62: `E!R'Y . Y ∈ α . ⊃ . R'Y ∈ R''α`, at a Y that a predicative function gives. -/
theorem qsym37_62 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) (θ : V l.ty) :
    QThm S (imp (QF.and (symE (R ʻₖ Arg.app l θ)) (Arg.app l θ ∈ₖ α))
      (symDesc (R ʻₖ Arg.app l θ) fun X => X ∈ₖ R ʻʻₖ α)) :=
  Kind.s37_62 (Arg.isKind k) (Arg.isCls k) (Arg.isRel k l) R α θ
/-- ✱37·45 with (Y) . E!R'Y asserted: `∃!R''β . ≡ . ∃!β`. ✱37·73 is this at R⃗ and at R⃖. -/
theorem qsym37_45 [Reducibility S] {R : Sym V (.rel k l)} (h : ∀ θ, QThm S (symE (R ʻₖ Arg.app l θ)))
    (β : Sym V (.cls l)) : QThm S (iff (∃!ₖ R ʻʻₖ β) (∃!ₖ β)) :=
  QThm.mp (q10_11 h) (Kind.s37_45 (Arg.isKind k) (Arg.isCls k) (Arg.isRel k l) R β)

end PM

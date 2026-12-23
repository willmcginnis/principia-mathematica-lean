import PM.Star52
/-!
  What ✱53 and ✱54 use of the earlier chapters for things of any kind, beside what PM/KindUnits.lean and the files it
  imports have.

  What was missing. The Dem.s and hints of the two chapters, or our proofs, need besides, for classes of any kind,
  ✱22·56, ·59, ·9 (`qsumDiff`) and ✱24·21, ·24, ·43, ·48, the second half of ·494 (`qsumPart`), ·56, ·6; for relations
  ✱25·24, ·54 and ✱33·4, ·41; and that ∪, ∩, −, ⊍ and ∩̇ of identical terms are identical (✱22·481, ·551, ·83,
  ✱23·481, ·551). They are here, once for the kinds that `Arg` lists (PM/Star38.lean), with ✱51·232, ·234 and ·235 for
  the class ŷ(y = x) ∪ ẑ(z = y), which ι'x ∪ ι'y is.

  Descriptions. In ✱53 many a proposition has two to four descriptions, and one description inside another (ι'R'x). So
  there are steps that put the known things for two descriptions at once (`KIs.at2`), that do so under a hypothesis H
  which implies what is asked of the argument (`KRel.atUnder`, `qiotaUnionUnder`), and that go on from E!(ιX)(ΦX) with
  the X of which it speaks (`qEOut`, `KRel.viaUnder`).

  Names are as in PM/KindUnits.lean: `qsym24_6` is the analogue of ✱24·6, `…Under` a step under H. These lemmas
  include forms of earlier propositions for things of any kind. The numbers of PM stay with the theorems of the
  chapters.
-/
namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## Steps under a hypothesis H -/
section Under
variable {H : QF V}
/-- What holds at every φ! and θ! holds, under H, at an X and a Y that predicative functions give if H does, for a G
    extensional in each argument. -/
theorem qliftUnder {G : Sym V k → Sym V l → QF V} (h1 : ∀ Y, Kind.Ext S (Arg.el k) fun X => G X Y)
    (h2 : ∀ X, Kind.Ext S (Arg.el l) (G X)) (h : ∀ φ θ, QThm S (G (Arg.app k φ) (Arg.app l θ))) {X : Sym V k}
    {Y : Sym V l} (hX : QThm S (imp H (symGiven X))) (hY : QThm S (imp H (symGiven Y))) : QThm S (imp H (G X Y)) :=
  qimpMpH hY (qsyl hX (qgivenImp (G := fun X => imp (symGiven Y) (G X Y)) (Kind.ext_imp (Kind.ext_const _) (h1 Y))
    (fun φ => qgivenImp (h2 _) (h φ) Y) X))
/-- If A and B each imply r, and r implies that A ≡ B under H, then A ≡ B under H. -/
theorem qiffOfBothH {A B r : QF V} (h1 : QThm S (imp A r)) (h2 : QThm S (imp B r))
    (h : QThm S (imp r (imp H (iff A B)))) : QThm S (imp H (iff A B)) :=
  QThm.mp (qiffOfBoth (r := r) (qsyl (QL.t3_27 H A) h1) (qsyl (QL.t3_27 H B) h2) (qsyl h (qiffMp (QL.t5_32 _ _ _))))
    (qiffMpr (QL.t5_32 _ _ _))
/-- From E!(ιX)(ΦX) and A to C, if what E!(ιX)(ΦX) says of X implies C under A (✱10·23). -/
theorem qEOut {A C : QF V} {Φ : Sym V k → QF V} (hA : QThm S (imp A (symE Φ)))
    (h : ∀ θ, QThm S (imp (QF.and A (symAll fun X => iff (Φ X) (X =ₖ Arg.app k θ))) C)) : QThm S (imp A C) :=
  qsyl (qcomp (QL.t2_08 _) hA) (qexR h)
/-- G(ιX)(ΦX) . ≡ . G(ιX)(Φ'X), under H, from ΦX . ≡ . Φ'X under H (✱14·272). -/
theorem qdescCongrUnder {Φ Φ' : Sym V k → QF V} (G : Sym V k → QF V)
    (h : ∀ χ, QThm S (imp H (iff (Φ (Arg.app k χ)) (Φ' (Arg.app k χ))))) :
    QThm S (imp H (iff (symDesc Φ G) (symDesc Φ' G))) :=
  Kind.qimpEx fun _ => Kind.qimpAndIffCongr
    (Kind.qimpAll fun χ => qimpIffIffCongr (h χ) (qput (QL.t4_2 _))) (qput (QL.t4_2 _))
/-- G{(ιX)(ΦX), (ιY)(ΨY)} . ≡ . G(X, Y), if X is the term of the first description and Y that of the second, for a G
    extensional in each argument; the description written first has the larger scope. -/
theorem KIs.at2 [Reducibility S] {Φ : Sym V k → QF V} {Ψ : Sym V l → QF V} {X : Sym V k} {Y : Sym V l} (h : KIs S Φ X)
    (h' : KIs S Ψ Y) {G : Sym V k → Sym V l → QF V} (h1 : ∀ Y, Kind.Ext S (Arg.el k) fun X => G X Y)
    (h2 : ∀ X, Kind.Ext S (Arg.el l) (G X)) : QThm S (iff (symDesc Φ fun X => symDesc Ψ (G X)) (G X Y)) :=
  qiffTrans (h.at (Kind.ext_desc _ fun θ => h1 (Arg.app l θ))) (h'.at (h2 X))
/-- G(R'Y) . ≡ . G(FY) under H, if H implies that a predicative function gives Y, for an extensional G. -/
theorem KRel.atUnder [Reducibility S] {R : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S R F) {Y : Sym V l}
    (hY : QThm S (imp H (symGiven Y))) {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) :
    QThm S (imp H (iff (symDesc (R ʻₖ Y) G) (G (F Y)))) :=
  qsyl hY (qgivenImp (G := fun Y => iff (symDesc (R ʻₖ Y) G) (G (F Y)))
    (Kind.ext_iff (qextDescCond (fun X Y => symHolds X R Y) (fun X => qextHoldsR R X) G) (h.1.ext hG))
    (fun φ => (h.is ((Arg.isKind l).red_p φ)).at hG) Y)
/-- G(R'Y) . ⊃ . G(FY), for any Y and an extensional G. -/
theorem KRel.imp [Reducibility S] {R : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S R F) (Y : Sym V l)
    {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) : QThm S (QF.imp (symDesc (R ʻₖ Y) G) (G (F Y))) :=
  qimpOfUnder (qsyl (Kind.descE _) (qfnGiven R Y)) (h.atUnder (QL.t2_08 _) hG)
/-- For an extensional G, (Y) : ΦY . ≡ . Y = θ! implies that G(R'(ιY)(ΦY)) . ≡ . G(Fθ!), the inner description being as
    in ✱30·02. -/
theorem KRel.viaUnder [Reducibility S] {R : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KRel S R F)
    (Φ : Sym V l → QF V) (θ : V l.ty) {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) :
    QThm S (QF.imp (symAll fun Y => iff (Φ Y) (Y =ₖ Arg.app l θ))
      (iff (symDesc (symFnVia R (fun Y => Y) Φ) G) (G (F (Arg.app l θ))))) :=
  qdescPutUnder hG (qput (h.1.1 _)) fun χ => qimpIffTransR
    ((Arg.isKind l).descUnder (Φ := Φ) (qextHoldsR R (Arg.app m χ)) θ) (h.val _ ((Arg.isKind l).red_p θ))
/-- For a γ that a predicative function gives: (ιβ)(Φβ) = γ under H, if H implies that (ιβ)(Φβ) exists and that x ∈
    (ιβ)(Φβ) . ≡ . x ∈ γ for every x. -/
theorem qdescEqMem [Reducibility S] {Φ : Sym V (.cls k) → QF V} {γ : Sym V (.cls k)} (hγ : QThm S (symGiven γ))
    (hE : QThm S (imp H (symE Φ)))
    (h : ∀ φ, QThm S (imp H (iff (symDesc Φ fun β => Arg.app k φ ∈ₖ β) (Arg.app k φ ∈ₖ γ)))) :
    QThm S (imp H (symDesc Φ fun β => β =ₖ γ)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qEOut hE fun θ => qmprIff (qsymEqH (hC.red_p θ) hγ fun φ => qimpIffTrans
      (qimpIffSymm (qsyl (QL.t3_27 _ _) (hC.descUnder (Φ := Φ) (qextMemCls (Arg.app k φ)) θ)))
      (qsyl (QL.t3_26 _ _) (h φ))) (qsyl (QL.t3_27 _ _) (hC.descUnder (Φ := Φ) (Kind.ext_eqL hC γ) θ))
/-- For a T that a predicative function gives: (ιP)(ΦP) = T under H, if H implies that (ιP)(ΦP) exists and that
    x{(ιP)(ΦP)}y . ≡ . xTy for every x and y. -/
theorem qdescEqHolds [Reducibility S] {Φ : Sym V (.rel k l) → QF V} {T : Sym V (.rel k l)} (hT : QThm S (symGiven T))
    (hE : QThm S (imp H (symE Φ))) (h : ∀ φ θ, QThm S (imp H
      (iff (symDesc Φ fun P => symHolds (Arg.app k φ) P (Arg.app l θ)) (symHolds (Arg.app k φ) T (Arg.app l θ))))) :
    QThm S (imp H (symDesc Φ fun P => P =ₖ T)) :=
  have hR := Arg.isKind (S := S) (.rel k l)
  qEOut hE fun ρ => qmprIff (qsymEqRH (hR.red_p ρ) hT fun φ θ => qimpIffTrans
      (qimpIffSymm (qsyl (QL.t3_27 _ _) (hR.descUnder (Φ := Φ) (qextHoldsAny (Arg.app k φ) (Arg.app l θ)) ρ)))
      (qsyl (QL.t3_26 _ _) (h φ θ))) (qsyl (QL.t3_27 _ _) (hR.descUnder (Φ := Φ) (Kind.ext_eqL hR T) ρ))
/-- G(ιX)(ΦX) . ≡ . G'(ιX)(ΦX), under H, from GX . ≡ . G'X under H. -/
theorem qdescIffUnder {G G' : Sym V k → QF V} (Φ : Sym V k → QF V)
    (h : ∀ θ, QThm S (imp H (iff (G (Arg.app k θ)) (G' (Arg.app k θ))))) :
    QThm S (imp H (iff (symDesc Φ G) (symDesc Φ G'))) :=
  Kind.qimpEx fun θ => Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (h θ)
/-- X = Y and Y = Z give X = Z, all under H. -/
theorem qeqTransUnder [Reducibility S] {X Y Z : Sym V k} (h1 : QThm S (imp H (X =ₖ Y))) (h2 : QThm S (imp H (Y =ₖ Z))) :
    QThm S (imp H (X =ₖ Z)) := qsyl (qcomp h1 h2) ((Arg.isKind k).trans X Y Z)
end Under

/-! ## ✱22, ✱24: classes -/

/-- α = α' gives α ∪ β = α' ∪ β (✱22·551), -/
theorem qmapUnionL [Reducibility S] (β : Sym V (.cls k)) : KMap S fun α : Sym V (.cls k) => α ∪ₖ β := fun α α' =>
  qsymEqH (qgivenUnion _ _) (qgivenUnion _ _) fun φ => qimpIffTransL (qsym22_34 α β _) (qimpIffTransR
    (qorUnder (qextMemCls (Arg.app k φ) α α') (qput (QL.t4_2 _))) (qiffSymm (qsym22_34 α' β _)))
/-- β = β' gives α ∪ β = α ∪ β', -/
theorem qmapUnionR [Reducibility S] (α : Sym V (.cls k)) : KMap S fun β : Sym V (.cls k) => α ∪ₖ β := fun β β' =>
  qsymEqH (qgivenUnion _ _) (qgivenUnion _ _) fun φ => qimpIffTransL (qsym22_34 α β _) (qimpIffTransR
    (qorUnder (qput (QL.t4_2 _)) (qextMemCls (Arg.app k φ) β β')) (qiffSymm (qsym22_34 α β' _)))
/-- α ∩ β = α ∩ β' -/
theorem qmapInterR [Reducibility S] (α : Sym V (.cls k)) : KMap S fun β : Sym V (.cls k) => α ∩ₖ β := fun β β' =>
  qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun φ => qimpIffTransL (qsym22_33 α β _) (qimpIffTransR
    (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qextMemCls (Arg.app k φ) β β')) (qiffSymm (qsym22_33 α β' _)))
/-- and α − β = α − β'. -/
theorem qmapDiffR [Reducibility S] (α : Sym V (.cls k)) : KMap S fun β : Sym V (.cls k) => α −ₖ β := fun β β' =>
  qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun φ => qimpIffTransL (qsym22_32 α β _) (qimpIffTransR
    (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qnegUnder (qextMemCls (Arg.app k φ) β β'))) (qiffSymm (qsym22_32 α β' _)))
/-- α = α' gives −α = −α' (✱22·83). -/
theorem qmapCompl [Reducibility S] : KMap S fun α : Sym V (.cls k) => −ₖα := fun α α' =>
  qsymEqH (Arg.given_of_ext (qextCompl α)) (Arg.given_of_ext (qextCompl α')) fun φ =>
    have g := (Arg.isKind (S := S) k).red_p φ
    qimpIffTransL (qsym22_35 α g) (qimpIffTransR (qnegUnder (qextMemCls (Arg.app k φ) α α'))
        (qiffSymm (qsym22_35 α' g)))
/-- ✱22·56: `α ∪ α = α`, for an α that a predicative function gives. -/
theorem qsym22_56 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (α ∪ₖ α =ₖ α) :=
  qsymEqI (qgivenUnion _ _) hα fun _ => qiffTrans (qsym22_34 α α _) (qiffSymm (QL.t4_25 _))
/-- ✱22·59: `α ⊂ γ . β ⊂ γ . ≡ . α ∪ β ⊂ γ` -/
theorem qsym22_59 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (iff (QF.and (α ⊂ₖ γ) (β ⊂ₖ γ)) (α ∪ₖ β ⊂ₖ γ)) :=
  qiffTrans (qiffSymm (q10_22 _ _)) (q10_11_271 fun _ =>
    qiffTrans (QL.t4_77 _ _ _) (qiffSymm (QThm.mp (qsym22_34 α β _) (QL.t4_84 _ _ _))))
/-- ✱24·21: `α ∩ −α = Λ` -/
theorem qsym24_21 [Reducibility S] (α : Sym V (.cls k)) : QThm S (α ∩ₖ −ₖα =ₖ Λₖ) :=
  QThm.mp (q10_11 fun φ => qsyl (QL.t2_12 _) (qiffMpr (qiffNeg (qsym22_35 α ((Arg.isKind k).red_p φ)))))
    (qiffMpr (qsym24_39 α (−ₖα)))
/-- ✱24·24: `α ∪ Λ = α`, for an α that a predicative function gives. -/
theorem qsym24_24 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (α ∪ₖ Λₖ =ₖ α) :=
  qsymEqI (qgivenUnion _ _) hα fun φ => qiffTrans (qsym22_34 α Λₖ _)
    (qiffTrans (QL.t4_31 _ _) (qiffSymm (QThm.mp (qsym24_105 (Arg.app k φ)) (QL.t4_74 _ _))))
/-- ✱24·43: `α − β ⊂ γ . ≡ . α ⊂ β ∪ γ` -/
theorem qsym24_43 [Reducibility S] (α β γ : Sym V (.cls k)) : QThm S (iff (α −ₖ β ⊂ₖ γ) (α ⊂ₖ β ∪ₖ γ)) :=
  q10_11_271 fun _ => qiffTrans (QThm.mp (qsym22_32 α β _) (QL.t4_84 _ _ _)) (qiffTrans (QL.t5_6 _ _ _)
    (qiffSymm (QThm.mp (qsym22_34 β γ _) (QL.t4_85 _ _ _))))
/-- ✱24·6, `α ⊂ β . ⊃ : α ≠ β . ≡ . ∃!(β − α)`, under H: the equivalence, if H implies α ⊂ β and that predicative
    functions give α and β. -/
theorem qsym24_6 [Reducibility S] {H : QF V} {α β : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α)))
    (hβ : QThm S (imp H (symGiven β))) (h : QThm S (imp H (α ⊂ₖ β))) :
    QThm S (imp H (iff (α ≠ₖ β) (∃!ₖ β −ₖ α))) :=
  qimpIffTransR (qnegUnder (qimpIffSymm (qimpIffTrans (qimpIffTransR (qsyl h (QL.t4_73 _ _)) (QL.t4_3 _ _))
    (qsym22_41 hα hβ)))) (qsym24_55 β α)
/-- ✱24·56: `∃!(α ∪ β) . ≡ : ∃!α . ∨ . ∃!β` -/
theorem qsym24_56 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (∃!ₖ α ∪ₖ β) (.or (∃!ₖ α) (∃!ₖ β))) :=
  qiffTrans (q10_11_281 fun _ => qsym22_34 α β _) (qiffSymm (q10_42 _ _))
/-- ✱22·9: `(α ∪ β) − β = α − β`, by ✱5·61 as there. PM's Dem. of ✱53·614 makes this step from ✱22·68 and ✱24·21. -/
theorem qsumDiff [Reducibility S] (α β : Sym V (.cls k)) : QThm S ((α ∪ₖ β) −ₖ β =ₖ α −ₖ β) :=
  qsymEqI (qgivenInter _ _) (qgivenInter _ _) fun _ => qiffTrans (qsym22_32 _ β _) (qiffTrans
    (qiffTrans (qandCongrL _ (qsym22_34 α β _)) (QL.t5_61 _ _)) (qiffSymm (qsym22_32 α β _)))
/-- The propositional part of `qsumPart`: `q ⊃ r . ⊃ : p ∨ q . ∼r . ⊃ . p` -/
theorem qpartOut (p q r : QF V) : QThm S (imp (imp q r) (imp (QF.and (.or p q) (.neg r)) p)) :=
  QThm.mp (qsyl (qcomp (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QThm.perm _ _)))
      (qsyl (qandMono (QL.t2_16 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_22 _ _) (QL.t3_35 _ _))))
    (qsyl (qandMono (QL.t2_53 _ _) (QL.t2_08 _)) (qsyl (QL.t3_22 _ _) (QL.t3_35 _ _)))) (QL.t3_3 _ _ _)
/-- and `p ⊃ ∼r . ⊃ : p . ⊃ . p ∨ q . ∼r`. -/
theorem qpartIn (p q r : QF V) : QThm S (imp (imp p (.neg r)) (imp p (QF.and (.or p q) (.neg r)))) :=
  QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _)) (qsyl (QL.t3_22 _ _) (QL.t3_35 _ _))) (QL.t3_3 _ _ _)
/-- The second half of ✱24·494, `ξ ⊂ α . η ⊂ β . α ∩ β = Λ . ⊃ . (ξ ∪ η) − β = ξ`, under H: the identity, if H implies
    the hypothesis and that a predicative function gives ξ. -/
theorem qsumPart [Reducibility S] {H : QF V} {α β ξ η : Sym V (.cls k)} (gξ : QThm S (imp H (symGiven ξ)))
    (h1 : QThm S (imp H (ξ ⊂ₖ α))) (h2 : QThm S (imp H (η ⊂ₖ β))) (h3 : QThm S (imp H (α ∩ₖ β =ₖ Λₖ))) :
    QThm S (imp H ((ξ ∪ₖ η) −ₖ β =ₖ ξ)) :=
  qclsEqUnder (qput (qgivenInter _ _)) gξ fun φ =>
    let x := Arg.app (V := V) k φ
    have a1 : QThm S (imp H (imp (x ∈ₖ ξ) (x ∼∈ₖ β))) := qimpImpTrans
      (qsyl h1 (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ ξ) (Arg.app k φ ∈ₖ α)) φ))
      (qsyl (qsyl h3 (qiffMp (qsym24_39 α β))) (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ α) (Arg.app k φ ∼∈ₖ β)) φ))
    have a2 : QThm S (imp H (imp (x ∈ₖ η) (x ∈ₖ β))) :=
      qsyl h2 (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ η) (Arg.app k φ ∈ₖ β)) φ)
    qimpIffTransL (qiffTrans (qsym22_32 _ β x) (qandCongrL _ (qsym22_34 ξ η x))) (qiffUnder
      (qsyl a2 (qpartOut _ _ _))
      (qsyl a1 (qpartIn _ _ _)))
/-- ✱24·48, `ξ ⊂ α . ξ' ⊂ α . η ⊂ β . η' ⊂ β . α ∩ β = Λ . ⊃ : ξ ∪ η = ξ' ∪ η' . ≡ . ξ = ξ' . η = η'`, under H: the
    equivalence, if H implies the hypothesis and that predicative functions give ξ, ξ', η and η'. -/
theorem qsym24_48 [Reducibility S] {H : QF V} {α β ξ ξ' η η' : Sym V (.cls k)} (gξ : QThm S (imp H (symGiven ξ)))
    (gξ' : QThm S (imp H (symGiven ξ'))) (gη : QThm S (imp H (symGiven η))) (gη' : QThm S (imp H (symGiven η')))
    (h1 : QThm S (imp H (ξ ⊂ₖ α))) (h1' : QThm S (imp H (ξ' ⊂ₖ α))) (h2 : QThm S (imp H (η ⊂ₖ β)))
    (h2' : QThm S (imp H (η' ⊂ₖ β))) (h3 : QThm S (imp H (α ∩ₖ β =ₖ Λₖ))) :
    QThm S (imp H (iff (ξ ∪ₖ η =ₖ ξ' ∪ₖ η') (QF.and (ξ =ₖ ξ') (η =ₖ η')))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  have c : ∀ {ζ ζ' : Sym V (.cls k)}, QThm S (ζ ∪ₖ ζ' =ₖ ζ' ∪ₖ ζ) := qsym22_57 _ _
  have h4 : QThm S (imp H (β ∩ₖ α =ₖ Λₖ)) := qsyl h3 (qiffMp (qnullComm α β))
  have m := QL.t3_26 (S := S) H (ξ ∪ₖ η =ₖ ξ' ∪ₖ η')
  have e := QL.t3_27 (S := S) H (ξ ∪ₖ η =ₖ ξ' ∪ₖ η')
  have p1 := qsyl m (qsumPart gξ h1 h2 h3)
  have p2 := qsyl m (qsumPart gξ' h1' h2' h3)
  have p3 := qsyl m (qsumPart gη h2 h1 h4)
  have p4 := qsyl m (qsumPart gη' h2' h1' h4)
  have e' : QThm S (imp (QF.and H (ξ ∪ₖ η =ₖ ξ' ∪ₖ η')) (η ∪ₖ ξ =ₖ η' ∪ₖ ξ')) :=
    qeqTransUnder (qput c) (qeqTransUnder e (qput c))
  have l : QThm S (imp (QF.and H (ξ ∪ₖ η =ₖ ξ' ∪ₖ η')) (QF.and (ξ =ₖ ξ') (η =ₖ η'))) := qcomp
    (qeqTransUnder (qsyl p1 (hC.symm _ _)) (qeqTransUnder (qsyl e (qmapInterL (−ₖβ) _ _)) p2))
    (qeqTransUnder (qsyl p3 (hC.symm _ _)) (qeqTransUnder (qsyl e' (qmapInterL (−ₖα) _ _)) p4))
  qiffUnder (QThm.mp l (QL.t3_3 _ _ _)) (qput (qeqTransUnder (qsyl (QL.t3_26 _ _) (qmapUnionL η _ _))
    (qsyl (QL.t3_27 _ _) (qmapUnionR ξ' _ _))))
/-- If a predicative function gives κ, then κ ∩ Cls = κ. Each class quantified over is one that a predicative function
    gives (`red_p`), and so is a Cls by ✱20·4 (`qsym20_4`). -/
theorem qinterCls [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (κ ∩ₖ 𝐂𝐥𝐬ₖ =ₖ κ) :=
  qsymEqI (qgivenInter _ _) hκ fun φ => qiffTrans (qsym22_33 κ 𝐂𝐥𝐬ₖ _) (qiffSymm (QThm.mp
    (QThm.mp ((Arg.isKind (.cls k)).red_p φ) (qiffMpr (qsym20_4 _))) (QL.t4_73 _ _)))

/-! ## ✱23, ✱25: relations -/

/-- R = R' gives R ∩̇ T = R' ∩̇ T (✱23·481), -/
theorem qmapRInterL [Reducibility S] (T : Sym V (.rel k l)) : KMap S fun R : Sym V (.rel k l) => R ∩̇ₖ T := fun R R' =>
  qsymEqRH (qgivenRInter _ _) (qgivenRInter _ _) fun φ θ => qimpIffTransL (qsym23_33 R T _ _) (qimpIffTransR
    (Kind.qimpAndIffCongr (qextHoldsAny (Arg.app k φ) (Arg.app l θ) R R') (qput (QL.t4_2 _)))
    (qiffSymm (qsym23_33 R' T _ _)))
/-- T = T' gives R ∩̇ T = R ∩̇ T', -/
theorem qmapRInterR [Reducibility S] (R : Sym V (.rel k l)) : KMap S fun T : Sym V (.rel k l) => R ∩̇ₖ T := fun T T' =>
  qsymEqRH (qgivenRInter _ _) (qgivenRInter _ _) fun φ θ => qimpIffTransL (qsym23_33 R T _ _) (qimpIffTransR
    (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qextHoldsAny (Arg.app k φ) (Arg.app l θ) T T'))
    (qiffSymm (qsym23_33 R T' _ _)))
/-- and the same for ⊍ (✱23·551). -/
theorem qmapRUnionL [Reducibility S] (T : Sym V (.rel k l)) : KMap S fun R : Sym V (.rel k l) => R ⊍ₖ T := fun R R' =>
  qsymEqRH (qgivenRUnion _ _) (qgivenRUnion _ _) fun φ θ => qimpIffTransL (qsym23_34 R T _ _) (qimpIffTransR
    (qorUnder (qextHoldsAny (Arg.app k φ) (Arg.app l θ) R R') (qput (QL.t4_2 _))) (qiffSymm (qsym23_34 R' T _ _)))
/-- R ⊍ T = R ⊍ T' -/
theorem qmapRUnionR [Reducibility S] (R : Sym V (.rel k l)) : KMap S fun T : Sym V (.rel k l) => R ⊍ₖ T := fun T T' =>
  qsymEqRH (qgivenRUnion _ _) (qgivenRUnion _ _) fun φ θ => qimpIffTransL (qsym23_34 R T _ _) (qimpIffTransR
    (qorUnder (qput (QL.t4_2 _)) (qextHoldsAny (Arg.app k φ) (Arg.app l θ) T T')) (qiffSymm (qsym23_34 R T' _ _)))
/-- ✱25·24: `R ⊍ Λ̇ = R`, for an R that a predicative function gives. -/
theorem qsym25_24 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (R ⊍ₖ Λ̇ₖ =ₖ R) :=
  qsymEqRI (qgivenRUnion _ _) hR fun φ θ => qiffTrans (qsym23_34 R Λ̇ₖ _ _) (qiffTrans (QL.t4_31 _ _) (qiffSymm
    (QThm.mp (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) (QL.t4_74 _ _))))
/-- ∃̇!R is extensional in R, -/
theorem qextRNonempty [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) fun R : Sym V (.rel k l) => ∃̇!ₖ R :=
  Kind.ext_ex fun φ => Kind.ext_ex fun θ => qextHoldsAny (Arg.app k φ) (Arg.app l θ)
/-- X ≠ Y in X, for things of any kind, -/
theorem qextNe [Reducibility S] (Y : Sym V k) : Kind.Ext S (Arg.el k) fun X : Sym V k => X ≠ₖ Y := fun X X' =>
  qsyl ((Arg.isKind k).congrL X X' Y) (qiffMp (QL.t4_11 _ _))
/-- and in Y. -/
theorem qextNeR [Reducibility S] (X : Sym V k) : Kind.Ext S (Arg.el k) fun Y : Sym V k => X ≠ₖ Y := fun Y Y' =>
  qsyl ((Arg.isKind k).congrR Y Y' X) (qiffMp (QL.t4_11 _ _))
/-- ✱25·54, `∃̇!R . ≡ . R ≠ Λ̇`, under H, if H implies that a predicative function gives R. -/
theorem qsym25_54Under [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} (hR : QThm S (imp H (symGiven R))) :
    QThm S (imp H (iff (∃̇!ₖ R) (R ≠ₖ Λ̇ₖ))) :=
  qsyl hR (qgivenImp (G := fun R => iff (∃̇!ₖ R) (R ≠ₖ Λ̇ₖ)) (Kind.ext_iff qextRNonempty (qextNe _))
    (fun ρ => qiffTrans (QL.t4_13 _) (qiffNeg (qsym25_51 ((Arg.isKind (.rel k l)).red_p ρ)))) R)
/-- ∃̇!R asserts that a predicative function gives R. -/
theorem qnonemptyRGiven [Reducibility S] (R : Sym V (.rel k l)) : QThm S (imp (∃̇!ₖ R) (symGiven R)) :=
  QThm.mp (q10_11 fun _ => QThm.mp (q10_11 fun _ => qholdsGivenM _ R _) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _))

/-! ## R⃗ and R⃖ -/

/-- R⃖ belongs to Ŷ(XRY) as a function of X. -/
theorem qrelRelata [Reducibility S] (R : Sym V (.rel k l)) : KRel S R⃖ₖ (symRelCls R) := (qkfunRelata R).toRel
/-- ✱33·41 for the classes: `Y ∈ ᗡ'R . ≡ . ∃!R⃗'Y`, for any Y; -/
theorem qsym33_41 [Reducibility S] (R : Sym V (.rel k l)) (Y : Sym V l) :
    QThm S (iff (Y ∈ₖ symCdomCls R) (∃!ₖ symRefCls R Y)) :=
  qiffTrans (qsym33_131 R Y) (q10_11_281 fun _ => qiffSymm (qmemReferents R _ Y))
/-- and ✱33·4: `X ∈ D'R . ≡ . ∃!R⃖'X`. -/
theorem qsym33_4 [Reducibility S] (R : Sym V (.rel k l)) (X : Sym V k) :
    QThm S (iff (X ∈ₖ symDomCls R) (∃!ₖ symRelCls R X)) :=
  qiffTrans (qsym33_13 R X) (q10_11_281 fun _ => qiffSymm (qmemRelata R X _))

/-! ## The couple ι'x ∪ ι'y -/

section Couples
variable {H : QF V} {x y : Sym V k}
/-- G(ι'x ∪ ι'y) . ≡ . G{ŷ(y = x) ∪ ẑ(z = y)} under H, if H implies that predicative functions give x and y, for an
    extensional G. -/
theorem qiotaUnionUnder [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G) :
    QThm S (imp H (iff (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => G (β ∪ₖ γ))
      (G (symUnit x ∪ₖ symUnit y)))) :=
  qiota2Under hx hy (G := fun β γ => G (β ∪ₖ γ)) (fun γ => (qmapUnionL γ).ext hG) fun β => (qmapUnionR β).ext hG
/-- The same with x and y given outright. -/
theorem qiotaUnion [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => G (β ∪ₖ γ)) (G (symUnit x ∪ₖ symUnit y))) :=
  QThm.mp hx (qiotaUnionUnder (QL.t2_08 _) (qput hy) hG)
/-- z ∈ ŷ(y = x) ∪ ẑ(z = y) . ≡ : z = x . ∨ . z = y (✱51·232 for the classes). -/
theorem qmemCouple [Reducibility S] (z x y : Sym V k) :
    QThm S (iff (z ∈ₖ symUnit x ∪ₖ symUnit y) (.or (z =ₖ x) (z =ₖ y))) :=
  qiffTrans (qsym22_34 _ _ z) (qorIffCongr (qmemUnit z x) (qmemUnit z y))
/-- ✱51·234 for the classes: z ∈ ι'x ∪ ι'y . ⊃_z . ψz : ≡ . ψx . ψy, under H, for an extensional ψ, if H implies that
    predicative functions give x and y. -/
theorem qcoupleAll [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ)
    (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symAll fun z => imp (z ∈ₖ symUnit x ∪ₖ symUnit y) (ψ z)) (QF.and (ψ x) (ψ y)))) :=
  qimpIffTransL (qiffTrans (q10_11_271 fun _ => qiffTrans (QThm.mp (qmemCouple _ x y) (QL.t4_84 _ _ _))
      (qiffSymm (QL.t4_77 _ _ _))) (q10_22 _ _))
    (Kind.qimpAndIffCongr (qsym13_191Under hψ hx) (qsym13_191Under hψ hy))
/-- ✱51·235 for the classes: (∃z) . z ∈ ι'x ∪ ι'y . ψz . ≡ : ψx . ∨ . ψy, likewise. -/
theorem qcoupleEx [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ)
    (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symEx fun z => QF.and (z ∈ₖ symUnit x ∪ₖ symUnit y) (ψ z)) (.or (ψ x) (ψ y)))) :=
  qimpIffTransL (qiffTrans (q10_11_281 fun _ => qiffTrans (qandCongrL _ (qmemCouple _ x y)) (qandOrL _ _ _))
      (qiffSymm (q10_42 _ _)))
    (qorUnder (qsym13_195Under hψ hx) (qsym13_195Under hψ hy))
/-- ŷ(y = x) ∈ 1 under H, if H implies that a predicative function gives x (✱52·22). -/
theorem qunitOneUnder [Reducibility S] (hx : QThm S (imp H (symGiven x))) : QThm S (imp H (symUnit x ∈ₖ 𝟏ₖ)) :=
  qsyl hx (qgivenImp (G := fun x => symUnit x ∈ₖ 𝟏ₖ) (qkfunUnit.ext (qextMem 𝟏ₖ))
    (fun φ => qunitOne ((Arg.isKind k).red_p φ)) x)
end Couples
end PM

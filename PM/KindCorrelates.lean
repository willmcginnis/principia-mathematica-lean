import PM.Star73
import PM.KindLimits
/-!
  Correlators of classes of relations, and sums of classes, for ✱74·6 to ✱74·843 (PM/Star74.lean): what the proofs
  there use beside the propositions of ✱70 to ✱73 and PM/KindLimits.lean.

  From Cls → 1 to 1 → Cls by the converse; when (β ∪ γ) ↿ R and (s'κ) ↿ R are one-many; ✱74·701 for the class that ᗡ'Q
  is; what s'D''λ ⊂ α says of each member of λ; the correlator A ↾ λ, from ✱73·28; a class of classes that comes back
  from its images; and when S ↾ β is many-one. No sign of the system, no rule and no primitive is added.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m n : Arg}

section Turn
variable (R : Sym V (.rel k l))
/-- `α ↿ R ∈ Cls → 1 . ≡ . R̆ ↾ α ∈ 1 → Cls`, for any R and α. -/
theorem qmanyTurnDom [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ↿ₖ R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qiffTrans (q71_211 (qgivenLimDom α R)) (QThm.mp (qsym35_51 α R) (qextMem _ _ _))
/-- `R ↾ β ∈ Cls → 1 . ≡ . β ↿ R̆ ∈ 1 → Cls`, for any R and β. -/
theorem qmanyTurnCdom [Reducibility S] (β : Sym V (.cls l)) :
    QThm S (iff (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (β ↿ₖ R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qiffTrans (q71_211 (qgivenLimCdom R β)) (QThm.mp (qsym35_52 R β) (qextMem _ _ _))
/-- `R̆̆''(β − γ) ∩ R̆̆''γ = Λ . ≡ . R''(β − γ) ∩ R''γ = Λ`, for any R, β and γ. -/
theorem qapartTurn [Reducibility S] (β γ : Sym V (.cls l)) :
    QThm S (iff (R̆ₖ̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ̆ₖ ʻʻₖ γ =ₖ Λₖ) (R ʻʻₖ (β −ₖ γ) ∩ₖ R ʻʻₖ γ =ₖ Λₖ)) :=
  qiffTrans (QThm.mp (qimgConvTwice R (β −ₖ γ)) ((qmapInterL _).ext (Kind.ext_eqL (Arg.isKind _) _) _ _))
    (QThm.mp (qimgConvTwice R γ) ((qmapInterR _).ext (Kind.ext_eqL (Arg.isKind _) _) _ _))
end Turn

section Apart
variable {H : QF V} (R : Sym V (.rel k l))
/-- `x ∈ β . xRz . y ∈ γ . yRz . ⊃ . x = y` under H, if H implies γ ↿ R ∈ 1 → Cls and R̆''(β − γ) ∩ R̆''γ = Λ, for any
    R, β and γ and for the values x, y and z of variables. -/
theorem qmixedOne [Reducibility S] (β γ : Sym V (.cls k)) (u : QThm S (imp H (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (d : QThm S (imp H (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ))) (φ θ : V k.ty) (χ : V l.ty) :
    QThm S (imp H (imp (QF.and (QF.and (Arg.app k φ ∈ₖ β) (symHolds (Arg.app k φ) R (Arg.app l χ)))
      (QF.and (Arg.app k θ ∈ₖ γ) (symHolds (Arg.app k θ) R (Arg.app l χ)))) (Arg.app k φ =ₖ Arg.app k θ))) :=
  QThm.mp (
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) k θ
    let z := Arg.app (V := V) l χ
    let K := QF.and H (QF.and (QF.and (x ∈ₖ β) (symHolds x R z)) (QF.and (y ∈ₖ γ) (symHolds y R z)))
    have h : QThm S (imp K H) := QL.t3_26 _ _
    have ix : QThm S (imp K (x ∈ₖ β)) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    have xz : QThm S (imp K (symHolds x R z)) := qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    have iy : QThm S (imp K (QF.and (y ∈ₖ γ) (symHolds y R z))) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have yes : QThm S (imp K (imp (x ∈ₖ γ) (x =ₖ y))) := QThm.mp (qimpMpH (qcomp
      (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) xz)) (qiffMpr (qsym35_1 γ R x z)))
      (qsyl (qsyl (QL.t3_26 _ _) iy) (qiffMpr (qsym35_1 γ R y z))))
      (qsyl (qsyl (QL.t3_26 _ _) h) (qsyl (qoneGives u) (quniqAny (γ ↿ₖ R) x y z)))) (QL.t3_3 _ _ _)
    have no : QThm S (imp K (imp (.neg (x ∈ₖ γ)) (x =ₖ y))) := QThm.mp (
      have a := qsyl (qcomp (qsyl (qcomp (qsyl (QL.t3_26 _ _) ix) (QL.t3_27 K (.neg (x ∈ₖ γ))))
        (qiffMpr (qsym22_32 β γ x))) (qsyl (QL.t3_26 _ _) xz)) (qsyl (q10_24 (fun φ =>
          QF.and (Arg.app k φ ∈ₖ β −ₖ γ) (symHolds (Arg.app k φ) R z)) φ) (qiffMpr (qsym37_105 R (β −ₖ γ) z)))
      have b := qsyl (qsyl (QL.t3_26 K (.neg (x ∈ₖ γ))) iy) (qsyl (q10_24 (fun θ =>
          QF.and (Arg.app k θ ∈ₖ γ) (symHolds (Arg.app k θ) R z)) θ) (qiffMpr (qsym37_105 R γ z)))
      have c := qimpMpH a (qsyl (qsyl (QL.t3_26 K (.neg (x ∈ₖ γ))) h) (qsyl (qsyl d (qiffMp (qsym24_39 _ _)))
        (q10_1 _ χ)))
      qimpMpH c (qsyl b (QL.t2_24 _ _))) (QL.t3_3 _ _ _)
    qimpMpH yes (qsyl no (QL.t2_6 _ _))) (QL.t3_3 _ _ _)
/-- Under H, `R̆''(β − γ) ∩ R̆''γ = Λ`, if H implies δ ↿ R ∈ 1 → Cls, β ⊂ δ and γ ⊂ δ, for any R, β, γ and δ. -/
theorem qapartOf [Reducibility S] {β γ δ : Sym V (.cls k)} (u : QThm S (imp H (δ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (s : QThm S (imp H (β ⊂ₖ δ))) (t : QThm S (imp H (γ ⊂ₖ δ))) :
    QThm S (imp H (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)) :=
  qsyl (q10_11_21 fun χ => QThm.mp (
    let z := Arg.app (V := V) l χ
    qsyl (qandR (qiffMp (qsym37_105 R (β −ₖ γ) z))) (qexR fun φ =>
      let x := Arg.app (V := V) k φ
      let K := QF.and H (QF.and (x ∈ₖ β −ₖ γ) (symHolds x R z))
      have dx : QThm S (imp K (QF.and (x ∈ₖ β) (x ∼∈ₖ γ))) :=
        qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qsym22_32 β γ x))
      have ix : QThm S (imp K (x ∈ₖ δ)) :=
        qsyl (qcomp (qsyl dx (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) s)) (qsym22_46 β δ x)
      have xz : QThm S (imp K (symHolds x R z)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
      have back : QThm S (imp K (imp (z ∈ₖ R̆ₖ ʻʻₖ γ) (x ∈ₖ γ))) := QThm.mp (qsyl (qandR (qiffMp (qsym37_105 R γ z)))
        (qexR fun θ =>
          let y := Arg.app (V := V) k θ
          have iy : QThm S (imp (QF.and K (QF.and (y ∈ₖ γ) (symHolds y R z))) (y ∈ₖ γ)) :=
            qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
          have yd := qsyl (qcomp iy (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) t))) (qsym22_46 γ δ y)
          have e := qimpMpH (qcomp
            (qsyl (qcomp (qsyl (QL.t3_26 _ _) ix) (qsyl (QL.t3_26 _ _) xz)) (qiffMpr (qsym35_1 δ R x z)))
            (qsyl (qcomp yd (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qiffMpr (qsym35_1 δ R y z))))
            (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (qoneGives u) (quniqAny (δ ↿ₖ R) x y z)))
          qmprIff iy (qsyl e (qextMem γ x y)))) (QL.t3_3 _ _ _)
      qimpMpH (qsyl dx (QL.t3_27 _ _)) (qsyl back (QL.t2_16 _ _)))) (QL.t3_3 _ _ _)) (qiffMpr (qsym24_39 _ _))
/-- Under H, `β ↿ R ∈ 1 → Cls`, if H implies δ ↿ R ∈ 1 → Cls and β ⊂ δ, for any R, β and δ. -/
theorem qlessOne [Reducibility S] {β δ : Sym V (.cls k)} (u : QThm S (imp H (δ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (s : QThm S (imp H (β ⊂ₖ δ))) : QThm S (imp H (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qoneClsSub (qput (qgivenLimDom β R)) u (q10_11_21 fun φ => q10_11_21 fun θ =>
    qsyl (qsyl (qsyl s (q10_1 _ φ)) (QL.t3_45 _ _ _))
      (qiffMpr (qimpIffCongr (qsym35_1 β R _ (Arg.app l θ)) (qsym35_1 δ R _ _))))
/-- `(β ∪ γ) ↿ R ∈ 1 → Cls . ≡ . β ↿ R, γ ↿ R ∈ 1 → Cls . R̆''(β − γ) ∩ R̆''γ = Λ`, for any R, β and γ: ✱74·82. -/
theorem qtwoOne [Reducibility S] (β γ : Sym V (.cls k)) : QThm S (iff ((β ∪ₖ γ) ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (QF.and (QF.and (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ))) :=
  have s := QThm.mp (qsym22_58 (S := S) β γ) (QL.t3_26 _ _)
  have t := QThm.mp (qsym22_58 (S := S) β γ) (QL.t3_27 _ _)
  let H := QF.and (QF.and (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)
  have b : QThm S (imp H (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have c : QThm S (imp H (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have d : QThm S (imp H (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)) := QL.t3_27 _ _
  have one := fun (δ : Sym V (.cls k)) (u : QThm S (imp H (δ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (φ θ : V k.ty) (χ : V l.ty) =>
    qimpImpTrans (qput (qandMono (qiffMpr (qsym35_1 δ R (Arg.app k φ) (Arg.app l χ)))
      (qiffMpr (qsym35_1 δ R (Arg.app k θ) (Arg.app l χ))))) (qsyl (qoneGives u) (quniqAny (δ ↿ₖ R) _ _ _))
  have case := fun (φ : V k.ty) (χ : V l.ty) => qiffTrans (qsym35_1 (S := S) (β ∪ₖ γ) R (Arg.app k φ) (Arg.app l χ))
    (qiffTrans (qandCongrL _ (qsym22_34 β γ _)) (qiffTrans (QL.t4_3 _ _) (qiffTrans (QL.t4_4 _ _ _)
      (qorIffCongr (QL.t4_3 _ _) (QL.t4_3 _ _)))))
  qiffI (qcomp (qcomp (qlessOne R (QL.t2_08 _) (qput s)) (qlessOne R (QL.t2_08 _) (qput t)))
      (qapartOf R (QL.t2_08 _) (qput s) (qput t)))
    (qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun χ => qimpImpTrans
      (qput (qandMono (qiffMp (case φ χ)) (qiffMp (case θ χ)))) (qfourCases
        (qsyl (one β b φ θ χ) (QL.t3_3 _ _ _)) (qsyl (qmixedOne R β γ c d φ θ χ) (QL.t3_3 _ _ _))
        (qsyl (qimpImpTrans (qput (QL.t3_22 _ _)) (qimpImpTrans (qmixedOne R β γ c d θ φ χ)
          (qput ((Arg.isKind k).symm _ _)))) (QL.t3_3 _ _ _))
        (qsyl (one γ c φ θ χ) (QL.t3_3 _ _ _)))) (qoneUnder (qput (qgivenLimDom _ R))))
/-- `(s'κ) ↿ R ∈ 1 → Cls . ≡ : β ∈ κ . ⊃_β . β ↿ R ∈ 1 → Cls : β, γ ∈ κ . ⊃_{β,γ} . R̆''(β − γ) ∩ R̆''γ = Λ`, for
    any R and κ: ✱74·84, with what ↿R''κ ⊂ 1 → Cls says of each member of κ written out. -/
theorem qsumApartOne [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (iff ((sʻκ) ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (QF.and (symAll fun β => imp (β ∈ₖ κ) (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symAll fun β => symAll fun γ =>
      imp (QF.and (β ∈ₖ κ) (γ ∈ₖ κ)) (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)))) :=
  let A := symAll fun β => imp (β ∈ₖ κ) (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  let B := symAll fun β => symAll fun γ => imp (QF.and (β ∈ₖ κ) (γ ∈ₖ κ)) (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)
  qiffI
    (qcomp (q10_11_21 fun _ => QThm.mp (qlessOne R (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q40_13 κ _))) (QL.t3_3 _ _ _))
      (q10_11_21 fun _ => q10_11_21 fun _ => QThm.mp (qapartOf R (QL.t3_26 _ _)
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q40_13 κ _)))
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (q40_13 κ _)))) (QL.t3_3 _ _ _)))
    (qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun χ => QThm.mp (
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) k θ
      let z := Arg.app (V := V) l χ
      let K := QF.and (QF.and A B) (QF.and (symHolds x ((sʻκ) ↿ₖ R) z) (symHolds y ((sʻκ) ↿ₖ R) z))
      have hx : QThm S (imp K _) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qsym35_1 (sʻκ) R x z))
      have hy : QThm S (imp K _) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qsym35_1 (sʻκ) R y z))
      qsyl (qcomp (QL.t2_08 K) (qsyl (qsyl hx (QL.t3_26 _ _)) (qiffMp (q40_11 κ x)))) (qexR fun ξ =>
        let β := Arg.app (V := V) (.cls k) ξ
        let L := QF.and K (QF.and (β ∈ₖ κ) (x ∈ₖ β))
        qsyl (qcomp (QL.t2_08 L) (qsyl (QL.t3_26 _ _) (qsyl (qsyl hy (QL.t3_26 _ _)) (qiffMp (q40_11 κ y)))))
          (qexR fun η =>
            let γ := Arg.app (V := V) (.cls k) η
            let M := QF.and L (QF.and (γ ∈ₖ κ) (y ∈ₖ γ))
            have k0 : QThm S (imp M K) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
            have ib : QThm S (imp M (QF.and (β ∈ₖ κ) (x ∈ₖ β))) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
            have ic : QThm S (imp M (QF.and (γ ∈ₖ κ) (y ∈ₖ γ))) := QL.t3_27 _ _
            have u : QThm S (imp M (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qimpMpH (qsyl ic (QL.t3_26 _ _))
              (qsyl k0 (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 A B) (q10_1 _ η))))
            have d : QThm S (imp M (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)) :=
              qimpMpH (qcomp (qsyl ib (QL.t3_26 _ _)) (qsyl ic (QL.t3_26 _ _)))
                (qsyl k0 (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 A B) (qsyl (q10_1 _ ξ) (q10_1 _ η)))))
            qimpMpH (qcomp (qcomp (qsyl ib (QL.t3_27 _ _)) (qsyl k0 (qsyl hx (QL.t3_27 _ _))))
              (qcomp (qsyl ic (QL.t3_27 _ _)) (qsyl k0 (qsyl hy (QL.t3_27 _ _)))))
              (qmixedOne R β γ u d φ θ χ)))) (QL.t3_3 _ _ _)) (qoneUnder (qput (qgivenLimDom _ R))))
/-- `R ↾ s'κ ∈ 1 → Cls . ≡ : β ∈ κ . ⊃_β . R ↾ β ∈ 1 → Cls`, for any R and κ: ✱74·81, with what R↾''κ ⊂ 1 → Cls says
    of each member of κ written out. -/
theorem qsumAllOne [Reducibility S] (κ : Sym V (.cls (.cls l))) : QThm S (iff (R ↾ₖ sʻκ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun β => imp (β ∈ₖ κ) (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) :=
  let E := fun θ : V l.ty => symE (R ʻₖ Arg.app l θ)
  have within := fun (ξ : V (Arg.cls l).ty) (θ : V l.ty) =>
    qsyl (qandMono (q40_13 (S := S) κ (Arg.app (.cls l) ξ)) (QL.t2_08 _)) (qsyl (QL.t3_22 _ _)
      (qsym22_46 (Arg.app (.cls l) ξ) (sʻκ) (Arg.app l θ)))
  qiffTrans (qlimOne R (sʻκ)) (qiffTrans (qiffI
    (q10_11_21 fun ξ => QThm.mp (q10_11_21 fun θ => qimpImpTrans
      (QThm.mp (qsyl (qcomp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_27 _ _)
          (qsyl (qiffMp (qsym22_33 _ _ _)) (QL.t3_26 _ _)))) (within ξ θ))
          (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qsym22_33 _ _ _)) (QL.t3_27 _ _))))
        (qiffMpr (qsym22_33 (sʻκ) (symCdomCls R) (Arg.app l θ)))) (QL.t3_3 _ _ _))
      (qsyl (QL.t3_26 _ _) (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ sʻκ ∩ₖ symCdomCls R) (E θ)) θ))) (QL.t3_3 _ _ _))
    (q10_11_21 fun θ => QThm.mp (qsyl (qcomp (QL.t2_08 _) (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qsym22_33 _ _ _))
        (qsyl (QL.t3_26 _ _) (qiffMp (q40_11 κ (Arg.app l θ))))))) (qexR fun ξ =>
      qimpMpH (qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _)
          (qsyl (qiffMp (qsym22_33 _ _ _)) (QL.t3_27 _ _))))) (qiffMpr (qsym22_33 _ (symCdomCls R) _)))
        (qsyl (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (q10_1
          (fun ξ => imp (Arg.app (.cls l) ξ ∈ₖ κ) (.all fun θ => imp (Arg.app l θ ∈ₖ Arg.app (.cls l) ξ ∩ₖ symCdomCls R)
            (E θ))) ξ)))) (q10_1 _ θ)))) (QL.t3_3 _ _ _)))
    (q10_11_271 fun ξ => qimpIffCongr (QL.t4_2 _) (qiffSymm (qlimOne R (Arg.app (.cls l) ξ)))))
/-- `α' ⊂ α . ⊃ : α ∩ γ = Λ . ⊃ . α' ∩ γ = Λ`, for any α, α' and γ, the first being a theorem. -/
theorem qapartLess [Reducibility S] {α α' γ : Sym V (.cls k)} (s : QThm S (α' ⊂ₖ α)) :
    QThm S (imp (α ∩ₖ γ =ₖ Λₖ) (α' ∩ₖ γ =ₖ Λₖ)) :=
  qsyl (qiffMp (qsym24_39 α γ)) (qsyl (q10_11_27 fun φ => QThm.mp (QThm.mp s (q10_1 _ φ)) (QL.t2_06 _ _ _))
    (qiffMpr (qsym24_39 α' γ)))
end Apart
/-- `λ ⊂ 1 → 1 . ≡ . λ ⊂ 1 → Cls . λ ⊂ Cls → 1`, for any class of relations λ. -/
theorem qsubOneIff [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (iff (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) :=
  qiffTrans (q10_11_271 fun _ => qiffTrans (qimpIffCongr (QL.t4_2 _) (q71_103 _)) (qiffSymm (QL.t4_76 _ _ _)))
    (q10_22 _ _)
section Sides
variable {H : QF V}
/-- `(ᗡ'Q) ↿ P = (ᗡ'Q) ↿ P'`, for the class that ᗡ'Q is, follows from Q ∈ Cls → 1 . Q | P = Q | P', for any Q, P and
    P': ✱74·701. -/
theorem qcancelL [Reducibility S] (Q : Sym V (.rel k l)) (P P' : Sym V (.rel l m)) : QThm S (imp
    (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ❘ₖ P =ₖ Q ❘ₖ P')) (symCdomCls Q ↿ₖ P =ₖ symCdomCls Q ↿ₖ P')) :=
  have back := fun X : Sym V (.rel l m) => qsyl (QL.t3_26 (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ❘ₖ P =ₖ Q ❘ₖ P'))
    (qeqTransUnder (qeqTransUnder (qput (qsymEqSymm (qsym34_21 Q̆ₖ Q X)))
      (qsyl (qprodCdom (S := S) Q) (Double.symRProd.2.1 _ _ X))) (qput (q50_61 (symCdomCls Q) X)))
  qeqTransUnder (qturnUnder (back P)) (qeqTransUnder
    (qsyl (QL.t3_27 _ _) ((Double.symRProd (S := S)).2.2 Q̆ₖ _ _)) (back P'))
/-- Under H, `α ↿ R = R`, if H implies D'R ⊂ α, for the class that D'R is, and that some φ! gives R: ✱35·451. -/
theorem qlimAllDom [Reducibility S] {R : Sym V (.rel k l)} {α : Sym V (.cls k)} (hR : QThm S (imp H (symGiven R)))
    (h : QThm S (imp H (symDomCls R ⊂ₖ α))) : QThm S (imp H (α ↿ₖ R =ₖ R)) :=
  qrelEqUnder (qput (qgivenLimDom α R)) hR fun φ θ => qimpIffTransL (qiffTrans (qsym35_1 α R _ _) (QL.t4_3 _ _))
    (qimpIffSymm (qsyl h (qsymDomIn R α φ θ)))
/-- Under H, `A'X ⊂ B'Y`, if H implies FX ⊂ EY, that some φ! gives X and that some φ! gives Y, for the functions F and E
    to which A and B belong. -/
theorem qsubBothPut [Reducibility S] {A : Sym V (.rel (.cls k) m)} {F : Sym V m → Sym V (.cls k)} (hA : KRel S A F)
    {B : Sym V (.rel (.cls k) n)} {E : Sym V n → Sym V (.cls k)} (hB : KRel S B E) {X : Sym V m} {Y : Sym V n}
    (gX : QThm S (imp H (symGiven X))) (gY : QThm S (imp H (symGiven Y))) (h : QThm S (imp H (F X ⊂ₖ E Y))) :
    QThm S (imp H (symDesc (A ʻₖ X) fun γ => symDesc (B ʻₖ Y) fun δ => γ ⊂ₖ δ)) :=
  qmprIff h (hA.at2Under hB gX gY (fun _ => qextSubL _) fun _ => qextSubR _)
/-- `s'A''λ ⊂ α . ⊃ : P ∈ λ . ⊃ . FP ⊂ α`, for the function F to which A belongs, any λ and α and the value P of a
    variable. -/
theorem qsideIn [Reducibility S] {A : Sym V (.rel (.cls k) j)} {F : Sym V j → Sym V (.cls k)} (hA : KRel S A F)
    (lam : Sym V (.cls j)) (α : Sym V (.cls k)) (φ : V j.ty) :
    QThm S (imp (sʻA ʻʻₖ lam ⊂ₖ α) (imp (Arg.app j φ ∈ₖ lam) (F (Arg.app j φ) ⊂ₖ α))) :=
  qsyl (qiffMp (QThm.mp (hA.imgE lam) (q40_43 A lam α))) (qsyl (q10_1 _ φ)
    (QThm.mp (hA.imp (Arg.app j φ) (qextSubL α)) (QL.t2_05 _ _ _)))
/-- Under H, `ξ ⊂ ε`, if H implies ξ ⊂ α and α ⊂ δ, for an ε that is α ∩ δ and any ξ, α and δ. -/
theorem qsubMeet [Reducibility S] {ξ α δ ε : Sym V (.cls k)} (a : QThm S (imp H (ξ ⊂ₖ α)))
    (b : QThm S (imp H (α ⊂ₖ δ))) (e : QThm S (ε =ₖ α ∩ₖ δ)) : QThm S (imp H (ξ ⊂ₖ ε)) :=
  qmprIff (qsyl (qcomp a (qsyl (qcomp a b) (qsym22_44 ξ α δ))) (qiffMp (qsym22_45 ξ α δ)))
    (qput (QThm.mp e (qextSubR ξ _ _)))
/-- Under H, `ᗡ'(Q | P) ⊂ δ`, if H implies ᗡ'P ⊂ δ, for the classes that ᗡ'(Q | P) and ᗡ'P are and any Q, P and δ. -/
theorem qprodSubCdom [Reducibility S] (Q : Sym V (.rel k l)) {P : Sym V (.rel l m)} {δ : Sym V (.cls m)}
    (h : QThm S (imp H (symCdomCls P ⊂ₖ δ))) : QThm S (imp H (symCdomCls (Q ❘ₖ P) ⊂ₖ δ)) :=
  qmprIff (qsyl (qcomp (qput (qsym37_16 P (symCdomCls Q))) h) (qsym22_44 _ _ _))
    (qput (QThm.mp (qsym37_32c Q P) (qextSubL δ _ _)))
/-- Under H, `A ↾ λ ∈ (A''λ) s̄m̄ λ`, if H implies `P, P' ∈ λ . ⊃ : FP = FP' . ≡ . P = P'`, for the function F to which
    A belongs and a λ that some φ! gives. -/
theorem qsameCorr [Reducibility S] {A : Sym V (.rel m j)} {F : Sym V j → Sym V m} (hA : KRel S A F)
    {lam : Sym V (.cls j)} (hlam : QThm S (symGiven lam)) (h : ∀ φ θ, QThm S (imp H (imp
      (QF.and (Arg.app j φ ∈ₖ lam) (Arg.app j θ ∈ₖ lam))
      (iff (F (Arg.app j φ) =ₖ F (Arg.app j θ)) (Arg.app j φ =ₖ Arg.app j θ))))) :
    QThm S (imp H (A ↾ₖ lam ∈ₖ (A ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  qsyl (qsyl (q10_11_21 fun φ => q10_11_21 fun θ => qsyl (h φ θ) (QThm.mp (qiffLeft
      (((hA.is ((Arg.isKind j).red_p φ))).at2 (hA.is ((Arg.isKind j).red_p θ))
        (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)) (QL.t2_05 _ _ _)))
    (q73_28 A hlam)) (QL.t3_27 _ _)
end Sides

section Images
variable {H : QF V} {A : Sym V (.rel m j)} {F : Sym V j → Sym V m} {B : Sym V (.rel j m)} {G : Sym V m → Sym V j}
/-- Under H, `B''A''λ = λ`, if H implies `θ ∈ λ . ⊃ . GFθ = θ`, for the functions F and G to which A and B belong and a
    λ that some φ! gives. -/
theorem qimgReturns [Reducibility S] (hA : KRel S A F) (hB : KRel S B G) {lam : Sym V (.cls j)}
    (hlam : QThm S (symGiven lam)) (h : ∀ θ, QThm S (imp H (imp (Arg.app j θ ∈ₖ lam)
      (G (F (Arg.app j θ)) =ₖ Arg.app j θ)))) : QThm S (imp H (B ʻʻₖ A ʻʻₖ lam =ₖ lam)) :=
  qsymEqH (qsymGivenImg B _) hlam fun ξ =>
    let X := Arg.app (V := V) j ξ
    qimpIffTransL (qiffTrans (hB.mem X _) (hA.exImg lam (G := fun Y => X =ₖ G Y)
      (KMap.ext hB.1.2 (Kind.ext_eqR (Arg.isKind _) X)))) (qimpIffTransR (Kind.qimpEx fun θ =>
        qsyl (qsyl (h θ) (QThm.mp ((Arg.isKind j).congrR _ _ X) (QL.t2_05 _ _ _))) (qiffMp (QL.t5_32 _ _ _)))
      (qiffI (QThm.mp (q10_11 fun θ => qmprIff (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qextMem lam X (Arg.app j θ))))
          (qiffMp (q10_23 _ _)))
        (qsyl (qcomp (QL.t2_08 _) (qput ((Arg.isKind j).refl ξ)))
          (q10_24 (fun θ => QF.and (Arg.app j θ ∈ₖ lam) (X =ₖ Arg.app j θ)) ξ))))
/-- `κ = A''λ . ⊃ . λ = B''κ` under H, if H implies `θ ∈ λ . ⊃ . GFθ = θ`, for the functions F and G to which A and B
    belong, a λ that some φ! gives and any κ. -/
theorem qimgTurn [Reducibility S] (hA : KRel S A F) (hB : KRel S B G) {κ : Sym V (.cls m)} {lam : Sym V (.cls j)}
    (hlam : QThm S (symGiven lam)) (h : ∀ θ, QThm S (imp H (imp (Arg.app j θ ∈ₖ lam)
      (G (F (Arg.app j θ)) =ₖ Arg.app j θ)))) : QThm S (imp H (imp (κ =ₖ A ʻʻₖ lam) (lam =ₖ B ʻʻₖ κ))) :=
  QThm.mp (qturnUnder (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapImg B _ _))
    (qsyl (QL.t3_26 _ _) (qimgReturns hA hB hlam h)))) (QL.t3_3 _ _ _)
/-- `A''λ ⊂ Cl'δ`, for the class that Cl'δ is, if Fθ ⊂ δ for each θ, for the function F to which A belongs and any λ and
    δ. -/
theorem qimgInParts [Reducibility S] {A : Sym V (.rel (.cls k) j)} {F : Sym V j → Sym V (.cls k)} (hA : KRel S A F)
    (lam : Sym V (.cls j)) {δ : Sym V (.cls k)} (h : ∀ θ, QThm S (F (Arg.app j θ) ⊂ₖ δ)) :
    QThm S (A ʻʻₖ lam ⊂ₖ symParts (fun β α => β ⊂ₖ α) δ) :=
  QThm.mp (q10_11 fun θ => qput (QThm.mp (h θ) (qiffMpr (qsym20_3 (qextSubL δ) (hA.1.1 _)))))
    (qiffMpr (hA.allImg lam (qextMem _)))
end Images
/-- `y, z ∈ β . y ≠ z . ⊃_{y,z} . S⃗'y ∩ S⃗'z = Λ : ≡ . S ↾ β ∈ Cls → 1`, for the classes that S⃗'y and S⃗'z are and
    any S and β: ✱74·62. -/
theorem qapartPairs [Reducibility S] (T : Sym V (.rel k l)) (β : Sym V (.cls l)) : QThm S (iff
    (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (y ≠ₖ z))
      (symRefCls T y ∩ₖ symRefCls T z =ₖ Λₖ)) (T ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  let N := fun θ χ : V l.ty => QF.ex fun φ : V k.ty =>
    QF.and (symHolds (Arg.app k φ) T (Arg.app l θ)) (symHolds (Arg.app k φ) T (Arg.app l χ))
  let W := QF.all fun θ : V l.ty => QF.all fun χ : V l.ty => imp (QF.and (QF.and (Arg.app l θ ∈ₖ β) (Arg.app l χ ∈ₖ β))
    (N θ χ)) (Arg.app l θ =ₖ Arg.app l χ)
  qiffTrans (q10_11_271 fun θ => q10_11_271 fun χ => qiffTrans (qimpIffCongr (QL.t4_2 _) (qiffTrans
      (qiffSymm (qsym24_51n (qgivenInter _ _))) (qiffNeg (qmeetEx (symRefCls T (Arg.app l θ))
        (symRefCls T (Arg.app l χ)) (fun φ => qmemReferents T (Arg.app k φ) _)
          fun φ => qmemReferents T (Arg.app k φ) _))))
      (qiffSymm (QL.t4_14 _ (N θ χ) _)))
    (qiffTrans (b := W) (QL.t4_2 _) (qiffTrans (qiffI
      (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun χ => qimpImpTrans
        (qput (qsyl (qandMono (qiffMp (qsym35_101 T β (Arg.app k φ) (Arg.app l θ)))
          (qiffMp (qsym35_101 T β (Arg.app k φ) (Arg.app l χ)))) (qcomp
            (qandMono (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qandMono (QL.t3_26 _ _) (QL.t3_26 _ _)) (q10_24
              (fun φ => QF.and (symHolds (Arg.app k φ) T (Arg.app l θ)) (symHolds (Arg.app k φ) T (Arg.app l χ))) φ)))))
        (qsyl (q10_1 _ θ) (q10_1 _ χ)))
      (q10_11_21 fun θ => q10_11_21 fun χ => QThm.mp (qsyl (qiffMpr (QL.t4_32 _ _ _)) (qexR fun φ =>
        qimpMpH (qsyl (qcomp
            (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
            (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
          (qandMono (qiffMpr (qsym35_101 T β (Arg.app k φ) (Arg.app l θ)))
            (qiffMpr (qsym35_101 T β (Arg.app k φ) (Arg.app l χ)))))
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 (symUniqR (T ↾ₖ β)) _) (qsyl (q10_1 _ φ) (qsyl (q10_1 _ θ)
            (q10_1 _ χ))))))) (QL.t3_3 _ _ _)))
      (qiffSymm (q71_171 (qgivenLimCdom T β)))))
end PM

import PM.KindProductSteps
/-!
  Steps for membership and images under a hypothesis, for things of any kind.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg} {H : QF V}

/-- G(∈⃗'α) is Gα under H if G is extensional and H implies that a predicative function gives α: the
    lines of ✱62·2 under a hypothesis. -/
theorem qmembersAtUnder [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α)))
    {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G) :
    QThm S (imp H (iff (symDesc (ϵₖ⃗ₖ ʻₖ α) G) (G α))) :=
  qimpIffTrans ((qrelReferents ϵₖ).atUnder hα hG) (qsyl
    (qclsEqUnder (qput ((qkfunReferents ϵₖ).1 α)) hα fun _ => qput (qiffTrans (qmemReferents ϵₖ _ α) (q62_1 _ α)))
    (hG _ _))

/-- For any κ and μ, meeting each ∈⃗'α for α ∈ κ in one term and being contained in ∈''κ is the same as
    meeting each α ∈ κ in one term and being contained in s'κ. -/
theorem qmeetMembership [Reducibility S] (κ : Sym V (.cls (.cls k))) (μ : Sym V (.cls k)) : QThm S (iff
    (QF.and (symAll fun α => imp (α ∈ₖ κ) (symDesc (ϵₖ⃗ₖ ʻₖ α) fun β => μ ∩ₖ β ∈ₖ 𝟏ₖ)) (μ ⊂ₖ ϵₖ ʻʻₖ κ))
    (QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ))) :=
  qandIffCongr (q10_11_271 fun φ =>
    have g := (Arg.isKind (S := S) (V := V) (.cls k)).red_p φ
    have e := (qmapInterR μ).ext (qextMem (S := S) 𝟏ₖ)
    qimpIffCongr (QL.t4_2 _) (qiffTrans (((qrelReferents ϵₖ).is g).at e) (QThm.mp (qmembersSelf g) (e _ _))))
    (QThm.mp (q62_3 κ) (qextSubR μ _ _))

/-- For any κ, meeting each α ∈ κ in one term and being contained in s'κ is extensional in μ. -/
theorem qextMeetMembers [Reducibility S] (κ : Sym V (.cls (.cls k))) : Kind.Ext S (Arg.el (.cls k))
    fun μ => QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ) :=
  Kind.ext_and (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) ((qmapInterL _).ext (qextMem 𝟏ₖ)))
    (qextSubL _)

/-- If under H s'κ = s'λ and each member of κ is contained in s'λ and meets each member of λ in one term,
    then under H each member of λ is contained in s'κ and meets each member of κ in one term. -/
theorem qmeetMembersTurn [Reducibility S] {κ lam : Sym V (.cls (.cls k))}
    (e : QThm S (imp H (sʻκ =ₖ sʻlam)))
    (h : QThm S (imp H (κ ⊂ₖ fun μ => QF.and (symAll fun α => imp (α ∈ₖ lam) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻlam)))) :
    QThm S (imp H (lam ⊂ₖ fun μ => QF.and (symAll fun α => imp (α ∈ₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ sʻκ))) :=
  q10_11_21 fun φ => qded (
    let B := Arg.app (.cls k) φ
    have b := QL.t3_27 (S := S) H (B ∈ₖ lam)
    qsyl (qcomp (q10_11_21 fun θ => qded (
        let A := Arg.app (.cls k) θ
        have a := qsyl (qsubTake (qweak (qweak h)) (QL.t3_27 _ (A ∈ₖ κ)))
          (qiffMp (qsym20_3 (qextMeetMembers lam) ((Arg.isKind _).red_p θ)))
        have m := qimpMpH (qweak b) (qsyl (qsyl a (QL.t3_26 _ _))
          (q10_1 (fun φ => imp (Arg.app (.cls k) φ ∈ₖ lam) (A ∩ₖ Arg.app (.cls k) φ ∈ₖ 𝟏ₖ)) φ))
        qextGet (G := fun γ => γ ∈ₖ 𝟏ₖ) (qextMem _) (qput (qsym22_51 A B)) m))
      (qextPut (G := fun γ => B ⊂ₖ γ) (qextSubR B) (qweak e) (qsyl b (q40_13 lam B))))
      (qiffMpr (qsym20_3 (qextMeetMembers κ) ((Arg.isKind _).red_p φ))))
end PM

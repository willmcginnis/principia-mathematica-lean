import PM.KindProductSteps
/-!
  Steps that the proofs of ✱88 use, for things of any kinds. No sign that ✱88 to ✱92 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}

/-- The formula x ∈ ᗡ'R . α = R⃗'x ∪ ι'x is extensional in each argument x and α. -/
theorem qextAdjoinRef [Reducibility S] (R : Sym V (.rel k k)) :
    let F : Sym V (.rel k (.cls k)) := fun x α => QF.and (symDesc (ᗡₖ ʻₖ R) fun β => x ∈ₖ β)
      (symDesc (R⃗ₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ)
    (∀ α, Kind.Ext S (Arg.el k) fun x => F x α) ∧ ∀ x, Kind.Ext S (Arg.el (.cls k)) (F x) :=
  ⟨fun α => Kind.ext_and (Kind.ext_desc (F := fun β x => x ∈ₖ β) _ fun _ => qextMem _)
      (qextDescArg R⃗ₖ (G := fun x β => symDesc (ιₖ ʻₖ x) fun γ => α =ₖ β ∪ₖ γ) fun _ =>
        qextDescCond (fun γ x => symHolds γ ιₖ x) (fun γ => qextHoldsR ιₖ γ) _),
    fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ =>
      Kind.ext_eqL (Arg.isKind _) _)⟩

/-- The formula α ∈ κ . β = ι''α ∪ ι'α is extensional in each argument α and β. -/
theorem qextAdjoinUnits [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    let F : Sym V (.rel (.cls k) (.cls (.cls k))) := fun α β => QF.and (α ∈ₖ κ)
      (symDesc (ιₖ ʻₖ α) fun γ => β =ₖ ιₖ ʻʻₖ α ∪ₖ γ)
    (∀ β, Kind.Ext S (Arg.el (.cls k)) fun α => F α β) ∧ ∀ α, Kind.Ext S (Arg.el (.cls (.cls k))) (F α) :=
  ⟨fun β => Kind.ext_and (qextMem κ) (qextDescArg ιₖ (G := fun α γ => β =ₖ ιₖ ʻʻₖ α ∪ₖ γ) fun _ =>
      (qmapImg ιₖ).ext ((qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))),
    fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _)⟩

/-- If H gives P = F for an extensional formula F, Fxα implies x ∈ α, and H with Fxα and Fyα implies x = y at
    all values, then H gives P ∈ 1 → Cls and P ⪽ ∈. -/
theorem qselectingGraph [Reducibility S] {P F : Sym V (.rel k (.cls k))}
    (hF : (∀ α, Kind.Ext S (Arg.el k) fun x => F x α) ∧ ∀ x, Kind.Ext S (Arg.el (.cls k)) (F x))
    (e : QThm S (imp H (P =ₖ F)))
    (m : ∀ φ θ, QThm S (imp (F (Arg.app k φ) (Arg.app (.cls k) θ)) (Arg.app k φ ∈ₖ Arg.app (.cls k) θ)))
    (u : ∀ φ ψ θ, QThm S (imp (QF.and H (QF.and (F (Arg.app k φ) (Arg.app (.cls k) θ))
      (F (Arg.app k ψ) (Arg.app (.cls k) θ)))) (Arg.app k φ =ₖ Arg.app k ψ))) :
    QThm S (imp H (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (P ⪽ₖ ϵₖ))) :=
  have a := fun φ θ => qiffMp (qsym21_3 hF.1 hF.2 ((Arg.isKind _).red_p φ) ((Arg.isKind _).red_p θ))
  qcomp (qextPut (G := fun Q => Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (qextMem _) e (qoneMake (qgivenRel hF.1 hF.2) fun φ ψ θ =>
    qsyl (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qandMono (a φ θ) (a ψ θ)))) (u φ ψ θ)))
    (qextPut (G := fun Q => Q ⪽ₖ ϵₖ) (qextRSubL _) e (qput (q10_11 fun φ => q10_11 fun θ =>
      qsyl (a φ θ) (qsyl (m φ θ) (qiffMpr (q62_1 _ _))))))
end PM

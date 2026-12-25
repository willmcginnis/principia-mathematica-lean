import PM.KindProductSteps
/-!
  Relative products and images under a hypothesis for ✱82.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l : Arg} {H : QF V}
/-- M | (Q ↾ λ) = M | Q under H if H implies ᗡ'(M | Q) = λ for the class that ᗡ'(M | Q) is. -/
theorem qprodLimitEq [Reducibility S] {M : Sym V (.rel j k)} {Q : Sym V (.rel k l)} {lam : Sym V (.cls l)}
    (e : QThm S (imp H (symCdomCls (M ❘ₖ Q) =ₖ lam))) :
    QThm S (imp H (M ❘ₖ (Q ↾ₖ lam) =ₖ M ❘ₖ Q)) :=
  qeqTransUnder (qput (qsym35_23 M Q lam)) (qlimAll (qput (qgivenRProd M Q)) (qsubOfEq e))
/-- If κ ↿ Q ∈ 1 → 1 and κ ∈ D'Q_∈ then Q ↾ Q̆''κ ∈ 1 → 1 and κ = Q''Q̆''κ. -/
theorem qimageSides [Reducibility S] (Q : Sym V (.rel k l)) (κ : Sym V (.cls k)) : QThm S (imp
    (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ))
    (QF.and (Q ↾ₖ (Q̆ₖ ʻʻₖ κ) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ κ))) :=
  have t := QL.t3_26 (S := S) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ)
  have e := qturnUnder (qsyl (qcomp (qoneR t) (qsyl (QL.t3_27 _ _) (qiffMp (qinDomEps Q κ)))) (q74_301 Q κ))
  qcomp (qmpIff t (qsyl (qsyl e (q74_23 Q κ)) (qsyl (QL.t3_26 _ _) (qextMem _ _ _)))) e
/-- If R, T and U belong to F, G and E and H implies F(Gx) = Ex at every x in α, then R''T''α = U''α under H. -/
theorem qimageComposeOn [Reducibility S] {R : Sym V (.rel j k)} {T : Sym V (.rel k l)} {U : Sym V (.rel j l)}
    {F : Sym V k → Sym V j} {G : Sym V l → Sym V k} {E : Sym V l → Sym V j}
    (r : KRel S R F) (t : KRel S T G) (u : KRel S U E) (α : Sym V (.cls l))
    (e : ∀ φ, QThm S (imp (QF.and H (Arg.app l φ ∈ₖ α)) (F (G (Arg.app l φ)) =ₖ E (Arg.app l φ)))) :
    QThm S (imp H (R ʻʻₖ T ʻʻₖ α =ₖ U ʻʻₖ α)) :=
  qsymEqH (qsymGivenImg _ _) (qsymGivenImg _ _) fun θ =>
    let z := Arg.app j θ
    qimpIffTransL (qiffTrans (r.mem z _) (t.exImg α (G := fun y => z =ₖ F y)
      (r.1.ext (Kind.ext_eqR (Arg.isKind _) z)))) (qimpIffTransR
        (Kind.qimpEx fun φ => qsyl (qded (qsyl (e φ) (Kind.ext_eqR (Arg.isKind _) z _ _))) (qiffMp (QL.t5_32 _ _ _)))
        (qiffSymm (u.mem z α)))
/-- T | (P ↾ λ) | Q̆ = (T | P) | (Q ↾ λ)̆ for any T, P, Q and λ. -/
theorem qprodTurnLim [Reducibility S] {m : Arg} (T : Sym V (.rel j k)) (P : Sym V (.rel k l))
    (Q : Sym V (.rel m l)) (lam : Sym V (.cls l)) :
    QThm S (T ❘ₖ (P ↾ₖ lam) ❘ₖ Q̆ₖ =ₖ T ❘ₖ P ❘ₖ (Q ↾ₖ lam)̆ₖ) :=
  qsymEqTrans (QThm.mp (qsym35_23 T P lam) ((qrelProdR Q̆ₖ).1.2 _ _))
    (qsymEqTrans (qsym35_354 (T ❘ₖ P) lam Q̆ₖ)
      (QThm.mp (qsymEqSymm (qsym35_52 Q lam)) ((qrelProdL (T ❘ₖ P)).1.2 _ _)))
end PM

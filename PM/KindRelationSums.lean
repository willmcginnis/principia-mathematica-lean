import PM.KindProductSteps
/-!
  The sums ṡ'λ of classes of relations, and ṡ''D''λ, for things of any kinds. The proofs of ✱85·21 to ✱85·45 use them.
  No sign of ✱80 to ✱85 occurs, and no proposition of PM has its number here.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {i j k l : Arg}
/-- λ = μ implies ṡ'λ = ṡ'μ, for classes of relations. -/
theorem qmapRSum [Reducibility S] : KMap S fun lam : Sym V (.cls (.rel k l)) => ṡʻlam :=
  fun lam μ => qrelEqUnder (qput (qgivenRSum _)) (qput (qgivenRSum _)) fun _ _ => qimpIffTransL (q41_11 lam _ _)
    (qimpIffTransR (Kind.qimpEx fun R => qsyl (qextMemCls (Arg.app (.rel k l) R) lam μ) (QL.t4_36 _ _ _))
      (qiffSymm (q41_11 μ _ _)))
/-- M ∈ ṡ''D''λ under H, if H implies X ∈ λ and M = ṡ'D'X, for the class that D'X is. -/
theorem qsumDomsIn [Reducibility S] {m : Arg} {H : QF V} {M : Sym V (.rel k l)}
    {X : Sym V (.rel (.rel k l) m)}
    {lam : Sym V (.cls (.rel (.rel k l) m))} (x : QThm S (imp H (X ∈ₖ lam)))
    (e : QThm S (imp H (M =ₖ ṡʻ(symDomCls X)))) : QThm S (imp H (M ∈ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ lam)) :=
  have d : QThm S (imp H (symDomCls X ∈ₖ 𝐃ₖ ʻʻₖ lam)) := qsyl (qexIn (G := fun Y => QF.and (Y ∈ₖ lam)
      (symDomCls X =ₖ symDomCls Y)) (Kind.ext_and (qextMem _) (qkfunDom.ext (Kind.ext_eqR (Arg.isKind _) _)))
    (qsyl x (qmemGiven _ _)) (qcomp x (qeqSelf (qput (qkfunDom.1 _))))) (qiffMpr (qrelDom.mem _ _))
  qsyl (qexIn (G := fun Y => QF.and (Y ∈ₖ 𝐃ₖ ʻʻₖ lam) (M =ₖ ṡʻY)) (Kind.ext_and (qextMem _)
    (qmapRSum.ext (Kind.ext_eqR (Arg.isKind _) _))) (qsyl d (qmemGiven _ _)) (qcomp d e)) (qiffMpr (qrelRSum.mem _ _))
/-- From M ∈ ṡ''D''λ under H, what follows under H at every value X from X ∈ λ and M = ṡ'D'X, for the class that D'X
    is. -/
theorem qsumDomsOut [Reducibility S] {m : Arg} {H C : QF V} {M : Sym V (.rel k l)}
    {lam : Sym V (.cls (.rel (.rel k l) m))} (h : QThm S (imp H (M ∈ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ lam)))
    (h1 : ∀ ξ, QThm S (imp (QF.and H (QF.and (Arg.app (.rel (.rel k l) m) ξ ∈ₖ lam)
      (M =ₖ ṡʻ(symDomCls (Arg.app (.rel (.rel k l) m) ξ))))) C)) : QThm S (imp H C) :=
  qexOut (qsyl h (qiffMp (qrelRSum.mem _ _))) fun _ =>
    qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qrelDom.mem _ _))) fun ξ =>
      qsyl (qcomp (qweak (QL.t3_26 _ _)) (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qmapRSum _ _))))) (h1 ξ)
/-- ṡ'P⃗'z ∩̇ ṡ'P⃗'w = Λ̇ under H, for the classes that P⃗'z and P⃗'w are, at two values of the variable, if H implies
    the hypothesis of ✱85·31, z ∈ α, w ∈ α and z ≠ w. -/
theorem qrefsApart [Reducibility S] {H : QF V} {P : Sym V (.rel (.rel i j) l)} {α : Sym V (.cls l)} {φ θ : V l.ty}
    (d : QThm S (imp H (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => ṡʻγ ∩̇ₖ ṡʻδ =ₖ Λ̇ₖ))))
    (h1 : QThm S (imp H (Arg.app l φ ∈ₖ α))) (h2 : QThm S (imp H (Arg.app l θ ∈ₖ α)))
    (n : QThm S (imp H (Arg.app l φ ≠ₖ Arg.app l θ))) :
    QThm S (imp H (ṡʻ(symRefCls P (Arg.app l φ)) ∩̇ₖ ṡʻ(symRefCls P (Arg.app l θ)) =ₖ Λ̇ₖ)) :=
  qsyl (qimpMpH (qcomp (qcomp h1 h2) n) (qsyl d (q11_1 (fun φ θ =>
      imp (QF.and (QF.and (Arg.app l φ ∈ₖ α) (Arg.app l θ ∈ₖ α)) (Arg.app l φ ≠ₖ Arg.app l θ))
        (symDesc (P⃗ₖ ʻₖ Arg.app l φ) fun γ => symDesc (P⃗ₖ ʻₖ Arg.app l θ) fun δ => ṡʻγ ∩̇ₖ ṡʻδ =ₖ Λ̇ₖ)) φ θ)))
    (qiffMp (((qrelReferents P).is ((Arg.isKind l).red_p φ)).at2 ((qrelReferents P).is ((Arg.isKind l).red_p θ))
      (G := fun γ δ => ṡʻγ ∩̇ₖ ṡʻδ =ₖ Λ̇ₖ)
      (fun δ => (KMap.comp (qmapRInterL (ṡʻδ)) qmapRSum).ext (Kind.ext_eqL (Arg.isKind _) _))
      (fun γ => (KMap.comp (qmapRInterR (ṡʻγ)) qmapRSum).ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- If A'R has the member e(u, v) whenever uRv, then s'A''λ ∩ s'A''μ = Λ implies ṡ'λ ∩̇ ṡ'μ = Λ̇, for classes λ and μ of
    relations: D, ᗡ and C are such A. -/
theorem qsidesApart [Reducibility S] {m : Arg} {A : Sym V (.rel (.cls m) (.rel i j))}
    {F : Sym V (.rel i j) → Sym V (.cls m)} (hA : KRel S A F) (e : V i.ty → V j.ty → V m.ty)
    (h : ∀ ρ u v, QThm S (imp (symHolds (Arg.app i u) (Arg.app (.rel i j) ρ) (Arg.app j v))
      (Arg.app m (e u v) ∈ₖ F (Arg.app (.rel i j) ρ)))) (lam μ : Sym V (.cls (.rel i j))) :
    QThm S (imp (sʻA ʻʻₖ lam ∩ₖ sʻA ʻʻₖ μ =ₖ Λₖ) (ṡʻlam ∩̇ₖ ṡʻμ =ₖ Λ̇ₖ)) :=
  have one : ∀ (ν : Sym V (.cls (.rel i j))) u v, QThm S (imp (symHolds (Arg.app i u) (ṡʻν) (Arg.app j v))
      (Arg.app m (e u v) ∈ₖ sʻA ʻʻₖ ν)) := fun ν u v => qsyl (qiffMp (q41_11 _ _ _))
    (qsyl (QThm.mp (q10_11 fun ρ => qandMono (QL.t2_08 _) (h ρ u v)) (q10_28 _ _)) (qiffMpr (hA.sumAt ν _)))
  qmprIff (q10_11_21 fun u => q10_11_21 fun v => qded (qabsurd (qapart (qweak (QL.t3_26 _ _))
    (qweak (qsyl (QL.t3_27 _ _) (one lam u v))) (qsyl (QL.t3_27 _ _) (one μ u v))))) (qput (qsym25_39 _ _))
/-- R = S and T = U give: R ∩̇ T = Λ̇ if and only if S ∩̇ U = Λ̇. -/
theorem qeqMeets [Reducibility S] {R T U W : Sym V (.rel k l)} (h : QThm S (R =ₖ T)) (h' : QThm S (U =ₖ W)) :
    QThm S (iff (R ∩̇ₖ U =ₖ Λ̇ₖ) (T ∩̇ₖ W =ₖ Λ̇ₖ)) :=
  qiffTrans (QThm.mp h ((qmapRInterL U).ext (Kind.ext_eqL (Arg.isKind _) _) _ _))
    (QThm.mp h' ((qmapRInterR T).ext (Kind.ext_eqL (Arg.isKind _) _) _ _))
/-- ṡ | D belongs to the function ṡ'D'X of X, with the class that D'X is. -/
theorem qrelSumDom [Reducibility S] {m : Arg} : KRel S ((𝐬̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))) ❘ₖ 𝐃ₖ)
    fun X : Sym V (.rel (.rel k l) m) => ṡʻ(symDomCls X) :=
  ⟨⟨fun _ => qgivenRSum _, KMap.comp qmapRSum qkfunDom.2⟩,
    fun _ _ => qrelRSum.prodVal qrelDom _ ((Arg.isKind _).red_p _)⟩
end PM

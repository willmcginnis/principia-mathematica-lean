import PM.Star74
/-!
  Contained relations, and descriptions of classes of relations, for ✱80 and ✱81 (PM/Star80.lean, PM/Star81.lean): what
  the proofs there use beside the propositions of ✱22 to ✱74, for things of any kind.

  ✱33·263 and ✱33·264 for the classes that D'R and ᗡ'R are; ι'x as a described class under a hypothesis; ∃!(ιμ)(Φμ) and
  μ ∈ D''(ιν)(Φν) for any description. No sign of the system, no rule and no primitive is added, and the sign P_Δ does
  not occur.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-- ✱33·264 for things of any kind, for the classes: `R ⪽ T . ⊃ . ᗡ'R ⊂ ᗡ'T`, -/
theorem qcdomMono [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (imp (R ⪽ₖ T) (symCdomCls R ⊂ₖ symCdomCls T)) :=
  q10_11_21 fun θ => qsyl (q10_11_21 fun φ => q11_1 (fun φ θ => imp (symHolds (Arg.app k φ) R (Arg.app l θ))
    (symHolds (Arg.app k φ) T (Arg.app l θ))) φ θ) (qsyl (q10_28 _ _)
      (qimpCongr (qiffMp (qsym33_131 R _)) (qiffMpr (qsym33_131 T _))))
/-- and ✱33·263: `R ⪽ T . ⊃ . D'R ⊂ D'T`. -/
theorem qdomMono [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (imp (R ⪽ₖ T) (symDomCls R ⊂ₖ symDomCls T)) :=
  q10_11_21 fun φ => qsyl (q10_11_21 fun θ => q11_1 (fun φ θ => imp (symHolds (Arg.app k φ) R (Arg.app l θ))
    (symHolds (Arg.app k φ) T (Arg.app l θ))) φ θ) (qsyl (q10_28 _ _)
      (qimpCongr (qiffMp (qsym33_13 R _)) (qiffMpr (qsym33_13 T _))))
/-- ι'x = ŷ(y = x) under H, if H implies that a predicative function gives x. -/
theorem qiotaIs [Reducibility S] {H : QF V} {x : Sym V k} (hx : QThm S (imp H (symGiven x))) :
    QThm S (imp H (symDesc (ιₖ ʻₖ x) fun α => α =ₖ symUnit x)) :=
  qmprIff (qput ((Arg.isKind _).reflX (qkfunUnit.1 x))) (qiotaUnder hx (Kind.ext_eqL (Arg.isKind _) _))
/-- `∃!(ιμ)(Φμ) . ≡ . (∃X) . X ∈ (ιμ)(Φμ)`, for any Φ. -/
theorem qdescSome (Φ : Sym V (.cls k) → QF V) :
    QThm S (iff (symDesc Φ fun μ => ∃!ₖ μ) (symEx fun X => symDesc Φ fun μ => X ∈ₖ μ)) :=
  qiffSymm (qdescEx Φ fun φ μ => Arg.app k φ ∈ₖ μ)
/-- `μ ∈ D''(ιν)(Φν) . ≡ . (∃R) . R ∈ (ιν)(Φν) . μ = D'R`, for the class that D'R is, any Φ and any μ (✱37·6). -/
theorem qdescDoms [Reducibility S] (Φ : Sym V (.cls (.rel k l)) → QF V) (μ : Sym V (.cls k)) :
    QThm S (iff (symDesc Φ fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symEx fun R => QF.and (symDesc Φ fun ν => R ∈ₖ ν) (μ =ₖ symDomCls R))) :=
  qiffTrans (qdescIff Φ fun χ => qrelDom.mem μ (Arg.app _ χ)) (qiffTrans
    (qiffSymm (qdescEx Φ fun φ ν => QF.and (Arg.app (.rel k l) φ ∈ₖ ν) (μ =ₖ symDomCls (Arg.app (.rel k l) φ))))
    (q10_11_281 fun φ => qiffSymm (qdescAnd Φ (fun ν => Arg.app (.rel k l) φ ∈ₖ ν) _)))
end PM

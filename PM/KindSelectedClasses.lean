import PM.KindProductSteps
/-!
  Classes and domains under a hypothesis, for the proofs of ✱83.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg} {H : QF V}

/-- Under H, μ ∩ γ = α if H gives μ = α ∪ β, α ⊂ γ, β ⊂ δ, γ ∩ δ = Λ and a predicative function giving α. -/
theorem qmeetPart [Reducibility S] {μ α β γ δ : Sym V (.cls k)} (g : QThm S (imp H (symGiven α)))
    (e : QThm S (imp H (μ =ₖ α ∪ₖ β))) (a : QThm S (imp H (α ⊂ₖ γ))) (b : QThm S (imp H (β ⊂ₖ δ)))
    (d : QThm S (imp H (γ ∩ₖ δ =ₖ Λₖ))) : QThm S (imp H (μ ∩ₖ γ =ₖ α)) :=
  qclsEqUnder (qput (qgivenInter _ _)) g fun _ => qiffIn
    (qjoinOut (qeqTake (qweak e) (qmeetL (QL.t3_27 _ _))) (QL.t3_27 _ _)
      (qapart (qweak (qweak d)) (qweak (qmeetR (QL.t3_27 _ _))) (qsubTake (qweak (qweak b)) (QL.t3_27 _ _))))
    (qmeetIn (qeqTakeR (qweak e) (qjoinL (QL.t3_27 _ _))) (qsubTake (qweak a) (QL.t3_27 _ _)))
/-- Membership in D''(ιν)(Φν) is extensional in the member for every Φ. -/
theorem qextDoms [Reducibility S] (Φ : Sym V (.cls (.rel k l)) → QF V) :
    Kind.Ext S (Arg.el (.cls k)) fun μ => symDesc Φ fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν :=
  Kind.ext_desc (F := fun ν μ => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) Φ fun _ => qextMem _
/-- Under H, μ − α = μ ∩ β if H gives μ ⊂ α ∪ β and α ∩ β = Λ, at each value; PM has it as ✱24·491. -/
theorem qdiffOther [Reducibility S] {μ α β : Sym V (.cls k)} (s : QThm S (imp H (μ ⊂ₖ α ∪ₖ β)))
    (d : QThm S (imp H (α ∩ₖ β =ₖ Λₖ))) : QThm S (imp H (μ −ₖ α =ₖ μ ∩ₖ β)) :=
  qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun _ => qiffIn
    (qmeetIn (qmeetL (QL.t3_27 _ _)) (qjoinOut (qsubTake (qweak s) (qmeetL (QL.t3_27 _ _)))
      (qclash (QL.t3_27 _ _) (qweak (qlessNot (QL.t3_27 _ _)))) (QL.t3_27 _ _)))
    (qlessIn (qmeetL (QL.t3_27 _ _)) (qabsurd (qapart (qweak (qweak d)) (QL.t3_27 _ _)
      (qweak (qmeetR (QL.t3_27 _ _))))))
/-- Under H, μ ∪ β = ν ∪ β is equivalent to μ = ν if H gives μ ⊂ α, ν ⊂ α, α ∩ β = Λ and predicative functions
    giving μ and ν. -/
theorem qjoinCancel [Reducibility S] {μ ν α β : Sym V (.cls k)} (g : QThm S (imp H (symGiven μ)))
    (g' : QThm S (imp H (symGiven ν))) (m : QThm S (imp H (μ ⊂ₖ α))) (n : QThm S (imp H (ν ⊂ₖ α)))
    (d : QThm S (imp H (α ∩ₖ β =ₖ Λₖ))) : QThm S (imp H (iff (μ ∪ₖ β =ₖ ν ∪ₖ β) (μ =ₖ ν))) :=
  have a := qmeetPart g (qeqSelf (qput (qgivenUnion μ β))) m (qput (qsym22_42 β)) d
  have b := qmeetPart g' (qeqSelf (qput (qgivenUnion ν β))) n (qput (qsym22_42 β)) d
  qiffUnder (qded (qeqTransUnder (qweak (qturnUnder a))
    (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapInterL α _ _)) (qweak b)))) (qput (qmapUnionL β μ ν))
end PM

import PM.KindProductSteps
/-!
  Classes and relations for which nothing says that a predicative function gives them: R ⊍ Λ̇ and α ∪ Λ hold of the
  same as R and α, and are given. The proof of ✱85·56 uses them. No proposition of PM has its number here.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {i j k l : Arg}
/-- A''α = B''β, if A and B belong to functions with the same values and α and β have the same members. -/
theorem qimgAlike [Reducibility S] {m : Arg} {A B : Sym V (.rel m l)} {F G : Sym V l → Sym V m} (hA : KRel S A F)
    (hB : KRel S B G) {α β : Sym V (.cls l)} (a : ∀ θ, QThm S (iff (Arg.app l θ ∈ₖ α) (Arg.app l θ ∈ₖ β)))
    (e : ∀ θ, QThm S (F (Arg.app l θ) =ₖ G (Arg.app l θ))) : QThm S (A ʻʻₖ α =ₖ B ʻʻₖ β) :=
  qsymEqI ((qkfunImg _).1 _) ((qkfunImg _).1 _) fun _ => qiffTrans (hA.mem _ _) (qiffTrans (q10_11_281 fun θ =>
    qandIffCongr (a θ) (QThm.mp (e θ) (Kind.ext_eqR (Arg.isKind _) _ _ _))) (qiffSymm (hB.mem _ _)))
/-- (R ⊍ Λ̇) holds of what R holds of, for any R. -/
theorem qsumNullAt [Reducibility S] (R : Sym V (.rel k l)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (iff (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) (R ⊍ₖ Λ̇ₖ) (Arg.app l θ))) :=
  qiffI (qrJoinL (QL.t2_08 _)) (qrJoinOut (QL.t2_08 _) (QL.t3_27 _ _)
    (qclash (QL.t3_27 _ _) (qput (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)))))
/-- α ∪ Λ has the members of α, for any α. -/
theorem qjoinNullAt [Reducibility S] (α : Sym V (.cls k)) (φ : V k.ty) :
    QThm S (iff (Arg.app k φ ∈ₖ α) (Arg.app k φ ∈ₖ α ∪ₖ Λₖ)) :=
  qiffI (qjoinL (QL.t2_08 _)) (qjoinOut (QL.t2_08 _) (QL.t3_27 _ _) (qclash (QL.t3_27 _ _) (qput (qsym24_105 _))))
end PM

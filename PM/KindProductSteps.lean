import PM.Star74
import PM.KindLimitSums
import PM.KindRemainders
/-!
  Steps for the relative product R | S and for relations of 1 → Cls, under a hypothesis H, for relations between things
  of any kinds. The proofs of ✱82 use them. No proposition of PM has its number here.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l m : Arg} {H C : QF V}
/-- From xPy and yQz under H: x(P | Q)z under H (✱34·1). -/
theorem qprodIn [Reducibility S] {P : Sym V (.rel k l)} {Q : Sym V (.rel l m)} {x : Sym V k} {y : Sym V l} {z : Sym V m}
    (h1 : QThm S (imp H (symHolds x P y))) (h2 : QThm S (imp H (symHolds y Q z))) :
    QThm S (imp H (symHolds x (P ❘ₖ Q) z)) :=
  qsyl (qexIn (G := fun Y => QF.and (symHolds x P Y) (symHolds Y Q z))
    (Kind.ext_and (qextHoldsR P x) (qextHoldsL Q z)) (qsyl h1 (qholdsRight _ _ _)) (qcomp h1 h2))
    (qiffMpr (qsym34_1 P Q x z))
/-- From x(P | Q)z under H: what xPy . yQz implies under H at every value y of the variable is so under H. -/
theorem qprodOut [Reducibility S] {P : Sym V (.rel k l)} {Q : Sym V (.rel l m)} {x : Sym V k} {z : Sym V m}
    (h : QThm S (imp H (symHolds x (P ❘ₖ Q) z)))
    (h1 : ∀ θ, QThm S (imp (QF.and H (QF.and (symHolds x P (Arg.app l θ)) (symHolds (Arg.app l θ) Q z))) C)) :
    QThm S (imp H C) := qexOut (qsyl h (qiffMp (qsym34_1 P Q x z))) h1
/-- xRy under H is yR̆x under H (✱31·11), -/
theorem qconvIn [Reducibility S] {R : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
    (h : QThm S (imp H (symHolds x R y))) : QThm S (imp H (symHolds y R̆ₖ x)) := qsyl h (qiffMpr (qsym31_11 R x y))
/-- and back. -/
theorem qconvOut [Reducibility S] {R : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
    (h : QThm S (imp H (symHolds y R̆ₖ x))) : QThm S (imp H (symHolds x R y)) := qsyl h (qiffMp (qsym31_11 R x y))
/-- A given R is in 1 → Cls under H, if xRz . yRz implies x = y under H at all values (✱71·17). -/
theorem qoneMake [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (h : ∀ φ ψ θ, QThm S (imp (QF.and H (QF.and (symHolds (Arg.app k φ) R (Arg.app l θ))
      (symHolds (Arg.app k ψ) R (Arg.app l θ)))) (Arg.app k φ =ₖ Arg.app k ψ))) :
    QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qmprIff (q10_11_21 fun φ => q10_11_21 fun ψ => q10_11_21 fun θ => qded (h φ ψ θ)) (qput (q71_17 hR))
/-- A given R is in Cls → 1 under H, if zRx . zRy implies x = y under H at all values (✱71·171). -/
theorem qmanyMake [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (h : ∀ φ θ χ, QThm S (imp (QF.and H (QF.and (symHolds (Arg.app k φ) R (Arg.app l θ))
      (symHolds (Arg.app k φ) R (Arg.app l χ)))) (Arg.app l θ =ₖ Arg.app l χ))) :
    QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun χ => qded (h φ θ χ)) (qput (q71_171 hR))
/-- P ⪽ P' and Q ⪽ Q' under H give P | Q ⪽ P' | Q' under H, at each pair of values; PM
    has it as ✱34·34. -/
theorem qprodMono [Reducibility S] {P P' : Sym V (.rel k l)} {Q Q' : Sym V (.rel l m)}
    (h1 : QThm S (imp H (P ⪽ₖ P'))) (h2 : QThm S (imp H (Q ⪽ₖ Q'))) : QThm S (imp H (P ❘ₖ Q ⪽ₖ P' ❘ₖ Q')) :=
  qrSubOf fun _ _ => qprodOut (QL.t3_27 _ _) fun _ =>
    qprodIn (qrSubTake (qweak (qweak h1)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (qrSubTake (qweak (qweak h2)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
end PM

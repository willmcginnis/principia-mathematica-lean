import PM.WithoutRed.TwoSteps.Col
import PM.WithoutRed.TwoSteps.Exact
import PM.WithoutRed.Given
/-!
  ✱37·71 to ✱37·713 from `HU`: by PM/WithoutRed/Given.lean it is enough that κ!{x̂(xRy)} is given as a function of y, and `HU` gives it. And identity
  between individuals is given if `HU` is.
-/
namespace PM
namespace WithoutRed
@[reducible] def IdentityF (V : Ty → Type) : QF V := Identity V
end WithoutRed
end PM
open PM PM.WithoutRed PM.WithoutRed.Sem
yields identity_of_hu : | HU ⊢ IdentityF at Idt by (exact idt_of_sums ‹Good _› h1)
namespace PM
namespace WithoutRed
open QF
open PM.Arg (Sym)
variable {V : Ty → Type} {S : Sys V} (hS : Presupposes .presupposed S) (hU : QThm S (HU V)) (R : V (Ty.pred2 .ind .ind)) (β : V (Ty.pred1 .ind)) (κ : V (Ty.pred1 (Ty.pred1 .ind)))
include hS hU
theorem sum_37_71 :
    QThm S (imp (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (descIC (relDescFunCI (pf2 R)⃗) fun T => clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ (T ʻʻ clsApp κ ∩ pf β)))) := given_37_71 hS R β κ (QThm.mp hU (sum_col hS R κ))
theorem sum_37_711 :
    QThm S (imp (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (descIC (relDescFunCI (pf2 R)⃖) fun T => clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ (T ʻʻ clsApp κ ∩ pf β)))) := given_37_711 hS R β κ (QThm.mp hU (sum_row hS R κ))
theorem sum_37_712 :
    QThm S (iff (clsApp κ ⊂ (pf2 R)⃗ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃗ ʻʻ γ)))) := given_37_712 hS R β κ (QThm.mp hU (sum_col hS R κ))
theorem sum_37_713 :
    QThm S (iff (clsApp κ ⊂ (pf2 R)⃖ ʻʻ pf β) (clsEx fun γ => QF.and (γ ⊂ pf β) (clsClsEq (clsApp κ) ((pf2 R)⃖ ʻʻ γ)))) := given_37_713 hS R β κ (QThm.mp hU (sum_row hS R κ))
end WithoutRed
end PM

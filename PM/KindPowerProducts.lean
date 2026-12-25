import PM.KindGenerations
/-!
  Steps that the proofs of ✱94 and of ✱95·1 to ✱95·383 use, for things of any kinds: the relative product as a function
  of one factor. No sign that ✱88 to ✱97 define occurs, and no proposition of PM has its number here. State of the file:
  a draft; the proofs add to it.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- R | Q, as a function of Q, preserves identity, -/
theorem qmapProdL [Reducibility S] (R : Sym V (.rel j k)) : KMap S fun Q : Sym V (.rel k l) => R ❘ₖ Q :=
  Double.symRProd.2.2 R
/-- and so does P | R, as a function of P. -/
theorem qmapProdR [Reducibility S] (R : Sym V (.rel k l)) : KMap S fun P : Sym V (.rel j k) => P ❘ₖ R :=
  (qrelProdR R).1.2
/-- T | I | R = T | R, for any T and R, whether some φ! gives them or not. -/
theorem qprodIdentMid [Reducibility S] (T : Sym V (.rel j k)) (R : Sym V (.rel k l)) :
    QThm S (T ❘ₖ 𝐈ₖ ❘ₖ R =ₖ T ❘ₖ R) :=
  qsymEqTrans (qsym34_21 T 𝐈ₖ R) (qsymEqRI (qgivenRProd _ _) (qgivenRProd _ _) fun _ θ => qiffTrans
    (qsym34_1 _ _ _ _) (qiffTrans (q10_11_281 fun η => qandCongrR _ (qprodIdentL R η θ)) (qiffSymm (qsym34_1 _ _ _ _))))
end PM

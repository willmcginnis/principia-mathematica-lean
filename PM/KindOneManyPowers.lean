import PM.KindHereditary
/-!
  Steps that the proofs of ✱92 use, for things of any kinds. No sign that ✱88 to ✱92 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- P | Q̆ = Cnv'(Q | P̆), for any P and Q. -/
theorem qprodTurn [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel j l)) :
    QThm S (P ❘ₖ Q̆ₖ =ₖ (Q ❘ₖ P̆ₖ)̆ₖ) :=
  qsymEqRI (qgivenRProd _ _) (qkfunConv.1 _) fun _ _ => qiffI
    (qconvIn (qprodOut (QL.t2_08 _) fun _ => qprodIn (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
    (qprodOut (qconvOut (QL.t2_08 _)) fun _ => qprodIn (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- P̆ | Q = Cnv'(Q̆ | P), for any P and Q. -/
theorem qprodTurnL [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel k j)) :
    QThm S (P̆ₖ ❘ₖ Q =ₖ (Q̆ₖ ❘ₖ P)̆ₖ) :=
  qsymEqRI (qgivenRProd _ _) (qkfunConv.1 _) fun _ _ => qiffI
    (qconvIn (qprodOut (QL.t2_08 _) fun _ => qprodIn (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
    (qprodOut (qconvOut (QL.t2_08 _)) fun _ => qprodIn (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
end PM

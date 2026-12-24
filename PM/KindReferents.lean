import PM.KindParts
/-!
  For ✱62: sg for things of any kind, ✱33·21 for classes, and ✱14·131, from left to right, for descriptions of any
  kind.

  ✱62·34 is about sg'(P ❘ ∈), and ✱32·03 has sg for relations between terms only (PM/Star32.lean). The Dem. of ✱62·5
  and the last lines of that of ✱62·57 need D'R = ᗡ'R̆ (✱33·21) for ι, a relation of classes to things. ✱62·53 and
  ✱62·54 have ∈'α = ῐ'α, where ✱62·51 has ῐ'α = ∈'α, and ✱14·131 turns the one into the other. Each is proved here for
  any kinds of the list `Arg` (PM/Star38.lean). No sign of the system, no rule and no primitive is added.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l : Arg}
/-- ✱32·03 for any kinds: sg = ÂR̂(A = R⃗), the relation of R⃗ to R. -/
@[reducible] def symSagitta : Sym V (.rel (.rel (.cls k) l) (.rel k l)) := fun A R => symEq A (symReferents R)
end QF
/-- sg -/
scoped notation "𝐬𝐠ₖ" => QF.symSagitta

variable {V : Ty → Type} {S : Sys V} {k l m : Arg}

/-- For terms this is the sg of ✱32. -/
theorem check_kind_referents (a b : Ty) : @symSagitta V (.ind a) (.ind b) = sg := rfl

/-- A predicative function gives R⃗ whatever R is, and identical R have identical R⃗. -/
theorem qkfunSagitta [Reducibility S] : KFun S (symReferents : Sym V (.rel k l) → Sym V (.rel (.cls k) l)) :=
  ⟨fun R => (qkfunReferents R).given, fun R R' => qsymEqRH (qkfunReferents R).given (qkfunReferents R').given
    fun φ θ =>
      have hY := (Arg.isKind (S := S) l).red_p θ
      qimpIffTransL ((qrelReferents R).val (Arg.app (.cls k) φ) hY) (qimpIffTransR
        (qsyl ((Arg.isCls k).eqH (Arg.isKind k) (qextHoldsL R (Arg.app l θ)) fun χ =>
          qextHoldsAny (Arg.app k χ) (Arg.app l θ) R R') ((Arg.isKind (.cls k)).congrR _ _ (Arg.app (.cls k) φ)))
        (qiffSymm ((qrelReferents R').val (Arg.app (.cls k) φ) hY)))⟩
/-- sg belongs to R⃗ as a function of R. So `sg'R = R⃗` (✱32·23) for an R that a predicative function gives
    (`KRel.is`). -/
theorem qrelSagitta [Reducibility S] : KRel S (𝐬𝐠ₖ : Sym V (.rel (.rel (.cls k) l) (.rel k l))) symReferents :=
  qkfunSagitta.toRel

/-- ✱33·21 for the classes that D'R and ᗡ'R̆ are: `D'R = ᗡ'R̆`, for any R. -/
theorem qsym33_21 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (symDomCls R =ₖ symCdomCls R̆ₖ) :=
  qsymEqI (qkfunDom.1 R) (qkfunCdom.1 R̆ₖ) fun φ => qiffTrans (qsym33_13 R (Arg.app k φ))
    (qiffTrans (q10_11_281 fun θ => qiffSymm (qsym31_11 R (Arg.app k φ) (Arg.app l θ)))
      (qiffSymm (qsym33_131 R̆ₖ (Arg.app k φ))))

/-- ✱14·131 for descriptions of any kind, from left to right: `(ιX)(ΦX) = (ιY)(ΨY) . ⊃ . (ιY)(ΨY) = (ιX)(ΦX)`, for any
    Φ and Ψ. In each identity the description written first has the larger scope, as in `q14_131`. -/
theorem qdescTurn [Reducibility S] (Φ Ψ : Sym V k → QF V) :
    QThm S (imp (symDesc Φ fun X => symDesc Ψ fun Y => X =ₖ Y) (symDesc Ψ fun Y => symDesc Φ fun X => Y =ₖ X)) :=
  Kind.qex2Elim fun θ η => qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qcomp (QL.t3_26 _ _)
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) ((Arg.isKind k).symm _ _)))))
    (qsyl (qandMono (QL.t2_08 _) (q10_24 (fun θ => QF.and (.all fun χ => iff (Φ (Arg.app k χ))
      (Arg.app k χ =ₖ Arg.app k θ)) (Arg.app k η =ₖ Arg.app k θ)) θ))
      (q10_24 (fun η => QF.and (.all fun χ => iff (Ψ (Arg.app k χ)) (Arg.app k χ =ₖ Arg.app k η))
        (symDesc Φ fun X => Arg.app k η =ₖ X)) η))
end PM

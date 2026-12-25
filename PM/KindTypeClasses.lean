import PM.KindRemainders
/-!
  Four definitions of ✱63 and ✱64, for things of any kind: the "relative types" that ✱83·8 and ✱83·81 speak of. ✱63 and
  ✱64 themselves are not here.

    ✱63·01    t'x = ι'x ∪ −ι'x             Df   (`QF.symTypeOf`)
    ✱63·02    t₀'α = α ∪ −α                Df   (`QF.symTypeZero`)
    ✱63·03    t₁'κ = t₀'s'κ                Df   (`QF.symTypeOne`)
    ✱64·021   t₁₀'α = t'(t₁'α ↑ t₀'α)      Df   (`QF.symTypeOneZero`)
  "t'x" is the type of which x is a member, t₀'α the type in which α is contained, and t₁'κ the type next below that in
  which κ is contained (pp. 419, 420). In Lean the type of a letter is part of the letter, so that each of these is the
  class of all things of its kind: they are the V of a type, written with a letter that fixes it.

  The definitions put a formula for the sign, and t'x stands for a formula with two descriptions ι'x. Like x ↓ y (✱55·01)
  it is a macro that takes the proposition around it: `symTypeOf x G` is G(t'x), and each ι'x has G(…) for its scope.
-/
namespace PM
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- ✱63·01 `t'x = ι'x ∪ −ι'x` Df (p. 421): G(t'x) is G(ι'x ∪ −ι'x), the first ι'x having the larger scope. -/
@[reducible] def symTypeOf (x : Sym V k) (G : Sym V (.cls k) → QF V) : QF V :=
  symDesc (symFn symIota x) fun α => symDesc (symFn symIota x) fun β => G (symUnion α (symCompl β))
/-- ✱63·02 `t₀'α = α ∪ −α` Df (p. 421). -/
@[reducible] def symTypeZero (α : Sym V (.cls k)) : Sym V (.cls k) := symUnion α (symCompl α)
/-- ✱63·03 `t₁'κ = t₀'s'κ` Df (p. 421). -/
@[reducible] def symTypeOne (κ : Sym V (.cls (.cls k))) : Sym V (.cls k) := symTypeZero (symSum κ)
/-- ✱64·021 `t₁₀'α = t'(t₁'α ↑ t₀'α)` Df (p. 430): G(t₁₀'κ), κ being a class of classes because of t₁'κ. -/
@[reducible] def symTypeOneZero (κ : Sym V (.cls (.cls k))) (G : Sym V (.cls (.rel k (.cls k))) → QF V) : QF V :=
  symTypeOf (symArrow (symTypeOne κ) (symTypeZero κ)) G
end QF
open QF
variable {V : Ty → Type} {S : Sys V} {k : Arg}
/-- Whatever some φ! gives is a member of α ∪ −α, and so of t₀'α and of t₁'κ. PM says it of all values (✱22·88). -/
theorem qtypeAny [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (x ∈ₖ symTypeZero α) :=
  QThm.mp (QL.t2_11 (x ∈ₖ α)) (qorOut (QL.t2_08 _) (qjoinL (QL.t3_27 _ _))
    (qjoinR (qsyl (QL.t3_27 _ _) (qiffMpr (qsym22_35 α hx)))))
/-- G(t'x) from G of the class ŷ(y = x) ∪ −ŷ(y = x), for an x that some φ! gives and an extensional G. -/
theorem qtypeOf [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {G : Sym V (.cls k) → QF V}
    (hG : Kind.Ext S (Arg.el (.cls k)) G) (h : QThm S (G (symTypeZero (symUnit x)))) : QThm S (symTypeOf x G) :=
  QThm.mp h (qiffMpr (((qrelIota (S := S)).is hx).at2 (qrelIota.is hx) (G := fun α β => G (α ∪ₖ −ₖβ))
    (fun _ => (qmapUnionL _).ext hG)
    fun α => (KMap.comp (F := fun β => α ∪ₖ β) (qmapUnionR α) qmapCompl).ext hG))
end PM

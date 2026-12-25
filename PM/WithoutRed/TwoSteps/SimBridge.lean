import PM.WithoutRed.TwoSteps.SimUp
import PM.WithoutRed.TwoSteps.IdentGiven
import PM.WithoutRed.TwoSteps.Same
import PM.WithoutRed.HoldsStar73H
import PM.WithoutRed.Principles
/-!
  "sm" is given between a class of classes and a class of individuals (`Code.given_CU`, PM/WithoutRed/HoldsStar73H.lean): the same in the form of Match.lean. And `SumsGiven` from `HU`.
-/
namespace PM.WithoutRed
open QF
@[reducible] def UpToSimCF (V : Ty → Type) : QF V := imp (symGiven (𝐬𝐦ₖ : Arg.Sym V (.rel (.cls Sem.kC) Sem.kC))) (SimCF V)
namespace Sem
@[reducible] def sumsR (M : PStruct) : Prop := ∀ κ : M.den (Ty.pred1 (Ty.pred1 .ind)), ∃ z : M.den (Ty.pred1 .ind), ∀ u : M.den .ind, M.ap1 z u ↔ ∃ θ : M.den (Ty.pred1 .ind), M.ap1 κ θ ∧ M.ap1 θ u
theorem sumsR_of {M : PStruct} (g : Good M) (h : sumU M) : sumsR M := fun κ => have ⟨z, hz⟩ := sum_cls g h κ
  ⟨z, fun u => (hz u).trans ⟨fun ⟨_, ⟨θ, s, a⟩, m⟩ => ⟨θ, a, (s u).mp m⟩, fun ⟨θ, a, m⟩ => ⟨θ, ⟨θ, same_refl _ _, a⟩, m⟩⟩⟩
end Sem
end PM.WithoutRed
namespace FoSearch
open Lean Meta Elab Command PM PM.WithoutRed SymbolReader
/-- `given_by_first c by t`: the formula c, a definition, from `HU`; name `c_of_hu` -/
elab "given_by_first " c:ident " by " t:tacticSeq : command => do
  let k ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  big do record (k.appendAfter "_of_hu") (← bothProof k false t 5) "If the sums of classes of relations between individuals are given, it holds."
end FoSearch
open PM PM.WithoutRed PM.WithoutRed.Sem
yields sums_of_hu : | HU ⊢ SumsGiven at sumsR by (exact sumsR_of ‹Good _› h1)
given_by_first UpToSimCF by (exact fun h => simCR_of ‹Good _› h)
namespace PM.WithoutRed
variable {V : Ty → Type} {S : Sys V}
theorem simCF_given (hS : Presupposes .presupposed S) (h : QThm S (HU V)) : QThm S (SimCF V) := QThm.mp (Code.given_CU hS) (QThm.mp h (UpToSimCF_of_hu hS))
end PM.WithoutRed

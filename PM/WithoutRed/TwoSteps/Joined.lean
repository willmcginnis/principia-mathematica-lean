import PM.WithoutRed.Induction.Grant
import PM.WithoutRed.Written
/-!
  The two accounts of "predicative" may not be joined.

  By the definition of ✱12 (p. 172) a predicative function is a matrix, and so F!(z, x) is predicative as a function of x, whatever the type of the given z. By p. 56
  of the Introduction a function is predicative if it is of the order next above that of its argument. A system that grants both, for functions of one variable the
  matrices and for functions of one and of two variables, of every order, what goes by order (`Orders`: more than `Presupposes .orders`, which is for predicative
  functions only), has ✱12·1 as a theorem for every function that can be written out (`red_of_both`):
  let ψx be written with variables of order m at most, and let z be of order m. Then `ψx` is by p. 56 predicative as a function of z and x, so some F!(z, x) agrees with it;
  and F!(z₀, x), for a given z₀, is a matrix. So p. 55 is to be read as it stands: if a function of φ!ẑ and x "contains a first-order function as apparent
  variable, the assignment of a value to φ!ẑ gives us a second-order function of x". The systems of PM/WithoutRed/Presupposed.lean and
  PM/WithoutRed/Induction/Formulas.lean do not grant F!(z₀, x) for an F! of higher order than φ!x.

  A matrix has no variables but its arguments, and its order is the next above theirs. So as functions the predicative functions of ✱12 are some of those of p. 56. The
  systems are not one within the other: what the second grants to be equivalent to a predicative function depends on what the letter F! may stand for.
-/
namespace PM
namespace WithoutRed
open QF
variable {V : Ty → Type} {S : Sys V}
/-- ✱12·1 is a theorem, for every function ψ of one variable that can be written out, of a system that grants what goes by order and also the matrices of one variable -/
theorem red_of_both (hS : Orders S) (hM : ∀ {a : Ty} (ψ : V a → QF V), Written false ψ → S.style.adm1 0 ψ) {a : Ty} {N M : Nat} {ψ : V a → QF V}
    (hψ : Wr N M (Γ := [a]) fun v => ψ v.1) : Rep1 S ψ :=
  rep_of_red hS.toOrders1 ((grant_iff_red hS).mp fun _ F z => .compr1 hS.compr _ (hM _ (.right F z))) hψ
/-- The same if of the matrices only F!(z₀, x) is granted besides, for given F! and z₀ -/
theorem red_of_sections (hS : Orders S) (hF : ∀ {a b : Ty} (F : V (Ty.pred2 b a)) (z : V b), Rep1 S fun x => .app2 F z x) {a : Ty} {N M : Nat} {ψ : V a → QF V}
    (hψ : Wr N M (Γ := [a]) fun v => ψ v.1) : Rep1 S ψ :=
  rep_of_red hS.toOrders1 ((grant_iff_red hS).mp fun _ F z => hF F z) hψ
end WithoutRed
end PM

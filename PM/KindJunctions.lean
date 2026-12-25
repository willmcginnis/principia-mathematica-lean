import PM.KindGenerations
/-!
  Steps that the proofs of ✱96·4 to ✱96·52 use, for things of any kinds. No sign that ✱88 to ✱97 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- If under H x equals (ιv)(Φv), G of R' applied to this description is equivalent under H to G of R'x. -/
theorem qjunctionVia [Reducibility S] {Φ : Sym V k → QF V} {x : Sym V k}
    (e : QThm S (imp H (symDesc Φ fun v => x =ₖ v))) (R : Sym V (.rel l k)) (G : Sym V l → QF V) :
    QThm S (imp H (iff (symDesc (symFnVia R (fun v => v) Φ) G) (symDesc (R ʻₖ x) G))) :=
  qdescCongrUnder G fun _ => qsyl e (qdescWhere Φ (qextHoldsR R _) x)
/-- From G at the value given by φ under H, some x satisfies G under H. -/
theorem qjunctionEx {G : Sym V k → QF V} (φ : V k.ty) (h : QThm S (imp H (G (Arg.app k φ)))) :
    QThm S (imp H (symEx G)) := qsyl h (q10_24 (fun ψ => G (Arg.app k ψ)) φ)
end PM

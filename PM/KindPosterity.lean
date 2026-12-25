import PM.KindGenerations
/-!
  Steps that the proofs of ✱96·1 to ✱96·352 use, for things of any kinds. No sign that ✱88 to ✱97 define occurs, and no
  proposition of PM has its number here. State of the file: a draft, which has no step yet.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg} {H : QF V}
/-- Replacing a class by an equal class preserves the restriction of R to it on the left. -/
theorem qmapLeftRestriction [Reducibility S] (R : Sym V (.rel k l)) : KMap S fun α => α ↿ₖ R :=
  fun α β => Double.symLimDom.2.1 α β R
/-- If A, B, C represent F, E, D and H gives x, y, z, an extensional G of their descriptions is G(Fx,Ey,Dz) under H. -/
theorem qthreeUnder [Reducibility S] {A B C : Sym V (.rel l k)} {F E D : Sym V k → Sym V l}
    (a : KRel S A F) (b : KRel S B E) (c : KRel S C D) {x y z : Sym V k}
    (gx : QThm S (imp H (symGiven x))) (gy : QThm S (imp H (symGiven y))) (gz : QThm S (imp H (symGiven z)))
    {G : Sym V l → Sym V l → Sym V l → QF V} (h1 : ∀ Y Z, Kind.Ext S (Arg.el l) fun X => G X Y Z)
    (h2 : ∀ X Z, Kind.Ext S (Arg.el l) fun Y => G X Y Z) (h3 : ∀ X Y, Kind.Ext S (Arg.el l) (G X Y)) :
    QThm S (imp H (iff (symDesc (A ʻₖ x) fun X => symDesc (B ʻₖ y) fun Y => symDesc (C ʻₖ z) (G X Y))
      (G (F x) (E y) (D z)))) :=
  qimpIffTrans (a.atUnder gx (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => h1 _ _))
    (b.at2Under c gy gz (h2 (F x)) (h3 (F x)))
/-- If x belongs to α and xRy under H, then y belongs to R̆''α under H. -/
theorem qforwardImage [Reducibility S] {R : Sym V (.rel k l)} {α : Sym V (.cls k)} {x : Sym V k} {y : Sym V l}
    (m : QThm S (imp H (x ∈ₖ α))) (r : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (y ∈ₖ R̆ₖ ʻʻₖ α)) :=
  qeqTake (qput (qsym37_4 α R)) (qcdomHas (qsyl (qcomp m r) (qiffMpr (qsym35_1 α R x y))))
/-- If P | Q = T, then the Q-successors of the P-successors of x are the T-successors of x. -/
theorem qrelProductImage [Reducibility S] {P : Sym V (.rel j k)} {Q : Sym V (.rel k l)} {T : Sym V (.rel j l)}
    (x : Sym V j) (e : QThm S (P ❘ₖ Q =ₖ T)) : QThm S (Q̆ₖ ʻʻₖ symRelCls P x =ₖ symRelCls T x) :=
  qsymEqTrans (qsymEqSymm (qsym37_301 P Q x)) (qsymEqI ((qkfunRelata _).1 x) ((qkfunRelata _).1 x) fun _ =>
    qiffTrans (qmemRelata _ _ _) (qiffTrans (QThm.mp e (qextHoldsAny _ _ _ _)) (qiffSymm (qmemRelata _ _ _))))
end PM

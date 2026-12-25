import PM.WithoutRed.Given
import PM.WithoutRed.Supplied
import PM.Star43
/-!
  What the symbols of ✱40, ✱41 and ✱43 come to for letters, on the third reading of "predicative" (docs/REDUCIBILITY_MAP_RELATIONS.md): the lemmas
  from which PM/WithoutRed/HoldsStar40.lean and the files after it put their proofs together. No axiom of reducibility is used.

  Each symbol for a class or a relation is brought to a formula in which letters are applied to letters (`Valued`): if the formula is on the list
  granted, some predicative function has its values, and then membership, relation and identity are what the formula says. For classes of
  individuals this is `mem_rep`; the lemmas here are for classes of classes and of relations, and for relations between them.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
section
abbrev kI : Arg := .ind .ind
abbrev kK : Arg := .cls kI
abbrev kJ : Arg := .rel kI kI
abbrev lK (α : V kK.ty) : Sym V kK := Arg.app kK α
abbrev lJ (R : V kJ.ty) : Sym V kJ := Arg.app kJ R
abbrev lKK (κ : V (Arg.cls kK).ty) : Sym V (.cls kK) := Arg.app (.cls kK) κ
abbrev lJJ (lam : V (Arg.cls kJ).ty) : Sym V (.cls kJ) := Arg.app (.cls kJ) lam
/-- two letters with the same values -/
abbrev sK (θ χ : V kK.ty) : QF V := .all fun x : V .ind => iff (.app1 θ x) (.app1 χ x)
abbrev sJ (θ χ : V kJ.ty) : QF V := .all fun x : V .ind => .all fun y : V .ind => iff (.app2 θ x y) (.app2 χ x y)
end
/-! ## Classes and relations of individuals -/
theorem mI (α : V kK.ty) (x : V .ind) : QThm S (iff (symMem (k := kI) x (lK α)) (.app1 α x)) := spared_20_3 α x
theorem hI (R : V kJ.ty) (x y : V .ind) : QThm S (iff (symHolds (k := kI) (l := kI) x (lJ R) y) (.app2 R x y)) := holds_letter R x y
theorem mem_val {A : Sym V kK} {ψ : V .ind → QF V} (h : ∀ x : V .ind, QThm S (iff (A x) (ψ x))) (hr : Rep1 S ψ) (x : V .ind) : QThm S (iff (symMem (k := kI) x A) (ψ x)) :=
  qiffTrans (mem_rep (rep1_congr _ _ h hr) x) (h x)
theorem rel_val {A : Sym V kJ} {ψ : V .ind → V .ind → QF V} (h : ∀ x y : V .ind, QThm S (iff (A x y) (ψ x y))) (hr : Rep2 S ψ) (x y : V .ind) :
    QThm S (iff (symHolds (k := kI) (l := kI) x A y) (ψ x y)) :=
  have l (p : V .ind → V .ind → QF V) : QThm S (imp (ex fun φ : V (Ty.pred2 .ind .ind) => .all fun x => .all fun y => iff (p x y) (.app2 φ x y))
      (iff (ex fun φ : V (Ty.pred2 .ind .ind) => QF.and (.all fun x => .all fun y => iff (.app2 φ x y) (p x y)) (.app2 φ x y)) (p x y))) := byLogic% 1000
  qiffTrans (QThm.mp (rep2_congr _ _ h hr) (l A)) (h x y)
/-- two classes with the same values, one of which is given, are identical, and so are two relations -/
theorem eq_val (hS : Low false S) {A B : Sym V kK} {ψ : V .ind → QF V} (h : ∀ x : V .ind, QThm S (iff (A x) (ψ x))) (h' : ∀ x : V .ind, QThm S (iff (B x) (ψ x))) (hr : Rep1 S ψ) :
    QThm S (A =ₖ B) := QThm.mp (q10_11 fun x => qiffTrans (h x) (qiffSymm (h' x))) (qiffMpr (clsEq_rep hS A B (rep1_congr _ _ h hr)))
theorem eq_iff (hS : Low false S) {A B : Sym V kK} {ψ χ : V .ind → QF V} (h : ∀ x : V .ind, QThm S (iff (A x) (ψ x))) (h' : ∀ x : V .ind, QThm S (iff (B x) (χ x))) (hr : Rep1 S ψ) :
    QThm S (iff (A =ₖ B) (.all fun x => iff (ψ x) (χ x))) := qiffTrans (clsEq_rep hS A B (rep1_congr _ _ h hr)) (iff_all' _ _ fun x => qiffIffCongr (h x) (h' x))
theorem eq_iff2 (hS : Low false S) {A B : Sym V kJ} {ψ χ : V .ind → V .ind → QF V} (h : ∀ x y : V .ind, QThm S (iff (A x y) (ψ x y))) (h' : ∀ x y : V .ind, QThm S (iff (B x y) (χ x y)))
    (hr : Rep2 S ψ) : QThm S (iff (A =ₖ B) (.all fun x => .all fun y => iff (ψ x y) (χ x y))) :=
  qiffTrans (relEq_rep hS A B (rep2_congr _ _ h hr)) (iff_all' _ _ fun x => iff_all' _ _ fun y => qiffIffCongr (h x y) (h' x y))
/-- identity of letters -/
theorem eqK_let (hS : Low false S) (θ χ : V kK.ty) : QThm S (iff (lK θ =ₖ lK χ) (sK θ χ)) := clsEq_rep hS (pf θ) (pf χ) (rep1_var θ)
theorem eqJ_let (hS : Low false S) (θ χ : V kJ.ty) : QThm S (iff (lJ θ =ₖ lJ χ) (sJ θ χ)) := relEq_rep hS (pf2 θ) (pf2 χ) (rep2_var θ)

/-! ## Classes of classes and of relations, and relations between these

  E says that two functions have the same values. A class of such things is given if the formula for its members regards the values only (x) and is granted (r). -/
section
variable {τ σ : Ty} (E : V τ → V τ → QF V) (F : V σ → V σ → QF V)
theorem mem_any (A Ψ : V τ → QF V) (h : ∀ θ, QThm S (iff (A θ) (Ψ θ))) (k : ∀ θ, QThm S (E θ θ)) (x : ∀ θ χ, QThm S (imp (E χ θ) (iff (Ψ χ) (Ψ θ)))) (r : Rep1 S Ψ) (θ : V τ) :
    QThm S (iff (ex fun K : V (Ty.pred1 τ) => QF.and (.all fun θ => iff (A θ) (ex fun χ => QF.and (E χ θ) (.app1 K χ))) (ex fun χ => QF.and (E χ θ) (.app1 K χ))) (Ψ θ)) :=
  have l : QThm S (imp (.all fun θ => iff (A θ) (Ψ θ)) (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (E χ θ) (iff (Ψ χ) (Ψ θ)))
      (imp (ex fun K : V (Ty.pred1 τ) => .all fun θ => iff (Ψ θ) (.app1 K θ))
        (iff (ex fun K : V (Ty.pred1 τ) => QF.and (.all fun θ => iff (A θ) (ex fun χ => QF.and (E χ θ) (.app1 K χ))) (ex fun χ => QF.and (E χ θ) (.app1 K χ))) (Ψ θ)))))) :=
    byLogic% 100000
  QThm.mp r (QThm.mp (q11_11 x) (QThm.mp (q10_11 k) (QThm.mp (q10_11 h) l)))
theorem rel_any (A Ψ : V τ → V σ → QF V) (h : ∀ θ η, QThm S (iff (A θ η) (Ψ θ η))) (k : ∀ θ, QThm S (E θ θ)) (k' : ∀ η, QThm S (F η η))
    (x : ∀ θ χ η, QThm S (imp (E χ θ) (iff (Ψ χ η) (Ψ θ η)))) (x' : ∀ θ η ζ, QThm S (imp (F ζ η) (iff (Ψ θ ζ) (Ψ θ η)))) (r : Rep2 S Ψ) (θ : V τ) (η : V σ) :
    QThm S (iff (ex fun K : V (Ty.pred2 τ σ) => QF.and (.all fun θ => .all fun η => iff (A θ η) (ex fun χ => QF.and (E χ θ) (ex fun ζ => QF.and (F ζ η) (.app2 K χ ζ))))
      (ex fun χ => QF.and (E χ θ) (ex fun ζ => QF.and (F ζ η) (.app2 K χ ζ)))) (Ψ θ η)) :=
  have l1 (K : V (Ty.pred2 τ σ)) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => F θ θ) (imp (.all fun θ => .all fun χ => .all fun η => imp (E χ θ) (iff (Ψ χ η) (Ψ θ η)))
      (imp (.all fun θ => .all fun η => .all fun ζ => imp (F ζ η) (iff (Ψ θ ζ) (Ψ θ η))) (imp (.all fun θ => .all fun η => iff (Ψ θ η) (.app2 K θ η))
        (.all fun θ => .all fun η => iff (Ψ θ η) (ex fun χ => QF.and (E χ θ) (ex fun ζ => QF.and (F ζ η) (.app2 K χ ζ))))))))) := byLogic% 100000
  have l2 (B : V (Ty.pred2 τ σ) → V τ → V σ → QF V) : QThm S (imp (.all fun θ => .all fun η => iff (A θ η) (Ψ θ η))
      (imp (.all fun K => imp (.all fun θ => .all fun η => iff (Ψ θ η) (.app2 K θ η)) (.all fun θ => .all fun η => iff (Ψ θ η) (B K θ η)))
        (imp (ex fun K : V (Ty.pred2 τ σ) => .all fun θ => .all fun η => iff (Ψ θ η) (.app2 K θ η))
          (iff (ex fun K : V (Ty.pred2 τ σ) => QF.and (.all fun θ => .all fun η => iff (A θ η) (B K θ η)) (B K θ η)) (Ψ θ η))))) := byLogic% 100000
  QThm.mp r (QThm.mp (q10_11 fun K => QThm.mp (q10_11 fun θ => q11_11 fun η ζ => x' θ η ζ) (QThm.mp (q10_11 fun θ => q11_11 fun χ η => x θ χ η) (QThm.mp (q10_11 k') (QThm.mp (q10_11 k) (l1 K)))))
    (QThm.mp (q11_11 h) (l2 _)))
end
theorem sK_refl (θ : V kK.ty) : QThm S (sK θ θ) := q10_11 fun _ => iff_refl' _
theorem sJ_refl (θ : V kJ.ty) : QThm S (sJ θ θ) := q11_11 fun _ _ => iff_refl' _
/-- θ ∈ A, for a class A of classes, or of relations, whose members are the θ for which Ψθ -/
theorem mem_valK {A : Sym V (.cls kK)} {Ψ : V kK.ty → QF V} (h : ∀ θ, QThm S (iff (A (lK θ)) (Ψ θ))) (x : ∀ θ χ, QThm S (imp (sK χ θ) (iff (Ψ χ) (Ψ θ)))) (r : Rep1 S Ψ) (θ : V kK.ty) :
    QThm S (iff (lK θ ∈ₖ A) (Ψ θ)) := mem_any sK (fun θ => A (lK θ)) Ψ h sK_refl x r θ
theorem mem_valJ {A : Sym V (.cls kJ)} {Ψ : V kJ.ty → QF V} (h : ∀ θ, QThm S (iff (A (lJ θ)) (Ψ θ))) (x : ∀ θ χ, QThm S (imp (sJ χ θ) (iff (Ψ χ) (Ψ θ)))) (r : Rep1 S Ψ) (θ : V kJ.ty) :
    QThm S (iff (lJ θ ∈ₖ A) (Ψ θ)) := mem_any sJ (fun θ => A (lJ θ)) Ψ h sJ_refl x r θ
theorem rel_valKK {A : Sym V (.rel kK kK)} {Ψ : V kK.ty → V kK.ty → QF V} (h : ∀ θ η, QThm S (iff (A (lK θ) (lK η)) (Ψ θ η))) (x : ∀ θ χ η, QThm S (imp (sK χ θ) (iff (Ψ χ η) (Ψ θ η))))
    (x' : ∀ θ η ζ, QThm S (imp (sK ζ η) (iff (Ψ θ ζ) (Ψ θ η)))) (r : Rep2 S Ψ) (θ η : V kK.ty) : QThm S (iff (symHolds (lK θ) A (lK η)) (Ψ θ η)) :=
  rel_any sK sK (fun θ η => A (lK θ) (lK η)) Ψ h sK_refl sK_refl x x' r θ η
theorem rel_valKJ {A : Sym V (.rel kK kJ)} {Ψ : V kK.ty → V kJ.ty → QF V} (h : ∀ θ η, QThm S (iff (A (lK θ) (lJ η)) (Ψ θ η))) (x : ∀ θ χ η, QThm S (imp (sK χ θ) (iff (Ψ χ η) (Ψ θ η))))
    (x' : ∀ θ η ζ, QThm S (imp (sJ ζ η) (iff (Ψ θ ζ) (Ψ θ η)))) (r : Rep2 S Ψ) (θ : V kK.ty) (η : V kJ.ty) : QThm S (iff (symHolds (lK θ) A (lJ η)) (Ψ θ η)) :=
  rel_any sK sJ (fun θ η => A (lK θ) (lJ η)) Ψ h sK_refl sJ_refl x x' r θ η
theorem rel_valJJ {A : Sym V (.rel kJ kJ)} {Ψ : V kJ.ty → V kJ.ty → QF V} (h : ∀ θ η, QThm S (iff (A (lJ θ) (lJ η)) (Ψ θ η))) (x : ∀ θ χ η, QThm S (imp (sJ χ θ) (iff (Ψ χ η) (Ψ θ η))))
    (x' : ∀ θ η ζ, QThm S (imp (sJ ζ η) (iff (Ψ θ ζ) (Ψ θ η)))) (r : Rep2 S Ψ) (θ η : V kJ.ty) : QThm S (iff (symHolds (lJ θ) A (lJ η)) (Ψ θ η)) :=
  rel_any sJ sJ (fun θ η => A (lJ θ) (lJ η)) Ψ h sJ_refl sJ_refl x x' r θ η
end WithoutRed
end PM

import PM.WithoutRed.ByValues
import PM.WithoutRed.HoldsStar43Classes
/-!
  What PM's signs for classes and relations of anything come to, for letters, without the axioms of reducibility (docs/REDUCIBILITY_MAP_RELATIONS.md):
  the lemmas on which PM/WithoutRed/ByForms.lean works.

  `Same k X χ` says that the predicative function χ has the values of the symbol X, of the kind k, for letters. By ✱20·01·08 and ✱21·01·08 a proposition f{X} says
  that f is true of some such χ (`el_any`). From this: X ∈ A is what the formula of A says of the letters with the values of X, if A is given (`mem_any'`), and
  likewise XRY; X = Y is that X and Y have the same values, if one of them is given; and a description of the class or relation with the values of X
  asserts something of a letter with these values.
-/
namespace PM
namespace WithoutRed
namespace AnyKind
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V}
/-- χ has the values of X. -/
@[reducible] def Same : (k : Arg) → Sym V k → V k.ty → QF V
  | .ind _, X, χ => ident X χ
  | .cls k, X, χ => .all fun θ => iff (X (Arg.app k θ)) (Arg.app (.cls k) χ (Arg.app k θ))
  | .rel k l, X, χ => .all fun θ => .all fun η => iff (X (Arg.app k θ) (Arg.app l η)) (Arg.app (.rel k l) χ (Arg.app k θ) (Arg.app l η))
/-- a kind that is no kind of terms -/
class Fun (k : Arg) : Prop where
  ne : ∀ a, k = .ind a → False
  el : ∀ {V : Ty → Type} {S : Sys V} (X : Sym V k) (f : V k.ty → QF V), QThm S (iff (Arg.el k X f) (ex fun χ => QF.and (Same k X χ) (f χ)))
  refl : ∀ {V : Ty → Type} {S : Sys V} (θ : V k.ty), QThm S (Same k (Arg.app k θ) θ)
  symm : ∀ {V : Ty → Type} {S : Sys V} (θ χ : V k.ty), QThm S (imp (Same k (Arg.app k θ) χ) (Same k (Arg.app k χ) θ))
  trans : ∀ {V : Ty → Type} {S : Sys V} (X : Sym V k) (θ χ : V k.ty), QThm S (imp (Same k X θ) (imp (Same k (Arg.app k θ) χ) (Same k X χ)))
section
variable {τ σ : Ty}
theorem ex_flip (p f : V τ → V σ → QF V) (g : V τ → QF V) : QThm S (iff (ex fun χ => QF.and (.all fun θ => iff (f χ θ) (p χ θ)) (g χ)) (ex fun χ => QF.and (.all fun θ => iff (p χ θ) (f χ θ)) (g χ))) := byLogic% 1000
theorem ex_flip2 {υ : Ty} (p f : V τ → V σ → V υ → QF V) (g : V τ → QF V) : QThm S (iff (ex fun χ => QF.and (.all fun θ => .all fun η => iff (f χ θ η) (p χ θ η)) (g χ))
    (ex fun χ => QF.and (.all fun θ => .all fun η => iff (p χ θ η) (f χ θ η)) (g χ))) := byLogic% 1000
theorem all_symm (p q : V σ → QF V) : QThm S (imp (.all fun θ => iff (p θ) (q θ)) (.all fun θ => iff (q θ) (p θ))) := byLogic% 1000
theorem all_trans (p q r : V σ → QF V) : QThm S (imp (.all fun θ => iff (p θ) (q θ)) (imp (.all fun θ => iff (q θ) (r θ)) (.all fun θ => iff (p θ) (r θ)))) := byLogic% 1000
theorem all_symm2 {υ : Ty} (p q : V σ → V υ → QF V) : QThm S (imp (.all fun θ => .all fun η => iff (p θ η) (q θ η)) (.all fun θ => .all fun η => iff (q θ η) (p θ η))) := byLogic% 1000
theorem all_trans2 {υ : Ty} (p q r : V σ → V υ → QF V) : QThm S (imp (.all fun θ => .all fun η => iff (p θ η) (q θ η)) (imp (.all fun θ => .all fun η => iff (q θ η) (r θ η))
    (.all fun θ => .all fun η => iff (p θ η) (r θ η)))) := byLogic% 1000
end
instance Fun.cls (k : Arg) : Fun (.cls k) where
  ne _ h := nomatch h
  el X f := match k, X, f with
    | .ind _, X, f => ex_flip (fun _ θ => X θ) (fun χ θ => .app1 χ θ) f
    | .cls _, _, _ => iff_refl' _
    | .rel _ _, _, _ => iff_refl' _
  refl _ := q10_11 fun _ => iff_refl' _
  symm _ _ := all_symm _ _
  trans _ _ _ := all_trans _ _ _
instance Fun.rel (k l : Arg) : Fun (.rel k l) where
  ne _ h := nomatch h
  el X f := match k, l, X, f with
    | .ind _, .ind _, X, f => ex_flip2 (fun _ θ η => X θ η) (fun χ θ η => .app2 χ θ η) f
    | .ind _, .cls _, _, _ => iff_refl' _
    | .ind _, .rel _ _, _, _ => iff_refl' _
    | .cls _, _, _, _ => iff_refl' _
    | .rel _ _, _, _, _ => iff_refl' _
  refl _ := q11_11 fun _ _ => iff_refl' _
  symm _ _ := all_symm2 _ _
  trans _ _ _ := all_trans2 _ _ _
variable {k l m : Arg}
/-- g regards the values of its argument only. -/
abbrev Regards (S : Sys V) (k : Arg) (g : V k.ty → QF V) : Prop := ∀ θ χ, QThm S (imp (Same k (Arg.app k θ) χ) (iff (g θ) (g χ)))
section
variable [Fun k] [Fun l]
theorem el_any (X : Sym V k) (f : V k.ty → QF V) : QThm S (iff (Arg.el k X f) (ex fun χ => QF.and (Same k X χ) (f χ))) := Fun.el X f
theorem el_cong (X : Sym V k) {f g : V k.ty → QF V} (h : ∀ χ, QThm S (iff (f χ) (g χ))) : QThm S (iff (Arg.el k X f) (Arg.el k X g)) :=
  qiffTrans (el_any X f) (qiffTrans (q10_11_281 fun χ => qandIffCongr (iff_refl' _) (h χ)) (qiffSymm (el_any X g)))
/-- f of a letter -/
theorem el_letter {g : V k.ty → QF V} (h : Regards S k g) (θ : V k.ty) : QThm S (iff (Arg.el k (Arg.app k θ) g) (g θ)) :=
  have l (E : V k.ty → QF V) : QThm S (imp (E θ) (imp (.all fun χ => imp (E χ) (iff (g θ) (g χ))) (iff (ex fun χ => QF.and (E χ) (g χ)) (g θ)))) := byLogic% 1000
  qiffTrans (el_any _ _) (QThm.mp (q10_11 (h θ)) (QThm.mp (Fun.refl θ) (l _)))
/-- letters with the same values -/
theorem el_same (θ θ' : V k.ty) (g : V k.ty → QF V) : QThm S (imp (Same k (Arg.app k θ) θ') (iff (Arg.el k (Arg.app k θ) g) (Arg.el k (Arg.app k θ') g))) :=
  have l (H : QF V) (E F : V k.ty → QF V) : QThm S (imp (.all fun χ => imp H (iff (E χ) (F χ))) (imp H (iff (ex fun χ => QF.and (E χ) (g χ)) (ex fun χ => QF.and (F χ) (g χ))))) := byLogic% 1000
  have e (χ : V k.ty) : QThm S (imp (Same k (Arg.app k θ) θ') (iff (Same k (Arg.app k θ) χ) (Same k (Arg.app k θ') χ))) :=
    have l (H H' A B : QF V) : QThm S (imp (imp H H') (imp (imp H' (imp A B)) (imp (imp H (imp B A)) (imp H (iff A B))))) := byLogic% 1000
    QThm.mp (Fun.trans _ _ _) (QThm.mp (Fun.trans _ _ _) (QThm.mp (Fun.symm θ θ') (l _ _ _ _)))
  have r (H A B C D : QF V) : QThm S (imp (iff A B) (imp (iff C D) (imp (imp H (iff B D)) (imp H (iff A C))))) := byLogic% 1000
  QThm.mp (QThm.mp (q10_11 e) (l _ _ _)) (QThm.mp (el_any _ g) (QThm.mp (el_any _ g) (r _ _ _ _ _)))
end
/-- A letter for a class, as a symbol; and one for a relation. -/
theorem app_regards [Fun k] (κ : V (Arg.cls k).ty) : Regards S k fun θ => Arg.app (.cls k) κ (Arg.app k θ) := fun θ θ' => el_same θ θ' _
/-! ## Membership -/
section
variable {X : Sym V k} {A : Sym V (.cls k)} {Ψ : V k.ty → QF V}
/-- if the class A is given, as the class of the θ with Ψθ -/
theorem mem_any' [Fun k] (g : QThm S (ex fun φ => Same (.cls k) A φ)) (h : ∀ θ, QThm S (iff (A (Arg.app k θ)) (Ψ θ))) : QThm S (iff (symMem X A) (Arg.el k X Ψ)) :=
  have l (N : V k.ty → QF V) (E : V k.ty → V k.ty → QF V) (a : V k.ty → QF V) : QThm S (imp (.all fun θ => iff (a θ) (Ψ θ)) (imp (.all fun θ => E θ θ)
      (imp (.all fun θ => .all fun χ => imp (N θ) (imp (E θ χ) (N χ))) (imp (ex fun φ : V (Ty.pred1 k.ty) => .all fun θ => iff (a θ) (ex fun χ => QF.and (E θ χ) (.app1 φ χ)))
        (iff (ex fun φ : V (Ty.pred1 k.ty) => QF.and (.all fun θ => iff (a θ) (ex fun χ => QF.and (E θ χ) (.app1 φ χ))) (ex fun χ => QF.and (N χ) (.app1 φ χ))) (ex fun χ => QF.and (N χ) (Ψ χ))))))) :=
    byLogic% 1500
  have e (φ : V (Ty.pred1 k.ty)) : QThm S (iff (Same (.cls k) A φ) (.all fun θ => iff (A (Arg.app k θ)) (ex fun χ => QF.and (Same k (Arg.app k θ) χ) (.app1 φ χ)))) :=
    iff_all' _ _ fun θ => qiffIffCongr (iff_refl' _) (el_any _ _)
  have g' := QThm.mp g (qiffMp (q10_11_281 e))
  qiffTrans (qiffTrans (Fun.el (k := .cls k) A _) (q10_11_281 fun φ => qandIffCongr (e φ) (el_any X _)))
    (qiffTrans (QThm.mp g' (QThm.mp (q11_11 fun θ χ => Fun.trans X θ χ) (QThm.mp (q10_11 Fun.refl) (QThm.mp (q10_11 h) (l (fun χ => Same k X χ) (fun θ χ => Same k (Arg.app k θ) χ) _)))))
      (qiffSymm (el_any X Ψ)))
end
theorem mem_ind_any {a : Ty} {x : V a} {A : Sym V (.cls (.ind a))} {Ψ : V a → QF V} (g : QThm S (ex fun φ => Same (.cls (.ind a)) A φ)) (h : ∀ θ, QThm S (iff (A θ) (Ψ θ))) :
    QThm S (iff (symMem (k := .ind a) x A) (Ψ x)) :=
  have l (p : V a → QF V) : QThm S (imp (ex fun φ : V (Ty.pred1 a) => .all fun x => iff (p x) (.app1 φ x)) (iff (ex fun φ : V (Ty.pred1 a) => QF.and (.all fun x => iff (p x) (.app1 φ x)) (.app1 φ x)) (p x))) := byLogic% 1000
  qiffTrans (qiffTrans (Fun.el (k := .cls (.ind a)) A _) (QThm.mp g (l A))) (h x)
/-- if it is not known whether A is given -/
theorem mem_ex (X : Sym V k) (A : Sym V (.cls k)) : QThm S (iff (symMem X A) (ex fun φ => QF.and (Same (.cls k) A φ) (Arg.app (.cls k) φ X))) := Fun.el A _
/-- A letter for a class -/
theorem mem_letter' [Fun k] (X : Sym V k) (κ : V (Arg.cls k).ty) : QThm S (iff (symMem X (Arg.app (.cls k) κ)) (Arg.app (.cls k) κ X)) :=
  have g : QThm S (ex fun φ => Same (.cls k) (Arg.app (.cls k) κ) φ) := QThm.mp (Fun.refl κ) (q10_24 (fun φ => Same (.cls k) (Arg.app (.cls k) κ) φ) κ)
  qiffTrans (mem_any' (Ψ := fun θ => Arg.app (.cls k) κ (Arg.app k θ)) g fun _ => iff_refl' _)
    (have l (N : V k.ty → QF V) (E : V k.ty → V k.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (N θ) (imp (E θ χ) (N χ)))
        (iff (ex fun χ => QF.and (N χ) (ex fun ζ => QF.and (E χ ζ) (.app1 κ ζ))) (ex fun χ => QF.and (N χ) (.app1 κ χ))))) := byLogic% 1500
     qiffTrans (qiffTrans (el_any X _) (q10_11_281 fun χ => qandIffCongr (iff_refl' _) (el_any _ _)))
      (qiffTrans (QThm.mp (q11_11 fun θ χ => Fun.trans X θ χ) (QThm.mp (q10_11 Fun.refl) (l (fun χ => Same k X χ) fun θ χ => Same k (Arg.app k θ) χ))) (qiffSymm (el_any X _))))
theorem mem_letter_ind {a : Ty} (x : V a) (κ : V (Ty.pred1 a)) : QThm S (iff (symMem (k := .ind a) x (Arg.app (.cls (.ind a)) κ)) (.app1 κ x)) :=
  mem_ind_any (QThm.mp (Fun.refl (k := .cls (.ind a)) κ) (q10_24 (fun φ => Same (.cls (.ind a)) (Arg.app (.cls (.ind a)) κ) φ) κ)) fun _ => iff_refl' _
/-! ## Identity -/
theorem ident_vals1 (hS : Low false S) {τ : Ty} {n : Nat} (φ ψ : V (.fn1 τ n)) (x : V τ) : QThm S (imp (ident φ ψ) (iff (.app1 φ x) (.app1 ψ x))) :=
  iff_of_imp (mono_rep (fun f => .app1 f x) (rep1_built hS _ (.arg1 x)) φ ψ) (mono_rep_neg (fun f => .app1 f x) (rep1_built hS _ (.neg (.arg1 x))) φ ψ)
theorem ident_vals2 (hS : Low false S) {τ σ : Ty} {n : Nat} (φ ψ : V (.fn2 τ σ n)) (x : V τ) (y : V σ) : QThm S (imp (ident φ ψ) (iff (.app2 φ x y) (.app2 ψ x y))) :=
  iff_of_imp (mono_rep (fun f => .app2 f x y) (rep1_built hS _ (.arg2 x y)) φ ψ) (mono_rep_neg (fun f => .app2 f x y) (rep1_built hS _ (.neg (.arg2 x y))) φ ψ)
/-- f of what has the same values under a hypothesis -/
theorem el_under {H : QF V} (X : Sym V k) {f g : V k.ty → QF V} (h : ∀ χ, QThm S (imp H (iff (f χ) (g χ)))) : QThm S (imp H (iff (Arg.el k X f) (Arg.el k X g))) :=
  match k, X, f, g, h with
  | .ind _, X, _, _, h => h X
  | .cls k, X, f, g, h =>
    have r (A B C D : QF V) : QThm S (imp (iff A B) (imp (iff C D) (imp (imp H (iff B D)) (imp H (iff A C))))) := byLogic% 1000
    QThm.mp (Kind.qimpEx fun χ => Kind.qimpAndIffCongr (Kind.qimpOf (iff_refl' (Same (.cls k) X χ))) (h χ)) (QThm.mp (el_any X g) (QThm.mp (el_any X f) (r _ _ _ _)))
  | .rel k l, X, f, g, h =>
    have r (A B C D : QF V) : QThm S (imp (iff A B) (imp (iff C D) (imp (imp H (iff B D)) (imp H (iff A C))))) := byLogic% 1000
    QThm.mp (Kind.qimpEx fun χ => Kind.qimpAndIffCongr (Kind.qimpOf (iff_refl' (Same (.rel k l) X χ))) (h χ)) (QThm.mp (el_any X g) (QThm.mp (el_any X f) (r _ _ _ _)))
/-- identical functions have the same values. -/
theorem ident_same (hS : Low false S) : (k : Arg) → [Fun k] → (φ ψ : V k.ty) → QThm S (imp (ident φ ψ) (Same k (Arg.app k φ) ψ))
  | .cls k, _, φ, ψ => q10_11_21 fun θ => el_under (Arg.app k θ) fun χ => ident_vals1 hS φ ψ χ
  | .rel k l, _, φ, ψ => q10_11_21 fun θ => q10_11_21 fun η => el_under (Arg.app k θ) fun χ => el_under (Arg.app l η) fun ζ => ident_vals2 hS φ ψ χ ζ
  | .ind a, h, _, _ => (h.ne a rfl).elim
/-- X = Y: one function has the values of both. -/
theorem eq_any [Fun k] (hS : Low false S) (X Y : Sym V k) : QThm S (iff (symEq X Y) (ex fun φ => QF.and (Same k X φ) (Same k Y φ))) :=
  have l (N M : V k.ty → QF V) (E I : V k.ty → V k.ty → QF V) : QThm S (imp (.all fun φ => .all fun ψ => imp (I φ ψ) (E φ ψ)) (imp (.all fun φ => I φ φ)
      (imp (.all fun θ => .all fun χ => imp (N θ) (imp (E θ χ) (N χ)))
        (iff (ex fun φ => QF.and (N φ) (ex fun ψ => QF.and (M ψ) (I φ ψ))) (ex fun φ => QF.and (N φ) (M φ)))))) := byLogic% 1500
  qiffTrans (qiffTrans (el_any X _) (q10_11_281 fun φ => qandIffCongr (iff_refl' _) (el_any Y _)))
    (QThm.mp (q11_11 fun θ χ => Fun.trans X θ χ) (QThm.mp (q10_11 q13_15) (QThm.mp (q11_11 (ident_same hS k)) (l (fun χ => Same k X χ) (fun χ => Same k Y χ) (fun θ χ => Same k (Arg.app k θ) χ) ident))))
theorem eq_cls (hS : Low false S) {X Y : Sym V (.cls k)} (g : QThm S (ex fun φ => Same (.cls k) X φ)) : QThm S (iff (symEq X Y) (.all fun θ => iff (X (Arg.app k θ)) (Y (Arg.app k θ)))) :=
  have l (a b : V k.ty → QF V) (f : V (Arg.cls k).ty → V k.ty → QF V) : QThm S (imp (ex fun φ => .all fun θ => iff (a θ) (f φ θ))
      (iff (ex fun φ => QF.and (.all fun θ => iff (a θ) (f φ θ)) (.all fun θ => iff (b θ) (f φ θ))) (.all fun θ => iff (a θ) (b θ)))) := byLogic% 1500
  qiffTrans (eq_any hS X Y) (QThm.mp g (l _ _ _))
theorem eq_cls' (hS : Low false S) {X Y : Sym V (.cls k)} (g : QThm S (ex fun φ => Same (.cls k) Y φ)) : QThm S (iff (symEq X Y) (.all fun θ => iff (X (Arg.app k θ)) (Y (Arg.app k θ)))) :=
  have l (a b : V k.ty → QF V) (f : V (Arg.cls k).ty → V k.ty → QF V) : QThm S (imp (ex fun φ => .all fun θ => iff (b θ) (f φ θ))
      (iff (ex fun φ => QF.and (.all fun θ => iff (a θ) (f φ θ)) (.all fun θ => iff (b θ) (f φ θ))) (.all fun θ => iff (a θ) (b θ)))) := byLogic% 1500
  qiffTrans (eq_any hS X Y) (QThm.mp g (l _ _ _))
theorem eq_rel (hS : Low false S) {X Y : Sym V (.rel k l)} (g : QThm S (ex fun φ => Same (.rel k l) X φ)) :
    QThm S (iff (symEq X Y) (.all fun θ => .all fun η => iff (X (Arg.app k θ) (Arg.app l η)) (Y (Arg.app k θ) (Arg.app l η)))) :=
  have l (a b : V k.ty → V l.ty → QF V) (f : V (Arg.rel k l).ty → V k.ty → V l.ty → QF V) : QThm S (imp (ex fun φ => .all fun θ => .all fun η => iff (a θ η) (f φ θ η))
      (iff (ex fun φ => QF.and (.all fun θ => .all fun η => iff (a θ η) (f φ θ η)) (.all fun θ => .all fun η => iff (b θ η) (f φ θ η))) (.all fun θ => .all fun η => iff (a θ η) (b θ η)))) := byLogic% 1500
  qiffTrans (eq_any hS X Y) (QThm.mp g (l _ _ _))
theorem eq_rel' (hS : Low false S) {X Y : Sym V (.rel k l)} (g : QThm S (ex fun φ => Same (.rel k l) Y φ)) :
    QThm S (iff (symEq X Y) (.all fun θ => .all fun η => iff (X (Arg.app k θ) (Arg.app l η)) (Y (Arg.app k θ) (Arg.app l η)))) :=
  have l (a b : V k.ty → V l.ty → QF V) (f : V (Arg.rel k l).ty → V k.ty → V l.ty → QF V) : QThm S (imp (ex fun φ => .all fun θ => .all fun η => iff (b θ η) (f φ θ η))
      (iff (ex fun φ => QF.and (.all fun θ => .all fun η => iff (a θ η) (f φ θ η)) (.all fun θ => .all fun η => iff (b θ η) (f φ θ η))) (.all fun θ => .all fun η => iff (a θ η) (b θ η)))) := byLogic% 1500
  qiffTrans (eq_any hS X Y) (QThm.mp g (l _ _ _))
/-! ## Descriptions of a class or relation -/
section
variable [Fun k] {Φ G : Sym V k → QF V} {X : Sym V k}
theorem same_letters (hS : Low false S) (θ χ : V k.ty) : QThm S (iff (symEq (Arg.app k θ) (Arg.app k χ)) (Same k (Arg.app k θ) χ)) :=
  have l (E : V k.ty → V k.ty → QF V) : QThm S (imp (.all fun θ => E θ θ) (imp (.all fun θ => .all fun χ => imp (E θ χ) (E χ θ))
      (imp (.all fun ζ => .all fun θ => .all fun χ => imp (E ζ θ) (imp (E θ χ) (E ζ χ))) (iff (ex fun φ => QF.and (E θ φ) (E χ φ)) (E θ χ))))) := byLogic% 1500
  qiffTrans (eq_any hS _ _) (QThm.mp (q10_11 fun ζ => q11_11 fun θ χ => Fun.trans (Arg.app k ζ) θ χ) (QThm.mp (q11_11 Fun.symm) (QThm.mp (q10_11 Fun.refl) (l fun θ χ => Same k (Arg.app k θ) χ))))
end
end AnyKind
end WithoutRed
end PM

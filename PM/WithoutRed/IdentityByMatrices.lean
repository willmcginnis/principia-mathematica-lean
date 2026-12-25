import PM.WithoutRed.AllTypesKinds
/-!
  Identity of classes and of relations, by matrices alone.

  PM's identity of classes is ✱13·01 between functions that give them, "(φ) : φ!x . ⊃ . φ!y" with ẑ(ψz) and ẑ(χz) eliminated (✱20·01, ✱20·08). By ✱20·15 it
  is formal equivalence, `ψx . ≡ₓ . χx : ≡ : ẑ(ψz) = ẑ(χz)`; the library's proof of that uses ✱12·1 (`q20_15`). If the first of the two is given by a predicative function, this holds
  without ✱12·1 and ✱12·11, for classes and for relations, whatever the kind of the members: classes, relations, classes of relations (`eq_coext`,
  `eq_coext2`). The comprehension used is that for matrices, at the function that φ!x is of φ!. It is formal equivalence of the defining functions, and not
  `X ∈ α . ≡_X . X ∈ β` (✱20·31): if α is given and empty, and β is not given, then nothing is a member of β, so the memberships agree, and α and β need not be identical.

  Two given classes of things of any kind that belong to the same given classes of classes have formally equivalent defining functions (`same_classes`). It is assumed that they
  belong to the same ones, ≡; from ⊃ alone, that each to which the one belongs has the other for a member, we prove only that the one is contained in the
  other (`sub_of_classes`). Whether the converse inclusion follows is not settled here.

  Nothing here is asserted for all types, and PM/WithoutRed/AllTypesByOrder.lean does not use it.
-/
namespace PM
namespace WithoutRed
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg}

/-- the defining functions of α and β are formally equivalent, αX ≡ βX for every X of the kind k that is given -/
abbrev Coext (α β : Sym V (.cls k)) : QF V := symAll fun X => iff (α X) (β X)
/-- the same for relations -/
abbrev Coext2 (R T : Sym V (.rel k l)) : QF V := symAll fun X => symAll fun Y => iff (R X Y) (T X Y)
/-- f{X} depends on f by formal equivalence only. -/
theorem el_congr : (u : Arg) → (X : Sym V u) → (f g : V u.ty → QF V) → QThm S (imp (fiff f g) (iff (Arg.el u X f) (Arg.el u X g)))
  | .ind _, x, f, g => q10_1 (fun x => iff (f x) (g x)) x
  | .cls k, X, f, g => qimpIffTransL (Arg.isCls k X f) (qimpIffTransR (ex_congr fun φ => and_congr' (imp_refl' _ _) (q10_1 (fun x => iff (f x) (g x)) φ))
      (qiffSymm (Arg.isCls k X g)))
  | .rel k l, X, f, g => qimpIffTransL (Arg.isRel k l X f) (qimpIffTransR (ex_congr fun φ => and_congr' (imp_refl' _ _) (q10_1 (fun x => iff (f x) (g x)) φ))
      (qiffSymm (Arg.isRel k l X g)))

/-- Coextension is an equivalence. -/
theorem coext_equiv : Sym.Equiv S (Coext (V := V) (k := k)) := Sym.equiv_fiff fun (α : Sym V (.cls k)) χ => α (Arg.app k χ)
theorem coext2_equiv : Sym.Equiv S (Coext2 (V := V) (k := k) (l := l)) := Sym.equiv_fiff2 fun (R : Sym V (.rel k l)) χ η => R (Arg.app k χ) (Arg.app l η)

/-! ## = is formal equivalence -/
section Eq
variable {τ : Ty} {A : Type} (Q : A → A → QF V) (p : V τ → A)
/-- the logic of it, for things eliminated by f{X} . ≡ . (∃φ) . X ≡ φ! . fφ -/
theorem eq_of (el : A → (V τ → QF V) → QF V) (hel : ∀ X f, QThm S (iff (el X f) (ex fun φ => QF.and (Q X (p φ)) (f φ))))
    (hQ : Sym.Equiv S Q)
    (leib : ∀ φ θ, QThm S (imp (ident φ θ) (Q (p φ) (p θ)))) (X Y : A) (hX : QThm S (ex fun φ => Q X (p φ))) :
    QThm S (iff (el X fun φ => el Y fun θ => ident φ θ) (Q X Y)) :=
  have e : QThm S (iff (el X fun φ => el Y fun θ => ident φ θ) (ex fun φ => QF.and (Q X (p φ)) (ex fun θ => QF.and (Q Y (p θ)) (ident φ θ)))) :=
    qiffTrans (hel X _) (q10_11_281 fun _ => iff_neg' (iff_or' (iff_refl' _) (iff_neg' (hel Y _))))
  have trans X Y Z : QThm S (imp (Q X Y) (imp (Q Y Z) (Q X Z))) := QThm.mp (hQ.trans X Y Z) (QL.t3_3 _ _ _)
  have r φ θ : QThm S (imp (Q X (p φ)) (imp (QF.and (Q Y (p θ)) (ident φ θ)) (Q X Y))) :=
    QThm.mp (qandI (qandI (leib φ θ) (trans X (p φ) (p θ))) (qandI (hQ.symm Y (p θ)) (trans X (p θ) Y))) (chain _ _ _ _ _ _ _)
  have l φ : QThm S (imp (Q X (p φ)) (imp (Q X Y) (ex fun φ => QF.and (Q X (p φ)) (ex fun θ => QF.and (Q Y (p θ)) (ident φ θ))))) :=
    have k : QThm S (imp (Q X (p φ)) (imp (Q X Y) (QF.and (Q X (p φ)) (ex fun θ => QF.and (Q Y (p θ)) (ident φ θ))))) :=
      QThm.mp (qandI (qandI (hQ.symm X Y) (trans Y X (p φ))) (qandI (q13_15 φ) (q10_24 (fun θ => QF.and (Q Y (p θ)) (ident φ θ)) φ))) (wit _ _ _ _ _ _)
    qimpImpTransR k (q10_24 (fun φ => QF.and (Q X (p φ)) (ex fun θ => QF.and (Q Y (p θ)) (ident φ θ))) φ)
  qiffTrans e (qiffI
    (QThm.mp (q10_11 fun φ => QThm.mp (qsyl (q10_11_21 (r φ)) (qiffMp (q10_23 _ _))) (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _)))
    (ex_use hX l))
where
  chain (i a b c d e s : QF V) : QThm S (imp (QF.and (QF.and (imp i b) (imp a (imp b c))) (QF.and (imp d e) (imp c (imp e s)))) (imp a (imp (QF.and d i) s))) := byLogic% 20000
  wit (a b c d i e : QF V) : QThm S (imp (QF.and (QF.and (imp b c) (imp c (imp a d))) (QF.and i (imp (QF.and d i) e))) (imp a (imp b (QF.and a e)))) := byLogic% 20000
end Eq
/-- **= is coextension**, for classes of things of any kind, α being given: ✱20·15 with comprehension for matrices, and without ✱12·1. -/
theorem eq_coext (hS : Low false S) (α β : Sym V (.cls k)) (h : QThm S (ex fun φ => Coext α (Arg.app (.cls k) φ))) :
    QThm S (iff (symEq α β) (Coext α β)) :=
  eq_of (Q := Coext) (p := Arg.app (.cls k)) (Arg.el (.cls k)) (Arg.isCls k) coext_equiv
    (fun φ θ => q10_11_21 fun χ => qsyl (fiff_of_leib1 hS φ θ) (el_congr k (Arg.app k χ) (fun x => .app1 φ x) fun x => .app1 θ x)) α β h
theorem fiff_of_leib2 (hS : Low false S) {a b : Ty} (φ θ : V (Ty.pred2 a b)) :
    QThm S (imp (ident φ θ) (fiff2 (fun x y => .app2 φ x y) fun x y => .app2 θ x y)) :=
  q10_11_21 fun z => q10_11_21 fun w => iff_of_imp (mono_rep (fun x => .app2 x z w) (rep1_built hS _ (.arg2 z w)) φ θ)
    (mono_rep_neg (fun x => .app2 x z w) (rep1_built hS _ (.neg (.arg2 z w))) φ θ)
/-- For relations of things of any two kinds: ✱21·15. -/
theorem eq_coext2 (hS : Low false S) (R T : Sym V (.rel k l)) (h : QThm S (ex fun φ => Coext2 R (Arg.app (.rel k l) φ))) :
    QThm S (iff (symEq R T) (Coext2 R T)) :=
  eq_of (Q := Coext2) (p := Arg.app (.rel k l)) (Arg.el (.rel k l)) (Arg.isRel k l) coext2_equiv
    (fun φ θ => q10_11_21 fun χ => q10_11_21 fun η =>
      qsyl (fiff_of_leib2 hS φ θ) (qsyl (q10_11_27 fun x => el_congr l (Arg.app l η) (fun y => .app2 φ x y) fun y => .app2 θ x y)
        (el_congr k (Arg.app k χ) (fun x => Arg.el l (Arg.app l η) fun y => .app2 φ x y) fun x => Arg.el l (Arg.app l η) fun y => .app2 θ x y))) R T h

/-! ## The given classes tell the given classes apart -/
/-- f{X} gives a c that f holds of, and what holds of c as an argument holds of X. -/
theorem el_witness : (u : Arg) → (X : Sym V u) → (f g : V u.ty → QF V) →
    QThm S (imp (Arg.el u X f) (ex fun c => QF.and (f c) (imp (Arg.el u (Arg.app u c) g) (Arg.el u X g))))
  | .ind _, x, f, g => qsyl (QThm.mp (qandI (QL.t2_08 (f x)) (QThm.mp (QL.t2_08 (g x)) (QL.t2_02 _ _))) (QL.t3_43 _ _ _))
      (q10_24 (fun c => QF.and (f c) (imp (g c) (g x))) x)
  | .cls k, X, f, g => step (hQ := coext_equiv (k := k)) (Arg.isCls k) X f g
  | .rel k l, X, f, g => step (hQ := coext2_equiv (k := k) (l := l)) (Arg.isRel k l) X f g
where
  step {τ : Ty} {A : Type} {Q : A → A → QF V} {p : V τ → A} {el : A → (V τ → QF V) → QF V} {hQ : Sym.Equiv S Q}
      (hel : ∀ X f, QThm S (iff (el X f) (ex fun φ => QF.and (Q X (p φ)) (f φ)))) (X : A) (f g : V τ → QF V) :
      QThm S (imp (el X f) (ex fun c => QF.and (f c) (imp (el (p c) g) (el X g)))) :=
    have k φ : QThm S (imp (Q X (p φ)) (imp (el (p φ) g) (el X g))) :=
      have k1 θ : QThm S (imp (Q X (p φ)) (imp (QF.and (Q (p φ) (p θ)) (g θ)) (QF.and (Q X (p θ)) (g θ)))) := QThm.mp (hQ.trans X (p φ) (p θ)) (carry _ _ _ _)
      have k2 := qsyl (q10_11_21 k1) (q10_28 _ _)
      QThm.mp (qandI (qandI (qiffMp (hel (p φ) g)) (qiffMpr (hel X g))) k2) (through _ _ _ _ _)
    qsyl (qiffMp (hel X f)) (q10_11_28 fun φ => qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (k φ)))
  carry (a b c g : QF V) : QThm S (imp (imp (QF.and a b) c) (imp a (imp (QF.and b g) (QF.and c g)))) := byLogic% 20000
  through (p p' q q' e : QF V) : QThm S (imp (QF.and (QF.and (imp p p') (imp q' q)) (imp e (imp p' q'))) (imp e (imp p q))) := byLogic% 20000
/-- If φ! belongs to no given class to which θ! does not belong, then φ! ⊂ θ!. For φ!c says that φ! belongs to the class of the functions that are true of
    c, and this is given by a matrix. -/
theorem sub_of_classes (hS : Low false S) (φ θ : V (Arg.cls k).ty) :
    QThm S (imp (.all fun Φ : V (Arg.cls (.cls k)).ty => imp (Arg.app (.cls (.cls k)) Φ (Arg.app (.cls k) φ)) (Arg.app (.cls (.cls k)) Φ (Arg.app (.cls k) θ)))
      (symAll fun X : Sym V k => imp (Arg.app (.cls k) φ X) (Arg.app (.cls k) θ X))) :=
  let In (Φ : V (Arg.cls (.cls k)).ty) (φ : V (Arg.cls k).ty) : QF V := Arg.app (.cls (.cls k)) Φ (Arg.app (.cls k) φ)
  let H : QF V := .all fun Φ => imp (In Φ φ) (In Φ θ)
  let At (θ : V (Arg.cls k).ty) (c : V k.ty) : QF V := Arg.app (.cls k) θ (Arg.app k c)
  have one (c : V k.ty) : QThm S (imp H (imp (.app1 φ c) (At θ c))) :=
    ex_use (rep1_built hS (fun φ : V (Arg.cls k).ty => .app1 φ c) (.arg1 c)) fun Φ =>
      let R : QF V := fiff (fun φ : V (Arg.cls k).ty => .app1 φ c) fun φ => .app1 Φ φ
      have at_ θ : QThm S (imp R (iff (.app1 θ c) (.app1 Φ θ))) := q10_1 (fun θ => iff (.app1 θ c) (.app1 Φ θ)) θ
      have back : QThm S (imp R (imp (In Φ θ) (At θ c))) :=
        qimpImpTransL (qiffMp (Arg.isCls k (Arg.app (.cls k) θ) fun θ => .app1 Φ θ)) (logic.ex_under fun θ' =>
          QThm.mp (qandI (at_ θ') (qandI (el_of_letter k c fun x => .app1 θ' x) (q10_1 (fun c => iff (At θ c) (At θ' c)) c))) (down _ _ _ _ _ _))
      QThm.mp (qandI (qandI (at_ φ) back) (qandI (el_of_letter (.cls k) φ fun φ => .app1 Φ φ) (q10_1 (fun Φ => imp (In Φ φ) (In Φ θ)) Φ))) (join _ _ _ _ _ _ _)
  q10_11_21 fun χ => qimpImpTransL (el_witness k (Arg.app k χ) (fun x => .app1 φ x) fun x => .app1 θ x)
    (logic.ex_under fun c => QThm.mp (one c) (last _ _ _ _))
where
  qimpImpTransL {e p q r : QF V} (h : QThm S (imp p q)) (k : QThm S (imp e (imp q r))) : QThm S (imp e (imp p r)) := qsyl k (QThm.mp h (QL.t2_06 _ _ _))
  down (r t u h q h' : QF V) : QThm S (imp (QF.and (imp r (iff t u)) (QF.and (imp t h') (imp q (iff h h')))) (imp r (imp (QF.and q u) h))) := byLogic% 20000
  join (r a b i j h t : QF V) : QThm S (imp (QF.and (QF.and (imp r (iff a b)) (imp r (imp j t))) (QF.and (imp b i) (imp h (imp i j)))) (imp r (imp h (imp a t)))) := byLogic% 20000
  last (h a t x : QF V) : QThm S (imp (imp h (imp a t)) (imp h (imp (QF.and a (imp t x)) x))) := byLogic% 20000
/-- **The given classes of classes tell the given classes apart**: if φ! and θ! belong to the same of them, their defining functions are formally equivalent. -/
theorem same_classes (hS : Low false S) (φ θ : V (Arg.cls k).ty) :
    QThm S (imp (.all fun Φ : V (Arg.cls (.cls k)).ty => iff (Arg.app (.cls (.cls k)) Φ (Arg.app (.cls k) φ)) (Arg.app (.cls (.cls k)) Φ (Arg.app (.cls k) θ)))
      (Coext (Arg.app (.cls k) φ) (Arg.app (.cls k) θ))) :=
  q10_11_21 fun χ => qcomp (qsyl (qsyl (q10_11_27 fun _ => QL.t3_26 _ _) (sub_of_classes hS φ θ)) (q10_1 _ χ))
    (qsyl (qsyl (q10_11_27 fun _ => QL.t3_27 _ _) (sub_of_classes hS θ φ)) (q10_1 _ χ))
end WithoutRed
end PM

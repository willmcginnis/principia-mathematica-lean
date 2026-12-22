import PM.MixedRelations
/-!
  Classes, relations and descriptions for arguments of any kind.

  PM's propositions about relations are proved for relations between terms, and are then used for relations between
  classes, relations of a class to a term, and so on. In Lean each such case is a proposition of its own.
  PM/MixedRelations.lean has the definitions for five kinds of pair and proves propositions about them for ✱32 to ✱35.
  ✱37 uses more: ✱37·6 to ✱37·68 for R⃗ and R⃖ and for R_∈. This file proves what is needed once, for every kind of
  argument that has the laws below.

  A kind of argument is given by two Lean functions. A symbol X of the kind (an individual, a class ẑ(ψz), a class of
  classes, a relation) is an element of a Lean type `A`; `p φ : A` is the one that a predicative φ! gives, and
  `el X f` is f{X}, the expression that PM's definition of the symbol gives (✱20·01, ✱20·08, ✱21·01, ✱21·08):
    individuals            x             `el x f` is fx
    classes                ẑ(ψz)         `cls`      (✱20·01)
    classes of classes     α̂(ψα)         `clsCls`   (✱20·08)
    relations              x̂ŷψ(x, y)     `rel`      (✱21·01), and `relCI`, `relCC`, `relIC` (✱21·08)
  Apparent letters of the kind range over the φ's, as in PM (✱20·07, ✱21·07). `IsKind` states the laws that the proofs
  use, as propositions about what is derivable in S; `IsCls` and `IsRel` say that one kind is that of the classes, or
  the relations, of others. They are proved here for the kinds in the list (`relIC` in PM/Star37.lean). No rule and no
  primitive is added; a definition here is a macro or, for `IsKind`, `IsCls`, `IsRel` and `Ext`, the name of a premise
  about derivability.

  `red p el X` says that X is identical with something predicative; for a real class or relation between terms it is
  ✱12·1 or ✱12·11, and for a Lean function of a class it is proved where the function is extensional (`IsCls.redOf`,
  `IsRel.redOf`). A statement has this, or extensionality (`Ext`), as a premise where its proof uses it.

  Names: a lemma named after a number is the analogue of that number for the kinds (`s37_6` of ✱37·6, `d30_4` of
  ✱30·4); none is a numbered proposition of PM. The proofs of the analogues of ✱37 take the steps of PM's Dem.s or shorter
  ones: `s37_28` uses y ∈ V and not ✱37·27, `s37_45` does not go through ✱37·43, `s37_65` proves its equivalence as two
  implications, and `s37_35`, `s37_68` and `s37_353` compare the two members at each z where PM first identifies the
  relations (✱34·42, ✱37·13) or uses ✱37·6.
-/
namespace PM
open QF

namespace Kind
variable {V : Ty → Type} {S : Sys V} {τ σ ρ : Ty} {A B C : Type}

/-- X = Y: ✱13·01 with X and Y eliminated, X first. -/
@[reducible] def eq (el : A → (V τ → QF V) → QF V) (X Y : A) : QF V := el X fun φ => el Y fun θ => ident φ θ

/-- What the proofs below use of a kind: f{X} is (∃φ) . X = φ! . fφ (the analogue of ✱20·1 and ✱21·1, with X = φ! for
    the formal equivalence), and = is reflexive for φ!, symmetrical and transitive. -/
def IsKind (S : Sys V) (p : V τ → A) (el : A → (V τ → QF V) → QF V) : Prop :=
  (∀ X f, QThm S (iff (el X f) (QF.ex fun φ => QF.and (eq el X (p φ)) (f φ)))) ∧
    (∀ φ, QThm S (eq el (p φ) (p φ))) ∧
    (∀ X Y, QThm S (imp (eq el X Y) (eq el Y X))) ∧
    ∀ X Y Z, QThm S (imp (QF.and (eq el X Y) (eq el Y Z)) (eq el X Z))
section Laws
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V}
/-- f{X} is (∃φ) . X = φ! . fφ. -/
theorem IsKind.elim (h : IsKind S p el) (X : A) (f : V τ → QF V) :
    QThm S (iff (el X f) (QF.ex fun φ => QF.and (eq el X (p φ)) (f φ))) := h.1 X f
/-- The reflexivity of =, for φ!. -/
theorem IsKind.refl (h : IsKind S p el) (φ : V τ) : QThm S (eq el (p φ) (p φ)) := h.2.1 φ
/-- The symmetry of =. -/
theorem IsKind.symm (h : IsKind S p el) (X Y : A) : QThm S (imp (eq el X Y) (eq el Y X)) := h.2.2.1 X Y
/-- The transitivity of =. -/
theorem IsKind.trans (h : IsKind S p el) (X Y Z : A) :
    QThm S (imp (QF.and (eq el X Y) (eq el Y Z)) (eq el X Z)) := h.2.2.2 X Y Z
end Laws

/-- (∃φ) . X = φ!: X is identical with something given by a predicative function (✱12·1, ✱12·11, ✱20·151). -/
@[reducible] def red (p : V τ → A) (el : A → (V τ → QF V) → QF V) (X : A) : QF V := QF.ex fun φ => eq el X (p φ)

/-- G is extensional: identical X and Y may be put for one another in it (✱13·12, ✱20·18 and ✱21·18 for the kinds they
    are about). -/
def Ext (S : Sys V) (el : A → (V τ → QF V) → QF V) (G : A → QF V) : Prop :=
  ∀ X Y, QThm S (imp (eq el X Y) (iff (G X) (G Y)))

/-! ### steps under a hypothesis -/
theorem qimpAndIffCongr {H A A' B B' : QF V} (h1 : QThm S (imp H (iff A A'))) (h2 : QThm S (imp H (iff B B'))) :
    QThm S (imp H (iff (QF.and A B) (QF.and A' B'))) := qsyl (qcomp h1 h2) (QL.t4_38 _ _ _ _)
/-- ✱10·281 under a hypothesis. -/
theorem qimpEx {H : QF V} {F G : V τ → QF V} (h : ∀ x, QThm S (imp H (iff (F x) (G x)))) :
    QThm S (imp H (iff (QF.ex F) (QF.ex G))) := qsyl (q10_11_21 h) (q10_281 F G)
/-- ✱10·271 under a hypothesis. -/
theorem qimpAll {H : QF V} {F G : V τ → QF V} (h : ∀ x, QThm S (imp H (iff (F x) (G x)))) :
    QThm S (imp H (iff (.all F) (.all G))) := qsyl (q10_11_21 h) (q10_271 F G)
/-- An asserted equivalence, under a hypothesis (Simp). -/
theorem qimpOf {H A B : QF V} (h : QThm S (iff A B)) : QThm S (imp H (iff A B)) := QThm.mp h (QL.t2_02 _ _)

section OneKind
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V}

/-- The analogue of ✱20·22 as an equivalence: X = Y . ⊃ : X = Z . ≡ . Y = Z. -/
theorem IsKind.congrL (h : IsKind S p el) (X Y Z : A) : QThm S (imp (eq el X Y) (iff (eq el X Z) (eq el Y Z))) :=
  qcomp (qsyl (h.symm X Y) (QThm.mp (h.trans Y X Z) (QL.t3_3 _ _ _))) (QThm.mp (h.trans X Y Z) (QL.t3_3 _ _ _))

/-- X = Y . ⊃ : Z = X . ≡ . Z = Y. -/
theorem IsKind.congrR (h : IsKind S p el) (X Y Z : A) : QThm S (imp (eq el X Y) (iff (eq el Z X) (eq el Z Y))) :=
  qcomp (QThm.mp (QThm.mp (h.trans Z X Y) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _))
    (qsyl (h.symm X Y) (QThm.mp (QThm.mp (h.trans Z Y X) (QL.t3_3 _ _ _)) (QL.t2_04 _ _ _)))

/-! ### extensional expressions -/
theorem ext_const (r : QF V) : Ext S el fun _ => r := fun _ _ => qimpOf (QL.t4_2 r)
/-- A product of two extensional expressions is extensional, -/
theorem ext_and {F G : A → QF V} (hF : Ext S el F) (hG : Ext S el G) : Ext S el fun X => QF.and (F X) (G X) :=
  fun X Y => qimpAndIffCongr (hF X Y) (hG X Y)
/-- an implication, -/
theorem ext_imp {F G : A → QF V} (hF : Ext S el F) (hG : Ext S el G) : Ext S el fun X => imp (F X) (G X) :=
  fun X Y => qimpImpIffCongr (hF X Y) (hG X Y)
/-- an equivalence, -/
theorem ext_iff {F G : A → QF V} (hF : Ext S el F) (hG : Ext S el G) : Ext S el fun X => iff (F X) (G X) :=
  fun X Y => qimpIffIffCongr (hF X Y) (hG X Y)
/-- (∃x) of extensional expressions, -/
theorem ext_ex {F : V σ → A → QF V} (h : ∀ x, Ext S el (F x)) : Ext S el fun X => QF.ex fun x => F x X :=
  fun X Y => qimpEx fun x => h x X Y
/-- (x) of extensional expressions, -/
theorem ext_all {F : V σ → A → QF V} (h : ∀ x, Ext S el (F x)) : Ext S el fun X => .all fun x => F x X :=
  fun X Y => qimpAll fun x => h x X Y
/-- X = Y as an expression of X, -/
theorem ext_eqL (h : IsKind S p el) (Y : A) : Ext S el fun X => eq el X Y := fun X X' => h.congrL X X' Y
/-- Y = X as an expression of X, -/
theorem ext_eqR (h : IsKind S p el) (Y : A) : Ext S el fun X => eq el Y X := fun X X' => h.congrR X X' Y
/-- and f{X}. -/
theorem ext_el (h : IsKind S p el) (f : V τ → QF V) : Ext S el fun X => el X f := fun X Y =>
  qimpIffTransL (h.elim X f) (qimpIffTransR (qimpEx fun φ => qsyl (h.congrL X Y (p φ)) (QL.t4_36 _ _ (f φ)))
    (qiffSymm (h.elim Y f)))

/-! ### f{X}, and what holds of every φ! -/
theorem IsKind.el_congrH (h : IsKind S p el) (X : A) (f g : V τ → QF V) :
    QThm S (imp (fiff f g) (iff (el X f) (el X g))) :=
  qimpIffTransL (h.elim X f) (qimpIffTransR (qimpEx fun φ => qsyl (q10_1 (fun φ => iff (f φ) (g φ)) φ)
    (qandCongrRImp _ _ _)) (qiffSymm (h.elim X g)))
/-- The same for an asserted equivalence. -/
theorem IsKind.el_congr (h : IsKind S p el) (X : A) {f g : V τ → QF V} (k : ∀ φ, QThm S (iff (f φ) (g φ))) :
    QThm S (iff (el X f) (el X g)) := QThm.mp (q10_11 k) (h.el_congrH X f g)

/-- The analogue of ✱21·54: (∃φ) . X = φ! . G(φ!) . ≡ . GX. -/
theorem ex54 {G : A → QF V} (hG : Ext S el G) {X : A} (hX : QThm S (red p el X)) :
    QThm S (iff (QF.ex fun φ => QF.and (eq el X (p φ)) (G (p φ))) (G X)) :=
  qiffTrans (q10_11_281 fun φ => qiffSymm (QThm.mp (hG X (p φ)) (qiffMp (QL.t5_32 _ _ _))))
    (qiffTrans (qex_and_perm _ (G X)) (qand_true_left hX))
/-- f{X} for the context G(φ!). -/
theorem IsKind.el_at (h : IsKind S p el) {G : A → QF V} (hG : Ext S el G) {X : A} (hX : QThm S (red p el X)) :
    QThm S (iff (el X fun φ => G (p φ)) (G X)) := qiffTrans (h.elim X _) (ex54 hG hX)
/-- φ! is some predicative φ!. -/
theorem IsKind.red_p (h : IsKind S p el) (φ : V τ) : QThm S (red p el (p φ)) :=
  QThm.mp (h.refl φ) (q10_24 (fun θ => eq el (p φ) (p θ)) φ)
/-- X = X, for an X that is some φ! (✱20·2, ✱21·2). -/
theorem IsKind.reflX (h : IsKind S p el) {X : A} (hX : QThm S (red p el X)) : QThm S (eq el X X) :=
  QThm.mp hX (QThm.mp (q10_11 fun φ => qsyl (qcomp (QL.t2_08 _) (h.symm X (p φ))) (h.trans X (p φ) X))
    (qiffMp (q10_23 _ _)))
/-- The analogue of ✱10·1 for an apparent X, at a real X that is some φ!. -/
theorem all_at {G : A → QF V} (hG : Ext S el G) {X : A} (hX : QThm S (red p el X)) :
    QThm S (imp (.all fun φ => G (p φ)) (G X)) :=
  QThm.mp hX (QThm.mp (q10_11 fun φ => qsyl (qsyl (hG X (p φ)) (QL.t3_27 _ _))
    (QThm.mp (q10_1 (fun φ => G (p φ)) φ) (QL.t2_06 _ _ _))) (qiffMp (q10_23 _ _)))
/-- The analogue of ✱10·24, likewise. -/
theorem ex_at {G : A → QF V} (hG : Ext S el G) {X : A} (hX : QThm S (red p el X)) :
    QThm S (imp (G X) (QF.ex fun φ => G (p φ))) :=
  QThm.mp hX (QThm.mp (q10_11 fun φ => qsyl (qsyl (hG X (p φ)) (QL.t3_26 _ _))
    (QThm.mp (q10_24 (fun φ => G (p φ)) φ) (QL.t2_05 _ _ _))) (qiffMp (q10_23 _ _)))
/-- f{X} asserts (∃φ) . X = φ!. -/
theorem IsKind.el_red (h : IsKind S p el) (X : A) (f : V τ → QF V) : QThm S (imp (el X f) (red p el X)) :=
  qsyl (qiffMp (h.elim X f)) (qsyl (q10_5 (fun φ => eq el X (p φ)) f) (QL.t3_26 _ _))
/-- The analogue of ✱20·25, ✱13·183. -/
theorem IsKind.s183 (h : IsKind S p el) {X : A} (hX : QThm S (red p el X)) (Y : A) :
    QThm S (iff (.all fun φ => iff (eq el (p φ) X) (eq el (p φ) Y)) (eq el X Y)) :=
  qiffI (qsyl (all_at (ext_iff (ext_eqL h X) (ext_eqL h Y)) hX)
      (qsyl (QL.t3_26 _ _) (QThm.mp (h.reflX hX) (QL.t2_27 _ _))))
    (q10_11_21 fun φ => h.congrR X Y (p φ))
end OneKind

/-! ### descriptions -/
section Desc
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V} {Φ Φ' : A → QF V}

/-- `[(ιX)(ΦX)] . G(ιX)(ΦX)`: ✱14·01, with ✱20·072 and ✱21·072. -/
@[reducible] def desc (p : V τ → A) (el : A → (V τ → QF V) → QF V) (Φ G : A → QF V) : QF V :=
  QF.ex fun θ => QF.and (.all fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) (G (p θ))
/-- `E!(ιX)(ΦX)`: ✱14·02. -/
@[reducible] def exists1 (p : V τ → A) (el : A → (V τ → QF V) → QF V) (Φ : A → QF V) : QF V :=
  QF.ex fun θ => .all fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))

/-- The analogue of ✱14·21. -/
theorem descE (G : A → QF V) : QThm S (imp (desc p el Φ G) (exists1 p el Φ)) :=
  qsyl (q10_5 (fun θ => .all fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) fun θ => G (p θ)) (QL.t3_26 _ _)

/-- When ΦX is X = X₀: G(ιX)(ΦX) for any G. -/
theorem IsKind.descAny (h : IsKind S p el) {X : A} (hX : QThm S (red p el X))
    (k : ∀ χ, QThm S (iff (Φ (p χ)) (eq el (p χ) X))) (G : A → QF V) :
    QThm S (iff (desc p el Φ G) (QF.ex fun θ => QF.and (eq el X (p θ)) (G (p θ)))) :=
  q10_11_281 fun θ => qandCongrL _ (qiffTrans (q10_11_271 fun χ => QThm.mp (k χ) (QL.t4_86 _ _ _)) (h.s183 hX (p θ)))
/-- The same for an extensional G: G(ιX)(ΦX) . ≡ . GX₀. -/
theorem IsKind.descAt (h : IsKind S p el) {X : A} (hX : QThm S (red p el X))
    (k : ∀ χ, QThm S (iff (Φ (p χ)) (eq el (p χ) X))) {G : A → QF V} (hG : Ext S el G) :
    QThm S (iff (desc p el Φ G) (G X)) := qiffTrans (h.descAny hX k G) (ex54 hG hX)
/-- The same as an identity: (ιX)(ΦX) = X₀. -/
theorem IsKind.descIs (h : IsKind S p el) {X : A} (hX : QThm S (red p el X))
    (k : ∀ χ, QThm S (iff (Φ (p χ)) (eq el (p χ) X))) : QThm S (desc p el Φ fun T => eq el T X) :=
  QThm.mp (h.reflX hX) (qiffMpr (h.descAt hX k (ext_eqL h X)))
/-- The analogue of ✱30·4. -/
theorem IsKind.d30_4 (h : IsKind S p el) (hΦ : Ext S el Φ) {X : A} (hX : QThm S (red p el X)) :
    QThm S (imp (exists1 p el Φ) (iff (desc p el Φ fun T => eq el X T) (Φ X))) :=
  -- (∃θ) : Φχ ≡ χ = θ : X = θ . ≡ . ΦX under the hypothesis
  have k : ∀ θ, QThm S (imp (.all fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) (iff (Φ X) (eq el X (p θ)))) := fun θ =>
    all_at (ext_iff hΦ (ext_eqL h (p θ))) hX
  have a : QThm S (iff (desc p el Φ fun T => eq el X T)
      (QF.and (exists1 p el Φ) (Φ X))) :=
    qiffTrans (q10_11_281 fun θ => qiffSymm (QThm.mp (k θ) (qiffMp (QL.t5_32 _ _ _)))) (qex_and_perm _ (Φ X))
  qcomp (QThm.mp (qsyl (qiffMp a) (QL.t3_27 _ _)) (QL.t2_02 _ _)) (QThm.mp (qiffMpr a) (QL.t3_3 _ _ _))
/-- ✱30·3: `X = (ιX)(ΦX) . ≡ : ΦY . ≡_Y . Y = X` -/
theorem IsKind.descEq (h : IsKind S p el) (Φ : A → QF V) {X : A} (hX : QThm S (red p el X)) :
    QThm S (iff (desc p el Φ fun T => eq el X T) (.all fun χ => iff (Φ (p χ)) (eq el (p χ) X))) :=
  qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (ex54 (G := fun T => .all fun χ => iff (Φ (p χ)) (eq el (p χ) T))
    (ext_all fun χ => ext_iff (ext_const _) (ext_eqR h (p χ))) hX)
/-- From `H θ . ⊃ : A θ . ≡ . B` for every θ: `(∃θ) . H θ . ⊃ : (∃θ) . H θ . A θ . ≡ . B`. -/
theorem qexUnder {H F : V σ → QF V} {G : QF V} (k : ∀ θ, QThm S (imp (H θ) (iff (F θ) G))) :
    QThm S (imp (QF.ex H) (iff (QF.ex fun θ => QF.and (H θ) (F θ)) G)) :=
  have a : QThm S (iff (QF.ex fun θ => QF.and (H θ) (F θ)) (QF.and (QF.ex H) G)) :=
    qiffTrans (q10_11_281 fun θ => QThm.mp (k θ) (qiffMp (QL.t5_32 _ _ _))) (qex_and_perm _ G)
  qcomp (QThm.mp (qsyl (qiffMp a) (QL.t3_27 _ _)) (QL.t2_02 _ _)) (QThm.mp (qiffMpr a) (QL.t3_3 _ _ _))

/-- ✱13·191 for an extensional ψ. -/
theorem IsKind.s191 (h : IsKind S p el) {ψ : A → QF V} (hψ : Ext S el ψ) {X : A} (hX : QThm S (red p el X)) :
    QThm S (iff (.all fun χ => imp (eq el (p χ) X) (ψ (p χ))) (ψ X)) :=
  qiffI (qsyl (all_at (ext_imp (ext_eqL h X) hψ) hX) (QThm.mp (h.reflX hX) (QL.t2_27 _ _)))
    (q10_11_21 fun χ => QThm.mp (qsyl (hψ (p χ) X) (QL.t3_27 _ _)) (QL.t2_04 _ _ _))

/-- ✱30·33 (second part): `E!(ιX)(ΦX) . ⊃ : ψ(ιX)(ΦX) . ≡ : ΦX . ⊃_X . ψX`, ψ extensional. -/
theorem IsKind.d30_33_all (h : IsKind S p el) {ψ : A → QF V} (hψ : Ext S el ψ) :
    QThm S (imp (exists1 p el Φ) (iff (desc p el Φ ψ) (.all fun χ => imp (Φ (p χ)) (ψ (p χ))))) :=
  qexUnder fun θ => qimpIffSymm (qimpIffTransR
    (qimpAll fun χ => qsyl (q10_1 (fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) χ) (QL.t4_84 _ _ _))
    (h.s191 hψ (h.red_p θ)))

/-- ✱30·33 (first part): `E!(ιX)(ΦX) . ⊃ : ψ(ιX)(ΦX) . ≡ . (∃X) . ΦX . ψX`, for any ψ. -/
theorem IsKind.d30_33 (h : IsKind S p el) (ψ : A → QF V) :
    QThm S (imp (exists1 p el Φ) (iff (desc p el Φ ψ) (QF.ex fun χ => QF.and (Φ (p χ)) (ψ (p χ))))) :=
  let G : A → QF V := fun X => .all fun η => iff (Φ (p η)) (eq el (p η) X)
  have hG : Ext S el G := ext_all fun η => ext_iff (ext_const _) (ext_eqR h (p η))
  have at1 : ∀ θ χ, QThm S (imp (G (p θ)) (iff (Φ (p χ)) (eq el (p χ) (p θ)))) := fun θ χ =>
    q10_1 (fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) χ
  have a : QThm S (imp (desc p el Φ ψ) (QF.ex fun χ => QF.and (Φ (p χ)) (ψ (p χ)))) :=
    q10_11_28 fun θ => QThm.mp (qsyl (at1 θ θ) (qsyl (QL.t3_27 _ _) (QThm.mp (h.refl θ) (QL.t2_27 _ _))))
        (QL.t3_45 _ _ _)
  have b1 : ∀ θ χ, QThm S (imp (QF.and (G (p θ)) (Φ (p χ))) (G (p χ))) := fun θ χ =>
    qimpMpH (QL.t3_26 _ _) (qsyl (qsyl (QThm.mp (qsyl (at1 θ χ) (QL.t3_26 _ _)) (QL.t3_31 _ _ _))
      (hG (p χ) (p θ))) (QL.t3_27 _ _))
  have b : QThm S (imp (exists1 p el Φ) (imp (QF.ex fun χ => QF.and (Φ (p χ)) (ψ (p χ))) (desc p el Φ ψ))) :=
    QThm.mp (q10_11 fun θ => qsyl (q10_11_21 fun χ => QThm.mp
        (qsyl (qcomp (qsyl (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (b1 θ χ))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (q10_24 (fun χ => QF.and (G (p χ)) (ψ (p χ))) χ))
        (QL.t3_3 _ _ _)) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _))
  qcomp (QThm.mp a (QL.t2_02 _ _)) b

/-- (∃θ) . Hθ . (∃η) . Kθη . ⊃ . C from Hθ . Kθη . ⊃ . C. -/
theorem qex2Elim {H : V σ → QF V} {K : V σ → V ρ → QF V} {G : QF V}
    (k : ∀ θ η, QThm S (imp (QF.and (H θ) (K θ η)) G)) :
    QThm S (imp (QF.ex fun θ => QF.and (H θ) (QF.ex (K θ))) G) :=
  QThm.mp (q10_11 fun θ => QThm.mp (qsyl (q10_11_21 fun η => QThm.mp (k θ η) (QL.t3_3 _ _ _)) (qiffMp (q10_23 _ _)))
    (QL.t3_31 _ _ _)) (qiffMp (q10_23 _ _))

/-- `(ιX)(ΦX) = (ιX)(Φ'X) . ⊃ : ΦX . ≡ . Φ'X`: the analogue of ✱14·27 from right to left, at one X. E!(ιX)(ΦX), the
    hypothesis of ✱14·27, is not needed here, since the identity gives it. -/
theorem IsKind.descEqGives (h : IsKind S p el) (χ : V τ) :
    QThm S (imp (desc p el Φ fun T => desc p el Φ' fun U => eq el T U) (iff (Φ (p χ)) (Φ' (p χ)))) :=
  qex2Elim fun θ η =>
    let H : QF V := QF.and (.all fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ)))
      (QF.and (.all fun χ => iff (Φ' (p χ)) (eq el (p χ) (p η))) (eq el (p θ) (p η)))
    show QThm S (imp H (iff (Φ (p χ)) (Φ' (p χ)))) from
    calc Φ (p χ)
        ≡[H] eq el (p χ) (p θ) := qsyl (QL.t3_26 _ _) (q10_1 (fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) χ)
      _ ≡[H] eq el (p χ) (p η) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (h.congrR (p θ) (p η) (p χ))
      _ ≡[H] Φ' (p χ) := qimpIffSymm (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (q10_1 (fun χ => iff (Φ' (p χ)) (eq el (p χ) (p η))) χ))
/-- `(ιX)(ΦX) = (ιX)(Φ'X) . ⊃ . E!(ιX)(Φ'X)`. -/
theorem descEqEx2 : QThm S (imp (desc p el Φ fun T => desc p el Φ' fun U => eq el T U) (exists1 p el Φ')) :=
  QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (descE _)) (qiffMp (q10_23 _ _))
/-- The analogue of ✱14·201: `E!(ιX)(ΦX) . ⊃ . (∃X) . ΦX`. -/
theorem IsKind.exOf (h : IsKind S p el) : QThm S (imp (exists1 p el Φ) (QF.ex fun χ => Φ (p χ))) :=
  q10_11_28 fun θ => qsyl (q10_1 (fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) θ)
    (qsyl (QL.t3_27 _ _) (QThm.mp (h.refl θ) (QL.t2_27 _ _)))
/-- ✱14·272 with an asserted equivalence of the conditions. -/
theorem descCongr (G : A → QF V) (k : ∀ χ, QThm S (iff (Φ (p χ)) (Φ' (p χ)))) :
    QThm S (iff (desc p el Φ G) (desc p el Φ' G)) :=
  q10_11_281 fun _ => qandCongrL _ (q10_11_271 fun χ => QThm.mp (k χ) (QL.t4_86 _ _ _))
/-- `ΦX . ≡_X . X = θ! : ⊃ : G(ιX)(ΦX) . ≡ . G(θ!)`, G extensional. -/
theorem IsKind.descUnder (h : IsKind S p el) {G : A → QF V} (hG : Ext S el G) (θ : V τ) :
    QThm S (imp (.all fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) (iff (desc p el Φ G) (G (p θ)))) :=
  let H : QF V := .all fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))
  show QThm S (imp H (iff (desc p el Φ G) (G (p θ)))) from
  calc desc p el Φ G
      ≡[H] .all (fun χ => imp (Φ (p χ)) (G (p χ))) :=
        qsyl (q10_24 (fun θ => .all fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) θ) (h.d30_33_all hG)
    _ ≡[H] .all (fun χ => imp (eq el (p χ) (p θ)) (G (p χ))) :=
        qimpAll fun χ => qsyl (q10_1 (fun χ => iff (Φ (p χ)) (eq el (p χ) (p θ))) χ) (QL.t4_84 _ _ _)
    _ ≡ G (p θ) := h.s191 hG (h.red_p θ)
/-- X₀ put for a description shown to be X₀, in an extensional expression (as `qdescClsAt`). -/
theorem IsKind.descPut (h : IsKind S p el) {X : A} (k : QThm S (desc p el Φ fun T => eq el T X)) {G : A → QF V}
    (hG : Ext S el G) : QThm S (iff (desc p el Φ G) (G X)) :=
  QThm.mp k
      (QThm.mp (q10_11 fun θ => qimpIffTrans (qsyl (QL.t3_26 _ _) (h.descUnder hG θ))
          (qsyl (QL.t3_27 _ _) (hG (p θ) X)))
    (qiffMp (q10_23 _ _)))
/-- `[(ιY)(ΦY)] . X = F(ιY)(ΦY) . ⊃ . X = (ιZ){Z = F(ιY)(ΦY)}`, the inner description with the scope Z = F(ιY)(ΦY). -/
theorem descThru {pB : V σ → B} {elB : B → (V σ → QF V) → QF V} (hB : IsKind S pB elB) (h : IsKind S p el)
    {Φ : B → QF V} {F : B → A} (hF : ∀ X, Ext S elB fun Y => eq el X (F Y)) (θ : V τ) :
    QThm S (imp (desc pB elB Φ fun Y => eq el (p θ) (F Y))
      (desc p el (fun Z => desc pB elB Φ fun Y => eq el Z (F Y)) fun U => eq el (p θ) U)) :=
  QThm.mp (q10_11 fun η =>
    qsyl (q10_11_21 fun χ => qimpIffTrans (qsyl (QL.t3_26 _ _) (hB.descUnder (hF (p χ)) η))
        (qsyl (QL.t3_27 _ _) (qimpIffSymm (h.congrR (p θ) (F (pB η)) (p χ)))))
      (qiffMpr (h.descEq _ (h.red_p θ)))) (qiffMp (q10_23 _ _))
/-- ✱14·271 with an asserted equivalence of the conditions; not used for ✱37. -/
theorem exists1Congr (k : ∀ χ, QThm S (iff (Φ (p χ)) (Φ' (p χ)))) :
    QThm S (iff (exists1 p el Φ) (exists1 p el Φ')) :=
  q10_11_281 fun _ => q10_11_271 fun χ => QThm.mp (k χ) (QL.t4_86 _ _ _)
/-- f(ιX)(ΦX) as an expression of another argument that f has is extensional. -/
theorem ext_desc {F : A → B → QF V} {elB : B → (V σ → QF V) → QF V} (Φ : A → QF V) (h : ∀ θ, Ext S elB (F (p θ))) :
    Ext S elB fun Y => desc p el Φ fun X => F X Y :=
  ext_ex fun θ => ext_and (ext_const _) (h θ)
end Desc

/-! ### the kinds -/
section Kinds
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V}

/-- Individuals: f{x} is fx, and x is some x!. The laws are ✱13·195·15·16·17. -/
theorem isKind_ind [Reducibility S] {a : Ty} : IsKind S (fun x : V a => x) fun x f => f x :=
  ⟨fun x f => qiffSymm (qiffTrans (q10_11_281 fun y => qandCongrL _ (q13_16 x y)) (q13_195 f x)),
    fun x => q13_15 x, fun x y => qiffMp (q13_16 x y), fun x y z => q13_17 x y z⟩

/-- a symbol eliminated as ✱21·08 eliminates one, `Sym.el` -/
theorem isKind_sym [Reducibility S] {q : A → A → QF V} (hq : Sym.Equiv S q) : IsKind S p (Sym.el p q) :=
  have eqE : ∀ X Y, QThm S (iff (Sym.eq p q X Y) (QF.ex fun φ => QF.and (q X (p φ)) (q Y (p φ)))) := fun _ Y =>
    q10_11_281 fun φ => qandCongrR _ (qiffTrans (q10_11_281 fun θ =>
        qiffTrans (QL.t4_3 (q Y (p θ)) (ident φ θ)) (QThm.mp (q13_16 φ θ) (QL.t4_36 _ _ _)))
      (q13_195 (fun θ => q Y (p θ)) φ))
  have qp : ∀ X φ, QThm S (iff (q X (p φ)) (Sym.eq p q X (p φ))) := fun X φ => qiffI
    (qsyl (qsyl (QThm.mp (hq.refl (p φ)) (QL.t3_21 _ _)) (q10_24 (fun χ => QF.and (q X (p χ)) (q (p φ) (p χ))) φ))
      (qiffMpr (eqE X (p φ)))) (Sym.s21_14 hq X (p φ))
  ⟨fun X _ => q10_11_281 fun φ => qandCongrL _ (qp X φ),
    fun φ => Sym.s21_2 hq (Sym.red_p hq φ),
    fun X Y => qiffMp (qiffTrans (eqE X Y) (qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (qiffSymm (eqE Y X)))),
    fun X Y Z =>
      have k : ∀ φ θ, QThm S (imp (QF.and (QF.and (q X (p φ)) (q Y (p φ))) (QF.and (q Y (p θ)) (q Z (p θ))))
          (QF.ex fun φ => QF.and (q X (p φ)) (q Z (p φ)))) := fun φ θ =>
        have e : QThm S (imp (QF.and (q Y (p θ)) (q Z (p θ))) (iff (q Y (p φ)) (q Z (p φ)))) :=
          qimpIffTrans (qsyl (QL.t3_26 _ _) (Sym.congrL hq Y (p θ) (p φ)))
            (qimpIffSymm (qsyl (QL.t3_27 _ _) (Sym.congrL hq Z (p θ) (p φ))))
        qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qimpMpH (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
          (qsyl (QL.t3_27 _ _) (qsyl e (QL.t3_26 _ _))))) (q10_24 (fun φ => QF.and (q X (p φ)) (q Z (p φ))) φ)
      qsyl (qiffMp (qandIffCongr (eqE X Y) (eqE Y Z))) (qsyl (qiffMpr (qex_and_perm _ _)) (qsyl
        (qex2Elim k) (qiffMpr (eqE X Z))))⟩

/-- A symbol whose f{X} is equivalent to that of a kind is a kind. -/
theorem IsKind.congr {el' : A → (V τ → QF V) → QF V} (h : IsKind S p el) (k : ∀ X f, QThm S (iff (el' X f) (el X f))) :
    IsKind S p el' :=
  have e : ∀ X Y, QThm S (iff (eq el' X Y) (eq el X Y)) := fun X Y => qiffTrans (k X _) (h.el_congr X fun _ => k Y _)
  ⟨fun X f => qiffTrans (k X f)
      (qiffTrans (h.elim X f) (q10_11_281 fun φ => qandCongrL _ (qiffSymm (e X (p φ))))),
    fun φ => QThm.mp (h.refl φ) (qiffMpr (e _ _)),
    fun X Y => qsyl (qiffMp (e X Y)) (qsyl (h.symm X Y) (qiffMpr (e Y X))),
    fun X Y Z => qsyl (qiffMp (qandIffCongr (e X Y) (e Y Z))) (qsyl (h.trans X Y Z) (qiffMpr (e X Z)))⟩

/-- φ!X: X eliminated from φ!(…). -/
@[reducible] def app (el : A → (V τ → QF V) → QF V) (φ : V (Ty.pred1 τ)) : A → QF V := fun X => el X fun χ => .app1 φ χ
/-- ✱20·08 at a kind of member: f{X̂(ψX)} . ≡ : (∃φ) : ψX . ≡_X . φ!X : fφ. -/
def IsCls (S : Sys V) (p : V τ → A) (el : A → (V τ → QF V) → QF V)
    (cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V) : Prop :=
  ∀ ψ f, QThm S (iff (cl ψ f) (QF.ex fun φ => QF.and (.all fun θ => iff (ψ (p θ)) (app el φ (p θ))) (f φ)))

/-- The classes of X, given by ✱20·08, are a kind. -/
theorem IsCls.kind [Reducibility S] {cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V} (h : IsCls S p el cl) :
    IsKind S (app el) cl :=
  (isKind_sym (p := app el) (Sym.equiv_fiff fun (ψ : A → QF V) θ => ψ (p θ))).congr h

variable {pB : V σ → B} {elB : B → (V σ → QF V) → QF V}
/-- φ!(X, Y): X and Y eliminated from φ!(…), X with the larger scope. -/
@[reducible] def rapp (el : A → (V τ → QF V) → QF V) (elB : B → (V σ → QF V) → QF V) (φ : V (Ty.pred2 τ σ)) :
    A → B → QF V := fun X Y => el X fun χ => elB Y fun θ => .app2 φ χ θ
/-- ✱21·08 at two kinds of argument: f{X̂Ŷψ(X, Y)} . ≡ : (∃φ) : ψ(X, Y) . ≡_{X,Y} . φ!(X, Y) : fφ. -/
def IsRel (S : Sys V) (p : V τ → A) (el : A → (V τ → QF V) → QF V) (pB : V σ → B) (elB : B → (V σ → QF V) → QF V)
    (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V) : Prop :=
  ∀ Ψ f, QThm S (iff (rl Ψ f) (QF.ex fun φ => QF.and
    (.all fun χ => .all fun θ => iff (Ψ (p χ) (pB θ)) (rapp el elB φ (p χ) (pB θ))) (f φ)))
/-- The relations of X to Y are a kind. -/
theorem IsRel.kind [Reducibility S] {rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V}
    (h : IsRel S p el pB elB rl) : IsKind S (rapp el elB) rl :=
  (isKind_sym (p := rapp el elB) (Sym.equiv_fiff2 fun (Ψ : A → B → QF V) χ θ => Ψ (p χ) (pB θ))).congr h

/-! The kinds used. -/
theorem isCls_cls {a : Ty} : IsCls S (fun x : V a => x) (fun x f => f x) cls := fun _ _ =>
  q10_11_281 fun _ => qandCongrL _ (q10_32 _ _)
/-- Classes of classes. -/
theorem isCls_clsCls {a : Ty} : IsCls S pf cls (clsCls (V := V) (a := a)) := fun _ _ => QL.t4_2 _
/-- Relations of a term to a term. -/
theorem isRel_rel {a b : Ty} : IsRel S (fun x : V a => x) (fun x f => f x) (fun x : V b => x) (fun x f => f x) rel :=
  fun _ _ => q10_11_281 fun _ => qandCongrL _ (qfiff2Symm _ _)
/-- Relations of a class to a term. -/
theorem isRel_relCI {a b : Ty} : IsRel S pf cls (fun x : V b => x) (fun x f => f x) (relCI (V := V) (a := a)) :=
    fun _ _ => QL.t4_2 _
/-- Relations of a class to a class. -/
theorem isRel_relCC {a b : Ty} : IsRel S pf cls pf cls (relCC (V := V) (a := a) (b := b)) := fun _ _ => QL.t4_2 _
/-- ✱21·08 for arguments of any two kinds, `X̂Ŷψ(X, Y)` with the scope f -/
@[reducible] def relOf {τ σ : Ty} {A B : Type} (p : V τ → A) (el : A → (V τ → QF V) → QF V) (pB : V σ → B)
    (elB : B → (V σ → QF V) → QF V) (Ψ : A → B → QF V) (f : V (Ty.pred2 τ σ) → QF V) : QF V :=
  QF.ex fun φ => QF.and (.all fun χ => .all fun θ => iff (Ψ (p χ) (pB θ)) (rapp el elB φ (p χ) (pB θ))) (f φ)
/-- `relOf` gives the relations of any two kinds. -/
theorem isRel_relOf {τ σ : Ty} {A B : Type} (p : V τ → A) (el : A → (V τ → QF V) → QF V) (pB : V σ → B)
    (elB : B → (V σ → QF V) → QF V) : IsRel S p el pB elB (relOf p el pB elB) := fun _ _ => QL.t4_2 _
/-- Classes are a kind. -/
theorem kind_cls [Reducibility S] {a : Ty} : IsKind S pf (cls (V := V) (a := a)) := isCls_cls.kind
/-- Classes of classes are a kind. -/
theorem kind_clsCls [Reducibility S] {a : Ty} : IsKind S clsApp (clsCls (V := V) (a := a)) := isCls_clsCls.kind
/-- Relations of a class to a term are a kind. -/
theorem kind_relCI [Reducibility S] {a b : Ty} : IsKind S relCIApp (relCI (V := V) (a := a) (b := b)) :=
    isRel_relCI.kind
/-- Relations of a class to a class are a kind. -/
theorem kind_relCC [Reducibility S] {a b : Ty} : IsKind S relCCApp (relCC (V := V) (a := a) (b := b)) :=
    isRel_relCC.kind
/-- There is a predicative function of one argument: ✱12·1. -/
theorem exists_pred1 [Reducibility S] {a : Ty} : QThm S (QF.ex fun φ : V (Ty.pred1 a) => ident φ φ) :=
  QThm.mp (q12_1 fun x : V a => ident x x) (q10_11_28 fun φ => QThm.mp (q13_15 φ) (QL.t2_02 _ _))
end Kinds

/-! ### classes of any kind -/
section Classes
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V} {cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V}

/-- X ∈ ψ, for classes given by ✱20·08. -/
@[reducible] def mem (el : A → (V τ → QF V) → QF V) (cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V)
    (X : A) (ψ : A → QF V) : QF V := cl ψ fun φ => app el φ X

/-- An expression equivalent to an extensional one is extensional. -/
theorem ext_of_iff {F G : A → QF V} (k : ∀ X, QThm S (iff (F X) (G X))) (hG : Ext S el G) : Ext S el F :=
  fun X Y => qimpIffTransL (k X) (qimpIffTransR (hG X Y) (qiffSymm (k Y)))
/-- The analogue of ✱20·11 for φ!X. -/
theorem ext_app (hA : IsKind S p el) (φ : V (Ty.pred1 τ)) : Ext S el (app el φ) := ext_el hA _
/-- X ∈ ψ, as an expression of X, is extensional, for any ψ. -/
theorem IsCls.ext_mem (hC : IsCls S p el cl) (hA : IsKind S p el) (ψ : A → QF V) : Ext S el fun X => mem el cl X ψ :=
  ext_of_iff (fun X => hC ψ fun φ => app el φ X) (ext_ex fun φ => ext_and (ext_const _) (ext_app hA φ))

/-- The analogue of ✱20·13·14. -/
theorem IsCls.eqGives [Reducibility S] (hC : IsCls S p el cl) (ψ χ : A → QF V) :
    QThm S (imp (eq cl ψ χ) (.all fun θ => iff (ψ (p θ)) (χ (p θ)))) :=
  qsyl (qiffMp (qiffTrans (hC ψ _) (q10_11_281 fun _ => qandCongrR _ (hC χ _))))
    (Sym.s21_14 (p := app el) (Sym.equiv_fiff fun (ψ : A → QF V) θ => ψ (p θ)) ψ χ)
/-- ψX . ≡_X . φ!X : ⊃ . ψ = φ!. -/
theorem IsCls.eqApp (hC : IsCls S p el cl) (ψ : A → QF V) (φ : V (Ty.pred1 τ)) :
    QThm S (imp (.all fun θ => iff (ψ (p θ)) (app el φ (p θ))) (eq cl ψ (app el φ))) :=
  have k : QThm S (cl (app el φ) fun β => ident φ β) := QThm.mp
      (qandI (q10_11 fun θ => QL.t4_2 (app el φ (p θ))) (q13_15 φ))
    (qsyl (q10_24 (fun β => QF.and (.all fun θ => iff (app el φ (p θ)) (app el β (p θ))) (ident φ β)) φ)
        (qiffMpr (hC _ _)))
  qsyl (qsyl (QThm.mp k (QL.t3_21 _ _)) (q10_24 (fun α => QF.and (.all fun θ => iff (ψ (p θ)) (app el α (p θ)))
    (cl (app el φ) fun β => ident α β)) φ)) (qiffMpr (hC _ _))
/-- The analogue of ✱20·7. -/
theorem IsCls.redOf [Reducibility S] (hC : IsCls S p el cl) (hA : IsKind S p el) {ψ : A → QF V} (hψ : Ext S el ψ) :
    QThm S (red (app el) cl ψ) :=
  QThm.mp (q12_1 fun χ => ψ (p χ)) (q10_11_28 fun φ => qsyl (q10_11_21 fun θ =>
    qimpIffTransL (qiffSymm (hA.el_at hψ (hA.red_p θ))) (hA.el_congrH (p θ) (fun χ => ψ (p χ)) fun χ => .app1 φ χ))
    (hC.eqApp ψ φ))
/-- The analogue of ✱20·13 for a class ψ that is some φ!. -/
theorem IsCls.eqOf [Reducibility S] (hC : IsCls S p el cl) {ψ : A → QF V} (hψ : QThm S (red (app el) cl ψ))
    (χ : A → QF V) : QThm S (imp (.all fun θ => iff (ψ (p θ)) (χ (p θ))) (eq cl ψ χ)) :=
  QThm.mp hψ (QThm.mp (q10_11 fun φ => QThm.mp
    (qsyl (qcomp (QL.t3_26 _ _) (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (hC.eqGives ψ (app el φ))))
      (qsyl (q10_321 (fun θ => ψ (p θ)) (fun θ => χ (p θ)) fun θ => app el φ (p θ))
        (qsyl (hC.eqApp χ φ) (hC.kind.symm _ _))))) (hC.kind.trans ψ (app el φ) χ)) (QL.t3_3 _ _ _))
            (qiffMp (q10_23 _ _)))
/-- The analogue of ✱20·3. -/
theorem IsCls.mem_iff [Reducibility S] (hC : IsCls S p el cl) (hA : IsKind S p el) {ψ : A → QF V} (hψ : Ext S el ψ)
    {X : A}
    (hX : QThm S (red p el X)) : QThm S (iff (mem el cl X ψ) (ψ X)) :=
  have hr : QThm S (QF.ex fun φ => .all fun θ => iff (ψ (p θ)) (app el φ (p θ))) :=
    QThm.mp (hC.redOf hA hψ) (q10_11_28 fun φ => hC.eqGives ψ (app el φ))
  QThm.mp hr (qsyl (qexUnder fun φ => qimpIffSymm (all_at (ext_iff hψ (ext_app hA φ)) hX))
    (qiffLeft (hC ψ fun φ => app el φ X)))
/-- "⊃ ⊢ . Prop" for an identity of classes, ψ extensional, under a hypothesis. -/
theorem IsCls.eqH [Reducibility S] (hC : IsCls S p el cl) (hA : IsKind S p el) {H : QF V} {ψ χ : A → QF V}
    (hψ : Ext S el ψ)
    (k : ∀ θ, QThm S (imp H (iff (ψ (p θ)) (χ (p θ))))) : QThm S (imp H (eq cl ψ χ)) :=
  qsyl (q10_11_21 k) (hC.eqOf (hC.redOf hA hψ) χ)
/-- The same with no hypothesis. -/
theorem IsCls.eqI [Reducibility S] (hC : IsCls S p el cl) (hA : IsKind S p el) {ψ χ : A → QF V} (hψ : Ext S el ψ)
    (k : ∀ θ, QThm S (iff (ψ (p θ)) (χ (p θ)))) : QThm S (eq cl ψ χ) :=
  QThm.mp (q10_11 k) (hC.eqOf (hC.redOf hA hψ) χ)
/-- ψ = χ . ⊃ : X ∈ ψ . ≡ . X ∈ χ. -/
theorem IsCls.memEq [Reducibility S] (hC : IsCls S p el cl) (X : A) (ψ χ : A → QF V) :
    QThm S (imp (eq cl ψ χ) (iff (mem el cl X ψ) (mem el cl X χ))) := ext_el hC.kind (fun φ => app el φ X) ψ χ
end Classes

/-! ### relations of any kinds -/
section Relations
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V} {pB : V σ → B} {elB : B → (V σ → QF V) → QF V}
  {rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V}

/-- XRY, for relations given by ✱21·08. -/
@[reducible] def holds (el : A → (V τ → QF V) → QF V) (elB : B → (V σ → QF V) → QF V)
    (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V) (X : A) (R : A → B → QF V) (Y : B) : QF V :=
  rl R fun φ => rapp el elB φ X Y

/-- φ!(X, Y) is extensional in X -/
theorem ext_rappL (hA : IsKind S p el) (φ : V (Ty.pred2 τ σ)) (Y : B) : Ext S el fun X => rapp el elB φ X Y :=
    ext_el hA _
/-- and in Y. -/
theorem ext_rappR (hA : IsKind S p el) (hB : IsKind S pB elB) (φ : V (Ty.pred2 τ σ)) (X : A) :
    Ext S elB fun Y => rapp el elB φ X Y :=
  ext_of_iff (fun _ => hA.elim X _) (ext_ex fun _ => ext_and (ext_const _) (ext_el hB _))
/-- XRY is extensional in X, for any R, -/
theorem IsRel.ext_holdsL (hR : IsRel S p el pB elB rl) (hA : IsKind S p el) (R : A → B → QF V) (Y : B) :
    Ext S el fun X => holds el elB rl X R Y :=
  ext_of_iff (fun X => hR R fun φ => rapp el elB φ X Y) (ext_ex fun φ => ext_and (ext_const _) (ext_rappL hA φ Y))
/-- in Y -/
theorem IsRel.ext_holdsR (hR : IsRel S p el pB elB rl) (hA : IsKind S p el) (hB : IsKind S pB elB) (R : A → B → QF V)
    (X : A) :
    Ext S elB fun Y => holds el elB rl X R Y :=
  ext_of_iff (fun Y => hR R fun φ => rapp el elB φ X Y) (ext_ex fun φ => ext_and (ext_const _) (ext_rappR hA hB φ X))
/-- and in R. -/
theorem IsRel.ext_holds [Reducibility S] (hR : IsRel S p el pB elB rl) (X : A) (Y : B) :
    Ext S rl fun R => holds el elB rl X R Y := ext_el hR.kind _

/-- The analogue of ✱21·14. -/
theorem IsRel.eqGives [Reducibility S] (hR : IsRel S p el pB elB rl) (R T : A → B → QF V) :
    QThm S (imp (eq rl R T) (fiff2 (fun χ θ => R (p χ) (pB θ)) fun χ θ => T (p χ) (pB θ))) :=
  qsyl (qiffMp (qiffTrans (hR R _) (q10_11_281 fun _ => qandCongrR _ (hR T _))))
    (Sym.s21_14 (p := rapp el elB) (Sym.equiv_fiff2 fun (Ψ : A → B → QF V) χ θ => Ψ (p χ) (pB θ)) R T)
/-- ψ(X, Y) . ≡_{X,Y} . φ!(X, Y) : ⊃ . R = φ!, R being X̂Ŷψ(X, Y). -/
theorem IsRel.eqApp (hR : IsRel S p el pB elB rl) (R : A → B → QF V) (φ : V (Ty.pred2 τ σ)) :
    QThm S (imp (fiff2 (fun χ θ => R (p χ) (pB θ)) fun χ θ => rapp el elB φ (p χ) (pB θ)) (eq rl R (rapp el elB φ))) :=
  have k : QThm S (rl (rapp el elB φ) fun β => ident φ β) :=
    QThm.mp (qandI (q11_11 fun χ θ => QL.t4_2 (rapp el elB φ (p χ) (pB θ))) (q13_15 φ))
      (qsyl (q10_24
          (fun β => QF.and (fiff2 (fun χ θ => rapp el elB φ (p χ) (pB θ)) fun χ θ => rapp el elB β (p χ) (pB θ))
        (ident φ β)) φ) (qiffMpr (hR _ _)))
  qsyl (qsyl (QThm.mp k (QL.t3_21 _ _)) (q10_24 (fun α => QF.and (fiff2 (fun χ θ => R (p χ) (pB θ)) fun χ θ =>
    rapp el elB α (p χ) (pB θ)) (rl (rapp el elB φ) fun β => ident α β)) φ)) (qiffMpr (hR _ _))
/-- the analogue of ✱12·11 -/
theorem IsRel.redOf [Reducibility S] (hR : IsRel S p el pB elB rl) (hA : IsKind S p el) (hB : IsKind S pB elB)
    {R : A → B → QF V} (h1 : ∀ Y, Ext S el fun X => R X Y) (h2 : ∀ X, Ext S elB (R X)) : QThm S
        (red (rapp el elB) rl R) :=
  QThm.mp (q12_11 fun χ θ => R (p χ) (pB θ)) (q10_11_28 fun φ => qsyl (q10_11_21 fun χ => q10_11_21 fun θ =>
    have a : QThm S (iff (R (p χ) (pB θ)) (el (p χ) fun χ => elB (pB θ) fun θ => R (p χ) (pB θ))) :=
      qiffSymm (qiffTrans (hA.el_congr (p χ) fun χ => hB.el_at (h2 (p χ)) (hB.red_p θ))
          (hA.el_at (h1 (pB θ)) (hA.red_p χ)))
    qimpIffTransL a (qsyl (q10_11_27 fun χ' => hB.el_congrH (pB θ) (fun θ => R (p χ') (pB θ)) fun θ => .app2 φ χ' θ)
      (hA.el_congrH (p χ) _ _))) (hR.eqApp R φ))
/-- The analogue of ✱21·13 for a relation R that is some φ!. -/
theorem IsRel.eqOf [Reducibility S] (hR : IsRel S p el pB elB rl) {R : A → B → QF V}
    (hr : QThm S (red (rapp el elB) rl R))
    (T : A → B → QF V) : QThm S (imp (fiff2 (fun χ θ => R (p χ) (pB θ)) fun χ θ => T (p χ) (pB θ)) (eq rl R T)) :=
  QThm.mp hr (QThm.mp (q10_11 fun φ => QThm.mp
    (qsyl (qcomp (QL.t3_26 _ _) (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (hR.eqGives R (rapp el elB φ))))
      (qsyl (qfiff2_321 (fun χ θ => R (p χ) (pB θ)) (fun χ θ => T (p χ) (pB θ)) fun χ θ => rapp el elB φ (p χ) (pB θ))
        (qsyl (hR.eqApp T φ) (hR.kind.symm _ _))))) (hR.kind.trans R (rapp el elB φ) T)) (QL.t3_3 _ _ _))
            (qiffMp (q10_23 _ _)))
/-- The analogue of ✱21·3. -/
theorem IsRel.holds_iff [Reducibility S] (hR : IsRel S p el pB elB rl) (hA : IsKind S p el) (hB : IsKind S pB elB)
    {R : A → B → QF V} (h1 : ∀ Y, Ext S el fun X => R X Y) (h2 : ∀ X, Ext S elB (R X)) {X : A} {Y : B}
    (hX : QThm S (red p el X)) (hY : QThm S (red pB elB Y)) : QThm S (iff (holds el elB rl X R Y) (R X Y)) :=
  have hr : QThm S (QF.ex fun φ => fiff2 (fun χ θ => R (p χ) (pB θ)) fun χ θ => rapp el elB φ (p χ) (pB θ)) :=
    QThm.mp (hR.redOf hA hB h1 h2) (q10_11_28 fun φ => hR.eqGives R (rapp el elB φ))
  QThm.mp hr (qsyl (qexUnder fun φ => qimpIffSymm (qsyl
      (all_at (G := fun X => .all fun θ => iff (R X (pB θ)) (rapp el elB φ X (pB θ)))
        (ext_all fun θ => ext_iff (h1 (pB θ)) (ext_rappL hA φ (pB θ))) hX)
      (all_at (ext_iff (h2 X) (ext_rappR hA hB φ X)) hY)))
    (qiffLeft (hR R fun φ => rapp el elB φ X Y)))
/-- XRY for an R that some φ! is identical with: `(∃φ) . R = φ! . ⊃ : χRθ . ≡ . R(χ, θ)` -/
theorem IsRel.holdsRed [Reducibility S] (hR : IsRel S p el pB elB rl) (hA : IsKind S p el) (hB : IsKind S pB elB)
    (R : A → B → QF V) (χ : V τ) (θ : V σ) :
    QThm S (imp (red (rapp el elB) rl R) (iff (holds el elB rl (p χ) R (pB θ)) (R (p χ) (pB θ)))) :=
  QThm.mp (q10_11 fun φ => qimpIffTrans (hR.ext_holds (p χ) (pB θ) R (rapp el elB φ))
    (qimpIffTransL
        (hR.holds_iff hA hB (fun Y => ext_rappL hA φ Y) (fun X => ext_rappR hA hB φ X) (hA.red_p χ) (hB.red_p θ))
      (qimpIffSymm (qsyl (hR.eqGives R (rapp el elB φ)) (q11_1 _ χ θ))))) (qiffMp (q10_23 _ _))
/-- The analogue of ✱21·43. -/
theorem IsRel.s21_43 [Reducibility S] (hR : IsRel S p el pB elB rl) (hA : IsKind S p el) (hB : IsKind S pB elB)
    {R T : A → B → QF V} (h1 : ∀ Y, Ext S el fun X => R X Y) (h2 : ∀ X, Ext S elB (R X))
    (k1 : ∀ Y, Ext S el fun X => T X Y) (k2 : ∀ X, Ext S elB (T X)) :
    QThm S (iff (eq rl R T) (all2 fun χ θ => iff (holds el elB rl (p χ) R (pB θ)) (holds el elB rl (p χ) T (pB θ)))) :=
  qiffTrans (qiffI (hR.eqGives R T) (hR.eqOf (hR.redOf hA hB h1 h2) T)) (q10_11_271 fun χ => q10_11_271 fun θ =>
    qiffIffCongr (qiffSymm (hR.holds_iff hA hB h1 h2 (hA.red_p χ) (hB.red_p θ)))
      (qiffSymm (hR.holds_iff hA hB k1 k2 (hA.red_p χ) (hB.red_p θ))))
/-- `(Y) . FY = Q'Y . ≡ . {X̂Ŷ(X = FY)} = Q`, Q real (✱30·42) -/
theorem IsRel.s30_42 [Reducibility S] (hR : IsRel S p el pB elB rl) (hA : IsKind S p el) (hB : IsKind S pB elB)
    {F : B → A} (hF : ∀ Y, QThm S (red p el (F Y))) (hF' : ∀ X, Ext S elB fun Y => eq el X (F Y)) (Q : A → B → QF V)
    (h0 : QThm S (QF.ex fun θ : V σ => ident θ θ)) :
    QThm S (iff (.all fun θ => desc p el (fun X => holds el elB rl X Q (pB θ)) fun T => eq el (F (pB θ)) T)
      (eq rl (fun X Y => eq el X (F Y)) Q)) :=
  let R : A → B → QF V := fun X Y => eq el X (F Y)
  let L : QF V := .all fun θ => desc p el (fun X => holds el elB rl X Q (pB θ)) fun T => eq el (F (pB θ)) T
  let M : QF V := all2 fun χ θ => iff (R (p χ) (pB θ)) (holds el elB rl (p χ) Q (pB θ))
  have a : QThm S (iff L M) := qiffTrans (q10_11_271 fun θ => qiffTrans (hA.descEq _ (hF (pB θ)))
    (q10_11_271 fun _ => QL.t4_21 _ _)) (q11_2 _)
  have r : QThm S (imp L (red (rapp el elB) rl Q)) := QThm.mp h0 (QThm.mp (q10_11 fun θ => QThm.mp
    (qsyl (q10_1 (fun θ => desc p el (fun X => holds el elB rl X Q (pB θ)) fun T => eq el (F (pB θ)) T) θ)
      (qsyl (descE _) (qsyl hA.exOf (QThm.mp (q10_11 fun _ => hR.kind.el_red Q _) (qiffMp (q10_23 _ _))))))
    (QL.t2_02 _ _)) (qiffMp (q10_23 _ _)))
  have hRr := hR.redOf hA hB (R := R) (fun Y => ext_eqL hA (F Y)) hF'
  have b : QThm S (imp L (eq rl R Q)) := qsyl (q10_11_21 fun χ => q10_11_21 fun θ =>
      qimpIffTrans (qsyl (qiffMp a) (q11_1 (fun χ θ => iff (R (p χ) (pB θ)) (holds el elB rl (p χ) Q (pB θ))) χ θ))
        (qsyl r (hR.holdsRed hA hB Q χ θ))) (hR.eqOf hRr Q)
  have c : QThm S (imp (eq rl R Q) L) := qsyl (q10_11_21 fun χ => q10_11_21 fun θ =>
      qimpIffTransL (qiffSymm (hR.holds_iff hA hB (R := R) (fun Y => ext_eqL hA (F Y)) hF' (hA.red_p χ) (hB.red_p θ)))
        (hR.ext_holds (p χ) (pB θ) R Q)) (qiffMpr a)
  qiffI b c
end Relations

/-! ### ✱37 for relations of any kinds -/
section Images
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V} {cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V}
  {pB : V σ → B} {elB : B → (V σ → QF V) → QF V} {clB : (B → QF V) → (V (Ty.pred1 σ) → QF V) → QF V}
  {rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V}

/-- ✱37·01 for the kinds: `R''β = X̂{(∃Y) . Y ∈ β . XRY}`. -/
@[reducible] def img (el : A → (V τ → QF V) → QF V) (pB : V σ → B) (elB : B → (V σ → QF V) → QF V)
    (clB : (B → QF V) → (V (Ty.pred1 σ) → QF V) → QF V) (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V)
    (R : A → B → QF V) (β : B → QF V) : A → QF V :=
  fun X => QF.ex fun y => QF.and (mem elB clB (pB y) β) (holds el elB rl X R (pB y))

/-- ✱30·01, the condition of `R'Y`. -/
@[reducible] def fn (el : A → (V τ → QF V) → QF V) (elB : B → (V σ → QF V) → QF V)
    (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V) (R : A → B → QF V) (Y : B) : A → QF V :=
  fun X => holds el elB rl X R Y

variable (hA : IsKind S p el) (hC : IsCls S p el cl) (hB : IsKind S pB elB) (hD : IsCls S pB elB clB)
  (hR : IsRel S p el pB elB rl)

include hA hR in
/-- R''β is extensional. -/
theorem ext_img (R : A → B → QF V) (β : B → QF V) : Ext S el (img el pB elB clB rl R β) :=
  ext_ex fun y => ext_and (ext_const _) (hR.ext_holdsL hA R (pB y))

include hA hC hR in
/-- The analogue of ✱37·1. -/
theorem s37_1 [Reducibility S] (R : A → B → QF V) (β : B → QF V) {X : A} (hX : QThm S (red p el X)) :
    QThm S (iff (mem el cl X (img el pB elB clB rl R β)) (img el pB elB clB rl R β X)) :=
  hC.mem_iff hA (ext_img hA hR R β) hX

include hA hC hR in
/-- The analogue of ✱37·13. -/
theorem s37_13 [Reducibility S] (P Q : A → B → QF V) (β : B → QF V) :
    QThm S (imp (eq rl P Q) (eq cl (img el pB elB clB rl P β) (img el pB elB clB rl Q β))) :=
  hC.eqH hA (ext_img hA hR P β) fun χ => qimpEx fun y => qsyl (hR.ext_holds (p χ) (pB y) P Q) (qandCongrRImp _ _ _)

include hA hC hR hD in
/-- `β = γ . ⊃ . R''β = R''γ` -/
theorem imgCongr [Reducibility S] (R : A → B → QF V) (β γ : B → QF V) :
    QThm S (imp (eq clB β γ) (eq cl (img el pB elB clB rl R β) (img el pB elB clB rl R γ))) :=
  hC.eqH hA (ext_img hA hR R β) fun _ => qimpEx fun y => qsyl (hD.memEq (pB y) β γ) (QL.t4_36 _ _ _)

/-- ✱37·05 for the kinds: `E!!R''β`. -/
@[reducible] def imgE (p : V τ → A) (el : A → (V τ → QF V) → QF V) (pB : V σ → B) (elB : B → (V σ → QF V) → QF V)
    (clB : (B → QF V) → (V (Ty.pred1 σ) → QF V) → QF V) (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V)
    (R : A → B → QF V) (β : B → QF V) : QF V :=
  .all fun y => imp (mem elB clB (pB y) β) (exists1 p el (fn el elB rl R (pB y)))

/-- under E!!R''β, at y: from E!R'y . ⊃ . A ≡ B, y ∈ β . A . ≡ . y ∈ β . B -/
theorem imgEAt {R : A → B → QF V} {β : B → QF V} {F G : V σ → QF V}
    (k : ∀ y, QThm S (imp (exists1 p el (fn el elB rl R (pB y))) (iff (F y) (G y)))) (y : V σ) :
    QThm S (imp (imgE p el pB elB clB rl R β)
      (iff (QF.and (mem elB clB (pB y) β) (F y)) (QF.and (mem elB clB (pB y) β) (G y)))) :=
  qsyl (qsyl (q10_1 (fun y => imp (mem elB clB (pB y) β) (exists1 p el (fn el elB rl R (pB y)))) y)
    (QThm.mp (k y) (QL.t2_05 _ _ _))) (qiffMp (QL.t5_32 _ _ _))

include hA hC hR in
/-- The analogue of ✱37·6. -/
theorem s37_6 [Reducibility S] (R : A → B → QF V) (β : B → QF V) :
    QThm S (imp (imgE p el pB elB clB rl R β) (eq cl (img el pB elB clB rl R β)
      fun X => QF.ex fun y => QF.and (mem elB clB (pB y) β) (desc p el (fn el elB rl R (pB y)) fun T => eq el X T))) :=
  hC.eqH hA (ext_img hA hR R β) fun χ => qimpEx fun y => imgEAt (fun y =>
    qimpIffSymm (hA.d30_4 (hR.ext_holdsL hA R (pB y)) (hA.red_p χ))) y

include hA hC hR in
/-- The analogue of ✱37·63. -/
theorem s37_63 [Reducibility S] (R : A → B → QF V) (α : B → QF V) {ψ : A → QF V} (hψ : Ext S el ψ) :
    QThm S (imp (imgE p el pB elB clB rl R α)
      (iff (.all fun χ => imp (mem el cl (p χ) (img el pB elB clB rl R α)) (ψ (p χ)))
        (.all fun y => imp (mem elB clB (pB y) α) (desc p el (fn el elB rl R (pB y)) ψ)))) :=
  have a : QThm S (iff (.all fun χ => imp (mem el cl (p χ) (img el pB elB clB rl R α)) (ψ (p χ)))
      (.all fun y => imp (mem elB clB (pB y) α) (.all fun χ => imp (holds el elB rl (p χ) R (pB y)) (ψ (p χ))))) :=
    qiffTrans
        (q10_11_271 fun χ => qiffTrans (QThm.mp (s37_1 hA hC hR R α (hA.red_p χ)) (QL.t4_84 _ _ _))
            (qiffSymm (q10_23 _ _)))
      (qiffTrans (q11_2 _)
          (q11_62 (fun y => mem elB clB (pB y) α) (fun y χ => holds el elB rl (p χ) R (pB y)) fun _ χ => ψ (p χ)))
  qimpIffTransL a (qimpAll fun y => qsyl
    (qsyl (q10_1 (fun y => imp (mem elB clB (pB y) α) (exists1 p el (fn el elB rl R (pB y)))) y)
      (QThm.mp (qimpIffSymm (hA.d30_33_all hψ)) (QL.t2_05 (mem elB clB (pB y) α) _ _))) (qiffMp (QL.t5_74 _ _ _)))

/-- (∃z) . Cz . (∃y) . Ay . Byz . ≡ . (∃y) . (∃z) . Cz . Byz : Ay (✱11·6) -/
theorem qexSwap (C : V ρ → QF V) (F : V σ → QF V) (G : V σ → V ρ → QF V) :
    QThm S (iff (QF.ex fun z => QF.and (C z) (QF.ex fun y => QF.and (F y) (G y z)))
      (QF.ex fun y => QF.and (QF.ex fun z => QF.and (C z) (G y z)) (F y))) :=
  qiffTrans (q10_11_281 fun _ => qiffTrans (QL.t4_3 _ _) (qandCongrL _ (q10_11_281 fun _ => QL.t4_3 _ _)))
    (qiffTrans (q11_6 (fun z y => G y z) F C) (q10_11_281 fun _ => qandCongrL _ (q10_11_281 fun _ => QL.t4_3 _ _)))

include hA hC hR in
/-- The analogue of ✱37·64, for any ψ. -/
theorem s37_64 [Reducibility S] (R : A → B → QF V) (α : B → QF V) (ψ : A → QF V) :
    QThm S (imp (imgE p el pB elB clB rl R α)
      (iff (QF.ex fun y => QF.and (mem elB clB (pB y) α) (desc p el (fn el elB rl R (pB y)) ψ))
        (QF.ex fun χ => QF.and (mem el cl (p χ) (img el pB elB clB rl R α)) (ψ (p χ))))) :=
  qimpIffTransR (qimpEx fun y => imgEAt (fun _ => hA.d30_33 ψ) y)
    (qiffTrans (q10_11_281 fun _ => qandCongrR _ (q10_11_281 fun _ => QL.t4_3 _ _))
      (qiffTrans (qexSwap (fun y => mem elB clB (pB y) α) (fun χ => ψ (p χ)) fun χ y => holds el elB rl (p χ) R (pB y))
        (q10_11_281 fun χ => qandCongrL _ (qiffSymm (s37_1 hA hC hR R α (hA.red_p χ))))))

include hA hC hR in
/-- The analogue of ✱37·62. -/
theorem s37_62 [Reducibility S] (R : A → B → QF V) (α : B → QF V) (y : V σ) :
    QThm S (imp (QF.and (exists1 p el (fn el elB rl R (pB y))) (mem elB clB (pB y) α))
      (desc p el (fn el elB rl R (pB y)) fun T => mem el cl T (img el pB elB clB rl R α))) :=
  have a : QThm S (imp (mem elB clB (pB y) α) (.all fun χ => imp (holds el elB rl (p χ) R (pB y))
      (mem el cl (p χ) (img el pB elB clB rl R α)))) :=
    q10_11_21 fun χ => qsyl (QL.t3_2 _ _) (QThm.mp (qsyl
      (q10_24 (fun y => QF.and (mem elB clB (pB y) α) (holds el elB rl (p χ) R (pB y))) y)
      (qiffMpr (s37_1 hA hC hR R α (hA.red_p χ)))) (QL.t2_05 _ _ _))
  qimpMpH (qsyl (QL.t3_27 _ _) a) (qsyl (QL.t3_26 _ _) (qsyl (hA.d30_33_all (hC.ext_mem hA _)) (QL.t3_27 _ _)))

/-- ✱30·21: E!(ιX)(ΦX) . ⊃ : ΦX . ΦY . ⊃ . X = Y -/
theorem IsKind.uniq (h : IsKind S p el) {Φ : A → QF V} (χ θ : V τ) :
    QThm S (imp (exists1 p el Φ) (imp (QF.and (Φ (p χ)) (Φ (p θ))) (eq el (p χ) (p θ)))) :=
  QThm.mp (q10_11 fun η =>
    let H : QF V := .all fun χ => iff (Φ (p χ)) (eq el (p χ) (p η))
    have a : ∀ χ, QThm S (imp H (imp (Φ (p χ)) (eq el (p χ) (p η)))) := fun χ =>
      qsyl (q10_1 (fun χ => iff (Φ (p χ)) (eq el (p χ) (p η))) χ) (QL.t3_26 _ _)
    qsyl (qsyl (qcomp (a χ) (a θ)) (QL.t3_47 _ _ _ _)) (QThm.mp (qsyl (QThm.mp (qandI (QL.t2_08 _) (h.symm _ _))
      (QL.t3_47 _ _ _ _)) (h.trans _ _ _)) (QL.t2_05 _ _ _))) (qiffMp (q10_23 _ _))

variable {rl' : (B → A → QF V) → (V (Ty.pred2 σ τ) → QF V) → QF V} (hR' : IsRel S pB elB p el rl')
/-- ✱31·02 for the kinds. -/
@[reducible] def conv (el : A → (V τ → QF V) → QF V) (elB : B → (V σ → QF V) → QF V)
    (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V) (R : A → B → QF V) : B → A → QF V :=
  fun Y X => holds el elB rl X R Y
include hA hB hR hR' in
/-- The analogue of ✱31·11. -/
theorem s31_11 [Reducibility S] (R : A → B → QF V) (χ : V τ) (y : V σ) :
    QThm S (iff (holds elB el rl' (pB y) (conv el elB rl R) (p χ)) (holds el elB rl (p χ) R (pB y))) :=
  hR'.holds_iff hB hA (R := conv el elB rl R) (fun X => hR.ext_holdsR hA hB R X) (fun Y => hR.ext_holdsL hA R Y)
    (hB.red_p y) (hA.red_p χ)

/-- `R̆''α ∩ β` -/
@[reducible] def convImg (p : V τ → A) (el : A → (V τ → QF V) → QF V) (cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V)
    (elB : B → (V σ → QF V) → QF V) (clB : (B → QF V) → (V (Ty.pred1 σ) → QF V) → QF V)
    (rl' : (B → A → QF V) → (V (Ty.pred2 σ τ) → QF V) → QF V) (T : B → A → QF V) (α : A → QF V) (β : B → QF V) :
        B → QF V :=
  fun Y => QF.and (mem elB clB Y (img elB p el cl rl' T α)) (mem elB clB Y β)

include hA hC hB hD hR hR' in
/-- The analogue of ✱37·65, α extensional. -/
theorem s37_65 [Reducibility S] (R : A → B → QF V) (β : B → QF V) {α : A → QF V} (hα : Ext S el α) :
    QThm S (imp (QF.and (imgE p el pB elB clB rl R β)
        (.all fun χ => imp (mem el cl (p χ) α) (mem el cl (p χ) (img el pB elB clB rl R β))))
      (eq cl α (img el pB elB clB rl R (convImg p el cl elB clB rl' (conv el elB rl R) α β)))) :=
  let T := conv el elB rl R
  let H : QF V := QF.and (imgE p el pB elB clB rl R β)
        (.all fun χ => imp (mem el cl (p χ) α) (mem el cl (p χ) (img el pB elB clB rl R β)))
  have hT : Ext S elB (img elB p el cl rl' T α) := ext_img hB hR' T α
  have ma : ∀ χ, QThm S (iff (mem el cl (p χ) α) (α (p χ))) := fun χ => hC.mem_iff hA hα (hA.red_p χ)
  -- y ∈ R̆''α ∩ β . ≡ : (∃z) . z ∈ α . zRy : y ∈ β
  have mb : ∀ y, QThm S (iff (mem elB clB (pB y) (convImg p el cl elB clB rl' T α β))
      (QF.and (QF.ex fun z => QF.and (mem el cl (p z) α) (holds el elB rl (p z) R (pB y))) (mem elB clB (pB y) β))) :=
          fun y =>
    qiffTrans (hD.mem_iff hB (ext_and (hD.ext_mem hB _) (hD.ext_mem hB _)) (hB.red_p y))
      (qandCongrL _
          (qiffTrans (hD.mem_iff hB hT (hB.red_p y)) (q10_11_281 fun z => qandCongrR _ (s31_11 hA hB hR hR' R z y))))
  hC.eqH hA hα fun χ =>
    let a := mem el cl (p χ) α
    let xRy : V σ → QF V := fun y => holds el elB rl (p χ) R (pB y)
    let b : V σ → QF V := fun y => mem elB clB (pB y) β
    let Z : V σ → QF V := fun y => QF.ex fun z => QF.and (mem el cl (p z) α) (holds el elB rl (p z) R (pB y))
    have f1 : QThm S (imp H (imp a (QF.ex fun y => QF.and (b y) (xRy y)))) :=
      qsyl (QL.t3_27 _ _)
          (qsyl (q10_1 (fun χ => imp (mem el cl (p χ) α) (mem el cl (p χ) (img el pB elB clB rl R β))) χ)
        (QThm.mp (qiffMp (s37_1 hA hC hR R β (hA.red_p χ))) (QL.t2_05 _ _ _)))
    have f2 : QThm S
        (imp (QF.and a (QF.ex fun y => QF.and (b y) (xRy y))) (QF.ex fun y => QF.and (QF.and (Z y) (b y)) (xRy y))) :=
      qsyl (qiffMpr (q10_35 _ _)) (QThm.mp (q10_11 fun y => qsyl
        (qcomp (qcomp (qsyl (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
            (q10_24 (fun z => QF.and (mem el cl (p z) α) (holds el elB rl (p z) R (pB y))) χ))
          (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (q10_24 (fun y => QF.and (QF.and (Z y) (b y)) (xRy y)) y)) (qiffMp (q10_23 _ _)))
    have b1 : ∀ y z, QThm S
        (imp H (imp (QF.and (QF.and (QF.and (mem el cl (p z) α) (holds el elB rl (p z) R (pB y))) (b y)) (xRy y)) a)) :=
      fun y z =>
        let K : QF V := QF.and (QF.and (QF.and (mem el cl (p z) α) (holds el elB rl (p z) R (pB y))) (b y)) (xRy y)
        have e : QThm S (imp (QF.and H K) (exists1 p el (fn el elB rl R (pB y)))) :=
          qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
            (q10_1 (fun y => imp (mem elB clB (pB y) β) (exists1 p el (fn el elB rl R (pB y)))) y)))
        have q : QThm S (imp (QF.and H K) (eq el (p z) (p χ))) :=
          qimpMpH (qsyl (QL.t3_27 _ _)
              (qcomp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (QL.t3_27 _ _)))
            (qsyl e (hA.uniq z χ))
        QThm.mp (qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
          (qsyl q (qsyl (hC.ext_mem hA α (p z) (p χ)) (QL.t3_26 _ _)))) (QL.t3_3 _ _ _)
    have b2 : QThm S (imp H (imp (QF.ex fun y => QF.and (QF.and (Z y) (b y)) (xRy y)) a)) :=
      qsyl (q10_11_21 fun y => qsyl (qsyl (q10_11_21 fun z => b1 y z) (qiffMp (q10_23 _ _)))
        (QThm.mp (qiffMpr
            (qiffTrans (q10_11_281 fun _ => QL.t4_32 _ _ _) (qiffTrans (qex_and_perm _ _) (qiffSymm (QL.t4_32 _ _ _)))))
          (QL.t2_06 _ _ _))) (qiffMp (q10_23 _ _))
    have m : QThm S (imp H (iff a (QF.ex fun y => QF.and (QF.and (Z y) (b y)) (xRy y)))) :=
      qcomp (QThm.mp (qsyl (qcomp (QL.t3_27 _ _) (QThm.mp f1 (QL.t3_31 _ _ _))) f2) (QL.t3_3 _ _ _)) b2
    qimpIffTransL (qiffSymm (ma χ)) (qimpIffTransR m (q10_11_281 fun y => qandCongrL _ (qiffSymm (mb y))))

/-- V -/
@[reducible] def univ (elB : B → (V σ → QF V) → QF V) : B → QF V := fun Y => eq elB Y Y
/-- V is extensional. -/
theorem ext_univ (hB : IsKind S pB elB) : Ext S elB (univ elB) := fun X Y => qimpIffTrans (hB.congrL X Y X)
    (hB.congrR X Y Y)
include hB hD in
/-- The analogue of ✱24·104. -/
theorem mem_univ [Reducibility S] (y : V σ) : QThm S (mem elB clB (pB y) (univ elB)) :=
  QThm.mp (hB.refl y) (qiffMpr (hD.mem_iff hB (ext_univ hB) (hB.red_p y)))

include hA hC hB hD hR in
/-- The analogue of ✱37·601. -/
theorem s37_601 [Reducibility S] (R : A → B → QF V) :
    QThm S (imp (.all fun y => exists1 p el (fn el elB rl R (pB y))) (eq cl (img el pB elB clB rl R (univ elB))
      fun X => QF.ex fun y => desc p el (fn el elB rl R (pB y)) fun T => eq el X T)) :=
  let K : A → QF V := fun X => QF.ex fun y => desc p el (fn el elB rl R (pB y)) fun T => eq el X T
  qsyl (qcomp (qsyl (q10_11_27 fun _ => QL.t2_02 _ _) (s37_6 hA hC hR R (univ elB)))
    (QThm.mp (hC.eqI hA
        (ext_ex fun _ => ext_and (ext_const _) (ext_ex fun θ => ext_and (ext_const _) (ext_eqL hA (p θ))))
      fun _ => q10_11_281 fun y => qand_true_left (mem_univ hB hD y)) (QL.t2_02 _ _)))
    (hC.kind.trans _ _ K)

/-- D'R as a class: `X̂{(∃Y) . XRY}`. -/
@[reducible] def dom (el : A → (V τ → QF V) → QF V) (pB : V σ → B) (elB : B → (V σ → QF V) → QF V)
    (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V) (R : A → B → QF V) : A → QF V :=
  fun X => QF.ex fun y => holds el elB rl X R (pB y)
include hA hR in
/-- D'R is extensional. -/
theorem ext_dom (R : A → B → QF V) : Ext S el (dom el pB elB rl R) := ext_ex fun y => hR.ext_holdsL hA R (pB y)
include hA hC hB hD hR in
/-- The analogue of ✱37·28. -/
theorem s37_28 [Reducibility S] (R : A → B → QF V) :
    QThm S (eq cl (dom el pB elB rl R) (img el pB elB clB rl R (univ elB))) :=
  hC.eqI hA (ext_dom hA hR R) fun _ => q10_11_281 fun y => qiffSymm (qand_true_left (mem_univ hB hD y))

include hA hC hB hD hR hR' in
/-- The analogue of ✱37·66, α extensional. -/
theorem s37_66 [Reducibility S] (R : A → B → QF V) (β : B → QF V) {α : A → QF V} (hα : Ext S el α) :
    QThm S (imp (imgE p el pB elB clB rl R β)
      (iff (.all fun χ => imp (mem el cl (p χ) α) (mem el cl (p χ) (img el pB elB clB rl R β)))
        (QF.ex fun γ : V (Ty.pred1 σ) => QF.and
            (.all fun y => imp (mem elB clB (pB y) (app elB γ)) (mem elB clB (pB y) β))
          (eq cl α (img el pB elB clB rl R (app elB γ)))))) :=
  let G : (B → QF V) → QF V := fun γ => QF.and (.all fun y => imp (mem elB clB (pB y) γ) (mem elB clB (pB y) β))
    (eq cl α (img el pB elB clB rl R γ))
  have hG : Ext S clB G := ext_and (ext_all fun y => ext_imp (hD.memEq (pB y)) (ext_const _)) fun β γ =>
    qsyl (imgCongr hA hC hD hR R β γ) (hC.kind.congrR _ _ α)
  let C := convImg p el cl elB clB rl' (conv el elB rl R) α β
  have hCx : Ext S elB C := ext_and (hD.ext_mem hB _) (hD.ext_mem hB _)
  have c1 : QThm S (.all fun y => imp (mem elB clB (pB y) C) (mem elB clB (pB y) β)) :=
    q10_11 fun y => qsyl (qiffMp (hD.mem_iff hB hCx (hB.red_p y))) (QL.t3_27 _ _)
  have h1 := QThm.mp
      (qsyl (qsyl (s37_65 hA hC hB hD hR hR' R β hα) (QThm.mp c1 (QL.t3_2 _ _))) (ex_at hG (hD.redOf hB hCx)))
    (QL.t3_3 _ _ _)
  have h2 : ∀ γ : V (Ty.pred1 σ), QThm S (imp (G (app elB γ))
      (.all fun χ => imp (mem el cl (p χ) α) (mem el cl (p χ) (img el pB elB clB rl R β)))) := fun γ =>
    q10_11_21 fun χ => qimpImpTrans (qsyl (QL.t3_27 _ _) (qsyl (hC.memEq (p χ) α _) (QL.t3_26 _ _)))
      (qsyl (QL.t3_26 _ _)
          (qsyl (q10_11_21 fun y => qsyl
              (q10_1 (fun y => imp (mem elB clB (pB y) (app elB γ)) (mem elB clB (pB y) β)) y)
          (QL.t3_45 _ _ (holds el elB rl (p χ) R (pB y))))
        (qsyl (q10_28 _ _)
            (qiffMpr (qimpIffCongr (s37_1 hA hC hR R (app elB γ) (hA.red_p χ)) (s37_1 hA hC hR R β (hA.red_p χ)))))))
  qcomp h1 (QThm.mp (QThm.mp (q10_11 h2) (qiffMp (q10_23 _ _))) (QL.t2_02 _ _))

include hA hC hR in
/-- The analogue of ✱37·45. -/
theorem s37_45 [Reducibility S] (R : A → B → QF V) (β : B → QF V) :
    QThm S (imp (.all fun y => exists1 p el (fn el elB rl R (pB y)))
      (iff (QF.ex fun χ => mem el cl (p χ) (img el pB elB clB rl R β)) (QF.ex fun y => mem elB clB (pB y) β))) :=
  qimpIffTransL (qiffTrans (q10_11_281 fun χ => s37_1 hA hC hR R β (hA.red_p χ))
      (qiffTrans (q11_23 _) (q10_11_281 fun _ => q10_35 _ _)))
    (qimpEx fun y => qimpIffSymm (qsyl (qsyl (q10_1 (fun y => exists1 p el (fn el elB rl R (pB y))) y) (hA.exOf))
      (QL.t4_73 _ _)))
end Images

/-! ### relative products -/
section Products
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V} {cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V}
  {pB : V σ → B} {elB : B → (V σ → QF V) → QF V} {clB : (B → QF V) → (V (Ty.pred1 σ) → QF V) → QF V}
  {pC : V ρ → C} {elC : C → (V ρ → QF V) → QF V} {clC : (C → QF V) → (V (Ty.pred1 ρ) → QF V) → QF V}
  {rP : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V} {rQ : (B → C → QF V) → (V (Ty.pred2 σ ρ) → QF V) → QF V}
  {rl : (A → C → QF V) → (V (Ty.pred2 τ ρ) → QF V) → QF V}

/-- ✱34·01 for the kinds. -/
@[reducible] def prod (el : A → (V τ → QF V) → QF V) (pB : V σ → B) (elB : B → (V σ → QF V) → QF V)
    (elC : C → (V ρ → QF V) → QF V) (rP : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V)
    (rQ : (B → C → QF V) → (V (Ty.pred2 σ ρ) → QF V) → QF V) (P : A → B → QF V) (Q : B → C → QF V) : A → C → QF V :=
  fun X Z => QF.ex fun y => QF.and (holds el elB rP X P (pB y)) (holds elB elC rQ (pB y) Q Z)

/-- ✱30·02, the condition of `P'Q'Z`, Q'Z having the scope XP(Q'Z). -/
@[reducible] def fn2 (el : A → (V τ → QF V) → QF V) (pB : V σ → B) (elB : B → (V σ → QF V) → QF V)
    (elC : C → (V ρ → QF V) → QF V) (rP : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V)
    (rQ : (B → C → QF V) → (V (Ty.pred2 σ ρ) → QF V) → QF V) (P : A → B → QF V) (Q : B → C → QF V) (Z : C) : A → QF V :=
  fun X => desc pB elB (fn elB elC rQ Q Z) fun Y => holds el elB rP X P Y

variable (hA : IsKind S p el) (hC : IsCls S p el cl) (hB : IsKind S pB elB) (hD : IsCls S pB elB clB)
  (hP : IsRel S p el pB elB rP) (hC' : IsKind S pC elC) (hQ : IsRel S pB elB pC elC rQ)

include hA hB in
/-- from `E!P'Q'z`: `XP(Q'z) . ≡ . X(P | Q)z` (✱30·33, as in ✱34·41) -/
theorem fn2Prod (P : A → B → QF V) (Q : B → C → QF V) (Z : C) (χ : V τ) :
    QThm S (imp (exists1 p el (fn2 el pB elB elC rP rQ P Q Z))
      (iff (fn2 el pB elB elC rP rQ P Q Z (p χ)) (prod el pB elB elC rP rQ P Q (p χ) Z))) :=
  have e : QThm S (imp (exists1 p el (fn2 el pB elB elC rP rQ P Q Z)) (exists1 pB elB (fn elB elC rQ Q Z))) :=
    qsyl hA.exOf (QThm.mp (q10_11 fun _ => descE _) (qiffMp (q10_23 _ _)))
  qimpIffTransR (qsyl e (hB.d30_33 fun Y => holds el elB rP (p χ) P Y)) (q10_11_281 fun _ => QL.t4_3 _ _)

include hA hB in
/-- `R'z = P'Q'z . ⊃ : xRz . ≡ . x(P | Q)z` (✱34·42) -/
theorem valR (R : A → C → QF V) (P : A → B → QF V) (Q : B → C → QF V) (Z : C) (χ : V τ) :
    QThm S (imp (desc p el (fn el elC rl R Z) fun T => desc p el (fn2 el pB elB elC rP rQ P Q Z) fun U => eq el T U)
      (iff (holds el elC rl (p χ) R Z) (prod el pB elB elC rP rQ P Q (p χ) Z))) :=
  qimpIffTrans (hA.descEqGives χ) (qsyl descEqEx2 (fn2Prod hA hB P Q Z χ))

include hA hB in
/-- `P'Q'z = R'z . ⊃ : x(P | Q)z . ≡ . xRz` -/
theorem valL (R : A → C → QF V) (P : A → B → QF V) (Q : B → C → QF V) (Z : C) (χ : V τ) :
    QThm S (imp (desc p el (fn2 el pB elB elC rP rQ P Q Z) fun T => desc p el (fn el elC rl R Z) fun U => eq el T U)
      (iff (prod el pB elB elC rP rQ P Q (p χ) Z) (holds el elC rl (p χ) R Z))) :=
  qimpIffTrans (qimpIffSymm (qsyl (descE _) (fn2Prod hA hB P Q Z χ))) (hA.descEqGives χ)

include hB hD hQ in
/-- `x ∈ P''Q''γ . ≡ . (∃z) . z ∈ γ . x(P | Q)z` (✱37·33's lines) -/
theorem imgProd [Reducibility S] (P : A → B → QF V) (Q : B → C → QF V) (γ : C → QF V) (X : A) :
    QThm S (iff (img el pB elB clB rP P (img elB pC elC clC rQ Q γ) X)
      (QF.ex fun z => QF.and (mem elC clC (pC z) γ) (prod el pB elB elC rP rQ P Q X (pC z)))) :=
  qiffSymm (qiffTrans (qexSwap (fun z => mem elC clC (pC z) γ) (fun y => holds el elB rP X P (pB y))
      fun y z => holds elB elC rQ (pB y) Q (pC z))
    (q10_11_281 fun y => qandCongrL _ (qiffSymm (s37_1 hB hD hQ Q γ (hB.red_p y)))))

variable (hR : IsRel S p el pC elC rl)

include hA hB hC' hR in
/-- The analogue of ✱34·42, R extensional in both arguments. -/
theorem s34_42 [Reducibility S] {R : A → C → QF V} (h1 : ∀ Z, Ext S el fun X => R X Z) (h2 : ∀ X, Ext S elC (R X))
    (P : A → B → QF V) (Q : B → C → QF V) :
    QThm S (imp (.all fun z => desc p el (fn el elC rl R (pC z)) fun T =>
        desc p el (fn2 el pB elB elC rP rQ P Q (pC z)) fun U => eq el T U)
      (eq rl R (prod el pB elB elC rP rQ P Q))) :=
  qsyl (q10_11_21 fun χ => q10_11_21 fun z => qimpIffTransL
      (qiffSymm (hR.holds_iff hA hC' h1 h2 (hA.red_p χ) (hC'.red_p z)))
      (qsyl (q10_1 (fun z => desc p el (fn el elC rl R (pC z)) fun T =>
        desc p el (fn2 el pB elB elC rP rQ P Q (pC z)) fun U => eq el T U) z) (valR hA hB R P Q (pC z) χ)))
    (hR.eqOf (hR.redOf hA hC' h1 h2) _)

include hA hC hB hD hQ hR in
/-- The analogue of ✱37·35. -/
theorem s37_35 [Reducibility S] (R : A → C → QF V) (P : A → B → QF V) (Q : B → C → QF V) (γ : C → QF V) :
    QThm S (imp (.all fun z => desc p el (fn el elC rl R (pC z)) fun T =>
        desc p el (fn2 el pB elB elC rP rQ P Q (pC z)) fun U => eq el T U)
      (eq cl (img el pC elC clC rl R γ) (img el pB elB clB rP P (img elB pC elC clC rQ Q γ)))) :=
  hC.eqH hA (ext_img hA hR _ γ) fun χ => qimpIffTransR (qimpEx fun z => qsyl
      (qsyl (q10_1 (fun z => desc p el (fn el elC rl R (pC z)) fun T =>
        desc p el (fn2 el pB elB elC rP rQ P Q (pC z)) fun U => eq el T U) z) (valR hA hB R P Q (pC z) χ))
      (qandCongrRImp _ _ _)) (qiffSymm (imgProd hB hD hQ P Q γ (p χ)))

include hA hC hB hD hP hQ in
/-- The analogue of ✱37·68. -/
theorem s37_68 [Reducibility S] (R : A → C → QF V) (P : A → B → QF V) (Q : B → C → QF V) (γ : C → QF V) :
    QThm S (imp (.all fun z => imp (mem elC clC (pC z) γ) (desc p el (fn2 el pB elB elC rP rQ P Q (pC z)) fun T =>
        desc p el (fn el elC rl R (pC z)) fun U => eq el T U))
      (eq cl (img el pB elB clB rP P (img elB pC elC clC rQ Q γ)) (img el pC elC clC rl R γ))) :=
  hC.eqH hA (ext_img hA hP P _) fun χ => qimpIffTransL (imgProd hB hD hQ P Q γ (p χ)) (qimpEx fun z => qsyl
    (qsyl (q10_1 (fun z => imp (mem elC clC (pC z) γ) (desc p el (fn2 el pB elB elC rP rQ P Q (pC z)) fun T =>
        desc p el (fn el elC rl R (pC z)) fun U => eq el T U)) z)
            (QThm.mp (valL hA hB R P Q (pC z) χ) (QL.t2_05 _ _ _)))
    (qiffMp (QL.t5_32 _ _ _)))
end Products

section Two
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V} {cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V}
  {pB : V σ → B} {elB : B → (V σ → QF V) → QF V} {clB : (B → QF V) → (V (Ty.pred1 σ) → QF V) → QF V}
  {pC : V ρ → C} {elC : C → (V ρ → QF V) → QF V} {clC : (C → QF V) → (V (Ty.pred1 ρ) → QF V) → QF V}
  {rP : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V} {rQ : (B → C → QF V) → (V (Ty.pred2 σ ρ) → QF V) → QF V}
  {υ : Ty} {D : Type} {pD : V υ → D} {elD : D → (V υ → QF V) → QF V} {clD : (D → QF V) → (V (Ty.pred1 υ) → QF V) → QF V}
  {rR : (A → D → QF V) → (V (Ty.pred2 τ υ) → QF V) → QF V} {rS : (D → C → QF V) → (V (Ty.pred2 υ ρ) → QF V) → QF V}
variable (hA : IsKind S p el) (hC : IsCls S p el cl) (hB : IsKind S pB elB) (hB' : IsCls S pB elB clB)
  (hD : IsKind S pD elD) (hD' : IsCls S pD elD clD) (hQ : IsRel S pB elB pC elC rQ) (hS : IsRel S pD elD pC elC rS)
  (hR : IsRel S p el pD elD rR)

include hA hC hB hB' hD hD' hQ hS hR in
/-- The analogue of ✱37·353. -/
theorem s37_353 [Reducibility S] (R : A → D → QF V) (S' : D → C → QF V) (P : A → B → QF V) (Q : B → C → QF V)
    (γ : C → QF V) :
    QThm S (imp (.all fun z => desc p el (fn2 el pD elD elC rR rS R S' (pC z)) fun T =>
        desc p el (fn2 el pB elB elC rP rQ P Q (pC z)) fun U => eq el T U)
      (eq cl (img el pD elD clD rR R (img elD pC elC clC rS S' γ))
          (img el pB elB clB rP P (img elB pC elC clC rQ Q γ)))) :=
  hC.eqH hA (ext_img hA hR R _) fun χ => qimpIffTransL (imgProd hD hD' hS R S' γ (p χ))
    (qimpIffTransR (qimpEx fun z => qsyl (qsyl (q10_1 (fun z => desc p el (fn2 el pD elD elC rR rS R S' (pC z)) fun T =>
        desc p el (fn2 el pB elB elC rP rQ P Q (pC z)) fun U => eq el T U) z)
      (qimpIffTrans (qimpIffSymm (qsyl (descE _) (fn2Prod hA hD R S' (pC z) χ)))
        (qimpIffTrans (hA.descEqGives χ) (qsyl descEqEx2 (fn2Prod hA hB P Q (pC z) χ))))) (qandCongrRImp _ _ _))
      (qiffSymm (imgProd hB hB' hQ P Q γ (p χ))))
end Two
/-! ### ✱33 for relations of any kinds -/
section Domains
variable {p : V τ → A} {el : A → (V τ → QF V) → QF V} {cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V}
  {pB : V σ → B} {elB : B → (V σ → QF V) → QF V} {clB : (B → QF V) → (V (Ty.pred1 σ) → QF V) → QF V}
  {rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V}
variable (hR : IsRel S p el pB elB rl) (hA : IsKind S p el) (hB : IsKind S pB elB)

/-- ✱33·01 for the kinds. -/
@[reducible] def Dom (el : A → (V τ → QF V) → QF V) (cl : (A → QF V) → (V (Ty.pred1 τ) → QF V) → QF V) (pB : V σ → B)
    (elB : B → (V σ → QF V) → QF V) (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V) : (A → QF V) →
        (A → B → QF V) → QF V :=
  fun κ Q => eq cl κ (dom el pB elB rl Q)
/-- ᗡ'Q as a class. -/
@[reducible] def cdom (p : V τ → A) (el : A → (V τ → QF V) → QF V) (elB : B → (V σ → QF V) → QF V)
    (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V) (Q : A → B → QF V) : B → QF V :=
  fun Y => QF.ex fun x => holds el elB rl (p x) Q Y
/-- ✱33·02 for the kinds. -/
@[reducible] def ConvDom (p : V τ → A) (el : A → (V τ → QF V) → QF V) (elB : B → (V σ → QF V) → QF V)
    (clB : (B → QF V) → (V (Ty.pred1 σ) → QF V) → QF V) (rl : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V) :
    (B → QF V) → (A → B → QF V) → QF V :=
  fun κ Q => eq clB κ (cdom p el elB rl Q)

/-- XΨY for Ψ = X̂Ŷ(X = FY), F respecting identity: (ιX)(XΨY) = FY -/
theorem funDesc [Reducibility S] {rl' : (A → B → QF V) → (V (Ty.pred2 τ σ) → QF V) → QF V}
    (hR : IsRel S p el pB elB rl')
    (hA : IsKind S p el) (hB : IsKind S pB elB) {F : B → A} (hF : ∀ X, Ext S elB fun Y => eq el X (F Y)) {Y : B}
    (hY : QThm S (red pB elB Y)) (hFY : QThm S (red p el (F Y))) :
    QThm S (desc p el (fun X => holds el elB rl' X (fun X Y => eq el X (F Y)) Y) fun T => eq el T (F Y)) :=
  hA.descIs hFY fun χ => hR.holds_iff hA hB (R := fun X Y => eq el X (F Y)) (fun Y => ext_eqL hA (F Y)) hF
      (hA.red_p χ) hY

include hR hA in
/-- κ = D'Q, as an expression of Q, is extensional. -/
theorem IsRel.ext_domR [Reducibility S] (hC : IsCls S p el cl) (κ : A → QF V) : Ext S rl fun Q => eq cl κ
    (dom el pB elB rl Q) :=
  fun Q T => qsyl (hC.eqH hA (ext_dom hA hR Q) fun χ => qimpEx fun y => hR.ext_holds (p χ) (pB y) Q T)
      (hC.kind.congrR _ _ κ)
include hR hA hB in
/-- ᗡ'Q is extensional. -/
theorem ext_cdom (Q : A → B → QF V) : Ext S elB (cdom p el elB rl Q) := ext_ex fun x => hR.ext_holdsR hA hB Q (p x)
include hR hA hB in
/-- κ = ᗡ'Q, as an expression of Q, is extensional. -/
theorem IsRel.ext_cdomR [Reducibility S] (hD : IsCls S pB elB clB) (κ : B → QF V) : Ext S rl fun Q => eq clB κ
    (cdom p el elB rl Q) :=
  fun Q T => qsyl (hD.eqH hB (ext_cdom hR hA hB Q) fun χ => qimpEx fun x => hR.ext_holds (p x) (pB χ) Q T)
      (hD.kind.congrR _ _ κ)

include hR hA hB in
/-- The analogue of ✱33·11. -/
theorem IsRel.domIs [Reducibility S] (hC : IsCls S p el cl) {Q : A → B → QF V} (h1 : ∀ Y, Ext S el fun X => Q X Y)
    (h2 : ∀ X, Ext S elB (Q X)) :
    QThm S (desc (app el) cl (fun κ => holds cl rl (relOf (app el) cl (rapp el elB) rl) κ (Dom el cl pB elB rl) Q)
      fun κ => eq cl κ (dom el pB elB rl Q)) :=
  funDesc (isRel_relOf _ _ _ _) hC.kind hR.kind (F := dom el pB elB rl) (hR.ext_domR hA hC) (hR.redOf hA hB h1 h2)
    (hC.redOf hA (ext_dom hA hR Q))
include hR hA hB in
/-- The analogue of ✱33·111. -/
theorem IsRel.cdomIs [Reducibility S] (hD : IsCls S pB elB clB) {Q : A → B → QF V} (h1 : ∀ Y, Ext S el fun X => Q X Y)
    (h2 : ∀ X, Ext S elB (Q X)) :
    QThm S (desc (app elB) clB
        (fun κ => holds clB rl (relOf (app elB) clB (rapp el elB) rl) κ (ConvDom p el elB clB rl) Q)
      fun κ => eq clB κ (cdom p el elB rl Q)) :=
  funDesc (isRel_relOf _ _ _ _) hD.kind hR.kind (F := cdom p el elB rl) (hR.ext_cdomR hA hB hD) (hR.redOf hA hB h1 h2)
    (hD.redOf hB (ext_cdom hR hA hB Q))
end Domains

/-! ### individuals, classes and classes of classes -/
section Bridges
variable {a b : Ty}
/-- every Lean function of an individual is extensional: ✱13·12 -/
theorem ext_ind [Reducibility S] (G : V a → QF V) : Ext S (fun x f => f x) G := fun x y => q13_12 G x y
/-- `ClsExt` with the premise α = β for the formal equivalence -/
theorem ext_cls [Reducibility S] {G : (V a → QF V) → QF V} (h : ClsExt S G) : Ext S cls G := qcls20_18 G h
/-- every class is identical with some φ!: ✱12·1 -/
theorem red_cls [Reducibility S] (α : V a → QF V) : QThm S (red pf cls α) := isCls_cls.redOf isKind_ind (ext_ind α)
/-- so is every extensional class of classes: ✱20·7 -/
theorem red_clsCls [Reducibility S] {κ : (V a → QF V) → QF V} (h : ClsExt S κ) : QThm S (red clsApp clsCls κ) :=
  isCls_clsCls.redOf kind_cls (ext_cls h)
end Bridges
end Kind
end PM

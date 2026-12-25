import PM.Star85
import PM.KindHereditary
import PM.KindAncestrySteps
/-!
  ✱90: on the ancestral relation (1910 print, pp. 576–584; summary pp. 576–577, numbered items pp. 577–584). The print
  has 45 numbered items: the definitions ✱90·01 and ✱90·02 (p. 577) and 43 propositions, ✱90·1 to ✱90·42.

    ✱90·01   R_✱ = x̂ŷ{x ∈ C'R : R̆''μ ⊂ μ . x ∈ μ . ⊃_μ . y ∈ μ}   Df   (`QF.symAncestral`, `R✱ₖ`)
    ✱90·02   R̆_✱ = Cnv'R_✱                                         Df   (`R✱ₖ̆ₖ`, `check_star90_02`)

  What the number is for: xR_✱y is "x is an ancestor of y with respect to R", a term of C'R being its own ancestor (p.
  576). ✱90·112 is the principle of induction. PM's S is `T` in Lean, where S names the system.

  State of the file: a draft. All 43 are stated; a proof that is still to be written is `sorry`.

  Types. R relates things of any one kind k. μ, an apparent variable, is a class of such things, and as an apparent
  class it is one that a predicative function gives. So R_✱ is a relation of the type of R, and the same definition
  serves for the relations | R and R | between relations (✱91·01·02) and for relations between classes.

  R_✱ is given. The formula of ✱90·01 is extensional in x and in y, whatever R is, so some φ! gives R_✱ without a
  premise on R (`qgivenAncestral`). A premise on R stands only where the formula has C'R outside R_✱. The other
  propositions are asserted of any R; if no φ! gives it, R_✱ is Λ̇.

  Conditions that PM does not print. 14 of the 43 have a premise, on 16 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱90·41.
  - On R: ✱90·14, ·15, ·21, ·31, ·311, ·33 and ·331.
  - On x: ✱90·163, ·351 and ·36.
  - On y: ✱90·11.
  - On R and α: ✱90·23.
  - On x and y: ✱90·102.

  φ in ✱90·112 stands for a function of a thing, and has the premise that identical things have equivalent φ, as ψ has
  in ✱71·32.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In I ↾ C'R and α ∩ C'R the description is C'R. In ✱90·01 C'R has the scope x ∈ C'R.

  Brackets. R̆_✱ is the converse of R_✱ and not (R̆)_✱, and R_✱² is (R_✱)² (pp. 578, 580). R | R_✱ | R is (R | R_✱) | R.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. No difference in a statement and no slip of the print in one was found.

  Names: `q90_1` is ✱90·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k : Arg}
/-- ✱90·01 `R_✱ = x̂ŷ{x ∈ C'R : R̆''μ ⊂ μ . x ∈ μ . ⊃_μ . y ∈ μ}` Df (p. 577): the ancestral relation of R, for things
    of any one kind k. μ is an apparent variable for classes of such things, that is, for the classes that predicative
    functions of them give. C'R is a description, with the scope x ∈ C'R. -/
@[reducible] def symAncestral (R : Sym V (.rel k k)) : Sym V (.rel k k) := fun x y =>
  QF.and (symDesc (symFn symField R) fun γ => symMem x γ)
    (symAll fun μ => imp (QF.and (symSub (symImg (symConv R) μ) μ) (symMem x μ)) (symMem y μ))
end QF
/-- `R✱ₖ`, PM's R_✱ (✱90·01) -/
scoped postfix:max "✱ₖ" => QF.symAncestral
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k : Arg}

/-! ## ✱90·1 to ✱90·132 -/
/-- x ∈ C'R : R̆''μ ⊂ μ . x ∈ μ . ⊃_μ . y ∈ μ is extensional in x and in y, -/
theorem qextAncestral [Reducibility S] (R : Sym V (.rel k k)) : (∀ y, Kind.Ext S (Arg.el k) fun x => R✱ₖ x y) ∧
    ∀ x, Kind.Ext S (Arg.el k) (R✱ₖ x) :=
  ⟨fun _ => Kind.ext_and (qextMemDesc (𝐂ₖ ʻₖ R)) (Kind.ext_all fun _ => Kind.ext_imp
      (Kind.ext_and (Kind.ext_const _) (qextMem _)) (Kind.ext_const _)),
    fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) (qextMem _))⟩
/-- so that some φ! gives R_✱, whatever R is. -/
theorem qgivenAncestral [Reducibility S] (R : Sym V (.rel k k)) : QThm S (symGiven R✱ₖ) :=
  qgivenRel (qextAncestral R).1 (qextAncestral R).2
/-- R̆''μ ⊂ μ . x ∈ μ . ⊃ . y ∈ μ is extensional in μ, for R̆ or any other relation. -/
theorem qextAncestralAt [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) : Kind.Ext S (Arg.el (.cls k))
    fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (x ∈ₖ μ)) (y ∈ₖ μ) :=
  Kind.ext_imp (Kind.ext_and (qextHereditary R) (qextMemCls x)) (qextMemCls y)
/-- If y belongs to every hereditary class to which x belongs, and some φ! gives x, then some φ! gives y: V is one. -/
theorem qancestralGiven [Reducibility S] {H : QF V} (R : Sym V (.rel k k)) (x y : Sym V k) (g : QThm S (imp H
  (symGiven x)))
    (h : QThm S (imp H (symAll fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (x ∈ₖ μ)) (y ∈ₖ μ)))) : QThm S (imp H (symGiven
      y)) :=
  qsyl (qimpMpH (qcomp (qput (qsubUniv _)) (qinUniv g)) (qsyl h (Kind.all_at (qextAncestralAt R x y) qgivenUniv)))
    (qmemGiven y _)
/-- ✱90·1 `⊢ :. xR_✱y . ≡ : x ∈ C'R : R̆''μ ⊂ μ . x ∈ μ . ⊃_μ . y ∈ μ` [✱21·3 . (✱90·01)] -/
theorem q90_1 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symHolds x R✱ₖ y) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symAll fun μ => imp
      (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (x ∈ₖ μ)) (y ∈ₖ μ)))) :=
  qsymHoldsAny (ψ := R✱ₖ) (qextAncestral R).1 (qextAncestral R).2
    (have g := qsyl (QL.t3_26 _ _) (qdescOut (𝐂ₖ ʻₖ R) (G := fun γ => x ∈ₖ γ) fun _ => qmemGiven x _)
    qcomp g (qancestralGiven R̆ₖ x y g (QL.t3_27 _ _)))
/-! ### Steps under a hypothesis H, for the rest of the section -/
section Under
variable {H : QF V} {R : Sym V (.rel k k)} {x y z : Sym V k}
/-- From xR_✱y, R̆''μ ⊂ μ and x ∈ μ under H: y ∈ μ under H. -/
theorem qancTake [Reducibility S] {μ : Sym V (.cls k)} (h : QThm S (imp H (symHolds x R✱ₖ y)))
    (c : QThm S (imp H (R̆ₖ ʻʻₖ μ ⊂ₖ μ))) (m : QThm S (imp H (x ∈ₖ μ))) : QThm S (imp H (y ∈ₖ μ)) :=
  qimpMpH (qcomp c m) (qimpMpH (qsyl (qsyl h (qiffMp (q90_1 R x y))) (QL.t3_27 _ _))
    (qallUnder (qextAncestralAt R̆ₖ x y) (qsyl m (qmemGivenR x μ))))
/-- xR_✱y under H, from x ∈ C'R, if y ∈ μ follows under H for every value μ with R̆''μ ⊂ μ and x ∈ μ. -/
theorem qancMake [Reducibility S] (f : QThm S (imp H (x ∈ₖ symFldCls R))) (h : ∀ m, QThm S (imp (QF.and H (QF.and
      (R̆ₖ ʻʻₖ Arg.app (.cls k) m ⊂ₖ Arg.app (.cls k) m) (x ∈ₖ Arg.app (.cls k) m))) (y ∈ₖ Arg.app (.cls k) m))) :
    QThm S (imp H (symHolds x R✱ₖ y)) :=
  qsyl (qcomp (qsyl f (qiffMpr (qinField R x))) (q10_11_21 fun m => qded (h m))) (qiffMpr (q90_1 R x y))
/-- From xR_✱y, R''μ ⊂ μ and y ∈ μ under H: x ∈ μ under H (✱90·11). -/
theorem qancTakeBack [Reducibility S] {μ : Sym V (.cls k)} (h : QThm S (imp H (symHolds x R✱ₖ y)))
    (c : QThm S (imp H (R ʻʻₖ μ ⊂ₖ μ))) (m : QThm S (imp H (y ∈ₖ μ))) : QThm S (imp H (x ∈ₖ μ)) :=
  qsyl (qrefute (A := x ∼∈ₖ μ) (B := y ∈ₖ μ) (qweak m) (qoutTake (qancTake (qweak h) (qweak (qbackCompl c))
    (qoutMake (qweak (qsyl h (qholdsLeft _ _ _))) (QL.t3_27 _ _))))) (QL.t2_14 _)
/-- xR_✱y under H, from x ∈ C'R, if some φ! gives y and x belongs to every μ with R''μ ⊂ μ to which y belongs (✱90·11).
    -/
theorem qancMakeBack [Reducibility S] (f : QThm S (imp H (x ∈ₖ symFldCls R))) (g : QThm S (imp H (symGiven y)))
    (h : QThm S (imp H (symAll fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)))) :
    QThm S (imp H (symHolds x R✱ₖ y)) :=
  qancMake f fun m => qsyl (qrefute (A := y ∼∈ₖ Arg.app (.cls k) m) (B := x ∈ₖ Arg.app (.cls k) m)
    (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qoutTake (qimpMpH (qcomp
      (qweak (qherCompl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qoutMake (qweak (qweak g)) (QL.t3_27 _ _)))
      (qweak (qweak (qsyl h (Kind.all_at (qextAncestralAt R y x) (Arg.given_of_ext (qextCompl _))))))))) (QL.t2_14 _)
/-- x ∈ C'R under H, for the class that C'R is, from xR_✱y under H, -/
theorem qancLeft [Reducibility S] (h : QThm S (imp H (symHolds x R✱ₖ y))) : QThm S (imp H (x ∈ₖ symFldCls R)) :=
  qsyl (qsyl (qsyl h (qiffMp (q90_1 R x y))) (QL.t3_26 _ _)) (qiffMp (qinField R x))
/-- and y ∈ C'R. -/
theorem qancRight [Reducibility S] (h : QThm S (imp H (symHolds x R✱ₖ y))) : QThm S (imp H (y ∈ₖ symFldCls R)) :=
  qancTake h (qherMake fun _ _ => qfieldRight (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qancLeft h)
/-- xR_✱x under H, if x ∈ C'R under H. -/
theorem qancSelf [Reducibility S] (h : QThm S (imp H (x ∈ₖ symFldCls R))) : QThm S (imp H (symHolds x R✱ₖ x)) :=
  qancMake h fun _ => qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
/-- xR_✱z under H, from xR_✱y and yRz under H (✱90·16), -/
theorem qancStep [Reducibility S] (h : QThm S (imp H (symHolds x R✱ₖ y))) (r : QThm S (imp H (symHolds y R z))) :
    QThm S (imp H (symHolds x R✱ₖ z)) :=
  qancMake (qancLeft h) fun _ => have c := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    qherTake c (qancTake (qweak h) c (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak r)
/-- and from xRy and yR_✱z (✱90·172). -/
theorem qancStepBack [Reducibility S] (r : QThm S (imp H (symHolds x R y))) (h : QThm S (imp H (symHolds y R✱ₖ z))) :
    QThm S (imp H (symHolds x R✱ₖ z)) :=
  qancMake (qfieldLeft r) fun _ => have c := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    qancTake (qweak h) c (qherTake c (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak r))
/-- Induction (✱90·112): φy under H, from xR_✱y and φx under H, if φz and zRw imply φw under H at all values, for an
    extensional φ. -/
theorem qancInd [Reducibility S] {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ)
    (h : QThm S (imp H (symHolds x R✱ₖ y))) (s : ∀ ζ θ, QThm S (imp (QF.and H (QF.and (φ (Arg.app k ζ))
      (symHolds (Arg.app k ζ) R (Arg.app k θ)))) (φ (Arg.app k θ)))) (a : QThm S (imp H (φ x))) : QThm S (imp H
        (φ y)) :=
  have at1 := fun ζ => qsym20_3 (S := S) hφ ((Arg.isKind k).red_p ζ)
  qmpIff (qancTake (μ := φ) h (qherMake fun ζ θ => qsyl (qsyl (qandMono (QL.t2_08 _) (qandMono (qiffMp (at1 ζ))
      (QL.t2_08 _))) (s ζ θ)) (qiffMpr (at1 θ))) (qmprIff a (qsyl (qsyl h (qholdsLeft _ _ _)) (qmemOfGiven hφ x))))
    (qsyl (qsyl h (qholdsRight _ _ _)) (qmemOfGiven hφ y))
/-- The same backwards: φx under H, from xR_✱y and φy under H, if φz and wRz imply φw under H at all values. -/
theorem qancIndBack [Reducibility S] {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ)
    (h : QThm S (imp H (symHolds x R✱ₖ y))) (s : ∀ ζ θ, QThm S (imp (QF.and H (QF.and (φ (Arg.app k ζ))
      (symHolds (Arg.app k θ) R (Arg.app k ζ)))) (φ (Arg.app k θ)))) (a : QThm S (imp H (φ y))) : QThm S (imp H
        (φ x)) :=
  have at1 := fun ζ => qsym20_3 (S := S) hφ ((Arg.isKind k).red_p ζ)
  qmpIff (qancTakeBack (μ := φ) h (qbackMake fun θ ζ => qsyl (qsyl (qandMono (QL.t2_08 _) (qandMono (qiffMp (at1 ζ))
      (QL.t2_08 _))) (s ζ θ)) (qiffMpr (at1 θ))) (qmprIff a (qsyl (qsyl h (qholdsRight _ _ _)) (qmemOfGiven hφ y))))
    (qsyl (qsyl h (qholdsLeft _ _ _)) (qmemOfGiven hφ x))
end Under
/-- ✱90·101 `⊢ : R̆''μ ⊂ μ . ≡ . R''−μ ⊂ −μ` -/
theorem q90_101 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls k)) :
    QThm S (iff (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (R ʻʻₖ −ₖμ ⊂ₖ −ₖμ)) :=
  qiffI (qherCompl (QL.t2_08 _)) (qherMake fun φ θ => qsyl (qrefute (A := Arg.app k θ ∼∈ₖ μ) (B := Arg.app k φ ∈ₖ μ)
    (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qoutTake (qbackTake (qweak (QL.t3_26 _ _))
      (qoutMake (qput ((Arg.isKind k).red_p θ)) (QL.t3_27 _ _)) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
    (QL.t2_14 _))
/-- ✱90·102 `⊢ :. R̆''μ ⊂ μ . x ∈ μ . ⊃_μ . y ∈ μ : ≡ : R''μ ⊂ μ . y ∈ μ . ⊃_μ . x ∈ μ`. "✱90·102 is a lemma for ✱90·11"
    (p. 577). x and y have the premise that some φ! gives each, which PM does not print. -/
theorem q90_102 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) :
    QThm S (iff (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (x ∈ₖ μ)) (y ∈ₖ μ)) (symAll fun μ => imp
      (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ))) := sorry
/-- ✱90·11 `⊢ :. xR_✱y . ≡ : x ∈ C'R : R''μ ⊂ μ . y ∈ μ . ⊃_μ . x ∈ μ` [✱90·1·102] y has the premise that some φ! gives
    it, which PM does not print. -/
theorem q90_11 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) {y : Sym V k} (hy : QThm S (symGiven y)) :
    QThm S (iff (symHolds x R✱ₖ y) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symAll fun μ => imp
      (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)))) :=
  qiffI (qcomp (qsyl (qancLeft (QL.t2_08 _)) (qiffMpr (qinField R x))) (q10_11_21 fun _ => qded
      (qancTakeBack (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
    (qancMakeBack (qsyl (QL.t3_26 _ _) (qiffMp (qinField R x))) (qput hy) (QL.t3_27 _ _))
/-- ✱90·111 `⊢ :: xR_✱y . ≡ :. x ∈ C'R :. z ∈ μ . zRw . ⊃_{z,w} . w ∈ μ : x ∈ μ : ⊃_μ . y ∈ μ` [✱90·1 . ✱37·171] -/
theorem q90_111 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symHolds x R✱ₖ y) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symAll fun μ => imp
      (QF.and (symAll fun z => symAll fun w => imp (QF.and (z ∈ₖ μ) (symHolds z R w)) (w ∈ₖ μ)) (x ∈ₖ μ))
      (y ∈ₖ μ)))) := sorry
/-- ✱90·112 `⊢ :. xR_✱y : φz . zRw . ⊃_{z,w} . φw : φx : ⊃ . φy`. It is the principle of induction for R_✱: "if xR_✱y
    and if φẑ is a hereditary property belonging to x, then it belongs to y" (p. 576). φ has the premise that identical
    things have equivalent φ, which PM does not print. -/
theorem q90_112 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k)
    {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ) :
    QThm S (imp (QF.and (QF.and (symHolds x R✱ₖ y) (symAll fun z => symAll fun w => imp (QF.and (φ z)
      (symHolds z R w)) (φ w))) (φ x)) (φ y)) :=
  have h := QL.t3_26 (S := S) (QF.and (symHolds x R✱ₖ y) (symAll fun z => symAll fun w => imp (QF.and (φ z)
    (symHolds z R w)) (φ w))) (φ x)
  qancInd hφ (qsyl h (QL.t3_26 _ _)) (fun ζ θ => qimpMpH (QL.t3_27 _ _) (qweak (qsyl (qsyl h (QL.t3_27 _ _))
    (q11_1 (fun ζ θ => imp (QF.and (φ (Arg.app k ζ)) (symHolds (Arg.app k ζ) R (Arg.app k θ))) (φ (Arg.app k θ)))
      ζ θ)))) (QL.t3_27 _ _)
/-- ✱90·12 `⊢ : x ∈ C'R . ≡ . xR_✱x` -/
theorem q90_12 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symHolds x R✱ₖ x)) :=
  qiffI (qancSelf (qiffMp (qinField R x))) (qsyl (qancLeft (QL.t2_08 _)) (qiffMpr (qinField R x)))
/-- ✱90·13 `⊢ : xR_✱y . ⊃ . x, y ∈ C'R . xR_✱x . yR_✱y` -/
theorem q90_13 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (symHolds x R✱ₖ y) (QF.and (QF.and (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ)
      (symDesc (𝐂ₖ ʻₖ R) fun γ => y ∈ₖ γ)) (symHolds x R✱ₖ x)) (symHolds y R✱ₖ y))) :=
  have l := qancLeft (QL.t2_08 (S := S) (symHolds x R✱ₖ y))
  have r := qancRight (QL.t2_08 (S := S) (symHolds x R✱ₖ y))
  qcomp (qcomp (qcomp (qsyl l (qiffMpr (qinField R x))) (qsyl r (qiffMpr (qinField R y)))) (qancSelf l)) (qancSelf r)
/-- ✱90·131 `⊢ :. xR_✱y . ≡ : y ∈ C'R : R''μ ⊂ μ . y ∈ μ . ⊃_μ . x ∈ μ`. "The following proposition is a lemma for
    ✱90·132" (p. 578). -/
theorem q90_131 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symHolds x R✱ₖ y) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => y ∈ₖ γ) (symAll fun μ => imp
      (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)))) := sorry
/-- ✱90·132 `⊢ . (R̆)_✱ = R̆_✱`. R̆_✱ is Cnv'R_✱ (✱90·02). -/
theorem q90_132 [Reducibility S] (R : Sym V (.rel k k)) : QThm S ((R̆ₖ)✱ₖ =ₖ R✱ₖ̆ₖ) := sorry

/-! ## ✱90·14 to ✱90·18 -/
/-- ✱90·14 `⊢ . D'R_✱ = ᗡ'R_✱ = C'R_✱ = C'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q90_14 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R✱ₖ) fun α => symDesc (ᗡₖ ʻₖ R✱ₖ) fun β => α =ₖ β)
      (symDesc (ᗡₖ ʻₖ R✱ₖ) fun α => symDesc (𝐂ₖ ʻₖ R✱ₖ) fun β => α =ₖ β)) (symDesc (𝐂ₖ ʻₖ R✱ₖ)
      fun α => symDesc (𝐂ₖ ʻₖ R) fun β => α =ₖ β)) := sorry
/-- ✱90·141 `⊢ : ∃̇!R_✱ . ≡ . ∃̇!R` [✱90·14 . ✱33·24] -/
theorem q90_141 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (iff (∃̇!ₖ R✱ₖ) (∃̇!ₖ R)) := sorry
/-- ✱90·15 `⊢ . I ↾ C'R ⪽ R_✱`. I ↾ C'R "may be conveniently regarded as the 0th power of R" (p. 579). R has the premise
    that some φ! gives it, which PM does not print. -/
theorem q90_15 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => 𝐈ₖ ↾ₖ γ ⪽ₖ R✱ₖ) := sorry
/-- ✱90·151 `⊢ . R ⪽ R_✱` -/
theorem q90_151 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ⪽ₖ R✱ₖ) :=
  q10_11 fun _ => q10_11 fun _ => have h := QL.t2_08 _; qancStep (qancSelf (qfieldLeft h)) h
/-- ✱90·16 `⊢ . R_✱ | R ⪽ R_✱` -/
theorem q90_16 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ❘ₖ R ⪽ₖ R✱ₖ) := sorry
/-- ✱90·161 `⊢ : S ⪽ R_✱ . ⊃ . S | R ⪽ R_✱` -/
theorem q90_161 [Reducibility S] (R T : Sym V (.rel k k)) : QThm S (imp (T ⪽ₖ R✱ₖ) (T ❘ₖ R ⪽ₖ R✱ₖ)) := sorry
/-- ✱90·162 `⊢ . R² ⪽ R_✱` [✱90·151·161] -/
theorem q90_162 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ❘ₖ R ⪽ₖ R✱ₖ) := sorry
/-- ✱90·163 `⊢ . R̆''R⃖_✱'x ⊂ R⃖_✱'x` [✱37·301 . ✱32·19 . ✱90·16] It says that R⃖_✱'x is a hereditary class. x has the
    premise that some φ! gives it, which PM does not print. -/
theorem q90_163 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => R̆ₖ ʻʻₖ α ⊂ₖ β) := sorry
/-- ✱90·164 `⊢ . R̆''R̆_✱''α ⊂ R̆_✱''α` [✱37·33·201 . ✱90·16] -/
theorem q90_164 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (R̆ₖ ʻʻₖ R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α) := sorry
/-- ✱90·17 `⊢ . R_✱² = R_✱`. "Note that R_✱² means (R_✱)², not (R²)_✱" (p. 580). -/
theorem q90_17 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ❘ₖ R✱ₖ =ₖ R✱ₖ) := sorry
/-- ✱90·171 `⊢ . R̆_✱''R̆_✱''α = R̆_✱''α` [✱90·17 . ✱37·33] -/
theorem q90_171 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (R✱ₖ̆ₖ ʻʻₖ R✱ₖ̆ₖ ʻʻₖ α =ₖ R✱ₖ̆ₖ ʻʻₖ α) := sorry
/-- ✱90·172 `⊢ . R | R_✱ ⪽ R_✱` -/
theorem q90_172 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ❘ₖ R✱ₖ ⪽ₖ R✱ₖ) := sorry
/-- ✱90·18 `⊢ : P ⪽ Q . ⊃ . P_✱ ⪽ Q_✱` -/
theorem q90_18 [Reducibility S] (P Q : Sym V (.rel k k)) : QThm S (imp (P ⪽ₖ Q) (P✱ₖ ⪽ₖ Q✱ₖ)) := sorry

/-! ## ✱90·21 to ✱90·27 -/
/-- ✱90·21 `⊢ : α ⊂ C'R . ≡ . α ⊂ R̆_✱''α . ≡ . α ⊂ R_✱''α`. R has the premise that some φ! gives it, which PM does not
    print. -/
theorem q90_21 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α)) (iff (α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α)
      (α ⊂ₖ R✱ₖ ʻʻₖ α))) := sorry
/-- ✱90·22 `⊢ : R̆''α ⊂ α . ≡ . R̆_✱''α ⊂ α`. "the classes that are hereditary with respect to R are the same as those
    that are hereditary with respect to R_✱" (p. 577). -/
theorem q90_22 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (R̆ₖ ʻʻₖ α ⊂ₖ α) (R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ α)) := sorry
/-- ✱90·23 `⊢ : α ⊂ C'R . R̆''α ⊂ α . ≡ . α = R̆_✱''α` [✱90·21·22] It "is useful in the theory of sections of a series
    (✱211)" (p. 581). R and α have the premise that some φ! gives each, which PM does not print. -/
theorem q90_23 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R̆ₖ ʻʻₖ α ⊂ₖ α)) (α =ₖ R✱ₖ̆ₖ ʻʻₖ α)) := sorry
/-- ✱90·24 `⊢ : R̆''μ ⊂ μ . α ⊂ μ . ⊃ . R̆_✱''α ⊂ μ` -/
theorem q90_24 [Reducibility S] (R : Sym V (.rel k k)) (α μ : Sym V (.cls k)) :
    QThm S (imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (α ⊂ₖ μ)) (R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ μ)) := sorry
/-- ✱90·25 `⊢ : α ⊂ C'R . R̆_✱''α ⊂ μ . ⊃ . α ⊂ μ` -/
theorem q90_25 [Reducibility S] (R : Sym V (.rel k k)) (α μ : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ μ)) (α ⊂ₖ μ)) := sorry
/-- ✱90·26 `⊢ :. α ⊂ C'R . R̆''μ ⊂ μ . ⊃ : α ⊂ μ . ≡ . R̆_✱''α ⊂ μ` -/
theorem q90_26 [Reducibility S] (R : Sym V (.rel k k)) (α μ : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R̆ₖ ʻʻₖ μ ⊂ₖ μ)) (iff (α ⊂ₖ μ)
      (R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ μ))) := sorry
/-- ✱90·27 `⊢ :. α ⊂ C'R . ⊃ : α ∪ R̆''μ ⊂ μ . ≡ . R̆_✱''α ∪ R̆''μ ⊂ μ` -/
theorem q90_27 [Reducibility S] (R : Sym V (.rel k k)) (α μ : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (iff (α ∪ₖ R̆ₖ ʻʻₖ μ ⊂ₖ μ)
      (R✱ₖ̆ₖ ʻʻₖ α ∪ₖ R̆ₖ ʻʻₖ μ ⊂ₖ μ))) := sorry

/-! ## ✱90·31 to ✱90·42 -/
/-- ✱90·31 `⊢ . R_✱ = I ↾ C'R ⊍ R_✱ | R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q90_31 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R✱ₖ ❘ₖ R) := sorry
/-- ✱90·311 `⊢ . R_✱ = I ↾ C'R ⊍ R | R_✱`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q90_311 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R ❘ₖ R✱ₖ) := sorry
/-- ✱90·32 `⊢ . R | R_✱ = R ⊍ R | R_✱ | R = R_✱ | R` -/
theorem q90_32 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (R ❘ₖ R✱ₖ =ₖ R ⊍ₖ R ❘ₖ R✱ₖ ❘ₖ R) (R ⊍ₖ R ❘ₖ R✱ₖ ❘ₖ R =ₖ R✱ₖ ❘ₖ R)) := sorry
/-- ✱90·33 `⊢ . R_✱''α = (α ∩ C'R) ∪ R_✱''R''α = (α ∩ C'R) ∪ R''R_✱''α`. R has the premise that some φ! gives it, which
    PM does not print. -/
theorem q90_33 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ ʻʻₖ α =ₖ α ∩ₖ γ ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun γ => symDesc (𝐂ₖ ʻₖ R) fun δ => α ∩ₖ γ ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α =ₖ α ∩ₖ δ ∪ₖ R ʻʻₖ R✱ₖ ʻʻₖ α)) := sorry
/-- ✱90·331 `⊢ . R̆_✱''α = (α ∩ C'R) ∪ R̆_✱''R̆''α = (α ∩ C'R) ∪ R̆''R̆_✱''α` [Proof as in ✱90·33] R has the premise
    that some φ! gives it, which PM does not print. -/
theorem q90_331 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ̆ₖ ʻʻₖ α =ₖ α ∩ₖ γ ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α)
      (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (𝐂ₖ ʻₖ R) fun δ => α ∩ₖ γ ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α ∩ₖ δ ∪ₖ
      R̆ₖ ʻʻₖ R✱ₖ̆ₖ ʻʻₖ α)) := sorry
/-- ✱90·34 `⊢ : α ⊂ C'R . ⊃ . R_✱''α = α ∪ R_✱''R''α = α ∪ R''R_✱''α` [✱90·33 . ✱22·621] -/
theorem q90_34 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (QF.and (R✱ₖ ʻʻₖ α =ₖ α ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α)
      (α ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α =ₖ α ∪ₖ R ʻʻₖ R✱ₖ ʻʻₖ α))) := sorry
/-- ✱90·341 `⊢ : α ⊂ C'R . ⊃ . R̆_✱''α = α ∪ R̆_✱''R̆''α = α ∪ R̆''R̆_✱''α` [✱90·331 . ✱22·621] -/
theorem q90_341 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (QF.and (R✱ₖ̆ₖ ʻʻₖ α =ₖ α ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α)
      (α ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α ∪ₖ R̆ₖ ʻʻₖ R✱ₖ̆ₖ ʻʻₖ α))) := sorry
/-- ✱90·35 `⊢ :. xR | R_✱z . ⊃ : R̆''μ ⊂ μ . R⃖'x ⊂ μ . ⊃_μ . z ∈ μ` -/
theorem q90_35 [Reducibility S] (R : Sym V (.rel k k)) (x z : Sym V k) :
    QThm S (imp (symHolds x (R ❘ₖ R✱ₖ) z) (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x)
      fun α => α ⊂ₖ μ)) (z ∈ₖ μ))) := sorry
/-- ✱90·351 `⊢ :. R̆''μ ⊂ μ . R⃖'x ⊂ μ . ⊃_μ . z ∈ μ : ⊃ . xR | R_✱z`. x has the premise that some φ! gives it, which PM
    does not print. -/
theorem q90_351 [Reducibility S] (R : Sym V (.rel k k)) (z : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x) fun α => α ⊂ₖ μ)) (z ∈ₖ μ))
      (symHolds x (R ❘ₖ R✱ₖ) z)) := sorry
/-- ✱90·36 `⊢ :. xR | R_✱z . ≡ : R̆''μ ⊂ μ . R⃖'x ⊂ μ . ⊃_μ . z ∈ μ` [✱90·35·351] x has the premise that some φ! gives
    it, which PM does not print. -/
theorem q90_36 [Reducibility S] (R : Sym V (.rel k k)) (z : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (symHolds x (R ❘ₖ R✱ₖ) z) (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x)
      fun α => α ⊂ₖ μ)) (z ∈ₖ μ))) := sorry
/-- ✱90·4 `⊢ . (R_✱)_✱ = R_✱` -/
theorem q90_4 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ✱ₖ =ₖ R✱ₖ) := sorry
/-- ✱90·41 `⊢ . C'P_✱ ⥏ α = α ∩ C'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q90_41 [Reducibility S] (α : Sym V (.cls k)) {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ (P✱ₖ ⥏ₖ α)) fun γ => symDesc (𝐂ₖ ʻₖ P) fun δ => γ =ₖ α ∩ₖ δ) := sorry
/-- ✱90·42 `⊢ . (Q_✱ ⥏ α)_✱ = Q_✱ ⥏ α` -/
theorem q90_42 [Reducibility S] (Q : Sym V (.rel k k)) (α : Sym V (.cls k)) : QThm S ((Q✱ₖ ⥏ₖ α)✱ₖ =ₖ Q✱ₖ ⥏ₖ α) := sorry

/-- ✱90·02 `R̆_✱ = Cnv'R_✱` Df (p. 577) "serves merely to decide the ambiguity between (R̆)_✱ and Cnv'R_✱" (p. 576). It
    is the converse of R_✱ (✱31·02), written `R✱ₖ̆ₖ`, and this theorem says that Cnv'R_✱ is that relation, for any R. -/
theorem check_star90_02 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ) fun T => R✱ₖ̆ₖ =ₖ T) :=
  (qrelCnv.is (qgivenAncestral R)).eqR .id ((Arg.isKind _).reflX (qkfunConv.1 _))
end PM

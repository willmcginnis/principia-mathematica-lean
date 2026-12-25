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

  State of the file: all 43 are stated and proved.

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
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 28
  propositions ask nothing of theirs, ✱90·112 aside. Without its premises none of the 15 is a theorem for every Lean
  function in the place of the letter (the counter-models at the end, one for each of the 16 letters and one for φ).
  For relations between terms, terms and classes of terms the premises on the letters are theorems; four such cases
  are in `check_star90_terms`.

  φ in ✱90·112 stands for a function of a thing, and has the premise that identical things have equivalent φ, as ψ has
  in ✱71·32.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In I ↾ C'R and α ∩ C'R the description is C'R. In ✱90·01 C'R has the scope x ∈ C'R.

  Brackets. R̆_✱ is the converse of R_✱ and not (R̆)_✱, and R_✱² is (R_✱)² (pp. 578, 580). R | R_✱ | R is (R | R_✱) | R.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. No difference in a statement and no slip of the print in one was found. In
  the Dem. of ✱90·17, where ✱90·1 is taken with a class for μ, the print has R⃖'x for R⃖_✱'x (p. 580), and so has the
  transcription.
  Every line of the Dem.s was also read for a line that is false, or that needs a hypothesis that is not printed. None
  was found. That is a reading, and not a proof of the lines.

  The ledger `data/star90_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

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
/-- ✱90·1 `⊢ :. xR_✱y . ≡ : x ∈ C'R : R̆''μ ⊂ μ . x ∈ μ . ⊃_μ . y ∈ μ` [✱21·3 . (✱90·01)] The hint. -/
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
/-- ✱90·101 `⊢ : R̆''μ ⊂ μ . ≡ . R''−μ ⊂ −μ`. PM's Dem., the two halves apart. -/
theorem q90_101 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls k)) :
    QThm S (iff (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (R ʻʻₖ −ₖμ ⊂ₖ −ₖμ)) :=
  qiffI (qherCompl (QL.t2_08 _)) (qherMake fun φ θ => qsyl (qrefute (A := Arg.app k θ ∼∈ₖ μ) (B := Arg.app k φ ∈ₖ μ)
    (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qoutTake (qbackTake (qweak (QL.t3_26 _ _))
      (qoutMake (qput ((Arg.isKind k).red_p θ)) (QL.t3_27 _ _)) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
    (QL.t2_14 _))
/-- ✱90·102 `⊢ :. R̆''μ ⊂ μ . x ∈ μ . ⊃_μ . y ∈ μ : ≡ : R''μ ⊂ μ . y ∈ μ . ⊃_μ . x ∈ μ`. "✱90·102 is a lemma for
    ✱90·11" (p. 577). PM's Dem., the two halves apart, with −μ for μ in each. x and y have the premise that some φ!
    gives each, which PM does not print (`not_qthm_star90_102_without_given_x`,
    `not_qthm_star90_102_without_given_y`). -/
theorem q90_102 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x))
    {y : Sym V k} (hy : QThm S (symGiven y)) :
    QThm S (iff (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (x ∈ₖ μ)) (y ∈ₖ μ)) (symAll fun μ => imp
      (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ))) :=
  qiffI (q10_11_21 fun m => qded (qsyl
    (qrefute (A := x ∼∈ₖ Arg.app (.cls k) m) (B := y ∈ₖ Arg.app (.cls k) m)
      (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qoutTake (qimpMpH (qcomp
        (qweak (qbackCompl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qoutMake (qput hx) (QL.t3_27 _ _)))
        (qweak (qweak (Kind.all_at (qextAncestralAt R̆ₖ x y) (Arg.given_of_ext (qextCompl _)))))))) (QL.t2_14 _)))
    (q10_11_21 fun m => qded (qsyl
      (qrefute (A := y ∼∈ₖ Arg.app (.cls k) m) (B := x ∈ₖ Arg.app (.cls k) m)
        (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qoutTake (qimpMpH (qcomp
          (qweak (qherCompl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qoutMake (qput hy) (QL.t3_27 _ _)))
          (qweak (qweak (Kind.all_at (qextAncestralAt R y x) (Arg.given_of_ext (qextCompl _)))))))) (QL.t2_14 _)))
/-- ✱90·11 `⊢ :. xR_✱y . ≡ : x ∈ C'R : R''μ ⊂ μ . y ∈ μ . ⊃_μ . x ∈ μ` [✱90·1·102] The hint, by the lines of ✱90·102.
    y has the premise that some φ! gives it, which PM does not print (`not_qthm_star90_11_without_given`). -/
theorem q90_11 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) {y : Sym V k} (hy : QThm S (symGiven y)) :
    QThm S (iff (symHolds x R✱ₖ y) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symAll fun μ => imp
      (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)))) :=
  qiffI (qcomp (qsyl (qancLeft (QL.t2_08 _)) (qiffMpr (qinField R x))) (q10_11_21 fun _ => qded
      (qancTakeBack (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
    (qancMakeBack (qsyl (QL.t3_26 _ _) (qiffMp (qinField R x))) (qput hy) (QL.t3_27 _ _))
/-- ✱90·111 `⊢ :: xR_✱y . ≡ :. x ∈ C'R :. z ∈ μ . zRw . ⊃_{z,w} . w ∈ μ : x ∈ μ : ⊃_μ . y ∈ μ` [✱90·1 . ✱37·171] The
    hint. -/
theorem q90_111 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symHolds x R✱ₖ y) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symAll fun μ => imp
      (QF.and (symAll fun z => symAll fun w => imp (QF.and (z ∈ₖ μ) (symHolds z R w)) (w ∈ₖ μ)) (x ∈ₖ μ))
      (y ∈ₖ μ)))) :=
  qiffTrans (q90_1 R x y) (qandCongrR _ (q10_11_271 fun _ =>
    qimpIffCongr (qandCongrL _ (qsym37_171 R _ _)) (qiffI (QL.t2_08 _) (QL.t2_08 _))))
/-- ✱90·112 `⊢ :. xR_✱y : φz . zRw . ⊃_{z,w} . φw : φx : ⊃ . φy`. It is the principle of induction for R_✱: "if xR_✱y
    and if φẑ is a hereditary property belonging to x, then it belongs to y" (p. 576). PM's Dem., ẑ(φz) being the μ. φ
    has the premise that identical things have equivalent φ, which PM does not print
    (`not_qthm_star90_112_without_ext`). -/
theorem q90_112 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k)
    {φ : Sym V k → QF V} (hφ : Kind.Ext S (Arg.el k) φ) :
    QThm S (imp (QF.and (QF.and (symHolds x R✱ₖ y) (symAll fun z => symAll fun w => imp (QF.and (φ z)
      (symHolds z R w)) (φ w))) (φ x)) (φ y)) :=
  have h := QL.t3_26 (S := S) (QF.and (symHolds x R✱ₖ y) (symAll fun z => symAll fun w => imp (QF.and (φ z)
    (symHolds z R w)) (φ w))) (φ x)
  qancInd hφ (qsyl h (QL.t3_26 _ _)) (fun ζ θ => qimpMpH (QL.t3_27 _ _) (qweak (qsyl (qsyl h (QL.t3_27 _ _))
    (q11_1 (fun ζ θ => imp (QF.and (φ (Arg.app k ζ)) (symHolds (Arg.app k ζ) R (Arg.app k θ))) (φ (Arg.app k θ)))
      ζ θ)))) (QL.t3_27 _ _)
/-- ✱90·12 `⊢ : x ∈ C'R . ≡ . xR_✱x`. PM's Dem. -/
theorem q90_12 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symHolds x R✱ₖ x)) :=
  qiffI (qancSelf (qiffMp (qinField R x))) (qsyl (qancLeft (QL.t2_08 _)) (qiffMpr (qinField R x)))
/-- ✱90·13 `⊢ : xR_✱y . ⊃ . x, y ∈ C'R . xR_✱x . yR_✱y`. PM's Dem. -/
theorem q90_13 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (imp (symHolds x R✱ₖ y) (QF.and (QF.and (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ)
      (symDesc (𝐂ₖ ʻₖ R) fun γ => y ∈ₖ γ)) (symHolds x R✱ₖ x)) (symHolds y R✱ₖ y))) :=
  have l := qancLeft (QL.t2_08 (S := S) (symHolds x R✱ₖ y))
  have r := qancRight (QL.t2_08 (S := S) (symHolds x R✱ₖ y))
  qcomp (qcomp (qcomp (qsyl l (qiffMpr (qinField R x))) (qsyl r (qiffMpr (qinField R y)))) (qancSelf l)) (qancSelf r)
/-- ✱90·131 `⊢ :. xR_✱y . ≡ : y ∈ C'R : R''μ ⊂ μ . y ∈ μ . ⊃_μ . x ∈ μ`. "The following proposition is a lemma for
    ✱90·132" (p. 578). PM's Dem., the two halves apart, by the lines of ✱90·102. -/
theorem q90_131 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (symHolds x R✱ₖ y) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => y ∈ₖ γ) (symAll fun μ => imp
      (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)))) :=
  have f := qsyl (QL.t3_26 (S := S) _ (symAll fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)))
    (qiffMp (qinField R y))
  qiffI (qcomp (qsyl (qancRight (QL.t2_08 _)) (qiffMpr (qinField R y))) (q10_11_21 fun _ => qded
      (qancTakeBack (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
    (qancMakeBack (qimpMpH (qcomp (qbackMake fun _ _ => qfieldLeft (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) f)
      (qsyl (QL.t3_27 _ _) (Kind.all_at (qextAncestralAt R y x) (qkfunField.1 R))))
      (qsyl f (qmemGiven y _)) (QL.t3_27 _ _))
/-- ✱90·132 `⊢ . (R̆)_✱ = R̆_✱`. R̆_✱ is Cnv'R_✱ (✱90·02). PM's Dem. -/
theorem q90_132 [Reducibility S] (R : Sym V (.rel k k)) : QThm S ((R̆ₖ)✱ₖ =ₖ R✱ₖ̆ₖ) :=
  qsymEqRI (qgivenAncestral _) (qkfunConv.1 _) fun φ θ =>
    let y := Arg.app k φ
    let x := Arg.app k θ
    have f := qiffTrans (qinField (S := S) R̆ₖ y) (qiffTrans (qsym33_132 _ _)
      (qiffTrans (q10_11_281 fun _ => qiffTrans (qorIffCongr (qsym31_11 R _ _) (qsym31_11 R _ _)) (QL.t4_31 _ _))
        (qiffSymm (qiffTrans (qinField R y) (qsym33_132 R y)))))
    have c : ∀ μ : Sym V (.cls k), QThm S (iff (R̆ₖ̆ₖ ʻʻₖ μ ⊂ₖ μ) (R ʻʻₖ μ ⊂ₖ μ)) := fun _ =>
      qiffI (qbackMake fun _ _ => qherTake (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
        (qherMake fun _ _ => qbackTake (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
    qiffTrans (q90_1 R̆ₖ y x) (qiffTrans (qandIffCongr f (q10_11_271 fun _ =>
      qimpIffCongr (qandCongrL _ (c _)) (qiffI (QL.t2_08 _) (QL.t2_08 _))))
      (qiffSymm (qiffTrans (qsym31_11 R✱ₖ x y) (q90_131 R x y))))

/-! ## ✱90·14 to ✱90·18 -/
/-- For any R and x, x belongs to the domain of R_✱ exactly when x belongs to the field of R. -/
theorem qancDom [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (iff (x ∈ₖ symDomCls R✱ₖ) (x ∈ₖ symFldCls R)) :=
  qiffI (qdomOut (QL.t2_08 _) fun _ => qancLeft (QL.t3_27 _ _)) (qdomHas (qancSelf (QL.t2_08 _)))
/-- For any R and x, x belongs to the field of R_✱ exactly when x belongs to the field of R. -/
theorem qancField [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (iff (x ∈ₖ symFldCls R✱ₖ) (x ∈ₖ symFldCls R)) :=
  qiffI (qexOut (qiffMp (qsym33_132 _ _)) fun _ =>
      qorOut (QL.t3_27 _ _) (qancLeft (QL.t3_27 _ _)) (qancRight (QL.t3_27 _ _)))
    (qfieldLeft (qancSelf (QL.t2_08 _)))
/-- ✱90·14 `⊢ . D'R_✱ = ᗡ'R_✱ = C'R_✱ = C'R`. PM's Dem. R has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star90_14_without_given`). -/
theorem q90_14 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R✱ₖ) fun α => symDesc (ᗡₖ ʻₖ R✱ₖ) fun β => α =ₖ β)
      (symDesc (ᗡₖ ʻₖ R✱ₖ) fun α => symDesc (𝐂ₖ ʻₖ R✱ₖ) fun β => α =ₖ β)) (symDesc (𝐂ₖ ʻₖ R✱ₖ)
      fun α => symDesc (𝐂ₖ ʻₖ R) fun β => α =ₖ β)) :=
  have g := qgivenAncestral (S := S) R
  have c : ∀ x : Sym V k, QThm S (iff (x ∈ₖ symCdomCls R✱ₖ) (x ∈ₖ symFldCls R)) := fun _ =>
    qiffI (qcdomOut (QL.t2_08 _) fun _ => qancRight (QL.t3_27 _ _)) (qcdomHas (qancSelf (QL.t2_08 _)))
  qandI (qandI ((qrelDom.is g).eq (qrelCdom.is g) .id .id
        (qsymEqI (qkfunDom.1 _) (qkfunCdom.1 _) fun _ => qiffTrans (qancDom R _) (qiffSymm (c _))))
      ((qrelCdom.is g).eq (qrelField.is g) .id .id
        (qsymEqI (qkfunCdom.1 _) (qkfunField.1 _) fun _ => qiffTrans (c _) (qiffSymm (qancField R _)))))
    ((qrelField.is g).eq (qrelField.is hR) .id .id
      (qsymEqI (qkfunField.1 _) (qkfunField.1 _) fun _ => qancField R _))
/-- ✱90·141 `⊢ : ∃̇!R_✱ . ≡ . ∃̇!R` [✱90·14 . ✱33·24] By ✱33·24, the two fields having the same members. So R has no
    premise, although ✱90·14 has one. -/
theorem q90_141 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (iff (∃̇!ₖ R✱ₖ) (∃̇!ₖ R)) :=
  qiffTrans (qiffSymm (qsym33_24 _)) (qiffTrans (q10_11_281 fun _ => qancField R _) (qsym33_24 R))
/-- For any R the identity limited to the field of R is contained in R_✱. -/
theorem qancId [Reducibility S] (R : Sym V (.rel k k)) : QThm S (𝐈ₖ ↾ₖ symFldCls R ⪽ₖ R✱ₖ) :=
  q10_11 fun _ => q10_11 fun θ => qextPut (G := fun x => symHolds x R✱ₖ (Arg.app k θ)) (qextHoldsL _ _)
    (qsyl (qlimL (QL.t2_08 _)) (qiffMp (q50_1 _ _))) (qancSelf (qlimR (QL.t2_08 _)))
/-- ✱90·15 `⊢ . I ↾ C'R ⪽ R_✱`. I ↾ C'R "may be conveniently regarded as the 0th power of R" (p. 579). PM's Dem. R has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star90_15_without_given`). -/
theorem q90_15 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => 𝐈ₖ ↾ₖ γ ⪽ₖ R✱ₖ) :=
  QThm.mp (qancId R) (qiffMpr ((qrelField.is hR).at (qextLimSub _ _)))
/-- ✱90·151 `⊢ . R ⪽ R_✱`. One step from xR_✱x, which holds since x ∈ C'R. PM goes by ✱90·111. -/
theorem q90_151 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ⪽ₖ R✱ₖ) :=
  q10_11 fun _ => q10_11 fun _ => have h := QL.t2_08 _; qancStep (qancSelf (qfieldLeft h)) h
/-- ✱90·16 `⊢ . R_✱ | R ⪽ R_✱`. PM's Dem. -/
theorem q90_16 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ❘ₖ R ⪽ₖ R✱ₖ) :=
  q10_11 fun _ => q10_11 fun _ => qprodOut (QL.t2_08 _) fun _ =>
    qancStep (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
/-- ✱90·161 `⊢ : S ⪽ R_✱ . ⊃ . S | R ⪽ R_✱`. PM's Dem. -/
theorem q90_161 [Reducibility S] (R T : Sym V (.rel k k)) : QThm S (imp (T ⪽ₖ R✱ₖ) (T ❘ₖ R ⪽ₖ R✱ₖ)) :=
  qrSubTrans (qprodMono (QL.t2_08 _) (qput (qsym23_42 R))) (qput (q90_16 R))
/-- ✱90·162 `⊢ . R² ⪽ R_✱` [✱90·151·161] The hint. -/
theorem q90_162 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ❘ₖ R ⪽ₖ R✱ₖ) :=
  QThm.mp (q90_151 R) (q90_161 R R)
/-- ✱90·163 `⊢ . R̆''R⃖_✱'x ⊂ R⃖_✱'x` [✱37·301 . ✱32·19 . ✱90·16] It says that R⃖_✱'x is a hereditary class. At each
    member of R⃖_✱'x, by ✱37·171 and line (4) of the Dem. of ✱90·16, and not by ✱37·301. x has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star90_163_without_given`). -/
theorem q90_163 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => R̆ₖ ʻʻₖ α ⊂ₖ β) :=
  have d := (qrelRelata R✱ₖ).is hx
  QThm.mp (QThm.mp (q10_11 fun _ => q10_11 fun _ =>
      qsyl (qancStep (qsyl (QL.t3_26 _ _) (qiffMp (qmemRelata _ _ _))) (QL.t3_27 _ _))
        (qiffMpr (qmemRelata _ _ _))) (qiffMpr (qsym37_171 R _ _)))
    (qiffMpr (d.at2 d (G := fun α β => R̆ₖ ʻʻₖ α ⊂ₖ β) (qextImgSub _) fun _ => qextSubR _))
/-- ✱90·164 `⊢ . R̆''R̆_✱''α ⊂ R̆_✱''α` [✱37·33·201 . ✱90·16] At each member of R̆_✱''α, by ✱37·171 and line (4) of
    the Dem. of ✱90·16, and not by ✱37·33 and ✱37·201. -/
theorem q90_164 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (R̆ₖ ʻʻₖ R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α) :=
  QThm.mp (q10_11 fun _ => q10_11 fun _ =>
    qexOut (qsyl (QL.t3_26 _ _) (qiffMp (qsym37_105 R✱ₖ α _))) fun _ =>
      qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qconvIn (qancStep (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (QL.t3_27 _ _)))))
        (qimgHas _ _ _ _)) (qiffMpr (qsym37_171 R _ _))
/-- From xR_✱y and yR_✱z under H, xR_✱z follows under H. -/
theorem qancTrans [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y z : Sym V k}
    (h : QThm S (imp H (symHolds x R✱ₖ y))) (t : QThm S (imp H (symHolds y R✱ₖ z))) :
    QThm S (imp H (symHolds x R✱ₖ z)) :=
  qancMake (qancLeft h) fun _ =>
    have c := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    qancTake (qweak t) c (qancTake (qweak h) c (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- ✱90·17 `⊢ . R_✱² = R_✱`. "Note that R_✱² means (R_✱)², not (R²)_✱" (p. 580). If xR_✱y and yR_✱z, then z is in
    every hereditary class to which x belongs, since y is (`qancTrans`). PM takes the one class R⃖_✱'x, by ✱90·163;
    where the Dem. puts it for μ, the print has R⃖'x (p. 580). -/
theorem q90_17 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ❘ₖ R✱ₖ =ₖ R✱ₖ) :=
  qsymEqRI (qgivenRProd _ _) (qgivenAncestral R) fun _ _ =>
    qiffI (qprodOut (QL.t2_08 _) fun _ =>
        qancTrans (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qprodIn (QL.t2_08 _) (qancSelf (qancRight (QL.t2_08 _))))
/-- ✱90·171 `⊢ . R̆_✱''R̆_✱''α = R̆_✱''α` [✱90·17 . ✱37·33] The hint. -/
theorem q90_171 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (R✱ₖ̆ₖ ʻʻₖ R✱ₖ̆ₖ ʻʻₖ α =ₖ R✱ₖ̆ₖ ʻʻₖ α) :=
  qsymEqTrans (qsymEqSymm (qsym37_33 _ _ _)) (QThm.mp
    (qsymEqTrans (qsymEqSymm (qsym34_2 R✱ₖ R✱ₖ)) (QThm.mp (q90_17 R) (qkfunConv.2 _ _))) (qmapImgRel α _ _))
/-- ✱90·172 `⊢ . R | R_✱ ⪽ R_✱`. If xRy, a hereditary class to which x belongs has y, and so all to which y has R_✱
    (`qancStepBack`). PM goes by ✱90·151 and ✱90·17. -/
theorem q90_172 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ❘ₖ R✱ₖ ⪽ₖ R✱ₖ) :=
  q10_11 fun _ => q10_11 fun _ => qprodOut (QL.t2_08 _) fun _ =>
    qancStepBack (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
/-- ✱90·18 `⊢ : P ⪽ Q . ⊃ . P_✱ ⪽ Q_✱`. PM's Dem. -/
theorem q90_18 [Reducibility S] (P Q : Sym V (.rel k k)) : QThm S (imp (P ⪽ₖ Q) (P✱ₖ ⪽ₖ Q✱ₖ)) :=
  qrSubOf fun _ _ => qancMake (qsubTake (qfieldMono (QL.t3_26 _ _)) (qancLeft (QL.t3_27 _ _))) fun _ =>
    qancTake (qweak (QL.t3_27 _ _)) (qherMake fun _ _ =>
      qherTake (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qrSubTake (qweak (qweak (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))

/-! ## ✱90·21 to ✱90·27 -/
/-- For any R and α, α is contained in the field of R exactly when α is contained in R̆_✱''α. -/
theorem qancImageSub [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (α ⊂ₖ symFldCls R) (α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α)) :=
  qiffI (q10_11_21 fun _ => qded (qsyl
      (qcomp (QL.t3_27 _ _) (qconvIn (qancSelf (qsubTake (QL.t3_26 _ _) (QL.t3_27 _ _))))) (qimgHas _ _ _ _)))
    (q10_11_21 fun _ => qded (qcdomOut
      (qsubTake (qput (qsym37_16 _ _)) (qsubTake (QL.t3_26 _ _) (QL.t3_27 _ _))) fun _ =>
        qancRight (QL.t3_27 _ _)))
/-- ✱90·21 `⊢ : α ⊂ C'R . ≡ . α ⊂ R̆_✱''α . ≡ . α ⊂ R_✱''α`. PM's Dem. R has the premise that some φ! gives it, which
    PM does not print (`not_qthm_star90_21_without_given`). -/
theorem q90_21 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α)) (iff (α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α)
      (α ⊂ₖ R✱ₖ ʻʻₖ α))) :=
  have a := qancImageSub (S := S) R α
  have b : QThm S (iff (α ⊂ₖ symFldCls R) (α ⊂ₖ R✱ₖ ʻʻₖ α)) :=
    qiffI (q10_11_21 fun _ => qded (qsyl
        (qcomp (QL.t3_27 _ _) (qancSelf (qsubTake (QL.t3_26 _ _) (QL.t3_27 _ _)))) (qimgHas _ _ _ _)))
      (q10_11_21 fun _ => qded (qsyl
        (qsubTake (qput (qsym37_15 _ _)) (qsubTake (QL.t3_26 _ _) (QL.t3_27 _ _))) (qiffMp (qancDom R _))))
  qandI (qiffTrans ((qrelField.is hR).at (qextSubR α)) a) (qiffTrans (qiffSymm a) b)
/-- ✱90·22 `⊢ : R̆''α ⊂ α . ≡ . R̆_✱''α ⊂ α`. "the classes that are hereditary with respect to R are the same as those
    that are hereditary with respect to R_✱" (p. 577). PM's Dem. -/
theorem q90_22 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (R̆ₖ ʻʻₖ α ⊂ₖ α) (R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ α)) :=
  qiffI (qherMake fun _ _ => qancTake (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (QL.t3_26 _ _)
      (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
    (qherMake fun _ _ => qherTake (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qrSubTake (qput (q90_151 R)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
/-- ✱90·23 `⊢ : α ⊂ C'R . R̆''α ⊂ α . ≡ . α = R̆_✱''α` [✱90·21·22] It "is useful in the theory of sections of a series
    (✱211)" (p. 581). The hint, with ✱20·43. R and α have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star90_23_without_given_R`, `not_qthm_star90_23_without_given_α`). -/
theorem q90_23 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R̆ₖ ʻʻₖ α ⊂ₖ α)) (α =ₖ R✱ₖ̆ₖ ʻʻₖ α)) :=
  qiffTrans (qandIffCongr (QThm.mp (q90_21 α hR) (QL.t3_26 _ _)) (q90_22 R α))
    (qiffSymm (qiffTrans (qsym20_43 hα (qsymGivenImg _ _)) (q10_22 _ _)))
/-- ✱90·24 `⊢ : R̆''μ ⊂ μ . α ⊂ μ . ⊃ . R̆_✱''α ⊂ μ`. PM's Dem. -/
theorem q90_24 [Reducibility S] (R : Sym V (.rel k k)) (α μ : Sym V (.cls k)) :
    QThm S (imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (α ⊂ₖ μ)) (R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ μ)) :=
  qsubTrans (qsyl (QL.t3_27 _ _) (qsym37_2 _ _ _)) (qsyl (QL.t3_26 _ _) (qiffMp (q90_22 R μ)))
/-- ✱90·25 `⊢ : α ⊂ C'R . R̆_✱''α ⊂ μ . ⊃ . α ⊂ μ`. PM's Dem. -/
theorem q90_25 [Reducibility S] (R : Sym V (.rel k k)) (α μ : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ μ)) (α ⊂ₖ μ)) :=
  qsubTrans (qsyl (qsubFieldClass (QL.t3_26 _ _)) (qiffMp (qancImageSub R α))) (QL.t3_27 _ _)
/-- ✱90·26 `⊢ :. α ⊂ C'R . R̆''μ ⊂ μ . ⊃ : α ⊂ μ . ≡ . R̆_✱''α ⊂ μ`. PM's Dem. -/
theorem q90_26 [Reducibility S] (R : Sym V (.rel k k)) (α μ : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R̆ₖ ʻʻₖ μ ⊂ₖ μ)) (iff (α ⊂ₖ μ)
      (R✱ₖ̆ₖ ʻʻₖ α ⊂ₖ μ))) :=
  qiffUnder (qded (qsyl (qcomp (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)) (q90_24 R α μ)))
    (qded (qsyl (qcomp (qweak (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q90_25 R α μ)))
/-- ✱90·27 `⊢ :. α ⊂ C'R . ⊃ : α ∪ R̆''μ ⊂ μ . ≡ . R̆_✱''α ∪ R̆''μ ⊂ μ`. PM's Dem. -/
theorem q90_27 [Reducibility S] (R : Sym V (.rel k k)) (α μ : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (iff (α ∪ₖ R̆ₖ ʻʻₖ μ ⊂ₖ μ)
      (R✱ₖ̆ₖ ʻʻₖ α ∪ₖ R̆ₖ ʻʻₖ μ ⊂ₖ μ))) :=
  qimpIffTransL (qiffTrans (qiffSymm (qsym22_59 _ _ _)) (QL.t4_3 _ _))
    (qimpIffTransR (qsyl (qded (q90_26 R α μ)) (qiffMp (QL.t5_32 _ _ _)))
      (qiffTrans (QL.t4_3 _ _) (qsym22_59 _ _ _)))

/-! ## ✱90·31 to ✱90·42 -/
/-- For any R, R_✱ is the sum of the identity on its field and R_✱ | R. -/
theorem qancLast [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (R✱ₖ =ₖ 𝐈ₖ ↾ₖ symFldCls R ⊍ₖ R✱ₖ ❘ₖ R) :=
  let T := 𝐈ₖ ↾ₖ symFldCls R ⊍ₖ R✱ₖ ❘ₖ R
  have b : QThm S (T ⪽ₖ R✱ₖ) := q10_11 fun _ => q10_11 fun _ =>
    qrJoinOut (QL.t2_08 _) (qrSubTake (qput (qancId R)) (QL.t3_27 _ _))
      (qrSubTake (qput (q90_16 R)) (QL.t3_27 _ _))
  qsymEqRI (qgivenAncestral R) (qgivenRUnion _ _) fun φ θ =>
    have h := QL.t2_08 (S := S) (symHolds (Arg.app k φ) R✱ₖ (Arg.app k θ))
    qiffI (qancInd (qextHoldsR T (Arg.app k φ)) h
        (fun _ _ => qrJoinR (qprodIn (qrSubTake (qput b) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
        (qrJoinL (qlimIn (qsyl (qeqSelf (qsyl h (qholdsLeft _ _ _))) (qiffMpr (q50_1 _ _))) (qancLeft h))))
      (qrSubTake (qput b) (QL.t2_08 _))
/-- ✱90·31 `⊢ . R_✱ = I ↾ C'R ⊍ R_✱ | R`. PM's Dem. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star90_31_without_given`). -/
theorem q90_31 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R✱ₖ ❘ₖ R) :=
  (qrelField.is hR).eqR ((qmapRUnionL _).comp (qmapLim 𝐈ₖ)) (qancLast R)
/-- For any R, R_✱ is the sum of the identity on its field and R | R_✱. -/
theorem qancFirst [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (R✱ₖ =ₖ 𝐈ₖ ↾ₖ symFldCls R ⊍ₖ R ❘ₖ R✱ₖ) :=
  let T := 𝐈ₖ ↾ₖ symFldCls R ⊍ₖ R ❘ₖ R✱ₖ
  have b : QThm S (T ⪽ₖ R✱ₖ) := q10_11 fun _ => q10_11 fun _ =>
    qrJoinOut (QL.t2_08 _) (qrSubTake (qput (qancId R)) (QL.t3_27 _ _))
      (qrSubTake (qput (q90_172 R)) (QL.t3_27 _ _))
  qsymEqRI (qgivenAncestral R) (qgivenRUnion _ _) fun φ θ =>
    have h := QL.t2_08 (S := S) (symHolds (Arg.app k φ) R✱ₖ (Arg.app k θ))
    qiffI (qancIndBack (φ := fun z => symHolds z T (Arg.app k θ)) (qextHoldsL _ _) h
        (fun _ _ => qrJoinR (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qrSubTake (qput b) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))
        (qrJoinL (qlimIn (qsyl (qeqSelf (qsyl h (qholdsRight _ _ _))) (qiffMpr (q50_1 _ _))) (qancRight h))))
      (qrSubTake (qput b) (QL.t2_08 _))
/-- ✱90·311 `⊢ . R_✱ = I ↾ C'R ⊍ R | R_✱`. As ✱90·31, by induction from y back to x (`qancIndBack`) and ✱90·172. PM
    has it from ✱90·31 for R̆, by ✱90·132. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star90_311_without_given`). -/
theorem q90_311 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R ❘ₖ R✱ₖ) :=
  (qrelField.is hR).eqR ((qmapRUnionL _).comp (qmapLim 𝐈ₖ)) (qancFirst R)
/-- ✱90·32 `⊢ . R | R_✱ = R ⊍ R | R_✱ | R = R_✱ | R`. PM's Dem., with ✱50·6 and ✱50·61 for ✱50·64 and ✱50·65. -/
theorem q90_32 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (R ❘ₖ R✱ₖ =ₖ R ⊍ₖ R ❘ₖ R✱ₖ ❘ₖ R) (R ⊍ₖ R ❘ₖ R✱ₖ ❘ₖ R =ₖ R✱ₖ ❘ₖ R)) :=
  let F := symFldCls R
  let T := R ❘ₖ R✱ₖ ❘ₖ R
  have a : QThm S (R ↾ₖ F ⊍ₖ T =ₖ R ⊍ₖ T) :=
    qsymEqRI (qgivenRUnion _ _) (qgivenRUnion _ _) fun _ _ =>
      qiffTrans (qsym23_34 _ _ _ _) (qiffTrans
        (qorIffCongr (qiffI (qlimL (QL.t2_08 _)) (qlimIn (QL.t2_08 _) (qfieldRight (QL.t2_08 _)))) (QL.t4_2 _))
        (qiffSymm (qsym23_34 _ _ _ _)))
  have b : QThm S (F ↿ₖ R ⊍ₖ T =ₖ R ⊍ₖ T) :=
    qsymEqRI (qgivenRUnion _ _) (qgivenRUnion _ _) fun _ _ =>
      qiffTrans (qsym23_34 _ _ _ _) (qiffTrans (qorIffCongr (qiffTrans (qsym35_1 _ _ _ _)
        (qiffI (QL.t3_27 _ _) (qcomp (qfieldLeft (QL.t2_08 _)) (QL.t2_08 _)))) (QL.t4_2 _))
        (qiffSymm (qsym23_34 _ _ _ _)))
  qandI (qsymEqTrans (qprodPutR R (qancLast R)) (qsymEqTrans (qprodSumR _ _ _)
      (qsymEqTrans ((qmapRUnionR _).put (qsymEqSymm (qsym34_21 R R✱ₖ R)))
        (qsymEqTrans ((qmapRUnionL T).put (q50_6 R F)) a))))
    (qsymEqSymm (qsymEqTrans (qprodPutL (qancFirst R) R) (qsymEqTrans (qprodSumL _ _ _)
      (qsymEqTrans ((qmapRUnionL T).put (q50_61 F R)) b))))
/-- ✱90·33 `⊢ . R_✱''α = (α ∩ C'R) ∪ R_✱''R''α = (α ∩ C'R) ∪ R''R_✱''α`. PM's Dem. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star90_33_without_given`). -/
theorem q90_33 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ ʻʻₖ α =ₖ α ∩ₖ γ ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α) (symDesc (𝐂ₖ ʻₖ R)
      fun γ => symDesc (𝐂ₖ ʻₖ R) fun δ => α ∩ₖ γ ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α =ₖ α ∩ₖ δ ∪ₖ R ʻʻₖ R✱ₖ ʻʻₖ α)) :=
  have d := qrelField.is hR
  have a := qimgSplit (S := S) α (qancLast R)
  have b := qimgSplit (S := S) α (qancFirst R)
  qandI (d.eqR ((qmapUnionL _).comp (qmapInterR α)) a)
    (d.eq d ((qmapUnionL _).comp (qmapInterR α)) ((qmapUnionL _).comp (qmapInterR α))
      (qsymEqTrans (qsymEqSymm a) b))
/-- ✱90·331 `⊢ . R̆_✱''α = (α ∩ C'R) ∪ R̆_✱''R̆''α = (α ∩ C'R) ∪ R̆''R̆_✱''α` [Proof as in ✱90·33] From the converses
    of ✱90·311 and ✱90·31, by the lines of ✱90·33. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star90_331_without_given`). -/
theorem q90_331 [Reducibility S] (α : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ̆ₖ ʻʻₖ α =ₖ α ∩ₖ γ ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α)
      (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (𝐂ₖ ʻₖ R) fun δ => α ∩ₖ γ ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α ∩ₖ δ ∪ₖ
      R̆ₖ ʻʻₖ R✱ₖ̆ₖ ʻʻₖ α)) :=
  have d := qrelField.is hR
  have a := qimgSplit (S := S) α (qconvSplit (qancFirst R))
  have b := qimgSplit (S := S) α (qconvSplit (qancLast R))
  qandI (d.eqR ((qmapUnionL _).comp (qmapInterR α)) a)
    (d.eq d ((qmapUnionL _).comp (qmapInterR α)) ((qmapUnionL _).comp (qmapInterR α))
      (qsymEqTrans (qsymEqSymm a) b))
/-- ✱90·34 `⊢ : α ⊂ C'R . ⊃ . R_✱''α = α ∪ R_✱''R''α = α ∪ R''R_✱''α` [✱90·33 . ✱22·621] The hint, by the lines of
    ✱90·33. Nothing is asked of R, although ✱90·33 has a premise on it: by the hypothesis some φ! gives C'R. -/
theorem q90_34 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (QF.and (R✱ₖ ʻʻₖ α =ₖ α ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α)
      (α ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α =ₖ α ∪ₖ R ʻʻₖ R✱ₖ ʻʻₖ α))) :=
  qsyl (qsubFieldClass (QL.t2_08 _)) (qsplitSub (qimgSplit α (qancLast R)) (qimgSplit α (qancFirst R)))
/-- ✱90·341 `⊢ : α ⊂ C'R . ⊃ . R̆_✱''α = α ∪ R̆_✱''R̆''α = α ∪ R̆''R̆_✱''α` [✱90·331 . ✱22·621] The hint, by the lines
    of ✱90·331. Nothing is asked of R here either. -/
theorem q90_341 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (QF.and (R✱ₖ̆ₖ ʻʻₖ α =ₖ α ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α)
      (α ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α ∪ₖ R̆ₖ ʻʻₖ R✱ₖ̆ₖ ʻʻₖ α))) :=
  qsyl (qsubFieldClass (QL.t2_08 _)) (qsplitSub (qimgSplit α (qconvSplit (qancFirst R)))
    (qimgSplit α (qconvSplit (qancLast R))))
/-- ✱90·35 `⊢ :. xR | R_✱z . ⊃ : R̆''μ ⊂ μ . R⃖'x ⊂ μ . ⊃_μ . z ∈ μ`. PM's Dem. -/
theorem q90_35 [Reducibility S] (R : Sym V (.rel k k)) (x z : Sym V k) :
    QThm S (imp (symHolds x (R ❘ₖ R✱ₖ) z) (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x)
      fun α => α ⊂ₖ μ)) (z ∈ₖ μ))) :=
  q10_11_21 fun m => qded (qprodOut (QL.t3_26 _ _) fun θ =>
    let y := Arg.app k θ
    let μ := Arg.app (.cls k) m
    have r := qsyl (QL.t3_27 _ _) (QL.t3_26 (symHolds x R y) (symHolds y R✱ₖ z))
    have s := qmpIff (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      ((qrelRelata R).atUnder (qsyl r (qholdsLeft _ _ _)) (qextSubL μ))
    qancTake (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (qsubTake s (qsyl r (qiffMpr (qmemRelata R x y)))))
/-- ✱90·351 `⊢ :. R̆''μ ⊂ μ . R⃖'x ⊂ μ . ⊃_μ . z ∈ μ : ⊃ . xR | R_✱z`. PM's Dem., with ✱90·32 for ✱90·172 in line (2)
    too. x has the premise that some φ! gives it, which PM does not print (`not_qthm_star90_351_without_given`). -/
theorem q90_351 [Reducibility S] (R : Sym V (.rel k k)) (z : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (imp (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x) fun α => α ⊂ₖ μ)) (z ∈ₖ μ))
      (symHolds x (R ❘ₖ R✱ₖ) z)) :=
  let T := R ❘ₖ R✱ₖ
  let μ := symRelCls T x
  have e := qsymEqSymm (QThm.mp (q90_32 (S := S) R) (QL.t3_26 _ _))
  have c : QThm S (R̆ₖ ʻʻₖ μ ⊂ₖ μ) :=
    QThm.mp (q10_11 fun _ => q10_11 fun _ =>
      qsyl (qrEqTake (qput e) (qrJoinR (qprodIn (qsyl (QL.t3_26 _ _) (qiffMp (qmemRelata T x _)))
        (QL.t3_27 _ _)))) (qiffMpr (qmemRelata T x _))) (qiffMpr (qsym37_171 R μ μ))
  have s : QThm S (symDesc (R⃖ₖ ʻₖ x) fun α => α ⊂ₖ μ) :=
    QThm.mp (q10_11 fun _ =>
      qsyl (qrEqTake (qput e) (qrJoinL (qiffMp (qmemRelata R x _)))) (qiffMpr (qmemRelata T x _)))
      (qiffMpr (((qrelRelata R).is hx).at (qextSubL μ)))
  have g : Kind.Ext S (Arg.el (.cls k)) fun γ =>
      imp (QF.and (R̆ₖ ʻʻₖ γ ⊂ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun α => α ⊂ₖ γ)) (z ∈ₖ γ) :=
    Kind.ext_imp (Kind.ext_and (qextHereditary _) (Kind.ext_desc _ fun _ => qextSubR _)) (qextMemCls z)
  qsyl (qimpMpH (qput (qandI c s)) (Kind.all_at g ((qkfunRelata T).1 x))) (qiffMp (qmemRelata T x z))
/-- ✱90·36 `⊢ :. xR | R_✱z . ≡ : R̆''μ ⊂ μ . R⃖'x ⊂ μ . ⊃_μ . z ∈ μ` [✱90·35·351] The hint. x has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star90_36_without_given`). -/
theorem q90_36 [Reducibility S] (R : Sym V (.rel k k)) (z : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (symHolds x (R ❘ₖ R✱ₖ) z) (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x)
      fun α => α ⊂ₖ μ)) (z ∈ₖ μ))) :=
  qiffI (q90_35 R x z) (q90_351 R z hx)
/-- ✱90·4 `⊢ . (R_✱)_✱ = R_✱`. PM's Dem. -/
theorem q90_4 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ✱ₖ =ₖ R✱ₖ) :=
  qsymEqRI (qgivenAncestral _) (qgivenAncestral R) fun φ θ =>
    have h := QL.t2_08 (S := S) (symHolds (Arg.app k φ) R✱ₖ✱ₖ (Arg.app k θ))
    qiffI (qancInd (qextHoldsR R✱ₖ (Arg.app k φ)) h
        (fun _ _ => qancTrans (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qancSelf (qsyl (qancLeft h) (qiffMp (qancField R _)))))
      (qrSubTake (qput (q90_151 R✱ₖ)) (QL.t2_08 _))
/-- For any P, α and x, x belongs to the field of P_✱ ⥏ α exactly when x belongs to α and to the field of P. -/
theorem qancLimField [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (iff (x ∈ₖ symFldCls (P✱ₖ ⥏ₖ α)) (x ∈ₖ α ∩ₖ symFldCls P)) :=
  have atPair := fun y z => qiffMp (qsym35_102 (S := S) α P✱ₖ α y z)
  qiffI (qexOut (qiffMp (qsym33_132 _ _)) fun θ =>
      let y := Arg.app k θ
      have a := qsyl (atPair x y) (QL.t3_26 _ _)
      have b := atPair y x
      qorOut (QL.t3_27 _ _)
        (qsyl (QL.t3_27 _ _) (qmeetIn (qsyl a (QL.t3_26 _ _)) (qancLeft (qsyl a (QL.t3_27 _ _)))))
        (qsyl (QL.t3_27 _ _) (qmeetIn (qsyl b (QL.t3_27 _ _))
          (qancRight (qsyl (qsyl b (QL.t3_26 _ _)) (QL.t3_27 _ _))))))
    (qfieldLeft (qsyl (qcomp (qcomp (qmeetL (QL.t2_08 _)) (qancSelf (qmeetR (QL.t2_08 _))))
      (qmeetL (QL.t2_08 _))) (qiffMpr (qsym35_102 α P✱ₖ α x x))))
/-- ✱90·41 `⊢ . C'P_✱ ⥏ α = α ∩ C'P`. At each term: a term of the field is in α and in C'P, and if x is in both then
    xP_✱x. PM goes by ✱37·41 and ✱90·33·331. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star90_41_without_given`). -/
theorem q90_41 [Reducibility S] (α : Sym V (.cls k)) {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ (P✱ₖ ⥏ₖ α)) fun γ => symDesc (𝐂ₖ ʻₖ P) fun δ => γ =ₖ α ∩ₖ δ) :=
  (qrelField.is (qgivenLimBoth α P✱ₖ α)).eq (qrelField.is hP) .id (qmapInterR α)
    (qsymEqI (qkfunField.1 _) (qgivenInter _ _) fun _ => qancLimField P α _)
/-- ✱90·42 `⊢ . (Q_✱ ⥏ α)_✱ = Q_✱ ⥏ α`. PM's Dem., with the lemma of ✱90·41 for ✱90·13 and ✱90·41. -/
theorem q90_42 [Reducibility S] (Q : Sym V (.rel k k)) (α : Sym V (.cls k)) : QThm S ((Q✱ₖ ⥏ₖ α)✱ₖ =ₖ Q✱ₖ ⥏ₖ α) :=
  let T := Q✱ₖ ⥏ₖ α
  have s : QThm S (T ⪽ₖ Q✱ₖ) := q10_11 fun _ => q10_11 fun _ =>
    qsyl (qsyl (qiffMp (qsym35_102 α Q✱ₖ α _ _)) (QL.t3_26 _ _)) (QL.t3_27 _ _)
  have a := QThm.mp s (q90_18 T Q✱ₖ)
  qsymEqRI (qgivenAncestral T) (qgivenLimBoth α Q✱ₖ α) fun φ θ =>
    have h := QL.t2_08 (S := S) (symHolds (Arg.app k φ) T✱ₖ (Arg.app k θ))
    have l := qmeetL (qsyl (qancLeft h) (qiffMp (qancLimField Q α _)))
    have r := qmeetL (qsyl (qancRight h) (qiffMp (qancLimField Q α _)))
    have m := qrEqTake (qput (q90_4 Q)) (qrSubTake (qput a) h)
    qiffI (qsyl (qcomp (qcomp l m) r) (qiffMpr (qsym35_102 _ _ _ _ _)))
      (qrSubTake (qput (q90_151 T)) (QL.t2_08 _))

/-- ✱90·02 `R̆_✱ = Cnv'R_✱` Df (p. 577) "serves merely to decide the ambiguity between (R̆)_✱ and Cnv'R_✱" (p. 576). It
    is the converse of R_✱ (✱31·02), written `R✱ₖ̆ₖ`, and this theorem says that Cnv'R_✱ is that relation, for any R. -/
theorem check_star90_02 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ R✱ₖ) fun T => R✱ₖ̆ₖ =ₖ T) :=
  (qrelCnv.is (qgivenAncestral R)).eqR .id ((Arg.isKind _).reflX (qkfunConv.1 _))
/-- For relations between terms, terms and classes of terms ✱90·11, ✱90·14, ✱90·163 and ✱90·23 hold as printed: each
    premise on a letter is a theorem there. -/
theorem check_star90_terms [Reducibility S] {a : Ty} (R : Sym V (.rel (.ind a) (.ind a))) (x y : Sym V (.ind a))
    (α : Sym V (.cls (.ind a))) :
    QThm S (iff (symHolds x R✱ₖ y) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ)
      (symAll fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)))) ∧
    QThm S (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R✱ₖ) fun α => symDesc (ᗡₖ ʻₖ R✱ₖ) fun β => α =ₖ β)
      (symDesc (ᗡₖ ʻₖ R✱ₖ) fun α => symDesc (𝐂ₖ ʻₖ R✱ₖ) fun β => α =ₖ β))
      (symDesc (𝐂ₖ ʻₖ R✱ₖ) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => α =ₖ β)) ∧
    QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => R̆ₖ ʻʻₖ α ⊂ₖ β) ∧
    QThm S (iff (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R̆ₖ ʻʻₖ α ⊂ₖ α)) (α =ₖ R✱ₖ̆ₖ ʻʻₖ α)) :=
  ⟨q90_11 R x (Arg.given_ind y), q90_14 (Arg.given_rel R), q90_163 R (Arg.given_ind x),
    q90_23 (Arg.given_rel R) (Arg.given_cls α)⟩
/-! ## The premises that PM does not print, 17 letters in 15 propositions

  Without them none is a theorem for every Lean function in the place of the letter.

  | the proposition itself asserts that C'R (or C'P, or R⃖_✱'x) exists | R in ✱90·14, ·15, ·31, ·311, ·33, ·331;
                                                                        P in ·41; x in ·163 |
  | one member asserts that φ! gives the letter, the other holds without | x, y in ✱90·102; y in ·11; R in ·21, ·23;
                                                                        α in ·23; x in ·351, ·36 |
  | φ is not extensional | φ in ✱90·112 |
  Where predicative functions give the letters, as in PM they give every class and every relation (✱20·151, ✱21·151),
  the propositions are PM's. -/
/-! ### What the counter-models of ✱90 use -/
/-- If x is a member of each class that is hereditary with respect to R and has the member y, then some φ! gives x,
    for a y that some φ! gives: V is such a class. -/
theorem qneedHereditary [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) {y : Sym V k} (hy : QThm S (symGiven y)) :
    QThm S (imp (symAll fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)) (symGiven x)) :=
  qsyl (qimpMpH (QL.t2_08 _) (qallUnder (Kind.ext_imp (Kind.ext_and (qextHereditary R) (qextMemCls y)) (qextMemCls x))
    (qput qgivenUniv))) (qsyl (QThm.mp (qandI (qsym24_11 _) (qsym24_104 hy)) (QL.t2_27 _ _)) (qmemGiven x _))
/-- α ⊂ C'Λ̇ with the description under H, if α has no member under H. -/
theorem qnoneField [Reducibility S] {H : QF V} {α : Sym V (.cls k)}
    (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α)))) :
    QThm S (imp H (symDesc (𝐂ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k k))) fun γ => α ⊂ₖ γ)) :=
  qsyl (qnoneSub _ a) (qiffMpr ((qrelField.is qgivenRNull).at (qextSubR α)))
/-- Λ ∈ C'I. -/
theorem qfieldIdent [Reducibility S] : QThm S
  (symDesc (𝐂ₖ ʻₖ (𝐈ₖ : Sym V (.rel (.cls k) (.cls k)))) fun γ => Λₖ ∈ₖ γ) :=
  QThm.mp (QThm.mp (qgivenNull (k := k))
    (qsubTake (qput (QThm.mp (qsym33_161 𝐈ₖ) (QL.t3_26 _ _))) (qextPut (qextMemCls _)
    (qput qdomIdent.1) (qput (qsym24_104 qgivenNull)))))
      (qiffMpr ((qrelField.is qgivenIdent).at (qextMemCls Λₖ)))
/-- A function of a class that is false of α ∪ β as it is written, and true of the class that a variable φ!
    determines: it is not extensional. -/
def joinless (α : Sym V (.cls (.ind .ind))) (x : V .ind) : QF V :=
  QF.casesOn (motive := fun _ => QF V) (α x) (fun _ _ => imp (.atom "p" []) (.atom "p" []))
    (fun _ _ => imp (.atom "p" []) (.atom "p" []))
    (fun _ _ _ => imp (.atom "p" []) (.atom "p" [])) (fun _ => imp (.atom "p" []) (.atom "p" []))
    (fun _ _ => .neg (imp (.atom "p" []) (.atom "p" []))) (@fun _ _ => imp (.atom "p" []) (.atom "p" []))
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- the kind of the classes of these -/
local notation "cl2" => Arg.cls (Arg.cls (Arg.ind Ty.ind))
/-- ✱90·112 is not a theorem for every Lean function φ of a class, in any system: at R = V̇, for an x that a variable
    φ! gives and for y = Λ ∪ Λ, the hypothesis is a theorem with `joinless` for φ, and φy is not. -/
theorem not_qthm_star90_112_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (x y : Sym tagModel.den cl) (φ : Sym tagModel.den cl → QF tagModel.den),
      QThm S (imp (QF.and (QF.and (symHolds x R✱ₖ y) (symAll fun z => symAll fun w =>
        imp (QF.and (φ z) (symHolds z R w)) (φ w))) (φ x)) (φ y)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let θ : tagModel.den (Ty.pred1 .ind) := tagModel.lam1 fun _ => true
  have t := QL.t2_08 (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (.atom "p" [])
  have g : QThm (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (symGiven (Λₖ ∪ₖ Λₖ : Sym tagModel.den cl)) :=
    qgivenUnion _ _
  not_qthm_of_countermodel tagModel (p := .neg (imp (.atom "p" []) (.atom "p" []))) rfl
    (QThm.mp (qandI (qandI (QThm.mp (qsym25_104 ((Arg.isKind cl).red_p θ) g)
      (qrSubTake (qput (q90_151 _)) (QL.t2_08 _)))
      (q10_11 fun _ => q10_11 fun _ => QThm.mp t (QL.t2_02 _ _))) t)
        (qthm_withRed (h 𝐕̇ₖ (Arg.app cl θ) (Λₖ ∪ₖ Λₖ) (joinless · ()))))
/-- ✱90·102 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ and
    y = Λ, if no φ! gives x, then the left member holds, and the right one at μ = V would assert that some φ! gives x.
    -/
theorem not_qthm_star90_102_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl))
      (y : Sym tagModel.den (.cls cl)),
      QThm S (iff (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (x ∈ₖ μ)) (y ∈ₖ μ))
        (symAll fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h Λ̇ₖ taggedCls Λₖ))) (qneedHereditary _ _ qgivenNull)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qmemGiven _ _))))
/-- ✱90·102 is not a theorem for every Lean function y of the type of a class of classes, in any system: at R = Λ̇ and
    x = Λ, if no φ! gives y, then the right member holds, and the left one at μ = V would assert that some φ! gives y.
    -/
theorem not_qthm_star90_102_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl))
      (y : Sym tagModel.den (.cls cl)),
      QThm S (iff (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (x ∈ₖ μ)) (y ∈ₖ μ))
        (symAll fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ Λₖ taggedCls))) (qneedHereditary _ _ qgivenNull)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qmemGiven _ _))))
/-- ✱90·11 is not a theorem for every Lean function y of the type of a class of classes, in any system: at R = I and x
    = Λ, if no φ! gives y, then the right member holds, and the left one asserts that some φ! gives y. -/
theorem not_qthm_star90_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl))
      (y : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds x R✱ₖ y)
        (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => x ∈ₖ γ)
        (symAll fun μ => imp (QF.and (R ʻʻₖ μ ⊂ₖ μ) (y ∈ₖ μ)) (x ∈ₖ μ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h 𝐈ₖ Λₖ taggedCls))) (qholdsRight _ _ _)
    (qcomp (qput qfieldIdent) (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qmemGiven _ _)))))
/-- ✱90·14 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star90_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R✱ₖ) fun α => symDesc (ᗡₖ ʻₖ R✱ₖ) fun β => α =ₖ β)
        (symDesc (ᗡₖ ʻₖ R✱ₖ) fun α => symDesc (𝐂ₖ ʻₖ R✱ₖ) fun β => α =ₖ β))
        (symDesc (𝐂ₖ ʻₖ R✱ₖ) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel))
    (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => (qfieldGiven _ _))))
/-- ✱90·15 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star90_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => 𝐈ₖ ↾ₖ γ ⪽ₖ R✱ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱90·163 is not a theorem for every Lean function x of the type of a class of classes, in any system: the
    proposition itself asserts that R⃖_✱'x exists, and so that some φ! gives x. -/
theorem not_qthm_star90_163_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R✱ₖ⃖ₖ ʻₖ x) fun β => R̆ₖ ʻʻₖ α ⊂ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱90·21 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at α =
    Λ the right member of the first equivalence holds, and the left one asserts that C'R exists, and so that some φ!
    gives R. -/
theorem not_qthm_star90_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α))
        (iff (α ⊂ₖ R✱ₖ̆ₖ ʻʻₖ α) (α ⊂ₖ R✱ₖ ʻʻₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (QThm.mp (qthm_withRed (h Λₖ taggedRel)) (QL.t3_26 _ _)))
    (qfieldGiven _ _) (qput (qsym24_12 _)))
/-- ✱90·23 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at α =
    Λ the right member holds, and the left one asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star90_23_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R̆ₖ ʻʻₖ α ⊂ₖ α)) (α =ₖ R✱ₖ̆ₖ ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel Λₖ))) (qsyl (QL.t3_26 _ _) (qfieldGiven _ _))
    (qput (qsymEqSymm (qsym37_29 _))))
/-- ✱90·23 is not a theorem for every Lean function α of the type of a class of classes, in any system: at R = Λ̇, if
    no φ! gives α, then the left member holds, and the right one asserts that some φ! gives α. -/
theorem not_qthm_star90_23_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (R̆ₖ ʻʻₖ α ⊂ₖ α)) (α =ₖ R✱ₖ̆ₖ ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h Λ̇ₖ taggedCls))) (qeqGivenL _ _)
    (qcomp (qnoneField (qnoneOff _)) (qnoneSub _ (qnoneImg _ (qnoneOff _)))))
/-- ✱90·31 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star90_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R✱ₖ ❘ₖ R) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱90·311 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star90_311_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R ❘ₖ R✱ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱90·33 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star90_33_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ ʻʻₖ α =ₖ α ∩ₖ γ ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α)
        (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (𝐂ₖ ʻₖ R) fun δ => α ∩ₖ γ ∪ₖ R✱ₖ ʻʻₖ R ʻʻₖ α =ₖ α ∩ₖ δ ∪ₖ R
        ʻʻₖ R✱ₖ ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λₖ taggedRel)) (qsyl (QL.t3_26 _ _) (qfieldGiven _ _)))
/-- ✱90·331 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star90_331_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ̆ₖ ʻʻₖ α =ₖ α ∩ₖ γ ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α)
        (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (𝐂ₖ ʻₖ R) fun δ => α ∩ₖ γ ∪ₖ R✱ₖ̆ₖ ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α ∩ₖ δ ∪ₖ R̆ₖ ʻʻₖ
        R✱ₖ̆ₖ ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λₖ taggedRel)) (qsyl (QL.t3_26 _ _) (qfieldGiven _ _)))
/-- ✱90·351 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ and
    z = Λ, if no φ! gives x, then the hypothesis holds, since R⃖'x does not exist, and the consequent asserts that
    some φ! gives x. -/
theorem not_qthm_star90_351_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (z : Sym tagModel.den (.cls cl))
      (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x) fun α => α ⊂ₖ μ)) (z ∈ₖ μ))
        (symHolds x (R ❘ₖ R✱ₖ) z)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls)) (qholdsLeft _ _ _)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qsyl (Kind.descE _) (qfnGiven _ _)))))
/-- ✱90·36 is not a theorem for every Lean function x of the type of a class of classes, in any system: the left
    member asserts that some φ! gives x, and the right one, if no φ! gives x, holds, since R⃖'x does not exist. -/
theorem not_qthm_star90_36_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (z : Sym tagModel.den (.cls cl))
      (x : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds x (R ❘ₖ R✱ₖ) z)
        (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x) fun α => α ⊂ₖ μ)) (z ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ Λₖ taggedCls))) (qholdsLeft _ _ _)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qsyl (Kind.descE _) (qfnGiven _ _)))))
/-- ✱90·41 is not a theorem for every Lean function P of the type of a relation between classes, in any system: the
    proposition itself asserts that C'P exists, and so that some φ! gives P. -/
theorem not_qthm_star90_41_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ (P✱ₖ ⥏ₖ α)) fun γ => symDesc (𝐂ₖ ʻₖ P) fun δ => γ =ₖ α ∩ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λₖ taggedRel)) (qdescOut _ fun _ => (qfieldGiven _ _)))
end CounterModels
end PM

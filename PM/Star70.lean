import PM.KindSides
/-!
  ✱70: relations whose classes of referents and of relata belong to given classes (1910 print, pp. 439–445; summary
  pp. 439–440, numbered items pp. 440–445). The print has 44 numbered items: the definition ✱70·01 (p. 440) and 43
  propositions, ✱70·1 to ✱70·63. All 43 are proved here.

    ✱70·01   α → β = R̂(R⃗''ᗡ'R ⊂ α . R⃖''D'R ⊂ β)     Df   (`QF.symSided`, `α ⟶ₖ β`)
  PM's S is `T` in Lean, where S names the system.

  Types. R relates things of a kind k to things of a kind l, whatever the two kinds are (`Arg`, PM/Star38.lean); α is a
  class of classes of the first things, and β one of classes of the second. α → β is a class of such relations. In
  α → Cls and Cls → β PM leaves the type of Cls open, and here it is the one that R requires.
  - C'R in ✱70·57, R'''α ⊂ α ∪ ι'Λ in ✱70·6 and S̆'''β ⊂ β ∪ ι'Λ in ✱70·61 ask that R, or S, relate things of one kind.
    `qprodSided` is ✱70·6 with another class in the consequent, for things of three kinds.

  One treatment. Each proposition about both sides is had from one about one side, for a relation A that belongs to a
  function F whose values are classes, and the class C of those Y for which ∃!FY (`KRel`; `qside11` to `qsideAll`). For
  the left side A is R⃗ and C is ᗡ'R, and for the right side A is R⃖ and C is D'R. PM/Star53.lean does the same for
  ✱53·6 to ✱53·621.

  Conditions that PM does not print. 21 of the 43 have a premise on R, that some φ! gives it (`symGiven`), as PM proves
  of every relation (✱21·151): ✱70·11 to ✱70·18 and ✱70·43 to ✱70·481. For a relation between terms it is a theorem
  (`Arg.given_rel`; `check_star70_terms`).
  - R ∈ α → β asserts that some φ! gives R, and so do R⃗''ᗡ'R ⊂ α and, for any one y, y ∈ ᗡ'R. In these 21 the other
    member does not. It speaks of R⃗'y, R⃖'x, R⃗''V and the like, or, in ✱70·11, ·43 and ·431, has y ∈ ᗡ'R as the
    hypothesis of ⊃_y, or x ∈ D'R as that of ⊃_x. So, under the printed hypothesis if there is one, it holds if no φ!
    gives R. Only three of the 21 have a hypothesis: Λ ∈ α in ✱70·17, Λ ∈ β in ✱70·171, and both in ✱70·18. Without
    the premise none of the 21 is a theorem for every Lean function (the counter-models at the end, one for each).
  - ✱70·1 asks nothing of R, since each of its members asserts that some φ! gives R. Nor do ✱70·51 to ✱70·63 ask
    anything of R or S. In ✱70·51 to ✱70·57 the hypothesis has both as members of a class, such as α → Cls; in ✱70·6
    it has S so, and in ✱70·61 to ✱70·63 R. Nothing is asked of α, β, γ or δ anywhere.

  Scope, as in PM/Star51.lean: each printed R⃗'y, ᗡ'R, D'R, C'R and ι'Λ has the smallest printed proposition around it
  as its scope, and the description written first has the larger scope. A chain α → β = … = … is the product of its
  links.

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription. Two slips were found in the print: in line (2) of the Dem. of ✱70·21 "∪ β" for
  "∪ ι'Λ", and in ✱70·3 "⊢ ." for "⊢ :". The transcription differs from the print in eight statements (✱70·01, ·461,
  ·481, ·5, ·51, ·54, ·6 and ·62), and it is the print that is formalized. The second edition has both slips and
  changes no statement of ✱70 (1925, pp. 420–425).

  The ledger `data/star70_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q70_1` is ✱70·1,
  and so on.
-/
namespace PM
open QF
open Arg (Sym)
namespace QF
variable {V : Ty → Type} {k l : Arg}
/-- ✱70·01 `α → β = R̂(R⃗''ᗡ'R ⊂ α . R⃖''D'R ⊂ β)` Df (p. 440): the class of the relations of which every y ∈ ᗡ'R has
    its referents R⃗'y in α and every x ∈ D'R has its relata R⃖'x in β. ᗡ'R and D'R are descriptions, each with its
    own factor as its scope. -/
@[reducible] def symSided (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))) : Sym V (.cls (.rel k l)) :=
    fun R =>
  QF.and (symDesc (symFn symCdom R) fun γ => symSub (symImg (symReferents R) γ) α)
    (symDesc (symFn symDom R) fun γ => symSub (symImg (symRelata R) γ) β)
end QF
/-- `α ⟶ₖ β`, PM's α → β (✱70·01) -/
scoped infix:60 " ⟶ₖ " => QF.symSided
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

section One
variable {A : Sym V (.rel (.cls m) l)} {F : Sym V l → Sym V (.cls m)}
/-- ι'Λ is the class x̂(x = Λ). -/
theorem qnullIs [Reducibility S] : KIs S (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) (symUnit Λₖ) := qrelIota.is qgivenNull
/-- κ ⊂ μ ∪ ν is extensional in ν. -/
theorem qextSubUnion [Reducibility S] (κ μ : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun ν => κ ⊂ₖ μ ∪ₖ ν :=
  (qmapUnionR μ).ext (qextSubR κ)
/-- `α ∈ κ . ∨ . α = Λ : ≡ : ∃!α . ⊃ . α ∈ κ`, for an α that a predicative function gives (✱24·51, ✱4·6). -/
theorem qsideEx [Reducibility S] {α : Sym V (.cls m)} (hα : QThm S (symGiven α)) (κ : Sym V (.cls (.cls m))) :
    QThm S (iff (.or (α ∈ₖ κ) (α =ₖ Λₖ)) (imp (∃!ₖ α) (α ∈ₖ κ))) :=
  qiffTrans (QL.t4_31 _ _) (qiffTrans (QThm.mp (qiffSymm (QThm.mp hα (qsym24_51Under (QL.t2_08 _)))) (QL.t4_37 _ _ _))
    (qiffSymm (QL.t4_6 _ _)))
/-- `(κ ∪ μ) ∪ μ = κ ∪ μ`, for any κ and μ: line (1) of ✱70·2. -/
theorem qaddTwice [Reducibility S] (κ μ : Sym V (.cls k)) : QThm S ((κ ∪ₖ μ) ∪ₖ μ =ₖ κ ∪ₖ μ) :=
  qsymEqTrans (qsym22_57 _ _) (QThm.mp (QThm.mp (qsym22_58 κ μ) (QL.t3_27 _ _))
    (qiffMp (QThm.mp (qgivenUnion κ μ) (qsym22_62 μ (QL.t2_08 _)))))
/-- `κ ∪ ι'Λ = κ` under H, if H implies Λ ∈ κ, for the class that ι'Λ is: line (1) of ✱70·17. -/
theorem qaddNull [Reducibility S] {H : QF V} {κ : Sym V (.cls (.cls k))} (h : QThm S (imp H (Λₖ ∈ₖ κ))) :
    QThm S (imp H (κ ∪ₖ symUnit Λₖ =ₖ κ)) :=
  qsyl (qmpIff (qmpIff h (qunitSub (qput qgivenNull) κ)) (qsym22_62 (symUnit Λₖ) (qsyl h (qmemGivenR _ κ))))
    (QThm.mp (qsym22_57 (symUnit Λₖ) κ) ((Arg.isKind _).congrL _ _ κ) |> qiffMp)
/-- `A''V ⊂ κ ∪ ι'Λ . ≡ . D'A ⊂ κ ∪ ι'Λ`, for an A that a predicative function gives, and any κ (✱37·28). -/
theorem qside16 [Reducibility S] (gA : QThm S (symGiven A)) (κ : Sym V (.cls (.cls m))) :
    QThm S (iff (symDesc (ιₖ ʻₖ Λₖ) fun μ => A ʻʻₖ 𝐕ₖ ⊂ₖ κ ∪ₖ μ)
      (symDesc (𝐃ₖ ʻₖ A) fun ν => symDesc (ιₖ ʻₖ Λₖ) fun μ => ν ⊂ₖ κ ∪ₖ μ)) :=
  qiffTrans (qnullIs.at (qextSubUnion _ κ)) (qiffTrans (QThm.mp (qsym37_28 A) (qextSubL _ _ _))
    (qiffSymm ((qrelDom.is gA).at2 qnullIs (fun μ => qextSubL (κ ∪ₖ μ)) fun ν => qextSubUnion ν κ)))
variable (h : KRel S A F)
include h
/-- `A''C ⊂ κ . ≡ : Y ∈ C . ⊃_Y . A'Y ∈ κ`, for a relation A that belongs to F, and any C and κ (✱37·702). -/
theorem qside11 [Reducibility S] (C : Sym V (.cls l)) (κ : Sym V (.cls (.cls m))) :
    QThm S (iff (A ʻʻₖ C ⊂ₖ κ) (symAll fun Y => imp (Y ∈ₖ C) (symDesc (A ʻₖ Y) fun β => β ∈ₖ κ))) :=
  qiffTrans (h.allImg C (qextMem κ)) (q10_11_271 fun θ =>
    QThm.mp (qiffSymm ((h.is ((Arg.isKind l).red_p θ)).at (qextMem κ))) (QL.t4_85 _ _ _))
/-- `A''C ⊂ κ . ≡ . A''V ⊂ κ ∪ ι'Λ`, for a relation A that belongs to F and a class C that a predicative function
    gives, if Y ∈ C and ∃!FY are equivalent at every value of the apparent variable Y; any κ (✱53·62). -/
theorem qside12 [Reducibility S] {C : Sym V (.cls l)}
    (hC : ∀ θ, QThm S (iff (Arg.app l θ ∈ₖ C) (∃!ₖ F (Arg.app l θ))))
    (gC : QThm S (symGiven C)) (κ : Sym V (.cls (.cls m))) :
    QThm S (iff (A ʻʻₖ C ⊂ₖ κ) (symDesc (ιₖ ʻₖ Λₖ) fun μ => A ʻʻₖ 𝐕ₖ ⊂ₖ κ ∪ₖ μ)) :=
  qiffTrans (qimgSub h hC gC κ) (qiffSymm (qnullIs.at (qextSubUnion _ κ)))
/-- `A''V ⊂ κ ∪ ι'Λ . ≡ : (Y) . A'Y ∈ κ ∪ ι'Λ`, for a relation A that belongs to F, and any κ: line (1) of ✱70·13. -/
theorem qside13 [Reducibility S] (κ : Sym V (.cls (.cls m))) :
    QThm S (iff (symDesc (ιₖ ʻₖ Λₖ) fun μ => A ʻʻₖ 𝐕ₖ ⊂ₖ κ ∪ₖ μ)
      (symAll fun Y => symDesc (A ʻₖ Y) fun β => symDesc (ιₖ ʻₖ Λₖ) fun μ => β ∈ₖ κ ∪ₖ μ)) :=
  qiffTrans (qnullIs.at (qextSubUnion _ κ)) (qiffTrans (h.allImg 𝐕ₖ (qextMem _)) (q10_11_271 fun θ =>
    have hY := (Arg.isKind (S := S) l).red_p θ
    qiffTrans (QThm.mp (qsym24_104 hY) (QL.t5_5 _ _)) (qiffSymm ((h.is hY).at2 qnullIs
      (fun μ => qextMem (κ ∪ₖ μ)) fun β => (qextMemUnion β).2 κ))))
/-- `(Y) . A'Y ∈ κ ∪ ι'Λ . ≡ : (Y) : A'Y ∈ κ . ∨ . A'Y = Λ`, for a relation A that belongs to F, and any κ (✱51·236).
    -/
theorem qside14 [Reducibility S] (κ : Sym V (.cls (.cls m))) :
    QThm S (iff (symAll fun Y => symDesc (A ʻₖ Y) fun β => symDesc (ιₖ ʻₖ Λₖ) fun μ => β ∈ₖ κ ∪ₖ μ)
      (symAll fun Y => .or (symDesc (A ʻₖ Y) fun β => β ∈ₖ κ) (symDesc (A ʻₖ Y) fun β => β =ₖ Λₖ))) :=
  q10_11_271 fun θ =>
    have a := h.is ((Arg.isKind (S := S) l).red_p θ)
    qiffTrans (a.at2 qnullIs (fun μ => qextMem (κ ∪ₖ μ)) fun β => (qextMemUnion β).2 κ) (qiffTrans (qmemUnitNull κ _)
      (qiffSymm (QThm.mp (qandI (a.at (qextMem κ)) (a.at (Kind.ext_eqL (Arg.isKind _) Λₖ))) (QL.t4_39 _ _ _ _))))
/-- `(Y) : A'Y ∈ κ . ∨ . A'Y = Λ : ≡ : ∃!A'Y . ⊃_Y . A'Y ∈ κ`, for a relation A that belongs to F, and any κ (✱24·51,
    ✱4·6). -/
theorem qside15 [Reducibility S] (κ : Sym V (.cls (.cls m))) :
    QThm S (iff (symAll fun Y => .or (symDesc (A ʻₖ Y) fun β => β ∈ₖ κ) (symDesc (A ʻₖ Y) fun β => β =ₖ Λₖ))
      (symAll fun Y => imp (symDesc (A ʻₖ Y) fun β => ∃!ₖ β) (symDesc (A ʻₖ Y) fun β => β ∈ₖ κ))) :=
  q10_11_271 fun θ =>
    have a := h.is ((Arg.isKind (S := S) l).red_p θ)
    have m := a.at (qextMem κ)
    qiffTrans (QThm.mp (qandI m (a.at (Kind.ext_eqL (Arg.isKind _) Λₖ))) (QL.t4_39 _ _ _ _))
      (qiffTrans (qsideEx (h.1.1 _) κ) (qiffSymm (qimpIffCongr (a.at qextNonempty) m)))
/-- `Λ ∈ κ . ⊃ :. (Y) . A'Y ∈ κ ∪ ι'Λ . ≡ : (Y) . A'Y ∈ κ`, for a relation A that belongs to F, and any κ: line (2) of
    ✱70·17. -/
theorem qside17 [Reducibility S] (κ : Sym V (.cls (.cls m))) : QThm S (imp (Λₖ ∈ₖ κ)
    (iff (symAll fun Y => symDesc (A ʻₖ Y) fun β => symDesc (ιₖ ʻₖ Λₖ) fun μ => β ∈ₖ κ ∪ₖ μ)
      (symAll fun Y => symDesc (A ʻₖ Y) fun β => β ∈ₖ κ))) :=
  Kind.qimpAll fun θ =>
    have a := h.is ((Arg.isKind (S := S) l).red_p θ)
    qimpIffTransL (a.at2 qnullIs (fun μ => qextMem (κ ∪ₖ μ)) fun β => (qextMemUnion β).2 κ)
      (qimpIffTransR (qsyl (qaddNull (QL.t2_08 _)) (qextMemCls _ _ _)) (qiffSymm (a.at (qextMem κ))))
/-- If κ ∪ ι'Λ and μ ∪ ι'Λ are identical, for the class that ι'Λ is, then `A''C ⊂ κ . ≡ . A''C ⊂ μ`, for A and C as in
    `qside12`. -/
theorem qsideSame [Reducibility S] {C : Sym V (.cls l)}
    (hC : ∀ θ, QThm S (iff (Arg.app l θ ∈ₖ C) (∃!ₖ F (Arg.app l θ))))
    (gC : QThm S (symGiven C)) {κ μ : Sym V (.cls (.cls m))} (e : QThm S (κ ∪ₖ symUnit Λₖ =ₖ μ ∪ₖ symUnit Λₖ)) :
    QThm S (iff (A ʻʻₖ C ⊂ₖ κ) (A ʻʻₖ C ⊂ₖ μ)) :=
  qiffTrans (qimgSub h hC gC κ) (qiffTrans (QThm.mp e (qextSubR _ _ _)) (qiffSymm (qimgSub h hC gC μ)))
/-- `A''C ⊂ κ . ≡ : (Y) . FY ∈ κ ∪ ι'Λ`, for the class that ι'Λ is, with A and C as in `qside12`. -/
theorem qsideAll [Reducibility S] {C : Sym V (.cls l)}
    (hC : ∀ θ, QThm S (iff (Arg.app l θ ∈ₖ C) (∃!ₖ F (Arg.app l θ))))
    (gC : QThm S (symGiven C)) (κ : Sym V (.cls (.cls m))) :
    QThm S (iff (A ʻʻₖ C ⊂ₖ κ) (symAll fun Y => F Y ∈ₖ κ ∪ₖ symUnit Λₖ)) :=
  qiffTrans (qimgSub h hC gC κ) (qiffTrans (h.allImg 𝐕ₖ (qextMem _)) (q10_11_271 fun θ =>
    QThm.mp (qsym24_104 ((Arg.isKind l).red_p θ)) (QL.t5_5 _ _)))
end One

section Sides
variable (R : Sym V (.rel k l)) (α γ : Sym V (.cls (.cls k))) (β δ : Sym V (.cls (.cls l)))
/-- A''γ ⊂ κ is extensional in γ. -/
theorem qextImgSub [Reducibility S] (A : Sym V (.rel k l)) (κ : Sym V (.cls k)) :
    Kind.Ext S (Arg.el (.cls l)) fun γ => A ʻʻₖ γ ⊂ₖ κ := (qmapImg A).ext (qextSubL κ)
/-- The condition R⃗''ᗡ'R ⊂ α is extensional in R, -/
theorem qextLeft [Reducibility S] :
    Kind.Ext S (Arg.el (.rel k l)) fun R => symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ⊂ₖ α :=
  qextDescArg ᗡₖ fun θ => (KMap.comp (F := fun Q : Sym V (.rel (.cls k) l) => Q ʻʻₖ Arg.app (.cls l) θ)
    (qmapImgRel _) qkfunSagitta.2).ext (qextSubL α)
/-- and so is R⃖''D'R ⊂ β. -/
theorem qextRight [Reducibility S] :
    Kind.Ext S (Arg.el (.rel k l)) fun R => symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ β :=
  qextDescArg 𝐃ₖ fun θ => (KMap.comp (F := fun Q : Sym V (.rel (.cls l) k) => Q ʻʻₖ Arg.app (.cls k) θ)
    (qmapImgRel _) (fun R T => qsymEqRH (qkfunRelata R).given (qkfunRelata T).given fun φ θ =>
      have hY := (Arg.isKind (S := S) k).red_p θ
      qimpIffTransL ((qrelRelata R).val (Arg.app (.cls l) φ) hY) (qimpIffTransR
        (qsyl ((Arg.isCls l).eqH (Arg.isKind l) (qextHoldsR R (Arg.app k θ)) fun χ =>
          qextHoldsAny (Arg.app k θ) (Arg.app l χ) R T) ((Arg.isKind (.cls l)).congrR _ _ (Arg.app (.cls l) φ)))
        (qiffSymm ((qrelRelata T).val (Arg.app (.cls l) φ) hY))))).ext (qextSubL β)
/-- So R ∈ α → β is extensional in R, for any α and β, -/
theorem qextSided [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) (α ⟶ₖ β) := Kind.ext_and (qextLeft α)
    (qextRight β)
/-- and a predicative function gives α → β, for any α and β. -/
theorem qgivenSided [Reducibility S] : QThm S (symGiven (α ⟶ₖ β)) := Arg.given_of_ext (qextSided α β)
/-- ✱70·1 `⊢ : R ∈ α → β . ≡ . R⃗''ᗡ'R ⊂ α . R⃖''D'R ⊂ β` [✱20·3 . (✱70·01)] ✱20·3 is used in its form for any R
    (`qsymMem`), since each member asserts that some φ! gives R. -/
theorem q70_1 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ⊂ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ β))) :=
  qsymMem (qextSided α β) (qsyl (QL.t3_26 _ _) (qcdomGiven R _))
end Sides
section Under
variable {H : QF V} {R : Sym V (.rel k l)} (hR : QThm S (imp H (symGiven R)))
  (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l)))
include hR
/-- ✱70·1 with the classes that ᗡ'R and D'R are, under H, if H implies that a predicative function gives R. -/
theorem qsidedUnder [Reducibility S] : QThm S (imp H (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (R⃗ₖ ʻʻₖ symCdomCls R ⊂ₖ α) (R⃖ₖ ʻʻₖ symDomCls R ⊂ₖ β)))) :=
  qimpIffTransL (q70_1 R α β) (Kind.qimpAndIffCongr (qrelCdom.atUnder hR (qextImgSub _ α))
    (qrelDom.atUnder hR (qextImgSub _ β)))
end Under
section Given
variable {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l)))
include hR
/-- ✱70·1 with the classes that ᗡ'R and D'R are, for an R that a predicative function gives. -/
theorem qsidedAt [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (R⃗ₖ ʻʻₖ symCdomCls R ⊂ₖ α) (R⃖ₖ ʻʻₖ symDomCls R ⊂ₖ β))) := QThm.mp hR (qsidedUnder (QL.t2_08 _) α β)
/-- ✱70·11 `⊢ :. R ∈ α → β . ≡ : y ∈ ᗡ'R . ⊃_y . R⃗'y ∈ α : x ∈ D'R . ⊃_x . R⃖'x ∈ β` [✱37·702·703 . ✱70·1] The hint,
    `qside11` being ✱37·702 for either half. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star70_11_without_given`). -/
theorem q70_11 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))
      (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) :=
  qiffTrans (qsidedAt hR α β) (qandIffCongr
    (qiffTrans (qside11 (qrelReferents R) _ α)
        (q10_11_271 fun _ => QThm.mp (qiffSymm (qinCdom R _)) (QL.t4_84 _ _ _)))
    (qiffTrans (qside11 (qrelRelata R) _ β) (q10_11_271 fun _ => QThm.mp (qiffSymm (qinDom R _)) (QL.t4_84 _ _ _))))
/-- ✱70·12 `⊢ : R ∈ α → β . ≡ . R⃗''V ⊂ α ∪ ι'Λ . R⃖''V ⊂ β ∪ ι'Λ` [✱70·1 . ✱53·62·621] The hint. ✱53·62 and ✱53·621
    are taken for the classes that ᗡ'R and D'R are (`qside12`). R has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star70_12_without_given`). -/
theorem q70_12 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ α ∪ₖ κ) (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ β ∪ₖ κ))) :=
  qiffTrans (qsidedAt hR α β) (qandIffCongr (qside12 (qrelReferents R) (fun _ => qsym33_41 R _) (qkfunCdom.1 R) α)
    (qside12 (qrelRelata R) (fun _ => qsym33_4 R _) (qkfunDom.1 R) β))
/-- ✱70·13 `⊢ :. R ∈ α → β . ≡ : (y) . R⃗'y ∈ α ∪ ι'Λ : (x) . R⃖'x ∈ β ∪ ι'Λ`. PM's Dem. `qside13` is its line (1),
    and its line (2) also. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star70_13_without_given`). -/
theorem q70_13 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ α ∪ₖ κ)
      (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ β ∪ₖ κ))) :=
  qiffTrans (q70_12 hR α β) (qandIffCongr (qside13 (qrelReferents R) α) (qside13 (qrelRelata R) β))
/-- ✱70·14 `⊢ :: R ∈ α → β . ≡ :. (y) : R⃗'y ∈ α . ∨ . R⃗'y = Λ :. (x) : R⃖'x ∈ β . ∨ . R⃖'x = Λ` [✱70·13 . ✱51·236]
    The hint, by `qside14` for either half. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star70_14_without_given`). -/
theorem q70_14 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symAll fun y => .or (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ =ₖ Λₖ))
      (symAll fun x => .or (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ =ₖ Λₖ)))) :=
  qiffTrans (q70_13 hR α β) (qandIffCongr (qside14 (qrelReferents R) α) (qside14 (qrelRelata R) β))
/-- ✱70·15 `⊢ :. R ∈ α → β . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ α : ∃!R⃖'x . ⊃_x . R⃖'x ∈ β` [✱24·51 . ✱4·6 . ✱70·14] The hint,
    by `qside15` for either half. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star70_15_without_given`). -/
theorem q70_15 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))
      (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) :=
  qiffTrans (q70_14 hR α β) (qandIffCongr (qside15 (qrelReferents R) α) (qside15 (qrelRelata R) β))
/-- ✱70·16 `⊢ : R ∈ α → β . ≡ . D'R⃗ ⊂ α ∪ ι'Λ . D'R⃖ ⊂ β ∪ ι'Λ` [✱37·78·781 . ✱70·12] The hint, by `qside16` for
    either half: the class that D'R⃗ is is R⃗''V (✱37·28). R has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star70_16_without_given`). -/
theorem q70_16 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ α ∪ₖ κ)
      (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ β ∪ₖ κ))) :=
  qiffTrans (q70_12 hR α β) (qandIffCongr (qside16 (qkfunReferents R).given α)
    (qside16 (qkfunRelata R).given β))
/-- ✱70·17 `⊢ :: Λ ∈ α . ⊃ :. R ∈ α → β . ≡ : (y) . R⃗'y ∈ α : ∃!R⃖'x . ⊃_x . R⃖'x ∈ β`. PM's Dem. `qside17` is its
    line (2), and `qside14` and `qside15` are its line (3). R has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star70_17_without_given`). -/
theorem q70_17 [Reducibility S] : QThm S (imp (Λₖ ∈ₖ α) (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α)
      (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β))))) :=
  qimpIffTransL (q70_13 hR α β) (Kind.qimpAndIffCongr (qside17 (qrelReferents R) α)
    (qput (qiffTrans (qside14 (qrelRelata R) β) (qside15 (qrelRelata R) β))))
/-- ✱70·171 `⊢ :: Λ ∈ β . ⊃ :. R ∈ α → β . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ α : (x) . R⃖'x ∈ β` [Proof as in ✱70·17] The
    lines of ✱70·17, exchanged. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star70_171_without_given`). -/
theorem q70_171 [Reducibility S] : QThm S (imp (Λₖ ∈ₖ β) (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))
      (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) :=
  qimpIffTransL (q70_13 hR α β) (Kind.qimpAndIffCongr
    (qput (qiffTrans (qside14 (qrelReferents R) α) (qside15 (qrelReferents R) α))) (qside17 (qrelRelata R) β))
/-- ✱70·18 `⊢ :: Λ ∈ α . Λ ∈ β . ⊃ :. R ∈ α → β . ≡ : (y) . R⃗'y ∈ α : (x) . R⃖'x ∈ β` [Proof as in ✱70·17] Line (2)
    of ✱70·17 for each half. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star70_18_without_given`). -/
theorem q70_18 [Reducibility S] : QThm S (imp (QF.and (Λₖ ∈ₖ α) (Λₖ ∈ₖ β)) (iff (R ∈ₖ α ⟶ₖ β)
    (QF.and (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α)
        (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) :=
  qimpIffTransL (q70_13 hR α β) (Kind.qimpAndIffCongr (qsyl (QL.t3_26 _ _) (qside17 (qrelReferents R) α))
    (qsyl (QL.t3_27 _ _) (qside17 (qrelRelata R) β)))
end Given
section Identities
variable {α α' γ : Sym V (.cls (.cls k))} {β β' δ : Sym V (.cls (.cls l))}
/-- α → β = α' → β', if α ∪ ι'Λ = α' ∪ ι'Λ and β ∪ ι'Λ = β' ∪ ι'Λ are proved for the class that ι'Λ is. -/
theorem qsidedSame [Reducibility S] (ea : QThm S (α ∪ₖ symUnit Λₖ =ₖ α' ∪ₖ symUnit Λₖ))
    (eb : QThm S (β ∪ₖ symUnit Λₖ =ₖ β' ∪ₖ symUnit Λₖ)) : QThm S (α ⟶ₖ β =ₖ α' ⟶ₖ β') :=
  qsymEqI (qgivenSided _ _) (qgivenSided _ _) fun φ =>
    let R := Arg.app (V := V) (.rel k l) φ
    have g := (Arg.isKind (S := S) (.rel k l)).red_p φ
    qiffTrans (qsidedAt g α β) (qiffTrans (qandIffCongr
      (qsideSame (qrelReferents R) (fun _ => qsym33_41 R _) (qkfunCdom.1 R) ea)
      (qsideSame (qrelRelata R) (fun _ => qsym33_4 R _) (qkfunDom.1 R) eb)) (qiffSymm (qsidedAt g α' β')))
/-- α → β preserves identity in α, -/
theorem qmapSidedL [Reducibility S] (β : Sym V (.cls (.cls l))) : KMap S fun α : Sym V (.cls (.cls k)) => α ⟶ₖ β :=
  fun α α' => qsymEqH (qgivenSided _ _) (qgivenSided _ _) fun φ =>
    have g := (Arg.isKind (S := S) (.rel k l)).red_p φ
    qimpIffTransL (qsidedAt g α β) (qimpIffTransR (qsyl (qextSubR _ α α') (QL.t4_36 _ _ _))
        (qiffSymm (qsidedAt g α' β)))
/-- and in β. -/
theorem qmapSidedR [Reducibility S] (α : Sym V (.cls (.cls k))) : KMap S fun β : Sym V (.cls (.cls l)) => α ⟶ₖ β :=
  fun β β' => qsymEqH (qgivenSided _ _) (qgivenSided _ _) fun φ =>
    have g := (Arg.isKind (S := S) (.rel k l)).red_p φ
    qimpIffTransL (qsidedAt g α β) (qimpIffTransR (qsyl (qextSubR _ β β') (qandCongrRImp _ _ _))
      (qiffSymm (qsidedAt g α β')))
/-- The three links of ✱70·2 and of ✱70·21, for F and G that preserve identity, if F(ι'Λ) ∪ ι'Λ = α ∪ ι'Λ and G(ι'Λ) ∪
    ι'Λ = β ∪ ι'Λ are proved for the class that ι'Λ is. In ✱70·2 Fκ is α ∪ κ, and in ✱70·21 it is α − κ. -/
theorem qsidedLinks [Reducibility S] {F : Sym V (.cls (.cls k)) → Sym V (.cls (.cls k))}
    {G : Sym V (.cls (.cls l)) → Sym V (.cls (.cls l))} (hF : KMap S F) (hG : KMap S G)
    (ea : QThm S (F (symUnit Λₖ) ∪ₖ symUnit Λₖ =ₖ α ∪ₖ symUnit Λₖ))
    (eb : QThm S (G (symUnit Λₖ) ∪ₖ symUnit Λₖ =ₖ β ∪ₖ symUnit Λₖ)) : QThm S (QF.and (QF.and
      (symDesc (ιₖ ʻₖ Λₖ) fun κ => α ⟶ₖ β =ₖ F κ ⟶ₖ β)
      (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ => F κ ⟶ₖ β =ₖ α ⟶ₖ G μ))
      (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun ν => α ⟶ₖ G κ =ₖ F μ ⟶ₖ G ν)) :=
  have sa := qsymEqSymm ea
  have sb := qsymEqSymm eb
  have rb := (Arg.isKind (S := S) _).reflX (qgivenUnion β (symUnit Λₖ))
  have hK := Arg.isKind (S := S) (.cls (.rel k l))
  have FL := fun β => KMap.comp (qmapSidedL (S := S) β) hF
  have GR := fun α => KMap.comp (qmapSidedR (S := S) α) hG
  qandI (qandI (qnullIs.eqR (FL β) (qsidedSame sa rb)) (qnullIs.eq qnullIs (FL β) (GR α) (qsidedSame ea sb)))
    (QThm.mp (qsidedSame sa (qsymEqTrans eb sb)) (qiffMpr (KIs.at3 qnullIs qnullIs qnullIs
      (G := fun κ μ ν => α ⟶ₖ G κ =ₖ F μ ⟶ₖ G ν) (fun _ _ => (GR α).ext (Kind.ext_eqL hK _))
      (fun _ ν => (FL (G ν)).ext (Kind.ext_eqR hK _)) fun _ μ => (GR (F μ)).ext (Kind.ext_eqR hK _))))
variable (α β γ δ)
/-- ✱70·2 `⊢ . α → β = (α ∪ ι'Λ) → β = α → (β ∪ ι'Λ) = (α ∪ ι'Λ) → (β ∪ ι'Λ)`. Each printed ι'Λ is a description. The
    chain of identities is the product of its three links. PM goes from one class to the other by line (1), (α ∪ ι'Λ)
    ∪ ι'Λ = α ∪ ι'Λ (`qaddTwice`), and ✱70·12; here this is done for the class that ι'Λ is, by ✱70·1 with ✱53·62
    (`qsidedSame`). -/
theorem q70_2 [Reducibility S] : QThm S (QF.and (QF.and
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => α ⟶ₖ β =ₖ (α ∪ₖ κ) ⟶ₖ β)
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ => (α ∪ₖ κ) ⟶ₖ β =ₖ α ⟶ₖ (β ∪ₖ μ)))
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun ν =>
      α ⟶ₖ (β ∪ₖ κ) =ₖ (α ∪ₖ μ) ⟶ₖ (β ∪ₖ ν))) :=
  qsidedLinks (qmapUnionR α) (qmapUnionR β) (qaddTwice α _) (qaddTwice β _)
/-- ✱70·21 `⊢ . α → β = (α − ι'Λ) → β = α → (β − ι'Λ) = (α − ι'Λ) → (β − ι'Λ)`. The three links are read as in ✱70·2.
    PM distinguishes the cases Λ ∼∈ α and Λ ∈ α (✱51·222·221, ✱4·83). Here (α − ι'Λ) ∪ ι'Λ = α ∪ ι'Λ, by ✱22·91, gives
    all three as in ✱70·2. The second identity of PM's line (2) is printed with "∪ β" for "∪ ι'Λ". -/
theorem q70_21 [Reducibility S] : QThm S (QF.and (QF.and
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => α ⟶ₖ β =ₖ (α −ₖ κ) ⟶ₖ β)
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ => (α −ₖ κ) ⟶ₖ β =ₖ α ⟶ₖ (β −ₖ μ)))
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => symDesc (ιₖ ʻₖ Λₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun ν =>
      α ⟶ₖ (β −ₖ κ) =ₖ (α −ₖ μ) ⟶ₖ (β −ₖ ν))) :=
  qsidedLinks (qmapDiffR α) (qmapDiffR β) (qsymEqTrans (qdiffUnion α _) (qsym22_57 _ _))
    (qsymEqTrans (qdiffUnion β _) (qsym22_57 _ _))
/-- `R̆ ∈ β → α . ≡ . R ∈ α → β` under H, if H implies that a predicative function gives R. R̆⃗ is R⃖, R̆⃖ is R⃗, ᗡ'R̆
    is D'R and D'R̆ is ᗡ'R. -/
theorem qsidedConv [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} (hR : QThm S (imp H (symGiven R))) :
    QThm S (imp H (iff (R̆ₖ ∈ₖ β ⟶ₖ α) (R ∈ₖ α ⟶ₖ β))) :=
  have e := fun {n j : Arg} {A B : Sym V (.rel n j)} {C D : Sym V (.cls j)} (h1 : QThm S (A =ₖ B))
      (h2 : QThm S (C =ₖ D))
      (κ : Sym V (.cls n)) => QThm.mp (qsymEqTrans ((qmapImgRel C).put h1) ((qmapImg B).put h2)) (qextSubL κ _ _)
  qimpIffTrans (qsidedUnder (qput (qkfunConv.1 R)) β α) (qimpIffTransL (qiffTrans (qandIffCongr
      (e (qreferentsOfConv R) (qsymEqSymm (qsym33_21 R)) β) (e (qrelataOfConv R) (qsym33_2 R) α)) (QL.t4_3 _ _))
    (qimpIffSymm (qsidedUnder hR α β)))
/-- ✱70·22 `⊢ . β → α = Cnv''(α → β)`. PM's Dem., with ✱70·12 and ✱32·23·231·24·241 together in `qsidedConv`: `R̆ ∈ β
    → α . ≡ . R ∈ α → β`. R̆ is put for Q by ✱13·193, and ✱31·33 with ✱10·24 gives an R with Q = R̆. -/
theorem q70_22 [Reducibility S] : QThm S (β ⟶ₖ α =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (α ⟶ₖ β)) :=
  qsymEqI (qgivenSided _ _) (qsymGivenImg _ _) fun φ =>
    let Q := Arg.app (V := V) (.rel l k) φ
    have g := (Arg.isKind (S := S) (.rel l k)).red_p φ
    have hK := Arg.isKind (S := S) (.rel l k)
    have t : QThm S (Q =ₖ Q̆ₖ̆ₖ) := qsymEqSymm (qconvTwice g)
    qiffTrans (qiffI
      (qsyl (qcomp (qiffMpr (QThm.mp g (qsidedConv β α (QL.t2_08 _)))) (qput t))
        (Kind.ex_at (G := fun R => QF.and (R ∈ₖ α ⟶ₖ β) (Q =ₖ R̆ₖ))
          (Kind.ext_and (qextMem _) (qkfunConv.ext (Kind.ext_eqR hK Q))) (qkfunConv.1 Q)))
      (QThm.mp (q10_11 fun θ => qmprIff
        (qsyl (QL.t3_26 _ _) (qiffMpr (QThm.mp ((Arg.isKind (.rel k l)).red_p θ) (qsidedConv α β (QL.t2_08 _)))))
        (qsyl (QL.t3_27 _ _) (qextMem (β ⟶ₖ α) _ _))) (qiffMp (q10_23 _ _))))
      (qiffSymm (qrelCnv.mem Q (α ⟶ₖ β)))
/-- ✱70·3 `⊢ . α ⊂ γ . β ⊂ δ . ⊃ . α → β ⊂ γ → δ`. PM's Dem. The print has "⊢ .", where the dots that follow need "⊢
    :". -/
theorem q70_3 [Reducibility S] : QThm S (imp (QF.and (α ⊂ₖ γ) (β ⊂ₖ δ)) (α ⟶ₖ β ⊂ₖ γ ⟶ₖ δ)) :=
  q10_11_21 fun φ =>
    have g := (Arg.isKind (S := S) (.rel k l)).red_p φ
    have m := qsyl (QL.t3_27 (QF.and (α ⊂ₖ γ) (β ⊂ₖ δ)) _) (qiffMp (qsidedAt g α β))
    QThm.mp (qsyl (qcomp
      (qsyl (qcomp (qsyl m (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qsym22_44 _ _ _))
      (qsyl (qcomp (qsyl m (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsym22_44 _ _ _)))
      (qiffMpr (qsidedAt g γ δ))) (QL.t3_3 _ _ _)
/-- ✱70·31 `⊢ . (α → β) ∩ (γ → δ) = (α ∩ γ) → (β ∩ δ)`. PM's Dem., for each value of the apparent variable R. -/
theorem q70_31 [Reducibility S] : QThm S ((α ⟶ₖ β) ∩ₖ (γ ⟶ₖ δ) =ₖ (α ∩ₖ γ) ⟶ₖ (β ∩ₖ δ)) :=
  qsymEqI (qgivenInter _ _) (qgivenSided _ _) fun φ =>
    have g := (Arg.isKind (S := S) (.rel k l)).red_p φ
    qiffTrans (qsym22_33 _ _ _) (qiffTrans (qandIffCongr (qsidedAt g α β) (qsidedAt g γ δ))
        (qiffTrans (qandCross _ _ _ _)
      (qiffTrans (qandIffCongr (qsym22_45 _ _ _) (qsym22_45 _ _ _)) (qiffSymm (qsidedAt g (α ∩ₖ γ) (β ∩ₖ δ))))))
/-- ✱70·32 `⊢ . (α → β) ∪ (γ → δ) ⊂ (α ∪ γ) → (β ∪ δ)`. PM's Dem., for each value of the apparent variable R. -/
theorem q70_32 [Reducibility S] : QThm S ((α ⟶ₖ β) ∪ₖ (γ ⟶ₖ δ) ⊂ₖ (α ∪ₖ γ) ⟶ₖ (β ∪ₖ δ)) :=
  q10_11 fun φ =>
    have g := (Arg.isKind (S := S) (.rel k l)).red_p φ
    have two := fun {p q r s : QF V} (h1 : QThm S (imp p r)) (h2 : QThm S (imp q s)) => QThm.mp (qandI h1 h2)
        (QL.t3_48 p q r s)
    qsyl (qiffMp (qsym22_34 _ _ _)) (qsyl (two (qiffMp (qsidedAt g α β)) (qiffMp (qsidedAt g γ δ)))
      (qsyl (qcomp (qsyl (two (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsym22_65 _ _ _))
        (qsyl (two (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsym22_65 _ _ _))) (qiffMpr (qsidedAt g (α ∪ₖ γ) (β ∪ₖ δ)))))
end Identities
section Halves
/-- κ ⊂ Cls, for any class of classes κ: every value of the apparent variable is a class (✱20·4). -/
theorem qsubCls [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (κ ⊂ₖ 𝐂𝐥𝐬ₖ) :=
  q10_11 fun _ => qput (QThm.mp ((Arg.isKind (.cls k)).red_p _) (qiffMpr (qsym20_4 _)))
/-- `R ∈ α → Cls . ≡ . R⃗''ᗡ'R ⊂ α`, for any R and α: ✱70·4 for a member. -/
theorem qleftIff [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls (.cls k))) :
    QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ⊂ₖ α)) :=
  qiffOfBoth (qmemGiven R _) (qcdomGiven R _) (qimpIffTransL (q70_1 R α 𝐂𝐥𝐬ₖ)
    (qimpIffSymm (qsyl (qdomPut (QL.t2_08 _) (qextImgSub _ _) (qput (qsubCls _))) (QL.t4_73 _ _))))
/-- `R ∈ Cls → β . ≡ . R⃖''D'R ⊂ β`, for any R and β: ✱70·41 for a member. -/
theorem qrightIff [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls (.cls l))) :
    QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ β)) :=
  qiffOfBoth (qmemGiven R _) (qdomGiven R _) (qimpIffTransL (qiffTrans (q70_1 R 𝐂𝐥𝐬ₖ β) (QL.t4_3 _ _))
    (qimpIffSymm (qsyl (qcdomPut (QL.t2_08 _) (qextImgSub _ _) (qput (qsubCls _))) (QL.t4_73 _ _))))
variable (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l)))
/-- ✱70·4 `⊢ . α → Cls = R̂(R⃗''ᗡ'R ⊂ α)`. PM's Dem., for a member (`qleftIff`). ✱37·761, that R⃖''D'R ⊂ Cls, is had
    from ✱20·4: every value of the apparent variable is a class (`qsubCls`). -/
theorem q70_4 [Reducibility S] :
    QThm S (α ⟶ₖ 𝐂𝐥𝐬ₖ =ₖ fun R : Sym V (.rel k l) => symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ⊂ₖ α) :=
  qsymEqMem (qextSided α 𝐂𝐥𝐬ₖ) fun φ => qleftIff (Arg.app _ φ) α
/-- ✱70·41 `⊢ . Cls → β = R̂(R⃖''D'R ⊂ β)` [Proof as in ✱70·4] `qrightIff`, for a member. -/
theorem q70_41 [Reducibility S] :
    QThm S (𝐂𝐥𝐬ₖ ⟶ₖ β =ₖ fun R : Sym V (.rel k l) => symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ β) :=
  qsymEqMem (qextSided 𝐂𝐥𝐬ₖ β) fun φ => qrightIff (Arg.app _ φ) β
/-- ✱70·42 `⊢ . α → β = (α → Cls) ∩ (Cls → β)` [✱70·4·41] The hint, for each value of the apparent variable R
    (`qleftIff`, `qrightIff`). -/
theorem q70_42 [Reducibility S] : QThm S (α ⟶ₖ β =ₖ (α ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ (𝐂𝐥𝐬ₖ ⟶ₖ β)) :=
  qsymEqI (qgivenSided _ _) (qgivenInter _ _) fun _ =>
    qiffTrans (q70_1 _ α β) (qiffSymm (qiffTrans (qsym22_33 _ _ _) (qandIffCongr (qleftIff _ α) (qrightIff _ β))))
/-- `R ∈ α → β . ≡ . R ∈ α → Cls . R ∈ Cls → β`, for any R, α and β: ✱70·42 for a member. -/
theorem qsidedBoth [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (R ∈ₖ α ⟶ₖ β) (QF.and (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β))) :=
  qiffTrans (QThm.mp (q70_42 α β) (qextMemCls R _ _)) (qsym22_33 _ _ R)
section UnderH
variable {H : QF V} {R : Sym V (.rel k l)} (hR : QThm S (imp H (symGiven R)))
include hR
/-- `qleftIff` with the class that ᗡ'R is, under H, if H implies that a predicative function gives R, -/
theorem qleftUnder [Reducibility S] :
    QThm S (imp H (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (R⃗ₖ ʻʻₖ symCdomCls R ⊂ₖ α))) :=
  qimpIffTransL (qleftIff R α) (qrelCdom.atUnder hR (qextImgSub _ α))
/-- and `qrightIff` with the class that D'R is, likewise. -/
theorem qrightUnder [Reducibility S] :
    QThm S (imp H (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β) (R⃖ₖ ʻʻₖ symDomCls R ⊂ₖ β))) :=
  qimpIffTransL (qrightIff R β) (qrelDom.atUnder hR (qextImgSub _ β))
/-- ✱70·45 with the classes that R⃗'y and ι'Λ are, under H, if H implies that a predicative function gives R, -/
theorem qleftAll [Reducibility S] :
    QThm S (imp H (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (symAll fun y => symRefCls R y ∈ₖ α ∪ₖ symUnit Λₖ))) :=
  qimpIffTransR (qleftUnder α hR) (qsideAll (qrelReferents R) (fun _ => qsym33_41 R _) (qkfunCdom.1 R) α)
/-- and ✱70·451 with the classes that R⃖'x and ι'Λ are, likewise. -/
theorem qrightAll [Reducibility S] :
    QThm S (imp H (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β) (symAll fun x => symRelCls R x ∈ₖ β ∪ₖ symUnit Λₖ))) :=
  qimpIffTransR (qrightUnder β hR) (qsideAll (qrelRelata R) (fun _ => qsym33_4 R _) (qkfunDom.1 R) β)
end UnderH
variable {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
include hR
/-- ✱70·43 `⊢ :. R ∈ α → Cls . ≡ : y ∈ ᗡ'R . ⊃_y . R⃗'y ∈ α` [As in ✱70·11] With ✱70·4. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star70_43_without_given`). -/
theorem q70_43 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))) :=
  qiffTrans (QThm.mp hR (qleftUnder α (QL.t2_08 _))) (qiffTrans (qside11 (qrelReferents R) _ α)
    (q10_11_271 fun _ => QThm.mp (qiffSymm (qinCdom R _)) (QL.t4_84 _ _ _)))
/-- ✱70·431 `⊢ :. R ∈ Cls → β . ≡ : x ∈ D'R . ⊃_x . R⃖'x ∈ β` [As in ✱70·11] With ✱70·41. R has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star70_431_without_given`). -/
theorem q70_431 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
    (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β))) :=
  qiffTrans (QThm.mp hR (qrightUnder β (QL.t2_08 _))) (qiffTrans (qside11 (qrelRelata R) _ β)
    (q10_11_271 fun _ => QThm.mp (qiffSymm (qinDom R _)) (QL.t4_84 _ _ _)))
/-- ✱70·44 `⊢ : R ∈ α → Cls . ≡ . R⃗''V ⊂ α ∪ ι'Λ` [As in ✱70·12] With ✱70·4. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star70_44_without_given`). -/
theorem q70_44 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ α ∪ₖ κ)) :=
  qiffTrans (QThm.mp hR (qleftUnder α (QL.t2_08 _)))
    (qside12 (qrelReferents R) (fun _ => qsym33_41 R _) (qkfunCdom.1 R) α)
/-- ✱70·441 `⊢ : R ∈ Cls → β . ≡ . R⃖''V ⊂ β ∪ ι'Λ` [As in ✱70·12] With ✱70·41. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star70_441_without_given`). -/
theorem q70_441 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ β ∪ₖ κ)) :=
  qiffTrans (QThm.mp hR (qrightUnder β (QL.t2_08 _)))
    (qside12 (qrelRelata R) (fun _ => qsym33_4 R _) (qkfunDom.1 R) β)
/-- ✱70·45 `⊢ : R ∈ α → Cls . ≡ . (y) . R⃗'y ∈ α ∪ ι'Λ` [As in ✱70·13] From ✱70·44. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star70_45_without_given`). -/
theorem q70_45 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ α ∪ₖ κ)) :=
  qiffTrans (q70_44 α hR) (qside13 (qrelReferents R) α)
/-- ✱70·451 `⊢ : R ∈ Cls → β . ≡ . (x) . R⃖'x ∈ β ∪ ι'Λ` [As in ✱70·13] From ✱70·441. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star70_451_without_given`). -/
theorem q70_451 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
    (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ β ∪ₖ κ)) :=
  qiffTrans (q70_441 β hR) (qside13 (qrelRelata R) β)
/-- ✱70·46 `⊢ :. R ∈ α → Cls . ≡ : (y) : R⃗'y ∈ α . ∨ . R⃗'y = Λ` [As in ✱70·14] From ✱70·45. R has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star70_46_without_given`). -/
theorem q70_46 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => .or (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ =ₖ Λₖ))) :=
  qiffTrans (q70_45 α hR) (qside14 (qrelReferents R) α)
/-- ✱70·461 `⊢ :. R ∈ Cls → β . ≡ : (x) : R⃖'x ∈ β . ∨ . R⃖'x = Λ` [As in ✱70·14] From ✱70·451. R has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star70_461_without_given`). -/
theorem q70_461 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
    (symAll fun x => .or (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ =ₖ Λₖ))) :=
  qiffTrans (q70_451 β hR) (qside14 (qrelRelata R) β)
/-- ✱70·47 `⊢ :. R ∈ α → Cls . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ α` [As in ✱70·15] From ✱70·46. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star70_47_without_given`). -/
theorem q70_47 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))) :=
  qiffTrans (q70_46 α hR) (qside15 (qrelReferents R) α)
/-- ✱70·471 `⊢ :. R ∈ Cls → β . ≡ : ∃!R⃖'x . ⊃_x . R⃖'x ∈ β` [As in ✱70·15] From ✱70·461. R has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star70_471_without_given`). -/
theorem q70_471 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
    (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β))) :=
  qiffTrans (q70_461 β hR) (qside15 (qrelRelata R) β)
/-- ✱70·48 `⊢ : R ∈ α → Cls . ≡ . D'R⃗ ⊂ α ∪ ι'Λ` [As in ✱70·16] From ✱70·44. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star70_48_without_given`). -/
theorem q70_48 [Reducibility S] : QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ α ∪ₖ κ)) :=
  qiffTrans (q70_44 α hR) (qside16 (qkfunReferents R).given α)
/-- ✱70·481 `⊢ : R ∈ Cls → β . ≡ . D'R⃖ ⊂ β ∪ ι'Λ` [As in ✱70·16] From ✱70·441. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star70_481_without_given`). -/
theorem q70_481 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
    (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ β ∪ₖ κ)) :=
  qiffTrans (q70_441 β hR) (qside16 (qkfunRelata R).given β)
end Halves
/-- ✱70·5 `⊢ . Cls → α = Cnv''(α → Cls) . α → Cls = Cnv''(Cls → α)` [✱70·22] The hint, twice. -/
theorem q70_5 [Reducibility S] (α : Sym V (.cls (.cls k))) : QThm S (QF.and
    ((𝐂𝐥𝐬ₖ : Sym V (.cls (.cls l))) ⟶ₖ α =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (α ⟶ₖ 𝐂𝐥𝐬ₖ))
        (α ⟶ₖ (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls l))) =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (𝐂𝐥𝐬ₖ ⟶ₖ α))) :=
  qandI (q70_22 _ _) (q70_22 _ _)
section Steps
variable {H : QF V}
/-- r under H, from p ∨ z and q ∨ w under H, if z implies r, w implies r, and H implies that p . q does. -/
theorem qcases2 {p q r w z : QF V} (hz : QThm S (imp z r)) (hw : QThm S (imp w r))
    (h : QThm S (imp H (imp (QF.and p q) r)))
    (hp : QThm S (imp H (.or p z))) (hq : QThm S (imp H (.or q w))) : QThm S (imp H r) :=
  have c := fun {a b : QF V} (hb : QThm S (imp b r)) => qsyl (qcomp (QL.t2_08 (imp a r)) (qput hb)) (QL.t3_44 r a b)
  qimpMpH hp (qsyl (qimpMpH hq (qsyl (qimpImpTransR (qsyl h (QL.t3_3 _ _ _)) (c hw)) (QL.t2_04 _ _ _))) (c hz))
variable {κ : Sym V (.cls (.cls m))} {F1 F2 F3 : Sym V l → Sym V (.cls m)}
/-- The lines of ✱70·51: (Y) . F₃Y ∈ κ ∪ ι'Λ under H, from the same of F₁ and F₂ under H, if H implies ξ, η ∈ κ .
    ⊃_{ξ,η} . ξ ∩ η ∈ κ ∪ ι'Λ, predicative functions give F₁Y and F₂Y for every Y, and F₃Y = F₁Y ∩ F₂Y is proved for
    every Y. -/
theorem qinterAll [Reducibility S] (g1 : ∀ Y, QThm S (symGiven (F1 Y))) (g2 : ∀ Y, QThm S (symGiven (F2 Y)))
    (e : ∀ Y, QThm S (F3 Y =ₖ F1 Y ∩ₖ F2 Y))
    (h : QThm S (imp H (symAll fun ξ => symAll fun η => imp (QF.and (ξ ∈ₖ κ) (η ∈ₖ κ))
      (symDesc (ιₖ ʻₖ Λₖ) fun μ => ξ ∩ₖ η ∈ₖ κ ∪ₖ μ))))
    (h1 : QThm S (imp H (symAll fun Y => F1 Y ∈ₖ κ ∪ₖ symUnit Λₖ)))
    (h2 : QThm S (imp H (symAll fun Y => F2 Y ∈ₖ κ ∪ₖ symUnit Λₖ))) :
    QThm S (imp H (symAll fun Y => F3 Y ∈ₖ κ ∪ₖ symUnit Λₖ)) :=
  q10_11_21 fun θ =>
    let a := F1 (Arg.app l θ)
    let b := F2 (Arg.app l θ)
    have n : ∀ {γ : Sym V (.cls m)}, QThm S (imp (γ =ₖ Λₖ) (γ ∈ₖ κ ∪ₖ symUnit Λₖ)) := fun {γ} =>
      qsyl (qorIn _ _) (qiffMpr (qmemUnitNull κ γ))
    have i : QThm S (imp H (imp (QF.and (a ∈ₖ κ) (b ∈ₖ κ)) (a ∩ₖ b ∈ₖ κ ∪ₖ symUnit Λₖ))) :=
      qimpImpTransR (qsyl h (qsyl (Kind.all_at (G := fun ξ => symAll fun η => imp (QF.and (ξ ∈ₖ κ) (η ∈ₖ κ))
          (symDesc (ιₖ ʻₖ Λₖ) fun μ => ξ ∩ₖ η ∈ₖ κ ∪ₖ μ))
              (Kind.ext_all fun η => Kind.ext_imp (Kind.ext_and (qextMem κ)
            (Kind.ext_const _)) (Kind.ext_desc _ fun μ => (qmapInterL (Arg.app _ η)).ext
                (qextMem (κ ∪ₖ Arg.app _ μ)))) (g1 _))
        (Kind.all_at (G := fun η => imp (QF.and (a ∈ₖ κ) (η ∈ₖ κ)) (symDesc (ιₖ ʻₖ Λₖ) fun μ => a ∩ₖ η ∈ₖ κ ∪ₖ μ))
          (Kind.ext_imp (Kind.ext_and (Kind.ext_const _) (qextMem κ))
            (Kind.ext_desc _ fun μ => (qmapInterR a).ext (qextMem (κ ∪ₖ Arg.app _ μ)))) (g2 _))))
        (qiffMp (qnullIs.at ((qextMemUnion _).2 κ)))
    qsyl (qcases2 (qsyl (qsym24_34 a b) n) (qsyl (qsyl (qsym24_34 b a) (qiffMp (qnullComm b a))) n) i
      (qsyl (qsyl h1 (q10_1 _ θ)) (qiffMp (qmemUnitNull κ a)))
          (qsyl (qsyl h2 (q10_1 _ θ)) (qiffMp (qmemUnitNull κ b))))
      (qiffMpr (QThm.mp (e _) (qextMem _ _ _)))
/-- The lines of ✱70·54: (Y) . F₃Y ∈ κ ∪ ι'Λ under H, from the same of F₁ and F₂ under H, if H implies C ∩ D = Λ,
    predicative functions give F₁Y and F₂Y for every Y, F₃Y = F₁Y ∪ F₂Y is proved for every Y, and Y ∈ C is equivalent
    to ∃!F₁Y, and Y ∈ D to ∃!F₂Y, at every value of the apparent variable Y. -/
theorem qunionAll [Reducibility S] {C D : Sym V (.cls l)} (g1 : ∀ Y, QThm S (symGiven (F1 Y)))
    (g2 : ∀ Y, QThm S (symGiven (F2 Y))) (e : ∀ Y, QThm S (F3 Y =ₖ F1 Y ∪ₖ F2 Y))
    (hC : ∀ θ, QThm S (iff (Arg.app l θ ∈ₖ C) (∃!ₖ F1 (Arg.app l θ))))
    (hD : ∀ θ, QThm S (iff (Arg.app l θ ∈ₖ D) (∃!ₖ F2 (Arg.app l θ))))
    (h : QThm S (imp H (C ∩ₖ D =ₖ Λₖ)))
    (h1 : QThm S (imp H (symAll fun Y => F1 Y ∈ₖ κ ∪ₖ symUnit Λₖ)))
    (h2 : QThm S (imp H (symAll fun Y => F2 Y ∈ₖ κ ∪ₖ symUnit Λₖ))) :
    QThm S (imp H (symAll fun Y => F3 Y ∈ₖ κ ∪ₖ symUnit Λₖ)) :=
  q10_11_21 fun θ =>
    let a := F1 (Arg.app l θ)
    let b := F2 (Arg.app l θ)
    have ext := qextMem (S := S) (κ ∪ₖ symUnit Λₖ)
    have z := fun {γ : Sym V (.cls m)} (g : QThm S (symGiven γ)) => qiffMp
        (QThm.mp g (qsym24_51Under (S := S) (QL.t2_08 _)))
    have o : QThm S (imp H (.or (a =ₖ Λₖ) (b =ₖ Λₖ))) :=
      qsyl (qsyl h (qsyl (qiffMp (qsym24_39 C D)) (q10_1 _ θ))) (qsyl (qiffMp (qiffTrans (qimpIffCongr (hC θ)
        (qiffNeg (hD θ))) (QL.t4_62 _ _))) (QThm.mp (qandI (z (g1 _)) (z (g2 _))) (QL.t3_48 _ _ _ _)))
    have ca : QThm S (imp (a =ₖ Λₖ) (imp (b ∈ₖ κ ∪ₖ symUnit Λₖ) (a ∪ₖ b ∈ₖ κ ∪ₖ symUnit Λₖ))) :=
      qsyl (qsyl (qunionNull a (g2 _)) (ext _ _)) (QL.t3_27 _ _)
    have cb : QThm S (imp (b =ₖ Λₖ) (imp (a ∈ₖ κ ∪ₖ symUnit Λₖ) (a ∪ₖ b ∈ₖ κ ∪ₖ symUnit Λₖ))) :=
      qsyl (qsyl (qsyl (qunionNull b (g1 _)) (qiffMpr (QThm.mp (qsym22_57 a b) ((Arg.isKind _).congrL _ _ a))))
          (ext _ _))
        (QL.t3_27 _ _)
    qsyl (qimpMpH o (qsyl (qcomp (qsyl (qsyl h2 (q10_1 _ θ)) (QThm.mp ca (QL.t2_04 _ _ _)))
      (qsyl (qsyl h1 (q10_1 _ θ)) (QThm.mp cb (QL.t2_04 _ _ _)))) (QL.t3_44 _ _ _)))
          (qiffMpr (QThm.mp (e _) (ext _ _)))
/-- `ᗡ'R ∩ ᗡ'S = Λ` implies the like of the classes that ᗡ'R and ᗡ'S are, for any R and S, -/
theorem qdisjointCdom [Reducibility S] (R T : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)
      (symCdomCls R ∩ₖ symCdomCls T =ₖ Λₖ)) :=
  qsyl (qrelCdom.imp R (Kind.ext_desc _ fun φ => qextInterEqL (Arg.app _ φ) Λₖ)) (qrelCdom.imp T (qextInterEq _ Λₖ))
/-- and `D'R ∩ D'S = Λ` the like of the classes that D'R and D'S are. -/
theorem qdisjointDom [Reducibility S] (R T : Sym V (.rel k l)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)
      (symDomCls R ∩ₖ symDomCls T =ₖ Λₖ)) :=
  qsyl (qrelDom.imp R (Kind.ext_desc _ fun φ => qextInterEqL (Arg.app _ φ) Λₖ)) (qrelDom.imp T (qextInterEq _ Λₖ))
end Steps
section Sums
variable (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l))) (R T : Sym V (.rel k l))
/-- ✱70·51 `⊢ :. ξ, η ∈ α . ⊃_{ξ,η} . ξ ∩ η ∈ α ∪ ι'Λ : ⊃ : R, S ∈ α → Cls . ⊃ . R ∩̇ S ∈ α → Cls`. PM's Dem. Its
    cases, by ✱4·4, are joined in `qinterAll`: R⃗'y and S⃗'y are both in α, or one of them is Λ, and then so is R⃗'y ∩
    S⃗'y (✱24·34). -/
theorem q70_51 [Reducibility S] : QThm S (imp
    (symAll fun ξ => symAll fun η => imp (QF.and (ξ ∈ₖ α) (η ∈ₖ α)) (symDesc (ιₖ ʻₖ Λₖ) fun κ => ξ ∩ₖ η ∈ₖ α ∪ₖ κ))
    (imp (QF.and (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)) (R ∩̇ₖ T ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ))) :=
  have m1 := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have m2 := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  QThm.mp (qmprIff (qinterAll (qkfunReferents R).1 (qkfunReferents T).1 (qsym32_3 R T) (QL.t3_26 _ _)
    (qmpIff m1 (qleftAll α (qsyl m1 (qmemGiven R _)))) (qmpIff m2 (qleftAll α (qsyl m2 (qmemGiven T _)))))
    (qleftAll α (qput (qgivenRInter R T)))) (QL.t3_3 _ _ _)
/-- ✱70·52 `⊢ :. ξ, η ∈ β . ⊃_{ξ,η} . ξ ∩ η ∈ β ∪ ι'Λ : ⊃ : R, S ∈ Cls → β . ⊃ . R ∩̇ S ∈ Cls → β` [Proof as in
    ✱70·51] The lines of ✱70·51, with ✱32·31 for ✱32·3. -/
theorem q70_52 [Reducibility S] : QThm S (imp
    (symAll fun ξ => symAll fun η => imp (QF.and (ξ ∈ₖ β) (η ∈ₖ β)) (symDesc (ιₖ ʻₖ Λₖ) fun κ => ξ ∩ₖ η ∈ₖ β ∪ₖ κ))
    (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)) (R ∩̇ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β))) :=
  have m1 := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have m2 := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  QThm.mp (qmprIff (qinterAll (qkfunRelata R).1 (qkfunRelata T).1 (qsym32_31 R T) (QL.t3_26 _ _)
    (qmpIff m1 (qrightAll β (qsyl m1 (qmemGiven R _)))) (qmpIff m2 (qrightAll β (qsyl m2 (qmemGiven T _)))))
    (qrightAll β (qput (qgivenRInter R T)))) (QL.t3_3 _ _ _)
/-- U ∈ α → β under H, from R ∈ α → β and S ∈ α → β under H, if X implies that R, S ∈ α → Cls gives U ∈ α → Cls, Y
    implies that R, S ∈ Cls → β gives U ∈ Cls → β, and H implies X and Y (✱70·42). -/
theorem qsidedJoin [Reducibility S] {H X Y : QF V} {R T U : Sym V (.rel k l)}
    (h1 : QThm S (imp X (imp (QF.and (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)) (U ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ))))
    (h2 : QThm S (imp Y (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)) (U ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β))))
    (hX : QThm S (imp H X)) (hY : QThm S (imp H Y)) (hR : QThm S (imp H (R ∈ₖ α ⟶ₖ β)))
        (hT : QThm S (imp H (T ∈ₖ α ⟶ₖ β))) :
    QThm S (imp H (U ∈ₖ α ⟶ₖ β)) :=
  have r := qsyl hR (qiffMp (qsidedBoth α β R))
  have t := qsyl hT (qiffMp (qsidedBoth α β T))
  qsyl (qcomp (qimpMpH (qcomp (qsyl r (QL.t3_26 _ _)) (qsyl t (QL.t3_26 _ _))) (qsyl hX h1))
    (qimpMpH (qcomp (qsyl r (QL.t3_27 _ _)) (qsyl t (QL.t3_27 _ _))) (qsyl hY h2))) (qiffMpr (qsidedBoth α β U))
/-- ✱70·53 `⊢ :. ξ, η ∈ α . ⊃_{ξ,η} . ξ ∩ η ∈ α ∪ ι'Λ : ξ, η ∈ β . ⊃_{ξ,η} . ξ ∩ η ∈ β ∪ ι'Λ : ⊃ : R, S ∈ α → β . ⊃ .
    R ∩̇ S ∈ α → β`. PM's Dem., with ✱70·51·52·42. Its line (1) cites ✱70·5·51. -/
theorem q70_53 [Reducibility S] : QThm S (imp (QF.and
    (symAll fun ξ => symAll fun η => imp (QF.and (ξ ∈ₖ α) (η ∈ₖ α)) (symDesc (ιₖ ʻₖ Λₖ) fun κ => ξ ∩ₖ η ∈ₖ α ∪ₖ κ))
    (symAll fun ξ => symAll fun η => imp (QF.and (ξ ∈ₖ β) (η ∈ₖ β)) (symDesc (ιₖ ʻₖ Λₖ) fun κ => ξ ∩ₖ η ∈ₖ β ∪ₖ κ)))
    (imp (QF.and (R ∈ₖ α ⟶ₖ β) (T ∈ₖ α ⟶ₖ β)) (R ∩̇ₖ T ∈ₖ α ⟶ₖ β))) :=
  QThm.mp (qsidedJoin α β (q70_51 α R T) (q70_52 β R T) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (QL.t3_3 _ _ _)
/-- ✱70·54 `⊢ : ᗡ'R ∩ ᗡ'S = Λ . R, S ∈ α → Cls . ⊃ . R ⊍ S ∈ α → Cls`. PM's Dem. (`qunionAll`). -/
theorem q70_54 [Reducibility S] : QThm S (imp
    (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)
      (QF.and (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ))) (R ⊍ₖ T ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  have m1 := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have m2 := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qmprIff (qunionAll (qkfunReferents R).1 (qkfunReferents T).1 (qsym32_32 R T) (fun _ => qsym33_41 R _)
      (fun _ => qsym33_41 T _)
    (qsyl (QL.t3_26 _ _) (qdisjointCdom R T)) (qmpIff m1 (qleftAll α (qsyl m1 (qmemGiven R _))))
    (qmpIff m2 (qleftAll α (qsyl m2 (qmemGiven T _))))) (qleftAll α (qput (qgivenRUnion R T)))
/-- ✱70·55 `⊢ : D'R ∩ D'S = Λ . R, S ∈ Cls → β . ⊃ . R ⊍ S ∈ Cls → β` [Proof as in ✱70·54] The lines of ✱70·54, with
    ✱32·33 for ✱32·32. -/
theorem q70_55 [Reducibility S] : QThm S (imp
    (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)
      (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β))) (R ⊍ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)) :=
  have m1 := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have m2 := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  qmprIff (qunionAll (qkfunRelata R).1 (qkfunRelata T).1 (qsym32_33 R T) (fun _ => qsym33_4 R _)
      (fun _ => qsym33_4 T _)
    (qsyl (QL.t3_26 _ _) (qdisjointDom R T)) (qmpIff m1 (qrightAll β (qsyl m1 (qmemGiven R _))))
    (qmpIff m2 (qrightAll β (qsyl m2 (qmemGiven T _))))) (qrightAll β (qput (qgivenRUnion R T)))
/-- ✱70·56 `⊢ : D'R ∩ D'S = Λ . ᗡ'R ∩ ᗡ'S = Λ . R, S ∈ α → β . ⊃ . R ⊍ S ∈ α → β` [✱70·54·55·42] The hint, by
    `qsidedJoin`. -/
theorem q70_56 [Reducibility S] : QThm S (imp (QF.and (QF.and
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ))
    (QF.and (R ∈ₖ α ⟶ₖ β) (T ∈ₖ α ⟶ₖ β))) (R ⊍ₖ T ∈ₖ α ⟶ₖ β)) :=
  qsidedJoin α β (QThm.mp (q70_54 α R T) (QL.t3_3 _ _ _)) (QThm.mp (q70_55 β R T) (QL.t3_3 _ _ _))
    (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
    (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
/-- `γ ∩ δ = Λ . ⊃ . α ∩ β = Λ`, if α ⊂ γ and β ⊂ δ are proved. -/
theorem qdisjointOf [Reducibility S] {α β γ δ : Sym V (.cls k)} (h1 : QThm S (α ⊂ₖ γ)) (h2 : QThm S (β ⊂ₖ δ)) :
    QThm S (imp (γ ∩ₖ δ =ₖ Λₖ) (α ∩ₖ β =ₖ Λₖ)) :=
  have s : QThm S (α ∩ₖ β ⊂ₖ γ ∩ₖ δ) := q10_11 fun φ => qsyl (qiffMp (qsym22_33 α β _))
      (qsyl (qandMono (QThm.mp h1 (q10_1 _ φ))
    (QThm.mp h2 (q10_1 _ φ))) (qiffMpr (qsym22_33 γ δ _)))
  qsyl (qmpIff (qput s) (qextSubR (α ∩ₖ β) (γ ∩ₖ δ) Λₖ)) (qiffMpr (qsym24_13 (qgivenInter α β)))
end Sums
/-- ✱70·57 `⊢ : C'R ∩ C'S = Λ . R, S ∈ α → β . ⊃ . R ⊍ S ∈ α → β`. PM's Dem. C'R asks that R relate things of one
    kind. -/
theorem q70_57 [Reducibility S] (α β : Sym V (.cls (.cls k))) (R T : Sym V (.rel k k)) : QThm S (imp (QF.and
    (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (𝐂ₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)
    (QF.and (R ∈ₖ α ⟶ₖ β) (T ∈ₖ α ⟶ₖ β))) (R ⊍ₖ T ∈ₖ α ⟶ₖ β)) :=
  have gR := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qmemGiven (S := S) R (α ⟶ₖ β))
  have gT := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qmemGiven (S := S) T (α ⟶ₖ β))
  have c := qsyl (QL.t3_26 _ (QF.and (R ∈ₖ α ⟶ₖ β) (T ∈ₖ α ⟶ₖ β)))
      (qsyl (qrelField.imp R (Kind.ext_desc (𝐂ₖ ʻₖ T) fun φ =>
    qextInterEqL (S := S) (Arg.app _ φ) Λₖ)) (qrelField.imp T (qextInterEq _ Λₖ)))
  have s1 := qsym33_161 (S := S) R
  have s2 := qsym33_161 (S := S) T
  qsyl (qcomp (qcomp
    (qdomPut gR (Kind.ext_desc _ fun φ => qextInterEqL (Arg.app _ φ) Λₖ) (qdomPut gT (qextInterEq _ Λₖ)
      (qsyl c (qdisjointOf (QThm.mp s1 (QL.t3_26 _ _)) (QThm.mp s2 (QL.t3_26 _ _))))))
    (qcdomPut gR (Kind.ext_desc _ fun φ => qextInterEqL (Arg.app _ φ) Λₖ) (qcdomPut gT (qextInterEq _ Λₖ)
      (qsyl c (qdisjointOf (QThm.mp s1 (QL.t3_27 _ _)) (QThm.mp s2 (QL.t3_27 _ _))))))) (QL.t3_27 _ _))
          (q70_56 α β R T)
section Products
/-- R''γ ∈ ν ∪ ι'Λ under H, from γ ∈ κ ∪ ι'Λ under H, if H implies R'''κ ⊂ ν ∪ ι'Λ, for a γ that a predicative
    function gives; ι'Λ is the class in the first two. -/
theorem qimgIn [Reducibility S] {H : QF V} (R : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l)))
    (ν : Sym V (.cls (.cls k)))
    {γ : Sym V (.cls l)} (g : QThm S (symGiven γ))
        (h : QThm S (imp H (symDesc (ιₖ ʻₖ Λₖ) fun μ => R ʻʻʻₖ κ ⊂ₖ ν ∪ₖ μ)))
    (h1 : QThm S (imp H (γ ∈ₖ κ ∪ₖ symUnit Λₖ))) : QThm S (imp H (R ʻʻₖ γ ∈ₖ ν ∪ₖ symUnit Λₖ)) :=
  have n : QThm S (imp (γ =ₖ Λₖ) (R ʻʻₖ γ ∈ₖ ν ∪ₖ symUnit Λₖ)) :=
    qsyl (qsyl (qmpIff (qmapImg R γ Λₖ) (qput (QThm.mp (qsym37_29 R) ((Arg.isKind _).congrR _ _ _)))) (qorIn _ _))
      (qiffMpr (qmemUnitNull ν _))
  have c : QThm S (imp (γ ∈ₖ κ) (R ʻʻₖ γ ∈ₖ R ʻʻʻₖ κ)) :=
    qsyl (qsyl (qcomp (QL.t2_08 _) (qput ((Arg.isKind _).reflX (qsymGivenImg R γ))))
      (Kind.ex_at (G := fun β => QF.and (β ∈ₖ κ) (R ʻʻₖ γ =ₖ R ʻʻₖ β)) (Kind.ext_and (qextMem κ)
        ((qmapImg R).ext (Kind.ext_eqR (Arg.isKind _) _))) g)) (qiffMpr (qsym37_103 R _ κ))
  qimpMpH (qsyl h1 (qiffMp (qmemUnitNull κ γ))) (qsyl (qcomp
    (QThm.mp (qsyl (qcomp (qsyl (QL.t3_27 _ _) c)
        (qsyl (QL.t3_26 _ _) (qsyl h (qiffMp (qnullIs.at (qextSubUnion _ ν))))))
      (qsym22_46 _ _ _)) (QL.t3_3 _ _ _)) (qput n)) (QL.t3_44 _ _ _))
variable (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l)))
/-- ✱70·6 with a third class ν: `S ∈ α → Cls . R'''α ⊂ ν ∪ ι'Λ . ⊃ . R | S ∈ ν → Cls`, for any R, S, α and ν. By ✱37·3
    and the two cases S⃗'y ∈ α and S⃗'y = Λ (`qimgIn`). -/
theorem qprodSided [Reducibility S] (R : Sym V (.rel j k)) (T : Sym V (.rel k l)) (ν : Sym V (.cls (.cls j))) : QThm S
    (imp
    (QF.and (T ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ιₖ ʻₖ Λₖ) fun κ => R ʻʻʻₖ α ⊂ₖ ν ∪ₖ κ)) (R ❘ₖ T ∈ₖ ν ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  have m := QL.t3_26 (S := S) _ _
  qmprIff (q10_11_21 fun θ => qsyl (qimgIn R α ν ((qkfunReferents T).1 _) (QL.t3_27 _ _)
    (qsyl (qmpIff m (qleftAll α (qsyl m (qmemGiven T _)))) (q10_1 _ θ)))
        (qiffMpr (QThm.mp (qsym37_3 R T _) (qextMem _ _ _))))
    (qleftAll ν (qput (qgivenRProd R T)))
/-- ✱70·6 `⊢ : S ∈ α → Cls . R'''α ⊂ α ∪ ι'Λ . ⊃ . R | S ∈ α → Cls`. By `qprodSided` with α for ν, and so for each y:
    {sg'(R | S)}'y = R''S⃗'y (✱37·3), and S⃗'y is in α or is Λ. PM proves it for R_∈''(α ∪ ι'Λ) as a whole
    (✱37·31·33·22, ✱53·31). R'''α ⊂ α ∪ ι'Λ asks that R relate things of one kind. -/
theorem q70_6 [Reducibility S] (R : Sym V (.rel k k)) (T : Sym V (.rel k l)) : QThm S (imp
    (QF.and (T ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ιₖ ʻₖ Λₖ) fun κ => R ʻʻʻₖ α ⊂ₖ α ∪ₖ κ)) (R ❘ₖ T ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qprodSided α R T α
/-- ✱70·61 `⊢ : R ∈ Cls → β . S̆'''β ⊂ β ∪ ι'Λ . ⊃ . R | S ∈ Cls → β` [As in ✱70·6] The lines of ✱70·6, with ✱37·301
    for ✱37·3. The condition asks that S relate things of one kind. -/
theorem q70_61 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l l)) : QThm S (imp
    (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β) (symDesc (ιₖ ʻₖ Λₖ) fun κ => T̆ₖ ʻʻʻₖ β ⊂ₖ β ∪ₖ κ)) (R ❘ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)) :=
  have m := QL.t3_26 (S := S) _ _
  qmprIff (q10_11_21 fun θ => qsyl (qimgIn T̆ₖ β β ((qkfunRelata R).1 _) (QL.t3_27 _ _)
    (qsyl (qmpIff m (qrightAll β (qsyl m (qmemGiven R _)))) (q10_1 _ θ)))
        (qiffMpr (QThm.mp (qsym37_301 R T _) (qextMem _ _ _))))
    (qrightAll β (qput (qgivenRProd R T)))
/-- F' ∈ κ ∪ ι'Λ under H, from F ∈ κ ∪ ι'Λ under H, if p implies F' = F and ∼p implies F' = Λ; ι'Λ is the class. So
    ✱70·62 is proved, with y ∈ γ for p (✱4·83). -/
theorem qcaseIn [Reducibility S] {H p : QF V} {κ : Sym V (.cls (.cls m))} {F F' : Sym V (.cls m)}
    (h1 : QThm S (imp p (F' =ₖ F))) (h2 : QThm S (imp (.neg p) (F' =ₖ Λₖ)))
        (h : QThm S (imp H (F ∈ₖ κ ∪ₖ symUnit Λₖ))) :
    QThm S (imp H (F' ∈ₖ κ ∪ₖ symUnit Λₖ)) :=
  qsyl (qcomp (qsyl h (QThm.mp (qsyl (qsyl h1 (qextMem _ _ _)) (QL.t3_27 _ _)) (QL.t2_04 _ _ _)))
    (qput (qsyl (qsyl h2 (qorIn _ _)) (qiffMpr (qmemUnitNull κ F'))))) (qiffMp (QL.t4_83 _ _))
/-- ✱70·62 `⊢ : R ∈ α → Cls . ⊃ . R ↾ γ ∈ α → Cls`. PM's Dem. (`qcaseIn`). -/
theorem q70_62 [Reducibility S] (R : Sym V (.rel k l)) (γ : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ) (R ↾ₖ γ ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qmprIff (q10_11_21 fun θ =>
    let y := Arg.app (V := V) l θ
    have g := (qkfunReferents (S := S) (R ↾ₖ γ)).1 y
    have a := fun φ => qiffTrans (qmemReferents (S := S) (R ↾ₖ γ) (Arg.app k φ) y) (qsym35_101 R γ _ y)
    qcaseIn (p := y ∈ₖ γ) (qclsEqUnder (qput g) (qput ((qkfunReferents R).1 y)) fun φ => qimpIffTransL (a φ)
        (qimpIffTransR (qimpIffSymm (QL.t4_73 _ _)) (qiffSymm (qmemReferents R _ y))))
      (qsyl (q10_11_21 fun φ => QThm.mp (qsyl (qiffMp (a φ)) (QL.t3_27 _ _)) (QL.t2_16 _ _))
        (qiffMp (qsym24_15 g)))
      (qsyl (qmpIff (QL.t2_08 _) (qleftAll α (qmemGiven R _))) (q10_1 _ θ))) (qleftAll α (qput (qgivenLimCdom R γ)))
/-- ✱70·63 `⊢ : R ∈ Cls → β . ⊃ . δ ↿ R ∈ Cls → β` [As in ✱70·62] The lines of ✱70·62, with ✱35·1 for ✱35·101. -/
theorem q70_63 [Reducibility S] (R : Sym V (.rel k l)) (δ : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β) (δ ↿ₖ R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)) :=
  qmprIff (q10_11_21 fun θ =>
    let x := Arg.app (V := V) k θ
    have g := (qkfunRelata (S := S) (δ ↿ₖ R)).1 x
    have a := fun φ => qiffTrans (qmemRelata (S := S) (δ ↿ₖ R) x (Arg.app l φ)) (qsym35_1 δ R x _)
    qcaseIn (p := x ∈ₖ δ) (qclsEqUnder (qput g) (qput ((qkfunRelata R).1 x)) fun φ => qimpIffTransL (a φ)
        (qimpIffTransL (QL.t4_3 _ _) (qimpIffTransR (qimpIffSymm (QL.t4_73 _ _)) (qiffSymm (qmemRelata R x _)))))
      (qsyl (q10_11_21 fun φ => QThm.mp (qsyl (qiffMp (a φ)) (QL.t3_26 _ _)) (QL.t2_16 _ _))
        (qiffMp (qsym24_15 g)))
      (qsyl (qmpIff (QL.t2_08 _) (qrightAll β (qmemGiven R _))) (q10_1 _ θ))) (qrightAll β (qput (qgivenLimDom δ R)))
end Products

/-! ## The notions for terms -/

/-- ✱70·01 for relations between terms, in the notation of the earlier files. -/
theorem check_star70_01 (a b : Ty) (α : (V a → QF V) → QF V) (β : (V b → QF V) → QF V) :
    @symSided V (.ind a) (.ind b) α β = fun R => QF.and
      (descCls (ᗡ ʻ R) fun γ => clsAll fun ξ => imp (clsClsMem ξ (relImgCI R⃗ γ)) (clsClsMem ξ α))
      (descCls (𝐃 ʻ R) fun γ => clsAll fun ξ => imp (clsClsMem ξ (relImgCI R⃖ γ)) (clsClsMem ξ β)) := rfl
/-- ✱70·11 and ✱70·13 without a premise, for a relation R between terms. The other 19 follow in the same way, by
    `Arg.given_rel`. -/
theorem check_star70_terms [Reducibility S] {a b : Ty} (R : Sym V (.rel (.ind a) (.ind b)))
    (α : Sym V (.cls (.cls (.ind a)))) (β : Sym V (.cls (.cls (.ind b)))) :
    QThm S (iff (R ∈ₖ α ⟶ₖ β)
      (QF.and (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))
        (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) ∧
    QThm S (iff (R ∈ₖ α ⟶ₖ β)
      (QF.and (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ α ∪ₖ κ)
        (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ β ∪ₖ κ))) :=
  ⟨q70_11 (Arg.given_rel R) α β, q70_13 (Arg.given_rel R) α β⟩

/-! ## What the premises are for -/

section Off
variable {A : Sym V (.rel (.cls m) l)} {F : Sym V l → Sym V (.cls m)} {g : QF V} (h : KRel S A F)
  (hF : ∀ θ, QThm S (imp (∃!ₖ F (Arg.app l θ)) g)) (κ : Sym V (.cls (.cls m)))
include h hF
/-- If ∃!FY implies g for every Y, then ∼g implies `∃!A'Y . ⊃_Y . A'Y ∈ κ`, for a relation A that belongs to the
    function F. The next five are of the same A, F and g, with the other right members of ✱70·11 to ✱70·18: -/
theorem qoffSome [Reducibility S] : QThm S (imp (.neg g)
    (symAll fun Y => imp (symDesc (A ʻₖ Y) fun β => ∃!ₖ β) (symDesc (A ʻₖ Y) fun β => β ∈ₖ κ))) :=
  q10_11_21 fun θ => qnotGiven (qsyl (qiffMp ((h.is ((Arg.isKind l).red_p θ)).at qextNonempty)) (hF θ))
/-- ∼g implies `(Y) : A'Y ∈ κ . ∨ . A'Y = Λ`, -/
theorem qoffOr [Reducibility S] : QThm S (imp (.neg g)
    (symAll fun Y => .or (symDesc (A ʻₖ Y) fun β => β ∈ₖ κ) (symDesc (A ʻₖ Y) fun β => β =ₖ Λₖ))) :=
  qsyl (qoffSome h hF κ) (qiffMpr (qside15 h κ))
/-- `(Y) . A'Y ∈ κ ∪ ι'Λ`, -/
theorem qoffAdd [Reducibility S] : QThm S (imp (.neg g)
    (symAll fun Y => symDesc (A ʻₖ Y) fun β => symDesc (ιₖ ʻₖ Λₖ) fun μ => β ∈ₖ κ ∪ₖ μ)) :=
  qsyl (qoffOr h hF κ) (qiffMpr (qside14 h κ))
/-- `A''V ⊂ κ ∪ ι'Λ`, -/
theorem qoffAll [Reducibility S] : QThm S (imp (.neg g) (symDesc (ιₖ ʻₖ Λₖ) fun μ => A ʻʻₖ 𝐕ₖ ⊂ₖ κ ∪ₖ μ)) :=
  qsyl (qoffAdd h hF κ) (qiffMpr (qside13 h κ))
/-- `D'A ⊂ κ ∪ ι'Λ`, for an A that a predicative function gives, -/
theorem qoffDom [Reducibility S] (gA : QThm S (symGiven A)) : QThm S (imp (.neg g)
    (symDesc (𝐃ₖ ʻₖ A) fun ν => symDesc (ιₖ ʻₖ Λₖ) fun μ => ν ⊂ₖ κ ∪ₖ μ)) :=
  qsyl (qoffAll h hF κ) (qiffMp (qside16 gA κ))
/-- and `(Y) . A'Y ∈ κ`, if Λ ∈ κ is proved. -/
theorem qoffIn [Reducibility S] {κ : Sym V (.cls (.cls m))} (n : QThm S (Λₖ ∈ₖ κ)) :
    QThm S (imp (.neg g) (symAll fun Y => symDesc (A ʻₖ Y) fun β => β ∈ₖ κ)) :=
  qsyl (qoffAdd h hF κ) (qiffMp (QThm.mp n (qside17 h κ)))
end Off
/-- If something has R to y, a predicative function gives R, -/
theorem qreferentsGiven [Reducibility S] (R : Sym V (.rel k l)) (θ : V l.ty) :
    QThm S (imp (∃!ₖ symRefCls R (Arg.app l θ)) (symGiven R)) :=
  QThm.mp (q10_11 fun _ => qsyl (qiffMp (qmemReferents R _ _)) (qholdsGivenM _ R _)) (qiffMp (q10_23 _ _))
/-- and if x has R to something, likewise. -/
theorem qrelataGiven [Reducibility S] (R : Sym V (.rel k l)) (φ : V k.ty) :
    QThm S (imp (∃!ₖ symRelCls R (Arg.app k φ)) (symGiven R)) :=
  QThm.mp (q10_11 fun _ => qsyl (qiffMp (qmemRelata R _ _)) (qholdsGivenM _ R _)) (qiffMp (q10_23 _ _))
/-- Λ ∈ Cls -/
theorem qnullInCls [Reducibility S] : QThm S ((Λₖ : Sym V (.cls k)) ∈ₖ 𝐂𝐥𝐬ₖ) :=
  QThm.mp qgivenNull (qiffMpr (qsym20_4 _))

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱70·11 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if
    no φ! gives R, then xRy is false for every x and y, the right member holds, and the left asserts that one does. -/
theorem not_qthm_star70_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ β)
        (QF.and (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))
        (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qcomp (q10_11_21 fun _ => qnotGiven (qcdomGiven _ _))
        (q10_11_21 fun _ => qnotGiven (qdomGiven _ _))))
/-- The same for ✱70·12. -/
theorem not_qthm_star70_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ β) (QF.and (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ α ∪ₖ κ)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ β ∪ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qcomp (qoffAll (qrelReferents _) (qreferentsGiven _) _)
        (qoffAll (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱70·13. -/
theorem not_qthm_star70_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ β)
        (QF.and (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ α ∪ₖ κ)
        (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ β ∪ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qcomp (qoffAdd (qrelReferents _) (qreferentsGiven _) _)
        (qoffAdd (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱70·14. -/
theorem not_qthm_star70_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ β)
        (QF.and (symAll fun y => .or (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ =ₖ Λₖ))
        (symAll fun x => .or (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ =ₖ Λₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qcomp (qoffOr (qrelReferents _) (qreferentsGiven _) _)
        (qoffOr (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱70·15. -/
theorem not_qthm_star70_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ β)
        (QF.and (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))
        (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qcomp (qoffSome (qrelReferents _) (qreferentsGiven _) _)
        (qoffSome (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱70·16. -/
theorem not_qthm_star70_16_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ β)
        (QF.and (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ α ∪ₖ κ)
        (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ β ∪ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qcomp (qoffDom (qrelReferents _) (qreferentsGiven _) _ (qkfunReferents _).given)
        (qoffDom (qrelRelata _) (qrelataGiven _) _ (qkfunRelata _).given)))
/-- The same for ✱70·17, with Cls for α, of which Λ is a member. -/
theorem not_qthm_star70_17_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (Λₖ ∈ₖ α) (iff (R ∈ₖ α ⟶ₖ β)
        (QF.and (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α)
        (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (QThm.mp qnullInCls (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ))))
    (qmemGiven _ _) (qcomp (qoffIn (qrelReferents _) (qreferentsGiven _) qnullInCls)
        (qoffSome (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱70·171, with Cls for β, of which Λ is a member. -/
theorem not_qthm_star70_171_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (Λₖ ∈ₖ β) (iff (R ∈ₖ α ⟶ₖ β)
        (QF.and (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))
        (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (QThm.mp qnullInCls (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ))))
    (qmemGiven _ _) (qcomp (qoffSome (qrelReferents _) (qreferentsGiven _) _)
        (qoffIn (qrelRelata _) (qrelataGiven _) qnullInCls)))
/-- The same for ✱70·18, with Cls for α and for β. -/
theorem not_qthm_star70_18_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (QF.and (Λₖ ∈ₖ α) (Λₖ ∈ₖ β)) (iff (R ∈ₖ α ⟶ₖ β) (QF.and
        (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α)
        (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr
      (QThm.mp (qandI qnullInCls qnullInCls) (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ 𝐂𝐥𝐬ₖ))))
    (qmemGiven _ _) (qcomp (qoffIn (qrelReferents _) (qreferentsGiven _) qnullInCls)
        (qoffIn (qrelRelata _) (qrelataGiven _) qnullInCls)))
/-- The same for ✱70·43. -/
theorem not_qthm_star70_43_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (q10_11_21 fun _ => qnotGiven (qcdomGiven _ _)))
/-- The same for ✱70·431. -/
theorem not_qthm_star70_431_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
        (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (q10_11_21 fun _ => qnotGiven (qdomGiven _ _)))
/-- The same for ✱70·44. -/
theorem not_qthm_star70_44_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ α ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffAll (qrelReferents _) (qreferentsGiven _) _))
/-- The same for ✱70·441. -/
theorem not_qthm_star70_441_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ β ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffAll (qrelRelata _) (qrelataGiven _) _))
/-- The same for ✱70·45. -/
theorem not_qthm_star70_45_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ α ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffAdd (qrelReferents _) (qreferentsGiven _) _))
/-- The same for ✱70·451. -/
theorem not_qthm_star70_451_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
        (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ β ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffAdd (qrelRelata _) (qrelataGiven _) _))
/-- The same for ✱70·46. -/
theorem not_qthm_star70_46_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun y => .or (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffOr (qrelReferents _) (qreferentsGiven _) _))
/-- The same for ✱70·461. -/
theorem not_qthm_star70_461_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
        (symAll fun x => .or (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffOr (qrelRelata _) (qrelataGiven _) _))
/-- The same for ✱70·47. -/
theorem not_qthm_star70_47_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffSome (qrelReferents _) (qreferentsGiven _) _))
/-- The same for ✱70·471. -/
theorem not_qthm_star70_471_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
        (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffSome (qrelRelata _) (qrelataGiven _) _))
/-- The same for ✱70·48. -/
theorem not_qthm_star70_48_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ α ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ α ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffDom (qrelReferents _) (qreferentsGiven _) _ (qkfunReferents _).given))
/-- The same for ✱70·481. -/
theorem not_qthm_star70_481_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ β)
        (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ β ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel 𝐂𝐥𝐬ₖ)))
    (qmemGiven _ _) (qoffDom (qrelRelata _) (qrelataGiven _) _ (qkfunRelata _).given))
end CounterModels
end PM

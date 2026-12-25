import PM.Star72
/-!
  ✱73: similarity of classes (1910 print, pp. 476–489; summary pp. 476–478, numbered items pp. 478–489). The print has
  76 numbered items: the definitions ✱73·01 and ✱73·02 (p. 478) and 74 propositions, ✱73·03 to ✱73·88. All 74 are
  proved here. ✱73·88 is the Schröder-Bernstein theorem.

    ✱73·01   α s̄m̄ β = 1 → 1 ∩ D⃖'α ∩ ᗡ⃖'β     Df   (`QF.symCorr`, `α 𝐬𝐦̄ₖ β`)
    ✱73·02   sm = α̂β̂(∃!α s̄m̄ β)              Df   (`QF.symSim`, `𝐬𝐦ₖ`)
  PM's sm with a bar is written s̄m̄ here. PM's S is `T` in Lean, where S names the system, but in ✱73·63 PM's T is
  `T` and S is `U`. λ is `lam`.

  Types. α is a class of things of any kind, and β one of things of any kind (`Arg`, PM/Star38.lean), so that classes
  of two types may be similar, as PM says (p. 476).
  - Where the letters require it the types are one: in ✱73·34 and ✱73·35, because of sm² and D'sm = ᗡ'sm; in ✱73·63,
    because of α ∪ β; in ✱73·69 and ✱73·7, because of γ; and in ✱73·8 to ✱73·85, because of ᗡ'R ⊂ β and β ⊂ D'R. In
    ✱73·88 α and δ are of one type and β and γ of one type.
  - Λ and sm are ambiguous as to type. The two Λ of ✱73·46 may be of two types, and in ✱73·33 the two sm have their
    types interchanged.

  ✱73·511 is corrected here, as the authors correct it in a list of errata in Vol. II: the print has β for the first
  α. The second edition has the corrected statement.

  The Schröder-Bernstein theorem. ✱73·8 to ✱73·88 follow PM's proof, which PM says is due to Zermelo. The ledger
  compares the citations, and it and the docstrings describe some differences of steps. "Hp ✱73·8", which is PM's
  abbreviation for the hypothesis of ✱73·8, is `QF.symHpChains`.

  Conditions that PM does not print. 41 of the 74 have a premise, on 46 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - 32 on one class: ✱73·12, ·13, ·14, ·15, ·22, ·23, ·24, ·25 to ·28, ·521, ·531, ·84, ·841 and ·85 on β; ✱73·11,
    ·131, ·141, ·21, ·231, ·241, ·3, ·41, ·42, ·51, ·511, ·52 and ·53 on α; ✱73·4, ·62 and ·621 on λ.
  - ✱73·72 on α and β; ✱73·61 and ·611 on x and α; ✱73·43 on x and y; ✱73·45, ·812 and ·82 on x; ✱73·142 on R and β;
    ✱73·301 on R.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter: always, or
  because its hypothesis, or one member of its equivalence, holds if none does. Without a premise none of the 41 is a
  theorem for every Lean function in the place of the letter (the counter-models at the end, one for each letter). For
  relations between terms and classes of terms each of the premises is a theorem; two such cases are in
  `check_star73_terms`. The λ of ✱73·4, ·62 and ·621 and the class of ✱73·42, ·52, ·521, ·53 and ·531 are classes of
  classes or of relations at every type. The other 33, the Schröder-Bernstein theorem among them, ask nothing of their
  letters. R ∈ α s̄m̄ β and α sm β themselves assert that some φ! gives α, and that some φ! gives β.

  Scope, as in PM/Star51.lean: each printed D'R, ᗡ'R, R'y, Cl'ᗡ'R, ι'x, x ↓ y and Cnv'sm has the smallest printed
  proposition around it as its scope, and the description written first has the larger scope. In ✱73·01 D⃖'α and ᗡ⃖'β
  have the scopes R ∈ D⃖'α and R ∈ ᗡ⃖'β; with a larger scope for both the class has the same members
  (`check_star73_01_scope`). What α sm β comes to for classes of terms, with no sign defined from ✱30 on, is the first
  part of `check_star73_terms`.

  The print. The statements, hints and Dem.s were read from the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. Beside ✱73·511 these slips were found in the print:
  - ✱73·2, Dem. (p. 480): no dot after "D'R̆ sm ᗡ'R̆", where the next line goes on with ⊃;
  - ✱73·44, Dem., first line (p. 483): "β = ι'y" for "β = ι'x", which the authors correct in the same list;
  - ✱73·48 (p. 484): the hint cites ✱73·46, where ✱73·47 is what is needed;
  - ✱73·71 (p. 486): "[73·701·04]", without ✱;
  - before ✱73·8 (p. 487): "✱95" for "✱94", which the authors correct on the Errata page of Vol. I;
  - ✱73·86, Dem., line (2) (p. 489): "⊢ :" for "⊢ .".
  The second edition (1925, pp. 455–467, read on one scan) corrects all but those of ✱73·2, ✱73·48 and ✱73·86. Of the
  formulas it corrects ✱73·511, and it adds brackets, round 1 → 1 in ✱73·01 and round R̆''α in ✱73·241. In the
  statements, the transcription has Cls'D'R for Cl'D'R in ✱73·52, a bracket too many in ✱73·8, and no ⊂ in ✱73·801.

  The ledger `data/star73_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q73_1` is ✱73·1,
  and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k l : Arg}
/-- ✱73·01 `α s̄m̄ β = 1 → 1 ∩ D⃖'α ∩ ᗡ⃖'β Df`. D⃖'α and ᗡ⃖'β are descriptions, and each has here the smallest scope,
    R ∈ D⃖'α and R ∈ ᗡ⃖'β, R being the variable of the class. With the whole R ∈ α s̄m̄ β for the scope of both the
    class has the same members (`check_star73_01_scope`). α and β are classes of things of any two kinds. -/
@[reducible] def symCorr (α : Sym V (.cls k)) (β : Sym V (.cls l)) : Sym V (.cls (.rel k l)) :=
  symInter (symInter (symSided symOne symOne) fun R => symDesc (symFn (symRelata symDom) α) fun μ => symMem R μ)
    fun R => symDesc (symFn (symRelata symCdom) β) fun μ => symMem R μ
/-- ✱73·02 `sm = α̂β̂(∃!α s̄m̄ β) Df`, a relation between classes of things of any two kinds. -/
@[reducible] def symSim : Sym V (.rel (.cls k) (.cls l)) := fun α β => symNonempty (symCorr α β)
end QF
scoped infix:60 " 𝐬𝐦̄ₖ " => QF.symCorr
scoped notation "𝐬𝐦ₖ" => QF.symSim
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m n : Arg}

/-! ## ✱73·01 to ✱73·28 -/
section Corr
variable (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l))
/-- ✱73·03 before ✱33·6·61 is used: `R ∈ α s̄m̄ β . ≡ . R ∈ 1 → 1 . R ∈ D⃖'α . R ∈ ᗡ⃖'β`, each description with the
    smallest scope, for any R, α and β. -/
theorem qcorrMem [Reducibility S] : QThm S (iff (R ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐃ₖ⃖ₖ ʻₖ α) fun μ => R ∈ₖ μ)) (symDesc (ᗡₖ⃖ₖ ʻₖ β) fun μ => R ∈ₖ μ))) :=
  have side := fun {n : Arg} (A : Sym V (.rel n (.rel k l))) (X : Sym V n) => qsymMem (S := S) (k := .rel k l)
    (ψ := fun R => symDesc (A⃖ₖ ʻₖ X) fun μ => R ∈ₖ μ) (Kind.ext_desc _ fun _ => qextMem _) (X := R)
      (qdescOut _ fun _ => qmemGiven R _)
  qiffTrans (qsym22_33 _ _ R) (qandIffCongr (qiffTrans (qsym22_33 _ _ R) (qandCongrR _ (side 𝐃ₖ α))) (side ᗡₖ β))
/-- ✱73·03 `⊢ : R ∈ α s̄m̄ β . ≡ . R ∈ 1 → 1 . α = D'R . β = ᗡ'R` [✱33·6·61 . (✱73·01)] The hint, for any R, α and β.
    -/
theorem q73_03 [Reducibility S] : QThm S (iff (R ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐃ₖ ʻₖ R) fun γ => α =ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => β =ₖ γ))) :=
  qiffTrans (qcorrMem R α β) (qandIffCongr (qandCongrR _ (qsym33_6 qrelDom α R)) (qsym33_6 qrelCdom β R))
/-- ✱73·03 with the classes that D'R and ᗡ'R are. -/
theorem qcorrAt [Reducibility S] : QThm S (iff (R ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (α =ₖ symDomCls R)) (β =ₖ symCdomCls R))) :=
  qiffTrans (q73_03 R α β) (qiffTrans (qandCongrL _ (QThm.mp (qsyl (qmemGiven R _) (qrelDom.atUnder (QL.t2_08 _)
    (Kind.ext_eqR (Arg.isKind _) α))) (qiffMp (QL.t5_32 _ _ _)))) (QThm.mp (qsyl (qsyl (QL.t3_26 _ _) (qmemGiven R _))
      (qrelCdom.atUnder (QL.t2_08 _) (Kind.ext_eqR (Arg.isKind _) β))) (qiffMp (QL.t5_32 _ _ _))))
/-- R ∈ α s̄m̄ β implies that predicative functions give α and β. -/
theorem qcorrGiven [Reducibility S] : QThm S (imp (R ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (symGiven α) (symGiven β))) :=
  qsyl (qiffMp (qcorrAt R α β)) (qandMono (qsyl (QL.t3_27 _ _) (qeqGivenL _ _)) (qeqGivenL _ _))
end Corr
/-- ∃!α s̄m̄ β is extensional in α and in β. -/
theorem qextCorr [Reducibility S] : (∀ β : Sym V (.cls l), Kind.Ext S (Arg.el (.cls k)) fun α => symSim α β) ∧
    ∀ α : Sym V (.cls k), Kind.Ext S (Arg.el (.cls l)) (symSim α) :=
  have hK := fun k => Arg.isKind (S := S) (V := V) k
  ⟨fun β => Kind.ext_of_iff (fun α => q10_11_281 fun φ => qcorrAt (Arg.app _ φ) α β) (Kind.ext_ex fun _ =>
      Kind.ext_and (Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (hK _) _)) (Kind.ext_const _)),
    fun α => Kind.ext_of_iff (fun β => q10_11_281 fun φ => qcorrAt (Arg.app _ φ) α β) (Kind.ext_ex fun _ =>
      Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (hK _) _))⟩
/-- ✱73·04 `⊢ : α sm β . ≡ . ∃!α s̄m̄ β` [(✱73·02)] The hint, with ✱21·3 for the relation sm, for any α and β. -/
theorem q73_04 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (iff (symHolds α 𝐬𝐦ₖ β) (∃!ₖ α 𝐬𝐦̄ₖ β)) :=
  qsymHoldsAny qextCorr.1 qextCorr.2 (QThm.mp (q10_11 fun φ => qcorrGiven (Arg.app _ φ) α β) (qiffMp (q10_23 _ _)))
/-- ✱73·1 `⊢ : α sm β . ≡ . (∃R) . R ∈ 1 → 1 . α = D'R . β = ᗡ'R` [✱73·03·04] The hint. -/
theorem q73_1 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) : QThm S (iff (symHolds α 𝐬𝐦ₖ β)
    (symEx fun R : Sym V (.rel k l) => QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α =ₖ γ))
      (symDesc (ᗡₖ ʻₖ R) fun γ => β =ₖ γ))) :=
  qiffTrans (q73_04 α β) (q10_11_281 fun _ => q73_03 _ α β)
/-! ### From a correlator to similarity and back -/
/-- α sm β under H, from R ∈ α s̄m̄ β under H (✱73·04); -/
theorem qsimOf [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {α : Sym V (.cls k)} {β : Sym V (.cls l)}
    (h : QThm S (imp H (R ∈ₖ α 𝐬𝐦̄ₖ β))) : QThm S (imp H (symHolds α 𝐬𝐦ₖ β)) :=
  qsyl (qsyl h (qexOfMem R _)) (qiffMpr (q73_04 α β))
/-- and what follows under H from R ∈ α s̄m̄ β at every value of the apparent variable R follows under H from α sm β.
    -/
theorem qsimOut [Reducibility S] {H C : QF V} {α : Sym V (.cls k)} {β : Sym V (.cls l)} (h : ∀ φ : V (Arg.rel k l).ty,
    QThm S (imp (QF.and H (Arg.app (.rel k l) φ ∈ₖ α 𝐬𝐦̄ₖ β)) C)) : QThm S (imp (QF.and H (symHolds α 𝐬𝐦ₖ β)) C) :=
  qsyl (qandR (qiffMp (q73_04 α β))) (qexR h)
/-- R ∈ α s̄m̄ β under H, if H implies R ∈ 1 → 1, α = D'R and β = ᗡ'R, with the classes (✱73·03). -/
theorem qcorrIn [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {α : Sym V (.cls k)} {β : Sym V (.cls l)}
    (h1 : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (h2 : QThm S (imp H (α =ₖ symDomCls R)))
    (h3 : QThm S (imp H (β =ₖ symCdomCls R))) : QThm S (imp H (R ∈ₖ α 𝐬𝐦̄ₖ β)) :=
  qsyl (qcomp (qcomp h1 h2) h3) (qiffMpr (qcorrAt R α β))
section Parts
variable (R : Sym V (.rel k l))
/-- ✱73·142 with the class that ᗡ'R is, for a β that a predicative function gives; -/
theorem qcorrLim [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) :
    QThm S (iff (R ↾ₖ β ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (β ⊂ₖ symCdomCls R)) (α =ₖ R ʻʻₖ β))) :=
  have hK := Arg.isKind (S := S) (V := V)
  qiffTrans (qcorrAt _ α β) (qiffTrans (qandIffCongr (qandCongrR _ (QThm.mp (qsym37_401 R β) ((hK _).congrR _ _ α)))
      (qiffTrans (QThm.mp (qsym35_64 R β) ((hK _).congrR _ _ β)) (qiffTrans (qsym13_16 _ _)
        (qiffSymm (QThm.mp hβ (qsym22_621 (symCdomCls R) (QL.t2_08 _)))))))
    (qiffTrans (QL.t4_32 _ _ _) (qiffTrans (qandCongrR _ (QL.t4_3 _ _)) (qiffSymm (QL.t4_32 _ _ _)))))
/-- `α ↿ R ∈ α s̄m̄ β . ≡ . α ↿ R ∈ 1 → 1 . α ⊂ D'R . β = R̆''α` with the class that D'R is, for an α that a
    predicative function gives. -/
theorem qcorrLimDom [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) :
    QThm S (iff (α ↿ₖ R ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (QF.and (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (α ⊂ₖ symDomCls R)) (β =ₖ R̆ₖ ʻʻₖ α))) :=
  have hK := Arg.isKind (S := S) (V := V)
  qiffTrans (qcorrAt _ α β) (qandIffCongr (qandCongrR _ (qiffTrans (QThm.mp (qsym35_61 α R) ((hK _).congrR _ _ α))
    (qiffTrans (qsym13_16 _ _) (qiffSymm (QThm.mp hα (qsym22_621 (symDomCls R) (QL.t2_08 _)))))))
      (QThm.mp (qsym37_4 α R) ((hK _).congrR _ _ β)))
/-- ✱73·142 `⊢ : R ↾ β ∈ α s̄m̄ β . ≡ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡ'R . α = R''β`. PM's Dem. (`qcorrLim`). R and β have the
    premise that some φ! gives each, which PM does not print (`not_qthm_star73_142_without_given_R`,
    `not_qthm_star73_142_without_given_β`). -/
theorem q73_142 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k))
    {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)) : QThm S (iff (R ↾ₖ β ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β))) :=
  qiffTrans (qcorrLim R α hβ) (qandCongrL _ (qandCongrR _ (qiffSymm ((qrelCdom.is hR).at (qextSubR β)))))
end Parts
section Facts
variable {H : QF V} {R : Sym V (.rel k l)} {α : Sym V (.cls k)} {β : Sym V (.cls l)}
    (h : QThm S (imp H (R ∈ₖ α 𝐬𝐦̄ₖ β)))
include h
/-- From R ∈ α s̄m̄ β under H: R ∈ 1 → 1 under H, -/
theorem qcorrOne [Reducibility S] : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl (qsyl h (qiffMp (qcorrAt R α β))) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
/-- from R ∈ α s̄m̄ β under H: α = D'R under H, for the class that D'R is, -/
theorem qcorrL [Reducibility S] : QThm S (imp H (α =ₖ symDomCls R)) :=
  qsyl (qsyl h (qiffMp (qcorrAt R α β))) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- from R ∈ α s̄m̄ β under H: β = ᗡ'R under H, for the class that ᗡ'R is, -/
theorem qcorrR [Reducibility S] : QThm S (imp H (β =ₖ symCdomCls R)) := qsyl (qsyl h (qiffMp (qcorrAt R α β)))
    (QL.t3_27 _ _)
/-- from R ∈ α s̄m̄ β under H: α ⊂ D'R under H, for the class that D'R is, -/
theorem qcorrSubL [Reducibility S] : QThm S (imp H (α ⊂ₖ symDomCls R)) :=
  qmprIff (qput (qsym22_42 _)) (qsyl (qcorrL h) (qextSubL _ _ _))
/-- from R ∈ α s̄m̄ β under H: β ⊂ ᗡ'R under H, for the class that ᗡ'R is, -/
theorem qcorrSubR [Reducibility S] : QThm S (imp H (β ⊂ₖ symCdomCls R)) :=
  qmprIff (qput (qsym22_42 _)) (qsyl (qcorrR h) (qextSubL _ _ _))
/-- from R ∈ α s̄m̄ β under H: α = R''β under H (✱37·25), -/
theorem qcorrImgL [Reducibility S] : QThm S (imp H (α =ₖ R ʻʻₖ β)) :=
  qeqTransUnder (qcorrL h) (qeqTransUnder (qput (qsymEqSymm (qsym37_25 R)))
    (qsyl (qsyl (qcorrR h) ((Arg.isKind _).symm _ _)) (qmapImg R _ _)))
/-- and from R ∈ α s̄m̄ β under H: β = R̆''α under H (✱37·25). -/
theorem qcorrImgR [Reducibility S] : QThm S (imp H (β =ₖ R̆ₖ ʻʻₖ α)) :=
  qeqTransUnder (qcorrR h) (qeqTransUnder (qput (qsymEqSymm (qsym37_25c R)))
    (qsyl (qsyl (qcorrL h) ((Arg.isKind _).symm _ _)) (qmapImg R̆ₖ _ _)))
end Facts
section Limited
variable (R : Sym V (.rel k l)) {H : QF V}
/-- `R ∈ 1 → 1 . ⊃ . R ↾ β ∈ 1 → 1`, from ✱71·29, -/
theorem qlimBoth [Reducibility S] (β : Sym V (.cls l)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl (q71_29 𝐕ₖ R β) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- and `R ∈ 1 → 1 . ⊃ . α ↿ R ∈ 1 → 1`, likewise. -/
theorem qlimBothDom [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl (q71_29 α R 𝐕ₖ) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
/-- `α ↿ R ∈ 1 → 1 . ≡ . R̆ ↾ α ∈ 1 → 1`, for any R and α (✱71·212 . ✱35·51). -/
theorem qlimTurn [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qiffTrans (q71_212 (qgivenLimDom α R)) (QThm.mp (qsym35_51 α R) (qextMem _ _ _))
/-- R ↾ β ∈ (R''β) s̄m̄ β under H, if H implies R ↾ β ∈ 1 → 1 and β ⊂ ᗡ'R, for the class that ᗡ'R is and a β that a
    predicative function gives; -/
theorem qlimCorr [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β))
    (h1 : QThm S (imp H (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (h2 : QThm S (imp H (β ⊂ₖ symCdomCls R))) : QThm S (imp H (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β)) :=
  qsyl (qcomp (qcomp h1 h2) (qput ((Arg.isKind _).reflX (qsymGivenImg R β)))) (qiffMpr (qcorrLim R _ hβ))
/-- α ↿ R ∈ α s̄m̄ (R̆''α) under H, if H implies α ↿ R ∈ 1 → 1 and α ⊂ D'R, for the class that D'R is and an α that a
    predicative function gives. -/
theorem qlimCorrDom [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    (h1 : QThm S (imp H (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (h2 : QThm S (imp H (α ⊂ₖ symDomCls R))) :
    QThm S (imp H (α ↿ₖ R ∈ₖ α 𝐬𝐦̄ₖ (R̆ₖ ʻʻₖ α))) :=
  qsyl (qcomp (qcomp h1 h2) (qput ((Arg.isKind _).reflX (qsymGivenImg R̆ₖ α)))) (qiffMpr (qcorrLimDom R hα _))
/-- α sm β under H, if H implies R ↾ β ∈ 1 → 1, β ⊂ ᗡ'R and α = R''β, for a β that a predicative function gives; -/
theorem qlimSim [Reducibility S] {α : Sym V (.cls k)} {β : Sym V (.cls l)} (hβ : QThm S (symGiven β))
    (h1 : QThm S (imp H (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (h2 : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)))
    (h3 : QThm S (imp H (α =ₖ R ʻʻₖ β))) : QThm S (imp H (symHolds α 𝐬𝐦ₖ β)) :=
  qsimOf (qsyl (qcomp (qcomp h1 (qsyl h2 (qsubCdom R β))) h3) (qiffMpr (qcorrLim R α hβ)))
/-- α sm β under H, if H implies α ↿ R ∈ 1 → 1, α ⊂ D'R and β = R̆''α, for an α that a predicative function gives. -/
theorem qlimSimDom [Reducibility S] {α : Sym V (.cls k)} {β : Sym V (.cls l)} (hα : QThm S (symGiven α))
    (h1 : QThm S (imp H (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (h2 : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)))
    (h3 : QThm S (imp H (β =ₖ R̆ₖ ʻʻₖ α))) : QThm S (imp H (symHolds α 𝐬𝐦ₖ β)) :=
  qsimOf (qsyl (qcomp (qcomp h1 (qsyl h2 (qrelDom.imp R (qextSubR α)))) h3) (qiffMpr (qcorrLimDom R hα β)))
/-- R ↾ β ∈ 1 → 1 under H, if H implies R ∈ 1 → Cls and R ↾ β ∈ Cls → 1 (✱71·26·103); -/
theorem qlimOneOne [Reducibility S] {β : Sym V (.cls l)} (h1 : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (h2 : QThm S (imp H (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) : QThm S (imp H (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qoneBoth
        (qsyl h1 (q71_26 R β)) h2
/-- α ↿ R ∈ 1 → 1 under H, if H implies R ∈ Cls → 1 and α ↿ R ∈ 1 → Cls (✱71·261·103). -/
theorem qlimOneOneDom [Reducibility S] {α : Sym V (.cls k)} (h1 : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (h2 : QThm S (imp H (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) : QThm S (imp H (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qoneBoth h2
        (qsyl h1 (q71_261 α R))
end Limited
/-- `α sm β . ≡ . (∃R) . GR`, if R ∈ α s̄m̄ β implies GR, and GR implies α sm β, at every value of the apparent
    variable R. -/
theorem qsimIff [Reducibility S] {α : Sym V (.cls k)} {β : Sym V (.cls l)} {G : Sym V (.rel k l) → QF V}
    (h1 : ∀ φ, QThm S (imp (Arg.app (.rel k l) φ ∈ₖ α 𝐬𝐦̄ₖ β) (G (Arg.app _ φ))))
    (h2 : ∀ φ, QThm S (imp (G (Arg.app _ φ)) (symHolds α 𝐬𝐦ₖ β))) : QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx G)) :=
  qiffI (qsyl (qiffMp (q73_04 α β)) (q10_11_28 h1)) (QThm.mp (q10_11 h2) (qiffMp (q10_23 _ _)))
section Ways
variable {α : Sym V (.cls k)} {β : Sym V (.cls l)}
/-- R ∈ α s̄m̄ β implies β ⊂ ᗡ'R, for a value of the apparent variable R, -/
theorem qcorrInCdom [Reducibility S] (φ : V (Arg.rel k l).ty) : QThm S (imp (Arg.app (.rel k l) φ ∈ₖ α 𝐬𝐦̄ₖ β)
    (symDesc (ᗡₖ ʻₖ Arg.app (.rel k l) φ) fun γ => β ⊂ₖ γ)) :=
  qsyl (qcorrSubR (QL.t2_08 _)) (qiffMpr ((qrelCdom.is ((Arg.isKind _).red_p φ)).at (qextSubR β)))
/-- and α ⊂ D'R, for a value of the apparent variable R. -/
theorem qcorrInDom [Reducibility S] (φ : V (Arg.rel k l).ty) : QThm S (imp (Arg.app (.rel k l) φ ∈ₖ α 𝐬𝐦̄ₖ β)
    (symDesc (𝐃ₖ ʻₖ Arg.app (.rel k l) φ) fun γ => α ⊂ₖ γ)) :=
  qsyl (qcorrSubL (QL.t2_08 _)) (qiffMpr ((qrelDom.is ((Arg.isKind _).red_p φ)).at (qextSubR α)))
/-- ✱73·11 `⊢ : α sm β . ≡ . (∃R) . R ∈ 1 → 1 . α ⊂ D'R . β = R̆''α`. PM's lines, with ✱35·61 and ✱22·621 for ✱35·62
    (`qcorrLimDom`). α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_11_without_given`). -/
theorem q73_11 [Reducibility S] (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) : QThm S (iff (symHolds α 𝐬𝐦ₖ β)
    (symEx fun R : Sym V (.rel k l) => QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (β =ₖ R̆ₖ ʻʻₖ α))) :=
  qsimIff (fun φ => qcomp (qcomp (qcorrOne (QL.t2_08 _)) (qcorrInDom φ)) (qcorrImgR (QL.t2_08 _)))
    fun φ => qlimSimDom (Arg.app _ φ) hα (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qlimBothDom _ α))
      (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱73·12 `⊢ : α sm β . ≡ . (∃R) . R ∈ 1 → 1 . β ⊂ ᗡ'R . α = R''β` [Proof as in ✱73·11] So it is here, with R ↾ β for
    α ↿ R (`qcorrLim`). β has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_12_without_given`). -/
theorem q73_12 [Reducibility S] (α : Sym V (.cls k)) (hβ : QThm S (symGiven β)) : QThm S (iff (symHolds α 𝐬𝐦ₖ β)
    (symEx fun R : Sym V (.rel k l) => QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (α =ₖ R ʻʻₖ β))) :=
  qsimIff (fun φ => qcomp (qcomp (qcorrOne (QL.t2_08 _)) (qcorrInCdom φ)) (qcorrImgL (QL.t2_08 _)))
    fun φ => qlimSim (Arg.app _ φ) hβ (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qlimBoth _ β))
      (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱73·13 `⊢ : α sm β . ≡ . (∃R) . R ∈ 1 → Cls . R ↾ β ∈ Cls → 1 . β ⊂ ᗡ'R . α = R''β`. PM's lines, with ✱35·64 and
    ✱22·621 for ✱35·65 (`qcorrLim`). β has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_13_without_given`). -/
theorem q73_13 [Reducibility S] (α : Sym V (.cls k)) (hβ : QThm S (symGiven β)) : QThm S (iff (symHolds α 𝐬𝐦ₖ β)
    (symEx fun R : Sym V (.rel k l) => QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β))) :=
  qsimIff (fun φ => qcomp (qcomp (qcomp (qoneL (qcorrOne (QL.t2_08 _))) (qsyl (qoneR (qcorrOne (QL.t2_08 _)))
      (q71_271 _ β))) (qcorrInCdom φ)) (qcorrImgL (QL.t2_08 _)))
    fun φ => qlimSim (Arg.app _ φ) hβ (qlimOneOne _ (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱73·131 `⊢ : α sm β . ≡ . (∃R) . R ∈ Cls → 1 . α ↿ R ∈ 1 → Cls . α ⊂ D'R . β = R̆''α` [Proof as in ✱73·13] So it
    is here, with α ↿ R for R ↾ β (`qcorrLimDom`). α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_131_without_given`). -/
theorem q73_131 [Reducibility S] (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) : QThm S (iff (symHolds α 𝐬𝐦ₖ β)
    (symEx fun R : Sym V (.rel k l) => QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (β =ₖ R̆ₖ ʻʻₖ α))) :=
  qsimIff (fun φ => qcomp (qcomp (qcomp (qoneR (qcorrOne (QL.t2_08 _))) (qsyl (qoneL (qcorrOne (QL.t2_08 _)))
      (q71_27 α _))) (qcorrInDom φ)) (qcorrImgR (QL.t2_08 _)))
    fun φ => qlimSimDom (Arg.app _ φ) hα (qlimOneOneDom _ (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱71·55 for R̆ and α: `R ∈ Cls → 1 . ⊃ :. α ↿ R ∈ 1 → 1 . ≡ : y, z ∈ α . R̆'y = R̆'z . ⊃_{y,z} . y = z`. -/
theorem qlimTurnIff [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (iff (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ α) (z ∈ₖ α))
      (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u =ₖ v)) (y =ₖ z)))) :=
  qimpIffTransL (qlimTurn R α) (qsyl (qconvMany R) (q71_55 R̆ₖ α))
/-- ✱73·14 `⊢ :. α sm β . ≡ : (∃R) : R ∈ 1 → Cls . β ⊂ ᗡ'R . α = R''β : y, z ∈ β . R'y = R'z . ⊃_{y,z} . y = z`. By
    ✱71·55 for each R, from ✱73·142 and the like, both ways; PM goes from ✱73·13 by ✱71·55·26·103. β has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star73_14_without_given`). -/
theorem q73_14 [Reducibility S] (α : Sym V (.cls k)) (hβ : QThm S (symGiven β)) : QThm S (iff (symHolds α 𝐬𝐦ₖ β)
    (symEx fun R : Sym V (.rel k l) => QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (α =ₖ R ʻʻₖ β)) (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β))
        (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ z)))) :=
  qsimIff (fun φ => have o := qcorrOne (S := S) (QL.t2_08 (Arg.app (.rel k l) φ ∈ₖ α 𝐬𝐦̄ₖ β))
      qcomp (qcomp (qcomp (qoneL o) (qcorrInCdom φ)) (qcorrImgL (QL.t2_08 _)))
        (qmpIff (qsyl o (qlimBoth _ β)) (qsyl (qoneL o) (q71_55 _ β))))
    fun φ => qlimSim (Arg.app _ φ) hβ (qmprIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t3_26 _ _) (q71_55 _ β))))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
        (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱73·141 `⊢ :. α sm β . ≡ : (∃R) : R ∈ Cls → 1 . α ⊂ D'R . β = R̆''α : y, z ∈ α . R̆'y = R̆'z . ⊃_{y,z} . y = z`
    [Proof as in ✱73·14] So it is here, with ✱71·55 for R̆ (`qlimTurnIff`). α has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star73_141_without_given`). -/
theorem q73_141 [Reducibility S] (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) : QThm S (iff (symHolds α 𝐬𝐦ₖ β)
    (symEx fun R : Sym V (.rel k l) => QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (β =ₖ R̆ₖ ʻʻₖ α)) (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ α) (z ∈ₖ α))
        (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u =ₖ v)) (y =ₖ z)))) :=
  qsimIff (fun φ => have o := qcorrOne (S := S) (QL.t2_08 (Arg.app (.rel k l) φ ∈ₖ α 𝐬𝐦̄ₖ β))
      qcomp (qcomp (qcomp (qoneR o) (qcorrInDom φ)) (qcorrImgR (QL.t2_08 _)))
        (qmpIff (qsyl o (qlimBothDom _ α)) (qsyl (qoneR o) (qlimTurnIff _ α))))
    fun φ => qlimSimDom (Arg.app _ φ) hα (qmprIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t3_26 _ _) (qlimTurnIff _ α))))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
        (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱73·15 `⊢ : α sm β . ≡ . (∃R) . R ↾ β ∈ 1 → 1 . β ⊂ ᗡ'R . α = R''β`. PM's Dem. β has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star73_15_without_given`). -/
theorem q73_15 [Reducibility S] (α : Sym V (.cls k)) (hβ : QThm S (symGiven β)) : QThm S (iff (symHolds α 𝐬𝐦ₖ β)
    (symEx fun R : Sym V (.rel k l) => QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (α =ₖ R ʻʻₖ β))) :=
  qsimIff (fun φ => qcomp (qcomp (qsyl (qcorrOne (QL.t2_08 _)) (qlimBoth _ β)) (qcorrInCdom φ))
      (qcorrImgL (QL.t2_08 _)))
    fun φ => qlimSim (Arg.app _ φ) hβ (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
        (QL.t3_27 _ _)
end Ways
section Cases
variable (R : Sym V (.rel k l))
/-- `R ∈ 1 → 1 . ⊃ . R ∈ (D'R) s̄m̄ (ᗡ'R)`, with the classes, -/
theorem qsidesCorr [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ (symDomCls R) 𝐬𝐦̄ₖ (symCdomCls R))) :=
  qcorrIn (QL.t2_08 _) (qput ((Arg.isKind _).reflX (qkfunDom.1 R))) (qput ((Arg.isKind _).reflX (qkfunCdom.1 R)))
/-- and `R ∈ 1 → 1 . ⊃ . R̆ ∈ (ᗡ'R) s̄m̄ (D'R)`. -/
theorem qsidesTurn [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ∈ₖ (symCdomCls R) 𝐬𝐦̄ₖ (symDomCls R))) :=
  qcorrIn (qconvOne 𝟏ₖ 𝟏ₖ (QL.t2_08 _)) (qput (qsymEqSymm (qsym33_2 R))) (qput (qsym33_21 R))
/-- ✱73·2 `⊢ : R ∈ 1 → 1 . ⊃ . D'R sm ᗡ'R . ᗡ'R sm D'R`. PM's Dem., R itself being the correlator, and R̆ in the
    second part (`qsidesCorr`, `qsidesTurn`). -/
theorem q73_2 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ R) fun δ => symHolds γ 𝐬𝐦ₖ δ)
    (symDesc (ᗡₖ ʻₖ R) fun δ => symDesc (𝐃ₖ ʻₖ R) fun γ => symHolds δ 𝐬𝐦ₖ γ))) :=
  have g := qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝟏ₖ)
  qcomp (qmprIff (qsimOf (qsidesCorr R)) (qrelDom.at2Under qrelCdom g g (fun _ => qextHoldsL _ _) fun _ => qextHoldsR
      _ _))
    (qmprIff (qsimOf (qsidesTurn R)) (qrelCdom.at2Under qrelDom g g (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _
        _))
/-- ✱73·21 `⊢ : R ∈ 1 → 1 . α ⊂ D'R . ⊃ . α sm R̆''α . α ↿ R ∈ α s̄m̄ (R̆''α)` [✱73·11] The lines of ✱73·11 from right
    to left, which show α ↿ R to be the correlator (`qlimCorrDom`). α has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star73_21_without_given`). -/
theorem q73_21 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S
    (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (QF.and (symHolds α 𝐬𝐦ₖ (R̆ₖ ʻʻₖ α)) (α ↿ₖ R ∈ₖ α 𝐬𝐦̄ₖ (R̆ₖ ʻʻₖ α)))) :=
  have c := qlimCorrDom R hα (qsyl (QL.t3_26 _ _) (qlimBothDom R α))
      (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR α)))
  qcomp (qsimOf c) c
/-- ✱73·22 `⊢ : R ∈ 1 → 1 . β ⊂ ᗡ'R . ⊃ . R''β sm β . R ↾ β ∈ (R''β) s̄m̄ β` [✱73·12] The lines of ✱73·12 from right
    to left (`qlimCorr`). β has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_22_without_given`). -/
theorem q73_22 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) : QThm S
    (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) :=
  have c := qlimCorr R hβ (qsyl (QL.t3_26 _ _) (qlimBoth R β)) (qsyl (QL.t3_27 _ _) (qsubCdom R β))
  qcomp (qsimOf c) c
/-- ✱73·23 `⊢ : R ∈ 1 → Cls . β ⊂ ᗡ'R . R ↾ β ∈ Cls → 1 . ⊃ . R''β sm β . R ↾ β ∈ (R''β) s̄m̄ β` [✱73·13] The lines of
    ✱73·13 from right to left (`qlimCorr`). β has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_23_without_given`). -/
theorem q73_23 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) : QThm S
    (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) :=
  have c := qlimCorr R hβ (qlimOneOne R (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsubCdom R β)))
  qcomp (qsimOf c) c
/-- ✱73·231 `⊢ : R ∈ Cls → 1 . α ⊂ D'R . α ↿ R ∈ 1 → Cls . ⊃ . α sm R̆''α . α ↿ R ∈ α s̄m̄ (R̆''α)` [✱73·131] The
    lines of ✱73·131 from right to left (`qlimCorrDom`). α has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star73_231_without_given`). -/
theorem q73_231 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S
    (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (QF.and (symHolds α 𝐬𝐦ₖ (R̆ₖ ʻʻₖ α)) (α ↿ₖ R ∈ₖ α 𝐬𝐦̄ₖ (R̆ₖ ʻʻₖ α)))) :=
  have c := qlimCorrDom R hα (qlimOneOneDom R (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR α))))
  qcomp (qsimOf c) c
/-- ✱73·24 `⊢ :. R ∈ 1 → Cls . β ⊂ ᗡ'R : y, z ∈ β . R'y = R'z . ⊃_{y,z} . y = z : ⊃ . R''β sm β . R ↾ β ∈ (R''β) s̄m̄
    β` [✱73·14·142] The lines of ✱73·14 from right to left (`qlimCorr`). β has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star73_24_without_given`). -/
theorem q73_24 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) : QThm S
    (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β))
        (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ z)))
      (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) :=
  have c := qlimCorr R hβ (qmprIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (q71_55 R β))))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsubCdom R β)))
  qcomp (qsimOf c) c
/-- ✱73·241 `⊢ :. R ∈ Cls → 1 . α ⊂ D'R : y, z ∈ α . R̆'y = R̆'z . ⊃_{y,z} . y = z : ⊃ . α sm R̆''α . α ↿ R ∈ α s̄m̄
    R̆''α` [✱73·141·03] The lines of ✱73·141 from right to left (`qlimCorrDom`). α has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star73_241_without_given`). -/
theorem q73_241 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S
    (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ α) (z ∈ₖ α))
        (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u =ₖ v)) (y =ₖ z)))
      (QF.and (symHolds α 𝐬𝐦ₖ (R̆ₖ ʻʻₖ α)) (α ↿ₖ R ∈ₖ α 𝐬𝐦̄ₖ (R̆ₖ ʻʻₖ α)))) :=
  have c := qlimCorrDom R hα (qmprIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qlimTurnIff R α))))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR α))))
  qcomp (qsimOf c) c
/-- ✱73·25 `⊢ :. (y) . E!R'y : y, z ∈ β . R'y = R'z . ⊃_{y,z} . y = z : ⊃ . R''β sm β`. PM's Dem. β has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star73_25_without_given`). -/
theorem q73_25 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) : QThm S
    (imp (QF.and (symAll fun y => symE (R ʻₖ y))
        (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β))
      (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ z))) (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β)) :=
  qsimOf (qlimCorr R hβ (qmprIff (QL.t3_27 _ _) (qsyl (qsyl (QL.t3_26 _ _) (q71_166 R)) (q71_55 R β)))
    (qsyl (QL.t3_26 _ _) (qsym33_431 R β)))
/-- ✱73·26 `⊢ :. (y) . E!R'y : R ∈ 1 → 1 : ⊃ . R''β sm β . R ↾ β ∈ (R''β) s̄m̄ β`. PM's Dem. β has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star73_26_without_given`). -/
theorem q73_26 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) : QThm S
    (imp (QF.and (symAll fun y => symE (R ʻₖ y)) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) :=
  have c := qlimCorr R hβ (qsyl (QL.t3_27 _ _) (qlimBoth R β)) (qsyl (QL.t3_26 _ _) (qsym33_431 R β))
  qcomp (qsimOf c) c
/-- ✱73·27 `⊢ :. R'y = R'z . ≡_{y,z} . y = z : ⊃ . R''β sm β . R ↾ β ∈ (R''β) s̄m̄ β` [✱73·26 . ✱71·57] The hint. β
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star73_27_without_given`). -/
theorem q73_27 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) : QThm S
    (imp (symAll fun y => symAll fun z => iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))
      (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) :=
  qsyl (qsyl (qiffMp (q71_57 R)) (QL.t3_22 _ _)) (q73_26 R hβ)
/-- ✱71·58 with the class that ᗡ'R is, for any R: the hypothesis of ✱73·28 implies R ↾ β ∈ 1 → 1 and β ⊂ ᗡ'R. -/
theorem qlimSamePairs [Reducibility S] (β : Sym V (.cls l)) : QThm S (imp
    (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
      (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
    (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (β ⊂ₖ symCdomCls R))) :=
  have one := q10_11_21 fun θ => qsyl (q11_1 (fun φ θ => imp (QF.and (Arg.app l φ ∈ₖ β) (Arg.app l θ ∈ₖ β))
      (iff (symDesc (R ʻₖ Arg.app l φ) fun u => symDesc (R ʻₖ Arg.app l θ) fun v => u =ₖ v)
          (Arg.app l φ =ₖ Arg.app l θ))) θ θ)
      (qimpCongr (qiffMp (QL.t4_24 _)) (qsyl (qiffElimOf (S := S) ((Arg.isKind l).refl θ)) (Kind.descE _)))
  qcomp (qmprIff (q10_11_27 fun _ => q10_11_27 fun _ => qsyl (QThm.mp (QL.t3_26 _ _) (QL.t2_05 _ _ _))
      (qsyl (QL.t3_31 _ _ _) (QThm.mp (qiffMp (qlimSame R β _ _)) (QL.t2_06 _ _ _))))
    (qsyl (qsyl one (qsyl (q10_11_27 fun θ => QThm.mp
        (qsyl (qiffMp (qsym22_33 β (symCdomCls R) (Arg.app l θ))) (QL.t3_26 _ _))
      (QL.t2_06 _ _ _)) (qiffMpr (qlimOne R β)))) (q71_54 (R ↾ₖ β))))
    (qsyl one (q10_11_27 fun _ => QThm.mp (qsym33_43 R _) (QL.t2_05 _ _ _)))
/-- ✱73·28 `⊢ :: y, z ∈ β . ⊃_{y,z} : R'y = R'z . ≡ . y = z :. ⊃ . R''β sm β . R ↾ β ∈ (R''β) s̄m̄ β`. PM's Dem., with
    the lines of ✱71·58 for the class that ᗡ'R is (`qlimSamePairs`), so that nothing is asked of R. β has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star73_28_without_given`). -/
theorem q73_28 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) : QThm S (imp
    (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
      (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
    (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) :=
  have c := qlimCorr R hβ (qsyl (qlimSamePairs R β) (QL.t3_26 _ _)) (qsyl (qlimSamePairs R β) (QL.t3_27 _ _))
  qcomp (qsimOf c) c
end Cases
/-! ## ✱73·3 to ✱73·37 -/
/-- `A''α sm α . A ↾ α ∈ (A''α) s̄m̄ α`, for a relation A in 1 → 1 that belongs to F, and an α that a predicative
    function gives (✱73·26). -/
theorem qimgCorr [Reducibility S] {A : Sym V (.rel k l)} {F : Sym V l → Sym V k} (hA : KRel S A F)
    (one : QThm S (A ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) :
    QThm S (QF.and (symHolds (A ʻʻₖ α) 𝐬𝐦ₖ α) (A ↾ₖ α ∈ₖ (A ʻʻₖ α) 𝐬𝐦̄ₖ α)) :=
  QThm.mp (qandI (q10_11 fun θ => (hA.is ((Arg.isKind _).red_p θ)).exists1) one) (q73_26 A hα)
/-- ✱73·3 `⊢ . α sm α . I ↾ α ∈ α s̄m̄ α`. PM's Dem. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_3_without_given`). -/
theorem q73_3 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (QF.and (symHolds α 𝐬𝐦ₖ α) (𝐈ₖ ↾ₖ α ∈ₖ α 𝐬𝐦̄ₖ α)) :=
  have c := QThm.mp (qandI (qandI (QThm.mp q72_17 (qlimBoth 𝐈ₖ α)) (QThm.mp (qsym24_11 α) (qiffMpr
    (QThm.mp qdomIdent.2 (qextSubR α _ _))))) (qsymEqSymm (q50_16 hα))) (qiffMpr (qcorrLim 𝐈ₖ α hα))
  qandI (QThm.mp (QThm.mp c (qexOfMem _ _)) (qiffMpr (q73_04 α α))) c
/-- R̆ ∈ β s̄m̄ α under H, from R ∈ α s̄m̄ β under H, for any R. -/
theorem qcorrTurn [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {α : Sym V (.cls k)} {β : Sym V (.cls l)}
    (h : QThm S (imp H (R ∈ₖ α 𝐬𝐦̄ₖ β))) : QThm S (imp H (R̆ₖ ∈ₖ β 𝐬𝐦̄ₖ α)) :=
  qcorrIn (qconvOne 𝟏ₖ 𝟏ₖ (qcorrOne h)) (qeqTransUnder (qcorrR h) (qput (qsymEqSymm (qsym33_2 R))))
    (qeqTransUnder (qcorrL h) (qput (qsym33_21 R)))
/-- ✱73·301 `⊢ : R ∈ α s̄m̄ β . ≡ . R̆ ∈ β s̄m̄ α`. PM's Dem. from left to right, for any R (`qcorrTurn`); from right
    to left it is the same for R̆, with ✱31·33. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_301_without_given`). -/
theorem q73_301 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k))
    (β : Sym V (.cls l)) :
    QThm S (iff (R ∈ₖ α 𝐬𝐦̄ₖ β) (R̆ₖ ∈ₖ β 𝐬𝐦̄ₖ α)) :=
  qiffI (qcorrTurn (QL.t2_08 _)) (qsyl (qcorrTurn (QL.t2_08 _)) (qiffMp (QThm.mp (qconvTwice hR) (qextMem _ _ _))))
/-- `α sm β . ⊃ . β sm α`. -/
theorem qsimTurn [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (imp (symHolds α 𝐬𝐦ₖ β) (symHolds β 𝐬𝐦ₖ α)) :=
  qsyl (qcomp (QL.t2_08 _) (QL.t2_08 _)) (qsimOut fun _ => qsimOf (qcorrTurn (QL.t3_27 _ _)))
/-- ✱73·31 `⊢ : α sm β . ≡ . β sm α` [✱73·301·04 . ✱31·52] The lines of ✱73·301 from left to right (`qsimTurn`), once
    for α and β and once for β and α, so that ✱31·52 is not needed. -/
theorem q73_31 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symHolds β 𝐬𝐦ₖ α)) := qiffI (qsimTurn α β) (qsimTurn β α)
/-- ✱73·311 `⊢ : R ∈ α s̄m̄ β . S ∈ β s̄m̄ γ . ⊃ . R | S ∈ α s̄m̄ γ`. PM's Dem. -/
theorem q73_311 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l m)) (α : Sym V (.cls k))
    (β : Sym V (.cls l))
    (γ : Sym V (.cls m)) : QThm S (imp (QF.and (R ∈ₖ α 𝐬𝐦̄ₖ β) (T ∈ₖ β 𝐬𝐦̄ₖ γ)) (R ❘ₖ T ∈ₖ α 𝐬𝐦̄ₖ γ)) :=
  have r := QL.t3_26 (S := S) (R ∈ₖ α 𝐬𝐦̄ₖ β) (T ∈ₖ β 𝐬𝐦̄ₖ γ)
  have t := QL.t3_27 (S := S) (R ∈ₖ α 𝐬𝐦̄ₖ β) (T ∈ₖ β 𝐬𝐦̄ₖ γ)
  qcorrIn (qsyl (qcomp (qcorrOne r) (qcorrOne t)) (q71_252 R T))
    (qeqTransUnder (qcorrImgL r) (qeqTransUnder (qsyl (qcorrL t) (qmapImg R _ _))
        (qput (qsymEqSymm (qsym37_32 R T)))))
    (qeqTransUnder (qcorrImgR t) (qeqTransUnder (qsyl (qcorrR r) (qmapImg T̆ₖ _ _))
        (qput (qsymEqSymm (qsym37_32c R T)))))
/-- ✱73·32 `⊢ : α sm β . β sm γ . ⊃ . α sm γ` [✱73·311·04] The hint. α, β and γ need not be of one type. -/
theorem q73_32 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (γ : Sym V (.cls m)) :
    QThm S (imp (QF.and (symHolds α 𝐬𝐦ₖ β) (symHolds β 𝐬𝐦ₖ γ)) (symHolds α 𝐬𝐦ₖ γ)) :=
  qsyl (QThm.mp (qiffMp (q73_04 α β)) (QL.t3_45 _ _ _)) (qsyl (QL.t3_22 _ _) (qexR fun φ => qsyl (QL.t3_22 _ _)
    (qsimOut fun θ => qsimOf (q73_311 (Arg.app _ φ) (Arg.app _ θ) α β γ))))
/-- A predicative function gives the relation sm. -/
theorem qgivenSim [Reducibility S] : QThm S (symGiven (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls l)))) :=
  qgivenRel qextCorr.1 qextCorr.2
/-- ✱73·33 with the relation that Cnv'sm is. -/
theorem qsimConv [Reducibility S] : QThm S
    ((𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls l)))̆ₖ =ₖ (𝐬𝐦ₖ : Sym V (.rel (.cls l) (.cls k)))) :=
  qsymEqRI (qkfunConv.1 _) qgivenSim fun _ _ => qiffTrans (qsym31_11 _ _ _) (q73_31 _ _)
/-- ✱73·33 `⊢ . Cnv'sm = sm` [✱73·31 . ✱31·131] The hint. If the sm on the left relates classes of type α to classes
    of type β, that on the right relates classes of type β to classes of type α. -/
theorem q73_33 [Reducibility S] : QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls l)))) fun P => P =ₖ
    𝐬𝐦ₖ) :=
  (qrelCnv.is qgivenSim).eqL KMap.id qsimConv
/-- ✱73·34 `⊢ . sm² = sm`. PM's line (1), with ✱34·1 for ✱34·55; then ✱34·81 for ✱34·8. sm² here is the product of the
    relation sm between classes of one type into itself. -/
theorem q73_34 [Reducibility S] :
    QThm S ((𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls k))) ❘ₖ (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls k))) =ₖ 𝐬𝐦ₖ) :=
  QThm.mp (QThm.mp (qandI (q10_11 fun _ => q10_11 fun _ => qsyl (qiffMp (qsym34_1 _ _ _ _)) (QThm.mp (q10_11 fun _ =>
      q73_32 _ _ _) (qiffMp (q10_23 _ _)))) (qsymEqSymm qsimConv))
          (qiffMp (qsym34_81 (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls k))))))
    (QL.t3_26 _ _)
/-- ✱73·35 with the classes: that D'sm is is Cls, and that ᗡ'sm is is Cls. -/
theorem qsimSides [Reducibility S] : QThm S (symDomCls (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls k))) =ₖ 𝐂𝐥𝐬ₖ) ∧
    QThm S (symCdomCls (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls k))) =ₖ 𝐂𝐥𝐬ₖ) :=
  have g := (Arg.isKind (S := S) (V := V) (.cls k)).red_p
  have r := fun φ => QThm.mp (QThm.mp (q73_3 (S := S) (g φ)) (QL.t3_26 _ _)) (qsym33_14 𝐬𝐦ₖ φ φ)
  have c := fun φ => QThm.mp (g φ) (qiffMpr (qsym20_4 (S := S) (Arg.app (.cls k) φ)))
  ⟨qsymEqI (qkfunDom.1 _) qgivenCls fun φ => qiffI (qput (c φ)) (qput (QThm.mp (r φ) (QL.t3_26 _ _))),
    qsymEqI (qkfunCdom.1 _) qgivenCls fun φ => qiffI (qput (c φ)) (qput (QThm.mp (r φ) (QL.t3_27 _ _)))⟩
/-- ✱73·35 `⊢ . D'sm = ᗡ'sm = Cls`. PM's line (1) at a value α of the apparent variable. There α ∈ Cls holds too, so
    that the lines from ✱73·1 on are not needed (`qsimSides`). sm relates classes of one type here, as D'sm = ᗡ'sm
    requires. -/
theorem q73_35 [Reducibility S] : QThm S (QF.and
    (symDesc (𝐃ₖ ʻₖ (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls k)))) fun γ => symDesc
        (ᗡₖ ʻₖ (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls k))))
      fun δ => γ =ₖ δ) (symDesc (ᗡₖ ʻₖ (𝐬𝐦ₖ : Sym V (.rel (.cls k) (.cls k)))) fun δ => δ =ₖ 𝐂𝐥𝐬ₖ)) :=
  qandI ((qrelDom.is qgivenSim).eq (qrelCdom.is qgivenSim) KMap.id KMap.id
      (qsymEqTrans qsimSides.1 (qsymEqSymm qsimSides.2))) ((qrelCdom.is qgivenSim).eqL KMap.id qsimSides.2)
/-- ✱73·36 `⊢ :. α sm β . ⊃ : ∃!α . ≡ . ∃!β`. PM's Dem. -/
theorem q73_36 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (imp (symHolds α 𝐬𝐦ₖ β) (iff (∃!ₖ α) (∃!ₖ β))) :=
  qsyl (qiffMp (q73_04 α β)) (QThm.mp (q10_11 fun _ => qimpIffTrans (qsyl (qcorrL (QL.t2_08 _)) (qextNonempty _ _))
    (qimpIffTransL (qiffTrans (qexDom _) (qiffSymm (qexCdom _)))
        (qimpIffSymm (qsyl (qcorrR (QL.t2_08 _)) (qextNonempty _ _)))))
      (qiffMp (q10_23 _ _)))
/-- ✱73·37 `⊢ :. α sm β . ⊃ : γ sm α . ≡ . γ sm β`. PM's Dem. -/
theorem q73_37 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) (γ : Sym V (.cls m)) :
    QThm S (imp (symHolds α 𝐬𝐦ₖ β) (iff (symHolds γ 𝐬𝐦ₖ α) (symHolds γ 𝐬𝐦ₖ β))) :=
  qiffUnder (QThm.mp (qsyl (QL.t3_22 _ _) (q73_32 γ α β)) (QL.t3_3 _ _ _))
    (QThm.mp (qsyl (qsyl (QL.t3_22 _ _) (qandR (qsimTurn α β))) (q73_32 γ β α)) (QL.t3_3 _ _ _))

/-! ## ✱73·4 to ✱73·48 -/
/-- ✱73·4 `⊢ . Cnv''λ sm λ . Cnv ↾ λ ∈ (Cnv''λ) s̄m̄ λ` [✱73·26 . ✱72·11 . ✱31·13] The hint (`qimgCorr`). λ, `lam` in
    Lean, has the premise that some φ! gives it, which PM does not print (`not_qthm_star73_4_without_given`). -/
theorem q73_4 [Reducibility S] {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam)) :
    QThm S (QF.and (symHolds (𝐂𝐧𝐯ₖ ʻʻₖ lam) 𝐬𝐦ₖ lam) (𝐂𝐧𝐯ₖ ↾ₖ lam ∈ₖ (𝐂𝐧𝐯ₖ ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  qimgCorr qrelCnv q72_11 hlam
/-- ✱73·41 `⊢ . ι''α sm α . ι ↾ α ∈ (ι''α) s̄m̄ α` [✱73·26 . ✱72·18 . ✱51·12] The hint (`qimgCorr`). α has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star73_41_without_given`). -/
theorem q73_41 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (QF.and (symHolds (ιₖ ʻʻₖ α) 𝐬𝐦ₖ α) (ιₖ ↾ₖ α ∈ₖ (ιₖ ʻʻₖ α) 𝐬𝐦̄ₖ α)) := qimgCorr qrelIota q72_18 hα
/-- ✱73·42 `⊢ : α ⊂ 1 . ⊃ . α sm ῐ''α`. PM's Dem. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_42_without_given`). -/
theorem q73_42 [Reducibility S] {α : Sym V (.cls (.cls k))} (hα : QThm S (symGiven α)) :
    QThm S (imp (α ⊂ₖ 𝟏ₖ) (symHolds α 𝐬𝐦ₖ (ιₖ̆ₖ ʻʻₖ α))) :=
  have d : QThm S ((𝟏ₖ : Sym V (.cls (.cls k))) =ₖ symDomCls ιₖ) := QThm.mp q52_13 (qiffMp ((qrelDom.is qgivenIota).at
    (Kind.ext_eqR (Arg.isKind _) _)))
  qsimOf (qlimCorrDom ιₖ hα (qput (QThm.mp q72_18 (qlimBothDom ιₖ α))) (qiffMp (QThm.mp d (qextSubR α _ _))))
/-- x ↓ y ∈ (ι'x) s̄m̄ (ι'y) under H, for the relation and the classes, if H implies that predicative functions give x
    and y. -/
theorem qpairCorr [Reducibility S] {H : QF V} {x : Sym V k} (hx : QThm S (imp H (symGiven x))) {y : Sym V l}
    (hy : QThm S (imp H (symGiven y))) : QThm S (imp H (symPair x y ∈ₖ (symUnit x) 𝐬𝐦̄ₖ (symUnit y))) :=
  have hK := fun k => Arg.isKind (S := S) (V := V) k
  qcorrIn (qput (qpairOne x y)) (qsyl (qpairDom x hy) ((hK _).symm _ _)) (qsyl (qpairCdom hx y) ((hK _).symm _ _))
/-- ✱73·43 `⊢ . ι'x sm ι'y . x ↓ y ∈ (ι'x) s̄m̄ (ι'y)` [✱55·15 . ✱72·182 . ✱73·2] The hint, with ✱73·04 for ✱73·2, for
    the relation x ↓ y and the classes ι'x and ι'y (`qpairCorr`), and then for the descriptions. Each ι'x and each ι'y
    is a description of its own. x and y have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star73_43_without_given_x`, `not_qthm_star73_43_without_given_y`). -/
theorem q73_43 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (QF.and (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symHolds α 𝐬𝐦ₖ β)
      (symCouple x y fun P => symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => P ∈ₖ α 𝐬𝐦̄ₖ β)) :=
  have c := qpairCorr (S := S) (H := symGiven x) (QL.t2_08 _) (y := y) (qput hy)
  have ext : ∀ P : Sym V (.rel k l), (∀ β, Kind.Ext S (Arg.el (.cls k)) fun α => P ∈ₖ α 𝐬𝐦̄ₖ β) ∧
      ∀ α, Kind.Ext S (Arg.el (.cls l)) fun β => P ∈ₖ α 𝐬𝐦̄ₖ β := fun P =>
    ⟨fun β => Kind.ext_of_iff (fun α => qcorrAt P α β) (Kind.ext_and (Kind.ext_and (Kind.ext_const _)
        (Kind.ext_eqL (Arg.isKind _) _)) (Kind.ext_const _)),
      fun α => Kind.ext_of_iff (fun β => qcorrAt P α β)
          (Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind _) _))⟩
  qandI (QThm.mp (QThm.mp hx (qsimOf c)) (qiffMpr ((qrelIota.is hx).at2 (qrelIota.is hy) (fun _ => qextHoldsL _ _)
      fun _ => qextHoldsR _ _)))
    (QThm.mp (QThm.mp (QThm.mp hx c) (qiffMpr ((qrelIota.is hx).at2 (qrelIota.is hy) (ext _).1 (ext _).2)))
      (qiffMpr (qcouple hx hy (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => qextMem _))))
/-- `β sm ι'y . ⊃ . β ∈ 1`, for the class that ι'y is and a y that a predicative function gives: PM's line (2) of
    ✱73·44. -/
theorem qsimUnit [Reducibility S] (β : Sym V (.cls l)) {y : Sym V k} (hy : QThm S (symGiven y)) :
    QThm S (imp (symHolds β 𝐬𝐦ₖ (symUnit y)) (β ∈ₖ 𝟏ₖ)) :=
  qsyl (qiffMp (q73_04 β _)) (QThm.mp (q10_11 fun φ =>
    let R := Arg.app (V := V) (.rel l k) φ
    have h := QL.t2_08 (S := S) (R ∈ₖ β 𝐬𝐦̄ₖ symUnit y)
    have yR := qmpIff (qput (QThm.mp ((Arg.isKind k).reflX hy) (qiffMpr (qmemUnit y y))))
        (qsyl (qcorrR h) (qextMemCls y _ _))
    qmprIff (qsyl (qcomp (qoneL (qcorrOne h)) yR) (qsyl (qoneE R y) (qiffMp (qreferentsOne R y))))
      (qsyl (qeqTransUnder (qcorrImgL h) (qimgUnit R (qput hy))) (qextMem _ _ _))) (qiffMp (q10_23 _ _)))
/-- ✱73·44 at α = ι'y, for the class that ι'y is and a y that a predicative function gives. -/
theorem qsimUnitIff [Reducibility S] (β : Sym V (.cls l)) {y : Sym V k} (hy : QThm S (symGiven y)) :
    QThm S (iff (symHolds β 𝐬𝐦ₖ (symUnit y)) (β ∈ₖ 𝟏ₖ)) :=
  qiffI (qsimUnit β hy) (qoneElim (C := fun β => symHolds β 𝐬𝐦ₖ (symUnit y)) (qextHoldsL _ _) (fun φ =>
    QThm.mp ((Arg.isKind _).red_p φ) (qsimOf (qpairCorr (QL.t2_08 _) (qput hy)))) β)
/-- ✱73·44 `⊢ :. α ∈ 1 . ⊃ : β sm α . ≡ . β ∈ 1`. PM's line (1). For line (2): if R ∈ β s̄m̄ ι'y, then β is R''ι'y by
    ✱37·25, which PM uses for R̆ and ᗡ'R; R''ι'y is R⃗'y (✱53·301), and E!R'y (✱71·16) gives R⃗'y ∈ 1 (✱53·3)
    (`qsimUnit`), where PM has ✱53·31, ✱71·165 and ✱52·22. The print has "β = ι'y" for "β = ι'x" in the first line of
    the Dem. -/
theorem q73_44 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (iff (symHolds β 𝐬𝐦ₖ α) (β ∈ₖ 𝟏ₖ))) :=
  qoneElim (C := fun α => iff (symHolds β 𝐬𝐦ₖ α) (β ∈ₖ 𝟏ₖ)) (Kind.ext_iff (qextHoldsR _ _) (Kind.ext_const _))
    (fun φ => qsimUnitIff β ((Arg.isKind _).red_p φ)) α
/-- ✱73·45 `⊢ . 1 = β̂(β sm ι'x)`. PM's Dem. x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_45_without_given`). -/
theorem q73_45 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S ((𝟏ₖ : Sym V (.cls (.cls l))) =ₖ fun β => symDesc (ιₖ ʻₖ x) fun α => symHolds β 𝐬𝐦ₖ α) :=
  qsymEqMem qextOne fun _ => qiffSymm (qiffTrans ((qrelIota.is hx).at (qextHoldsR _ _)) (qsimUnitIff _ hx))
/-- ✱73·46 `⊢ . Λ sm Λ` [✱72·1 . ✱33·29 . ✱73·2] The hint, with ✱73·04 for ✱73·2. The two Λ may be of two types. -/
theorem q73_46 [Reducibility S] : QThm S (symHolds (Λₖ : Sym V (.cls k)) 𝐬𝐦ₖ (Λₖ : Sym V (.cls l))) :=
  QThm.mp (q72_1 (k := k) (l := l)) (qsimOf
      (qcorrIn (QL.t2_08 _) (qput (qsymEqSymm qnullSides.2)) (qput (qsymEqSymm qnullSides.1))))
/-- ✱73·47 `⊢ : β sm Λ . ≡ . β = Λ`. PM's Dem. -/
theorem q73_47 [Reducibility S] (β : Sym V (.cls k)) :
    QThm S (iff (symHolds β 𝐬𝐦ₖ (Λₖ : Sym V (.cls l))) (β =ₖ Λₖ)) :=
  qiffI (qsyl (qiffMp (q73_04 β _)) (QThm.mp (q10_11 fun φ => qeqTransUnder
      (qcorrImgL (QL.t2_08 (Arg.app (.rel k l) φ ∈ₖ β 𝐬𝐦̄ₖ Λₖ))) (qput (qsym37_29 _)))
      (qiffMp (q10_23 _ _)))) (qmprIff (qput q73_46) (qextHoldsL _ _ _ _))
/-- ✱73·48 `⊢ . 0 = β̂(β sm Λ)` [✱73·46 . ✱51·11 . (✱54·01)] The hint, with ✱73·47 for ✱73·46: 0 is ι'Λ, whose members
    are the β with β = Λ, and ✱73·47 takes β = Λ to β sm Λ. -/
theorem q73_48 [Reducibility S] : QThm S (symDesc (𝟎ₖ : Sym V (.cls (.cls k)) → QF V) fun ζ =>
    ζ =ₖ fun β => symHolds β 𝐬𝐦ₖ (Λₖ : Sym V (.cls l))) :=
  qzeroIs.eqL KMap.id (qsymEqMem (Kind.ext_eqL (Arg.isKind (.cls k)) Λₖ) fun _ =>
    qiffTrans (qmemUnit _ _) (qiffSymm (q73_47 _)))
/-! ## ✱73·5 to ✱73·63 -/
section EpsSim
variable (R : Sym V (.rel k l))
/-- Line (1) of ✱73·5, for any class C in the place of ᗡ'R. -/
theorem qepsSim [Reducibility S] (C : Sym V (.cls l)) : QThm S
    (iff (symEps R ↾ₖ symParts (fun β α => β ⊂ₖ α) C ⪽ₖ 𝐬𝐦ₖ)
    (symAll fun α => symAll fun β => imp (QF.and (β ⊂ₖ C) (α =ₖ R ʻʻₖ β)) (symHolds α 𝐬𝐦ₖ β))) :=
  q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (qiffTrans (qsym35_101 _ _ _ _) (qiffTrans (qandIffCongr
    ((qrelEps R).2 φ θ) (qrelCl.partAt C θ)) (QL.t4_3 _ _))) (QL.t4_84 _ _ _)
/-- Line (2) of ✱73·5: `R ∈ 1 → 1 . ⊃ : β ⊂ ᗡ'R . α = R''β . ⊃_{α,β} . α sm β`, for the class that ᗡ'R is. -/
theorem qepsSimOf [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun α => symAll fun β =>
    imp (QF.and (β ⊂ₖ symCdomCls R) (α =ₖ R ʻʻₖ β)) (symHolds α 𝐬𝐦ₖ β))) :=
  q10_11_21 fun φ => q10_11_21 fun θ => QThm.mp (qsimOf (qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (qlimBoth R _))
    (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qiffMpr (qcorrLim R (Arg.app _ φ)
      ((Arg.isKind _).red_p θ))))) (QL.t3_3 _ _ _)
/-- Line (3) of ✱73·5: R ∈ 1 → Cls under H, for an R that a predicative function gives, if H and ι'y ⊂ ᗡ'R imply
    R''ι'y sm ι'y at every value of the apparent variable y. -/
theorem qsimOneMany [Reducibility S] {H : QF V} (gR : QThm S (symGiven R)) (h : ∀ θ, QThm S (imp H
    (imp (symUnit (Arg.app l θ) ⊂ₖ symCdomCls R)
        (symHolds (R ʻʻₖ symUnit (Arg.app l θ)) 𝐬𝐦ₖ (symUnit (Arg.app l θ)))))) :
    QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  have g := (Arg.isKind (S := S) (V := V) l).red_p
  qmprIff (qmprIff (q10_11_21 fun θ => qimpImpTrans
      (qput (qiffMp (QThm.mp (g θ) (qunitSub (QL.t2_08 _) (symCdomCls R)))))
      (qimpImpTransR (h θ) (qsyl (qsimUnit _ (g θ)) (qsyl (qiffMp (QThm.mp (QThm.mp (g θ) (qimgUnit R (QL.t2_08 _)))
        (qextMem 𝟏ₖ _ _))) (qiffMpr (qreferentsOne R _))))))
    (qput ((qrelCdom.is gR).at (qextImgE R)))) (qput (q71_16 R))
/-- ✱73·5 with the class that ᗡ'R is, for an R that a predicative function gives. -/
theorem qepsSimIff [Reducibility S] {R : Sym V (.rel k l)} (gR : QThm S (symGiven R)) : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symEps R ↾ₖ symParts (fun β α => β ⊂ₖ α) (symCdomCls R) ⪽ₖ 𝐬𝐦ₖ)) :=
  let L := symAll fun α : Sym V (.cls k) => symAll fun β : Sym V (.cls l) =>
    imp (QF.and (β ⊂ₖ symCdomCls R) (α =ₖ R ʻʻₖ β)) (symHolds α 𝐬𝐦ₖ β)
  -- α = R''β, for a β of the kind
  have at1 : ∀ {β : Sym V (.cls l)}, QThm S (symGiven β) → QThm S (imp L (imp (β ⊂ₖ symCdomCls R)
      (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β))) := fun {β} gβ =>
    have e1 : ∀ θ, Kind.Ext S (Arg.el (.cls k)) fun α => imp (QF.and (Arg.app (.cls l) θ ⊂ₖ symCdomCls R)
        (α =ₖ R ʻʻₖ Arg.app (.cls l) θ)) (symHolds α 𝐬𝐦ₖ (Arg.app (.cls l) θ)) := fun _ => Kind.ext_imp (Kind.ext_and
          (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind _) _)) (qextHoldsL _ _)
    have e2 : Kind.Ext S (Arg.el (.cls l)) fun β => imp (QF.and (β ⊂ₖ symCdomCls R) (R ʻʻₖ β =ₖ R ʻʻₖ β))
        (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) := Kind.ext_imp (Kind.ext_and (qextSubL _) ((qmapImg R).extEq (qmapImg R)))
            fun β β' =>
      qimpIffTrans (qsyl (qmapImg R β β') (qextHoldsL _ _ _ _)) (qextHoldsR _ _ β β')
    qsyl (qsyl (q10_11_21 fun θ => qsyl (q10_11_27 fun _ => q10_1 _ θ) (Kind.all_at (e1 θ) (qsymGivenImg R _)))
      (Kind.all_at e2 gβ)) (qimpCongr (qcomp (QL.t2_08 _) (qput ((Arg.isKind _).reflX (qsymGivenImg R β))))
          (QL.t2_08 _))
  have three : QThm S (imp L (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsimOneMany R gR fun _ => at1 (qkfunUnit.1 _)
  -- (4) and (5): for R̆, by ✱72·51
  have five : QThm S (imp L (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsimOneMany R̆ₖ (qkfunConv.1 R) fun φ =>
    let α := symUnit (Arg.app (V := V) k φ)
    have gα : QThm S (symGiven α) := qkfunUnit.1 _
    -- β = R̆''α gives α = R''β
    have back : QThm S (imp (QF.and L (α ⊂ₖ symCdomCls R̆ₖ)) (R ʻʻₖ R̆ₖ ʻʻₖ α =ₖ α)) := qsyl
        (qcomp (qsyl (QL.t3_26 _ _) three)
      (qdomPut (qput gR) (qextSubR α) (qsyl (QL.t3_27 _ _) (qiffMpr (QThm.mp (qsym33_21 R) (qextSubR α _ _))))))
        (q72_502 R gα)
    QThm.mp (qsyl (qmpIff (qimpMpH (qput (qsym37_16 R α)) (qsyl (QL.t3_26 _ _) (at1 (qsymGivenImg R̆ₖ α))))
      (qsyl back (qextHoldsL _ _ _ _))) (qsimTurn _ _)) (QL.t3_3 _ _ _)
  qiffTrans (qiffI (qepsSimOf R) (qoneBoth three (qsyl five (qiffMpr (q71_211 gR)))))
      (qiffSymm (qepsSim R (symCdomCls R)))
end EpsSim
/-- R_∈, as a function of R, preserves identity, and each of its values is one that a predicative function gives. -/
theorem qkfunEps [Reducibility S] : KFun S (symEps : Sym V (.rel k l) → Sym V (.rel (.cls k) (.cls l))) :=
  ⟨fun R => (qkfunImg R).given, fun R R' => qrelEqUnder (qput (qkfunImg R).given) (qput (qkfunImg R').given)
      fun φ θ =>
    qimpIffTransL ((qrelEps R).2 φ θ) (qimpIffTransR (qsyl (qmapImgRel _ _ _) ((Arg.isKind _).congrR _ _ _))
      (qiffSymm ((qrelEps R').2 φ θ)))⟩
/-- A proposition about A'E(ιY)(ΦY) implies E!(ιY)(ΦY). -/
theorem qviaExistsArg [Reducibility S] {A : Sym V (.rel m l)} {E : Sym V j → Sym V l} {Φ : Sym V j → QF V}
    (G : Sym V m → QF V) : QThm S (imp (symDesc (symFnVia A E Φ) G) (symE Φ)) :=
  qsyl (qdescTake (symFnVia A E Φ) G) (QThm.mp (q10_11 fun φ => qsyl (QL.t3_26 _ _)
    (Kind.descE fun Y => symHolds (Arg.app m φ) A (E Y))) (qiffMp (q10_23 _ _)))
/-- `T_∈ ↾ Cl'γ ⪽ sm`, where T is FR and γ is DR, is extensional in R, if F and D preserve identity. -/
theorem qextEpsSim [Reducibility S] {F : Sym V (.rel k l) → Sym V (.rel m n)} (hF : KMap S F)
    {D : Sym V (.rel k l) → Sym V (.cls n)} (hD : KMap S D) : Kind.Ext S (Arg.el (.rel k l)) fun R =>
      symEps (F R) ↾ₖ symParts (fun β α => β ⊂ₖ α) (D R) ⪽ₖ 𝐬𝐦ₖ :=
  KMap.ext (F := fun R => symEps (F R) ↾ₖ symParts (fun β α => β ⊂ₖ α) (D R)) (fun R R' =>
    qeqTransUnder (qsyl (hF R R') (qsyl (qkfunEps.2 _ _) ((Double.symLimCdom (S := S)).2.1 _ _ _)))
      (qsyl (hD R R') (qsyl (qrelCl.1.2 _ _) ((Double.symLimCdom (S := S)).2.2 _ _ _)))) (qextRSubL _)
section EpsSim2
variable (R : Sym V (.rel k l))
/-- T ↾ γ ⪽ U is extensional in γ. -/
theorem qextLimSub [Reducibility S] (T U : Sym V (.rel k l)) :
    Kind.Ext S (Arg.el (.cls l)) fun γ => T ↾ₖ γ ⪽ₖ U := (qkfunLimCdom T).ext (qextRSubL U)
/-- ✱73·5 `⊢ : R ∈ 1 → 1 . ≡ . R_∈ ↾ Cl'ᗡ'R ⪽ sm`. PM's lines (1) to (3). For lines (4) and (5) α = ι'x is enough: if
    ι'x ⊂ D'R, then R''R̆''ι'x = ι'x (✱72·502, for ✱72·51), so that ι'x sm R̆''ι'x, and line (3) for R̆ follows
    (`qepsSimIff`). Nothing is asked of R, which each member implies some φ! gives. -/
theorem q73_5 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => symEps R ↾ₖ μ ⪽ₖ 𝐬𝐦ₖ)) :=
  qiffOfBoth (qmemGiven R _) (qsyl (qviaExistsArg _) (qfnGiven ᗡₖ R)) (qimpIffTrans (qgivenImp (G := fun R =>
      iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symEps R ↾ₖ symParts (fun β α => β ⊂ₖ α) (symCdomCls R) ⪽ₖ 𝐬𝐦ₖ)) (Kind.ext_iff (qextMem _)
        (qextEpsSim KMap.id qkfunCdom.2)) (fun φ => qepsSimIff ((Arg.isKind _).red_p φ)) R)
    (qimpIffSymm (qclCdomPut (QL.t2_08 _) (qextLimSub _ _))))
/-- ✱73·501 `⊢ : R ∈ 1 → 1 . ≡ . (R̆)_∈ ↾ Cl'D'R ⪽ sm`. PM's Dem. -/
theorem q73_501 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => symEps R̆ₖ ↾ₖ μ ⪽ₖ 𝐬𝐦ₖ)) :=
  qiffOfBoth (qmemGiven R _) (qsyl (qviaExistsArg _) (qfnGiven 𝐃ₖ R)) (qimpIffTrans (qgivenImp (G := fun R =>
      iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symEps R̆ₖ ↾ₖ symParts (fun β α => β ⊂ₖ α) (symDomCls R) ⪽ₖ 𝐬𝐦ₖ)) (Kind.ext_iff (qextMem _)
        (qextEpsSim qkfunConv.2 qkfunDom.2)) (fun φ => qiffTrans (q71_212 ((Arg.isKind _).red_p φ)) (qiffTrans
          (qepsSimIff (qkfunConv.1 _)) (QThm.mp (QThm.mp (qsymEqSymm (qsym33_21 (Arg.app (.rel k l) φ)))
              (qrelCl.1.2 _ _))
            (qextLimSub _ _ _ _)))) R)
    (qimpIffSymm (qclDomPut (QL.t2_08 _) (qextLimSub _ _))))
end EpsSim2
/-- A ↾ α ∈ (A''α) s̄m̄ α under H, if H implies A ↾ D ∈ 1 → 1 and α ⊂ D, for a relation A that belongs to F, and an α
    that a predicative function gives (✱35·431 . ✱71·222). -/
theorem qimgCorrIn [Reducibility S] {H : QF V} {A : Sym V (.rel k l)} {F : Sym V l → Sym V k} (hA : KRel S A F)
    {D α : Sym V (.cls l)} (hα : QThm S (symGiven α)) (one : QThm S (imp H (A ↾ₖ D ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (s : QThm S (imp H (α ⊂ₖ D))) : QThm S (imp H (A ↾ₖ α ∈ₖ (A ʻʻₖ α) 𝐬𝐦̄ₖ α)) :=
  qlimCorr A hα (qsyl (qcomp one (qsyl s (qsym35_431 A α D))) (q71_222 (A ↾ₖ D) (qgivenLimCdom A α)))
    (qput (QThm.mp (q10_11 fun θ => (hA.is ((Arg.isKind _).red_p θ)).exists1) (qsym33_431 A α)))
section Images
variable (R : Sym V (.rel k l))
/-- ✱73·51 `⊢ : R ∈ 1 → Cls . α ⊂ D'R . ⊃ . R⃖''α sm α`. PM's Dem. (`qimgCorrIn`). α has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star73_51_without_given`). -/
theorem q73_51 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S
    (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symHolds (R⃖ₖ ʻʻₖ α) 𝐬𝐦ₖ α)) :=
  qsimOf (qimgCorrIn (qrelRelata R) hα (qsyl (QL.t3_26 _ _) (qrelataOne1 R))
      (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR α))))
/-- ✱73·511 `⊢ : R ∈ Cls → 1 . α ⊂ ᗡ'R . ⊃ . R⃗''α sm α` [✱73·51 with R̆ for R . ✱71·211 . ✱33·2 . ✱32·241] The print
    has β for the first α, and is false so (`check_star73_511_as_printed`). The authors correct it in a list of errata, and
    the corrected statement stands here. The lines of ✱73·51, with ✱72·71 for ✱72·7. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_511_without_given`). -/
theorem q73_511 [Reducibility S] {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) : QThm S
    (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symHolds (R⃗ₖ ʻʻₖ α) 𝐬𝐦ₖ α)) :=
  qsimOf (qimgCorrIn (qrelReferents R) hα (qsyl (QL.t3_26 _ _) (qreferentsOne1 R))
      (qsyl (QL.t3_27 _ _) (qsubCdom R α)))
/-- ✱73·52 `⊢ : R ∈ 1 → Cls . α ⊂ Cl'D'R . ⊃ . (R̆)_∈''α sm α`. As ✱73·51, from the lines of ✱72·45; PM goes from
    ✱72·45 by ✱71·55 and ✱73·25. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_52_without_given`). -/
theorem q73_52 [Reducibility S] {α : Sym V (.cls (.cls k))} (hα : QThm S (symGiven α)) : QThm S
    (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => α ⊂ₖ μ))
      (symHolds (symEps R̆ₖ ʻʻₖ α) 𝐬𝐦ₖ α)) :=
  qsimOf (qimgCorrIn (qrelEps R̆ₖ) hα (qsyl (QL.t3_26 _ _) (qepsOne (fun _ => qsym33_13 R _) (fun _ γ => q71_37 R _ γ)
    (QL.t2_08 _))) (qmpIff (QL.t3_27 _ _) (qclDomPut (qsyl (QL.t3_26 _ _) (qmemGiven R _)) (qextSubR α))))
/-- ✱73·521 `⊢ : R ∈ Cls → 1 . β ⊂ Cl'ᗡ'R . ⊃ . R_∈''β sm β` [Proof as in ✱73·52] So it is here, with the lines of
    ✱72·451 for those of ✱72·45. β has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_521_without_given`). -/
theorem q73_521 [Reducibility S] {β : Sym V (.cls (.cls l))} (hβ : QThm S (symGiven β)) : QThm S
    (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => β ⊂ₖ μ))
      (symHolds (symEps R ʻʻₖ β) 𝐬𝐦ₖ β)) :=
  qsimOf (qimgCorrIn (qrelEps R) hβ (qsyl (QL.t3_26 _ _) (qepsOne (qcdomAt R) (fun _ γ => q71_371 R _ γ)
    (qconvMany R))) (qmpIff (QL.t3_27 _ _) (qclCdomPut (qsyl (QL.t3_26 _ _) (qmemGiven R _)) (qextSubR β))))
/-- ✱73·53 `⊢ : R ∈ 1 → Cls . α ⊂ Cl'D'R . ⊃ . R̆'''α sm α` [✱73·52 . (✱37·04)] The hint; the two are one expression
    in Lean, the definition ✱37·04 being a macro. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_53_without_given`). -/
theorem q73_53 [Reducibility S] {α : Sym V (.cls (.cls k))} (hα : QThm S (symGiven α)) : QThm S
    (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => α ⊂ₖ μ))
      (symHolds (R̆ₖ ʻʻʻₖ α) 𝐬𝐦ₖ α)) := q73_52 R hα
/-- ✱73·531 `⊢ : R ∈ Cls → 1 . β ⊂ Cl'ᗡ'R . ⊃ . R'''β sm β` [✱73·521 . (✱37·04)] The hint, as in ✱73·53. β has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star73_531_without_given`). -/
theorem q73_531 [Reducibility S] {β : Sym V (.cls (.cls l))} (hβ : QThm S (symGiven β)) : QThm S
    (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => β ⊂ₖ μ))
      (symHolds (R ʻʻʻₖ β) 𝐬𝐦ₖ β)) := q73_521 R hβ
end Images
/-- ✱73·61 `⊢ . x ↓''α sm α . (x ↓) ↾ α ∈ (x ↓''α) s̄m̄ α` [✱73·27 . ✱55·2] From ✱72·184 and ✱73·26 (`qimgCorr`). x
    and α have the premise that some φ! gives each, which PM does not print (`not_qthm_star73_61_without_given_x`,
    `not_qthm_star73_61_without_given_α`). -/
theorem q73_61 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {α : Sym V (.cls l)}
    (hα : QThm S (symGiven α)) :
    QThm S (QF.and (symHolds ((x ↓ₖ) ʻʻₖ α) 𝐬𝐦ₖ α) ((x ↓ₖ) ↾ₖ α ∈ₖ ((x ↓ₖ) ʻʻₖ α) 𝐬𝐦̄ₖ α)) :=
  qimgCorr (qrelDownL hx) (QThm.mp (q72_184 (n := l) (m := l) x x) (QL.t3_26 _ _)) hα
/-- ✱73·611 `⊢ . ↓ x''α sm α . (↓ x) ↾ α ∈ (↓ x''α) s̄m̄ α` [✱73·27 . ✱55·201] From ✱72·184 and ✱73·26 (`qimgCorr`). x
    and α have the premise that some φ! gives each, which PM does not print (`not_qthm_star73_611_without_given_x`,
    `not_qthm_star73_611_without_given_α`). -/
theorem q73_611 [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) {α : Sym V (.cls k)}
    (hα : QThm S (symGiven α)) :
    QThm S (QF.and (symHolds ((↓ₖ x) ʻʻₖ α) 𝐬𝐦ₖ α) ((↓ₖ x) ↾ₖ α ∈ₖ ((↓ₖ x) ʻʻₖ α) 𝐬𝐦̄ₖ α)) :=
  qimgCorr (qrelDownR hx) (QThm.mp (q72_184 (n := k) (m := k) x x) (QL.t3_27 _ _)) hα
/-- ✱73·62 `⊢ : λ ⊂ D'x ↓ . ⊃ . ᗡ''λ sm λ . ᗡ ↾ λ ∈ (ᗡ''λ) s̄m̄ λ` [✱73·23 . ✱72·131·8] The hint, for the relation ᗡ,
    which belongs to ŷ{(∃x) . xRy} as a function of R (`qimgCorrIn`). λ, `lam` in Lean, has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star73_62_without_given`). -/
theorem q73_62 [Reducibility S] (x : Sym V k) {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (x ↓ₖ)) fun κ => lam ⊂ₖ κ)
      (QF.and (symHolds (ᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ lam) (ᗡₖ ↾ₖ lam ∈ₖ (ᗡₖ ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) :=
  have c := qimgCorrIn qrelCdom hlam (q72_8 x lam) (qput (qsym22_42 lam))
  qcomp (qsimOf c) c
/-- ✱73·621 `⊢ : λ ⊂ D'↓ x . ⊃ . D''λ sm λ . D ↾ λ ∈ (D''λ) s̄m̄ λ` [✱73·23 . ✱72·13·81] The hint, for the relation D,
    which belongs to x̂{(∃y) . xRy} as a function of R (`qimgCorrIn`). λ, `lam` in Lean, has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star73_621_without_given`). -/
theorem q73_621 [Reducibility S] (x : Sym V l) {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ (↓ₖ x)) fun κ => lam ⊂ₖ κ)
      (QF.and (symHolds (𝐃ₖ ʻʻₖ lam) 𝐬𝐦ₖ lam) (𝐃ₖ ↾ₖ lam ∈ₖ (𝐃ₖ ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) :=
  have c := qimgCorrIn qrelDom hlam (q72_81 x lam) (qput (qsym22_42 lam))
  qcomp (qsimOf c) c
/-- ✱73·63 `⊢ : S ∈ α s̄m̄ β . T ↾ α, T ↾ β ∈ 1 → 1 . α ∪ β ⊂ ᗡ'T . ⊃ . T | S | T̆ ∈ (T''α) s̄m̄ (T''β)`. PM's Dem.;
    `T | S | T̆ = T ↾ α | S | β ↿ T̆` is had from ✱35·481 and ✱35·48, where PM has ✱35·452·453·354. S relates things
    of one type, since α and β are both contained in ᗡ'T. In Lean PM's T is `T`, and S is `U`. -/
theorem q73_63 [Reducibility S] (T : Sym V (.rel j k)) (U : Sym V (.rel k k)) (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (U ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (T ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
      (symDesc (ᗡₖ ʻₖ T) fun γ => α ∪ₖ β ⊂ₖ γ)) (T ❘ₖ U ❘ₖ T̆ₖ ∈ₖ (T ʻʻₖ α) 𝐬𝐦̄ₖ (T ʻʻₖ β))) :=
  let H := QF.and (QF.and (U ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (T ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
      (symDesc (ᗡₖ ʻₖ T) fun γ => α ∪ₖ β ⊂ₖ γ)
  have u : QThm S (imp H (U ∈ₖ α 𝐬𝐦̄ₖ β)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have s : QThm S (imp H (QF.and (α ⊂ₖ symCdomCls T) (β ⊂ₖ symCdomCls T))) :=
    qsyl (qsyl (QL.t3_27 _ _) (qsubCdom T _)) (qiffMpr (qsym22_59 α β _))
  have hK := fun k => Arg.isKind (S := S) (V := V) k
  -- the domain of S is in ᗡ'T, and its converse domain too
  have dU : QThm S (imp H (symDomCls U =ₖ α)) := qsyl (qcorrL u) ((hK _).symm _ _)
  have cU : QThm S (imp H (symCdomCls U =ₖ β)) := qsyl (qcorrR u) ((hK _).symm _ _)
  have sub := fun {γ δ : Sym V (.cls k)} (e : QThm S (imp H (γ =ₖ δ))) {ε : Sym V (.cls k)}
      (i : QThm S (imp H (δ ⊂ₖ ε))) =>
    qmprIff i (qsyl e (qextSubL ε _ _))
  have one : QThm S (imp H (T ❘ₖ U ❘ₖ T̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
    -- T | S = T ↾ α | S, and T | S | T̆ = T | S | β ↿ T̆
    have e1 : QThm S (imp H ((T ↾ₖ α) ❘ₖ U =ₖ T ❘ₖ U)) := qsyl (sub dU (qput (qsym22_42 α))) (qsym35_481 T α U)
    have e2 : QThm S (imp H ((T ❘ₖ U) ❘ₖ (β ↿ₖ T̆ₖ) =ₖ T ❘ₖ U ❘ₖ T̆ₖ)) := qsyl (qmpIff (qput (QThm.mp (qsym37_16 U _)
      (qiffMpr (QThm.mp (qsym37_32c T U) (qextSubL _ _ _))))) (qsyl cU (qextSubR _ _ _))) (qsym35_48 (T ❘ₖ U) β T̆ₖ)
    qmpIff (qsyl (qcomp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qcorrOne u))
        (q71_252 _ _))
      (qconvOne 𝟏ₖ 𝟏ₖ (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
          (q71_252 ((T ↾ₖ α) ❘ₖ U) (T ↾ₖ β)̆ₖ))
      (qsyl (qeqTransUnder (qeqTransUnder (qsyl e1 ((Double.symRProd (S := S)).2.1 _ _ _))
        (qput (QThm.mp (qsym35_52 T β) ((Double.symRProd (S := S)).2.2 _ _ _)))) e2) (qextMem _ _ _))
  qcorrIn one
    (qsyl (qeqTransUnder (qput (qsym37_32 (T ❘ₖ U) T̆ₖ))
        (qeqTransUnder (qput (qsymEqTrans (QThm.mp (qsym33_2 T) (qmapImg _ _ _))
      (qsym37_33 T U _))) (qsyl (qeqTransUnder (qsym37_27 U (sub cU (qsyl s (QL.t3_27 _ _)))) dU) (qmapImg T _ _))))
        ((hK _).symm _ _))
    (qsyl (qeqTransUnder (qput (qsym37_32c (T ❘ₖ U) T̆ₖ)) (qeqTransUnder (qput (qsymEqTrans (qimgConvTwice T _)
      (QThm.mp (qsym37_32c T U) (qmapImg T _ _)))) (qsyl (qeqTransUnder (qsym37_27 (U ̆ₖ) (sub (qeqTransUnder
        (qput (qsymEqSymm (qsym33_21 U))) dU) (qsyl s (QL.t3_26 _ _)))) (qeqTransUnder (qput (qsym33_2 U)) cU))
            (qmapImg T _ _))))
          ((hK _).symm _ _))
/-! ## ✱73·69 to ✱73·72 -/
/-- The lines of ✱73·69 and ✱73·701: R ⊍ T ∈ (α ∪ γ) s̄m̄ (β ∪ δ) under H, if H implies R ∈ α s̄m̄ β, T ∈ 1 → 1, α ∩ γ
    = Λ and β ∩ δ = Λ, and that x ∈ γ and x ∈ D'T agree, and y ∈ δ and y ∈ ᗡ'T, at every value of the apparent
    variables x and y. -/
theorem qsumCorr [Reducibility S] {H : QF V} {R T : Sym V (.rel k l)} {α γ : Sym V (.cls k)} {β δ : Sym V (.cls l)}
    (r : QThm S (imp H (R ∈ₖ α 𝐬𝐦̄ₖ β))) (t : QThm S (imp H (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (d : ∀ φ, QThm S (imp H (iff (Arg.app k φ ∈ₖ γ) (Arg.app k φ ∈ₖ symDomCls T))))
    (c : ∀ θ, QThm S (imp H (iff (Arg.app l θ ∈ₖ δ) (Arg.app l θ ∈ₖ symCdomCls T))))
    (e1 : QThm S (imp H (α ∩ₖ γ =ₖ Λₖ))) (e2 : QThm S (imp H (β ∩ₖ δ =ₖ Λₖ))) :
    QThm S (imp H (R ⊍ₖ T ∈ₖ (α ∪ₖ γ) 𝐬𝐦̄ₖ (β ∪ₖ δ))) :=
  have gR := qsyl r (qmemGiven _ _)
  have gT := qsyl t (qmemGiven _ _)
  -- membership in the two classes and in the two sides
  have meet := fun {n : Arg} {α α' γ γ' : Sym V (.cls n)} (e : QThm S (imp H (α =ₖ α')))
      (d : ∀ φ, QThm S (imp H (iff (Arg.app n φ ∈ₖ γ) (Arg.app n φ ∈ₖ γ')))) =>
    qclsEqUnder (S := S) (qput (qgivenInter α' γ')) (qput (qgivenInter α γ)) fun φ => qimpIffTransL (qsym22_33 _ _ _)
      (qimpIffTransR (Kind.qimpAndIffCongr (qimpIffSymm (qsyl e (qextMemCls _ _ _))) (qimpIffSymm (d φ)))
        (qiffSymm (qsym22_33 _ _ _)))
  have join := fun {n : Arg} {α α' γ γ' : Sym V (.cls n)} (e : QThm S (imp H (α =ₖ α')))
      (d : ∀ φ, QThm S (imp H (iff (Arg.app n φ ∈ₖ γ) (Arg.app n φ ∈ₖ γ')))) =>
    qclsEqUnder (S := S) (qput (qgivenUnion α γ)) (qput (qgivenUnion α' γ')) fun φ => qimpIffTransL (qsym22_34 _ _ _)
      (qimpIffTransR (qorUnder (qsyl e (qextMemCls _ _ _)) (d φ)) (qiffSymm (qsym22_34 _ _ _)))
  have f1 := qmprIff (qeqTransUnder (meet (qcorrL r) d) e1) (qrelDom.at2Under qrelDom gR gT
    (fun δ => qextInterEqL δ Λₖ) fun γ => qextInterEq γ Λₖ)
  have f2 := qmprIff (qeqTransUnder (meet (qcorrR r) c) e2) (qrelCdom.at2Under qrelCdom gR gT
    (fun δ => qextInterEqL δ Λₖ) fun γ => qextInterEq γ Λₖ)
  qcorrIn (qsyl (qcomp (qcomp (qcomp (qcorrOne r) t) f1) f2) (q71_242 R T))
    (qeqTransUnder (join (qcorrL r) d) (qput (qsymEqSymm (qsym33_26 R T))))
    (qeqTransUnder (join (qcorrR r) c) (qput (qsymEqSymm (qsym33_261 R T))))
/-- The members of D'(I ↾ γ) are those of γ, and so are those of ᗡ'(I ↾ γ), for the classes and values of the apparent
    variables. -/
theorem qidentSides [Reducibility S] (γ : Sym V (.cls k)) :
    (∀ φ, QThm S (iff (Arg.app k φ ∈ₖ symDomCls (𝐈ₖ ↾ₖ γ)) (Arg.app k φ ∈ₖ γ))) ∧
      ∀ θ, QThm S (iff (Arg.app k θ ∈ₖ symCdomCls (𝐈ₖ ↾ₖ γ)) (Arg.app k θ ∈ₖ γ)) :=
  have g := (Arg.isKind (S := S) (V := V) k).red_p
  ⟨fun φ => qiffTrans (qsym33_13 _ _) (qiffTrans (q10_11_281 fun _ => qiffTrans (qsym35_101 𝐈ₖ γ _ _)
      (qandCongrL _ (qiffTrans (q50_1 _ _) (qsym13_16 _ _))))
          (QThm.mp (g φ) (qsym13_195Under (qextMem γ) (QL.t2_08 _)))),
    fun θ => qiffTrans (qsym33_131 _ _) (qiffTrans (q10_11_281 fun _ => qiffTrans (qsym35_101 𝐈ₖ γ _ _)
      (qandCongrL _ (q50_1 _ _))) (QThm.mp (g θ) (qsym13_195Under (ψ := fun _ => Arg.app k θ ∈ₖ γ) (Kind.ext_const _)
        (QL.t2_08 _))))⟩
/-- ✱73·69 `⊢ : R ∈ α s̄m̄ β . α ∩ γ = Λ . β ∩ γ = Λ . ⊃ . R ⊍ I ↾ γ ∈ (α ∪ γ) s̄m̄ (β ∪ γ)`. PM's Dem. (`qsumCorr`).
    D'(I ↾ γ) and ᗡ'(I ↾ γ) are used by their members alone, which are those of γ, where PM has ✱50·5·52; so nothing
    is asked of γ. -/
theorem q73_69 [Reducibility S] (R : Sym V (.rel k k)) (α β γ : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ α 𝐬𝐦̄ₖ β) (α ∩ₖ γ =ₖ Λₖ)) (β ∩ₖ γ =ₖ Λₖ))
        (R ⊍ₖ 𝐈ₖ ↾ₖ γ ∈ₖ (α ∪ₖ γ) 𝐬𝐦̄ₖ (β ∪ₖ γ))) :=
  qsumCorr (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qput (QThm.mp q72_17 (qlimBoth 𝐈ₖ γ)))
    (fun φ => qput (qiffSymm ((qidentSides γ).1 φ))) (fun θ => qput (qiffSymm ((qidentSides γ).2 θ)))
    (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱73·7 `⊢ : α sm β . α ∩ γ = Λ . β ∩ γ = Λ . ⊃ . (α ∪ γ) sm (β ∪ γ)` [✱73·69·04] The hint. -/
theorem q73_7 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (symHolds α 𝐬𝐦ₖ β) (α ∩ₖ γ =ₖ Λₖ)) (β ∩ₖ γ =ₖ Λₖ))
        (symHolds (α ∪ₖ γ) 𝐬𝐦ₖ (β ∪ₖ γ))) :=
  qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
    (qsimOut fun _ => qsimOf (qsyl (qcomp (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (q73_69 _ α β γ)))
/-- ✱73·701 `⊢ : R ∈ α s̄m̄ β . S ∈ γ s̄m̄ δ . α ∩ γ = Λ . β ∩ δ = Λ . ⊃ . R ⊍ S ∈ (α ∪ γ) s̄m̄ (β ∪ δ)`. PM's Dem.
    (`qsumCorr`). -/
theorem q73_701 [Reducibility S] (R T : Sym V (.rel k l)) (α γ : Sym V (.cls k)) (β δ : Sym V (.cls l)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ α 𝐬𝐦̄ₖ β) (T ∈ₖ γ 𝐬𝐦̄ₖ δ)) (α ∩ₖ γ =ₖ Λₖ)) (β ∩ₖ δ =ₖ Λₖ))
      (R ⊍ₖ T ∈ₖ (α ∪ₖ γ) 𝐬𝐦̄ₖ (β ∪ₖ δ))) :=
  have rt := qsyl (QL.t3_26 (S := S) (QF.and (QF.and (R ∈ₖ α 𝐬𝐦̄ₖ β) (T ∈ₖ γ 𝐬𝐦̄ₖ δ)) (α ∩ₖ γ =ₖ Λₖ)) (β ∩ₖ δ =ₖ Λₖ))
      (QL.t3_26 _ _)
  have t := qsyl rt (QL.t3_27 _ _)
  qsumCorr (qsyl rt (QL.t3_26 _ _)) (qcorrOne t) (fun _ => qsyl (qcorrL t) (qextMemCls _ _ _))
    (fun _ => qsyl (qcorrR t) (qextMemCls _ _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱73·71 `⊢ : α sm β . γ sm δ . α ∩ γ = Λ . β ∩ δ = Λ . ⊃ . (α ∪ γ) sm (β ∪ δ)` [✱73·701·04] The hint. The print has
    "[73·701·04]", without ✱. -/
theorem q73_71 [Reducibility S] (α γ : Sym V (.cls k)) (β δ : Sym V (.cls l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symHolds α 𝐬𝐦ₖ β) (symHolds γ 𝐬𝐦ₖ δ)) (α ∩ₖ γ =ₖ Λₖ)) (β ∩ₖ δ =ₖ Λₖ))
      (symHolds (α ∪ₖ γ) 𝐬𝐦ₖ (β ∪ₖ δ))) :=
  let A := α ∩ₖ γ =ₖ Λₖ
  let B := β ∩ₖ δ =ₖ Λₖ
  qsyl (qcomp (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _))
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
    (qsimOut fun θ => qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
        (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
      (qsimOut (H := QF.and (QF.and A B) (Arg.app _ θ ∈ₖ γ 𝐬𝐦̄ₖ δ)) fun φ => qsimOf
          (qsyl (qcomp (qcomp (qcomp (QL.t3_27 _ _)
        (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))) (q73_701 (Arg.app _ φ) (Arg.app _ θ) α γ β δ))))
/-! ### ✱73·72 -/
/-- `x ∼∈ α . ⊃ . α ∩ ι'x = Λ`, for the class that ι'x is and a value of the apparent variable x (✱51·211). -/
theorem qoffUnit [Reducibility S] (α : Sym V (.cls k)) (φ : V k.ty) :
    QThm S (imp (Arg.app k φ ∼∈ₖ α) (α ∩ₖ symUnit (Arg.app k φ) =ₖ Λₖ)) :=
  qsyl (qsyl (qiffMp (q51_211 ((Arg.isKind _).red_p φ) α)) (qiffMp ((qrelIota.is ((Arg.isKind _).red_p φ)).at
    (qextInterEqL α Λₖ)))) (qiffMp (QThm.mp (qsym22_51 _ α) (Kind.ext_eqL (Arg.isKind _) Λₖ _ _)))
/-- `x ∼∈ α . ⊃ . α − ι'x = α`, for the class that ι'x is, an α that a predicative function gives and a value of the
    apparent variable x (✱51·222). -/
theorem qlessOff [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (φ : V k.ty) :
    QThm S (imp (Arg.app k φ ∼∈ₖ α) (α −ₖ symUnit (Arg.app k φ) =ₖ α)) :=
  qclsEqUnder (qput (qgivenInter _ _)) (qput hα) fun θ => qdiffAt ((Arg.isKind _).red_p φ) α θ
/-- (α − β) − γ = (α − γ) − β. -/
theorem qlessSwap [Reducibility S] (α β γ : Sym V (.cls k)) : QThm S ((α −ₖ β) −ₖ γ =ₖ (α −ₖ γ) −ₖ β) :=
  qsymEqI (qgivenInter _ _) (qgivenInter _ _) fun _ => qiffTrans (qsym22_33 _ _ _)
      (qiffTrans (qandCongrL _ (qsym22_33 _ _ _))
    (qiffTrans (QL.t4_32 _ _ _) (qiffTrans (qandCongrR _ (QL.t4_3 _ _)) (qiffTrans (qiffSymm (QL.t4_32 _ _ _))
      (qiffSymm (qiffTrans (qsym22_33 _ _ _) (qandCongrL _ (qsym22_33 _ _ _))))))))
/-- α = D − ι'x under H, if H implies α ∪ ι'x = D and x ∼∈ α, for classes α and D that predicative functions give and
    a value of the apparent variable x: ✱51·22, with ✱51·211, by ✱24·47. -/
theorem qlessOf [Reducibility S] {H : QF V} {α D : Sym V (.cls k)} (hα : QThm S (symGiven α)) {φ : V k.ty}
    (gD : QThm S (symGiven D)) (h : QThm S (imp H (α ∪ₖ symUnit (Arg.app k φ) =ₖ D)))
        (n : QThm S (imp H (Arg.app k φ ∼∈ₖ α))) :
    QThm S (imp H (α =ₖ D −ₖ symUnit (Arg.app k φ))) :=
  qsyl (qmpIff (qcomp (qsyl n (qoffUnit α φ)) h) (qsym24_47 _ (qput hα) (qput gD))) (QL.t3_27 _ _)
/-- (α − β) ∩ β = Λ, by ✱22·42·45 and ✱24·311. -/
theorem qlessApart [Reducibility S] (α β : Sym V (.cls k)) : QThm S ((α −ₖ β) ∩ₖ β =ₖ Λₖ) :=
  QThm.mp (QThm.mp (QThm.mp (qsym22_42 _) (qiffMpr (qsym22_45 (α −ₖ β) α (−ₖβ)))) (QL.t3_27 _ _))
      (qiffMp (qsym24_311 _ _))
/-- ✱73·72 for values of the apparent variables x and y, for a correlator R and values u and v of apparent variables
    with uRy and xRv, and classes α and β that predicative functions give: PM's lines (2) to (9). -/
theorem qsimLess [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)) (R : Sym V (.rel k l)) (ξ u : V k.ty) (η v : V l.ty) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ (α ∪ₖ symUnit (Arg.app k ξ)) 𝐬𝐦̄ₖ (β ∪ₖ symUnit (Arg.app l η)))
      (QF.and (Arg.app k ξ ∼∈ₖ α) (Arg.app l η ∼∈ₖ β))) (QF.and (symHolds (Arg.app k u) R (Arg.app l η))
        (symHolds (Arg.app k ξ) R (Arg.app l v)))) (symHolds α 𝐬𝐦ₖ β)) :=
  let x := Arg.app (V := V) k ξ
  let y := Arg.app (V := V) l η
  let a := Arg.app (V := V) k u
  let b := Arg.app (V := V) l v
  let M := R ∈ₖ (α ∪ₖ symUnit x) 𝐬𝐦̄ₖ (β ∪ₖ symUnit y)
  let N := QF.and (x ∼∈ₖ α) (y ∼∈ₖ β)
  let P := QF.and (symHolds a R y) (symHolds x R b)
  let K := QF.and (QF.and M N) P
  have hK := fun n => Arg.isKind (S := S) (V := V) n
  have m : QThm S (imp K M) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have nx : QThm S (imp K (x ∼∈ₖ α)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
  have ny : QThm S (imp K (y ∼∈ₖ β)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
  have ay : QThm S (imp K (symHolds a R y)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have xb : QThm S (imp K (symHolds x R b)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  have one := qcorrOne m
  have eD : QThm S (imp K (α =ₖ (symDomCls R) −ₖ symUnit x)) := qlessOf hα (qkfunDom.1 R) (qcorrL m) nx
  have eC : QThm S (imp K (β =ₖ (symCdomCls R) −ₖ symUnit y)) := qlessOf hβ (qkfunCdom.1 R) (qcorrR m) ny
  -- line (2): R''(ᗡ'R - ι'y - ι'R̆'x) = D'R - ι'x - ι'R'y
  have i1 : QThm S (imp K (R ʻʻₖ symUnit y =ₖ symUnit a)) := qeqTransUnder (qimgUnit R (qput ((hK _).red_p η)))
    (qimpMpH ay (qsyl (qoneL one) (qoneReferents R u η)))
  have i2 : QThm S (imp K (R ʻʻₖ symUnit b =ₖ symUnit x)) := qeqTransUnder (qimgUnit R (qput ((hK _).red_p v)))
    (qimpMpH xb (qsyl (qoneL one) (qoneReferents R ξ v)))
  have img : QThm S (imp K (R ʻʻₖ (β −ₖ symUnit b) =ₖ α −ₖ symUnit a)) :=
    qeqTransUnder (qsyl (qoneR one) (q71_381 R β _)) (qeqTransUnder (qeqTransUnder
      (qsyl (qeqTransUnder (qsyl eC (qmapImg R _ _)) (qeqTransUnder (qsyl (qoneR one) (q71_381 R _ _))
        (qeqTransUnder (qput (QThm.mp (qsym37_25 R) (qmapDiffL _ _ _))) (qsyl i1 (qmapDiffR _ _ _)))))
            (qmapDiffL _ _ _))
      (qsyl i2 (qmapDiffR _ _ _))) (qeqTransUnder (qput (qlessSwap _ _ _))
          (qsyl (qsyl eD ((hK _).symm _ _)) (qmapDiffL _ _ _))))
  have base : QThm S (imp K (symHolds (α −ₖ symUnit a) 𝐬𝐦ₖ (β −ₖ symUnit b))) :=
    qmpIff (qsimOf (qlimCorr R (qgivenInter _ _) (qsyl one (qlimBoth R _)) (qsyl (qcomp (qput (qsym22_43 β _))
      (qsyl (qcomp (qput (QThm.mp (qsym22_58 β (symUnit y)) (QL.t3_26 _ _))) (qcorrSubR m)) (qsym22_44 _ _ _)))
        (qsym22_44 _ _ _)))) (qsyl img (qextHoldsL _ _ _ _))
  -- the unique relata and referents
  have uL := fun ζ ζ' χ => qsyl (qoneGives (qoneL one)) (quniqAny R (Arg.app k ζ) (Arg.app k ζ') (Arg.app l χ))
  have uR := fun ζ χ χ' => qsyl (qoneGivesR (qoneR one))
      (qsyl (q10_1 _ ζ) (qsyl (q10_1 _ χ) (q10_1 (fun χ' => imp (QF.and
    (symHolds (Arg.app k ζ) R (Arg.app l χ)) (symHolds (Arg.app k ζ) R (Arg.app l χ'))) (Arg.app l χ =ₖ Arg.app l χ'))
        χ')))
  qcases (x =ₖ a)
    -- line (3): x = R'y
    (have K1 := QL.t3_26 (S := S) K (x =ₖ a)
     have e : QThm S (imp (QF.and K (x =ₖ a)) (x =ₖ a)) := QL.t3_27 _ _
     have na : QThm S (imp (QF.and K (x =ₖ a)) (a ∼∈ₖ α)) := qmpIff (qsyl K1 nx) (qsyl e (qextNeg (qextMem α) _ _))
     have xy := qmprIff (qsyl K1 ay) (qsyl e (qextHoldsL R y _ _))
     have nb : QThm S (imp (QF.and K (x =ₖ a)) (b ∼∈ₖ β)) := qmpIff (qsyl K1 ny)
       (qsyl (qimpMpH (qcomp xy (qsyl K1 xb)) (qsyl K1 (uR ξ η v))) (qextNeg (qextMem β) _ _))
     qmpIff (qmpIff (qsyl K1 base) (qsyl (qsyl na (qlessOff hα u)) (qextHoldsL _ _ _ _)))
       (qsyl (qsyl nb (qlessOff hβ v)) (qextHoldsR _ _ _ _)))
    -- lines (4) to (6): x ≠ R'y
    (have K1 := QL.t3_26 (S := S) K (.neg (x =ₖ a))
     have e : QThm S (imp (QF.and K (.neg (x =ₖ a))) (.neg (x =ₖ a))) := QL.t3_27 _ _
     have ax : QThm S (imp (QF.and K (.neg (x =ₖ a))) (a ∼∈ₖ symUnit x)) :=
       qsyl e (QThm.mp (qiffMp (qiffTrans (qmemUnit a x) (qsym13_16 _ _))) (QL.t2_16 _ _))
     have byy : QThm S (imp (QF.and K (.neg (x =ₖ a))) (b ∼∈ₖ symUnit y)) := QThm.mp (qimpMpH
       (qcomp (qmpIff (qsyl (QL.t3_26 _ _) xb) (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit b y)))
           (qextHoldsR R x _ _)))
         (qsyl (QL.t3_26 _ _) ay)) (qsyl (QL.t3_26 _ _) (uL ξ u η))) (QL.t3_37 _ _ _)
     have ia : QThm S (imp (QF.and K (.neg (x =ₖ a))) (a ∈ₖ α)) :=
       qmprIff (qsyl (qcomp (qsyl (qsyl K1 ay) (qsyl (qsym33_14 R u η) (QL.t3_26 _ _))) ax)
           (qiffMpr (qsym22_32 _ _ _)))
         (qsyl (qsyl K1 eD) (qextMemCls a _ _))
     have ib : QThm S (imp (QF.and K (.neg (x =ₖ a))) (b ∈ₖ β)) :=
       qmprIff (qsyl (qcomp (qsyl (qsyl K1 xb) (qsyl (qsym33_14 R ξ v) (QL.t3_27 _ _))) byy)
           (qiffMpr (qsym22_32 _ _ _)))
         (qsyl (qsyl K1 eC) (qextMemCls b _ _))
     qmpIff (qmpIff (qsyl (qcomp (qcomp (qcomp (qsyl K1 base) (qput (QThm.mp ((hK _).red_p u)
         (qsimOf (qpairCorr (QL.t2_08 _) (qput ((hK _).red_p v))))))) (qput (qlessApart α _)))
             (qput (qlessApart β _)))
           (q73_71 _ _ _ _))
       (qsyl (qsyl ia (qtakePut ((hK _).red_p u) α)) (qextHoldsL _ _ _ _)))
       (qsyl (qsyl ib (qtakePut ((hK _).red_p v) β)) (qextHoldsR _ _ _ _)))
/-- ✱73·72 `⊢ : α ∪ ι'x sm β ∪ ι'y . x ∼∈ α . y ∼∈ β . ⊃ . α sm β`. PM's Dem., for values x and y of the apparent
    variables, with the u and v for which uRy and xRv in the place of R'y and R̆'x; the cases are x = u and x ≠ u
    (`qsimLess`). The identities of line (8) are had as PM has them, by ✱51·211 and by ✱51·22 for the classes
    (`qlessOf`). α and β have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star73_72_without_given_α`, `not_qthm_star73_72_without_given_β`). -/
theorem q73_72 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)) (x : Sym V k) (y : Sym V l) : QThm S (imp (QF.and (QF.and
      (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => symHolds (α ∪ₖ γ) 𝐬𝐦ₖ (β ∪ₖ δ)) (x ∼∈ₖ α)) (y ∼∈ₖ β))
        (symHolds α 𝐬𝐦ₖ β)) :=
  have hK := fun n => Arg.isKind (S := S) (V := V) n
  -- for the values x and y
  have at2 : ∀ ξ η, QThm S (imp (QF.and (QF.and
      (symHolds (α ∪ₖ symUnit (Arg.app k ξ)) 𝐬𝐦ₖ (β ∪ₖ symUnit (Arg.app l η)))
      (Arg.app k ξ ∼∈ₖ α)) (Arg.app l η ∼∈ₖ β)) (symHolds α 𝐬𝐦ₖ β)) := fun ξ η =>
    qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (qsimOut fun φ =>
        let R := Arg.app (V := V) (.rel k l) φ
        have m := QL.t3_27 (S := S) (QF.and (Arg.app k ξ ∼∈ₖ α) (Arg.app l η ∼∈ₖ β))
          (R ∈ₖ (α ∪ₖ symUnit (Arg.app k ξ)) 𝐬𝐦̄ₖ (β ∪ₖ symUnit (Arg.app l η)))
        have inU : ∀ {n : Arg} (γ : Sym V (.cls n)) (ζ : V n.ty), QThm S
            (Arg.app n ζ ∈ₖ γ ∪ₖ symUnit (Arg.app n ζ)) := fun γ ζ =>
          QThm.mp ((hK _).reflX ((hK _).red_p ζ)) (qsyl (qiffMpr (qmemUnit _ _))
              (qsyl (qorIn _ _) (qiffMpr (qsym22_34 γ _ _))))
        have xD := qsyl (qimpMpH (qput (inU α ξ)) (qsyl (qcorrSubL m) (q10_1 _ ξ))) (qiffMp (qsym33_13 R _))
        have yC := qsyl (qimpMpH (qput (inU β η)) (qsyl (qcorrSubR m) (q10_1 _ η))) (qiffMp (qsym33_131 R _))
        qsyl (qcomp (qcomp (QL.t2_08 _) yC) xD) (qexR fun v => qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
          (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qexR fun u => qsyl (qcomp (qcomp (qcomp
            (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
                (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
              (QL.t2_08 _)) (QL.t2_08 _)) (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _)
                (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))) (qsimLess hα hβ R ξ u η v)))))
  have ext := fun β : Sym V (.cls l) => fun δ : Sym V (.cls l) => (qmapUnionR (S := S) α).ext
      (qextHoldsL 𝐬𝐦ₖ (β ∪ₖ δ))
  have ext' := fun γ : Sym V (.cls k) => (qmapUnionR (S := S) β).ext (qextHoldsR 𝐬𝐦ₖ (α ∪ₖ γ))
  qgivenUnder (H := fun x => QF.and (QF.and (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ =>
      symHolds (α ∪ₖ γ) 𝐬𝐦ₖ (β ∪ₖ δ)) (x ∼∈ₖ α)) (y ∼∈ₖ β)) (G := fun _ => symHolds α 𝐬𝐦ₖ β)
    (fun x => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qiotaGiven x _)))
    (Kind.ext_and (Kind.ext_and (qextValue ιₖ _) (qextNeg (qextMem α))) (Kind.ext_const _)) (Kind.ext_const _)
    (fun ξ => qgivenUnder (H := fun y => QF.and
        (QF.and (symDesc (ιₖ ʻₖ Arg.app k ξ) fun γ => symDesc (ιₖ ʻₖ y) fun δ =>
        symHolds (α ∪ₖ γ) 𝐬𝐦ₖ (β ∪ₖ δ)) (Arg.app k ξ ∼∈ₖ α)) (y ∼∈ₖ β)) (G := fun _ => symHolds α 𝐬𝐦ₖ β)
      (fun y => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => qiotaGiven y _)))
      (Kind.ext_and (Kind.ext_and (Kind.ext_desc _ fun _ => qextValue ιₖ _) (Kind.ext_const _)) (qextNeg (qextMem β)))
      (Kind.ext_const _) (fun η => qsyl (qandMono
          (qandMono (qiffMp ((qrelIota.is ((hK _).red_p ξ)).at2 (qrelIota.is ((hK _).red_p η))
        (ext β) ext')) (QL.t2_08 _)) (QL.t2_08 _)) (at2 ξ η)) y) x
/-! ## ✱73·8 to ✱73·88: the Schröder-Bernstein theorem -/
/-- R''α ⊂ R''β under H, from α ⊂ β under H (✱37·2). -/
theorem qimgMono [Reducibility S] {H : QF V} (R : Sym V (.rel k l)) {α β : Sym V (.cls l)}
    (h : QThm S (imp H (α ⊂ₖ β))) : QThm S (imp H (R ʻʻₖ α ⊂ₖ R ʻʻₖ β)) := qsyl h (qsym37_2 R α β)
/-- α ⊂ γ under H, from α ⊂ β and β ⊂ γ under H (✱22·44). -/
theorem qsubTrans {H : QF V} {α β γ : Sym V (.cls k)} (h1 : QThm S (imp H (α ⊂ₖ β)))
    (h2 : QThm S (imp H (β ⊂ₖ γ))) : QThm S (imp H (α ⊂ₖ γ)) := qsyl (qcomp h1 h2) (qsym22_44 α β γ)
/-- α ⊂ β − γ under H, from α ⊂ β and α ⊂ −γ under H (✱22·45). -/
theorem qsubLess [Reducibility S] {H : QF V} {α β γ : Sym V (.cls k)} (h1 : QThm S (imp H (α ⊂ₖ β)))
    (h2 : QThm S (imp H (α ⊂ₖ −ₖγ))) : QThm S (imp H (α ⊂ₖ β −ₖ γ)) := qsyl (qcomp h1 h2)
        (qiffMp (qsym22_45 α β (−ₖγ)))
/-- `ᗡ'R ⊂ −(β − ᗡ'R)`, for the class that ᗡ'R is: the last two steps of line (1) of ✱73·811 in one, by ✱22·51 and
    ✱24·311. -/
theorem qcdomOffRest [Reducibility S] (R : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (symCdomCls R ⊂ₖ −ₖ(β −ₖ symCdomCls R)) :=
  QThm.mp (qsymEqTrans (qsym22_51 _ _) (qlessApart β (symCdomCls R))) (qiffMpr (qsym24_311 _ _))
/-- α − β ⊂ −β. -/
theorem qlessOut [Reducibility S] (α β : Sym V (.cls k)) : QThm S (α −ₖ β ⊂ₖ −ₖβ) :=
  QThm.mp (qlessApart α β) (qiffMpr (qsym24_311 _ _))
/-- `x ∼∈ α . ≡ . α ⊂ −ι'x`, for the class that ι'x is, if a predicative function gives x (✱51·36). -/
theorem qoffIff [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (imp (symGiven x) (iff (x ∼∈ₖ α) (α ⊂ₖ −ₖ(symUnit x)))) :=
  qgivenImp (G := fun x => iff (x ∼∈ₖ α) (α ⊂ₖ −ₖ(symUnit x))) (Kind.ext_iff (qextNeg (qextMem α))
      ((qmapCompl.comp qkfunUnit.2).ext (qextSubR α)))
    (fun φ => qiffTrans (q51_36 ((Arg.isKind _).red_p φ) α)
        ((qrelIota.is ((Arg.isKind _).red_p φ)).at (qmapCompl.ext (qextSubR α)))) x
/-- `x ∼∈ α ∪ β . ⊃ . x ∼∈ α` and `x ∼∈ α ∪ β . ⊃ . x ∼∈ β`, from ✱22·34 by transposition. -/
theorem qnotUnion [Reducibility S] (α β : Sym V (.cls k)) (x : Sym V k) :
    QThm S (imp (x ∼∈ₖ α ∪ₖ β) (x ∼∈ₖ α)) ∧ QThm S (imp (x ∼∈ₖ α ∪ₖ β) (x ∼∈ₖ β)) :=
  ⟨QThm.mp (qsyl (QL.t2_2 _ _) (qiffMpr (qsym22_34 α β x))) (QL.t2_16 _ _),
    QThm.mp (qsyl (qorIn _ _) (qiffMpr (qsym22_34 α β x))) (QL.t2_16 _ _)⟩
namespace QF
/-- The class α̂(α ⊂ D'R . β − ᗡ'R ⊂ α . R̆''α ⊂ α) of ✱73·8. -/
@[reducible] def symChains (R : Sym V (.rel k k)) (β : Sym V (.cls k)) : Sym V (.cls (.cls k)) := fun α =>
  and (and (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (symDesc (ᗡₖ ʻₖ R) fun γ => β −ₖ γ ⊂ₖ α)) (R̆ₖ ʻʻₖ α ⊂ₖ α)
/-- "Hp ✱73·8", which "means 'the hypothesis of ✱73·8'" (p. 487). -/
@[reducible] def symHpChains (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))) : QF V :=
  and (and (symDesc (ᗡₖ ʻₖ R) fun γ => γ ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (κ =ₖ symChains R β)
end QF
/-- R̆''α ⊂ α is extensional in α, -/
theorem qextTurnedIn [Reducibility S] (R : Sym V (.rel k k)) :
    Kind.Ext S (Arg.el (.cls k)) fun α => R̆ₖ ʻʻₖ α ⊂ₖ α := fun α α' =>
  qimpIffTrans (qsyl (qmapImg R̆ₖ α α') (qextSubL _ _ _)) (qextSubR _ α α')
/-- and so is the function that determines the class of ✱73·8. -/
theorem qextChains [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    Kind.Ext S (Arg.el (.cls k)) (symChains R β) :=
  Kind.ext_and (Kind.ext_and (Kind.ext_desc _ fun _ => qextSubL _) (Kind.ext_desc _ fun _ => qextSubR _))
    (qextTurnedIn R)
section Chain
variable {H : QF V} {R : Sym V (.rel k k)} {β : Sym V (.cls k)} {κ : Sym V (.cls (.cls k))}
  (h : QThm S (imp H (symHpChains R β κ)))
include h
/-- The hypothesis of ✱73·8 under H gives, under H: that a predicative function gives R; -/
theorem qchainR [Reducibility S] : QThm S (imp H (symGiven R)) :=
  qsyl h (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qcdomGiven R _)))
/-- ᗡ'R ⊂ β under H, if H implies the hypothesis of ✱73·8, for the class that ᗡ'R is; -/
theorem qchainBase [Reducibility S] : QThm S (imp H (symCdomCls R ⊂ₖ β)) :=
  qsyl h (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qrelCdom.imp R (qextSubL β))))
/-- β ⊂ D'R under H, if H implies the hypothesis of ✱73·8, for the class that D'R is; -/
theorem qchainTop [Reducibility S] : QThm S (imp H (β ⊂ₖ symDomCls R)) :=
  qsyl h (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR β))))
/-- `α ∈ κ . ≡ . α ⊂ D'R . β − ᗡ'R ⊂ α . R̆''α ⊂ α` under H, if H implies the hypothesis of ✱73·8, for the classes
    that D'R and ᗡ'R are and an α that a predicative function gives; -/
theorem qchainMem [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (imp H (iff (α ∈ₖ κ)
    (QF.and (QF.and (α ⊂ₖ symDomCls R) (β −ₖ symCdomCls R ⊂ₖ α)) (R̆ₖ ʻʻₖ α ⊂ₖ α)))) :=
  qimpIffTrans (qsyl (qsyl h (QL.t3_27 _ _)) (qextMemCls α _ _)) (qimpIffTransL (qsym20_3 (qextChains R β) hα)
    (Kind.qimpAndIffCongr (Kind.qimpAndIffCongr (qrelDom.atUnder (qchainR h) (qextSubR α))
      (qrelCdom.atUnder (qchainR h) ((qmapDiffR β).ext (qextSubL α)))) (qput (QL.t4_2 _))))
/-- D'R ∈ κ under H, if H implies the hypothesis of ✱73·8, for the class that D'R is (✱73·8); -/
theorem qchainDom [Reducibility S] : QThm S (imp H (symDomCls R ∈ₖ κ)) :=
  qmprIff (qcomp (qcomp (qput (qsym22_42 _)) (qsubTrans (qput (qsym22_43 β _)) (qchainTop h)))
    (qsubTrans (qput (qsym37_16 R _)) (qsubTrans (qchainBase h) (qchainTop h)))) (qchainMem h (qkfunDom.1 R))
/-- p'κ ⊂ D'R under H, if H implies the hypothesis of ✱73·8, for the class that D'R is (✱73·8); -/
theorem qchainIn [Reducibility S] : QThm S (imp H (pʻκ ⊂ₖ symDomCls R)) := qsyl (qchainDom h) (q40_12 κ _)
/-- `α ∈ κ . ⊃_α . Gα` under H, if H implies the hypothesis of ✱73·8, and `α ⊂ D'R . β − ᗡ'R ⊂ α . R̆''α ⊂ α` implies
    Gα at every value of the apparent variable α; -/
theorem qchainEach [Reducibility S] {G : Sym V (.cls k) → QF V} (hG : ∀ φ, QThm S (imp (QF.and (QF.and
    (Arg.app (.cls k) φ ⊂ₖ symDomCls R) (β −ₖ symCdomCls R ⊂ₖ Arg.app (.cls k) φ))
      (R̆ₖ ʻʻₖ Arg.app (.cls k) φ ⊂ₖ Arg.app (.cls k) φ)) (G (Arg.app _ φ)))) :
    QThm S (imp H (symAll fun α => imp (α ∈ₖ κ) (G α))) :=
  q10_11_21 fun φ => qsyl (qsyl (qchainMem h ((Arg.isKind _).red_p φ)) (QL.t3_26 _ _))
      (QThm.mp (hG φ) (QL.t2_05 _ _ _))
/-- β − ᗡ'R ⊂ p'κ under H, if H implies the hypothesis of ✱73·8, for the class that ᗡ'R is (✱73·801); -/
theorem qchainAbove [Reducibility S] : QThm S (imp H (β −ₖ symCdomCls R ⊂ₖ pʻκ)) :=
  qsyl (qchainEach h fun _ => qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qiffMpr (q40_15 κ _))
/-- R̆''p'κ ⊂ p'κ under H, if H implies the hypothesis of ✱73·8 (✱73·802); -/
theorem qchainTurn [Reducibility S] : QThm S (imp H (R̆ₖ ʻʻₖ pʻκ ⊂ₖ pʻκ)) :=
  qsyl (qchainEach h fun _ => QL.t3_27 _ _) (q40_81 R κ)
/-- p'κ ∈ κ under H, if H implies the hypothesis of ✱73·8 (✱73·81); -/
theorem qchainLeast [Reducibility S] : QThm S (imp H (pʻκ ∈ₖ κ)) :=
  qmprIff (qcomp (qcomp (qchainIn h) (qchainAbove h)) (qchainTurn h)) (qchainMem h (qgivenProduct κ))
/-- R̆''p'κ ⊂ p'κ − (β − ᗡ'R) under H, if H implies the hypothesis of ✱73·8, for the class that ᗡ'R is (✱73·811); -/
theorem qchainApart [Reducibility S] : QThm S (imp H (R̆ₖ ʻʻₖ pʻκ ⊂ₖ (pʻκ) −ₖ (β −ₖ symCdomCls R))) :=
  qsubLess (qchainTurn h) (qput (QThm.mp (qandI (qsym37_16 R (pʻκ)) (qcdomOffRest R β)) (qsym22_44 _ _ _)))
/-- R̆''(p'κ − ι'x) ⊂ p'κ − ι'x under H, if H implies the hypothesis of ✱73·8, x ∼∈ (β − ᗡ'R) ∪ R̆''p'κ and that a
    predicative function gives x, for the classes that ᗡ'R and ι'x are (✱73·812); -/
theorem qchainSmaller [Reducibility S] {x : Sym V k} (hx : QThm S (imp H (symGiven x)))
    (n : QThm S (imp H (x ∼∈ₖ (β −ₖ symCdomCls R) ∪ₖ R̆ₖ ʻʻₖ pʻκ))) :
    QThm S (imp H (R̆ₖ ʻʻₖ ((pʻκ) −ₖ symUnit x) ⊂ₖ (pʻκ) −ₖ symUnit x)) :=
  qsubTrans (qimgMono R̆ₖ (qput (qsym22_43 (pʻκ) _))) (qsubLess (qchainTurn h) (qmpIff (qsyl n (qnotUnion _ _ x).2)
    (qsyl hx (qoffIff x _))))
/-- p'κ − ι'x = p'κ and x ∼∈ p'κ under H, if H implies the hypothesis of ✱73·8, x ∼∈ (β − ᗡ'R) ∪ R̆''p'κ and that a
    predicative function gives x, for the classes that ᗡ'R and ι'x are (✱73·82). -/
theorem qchainNone [Reducibility S] {x : Sym V k} (hx : QThm S (imp H (symGiven x)))
    (n : QThm S (imp H (x ∼∈ₖ (β −ₖ symCdomCls R) ∪ₖ R̆ₖ ʻʻₖ pʻκ))) :
    QThm S (imp H (QF.and ((pʻκ) −ₖ symUnit x =ₖ pʻκ) (x ∼∈ₖ pʻκ))) :=
  have up : QThm S (imp H (pʻκ ⊂ₖ (pʻκ) −ₖ symUnit x)) := qsyl (qmprIff (qcomp (qcomp
      (qsubTrans (qput (qsym22_43 (pʻκ) _)) (qchainIn h))
          (qsubLess (qchainAbove h) (qmpIff (qsyl n (qnotUnion _ _ x).1)
        (qsyl hx (qoffIff x _))))) (qchainSmaller h hx n)) (qchainMem h (qgivenInter _ _))) (q40_12 κ _)
  qcomp (qmpIff (qcomp (qput (qsym22_43 (pʻκ) _)) up) (qsym22_41 (qput (qgivenInter _ _)) (qput (qgivenProduct κ))))
    (qmprIff (qsubTrans up (qput (qlessOut (pʻκ) (symUnit x)))) (qsyl hx (qoffIff x _)))
end Chain
section ChainEnd
variable {H : QF V} {R : Sym V (.rel k k)} {β : Sym V (.cls k)} {κ : Sym V (.cls (.cls k))}
/-- ✱73·821 under H, for the class that ᗡ'R is, if H implies the hypothesis of ✱73·8, for any x. -/
theorem qchainBack [Reducibility S] (h : QThm S (imp H (symHpChains R β κ))) (x : Sym V k) :
    QThm S (imp (QF.and H (x ∈ₖ (pʻκ) −ₖ (β −ₖ symCdomCls R))) (x ∈ₖ R̆ₖ ʻʻₖ pʻκ)) :=
  let U := (β −ₖ symCdomCls R) ∪ₖ R̆ₖ ʻʻₖ pʻκ
  let K := QF.and H (symGiven x)
  -- by transposition of ✱73·82
  have t : QThm S (imp K (imp (x ∈ₖ pʻκ) (x ∈ₖ U))) := qsyl (QThm.mp (qsyl (qchainNone (H := QF.and K (x ∼∈ₖ U))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) h)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)) (QL.t3_27 _ _))
      (QL.t3_3 _ _ _)) (QL.t2_17 _ _)
  have m := qsyl (QL.t3_27 (S := S) H (x ∈ₖ (pʻκ) −ₖ (β −ₖ symCdomCls R)))
      (qiffMp (qsym22_32 (pʻκ) (β −ₖ symCdomCls R) x))
  qimpMpH (qsyl m (QL.t3_27 _ _)) (qsyl (qsyl (qimpMpH (qsyl m (QL.t3_26 _ _)) (qsyl (qcomp (QL.t3_26 _ _)
    (qsyl (QL.t3_27 _ _) (qmemGiven x _))) t)) (qiffMp (qsym22_34 _ _ x))) (QL.t2_53 _ _))
end ChainEnd
section Chains
variable (R : Sym V (.rel k k)) (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k)))
/-- ✱73·8 `⊢ : ᗡ'R ⊂ β . β ⊂ D'R . κ = α̂(α ⊂ D'R . β − ᗡ'R ⊂ α . R̆''α ⊂ α) . ⊃ . D'R ∈ κ . p'κ ⊂ D'R`. PM's Dem.,
    with ✱37·16 for ✱37·25 in line (2). The proof of ✱73·88 from here on is Zermelo's, as PM says (p. 487, with a
    reference to Math. Annalen, vol. LXV). -/
theorem q73_8 [Reducibility S] : QThm S (imp (symHpChains R β κ)
    (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ∈ₖ κ) (symDesc (𝐃ₖ ʻₖ R) fun γ => pʻκ ⊂ₖ γ))) :=
  have h := QL.t2_08 (S := S) (symHpChains R β κ)
  qcomp (qmprIff (qchainDom h) (qrelDom.atUnder (qchainR h) (qextMem κ)))
    (qmprIff (qchainIn h) (qrelDom.atUnder (qchainR h) (qextSubR (pʻκ))))
/-- ✱73·801 `⊢ : Hp ✱73·8 . ⊃ . β − ᗡ'R ⊂ p'κ`. PM's Dem., its last step being ✱40·15. -/
theorem q73_801 [Reducibility S] : QThm S (imp (symHpChains R β κ) (symDesc (ᗡₖ ʻₖ R) fun γ => β −ₖ γ ⊂ₖ pʻκ)) :=
  have h := QL.t2_08 (S := S) (symHpChains R β κ)
  qmprIff (qchainAbove h) (qrelCdom.atUnder (qchainR h) ((qmapDiffR β).ext (qextSubL (pʻκ))))
/-- ✱73·802 `⊢ : Hp ✱73·8 . ⊃ . R̆''p'κ ⊂ p'κ`. PM's Dem. -/
theorem q73_802 [Reducibility S] : QThm S (imp (symHpChains R β κ) (R̆ₖ ʻʻₖ pʻκ ⊂ₖ pʻκ)) := qchainTurn (QL.t2_08 _)
/-- ✱73·81 `⊢ : Hp ✱73·8 . ⊃ . p'κ ∈ κ`. PM's Dem. -/
theorem q73_81 [Reducibility S] : QThm S (imp (symHpChains R β κ) (pʻκ ∈ₖ κ)) := qchainLeast (QL.t2_08 _)
/-- ✱73·811 `⊢ : Hp ✱73·8 . ⊃ . R̆''p'κ ⊂ p'κ − (β − ᗡ'R)`. PM's Dem., with ✱22·42·45·51 and ✱24·311 for ✱22·8·81·43
    in line (1). -/
theorem q73_811 [Reducibility S] : QThm S (imp (symHpChains R β κ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => R̆ₖ ʻʻₖ pʻκ ⊂ₖ (pʻκ) −ₖ (β −ₖ γ))) :=
  have h := QL.t2_08 (S := S) (symHpChains R β κ)
  qmprIff (qchainApart h) (qrelCdom.atUnder (qchainR h) (((qmapDiffR (pʻκ)).comp (qmapDiffR β)).ext (qextSubR _)))
/-- x ∼∈ (β − ᗡ'R) ∪ R̆''p'κ with the class that ᗡ'R is, from the hypothesis of ✱73·812. -/
theorem qchainOut [Reducibility S] (x : Sym V k) : QThm S (imp (QF.and (symHpChains R β κ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => x ∼∈ₖ (β −ₖ γ) ∪ₖ R̆ₖ ʻʻₖ pʻκ)) (x ∼∈ₖ (β −ₖ symCdomCls R) ∪ₖ R̆ₖ ʻʻₖ pʻκ)) :=
  qsyl (QL.t3_27 _ _) (qrelCdom.imp R (((qmapUnionL (R̆ₖ ʻʻₖ pʻκ)).comp (qmapDiffR β)).ext
    (Kind.ext_of_iff (fun _ => QL.t4_2 _) (qextNeg (qextMemCls x)))))
/-- ✱73·812 `⊢ : Hp ✱73·8 . x ∼∈ (β − ᗡ'R) ∪ R̆''p'κ . ⊃ . R̆''(p'κ − ι'x) ⊂ p'κ − ι'x`. PM's Dem., with ✱22·34 and
    transposition for ✱22·87 (`qnotUnion`). x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_812_without_given`). -/
theorem q73_812 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) : QThm S (imp (QF.and (symHpChains R β κ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => x ∼∈ₖ (β −ₖ γ) ∪ₖ R̆ₖ ʻʻₖ pʻκ))
      (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ x) fun δ => R̆ₖ ʻʻₖ ((pʻκ) −ₖ γ) ⊂ₖ (pʻκ) −ₖ δ)) :=
  qsyl (qchainSmaller (QL.t3_26 _ _) (qput hx) (qchainOut R β κ x)) (qiffMpr ((qrelIota.is hx).at2 (qrelIota.is hx)
    (fun _ => ((qmapImg R̆ₖ).comp (qmapDiffR (pʻκ))).ext (qextSubL _)) fun _ => (qmapDiffR (pʻκ)).ext (qextSubR _)))
/-- ✱73·82 `⊢ : Hp ✱73·812 . ⊃ . p'κ − ι'x = p'κ . x ∼∈ p'κ`. PM's Dem., with ✱22·34 and transposition for ✱22·87
    (`qnotUnion`). x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_82_without_given`). -/
theorem q73_82 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) : QThm S (imp (QF.and (symHpChains R β κ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => x ∼∈ₖ (β −ₖ γ) ∪ₖ R̆ₖ ʻʻₖ pʻκ))
      (QF.and (symDesc (ιₖ ʻₖ x) fun γ => (pʻκ) −ₖ γ =ₖ pʻκ) (x ∼∈ₖ pʻκ))) :=
  qsyl (qchainNone (QL.t3_26 _ _) (qput hx) (qchainOut R β κ x)) (qandMono (qiffMpr ((qrelIota.is hx).at
    ((qmapDiffR (pʻκ)).ext (Kind.ext_eqL (Arg.isKind _) _)))) (QL.t2_08 _))
/-- ✱73·821 `⊢ : Hp ✱73·8 . x ∈ p'κ − (β − ᗡ'R) . ⊃ . x ∈ R̆''p'κ`. PM's Dem., with ✱22·34 and ✱2·53 for ✱5·6. The
    hypothesis x ∈ p'κ implies that some φ! gives x, which ✱73·82 asks. -/
theorem q73_821 [Reducibility S] (x : Sym V k) : QThm S (imp (QF.and (symHpChains R β κ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => x ∈ₖ (pʻκ) −ₖ (β −ₖ γ))) (x ∈ₖ R̆ₖ ʻʻₖ pʻκ)) :=
  qsyl (qandR (qrelCdom.imp R (((qmapDiffR (pʻκ)).comp (qmapDiffR β)).ext (qextMemCls x))))
    (qchainBack (QL.t2_08 _) x)
end Chains
section ChainSplit
variable {H : QF V} {R : Sym V (.rel k k)} {β : Sym V (.cls k)} {κ : Sym V (.cls (.cls k))}
  (h : QThm S (imp H (symHpChains R β κ)))
include h
/-- p'κ − (β − ᗡ'R) = R̆''p'κ under H, if H implies the hypothesis of ✱73·8, for the class that ᗡ'R is, and -/
theorem qchainRest [Reducibility S] : QThm S (imp H ((pʻκ) −ₖ (β −ₖ symCdomCls R) =ₖ R̆ₖ ʻʻₖ pʻκ)) :=
  qmpIff (qcomp (q10_11_21 fun _ => QThm.mp (qchainBack h _) (QL.t3_3 _ _ _)) (qchainApart h))
    (qsym22_41 (qput (qgivenInter _ _)) (qput (qsymGivenImg _ _)))
/-- p'κ = (β − ᗡ'R) ∪ R̆''p'κ under H, if H implies the hypothesis of ✱73·8, for the class that ᗡ'R is (✱73·83). -/
theorem qchainWhole [Reducibility S] : QThm S (imp H (pʻκ =ₖ (β −ₖ symCdomCls R) ∪ₖ R̆ₖ ʻʻₖ pʻκ)) :=
  qeqTransUnder (qsym24_411 (qput (qgivenProduct κ)) (qchainAbove h)) (qsyl (qchainRest h) (qmapUnionR _ _ _))
/-- β = p'κ ∪ (ᗡ'R − R̆''p'κ) under H, if H implies the hypothesis of ✱73·8, for the class that ᗡ'R is and a β that a
    predicative function gives (✱73·84). -/
theorem qchainCover [Reducibility S] (hβ : QThm S (symGiven β)) :
    QThm S (imp H (β =ₖ pʻκ ∪ₖ ((symCdomCls R) −ₖ R̆ₖ ʻʻₖ pʻκ))) :=
  let P := pʻκ
  let I := R̆ₖ ʻʻₖ P
  let C := symCdomCls R
  have c : QThm S (C =ₖ I ∪ₖ (C −ₖ I)) := QThm.mp (qsym37_16 R P) (qsym24_411 (qput (qkfunCdom.1 R)) (QL.t2_08 _))
  qeqTransUnder (qeqTransUnder (qsym24_411 (qput hβ) (qchainBase h)) (qput (qsymEqTrans (qsym22_57 C (β −ₖ C))
    (qsymEqTrans (QThm.mp c (qmapUnionR (β −ₖ C) _ _)) (qsymEqSymm (qsym22_7 (β −ₖ C) I (C −ₖ I)))))))
      (qsyl (qsyl (qchainWhole h) ((Arg.isKind _).symm _ _)) (qmapUnionL _ _ _))
/-- β sm ᗡ'R and β sm D'R under H, if H implies the hypothesis of ✱73·8 and R ∈ 1 → 1, for the classes that ᗡ'R and
    D'R are and a β that a predicative function gives (✱73·841). -/
theorem qchainSim [Reducibility S] (hβ : QThm S (symGiven β)) (one : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) :
    QThm S (imp H (QF.and (symHolds β 𝐬𝐦ₖ (symCdomCls R)) (symHolds β 𝐬𝐦ₖ (symDomCls R)))) :=
  let P := pʻκ
  let I := R̆ₖ ʻʻₖ P
  let C := symCdomCls R
  have s1 : QThm S (imp H (symHolds P 𝐬𝐦ₖ I)) := qsimOf
      (qlimCorrDom R (qgivenProduct κ) (qsyl one (qlimBothDom R _)) (qchainIn h))
  have d2 : QThm S (I ∩ₖ (C −ₖ I) =ₖ Λₖ) := qsymEqTrans (qsym22_51 _ _) (qlessApart C I)
  have d1 : QThm S (imp H (P ∩ₖ (C −ₖ I) =ₖ Λₖ)) := qsyl (qmprIff (qput (QThm.mp (qandI
      (QThm.mp (QThm.mp (qandI (qsym22_43 C (−ₖI)) (qcdomOffRest R β)) (qsym22_44 _ _ _)) (qiffMpr (qsym22_811 _ _)))
      (QThm.mp d2 (qiffMpr (qsym24_311 _ _)))) (qiffMp (qsym22_59 _ _ _)))) (qsyl (qchainWhole h) (qextSubL _ _ _)))
    (qiffMp (qsym24_311 _ _))
  have s2 : QThm S (imp H (symHolds β 𝐬𝐦ₖ C)) := qmpIff
      (qmprIff (qsyl (qcomp (qcomp s1 d1) (qput d2)) (q73_7 P I (C −ₖ I)))
    (qsyl (qchainCover h hβ) (qextHoldsL _ _ _ _))) (qput (QThm.mp (qsymEqSymm (QThm.mp (qsym37_16 R P)
      (qsym24_411 (qput (qkfunCdom.1 R)) (QL.t2_08 _)))) (qextHoldsR _ _ _ _)))
  qcomp s2 (qsyl (qcomp s2 (qsimOf (qsyl one (qsidesTurn R)))) (q73_32 _ _ _))
end ChainSplit
section ChainsEnd
variable (R : Sym V (.rel k k)) {β : Sym V (.cls k)}
/-- ✱73·83 `⊢ : Hp ✱73·8 . ⊃ . p'κ − (β − ᗡ'R) = R̆''p'κ . p'κ = (β − ᗡ'R) ∪ R̆''p'κ`. PM's Dem., with ✱24·411 for
    ✱24·47 in line (3). -/
theorem q73_83 [Reducibility S] (β : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))) : QThm S (imp (symHpChains R β κ)
    (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => (pʻκ) −ₖ (β −ₖ γ) =ₖ R̆ₖ ʻʻₖ pʻκ)
      (symDesc (ᗡₖ ʻₖ R) fun γ => pʻκ =ₖ (β −ₖ γ) ∪ₖ R̆ₖ ʻʻₖ pʻκ))) :=
  have h := QL.t2_08 (S := S) (symHpChains R β κ)
  qcomp (qmprIff (qchainRest h) (qrelCdom.atUnder (qchainR h) (((qmapDiffR (pʻκ)).comp (qmapDiffR β)).ext
      (Kind.ext_eqL (Arg.isKind _) _))))
    (qmprIff (qchainWhole h) (qrelCdom.atUnder (qchainR h) (((qmapUnionL (R̆ₖ ʻʻₖ pʻκ)).comp (qmapDiffR β)).ext
      (Kind.ext_eqR (Arg.isKind _) _))))
/-- ✱73·84 `⊢ : Hp ✱73·8 . ⊃ . β = p'κ ∪ (ᗡ'R − R̆''p'κ)`. PM's Dem. ✱22·92 is used as ✱24·411, which is the same
    proposition with the letters changed; ✱22·57·7 are added for the order of the terms. β has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star73_84_without_given`). -/
theorem q73_84 [Reducibility S] (hβ : QThm S (symGiven β)) (κ : Sym V (.cls (.cls k))) : QThm S
    (imp (symHpChains R β κ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => β =ₖ pʻκ ∪ₖ (γ −ₖ R̆ₖ ʻʻₖ pʻκ))) :=
  have h := QL.t2_08 (S := S) (symHpChains R β κ)
  qmprIff (qchainCover h hβ) (qrelCdom.atUnder (qchainR h) (((qmapUnionR (pʻκ)).comp (qmapDiffL (R̆ₖ ʻʻₖ pʻκ))).ext
    (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱73·841 `⊢ : Hp ✱73·8 . R ∈ 1 → 1 . ⊃ . β sm ᗡ'R . β sm D'R`. PM's Dem.; line (3), p'κ ∩ (ᗡ'R − R̆''p'κ) = Λ, is
    had from ✱73·83 and ✱22·59 by the two parts of p'κ, without ✱24·492 (`qchainSim`). β has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star73_841_without_given`). -/
theorem q73_841 [Reducibility S] (hβ : QThm S (symGiven β)) (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (QF.and (symHpChains R β κ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => symHolds β 𝐬𝐦ₖ γ)
      (symDesc (𝐃ₖ ʻₖ R) fun γ => symHolds β 𝐬𝐦ₖ γ))) :=
  have h := QL.t3_26 (S := S) (symHpChains R β κ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
  have s := qchainSim h hβ (QL.t3_27 _ _)
  qcomp (qmprIff (qsyl s (QL.t3_26 _ _)) (qrelCdom.atUnder (qchainR h) (qextHoldsR _ _)))
    (qmprIff (qsyl s (QL.t3_27 _ _)) (qrelDom.atUnder (qchainR h) (qextHoldsR _ _)))
/-- ✱73·85 `⊢ : R ∈ 1 → 1 . ᗡ'R ⊂ β . β ⊂ D'R . ⊃ . β sm ᗡ'R . β sm D'R` [✱73·841] The hint, κ being the class that Hp
    ✱73·8 says it is. β has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star73_85_without_given`). -/
theorem q73_85 [Reducibility S] (hβ : QThm S (symGiven β)) : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => γ ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (QF.and
      (symDesc (ᗡₖ ʻₖ R) fun γ => symHolds β 𝐬𝐦ₖ γ) (symDesc (𝐃ₖ ʻₖ R) fun γ => symHolds β 𝐬𝐦ₖ γ))) :=
  qsyl (qcomp (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _))
    (qput ((Arg.isKind _).reflX (Arg.given_of_ext (qextChains R β))))) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
        (q73_841 R hβ (symChains R β))
end ChainsEnd
section Bernstein
variable (R : Sym V (.rel k l)) (T : Sym V (.rel l k))
/-- D'(R | S) = D'R under H, from ᗡ'R ⊂ D'S under H, for the classes: ✱37·321 for things of any kind, and line (1) of
    ✱73·86. -/
theorem qdomOver [Reducibility S] {H : QF V} (h : QThm S (imp H (symCdomCls R ⊂ₖ symDomCls T))) :
    QThm S (imp H (symDomCls (R ❘ₖ T) =ₖ symDomCls R)) := qeqTransUnder (qput (qsym37_32 R T)) (qsym37_27 R h)
/-- ᗡ'(R | S) ⊂ ᗡ'S, for the classes: the second part of ✱34·36 for things of any kind, and line (2) of ✱73·86. -/
theorem qprodCdomIn [Reducibility S] : QThm S (symCdomCls (R ❘ₖ T) ⊂ₖ symCdomCls T) :=
  QThm.mp (qsym37_16 T _) (qiffMpr (QThm.mp (qsym37_32c R T) (qextSubL _ _ _)))
/-- ᗡ'R ⊂ D'S implies that predicative functions give R and S, and the same for the classes that ᗡ'R and D'S are. -/
theorem qcrossed [Reducibility S] : QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ⊂ₖ δ)
    (QF.and (QF.and (symGiven R) (symGiven T)) (symCdomCls R ⊂ₖ symDomCls T))) :=
  have g : QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ⊂ₖ δ)
      (QF.and (symGiven R) (symGiven T))) :=
    qcomp (qcdomGiven R _) (qdescOut _ fun _ => qdomGiven T _)
  qcomp g (qmpIff (QL.t2_08 _) (qrelCdom.at2Under qrelDom (qsyl g (QL.t3_26 _ _)) (qsyl g (QL.t3_27 _ _))
    (fun _ => qextSubL _) fun _ => qextSubR _))
/-- ✱73·86 `⊢ : ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . D'(R | S) = D'R . ᗡ'(R | S) ⊂ ᗡ'S . ᗡ'S ⊂ D'(R | S)`. PM's Dem., with
    ✱37·321 and ✱34·36 for the classes (`qdomOver`, `qprodCdomIn`). -/
theorem q73_86 [Reducibility S] : QThm S (imp (QF.and
    (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ⊂ₖ δ)
    (symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ))
    (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ (R ❘ₖ T)) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ =ₖ δ)
      (symDesc (ᗡₖ ʻₖ (R ❘ₖ T)) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => γ ⊂ₖ δ))
      (symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (𝐃ₖ ʻₖ (R ❘ₖ T)) fun δ => γ ⊂ₖ δ))) :=
  have u := qsyl (QL.t3_26 (S := S) (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ⊂ₖ δ)
    (symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ)) (qcrossed R T)
  have gR := qsyl u (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
  have gT := qsyl u (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
  have d := qdomOver R T (qsyl u (QL.t3_27 _ _))
  have v := qsyl (qsyl (QL.t3_27 _ _) (qcrossed T R)) (QL.t3_27 _ _)
  qcomp (qcomp (qmprIff d (qrelDom.at2Under qrelDom (qput (qgivenRProd R T)) gR
      (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => Kind.ext_eqR (Arg.isKind _) _))
    (qmprIff (qput (qprodCdomIn R T)) (qrelCdom.at2Under qrelCdom (qput (qgivenRProd R T)) gT (fun _ => qextSubL _)
        fun _ => qextSubR _)))
    (qmprIff (qmprIff v (qsyl d (qextSubR _ _ _)))
        (qrelCdom.at2Under qrelDom gT (qput (qgivenRProd R T)) (fun _ => qextSubL _)
      fun _ => qextSubR _))
/-- ✱73·87 under H, with the classes: D'R sm D'S under H, if H implies R ∈ 1 → 1, S ∈ 1 → 1, ᗡ'R ⊂ D'S and ᗡ'S ⊂ D'R.
    -/
theorem qdomsSim [Reducibility S] {H : QF V} (r : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (t : QThm S (imp H (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (h1 : QThm S (imp H (symCdomCls R ⊂ₖ symDomCls T))) (h2 : QThm S (imp H (symCdomCls T ⊂ₖ symDomCls R))) :
    QThm S (imp H (symHolds (symDomCls R) 𝐬𝐦ₖ (symDomCls T))) :=
  have d := qdomOver R T h1
  have p : QThm S (symGiven (R ❘ₖ T)) := qgivenRProd R T
  have s := qsyl (qcomp (qcomp (qsyl (qcomp r t) (q71_252 R T)) (qmprIff (qput (qprodCdomIn R T))
      (qput ((qrelCdom.is p).at (qextSubL (symCdomCls T))))))
      (qmprIff (qmprIff h2 (qsyl d (qextSubR _ _ _))) (qput ((qrelDom.is p).at (qextSubR (symCdomCls T))))))
    (q73_85 (R ❘ₖ T) (qkfunCdom.1 T))
  -- ᗡ'S sm D'R, and D'S sm ᗡ'S
  have s2 := qmpIff (qsyl (qsyl s (QL.t3_27 _ _)) (qiffMp ((qrelDom.is p).at (qextHoldsR 𝐬𝐦ₖ (symCdomCls T)))))
    (qsyl d (qextHoldsR _ _ _ _))
  qsyl (qsyl (qcomp (qsimOf (qsyl t (qsidesCorr T))) s2) (q73_32 _ _ _)) (qsimTurn _ _)
/-- ✱73·87 `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . D'R sm D'S`. PM's Dem., for the classes (`qdomsSim`). Its
    last step uses ✱73·32 and ✱73·31 too, which PM does not cite. -/
theorem q73_87 [Reducibility S] : QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
    (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ⊂ₖ δ))
    (symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ))
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => symHolds γ 𝐬𝐦ₖ δ)) :=
  let A := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
  let B := symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ⊂ₖ δ
  let C := symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ
  have a := qsyl (QL.t3_26 (S := S) (QF.and A B) C) (QL.t3_26 _ _)
  have r := qsyl a (QL.t3_26 _ _)
  have t := qsyl a (QL.t3_27 _ _)
  qmprIff (qdomsSim R T r t (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl (qcrossed R T) (QL.t3_27 _ _)))
      (qsyl (QL.t3_27 _ _) (qsyl (qcrossed T R) (QL.t3_27 _ _))))
    (qrelDom.at2Under qrelDom (qsyl r (qmemGiven _ _)) (qsyl t (qmemGiven _ _)) (fun _ => qextHoldsL _ _) fun _ =>
        qextHoldsR _ _)
end Bernstein
/-- ✱73·88 `⊢ : α sm γ . β sm δ . γ ⊂ β . δ ⊂ α . ⊃ . α sm β`. PM's Dem., but that R and S are taken one after the
    other, and so are the identities D'R = α and D'S = β, without ✱13·22. This is the Schröder-Bernstein theorem. α
    and δ are of one type, and β and γ of one type, which need not be the same. -/
theorem q73_88 [Reducibility S] (α δ : Sym V (.cls k)) (β γ : Sym V (.cls l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symHolds α 𝐬𝐦ₖ γ) (symHolds β 𝐬𝐦ₖ δ)) (γ ⊂ₖ β)) (δ ⊂ₖ α))
        (symHolds α 𝐬𝐦ₖ β)) :=
  qsyl (qcomp (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _))
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
    (qsimOut fun θ => qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
        (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
      (qsimOut (H := QF.and (QF.and (γ ⊂ₖ β) (δ ⊂ₖ α)) (Arg.app _ θ ∈ₖ β 𝐬𝐦̄ₖ δ)) fun φ =>
        let R := Arg.app (V := V) (.rel k l) φ
        let T := Arg.app (V := V) (.rel l k) θ
        let H := QF.and (QF.and (QF.and (γ ⊂ₖ β) (δ ⊂ₖ α)) (T ∈ₖ β 𝐬𝐦̄ₖ δ)) (R ∈ₖ α 𝐬𝐦̄ₖ γ)
        have r : QThm S (imp H (R ∈ₖ α 𝐬𝐦̄ₖ γ)) := QL.t3_27 _ _
        have t : QThm S (imp H (T ∈ₖ β 𝐬𝐦̄ₖ δ)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
        have sub := qsyl (QL.t3_26 (S := S) (QF.and (QF.and (γ ⊂ₖ β) (δ ⊂ₖ α)) (T ∈ₖ β 𝐬𝐦̄ₖ δ)) (R ∈ₖ α 𝐬𝐦̄ₖ γ))
            (QL.t3_26 _ _)
        qmprIff (qmprIff (qdomsSim R T (qcorrOne r) (qcorrOne t)
            (qmpIff (qsubTrans (qsyl sub (QL.t3_26 _ _)) (qcorrSubL t)) (qsyl (qcorrR r) (qextSubL _ _ _)))
            (qmpIff (qsubTrans (qsyl sub (QL.t3_27 _ _)) (qcorrSubL r)) (qsyl (qcorrR t) (qextSubL _ _ _))))
          (qsyl (qcorrL r) (qextHoldsL _ _ _ _))) (qsyl (qcorrL t) (qextHoldsR _ _ _ _))))
/-! ## The definitions and the notions for terms -/
/-- R is a member of α s̄m̄ β if and only if it is one when D⃖'α and ᗡ⃖'β in ✱73·01 have the whole proposition R ∈ 1 →
    1 ∩ D⃖'α ∩ ᗡ⃖'β as their scope, for any R, α and β. -/
theorem check_star73_01_scope [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (iff (R ∈ₖ α 𝐬𝐦̄ₖ β) (symDesc (𝐃ₖ⃖ₖ ʻₖ α) fun μ => symDesc (ᗡₖ⃖ₖ ʻₖ β) fun ν => R ∈ₖ (𝟏ₖ ⟶ₖ 𝟏ₖ) ∩ₖ μ ∩ₖ
        ν)) :=
  have gα := QL.t3_26 (S := S) (symGiven α) (symGiven β)
  have gβ := QL.t3_27 (S := S) (symGiven α) (symGiven β)
  qiffOfBoth (qcorrGiven R α β) (qcomp (qsyl (Kind.descE _) (qfnGiven _ α))
      (qdescOut _ fun _ => qsyl (Kind.descE _) (qfnGiven _ β)))
    (qimpIffTransL (qcorrMem R α β) (qimpIffTrans (Kind.qimpAndIffCongr (Kind.qimpAndIffCongr (qput (QL.t4_2 _))
        ((qrelRelata 𝐃ₖ).atUnder gα (qextMemCls R))) ((qrelRelata ᗡₖ).atUnder gβ (qextMemCls R)))
      (qimpIffSymm (qimpIffTransR ((qrelRelata 𝐃ₖ).at2Under (qrelRelata ᗡₖ) gα gβ
          (fun _ => ((qmapInterL _).comp (qmapInterR _)).ext (qextMemCls R)) fun _ => (qmapInterR _).ext
              (qextMemCls R))
        (qiffTrans (qsym22_33 _ _ R) (qandCongrL _ (qsym22_33 _ _ R)))))))
/-- For classes α and β of terms. First, what α sm β comes to, with no sign defined from ✱30 on: there is an R with
    `xRz . yRz . ⊃_{x,y,z} . x = y` and `xRy . xRz . ⊃_{x,y,z} . y = z`, such that x ∈ α if and only if (∃y) . xRy,
    for every x, and y ∈ β if and only if (∃x) . xRy, for every y. Then ✱73·12 and the first part of ✱73·61 without a
    premise. -/
theorem check_star73_terms [Reducibility S] {a b : Ty} (α : Sym V (.cls (.ind a))) (β : Sym V (.cls (.ind b)))
    (x : V a) :
    QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym V (.rel (.ind a) (.ind b)) => QF.and (QF.and (QF.and
      (symAll fun x => symAll fun y => symAll fun z => imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y))
      (symAll fun x => symAll fun y => symAll fun z => imp (QF.and (symHolds x R y) (symHolds x R z)) (y =ₖ z)))
      (symAll fun x => iff (x ∈ₖ α) (symEx fun y => symHolds x R y)))
      (symAll fun y => iff (y ∈ₖ β) (symEx fun x => symHolds x R y)))) ∧
    QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym V (.rel (.ind a) (.ind b)) => QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β))) ∧
    QThm S (symHolds ((symDownL (k := .ind a) x) ʻʻₖ β) 𝐬𝐦ₖ β) :=
  ⟨qiffTrans (q73_04 α β) (q10_11_281 fun φ =>
      let R := Arg.app (V := V) (.rel (.ind a) (.ind b)) φ
      have g : QThm S (symGiven R) := Arg.given_rel R
      qiffTrans (qcorrAt R α β) (qandIffCongr (qandIffCongr (q71_172 g)
          (qiffTrans (qsym20_43 (Arg.given_cls α) (qkfunDom.1 R))
        (q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (qsym33_13 R _))))
            (qiffTrans (qsym20_43 (Arg.given_cls β) (qkfunCdom.1 R))
          (q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (qsym33_131 R _))))),
    q73_12 α (Arg.given_cls β), QThm.mp (q73_61 (Arg.given_ind x) (Arg.given_cls β)) (QL.t3_26 _ _)⟩
/-! ## What the premises are for -/
/-- A'y = A'z is extensional in R, for a relation A that is a function of R which preserves identity. -/
theorem qextTwoValues [Reducibility S] {A : Sym V (.rel k l) → Sym V (.rel m n)} (hA : KMap S A) (y z : Sym V n) :
    Kind.Ext S (Arg.el (.rel k l)) fun R => symDesc (A R ʻₖ y) fun u => symDesc (A R ʻₖ z) fun v => u =ₖ v :=
        fun R R' =>
  qimpIffTrans (qsyl (hA R R') (qextValueRel y (fun u => symDesc (A R ʻₖ z) fun v => u =ₖ v) (A R) (A R')))
    (qsyl (hA R R') (Kind.ext_desc (F := fun u B => symDesc (B ʻₖ z) fun v => u =ₖ v) (A R' ʻₖ y)
      (fun _ => qextValueRel z _) (A R) (A R')))
/-- A class of relations between terms that asks how a relation is written (`retag`, PM/Star42.lean). -/
@[reducible] def writtenRels : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind))) := fun R => retag (R () ())
/-- That some φ! gives it is not a theorem of any system. -/
theorem not_qthm_writtenRels_given (S : Sys tagModel.den) : ¬ QThm S (symGiven writtenRels) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let φ : tagModel.den (Ty.pred2 .ind .ind) := tagModel.lam2 fun _ _ => true
  let θ : tagModel.den (Ty.pred2 .ind .ind) := (φ.1, true)
  have r := fun φ => QThm.mp (qthm_withRed h) (qmemRed (S := ⟨S.compr, true, S.style⟩) writtenRels φ)
  not_qthm_of_countermodel tagModel rfl (qimpIffTransL (qiffSymm (r φ)) (qimpIffTransR
    (qextMem writtenRels (Arg.app (.rel (.ind .ind) (.ind .ind)) φ) (Arg.app _ θ)) (r θ)))
/-- The hypothesis of ✱73·8 at R = Λ̇ under H, for the κ that it determines, if H implies β ⊂ D'Λ̇. -/
theorem qchainNull [Reducibility S] {H : QF V} (β : Sym V (.cls k))
    (h : QThm S (imp H (symDesc (𝐃ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k k))) fun γ => β ⊂ₖ γ))) :
    QThm S (imp H (symHpChains Λ̇ₖ β (symChains Λ̇ₖ β))) :=
  qcomp (qcomp (qput (QThm.mp (QThm.mp (qsym24_12 β) (qiffMpr (QThm.mp qnullSides.1 (qextSubL β _ _))))
    (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubL β))))) h)
      (qput ((Arg.isKind _).reflX (Arg.given_of_ext (qextChains _ _))))
/-- α ∪ γ = γ if no predicative function gives α, for a γ that one gives. -/
theorem qoffUnion [Reducibility S] (α : Sym V (.cls k)) {γ : Sym V (.cls k)} (hγ : QThm S (symGiven γ)) :
    QThm S (imp (.neg (symGiven α)) (α ∪ₖ γ =ₖ γ)) := qmpIff (qnoMembers α _) (qsym22_62 α (qput hγ))
/-- If no predicative function gives R, then Λ = D'R̆ and Λ = ᗡ'R̆, for the classes. -/
theorem qoffSide [Reducibility S] : (∀ R : Sym V (.rel k l), QThm S (imp (.neg (symGiven R)) (Λₖ =ₖ symDomCls R̆ₖ))) ∧
    ∀ R : Sym V (.rel k l), QThm S (imp (.neg (symGiven R)) (Λₖ =ₖ symCdomCls R̆ₖ)) :=
  ⟨fun R => qsyl (qsyl (q10_11_21 fun θ => QThm.mp
      (qsyl (qiffMp (qsym33_13 R̆ₖ (Arg.app l θ))) (QThm.mp (q10_11 fun _ =>
      qsyl (qiffMp (qsym31_11 R _ _)) (qholdsGivenM _ R _)) (qiffMp (q10_23 _ _)))) (QL.t2_16 _ _))
        (qiffMp (qsym24_15 (qkfunDom.1 _)))) ((Arg.isKind _).symm _ _),
    fun R => qsyl (qsyl (q10_11_21 fun φ => QThm.mp
        (qsyl (qiffMp (qsym33_131 R̆ₖ (Arg.app k φ))) (QThm.mp (q10_11 fun _ =>
      qsyl (qiffMp (qsym31_11 R _ _)) (qholdsGivenM _ R _)) (qiffMp (q10_23 _ _)))) (QL.t2_16 _ _))
        (qiffMp (qsym24_15 (qkfunCdom.1 _)))) ((Arg.isKind _).symm _ _)⟩
/-- g is proved, if A''V sm V is, and every X ∈ A''V implies g. θ shows that the type of V's members has an element.
    -/
theorem qpairsNeed [Reducibility S] {A : Sym V (.rel m l)} {g : QF V} (θ : V l.ty)
    (h : ∀ X, QThm S (imp (X ∈ₖ A ʻʻₖ 𝐕ₖ) g))
    (s : QThm S (symHolds (A ʻʻₖ 𝐕ₖ) 𝐬𝐦ₖ (𝐕ₖ : Sym V (.cls l)))) : QThm S g :=
  have e : QThm S (∃!ₖ (𝐕ₖ : Sym V (.cls l))) := QThm.mp (qsym24_104 ((Arg.isKind _).red_p θ))
      (qexOfMem (Arg.app l θ) _)
  QThm.mp (QThm.mp e (qiffMpr (QThm.mp s (q73_36 _ _)))) (QThm.mp (q10_11 fun _ => h _) (qiffMp (q10_23 _ _)))
/-- ι'x sm Λ ∪ ι'x, -/
theorem qunitsSim [Reducibility S] (x : Sym V k) : QThm S (symHolds (symUnit x) 𝐬𝐦ₖ (Λₖ ∪ₖ symUnit x)) :=
  QThm.mp (QThm.mp (q73_3 (qkfunUnit.1 x)) (QL.t3_26 _ _)) (qiffMpr (QThm.mp (qsymEqTrans (qsym22_57 _ _)
    (qsym24_24 (qkfunUnit.1 x))) (qextHoldsR _ _ _ _)))
/-- and Λ ∪ ι'x sm ι'x, for the class that ι'x is. -/
theorem qunitsSimR [Reducibility S] (x : Sym V k) : QThm S (symHolds (Λₖ ∪ₖ symUnit x) 𝐬𝐦ₖ (symUnit x)) :=
  QThm.mp (qunitsSim x) (qsimTurn _ _)
/-- R ↾ Λ ∈ 1 → 1, for any R. -/
theorem qlimNull [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R ↾ₖ Λₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  QThm.mp (qsym24_105 R) (qoneEmpty (H := R ∼∈ₖ Λₖ) (qgivenLimCdom R Λₖ) fun φ θ => qput
      (QThm.mp (qsym24_105 (Arg.app l θ))
    (QThm.mp (qsyl (qiffMp (qsym35_101 R Λₖ (Arg.app k φ) (Arg.app l θ))) (QL.t3_27 _ _)) (QL.t2_16 _ _))))
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱73·11 is not a theorem for every Lean function α of the type of a class of classes, in any system: if no φ! gives
    α, then Λ̇ has the properties that the right member asks of R, for β = Λ̇̆''α, and the left asserts that one does.
    -/
theorem not_qthm_star73_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym tagModel.den (.rel cl cl) => QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ
        𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (β =ₖ R̆ₖ ʻʻₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls (Λ̇ₖ̆ₖ ʻʻₖ taggedCls))))
      (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _))
    (qsyl (qcomp (qcomp (qput qnullOne.2.2) (qoffSides _).1) (qput ((Arg.isKind _).reflX (qsymGivenImg _ _))))
      (Kind.ex_at (Kind.ext_and (Kind.ext_and (qextMem _)
        (qextValue 𝐃ₖ _))
        (((qmapImgRel taggedCls).comp qkfunConv.2).ext (Kind.ext_eqR (Arg.isKind _) _))) qgivenRNull)))
/-- The same for ✱73·12 and β, for α = Λ̇''β. -/
theorem not_qthm_star73_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym tagModel.den (.rel cl cl) => QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ
        𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h (Λ̇ₖ ʻʻₖ taggedCls) taggedCls)))
      (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qsyl (qcomp (qcomp (qput qnullOne.2.2) (qoffSides _).2) (qput ((Arg.isKind _).reflX (qsymGivenImg _ _))))
      (Kind.ex_at (Kind.ext_and (Kind.ext_and (qextMem _)
        (qextValue ᗡₖ _))
        ((qmapImgRel taggedCls).ext (Kind.ext_eqR (Arg.isKind _) _))) qgivenRNull)))
/-- The same for ✱73·13. -/
theorem not_qthm_star73_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym tagModel.den (.rel cl cl) => QF.and (QF.and (QF.and (R
        ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h (Λ̇ₖ ʻʻₖ taggedCls) taggedCls)))
      (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qsyl (qcomp (qcomp (qcomp (qput qnullOne.1) (qput (QThm.mp qnullOne.2.1 (q71_271 _ _)))) (qoffSides _).2)
        (qput ((Arg.isKind _).reflX (qsymGivenImg _ _))))
      (Kind.ex_at (Kind.ext_and (Kind.ext_and (Kind.ext_and (qextMem _)
        (KMap.ext (F := fun R => R ↾ₖ taggedCls)
        (fun _ _ => Double.symLimCdom.2.1 _ _ _) (qextMem _)))
        (qextValue ᗡₖ _))
        ((qmapImgRel taggedCls).ext (Kind.ext_eqR (Arg.isKind _) _))) qgivenRNull)))
/-- The same for ✱73·131 and α. -/
theorem not_qthm_star73_131_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym tagModel.den (.rel cl cl) => QF.and (QF.and (QF.and (R
        ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (β =ₖ R̆ₖ ʻʻₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls (Λ̇ₖ̆ₖ ʻʻₖ taggedCls))))
      (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _))
    (qsyl (qcomp (qcomp (qcomp (qput qnullOne.2.1) (qput (QThm.mp qnullOne.1 (q71_27 _ _)))) (qoffSides _).1)
        (qput ((Arg.isKind _).reflX (qsymGivenImg _ _))))
      (Kind.ex_at (Kind.ext_and (Kind.ext_and (Kind.ext_and (qextMem _)
        (KMap.ext (F := fun R => taggedCls ↿ₖ R)
        (fun _ _ => Double.symLimDom.2.2 _ _ _) (qextMem _)))
        (qextValue 𝐃ₖ _))
        (((qmapImgRel taggedCls).comp qkfunConv.2).ext (Kind.ext_eqR (Arg.isKind _) _))) qgivenRNull)))
/-- The same for ✱73·14 and β. -/
theorem not_qthm_star73_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym tagModel.den (.rel cl cl) => QF.and (QF.and (QF.and (R
        ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β)) (symAll fun y => symAll fun z => imp
        (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ
        z)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h (Λ̇ₖ ʻʻₖ taggedCls) taggedCls)))
      (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qsyl (qcomp (qcomp (qcomp (qput qnullOne.1) (qoffSides _).2) (qput ((Arg.isKind _).reflX (qsymGivenImg _ _))))
        (q10_11_21 fun _ => q10_11_21 fun _ =>
        qnotGiven (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGivenR _ _)))))
      (Kind.ex_at (Kind.ext_and (Kind.ext_and (Kind.ext_and (qextMem _)
        (qextValue ᗡₖ _))
        ((qmapImgRel taggedCls).ext (Kind.ext_eqR (Arg.isKind _) _)))
        (Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_and (Kind.ext_const _)
          (qextTwoValues KMap.id _ _)) (Kind.ext_const _))) qgivenRNull)))
/-- The same for ✱73·141 and α. -/
theorem not_qthm_star73_141_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym tagModel.den (.rel cl cl) => QF.and (QF.and (QF.and (R
        ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (β =ₖ R̆ₖ ʻʻₖ α)) (symAll fun y => symAll fun z => imp
        (QF.and (QF.and (y ∈ₖ α) (z ∈ₖ α)) (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u =ₖ v)) (y =ₖ
        z)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls (Λ̇ₖ̆ₖ ʻʻₖ taggedCls))))
      (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _))
    (qsyl (qcomp (qcomp (qcomp (qput qnullOne.2.1) (qoffSides _).1) (qput ((Arg.isKind _).reflX (qsymGivenImg _ _))))
        (q10_11_21 fun _ => q10_11_21 fun _ =>
        qnotGiven (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGivenR _ _)))))
      (Kind.ex_at (Kind.ext_and (Kind.ext_and (Kind.ext_and (qextMem _)
        (qextValue 𝐃ₖ _))
        (((qmapImgRel taggedCls).comp qkfunConv.2).ext (Kind.ext_eqR (Arg.isKind _) _)))
        (Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_and (Kind.ext_const _)
          (qextTwoValues qkfunConv.2 _ _)) (Kind.ext_const _))) qgivenRNull)))
/-- The same for ✱73·15 and β. -/
theorem not_qthm_star73_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds α 𝐬𝐦ₖ β) (symEx fun R : Sym tagModel.den (.rel cl cl) => QF.and (QF.and (R ↾ₖ β ∈ₖ
        𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (α =ₖ R ʻʻₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h (Λ̇ₖ ʻʻₖ taggedCls) taggedCls)))
      (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qsyl (qcomp (qcomp (qput (QThm.mp qnullOne.2.2 (qlimBoth _ _))) (qoffSides _).2)
        (qput ((Arg.isKind _).reflX (qsymGivenImg _ _))))
      (Kind.ex_at (Kind.ext_and (Kind.ext_and (KMap.ext (F := fun R => R ↾ₖ taggedCls)
        (fun _ _ => Double.symLimCdom.2.1 _ _ _) (qextMem _))
        (qextValue ᗡₖ _))
        ((qmapImgRel taggedCls).ext (Kind.ext_eqR (Arg.isKind _) _))) qgivenRNull)))
/-- ✱73·142 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at α
    = Λ and β = Λ the left member holds, since R ↾ Λ holds between no two things, and the right, which is about ᗡ'R,
    asserts that some φ! gives R. -/
theorem not_qthm_star73_142_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (R ↾ₖ β ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
        (α =ₖ R ʻʻₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qandI (qandI (qlimNull taggedRel) (qsym24_12 _))
    (qsymEqSymm (qsym37_29 _))) (qiffMpr (qcorrLim taggedRel Λₖ qgivenNull)))
      (qiffMp (qthm_withRed (h taggedRel Λₖ Λₖ)))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qcdomGiven _ _))))
/-- The same for β, at R = Λ̇ and α = R''β, with left and right interchanged. -/
theorem not_qthm_star73_142_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (R ↾ₖ β ∈ₖ α 𝐬𝐦̄ₖ β) (QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
        (α =ₖ R ʻʻₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ʻʻₖ taggedCls) taggedCls)))
    (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)) (qcomp
        (qcomp (qput (QThm.mp qnullOne.2.2 (qlimBoth _ _))) (qoffSides _).2)
        (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱73·21 is not a theorem for every Lean function α of the type of a class of classes, in any system: at R = Λ̇, if
    no φ! gives α, then α ⊂ D'R, and the consequent asserts that one does. -/
theorem not_qthm_star73_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (QF.and (symHolds α 𝐬𝐦ₖ (R̆ₖ ʻʻₖ
        α)) (α ↿ₖ R ∈ₖ α 𝐬𝐦̄ₖ (R̆ₖ ʻʻₖ α)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _)))
    (qcomp (qput qnullOne.2.2) (qoffSides _).1))
/-- The same for ✱73·22 and β. -/
theorem not_qthm_star73_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ
        β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
    (qcomp (qput qnullOne.2.2) (qoffSides _).2))
/-- The same for ✱73·23. -/
theorem not_qthm_star73_23_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
        (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
    (qcomp (qcomp (qput qnullOne.1) (qoffSides _).2) (qput (QThm.mp qnullOne.2.1 (q71_271 _ _)))))
/-- The same for ✱73·231 and α. -/
theorem not_qthm_star73_231_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (α ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
        (QF.and (symHolds α 𝐬𝐦ₖ (R̆ₖ ʻʻₖ α)) (α ↿ₖ R ∈ₖ α 𝐬𝐦̄ₖ (R̆ₖ ʻʻₖ α)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _)))
    (qcomp (qcomp (qput qnullOne.2.1) (qoffSides _).1) (qput (QThm.mp qnullOne.1 (q71_27 _ _)))))
/-- The same for ✱73·24 and β. -/
theorem not_qthm_star73_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (symAll fun y => symAll
        fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ
        v)) (y =ₖ z))) (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
    (qcomp (qcomp (qput qnullOne.1) (qoffSides _).2) (q10_11_21 fun _ => q10_11_21 fun _ =>
        qnotGiven (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGivenR _ _))))))
/-- The same for ✱73·241 and α. -/
theorem not_qthm_star73_241_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symAll fun y => symAll
        fun z => imp (QF.and (QF.and (y ∈ₖ α) (z ∈ₖ α)) (symDesc (R̆ₖ ʻₖ y) fun u => symDesc (R̆ₖ ʻₖ z) fun v => u
        =ₖ v)) (y =ₖ z))) (QF.and (symHolds α 𝐬𝐦ₖ (R̆ₖ ʻʻₖ α)) (α ↿ₖ R ∈ₖ α 𝐬𝐦̄ₖ (R̆ₖ ʻʻₖ α)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _)))
    (qcomp (qcomp (qput qnullOne.2.1) (qoffSides _).1) (q10_11_21 fun _ => q10_11_21 fun _ =>
        qnotGiven (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGivenR _ _))))))
/-- ✱73·25 is not a theorem for every Lean function β of the type of a class of classes, in any system: at R = I, if
    no φ! gives β, the hypothesis holds, and the consequent asserts that one does. -/
theorem not_qthm_star73_25_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symAll fun y => symE (R ʻₖ y)) (symAll fun y => symAll fun z => imp (QF.and (QF.and
        (y ∈ₖ β) (z ∈ₖ β)) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ z))) (symHolds (R
        ʻʻₖ β) 𝐬𝐦ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h 𝐈ₖ taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qcomp (qput q50_15) (q10_11_21 fun _ => q10_11_21 fun _ =>
        qnotGiven (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGivenR _ _))))))
/-- The same for ✱73·26. -/
theorem not_qthm_star73_26_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symAll fun y => symE (R ʻₖ y)) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R
        ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h 𝐈ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
    (qcomp (qput q50_15) (qput q72_17)))
/-- The same for ✱73·27. -/
theorem not_qthm_star73_27_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (symAll fun y => symAll fun z => iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ
        v) (y =ₖ z)) (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β) 𝐬𝐦̄ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h 𝐈ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
    (qput (QThm.mp (qandI q72_17 q50_15) (qiffMpr (q71_57 _)))))
/-- The same for ✱73·28, at R = Λ̇. -/
theorem not_qthm_star73_28_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β)) (iff (symDesc (R ʻₖ y) fun u
        => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))) (QF.and (symHolds (R ʻʻₖ β) 𝐬𝐦ₖ β) (R ↾ₖ β ∈ₖ (R ʻʻₖ β)
        𝐬𝐦̄ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
    (q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_26 _ _) (qmemGivenR _ _))))
/-- ✱73·3 is not a theorem for every Lean function α of the type of a class of classes, in any system: it asserts that
    some φ! gives α. -/
theorem not_qthm_star73_3_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symHolds α 𝐬𝐦ₖ α) (𝐈ₖ ↾ₖ α ∈ₖ α 𝐬𝐦̄ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))))
/-- ✱73·301 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at α
    = Λ and β = Λ, if no φ! gives R, then R̆ holds between no two things and is in Λ s̄m̄ Λ, and the left member
    asserts that some φ! gives R. -/
theorem not_qthm_star73_301_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (R ∈ₖ α 𝐬𝐦̄ₖ β) (R̆ₖ ∈ₖ β 𝐬𝐦̄ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel Λₖ Λₖ))) (qmemGiven _ _)
    (qcorrIn (qoffConv _) (qoffSide.1 _) (qoffSide.2 _)))
/-- ✱73·4 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any system:
    it asserts that some φ! gives λ. -/
theorem not_qthm_star73_4_without_given (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (QF.and (symHolds (𝐂𝐧𝐯ₖ ʻʻₖ lam) 𝐬𝐦ₖ lam) (𝐂𝐧𝐯ₖ ↾ₖ lam ∈ₖ (𝐂𝐧𝐯ₖ ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (qthm_withRed (h writtenRels))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))))
/-- The same as for ✱73·3, for ✱73·41. -/
theorem not_qthm_star73_41_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symHolds (ιₖ ʻʻₖ α) 𝐬𝐦ₖ α) (ιₖ ↾ₖ α ∈ₖ (ιₖ ʻʻₖ α) 𝐬𝐦̄ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))))
/-- ✱73·42 is not a theorem for every Lean function α of the type of a class of classes, in any system: if no φ! gives
    α, then α ⊂ 1, and the consequent asserts that one does. -/
theorem not_qthm_star73_42_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (α ⊂ₖ 𝟏ₖ) (symHolds α 𝐬𝐦ₖ (ιₖ̆ₖ ʻʻₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _))
      (qnoMembers _ _))
/-- ✱73·43 is not a theorem for every Lean function x of the type of a class of classes, in any system: it is about
    ι'x and ι'y, and asserts that predicative functions give x and y. -/
theorem not_qthm_star73_43_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (y : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symHolds α 𝐬𝐦ₖ β) (symCouple x y fun
        P => symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => P ∈ₖ α 𝐬𝐦̄ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls Λₖ)) (qsyl (QL.t3_26 _ _) (qiotaGiven _ _)))
/-- The same for y. -/
theorem not_qthm_star73_43_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (y : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symHolds α 𝐬𝐦ₖ β) (symCouple x y fun
        P => symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => P ∈ₖ α 𝐬𝐦̄ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => qiotaGiven _ _)))
/-- ✱73·45 is not a theorem for every Lean function x of the type of a class of classes, in any system: it implies
    that ι'Λ is similar to ι'x, a proposition about ι'x. -/
theorem not_qthm_star73_45_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)),
      QThm S ((𝟏ₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ fun β => symDesc (ιₖ ʻₖ x) fun α => symHolds β 𝐬𝐦ₖ α) :=
          fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp
      (QThm.mp (qunitOne qgivenNull) (qiffMp (QThm.mp (qthm_withRed (h taggedCls))
    (qextMemCls (symUnit (Λₖ : Sym tagModel.den cl)) _ _))))
        (qiffMp (qsym20_3 (Kind.ext_desc _ fun _ => qextHoldsL _ _)
      (qkfunUnit.1 _)))) (qiotaGiven _ _))
/-- The same as for ✱73·21, for ✱73·51, -/
theorem not_qthm_star73_51_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symHolds (R⃖ₖ ʻʻₖ α) 𝐬𝐦ₖ α)) :=
          fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qcomp (qput qnullOne.1) (qoffSides _).1))
/-- ✱73·511, -/
theorem not_qthm_star73_511_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (symHolds (R⃗ₖ ʻʻₖ α) 𝐬𝐦ₖ α)) :=
          fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qcomp (qput qnullOne.2.1) (qoffSides _).2))
/-- ✱73·52, -/
theorem not_qthm_star73_52_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => α ⊂ₖ μ))
        (symHolds (symEps R̆ₖ ʻʻₖ α) 𝐬𝐦ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qcomp (qput qnullOne.1) (qsyl (qnoMembers _ _)
        (qiffMpr (QThm.mp qgivenRNull (qclDomPut (QL.t2_08 _) (qextSubR _)))))))
/-- ✱73·521 and β, -/
theorem not_qthm_star73_521_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => β ⊂ₖ μ))
        (symHolds (symEps R ʻʻₖ β) 𝐬𝐦ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qcomp (qput qnullOne.2.1) (qsyl (qnoMembers _ _)
        (qiffMpr (QThm.mp qgivenRNull (qclCdomPut (QL.t2_08 _) (qextSubR _)))))))
/-- ✱73·53 -/
theorem not_qthm_star73_53_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => α ⊂ₖ μ))
        (symHolds (R̆ₖ ʻʻʻₖ α) 𝐬𝐦ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qcomp (qput qnullOne.1) (qsyl (qnoMembers _ _)
        (qiffMpr (QThm.mp qgivenRNull (qclDomPut (QL.t2_08 _) (qextSubR _)))))))
/-- and ✱73·531 and β. -/
theorem not_qthm_star73_531_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => β ⊂ₖ μ))
        (symHolds (R ʻʻʻₖ β) 𝐬𝐦ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qcomp (qput qnullOne.2.1) (qsyl (qnoMembers _ _)
        (qiffMpr (QThm.mp qgivenRNull (qclCdomPut (QL.t2_08 _) (qextSubR _)))))))
/-- ✱73·61 is not a theorem for every Lean function x of the type of a class of classes, in any system: if no φ! gives
    x, then x ↓''V = Λ, which is not similar to V. -/
theorem not_qthm_star73_61_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symHolds ((x ↓ₖ) ʻʻₖ α) 𝐬𝐦ₖ α) ((x ↓ₖ) ↾ₖ α ∈ₖ ((x ↓ₖ) ʻʻₖ α) 𝐬𝐦̄ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qpairsNeed (l := cl) (tagModel.lam1 fun _ => true) (fun R => qmemDownLGiven _ _ R)
    (QThm.mp (qthm_withRed (h taggedCls 𝐕ₖ)) (QL.t3_26 _ _)))
/-- The same for α: the first part asserts that some φ! gives α. -/
theorem not_qthm_star73_61_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symHolds ((x ↓ₖ) ʻʻₖ α) 𝐬𝐦ₖ α) ((x ↓ₖ) ↾ₖ α ∈ₖ ((x ↓ₖ) ʻʻₖ α) 𝐬𝐦̄ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))))
/-- The same for ✱73·611 and x, -/
theorem not_qthm_star73_611_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symHolds ((↓ₖ x) ʻʻₖ α) 𝐬𝐦ₖ α) ((↓ₖ x) ↾ₖ α ∈ₖ ((↓ₖ x) ʻʻₖ α) 𝐬𝐦̄ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qpairsNeed (l := cl) (tagModel.lam1 fun _ => true) (fun R => qmemDownRGiven _ _ R)
    (QThm.mp (qthm_withRed (h taggedCls 𝐕ₖ)) (QL.t3_26 _ _)))
/-- and α. -/
theorem not_qthm_star73_611_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symHolds ((↓ₖ x) ʻʻₖ α) 𝐬𝐦ₖ α) ((↓ₖ x) ↾ₖ α ∈ₖ ((↓ₖ x) ʻʻₖ α) 𝐬𝐦̄ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))))
/-- ✱73·62 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: if no φ! gives λ, then λ ⊂ D'x ↓, and the consequent asserts that one does. -/
theorem not_qthm_star73_62_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.ind .ind)) (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (symDesc (𝐃ₖ ʻₖ (x ↓ₖ)) fun κ => lam ⊂ₖ κ) (QF.and (symHolds (ᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ lam) (ᗡₖ ↾ₖ lam
        ∈ₖ (ᗡₖ ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (qneedImp (qthm_withRed (h () writtenRels))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
    (qsyl (qnoMembers _ _) (qiffMpr ((qrelDom.is (qgivenDownL _)).at (qextSubR _)))))
/-- The same for ✱73·621. -/
theorem not_qthm_star73_621_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.ind .ind)) (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (symDesc (𝐃ₖ ʻₖ (↓ₖ x)) fun κ => lam ⊂ₖ κ) (QF.and (symHolds (𝐃ₖ ʻʻₖ lam) 𝐬𝐦ₖ lam) (𝐃ₖ ↾ₖ lam
        ∈ₖ (𝐃ₖ ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (qneedImp (qthm_withRed (h () writtenRels))
      (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
    (qsyl (qnoMembers _ _) (qiffMpr ((qrelDom.is (qgivenDownR _)).at (qextSubR _)))))
/-- ✱73·72 is not a theorem for every Lean function α of the type of a class of classes, in any system: at β = Λ and
    for x = y = Λ, if no φ! gives α, then α ∪ ι'x = ι'x, the hypothesis holds, and the consequent asserts that one
    does. -/
theorem not_qthm_star73_72_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)) (x : Sym tagModel.den cl)
        (y : Sym tagModel.den cl),
      QThm S (imp (QF.and (QF.and (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => symHolds (α ∪ₖ γ) 𝐬𝐦ₖ
        (β ∪ₖ δ)) (x ∼∈ₖ α)) (y ∼∈ₖ β)) (symHolds α 𝐬𝐦ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λₖ Λₖ Λₖ)) (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _))
      (qcomp (qcomp (qsyl
    (qmprIff (qput (qunitsSim Λₖ)) (qsyl (qoffUnion taggedCls (qkfunUnit.1 _)) (qextHoldsL _ _ _ _)))
    (qiffMpr ((qrelIota.is qgivenNull).at2 (qrelIota.is qgivenNull)
      (fun _ => (qmapUnionR _).ext (qextHoldsL _ _)) fun _ => (qmapUnionR _).ext (qextHoldsR _ _))))
          (qsyl (QThm.mp (qmemGivenR _ _) (QL.t2_16 _ _)) (QL.t2_08 _))) (qput (qsym24_105 _))))
/-- The same for β, at α = Λ. -/
theorem not_qthm_star73_72_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)) (x : Sym tagModel.den cl)
        (y : Sym tagModel.den cl),
      QThm S (imp (QF.and (QF.and (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => symHolds (α ∪ₖ γ) 𝐬𝐦ₖ
        (β ∪ₖ δ)) (x ∼∈ₖ α)) (y ∼∈ₖ β)) (symHolds α 𝐬𝐦ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ taggedCls Λₖ Λₖ)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
      (qcomp (qcomp (qsyl
    (qmprIff (qput (qunitsSimR Λₖ)) (qsyl (qoffUnion taggedCls (qkfunUnit.1 _)) (qextHoldsR _ _ _ _)))
    (qiffMpr ((qrelIota.is qgivenNull).at2 (qrelIota.is qgivenNull)
      (fun _ => (qmapUnionR _).ext (qextHoldsL _ _)) fun _ => (qmapUnionR _).ext (qextHoldsR _ _))))
          (qput (qsym24_105 _))) (qsyl (QThm.mp (qmemGivenR _ _) (QL.t2_16 _ _)) (QL.t2_08 _))))
/-- ✱73·812 is not a theorem for every Lean function x of the type of a class of classes, in any system: at R = Λ̇ and
    β = Λ, if no φ! gives x, the hypothesis holds, and the consequent, which is about ι'x, asserts that one does. -/
theorem not_qthm_star73_812_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (β : Sym tagModel.den (.cls (.cls cl)))
      (κ : Sym tagModel.den (.cls (.cls (.cls cl)))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symHpChains R β κ) (symDesc (ᗡₖ ʻₖ R) fun γ => x ∼∈ₖ (β −ₖ γ) ∪ₖ R̆ₖ ʻʻₖ pʻκ))
        (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ x) fun δ => R̆ₖ ʻʻₖ ((pʻκ) −ₖ γ) ⊂ₖ (pʻκ) −ₖ δ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ (symChains Λ̇ₖ Λₖ) taggedCls)) (qiotaGiven _ _)
    (qcomp (qchainNull Λₖ (qput qnullIn.1)) (qsyl (QThm.mp (qmemGiven _ _) (QL.t2_16 _ _))
      (qiffMpr ((qrelCdom.is qgivenRNull).at (((qmapUnionL _).comp (qmapDiffR _)).ext (qextNeg (qextMemCls _))))))))
/-- The same for ✱73·82. -/
theorem not_qthm_star73_82_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (β : Sym tagModel.den (.cls (.cls cl)))
      (κ : Sym tagModel.den (.cls (.cls (.cls cl)))) (x : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symHpChains R β κ) (symDesc (ᗡₖ ʻₖ R) fun γ => x ∼∈ₖ (β −ₖ γ) ∪ₖ R̆ₖ ʻʻₖ pʻκ))
        (QF.and (symDesc (ιₖ ʻₖ x) fun γ => (pʻκ) −ₖ γ =ₖ pʻκ) (x ∼∈ₖ pʻκ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ (symChains Λ̇ₖ Λₖ) taggedCls))
      (qsyl (QL.t3_26 _ _) (qiotaGiven _ _))
    (qcomp (qchainNull Λₖ (qput qnullIn.1)) (qsyl (QThm.mp (qmemGiven _ _) (QL.t2_16 _ _))
      (qiffMpr ((qrelCdom.is qgivenRNull).at (((qmapUnionL _).comp (qmapDiffR _)).ext (qextNeg (qextMemCls _))))))))
/-- ✱73·84 is not a theorem for every Lean function β of the type of a class of classes, in any system: at R = Λ̇, if
    no φ! gives β, then β ⊂ D'R, the hypothesis holds for the κ that it determines, and the consequent asserts that
    one does. -/
theorem not_qthm_star73_84_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (symHpChains R β κ) (symDesc (ᗡₖ ʻₖ R) fun γ => β =ₖ pʻκ ∪ₖ (γ −ₖ R̆ₖ ʻʻₖ pʻκ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls (symChains Λ̇ₖ taggedCls)))
      (qdescOut _ fun _ => qeqGivenL _ _)
    (qchainNull taggedCls (qoffSides _).1))
/-- The same for ✱73·841. -/
theorem not_qthm_star73_841_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (QF.and (symHpChains R β κ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => symHolds β
        𝐬𝐦ₖ γ) (symDesc (𝐃ₖ ʻₖ R) fun γ => symHolds β 𝐬𝐦ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls (symChains Λ̇ₖ taggedCls)))
    (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _))))
    (qcomp (qchainNull taggedCls (qoffSides _).1) (qput qnullOne.2.2)))
/-- The same for ✱73·85. -/
theorem not_qthm_star73_85_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => γ ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun γ
        => β ⊂ₖ γ)) (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => symHolds β 𝐬𝐦ₖ γ) (symDesc (𝐃ₖ ʻₖ R) fun γ => symHolds β
        𝐬𝐦ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
      (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _))))
    (qcomp (qcomp (qput qnullOne.2.2) (qsyl (qchainNull taggedCls (qoffSides _).1)
        (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))) (qoffSides _).1))
end CounterModels
end PM

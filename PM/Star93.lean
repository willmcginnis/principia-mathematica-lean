import PM.Star92
import PM.KindGenerations
/-!
  ✱93: inductive analysis of the field of a relation (1910 print, pp. 607–616; summary pp. 607–609, numbered items pp.
  609–616). The print has 61 numbered items: the definitions ✱93·01, ·02, ·021 and ·03 (p. 609) and 57 propositions,
  ✱93·1 to ✱93·56.

    ✱93·01    B = x̂P̂(x ∈ D'P − ᗡ'P)                        Df   (`QF.symB`, `𝐁ₖ`)
    ✱93·02    min_P = min(P) = x̂α̂(x ∈ α ∩ C'P − P̆''α)      Df   (`QF.symMin`, `𝐦𝐢𝐧ₖ P`)
    ✱93·021   max_P = max(P) = min(P̆)                       Df   (`QF.symMax`, `𝐦𝐚𝐱ₖ P`)
    ✱93·03    gen'P = min⃗_P''ᗡ''Potid'P                     Df   (`QF.symGen`, `𝐠𝐞𝐧ʻP`)

  What the number is for: B⃗'P, the terms with which the families of P begin, and the generations of P: for each T of
  Potid'P what is in ᗡ'T and not in ᗡ'(T | P). The first is B⃗'P, and if P is one-many the generation of T is T̆''B⃗'P
  (✱93·3). The terms of C'P that belong to no generation are those of p'ᗡ''Pot'P (✱93·274·275). ✱93·1 to ✱93·12 are
  "also used in the theory of series" (p. 609).

  All 57 are proved here. PM's S is `T` in Lean, where S names the system, and where S and T both occur PM's T is `U`.

  Types. P relates things of one kind k. B is a relation of things to relations, so that B'P and B⃗'P are descriptive
  functions of P, and min_P a relation of things to classes, so that min_P'α is one of α. T of ✱93·132 and ✱93·31 may
  relate things of another kind to those of P.

  Given. Some φ! gives B, min_P, max_P and gen'P whatever P is, since their formulas are extensional (`qextBeg`,
  `qgivenMin`). gen'P is a class, with the scope α ∈ gen'P for the description Potid'P. p'ᗡ''Pot'P is no such sign:
  Pot'P in it is a description with the proposition for its scope, as in ✱91.

  Conditions that PM does not print. 25 of the 57 have a premise, on 30 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱93·101, ·103, ·112, ·117, ·12, ·13, ·131, ·22, ·221, ·23, ·261, ·271, ·272, ·273, ·274, ·275, ·412, ·431 and
    ·55.
  - On T: ✱93·31.
  - On P and T: ✱93·132.
  - On P and α: ✱93·111, ·113, ·116 and ·118.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 32
  ask no such thing of their letters. Without the premises on any of its letters none of the 25 is a theorem for every
  Lean function in their place (the counter-models at the end, one for each of the 30 letters). For relations between
  terms and classes of terms each of the premises is a theorem; three such cases are in `check_star93_terms`.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In min⃗_P'ᗡ'T, min⃗_P'ᗡ'(I ↾ C'P) and ι'B⃗'P the inner description has the scope of
  ✱30·02 (`QF.symFnVia`). In ῐ'(D'P − ᗡ'P) there are two, and they have the scope of the proposition.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The transcription numbers ✱93·12 and ✱93·2 as ✱92·12 and ✱92·2 and loses the ∼ in
  the Dem. of ✱93·27. Two statements are mended here, as in the second edition: ✱93·132 is false in the print
  (`check_star93_132_as_printed`), and ✱93·31 lacks a ᗡ'.
  Every line of the Dem.s was also read, once, for a line that is false or needs a hypothesis that is not printed.
  Beside the first line of the Dem. of ✱93·132, which drops the factor C'P, none was found. No program tried the
  lines.

  The ledger `data/star93_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q93_1` is ✱93·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k : Arg}
/-- ✱93·01 `B = x̂P̂(x ∈ D'P − ᗡ'P)` Df (p. 609): x begins P. B is a relation of things to relations of such things, so
    that B'P and B⃗'P are descriptive functions of P. D'P and ᗡ'P have the scope x ∈ D'P − ᗡ'P. -/
@[reducible] def symB : Sym V (.rel k (.rel k k)) := fun x P =>
  symDesc (symFn symDom P) fun α => symDesc (symFn symCdom P) fun β => symMem x (symDiff α β)
/-- ✱93·02 `min_P = min(P) = x̂α̂(x ∈ α ∩ C'P − P̆''α)` Df (p. 609): x is a member of α and of C'P, and no member of α
    precedes it. min_P is a relation of things to classes. C'P has the scope x ∈ α ∩ C'P − P̆''α. -/
@[reducible] def symMin (P : Sym V (.rel k k)) : Sym V (.rel k (.cls k)) := fun x α =>
  symDesc (symFn symField P) fun γ => symMem x (symDiff (symInter α γ) (symImg (symConv P) α))
/-- ✱93·021 `max_P = max(P) = min(P̆)` Df (p. 609). -/
@[reducible] def symMax (P : Sym V (.rel k k)) : Sym V (.rel k (.cls k)) := symMin (symConv P)
/-- ✱93·03 `gen'P = min⃗_P''ᗡ''Potid'P` Df (p. 609): the generations of P. The description Potid'P has the scope α ∈
    min⃗_P''ᗡ''Potid'P, for an α, so that gen'P is a class, as R_po is a relation (✱91·05). Where some φ! gives P,
    another scope would give an equivalent proposition. -/
@[reducible] def symGen (P : Sym V (.rel k k)) : Sym V (.cls (.cls k)) := fun α =>
  symPotid P fun lam => symMem α (symImg (symReferents (symMin P)) (symImg symCdom lam))
end QF
/-- `𝐁ₖ`, PM's B (✱93·01) -/
scoped notation "𝐁ₖ" => QF.symB
/-- `𝐦𝐢𝐧ₖ P`, PM's min(P) or min_P (✱93·02) -/
scoped prefix:max "𝐦𝐢𝐧ₖ" => QF.symMin
/-- `𝐦𝐚𝐱ₖ P`, PM's max(P) or max_P (✱93·021) -/
scoped prefix:max "𝐦𝐚𝐱ₖ" => QF.symMax
/-- `𝐠𝐞𝐧ʻP`, PM's gen'P (✱93·03) -/
scoped prefix:80 "𝐠𝐞𝐧ʻ" => QF.symGen
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l : Arg}

/-! ## ✱93·1 to ✱93·13: B, min_P and max_P -/
namespace QF
/-- D'P − ᗡ'P as a class, for the proofs: B⃗'P is it (✱93·101). -/
@[reducible] def symBegCls (P : Sym V (.rel k k)) : Sym V (.cls k) := symDiff (symDomCls P) (symCdomCls P)
/-- α ∩ C'P − P̆''α as a class, for the proofs: min⃗_P'α is it (✱93·111). -/
@[reducible] def symMinCls (P : Sym V (.rel k k)) (α : Sym V (.cls k)) : Sym V (.cls k) :=
  symDiff (α ∩ₖ symFldCls P) (P̆ₖ ʻʻₖ α)
end QF
/-- The class D'P − ᗡ'P is given for each P, and identical P have identical classes; -/
theorem qkfunBeg [Reducibility S] : KFun S (symBegCls : Sym V (.rel k k) → Sym V (.cls k)) :=
  qkfunDiff qkfunDom.2 qkfunCdom.2
/-- and so with α ∩ C'P − P̆''α as a function of α. -/
theorem qkfunMin [Reducibility S] (P : Sym V (.rel k k)) : KFun S (symMinCls P) :=
  qkfunDiff (qmapInterL _) (qmapImg P̆ₖ)
/-- xBP is x ∈ D'P − ᗡ'P, for the class, under H, if H implies that some φ! gives P. -/
theorem qbegUnder [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (hP : QThm S (imp H (symGiven P))) (x : Sym V k) :
    QThm S (imp H (iff (𝐁ₖ x P) (x ∈ₖ symBegCls P))) :=
  qrelDom.at2Under qrelCdom hP hP (G := fun α β => x ∈ₖ α −ₖ β) (fun δ => (qmapDiffL δ).ext (qextMemCls x))
    fun γ => (qmapDiffR γ).ext (qextMemCls x)
/-- x ∈ D'P − ᗡ'P is extensional in x and in P. -/
theorem qextBeg [Reducibility S] : (∀ P, Kind.Ext S (Arg.el k) fun x => (𝐁ₖ : Sym V (.rel k (.rel k k))) x P) ∧
    ∀ x, Kind.Ext S (Arg.el (.rel k k)) ((𝐁ₖ : Sym V (.rel k (.rel k k))) x) :=
  ⟨fun P => Kind.ext_desc (F := fun α x => symDesc (ᗡₖ ʻₖ P) fun β => x ∈ₖ α −ₖ β) _ fun _ =>
      Kind.ext_desc (F := fun β x => x ∈ₖ _ −ₖ β) _ fun _ => qextMem _,
    fun x P P' => qimpIffTrans (qbegUnder (qeqGivenL P P') x) (qimpIffTrans (qkfunBeg.ext (qextMemCls x) P P')
      (qimpIffSymm (qbegUnder (qeqGivenR P P') x)))⟩
/-- x ∈ α ∩ C'P − P̆''α is extensional in x and in α, -/
theorem qextMin [Reducibility S] (P : Sym V (.rel k k)) : (∀ α, Kind.Ext S (Arg.el k) fun x => (𝐦𝐢𝐧ₖ P) x α) ∧
    ∀ x, Kind.Ext S (Arg.el (.cls k)) ((𝐦𝐢𝐧ₖ P) x) :=
  ⟨fun α => Kind.ext_desc (F := fun γ x => x ∈ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α)) _ fun _ => qextMem _,
    fun x => Kind.ext_desc (F := fun γ α => x ∈ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α)) _ fun _ =>
      (qmapDiff (qmapInterL _) (qmapImg P̆ₖ)).ext (qextMemCls x)⟩
/-- so that some φ! gives min_P, whatever P is. -/
theorem qgivenMin [Reducibility S] (P : Sym V (.rel k k)) : QThm S (symGiven (𝐦𝐢𝐧ₖ P)) :=
  qgivenRel (qextMin P).1 (qextMin P).2
/-- ✱93·1 `⊢ : xBP . ≡ . x ∈ D'P − ᗡ'P` [✱21·3 . (✱93·01)] The hint. -/
theorem q93_1 [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) :
    QThm S (iff (symHolds x 𝐁ₖ P) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => x ∈ₖ α −ₖ β)) :=
  qsymHoldsAny (ψ := 𝐁ₖ) qextBeg.1 qextBeg.2 (qcomp (qdescOut (𝐃ₖ ʻₖ P) fun _ => qdescOut (ᗡₖ ʻₖ P) fun _ =>
    qmemGiven x _) (qdomGiven P _))
/-- xBP . ≡ . x ∈ D'P − ᗡ'P, for the class, for any x and P. -/
theorem qbegAt [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) :
    QThm S (iff (symHolds x 𝐁ₖ P) (x ∈ₖ symBegCls P)) :=
  qiffOfBoth (qholdsRight _ _ _) (qdomOut (qsyl (qiffMp (qsym22_32 _ _ x)) (QL.t3_26 _ _)) fun _ =>
    qsyl (QL.t3_27 _ _) (qholdsGivenM _ _ _)) (qimpIffTransL (q93_1 x P) (qbegUnder (QL.t2_08 _) x))
/-- B⃗ belongs to D'P − ᗡ'P as a function of P, so that B⃗'P is that class if some φ! gives P (`KRel.is`). -/
theorem qrelBeg [Reducibility S] : KRel S (𝐁ₖ⃗ₖ : Sym V (.rel (.cls k) (.rel k k))) symBegCls :=
  (qrelReferents 𝐁ₖ).congr qkfunBeg fun P => qsymEqI ((qkfunReferents _).1 P) (qkfunBeg.1 P) fun _ =>
    qiffTrans (qmemReferents 𝐁ₖ _ P) (qbegAt _ P)
/-- ✱93·101 `⊢ . B⃗'P = D'P − ᗡ'P` [✱93·1 . ✱32·18] The class of the definition, put for B⃗'P (`qrelBeg`). P has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star93_101_without_given`). -/
theorem q93_101 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => symDesc (ᗡₖ ʻₖ P) fun γ => α =ₖ β −ₖ γ) :=
  QThm.mp ((Arg.isKind _).reflX (qkfunBeg.1 P)) (qiffMpr ((qrelBeg.is hP).at3 (qrelDom.is hP) (qrelCdom.is hP) (G :=
    fun α β γ => α =ₖ β −ₖ γ)
    (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ γ => (qmapDiffL γ).ext (Kind.ext_eqR (Arg.isKind _) _))
    fun _ β => (qmapDiffR β).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱93·102 `⊢ : x = B'P . ≡ . x = ῐ'(D'P − ᗡ'P) . ≡ . D'P − ᗡ'P ∈ 1 . x ∈ D'P − ᗡ'P` [✱93·101 . ✱53·4] From ✱53·4 at
    the class D'P − ᗡ'P (`qrelBeg`). That some φ! gives P follows from either side. -/
theorem q93_102 [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) :
    QThm S (QF.and (iff (symDesc (𝐁ₖ ʻₖ P) fun z => x =ₖ z) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
      fun β => symDesc (ιₖ̆ₖ ʻₖ (α −ₖ β)) fun z => x =ₖ z)) (iff (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
      fun β => symDesc (ιₖ̆ₖ ʻₖ (α −ₖ β)) fun z => x =ₖ z) (QF.and (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α −ₖ β ∈ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => x ∈ₖ α −ₖ β)))) :=
  have g := QL.t2_08 (S := S) (symGiven P)
  have h := QThm.mp (q53_4 (S := S) x 𝐁ₖ P) (QL.t3_26 _ _)
  have a := qiffOfBoth (qsyl (Kind.descE _) (qfnGiven 𝐁ₖ P)) (qsyl (QL.t3_26 _ _) (qdomGiven P _))
    (qimpIffTransL (QThm.mp h (QL.t3_26 _ _)) (Kind.qimpAndIffCongr
      (qimpIffTrans (qrelBeg.atUnder g (qextMem 𝟏ₖ)) (qimpIffSymm (qrelDom.at2Under qrelCdom g g
        (G := fun α β => α −ₖ β ∈ₖ 𝟏ₖ) (fun β => (qmapDiffL β).ext (qextMem _))
        fun α => (qmapDiffR α).ext (qextMem _))))
      (qimpIffTrans (qrelBeg.atUnder g (qextMemCls x)) (qimpIffSymm (qbegUnder g x)))))
  have e := qextDescArg (S := S) ιₖ̆ₖ (G := fun _ z => x =ₖ z) fun _ => Kind.ext_const _
  have b := qiffOfBoth (qsyl (QL.t3_26 _ _) (qdomGiven P _)) (qdomGiven P _)
    (qimpIffTrans (qimpIffTransL (qiffTrans (qiffSymm a) (qiffTrans (QThm.mp h (QL.t3_26 _ _))
      (QThm.mp h (QL.t3_27 _ _)))) (qdescIffUnder (G' := fun β => β =ₖ symBegCls P) _
        fun _ => qrelBeg.atUnder g (Kind.ext_eqR (Arg.isKind _) _)))
      (qimpIffTransL (qiffTrans (qdescIff (G := fun β => β =ₖ symBegCls P) _
        fun _ => qsym13_16 _ _) (qiotaInv (symBegCls P) x))
        (qimpIffSymm (qrelDom.at2Under qrelCdom g g
          (G := fun α β => symDesc (ιₖ̆ₖ ʻₖ (α −ₖ β)) fun z => x =ₖ z)
          (fun β => (qmapDiffL β).ext e) fun α => (qmapDiffR α).ext e))))
  qandI (qiffTrans a b) (qiffSymm b)
/-- ✱93·103 `⊢ . B⃗'P = C'P − ᗡ'P`. PM's Dem. Shown for the classes: C'P is D'P ∪ ᗡ'P by ✱33·16, and the second term
    falls away (`qsumDiff`). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_103_without_given`). -/
theorem q93_103 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => symDesc (ᗡₖ ʻₖ P) fun γ => α =ₖ β −ₖ γ) :=
  QThm.mp (qsymEqSymm (qsymEqTrans ((qmapDiffL _).put (qsym33_16 P)) (qsumDiff _ _)))
    (qiffMpr ((qrelBeg.is hP).at3 (qrelField.is hP) (qrelCdom.is hP) (G := fun α β γ => α =ₖ β −ₖ γ)
      (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ γ => (qmapDiffL γ).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ β => (qmapDiffR β).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱93·104 `⊢ : xBR . ⊃ . R⃗_✱'x = ι'x . R⃗_po'x = Λ`. PM's Dem. That x ∈ D'R and x ∼∈ ᗡ'R comes from xBR (`qbegAt`).
    The last step of R_✱ and that of R_po (`qancLast`, `qrpoLast`) then show that nothing but x leads to x, for
    ✱91·504·542. -/
theorem q93_104 [Reducibility S] (x : Sym V k) (R : Sym V (.rel k k)) :
    QThm S (imp (symHolds x 𝐁ₖ R) (QF.and (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun α => α =ₖ Λₖ))) :=
  have b := qiffMp (qbegAt (S := S) x R)
  have g := qholdsLeft (S := S) x 𝐁ₖ R
  have f := qsubTake (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qmeetL b)
  have n := qlessNot b
  qcomp (qmprIff (qsymEqH ((qkfunReferents _).1 _) (qkfunUnit.1 x) fun _ =>
      qimpIffTransL (qmemReferents _ _ _) (qimpIffTransR (qiffIn
        (qrJoinOut (qrEqTake (qput (qancLast R)) (QL.t3_27 _ _))
          (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (q50_1 _ _)))
          (qprodOut (QL.t3_27 _ _) fun _ => qclash (qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
            (qweak (qweak (qweak n)))))
        (qextPut (G := fun y => symHolds y R✱ₖ x) (qextHoldsL _ _) (QL.t3_27 _ _) (qweak (qancSelf f))))
          (qiffSymm (qmemUnit _ _))))
      ((qrelReferents R✱ₖ).at2Under qrelIota g g (G := symEq)
        (Kind.ext_eqL (Arg.isKind _)) (Kind.ext_eqR (Arg.isKind _))))
    (qmprIff (qsyl (q10_11_21 fun _ => qrefute
      (qprodOut (qrEqTake (qput (qrpoLast R)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _))))
        fun _ => qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak n))
      (qiffMp (qsym24_15 ((qkfunReferents _).1 _))))
      ((qrelReferents R₍ₚₒ₎ₖ).atUnder g (Kind.ext_eqL (Arg.isKind _) Λₖ)))
/-- ✱93·11 `⊢ : x min_P α . ≡ . x ∈ α ∩ C'P − P̆''α` [(✱93·02)] The hint. -/
theorem q93_11 [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (symHolds x (𝐦𝐢𝐧ₖ P) α) (symDesc (𝐂ₖ ʻₖ P) fun γ => x ∈ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α))) :=
  qsymHoldsAny (ψ := 𝐦𝐢𝐧ₖ P) (qextMin P).1 (qextMin P).2 (qdescOut (𝐂ₖ ʻₖ P) fun _ => qcomp (qmemGiven x _)
    (qsyl (qsyl (qiffMp (qsym22_32 _ _ x)) (QL.t3_26 _ _)) (qsyl (qsyl (qiffMp (qsym22_33 _ _ x)) (QL.t3_26 _ _))
      (qmemGivenR x α))))
/-- x min_P α . ≡ . x ∈ α ∩ C'P − P̆''α, for the class, for any x, P and α. -/
theorem qminAt [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (symHolds x (𝐦𝐢𝐧ₖ P) α) (x ∈ₖ symMinCls P α)) :=
  qiffOfBoth (qsyl (qiffMp (q93_11 x P α)) (qfieldGiven P _)) (qsyl (qsyl (qsyl (qsyl (qiffMp (qsym22_32 _ _ x))
      (QL.t3_26 _ _)) (qiffMp (qsym22_33 _ _ x))) (QL.t3_27 _ _)) (qsyl (qiffMpr (qinField P x)) (qfieldGiven P _)))
    (qimpIffTransL (q93_11 x P α) (qrelField.atUnder (QL.t2_08 _)
      ((KMap.comp (qmapDiffL _) (qmapInterR α)).ext (qextMemCls x))))
/-- min⃗_P belongs to α ∩ C'P − P̆''α as a function of α, so that min⃗_P'α is that class if some φ! gives α. -/
theorem qrelMin [Reducibility S] (P : Sym V (.rel k k)) : KRel S (𝐦𝐢𝐧ₖ P)⃗ₖ (symMinCls P) :=
  (qrelReferents (𝐦𝐢𝐧ₖ P)).congr (qkfunMin P) fun α => qsymEqI ((qkfunReferents _).1 α) ((qkfunMin P).1 α) fun _ =>
    qiffTrans (qmemReferents (𝐦𝐢𝐧ₖ P) _ α) (qminAt _ P α)
/-- ✱93·111 `⊢ . min⃗_P'α = α ∩ C'P − P̆''α` [✱93·11 . ✱32·18] The class of the definition, put for min⃗_P'α
    (`qrelMin`). P and α have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star93_111_without_given_P`, `not_qthm_star93_111_without_given_α`). -/
theorem q93_111 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (((𝐦𝐢𝐧ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β =ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α)) :=
  QThm.mp ((Arg.isKind _).reflX ((qkfunMin P).1 α)) (qiffMpr (((qrelMin P).is hα).at2 (qrelField.is hP)
    (G := fun β γ => β =ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α)) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => (KMap.comp (qmapDiffL _) (qmapInterR α)).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- For any P the minima of its domain and of its field are its beginnings, for the classes. -/
theorem qminBeg [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (symMinCls P (symDomCls P) =ₖ symBegCls P) ∧ QThm S (symMinCls P (symFldCls P) =ₖ symBegCls P) :=
  have d := QThm.mp (qsym33_161 (S := S) P) (QL.t3_26 _ _)
  have e := QThm.mp d (qmpIff (QL.t2_08 _) (qsym22_621 _ (qput (qkfunDom.1 _))))
  have c := QThm.mp (qsym22_42 (S := S) (symFldCls P)) (qmpIff (QL.t2_08 _) (qsym22_621 _ (qput (qkfunField.1 _))))
  have i := QThm.mp (QThm.mp d (qiffMp (QThm.mp (qsym33_21 P) (qextSubL _ _ _))))
    (qsym37_27 P̆ₖ (QL.t2_08 _))
  ⟨qsymEqTrans ((qmapDiffL _).put e) ((qmapDiffR _).put (qsym37_25c P)),
    qsymEqTrans ((qmapDiffL _).put c) (qsymEqTrans ((qmapDiffR _).put (qsymEqTrans i (qsym33_2 P)))
      (qsymEqTrans ((qmapDiffL _).put (qsym33_16 P)) (qsumDiff _ _)))⟩
/-- ✱93·112 `⊢ . B⃗'P = min⃗_P'D'P = min⃗_P'C'P`. PM's Dem. Shown for the classes: ᗡ'P is P̆''D'P and P̆''C'P by ✱37·25
    and ✱37·27. P has the premise that some φ! gives it, which PM does not print (`not_qthm_star93_112_without_given`).
    -/
theorem q93_112 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐃ₖ ʻₖ P))
      fun β => α =ₖ β) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐃ₖ ʻₖ P)) fun α => symDesc
      (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐂ₖ ʻₖ P)) fun β => α =ₖ β)) :=
  have d := (qrelMin P).via1 (qrelDom.is hP)
  have e := qminBeg (S := S) P
  qandI ((qrelBeg.is hP).eq d KMap.id KMap.id (qsymEqSymm e.1))
    (d.eq ((qrelMin P).via1 (qrelField.is hP)) KMap.id KMap.id (qsymEqTrans e.1 (qsymEqSymm e.2)))
/-- ✱93·113 `⊢ . min⃗_P'α ⊂ α ∩ C'P` [✱93·111] By dropping the last factor of the class (✱22·43). P and α have the
    premise that some φ! gives each, which PM does not print (`not_qthm_star93_113_without_given_P`,
    `not_qthm_star93_113_without_given_α`). -/
theorem q93_113 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (((𝐦𝐢𝐧ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β ⊂ₖ α ∩ₖ γ) :=
  QThm.mp (qsym22_43 _ _) (qiffMpr (((qrelMin P).is hα).at2 (qrelField.is hP)
    (G := fun β γ => β ⊂ₖ α ∩ₖ γ) (fun _ => qextSubL _) fun _ => (qmapInterR α).ext (qextSubR _)))
/-- ✱93·114 `⊢ . max_P = min(P̆)` [(✱93·021)] The hint. The definition itself. -/
theorem q93_114 [Reducibility S] (P : Sym V (.rel k k)) : QThm S (𝐦𝐚𝐱ₖ P =ₖ 𝐦𝐢𝐧ₖ P̆ₖ) :=
  (Arg.isKind _).reflX (qgivenMin P̆ₖ)
/-- The minima of α for P̆ are α ∩ C'P − P''α for the classes, whatever α and P are. -/
theorem qmaxClass [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (symMinCls P̆ₖ α =ₖ (α ∩ₖ symFldCls P) −ₖ (P ʻʻₖ α)) :=
  have turn : QThm S (symFldCls P̆ₖ =ₖ symFldCls P) :=
    qsymEqI (qkfunField.1 _) (qkfunField.1 _) fun _ => qiffTrans (qsym33_132 _ _)
      (qiffTrans (q10_11_281 fun _ => qiffTrans (qorIffCongr (qsym31_11 P _ _) (qsym31_11 P _ _)) (QL.t4_31 _ _))
        (qiffSymm (qsym33_132 P _)))
  qsymEqTrans ((qmapDiffL _).put ((qmapInterR α).put turn)) ((qmapDiffR _).put (qimgConvTwice P α))
/-- ✱93·115 `⊢ : x max_P α . ≡ . x ∈ α ∩ C'P − P''α` [✱93·11·114] From the formula of min at P̆ (`qminAt`), P̆̆''α being
    P''α (`qmaxClass`). -/
theorem q93_115 [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (symHolds x (𝐦𝐚𝐱ₖ P) α) (symDesc (𝐂ₖ ʻₖ P) fun γ => x ∈ₖ (α ∩ₖ γ) −ₖ (P ʻʻₖ α))) :=
  have e := QThm.mp (qmaxClass (S := S) P α) (qextMemCls x _ _)
  qiffTrans (qiffTrans (qminAt x P̆ₖ α) e) (qiffSymm (qiffOfBoth (qfieldGiven P _)
    (qsyl (qmeetR (qmeetL (QL.t2_08 _))) (qsyl (qiffMpr (qinField P x)) (qfieldGiven P _)))
    (qrelField.atUnder (QL.t2_08 _) ((KMap.comp (qmapDiffL _) (qmapInterR α)).ext (qextMemCls x)))))
/-- ✱93·116 `⊢ . max⃗_P'α = α ∩ C'P − P''α` [✱93·115 . ✱32·18] The hint. As a class: max_P is min at P̆ (`qmaxClass`). P
    and α have the premise that some φ! gives each, which PM does not print (`not_qthm_star93_116_without_given_P`,
    `not_qthm_star93_116_without_given_α`). -/
theorem q93_116 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (((𝐦𝐚𝐱ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β =ₖ (α ∩ₖ γ) −ₖ (P ʻʻₖ α)) :=
  QThm.mp (qmaxClass P α) (qiffMpr (((qrelMin P̆ₖ).is hα).at2 (qrelField.is hP)
    (G := fun β γ => β =ₖ (α ∩ₖ γ) −ₖ (P ʻʻₖ α)) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => (KMap.comp (qmapDiffL _) (qmapInterR α)).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱93·117 `⊢ . B⃗'P̆ = max⃗_P'ᗡ'P = max⃗_P'C'P` [✱93·112·114] The hint. The two identities for min at P̆ (`qminBeg`),
    with ✱33·2·21. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_117_without_given`). -/
theorem q93_117 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P))
      fun β => α =ₖ β) (symDesc (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P)) fun α => symDesc
      (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (𝐂ₖ ʻₖ P)) fun β => α =ₖ β)) :=
  have turn : QThm S (symFldCls P̆ₖ =ₖ symFldCls P) :=
    qsymEqI (qkfunField.1 _) (qkfunField.1 _) fun _ => qiffTrans (qsym33_132 _ _)
      (qiffTrans (q10_11_281 fun _ => qiffTrans (qorIffCongr (qsym31_11 P _ _) (qsym31_11 P _ _)) (QL.t4_31 _ _))
        (qiffSymm (qsym33_132 P _)))
  have d := (qrelMin P̆ₖ).via1 (qrelCdom.is hP)
  have e := qminBeg (S := S) P̆ₖ
  have a := qsymEqTrans (qsymEqSymm e.1) (KMap.put (qkfunMin P̆ₖ).2 (qsym33_2 P))
  have b := qsymEqTrans (qsymEqSymm e.2) (KMap.put (qkfunMin P̆ₖ).2 turn)
  qandI ((qrelBeg.is (qkfunConv.1 P)).eq d KMap.id KMap.id a)
    (d.eq ((qrelMin P̆ₖ).via1 (qrelField.is hP)) KMap.id KMap.id (qsymEqTrans (qsymEqSymm a) b))
/-- ✱93·118 `⊢ . max⃗_P'α ⊂ α ∩ C'P` [✱93·116] By dropping the last factor, as ✱93·113. P and α have the premise that
    some φ! gives each, which PM does not print (`not_qthm_star93_118_without_given_P`,
    `not_qthm_star93_118_without_given_α`). -/
theorem q93_118 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (((𝐦𝐚𝐱ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β ⊂ₖ α ∩ₖ γ) :=
  QThm.mp (QThm.mp (qsym22_43 _ _) (qiffMpr (QThm.mp (qmaxClass P α) (qextSubL _ _ _))))
    (qiffMpr (((qrelMin P̆ₖ).is hα).at2 (qrelField.is hP)
      (G := fun β γ => β ⊂ₖ α ∩ₖ γ) (fun _ => qextSubL _) fun _ => (qmapInterR α).ext (qextSubR _)))
/-- ✱93·12 `⊢ . B⃗'P̆ = ᗡ'P − D'P = C'P − D'P` [✱93·101·103 . ✱33·2·21·22] The hint. For the classes, with ✱33·2·21; C'P
    for ᗡ'P by ✱33·16. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_12_without_given`). -/
theorem q93_12 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (ᗡₖ ʻₖ P) fun β => symDesc (𝐃ₖ ʻₖ P)
      fun γ => α =ₖ β −ₖ γ) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => symDesc (𝐂ₖ ʻₖ P)
      fun γ => symDesc (𝐃ₖ ʻₖ P) fun δ => α −ₖ β =ₖ γ −ₖ δ)) :=
  have e := qsymEqTrans ((qmapDiffL _).put (qsym33_2 (S := S) P))
    ((qmapDiffR _).put (qsymEqSymm (qsym33_21 P)))
  have f := qsymEqTrans ((qmapDiffL (symDomCls P)).put
    (qsymEqTrans (qsym33_16 (S := S) P) (qsym22_57 _ _))) (qsumDiff _ _)
  have d := qrelDom.is hP
  have c := qrelCdom.is hP
  qandI (QThm.mp e (qiffMpr ((qrelBeg.is (qkfunConv.1 P)).at3 c d (G := fun α β γ => α =ₖ β −ₖ γ)
      (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ γ => (qmapDiffL γ).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ β => (qmapDiffR β).ext (Kind.ext_eqR (Arg.isKind _) _))))
    (QThm.mp (qsymEqSymm f) (qiffMpr (qiffTrans (qdescIff _ fun χ => qdescIff _ fun θ =>
      (qrelField.is hP).at2 d (G := fun γ δ => symDiff (Arg.app (.cls k) χ) (Arg.app (.cls k) θ) =ₖ γ −ₖ δ)
        (fun δ => (qmapDiffL δ).ext (Kind.ext_eqR (Arg.isKind _) _))
        fun γ => (qmapDiffR γ).ext (Kind.ext_eqR (Arg.isKind _) _))
      (c.at2 d (G := fun α β => α −ₖ β =ₖ symDiff (symFldCls P) (symDomCls P))
        (fun β => (qmapDiffL β).ext (Kind.ext_eqL (Arg.isKind _) _))
        fun α => (qmapDiffR α).ext (Kind.ext_eqL (Arg.isKind _) _)))))
/-- For every P the minima of the converse domain of I ↾ C'P are the beginnings of P, for the classes. -/
theorem qminFirst [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (symMinCls P (symCdomCls (𝐈ₖ ↾ₖ symFldCls P)) =ₖ symBegCls P) :=
  qsymEqTrans (KMap.put (qkfunMin P).2 (qsymEqTrans (KMap.put qkfunCdom.2 (qsymEqSymm (qlimIdent _)))
    (qdomLimIdent (qkfunField.1 P)).2)) (qminBeg P).2
/-- ✱93·13 `⊢ . min⃗_P'ᗡ'(I ↾ C'P) = B⃗'P` [✱50·5·52 . ✱93·112] The hint. ᗡ'(I ↾ C'P) is C'P (`qdomLimIdent`), and then
    ✱93·112 for the class (`qminBeg`). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_13_without_given`). -/
theorem q93_13 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (symFnVia ᗡₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ P)))
      fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ β) :=
  ((qrelMin P).via1 (qrelCdom.via qkfunLimIdent (qrelField.is hP))).eq (qrelBeg.is hP)
    KMap.id KMap.id (qminFirst P)

/-! ## ✱93·131 to ✱93·275: gen'P -/
/-- ✱93·131 `⊢ . min⃗_P'ᗡ'P = ᗡ'P − ᗡ'P²`. PM's Dem. The factor C'P falls away by ✱33·161 and ✱22·621, and P̆''ᗡ'P is
    ᗡ'P² by ✱37·32. P² is P | P (✱34·02). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_131_without_given`). -/
theorem q93_131 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P)) fun α => symDesc (ᗡₖ ʻₖ P) fun β => symDesc
      (ᗡₖ ʻₖ (P ❘ₖ P)) fun γ => α =ₖ β −ₖ γ) :=
  have c := qrelCdom.is hP
  have e := QThm.mp (QThm.mp (qsym33_161 (S := S) P) (QL.t3_27 _ _)) (qmpIff (QL.t2_08 _) (qsym22_621 _ (qput c.given)))
  QThm.mp (qsymEqTrans ((qmapDiffL _).put e) ((qmapDiffR _).put (qsymEqSymm (qsym37_32c P P))))
    (qiffMpr (((qrelMin P).via1 c).at3 c (qrelCdom.is (qgivenRProd P P)) (G := fun α β γ => α =ₖ β −ₖ γ)
      (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ γ => (qmapDiffL γ).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ β => (qmapDiffR β).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- min⃗_P'ᗡ'T = C'P ∩ ᗡ'T − ᗡ'(T | P) for the classes (✱93·132), for any P and T. -/
theorem qminCdom [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel l k)) :
    QThm S (symMinCls P (symCdomCls T) =ₖ (symFldCls P ∩ₖ symCdomCls T) −ₖ (symCdomCls (T ❘ₖ P))) :=
  qsymEqTrans ((qmapDiffL _).put (qsym22_51 _ _)) ((qmapDiffR _).put (qsymEqSymm (qsym37_32c T P)))
/-- ✱93·132 `⊢ . min⃗_P'ᗡ'T = C'P ∩ ᗡ'T − ᗡ'(T | P)`. P̆''ᗡ'T is ᗡ'(T | P) by ✱37·32 (`qminCdom`). The print (p. 611)
    lacks the factor C'P. It is false then, as for P = Λ̇ and T = I: `check_star93_132_as_printed`. The second edition
    has the factor (p. 582). P and T have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star93_132_without_given_P`, `not_qthm_star93_132_without_given_T`). -/
theorem q93_132 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {T : Sym V (.rel l k)} (hT : QThm S (symGiven T)) :
    QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => symDesc
      (ᗡₖ ʻₖ T) fun γ => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun δ => α =ₖ (β ∩ₖ γ) −ₖ δ) :=
  QThm.mp (qminCdom P T) (qiffMpr (qiffTrans (((qrelMin P).via1 (qrelCdom.is hT)).at (G := fun α => symDesc (𝐂ₖ ʻₖ P)
      fun β => symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun δ => α =ₖ (β ∩ₖ γ) −ₖ δ)
      (Kind.ext_desc (F := fun β α => symDesc (ᗡₖ ʻₖ T) fun γ => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun δ => α =ₖ (β ∩ₖ γ) −ₖ δ)
        _ fun _ => Kind.ext_desc (F := fun γ α => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun δ => α =ₖ (_ ∩ₖ γ) −ₖ δ) _ fun _ =>
          Kind.ext_desc (F := fun δ α => α =ₖ (_ ∩ₖ _) −ₖ δ) _ fun _ => Kind.ext_eqL (Arg.isKind _) _))
    ((qrelField.is hP).at3 (qrelCdom.is hT) (qrelCdom.is (qgivenRProd T P))
      (G := fun β γ δ => symMinCls P (symCdomCls T) =ₖ (β ∩ₖ γ) −ₖ δ)
      (fun _ δ => (KMap.comp (qmapDiffL δ) (qmapInterL _)).ext (Kind.ext_eqR (Arg.isKind _) _))
      (fun _ δ => (KMap.comp (qmapDiffL δ) (qmapInterR _)).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ _ => (qmapDiffR _).ext (Kind.ext_eqR (Arg.isKind _) _))))
/-- (∃T) . T ∈ Potid'P . α = min⃗_P'ᗡ'T gives α ∈ gen'P and back, for the classes that the two descriptive functions
    are, for any P and α. -/
theorem qgenAt [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) : QThm S (iff (α ∈ₖ 𝐠𝐞𝐧ʻP)
    (symEx fun T => QF.and (symPotid P fun lam => T ∈ₖ lam) (α =ₖ symMinCls P (symCdomCls T)))) :=
  qiffTrans (qsymMem (Kind.ext_desc (F := fun lam α => α ∈ₖ (𝐦𝐢𝐧ₖ P)⃗ₖ ʻʻₖ ᗡₖ ʻʻₖ lam) _ fun _ => qextMem _)
      (qdescOut _ fun _ => qmemGiven α _))
    (qiffOfBoth (qpotidGiven P fun lam => α ∈ₖ (𝐦𝐢𝐧ₖ P)⃗ₖ ʻʻₖ ᗡₖ ʻʻₖ lam) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _
      _) (qpotidGiven P _)) (qiffMp (q10_23 _ _)))
      (qimpIffTrans (qimpIffTransR (qpotidUnder (QL.t2_08 _) (G := fun lam => α ∈ₖ (𝐦𝐢𝐧ₖ P)⃗ₖ ʻʻₖ ᗡₖ ʻʻₖ lam)
          ((KMap.comp (qmapImg _) (qmapImg ᗡₖ)).ext (qextMemCls α)))
        (qiffTrans ((qrelMin P).mem α _) (qrelCdom.exImg (symPotidCls P) (G := fun β => α =ₖ symMinCls P β)
          ((qkfunMin P).ext (Kind.ext_eqR (Arg.isKind _) α)))))
        (Kind.qimpEx fun φ => qsyl (qimpIffSymm (qpotidUnder (QL.t2_08 _) (qextMemCls (Arg.app (.rel k k) φ))))
          (QL.t4_36 _ _ _))))
/-- ✱93·2 `⊢ : α ∈ gen'P . ≡ . (∃T) . T ∈ Potid'P . α = min⃗_P'ᗡ'T` [✱37·67 . (✱93·03)] The hint. The members of gen'P
    are read off with the scope of its definition (`qgenAt`). -/
theorem q93_2 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝐠𝐞𝐧ʻP) (symEx fun T => QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun β => α =ₖ β))) :=
  qiffTrans (qgenAt P α) (q10_11_281 fun _ => qandCongrR _ (qiffSymm (((qrelMin P).via1 (qrelCdom.is
    ((Arg.isKind _).red_p _))).at (Kind.ext_eqR (Arg.isKind _) α))))
/-- If H gives T ∈ Potid'P, its generation is ᗡ'T − ᗡ'(T | P) under H, for the classes. -/
theorem qminPower [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)}
    (h : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symMinCls P (symCdomCls T) =ₖ symDiff (symCdomCls T) (symCdomCls (T ❘ₖ P)))) :=
  have s := qsubTrans (qput (QThm.mp (qsym33_161 T) (QL.t3_27 _ _))) (qpotidField h)
  qeqTransUnder (qput (qminCdom P T)) (qsyl (qeqTransUnder (qput (qsym22_51 _ _))
    (qmpIff s (qsym22_621 _ (qput (qkfunCdom.1 T))))) (qmapDiffL _ _ _))
/-- ✱93·21 `⊢ : α ∈ gen'P . ≡ . (∃T) . T ∈ Potid'P . α = ᗡ'T − ᗡ'(T | P)` [✱93·2·132] The hint. ᗡ'T is in C'P for a T of
    Potid'P (`qpotidField`), so that the factor C'P in the class of ✱93·132 falls away. -/
theorem q93_21 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝐠𝐞𝐧ʻP) (symEx fun T => QF.and (symPotid P fun lam => T ∈ₖ lam) (symDesc (ᗡₖ ʻₖ T)
      fun β => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun γ => α =ₖ β −ₖ γ))) :=
  qiffTrans (qgenAt P α) (q10_11_281 fun τ =>
    let T := Arg.app (.rel k k) τ
    QThm.mp (qimpIffTrans (qsyl (qminPower (S := S) (P := P) (T := T) (QL.t2_08 _))
      (Kind.ext_eqR (Arg.isKind _) α _ _)) (qput (qiffSymm ((qrelCdom.is ((Arg.isKind _).red_p τ)).at2
        (qrelCdom.is (qgivenRProd T P)) (G := fun β γ => α =ₖ β −ₖ γ)
        (fun γ => (qmapDiffL γ).ext (Kind.ext_eqR (Arg.isKind _) α))
        fun β => (qmapDiffR β).ext (Kind.ext_eqR (Arg.isKind _) α))))) (qiffMp (QL.t5_32 _ _ _)))
/-- Under H, if T belongs to Potid'P and α is the class of minima of ᗡ'T, α is a generation of P. -/
theorem qgenIn [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {α : Sym V (.cls k)}
    (h : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam)))
    (e : QThm S (imp H (α =ₖ symMinCls P (symCdomCls T)))) : QThm S (imp H (α ∈ₖ 𝐠𝐞𝐧ʻP)) :=
  qsyl (qexIn (G := fun T => QF.and (symPotid P fun lam => T ∈ₖ lam) (α =ₖ symMinCls P (symCdomCls T)))
    (Kind.ext_and (Kind.ext_desc (F := fun lam T => T ∈ₖ lam) _ fun _ => qextMem _)
      (qkfunCdom.ext ((qkfunMin P).ext (Kind.ext_eqR (Arg.isKind _) α))))
    (qsyl (qpotidOut h) (qholdsLeft _ _ _)) (qcomp h e)) (qiffMpr (qgenAt P α))
/-- If H implies some φ! gives P, H implies that I ↾ C'P belongs to Potid'P. -/
theorem qgenZero [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (g : QThm S (imp H (symGiven P))) :
    QThm S (imp H (symPotid P fun lam => 𝐈ₖ ↾ₖ symFldCls P ∈ₖ lam)) :=
  qpotidIn g (qput (QThm.mp (qkfunLimIdent.1 _) (qancSelf (qfieldAll (qrelProdR P) _))))
/-- If H implies some φ! gives P, the class of its beginnings is a generation under H. -/
theorem qgenBeg [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (g : QThm S (imp H (symGiven P))) :
    QThm S (imp H (symBegCls P ∈ₖ 𝐠𝐞𝐧ʻP)) :=
  qgenIn (qgenZero g) (qput (qsymEqSymm (qminFirst P)))
/-- ✱93·22 `⊢ . B⃗'P ∈ gen'P` [✱93·2·13 . ✱91·35] The hint. I ↾ C'P is a member of Potid'P (`qgenZero`), and `qminFirst`
    is ✱93·13 for the class. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_22_without_given`). -/
theorem q93_22 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => α ∈ₖ 𝐠𝐞𝐧ʻP) :=
  QThm.mp (QThm.mp hP (qgenBeg (QL.t2_08 _))) (qiffMpr ((qrelBeg.is hP).at (qextMem _)))
/-- ✱93·221 `⊢ . ᗡ'P − ᗡ'P² ∈ gen'P` [✱93·2·131 . ✱91·351·23] The hint. P is a member of Potid'P by ✱91·351, and
    `qminPower` is the class form of ✱93·21. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_221_without_given`). -/
theorem q93_221 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ (P ❘ₖ P)) fun β => α −ₖ β ∈ₖ 𝐠𝐞𝐧ʻP) :=
  have h := qpotToId (S := S) (QL.t2_08 (symPot P fun lam => P ∈ₖ lam))
  have c := qrelCdom.is hP
  QThm.mp (QThm.mp (q91_351 hP) (qgenIn h (qturnUnder (qminPower h))))
    (qiffMpr (c.at2 (qrelCdom.is (qgivenRProd P P)) (G := fun α β => α −ₖ β ∈ₖ 𝐠𝐞𝐧ʻP)
      (fun β => (qmapDiffL β).ext (qextMem _)) fun α => (qmapDiffR α).ext (qextMem _)))
/-- Some φ! gives gen'P for any P. -/
theorem qgivenGen [Reducibility S] (P : Sym V (.rel k k)) : QThm S (symGiven (𝐠𝐞𝐧ʻP)) :=
  Arg.given_of_ext (Kind.ext_desc (F := fun lam α => α ∈ₖ (𝐦𝐢𝐧ₖ P)⃗ₖ ʻʻₖ ᗡₖ ʻʻₖ lam) _ fun _ => qextMem _)
/-- ✱93·23 `⊢ . gen'P = ι'B⃗'P ∪ min⃗_P''ᗡ''Pot'P`. PM's Dem. By ✱91·23, the image of a sum being the sum of the images
    (✱37·22). ✱53·31 is had for the class. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_23_without_given`). -/
theorem q93_23 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (symFnVia ιₖ (fun γ => γ) (𝐁ₖ⃗ₖ ʻₖ P)) fun κ => symPot P fun lam => 𝐠𝐞𝐧ʻP =ₖ κ ∪ₖ
      (𝐦𝐢𝐧ₖ P)⃗ₖ ʻʻₖ ᗡₖ ʻʻₖ lam) :=
  have single : ∀ {j m : Arg} {R : Sym V (.rel m j)} {F : Sym V j → Sym V m}, KRel S R F →
      ∀ {x}, QThm S (symGiven x) → QThm S (R ʻʻₖ symUnit x =ₖ symUnit (F x)) :=
    fun {_ _ R _} h {x} g => qsymEqTrans (QThm.mp g (qimgUnit _ (QL.t2_08 _)))
      (qsymEqI ((qkfunReferents _).1 x) (qkfunUnit.1 _) fun _ => qiffTrans (qmemReferents _ _ _)
        (qiffTrans (qiffI (h.half _ _) (qextPut (G := fun z => symHolds z R x)
          (qextHoldsL _ _) (QL.t2_08 _) (qput (QThm.mp g (h.here x))))) (qiffSymm (qmemUnit _ _))))
  let M := (𝐦𝐢𝐧ₖ P)⃗ₖ
  let I := 𝐈ₖ ↾ₖ symFldCls P
  have m := KMap.comp (S := S) (qmapImg M) (qmapImg ᗡₖ)
  have a : QThm S (𝐠𝐞𝐧ʻP =ₖ M ʻʻₖ ᗡₖ ʻʻₖ symPotidCls P) :=
    qsymEqI (qgivenGen P) (qsymGivenImg _ _) fun _ =>
      qiffTrans (qsymMem (Kind.ext_desc (F := fun lam α => α ∈ₖ M ʻʻₖ ᗡₖ ʻʻₖ lam) _ fun _ => qextMem _)
        (qdescOut _ fun _ => qmemGiven _ _)) ((qpotidIs hP).at (m.ext (qextMemCls _)))
  have b := QThm.mp (q91_23 hP) (qiffMp (qdescUnionAt (qpotidIs hP)
    (qrelIota.via qkfunLimIdent (qrelField.is hP)) (qpotIs hP) KMap.id))
  have c := qsymEqTrans ((qmapImg M).put (single qrelCdom (x := I) (qkfunLimIdent.1 _)))
    (qsymEqTrans (single (qrelMin P) (qkfunCdom.1 _)) (KMap.put qkfunUnit.2 (qminFirst P)))
  have d := qsymEqTrans (m.put b) (qsymEqTrans ((qmapImg M).put (qsym37_22 _ _ _))
    (qsymEqTrans (qsym37_22 M _ _) ((qmapUnionL _).put c)))
  QThm.mp (qsymEqTrans a d) (qiffMpr ((qrelIota.via1 (qrelBeg.is hP)).at2 (qpotIs hP)
    (G := fun κ lam => 𝐠𝐞𝐧ʻP =ₖ κ ∪ₖ M ʻʻₖ ᗡₖ ʻʻₖ lam)
    (fun _ => (qmapUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _))
    fun κ => ((qmapUnionR κ).comp m).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- If H gives T ∈ Potid'P and U = M | P | T, H gives ᗡ'U ⊂ P̆''ᗡ'T for the classes. -/
theorem qlaterCdom [Reducibility S] {H : QF V} {P T U M : Sym V (.rel k k)}
    (h : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) (e : QThm S (imp H (U =ₖ M ❘ₖ P ❘ₖ T))) :
    QThm S (imp H (symCdomCls U ⊂ₖ P̆ₖ ʻʻₖ symCdomCls T)) :=
  have d := qeqTransUnder e (qeqTransUnder (qput (qsym34_21 M P T))
    (qsyl (qsyl h (q91_3 P T)) (Double.symRProd.2.2 M _ _)))
  qsubTrans (qsubOfEq (qsyl d (qkfunCdom.2 _ _))) (qsubTrans (qput (qprodCdomIn _ _))
    (qsubOfEq (qput (qsym37_32c T P))))
/-- If H gives U and T, ᗡ'U ⊂ P̆''ᗡ'T is equivalent under H to its form with classes for every P. -/
theorem qgenSubAt [Reducibility S] {H : QF V} (P : Sym V (.rel k k)) {U T : Sym V (.rel k k)}
    (u : QThm S (imp H (symGiven U))) (t : QThm S (imp H (symGiven T))) :
    QThm S (imp H (iff (symDesc (ᗡₖ ʻₖ U) fun α => symDesc (ᗡₖ ʻₖ T) fun β => α ⊂ₖ P̆ₖ ʻʻₖ β)
      (symCdomCls U ⊂ₖ P̆ₖ ʻʻₖ symCdomCls T))) :=
  qrelCdom.at2Under qrelCdom u t (G := fun α β => α ⊂ₖ P̆ₖ ʻʻₖ β)
    (fun _ => qextSubL _) fun α => (qmapImg _).ext (qextSubR α)
/-- ✱93·231 `⊢ :. S, T ∈ Potid'P . S ≠ T . ⊃ : ᗡ'S ⊂ P̆''ᗡ'T . ∨ . ᗡ'T ⊂ P̆''ᗡ'S`. PM's Dem. For U = S | T and for T = S
    | U. The Dem. has ✱91·732 and ✱91·3. -/
theorem q93_231 [Reducibility S] (P : Sym V (.rel k k)) (T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam)) (T ≠ₖ U))
      (.or (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (ᗡₖ ʻₖ U) fun β => α ⊂ₖ P̆ₖ ʻʻₖ β) (symDesc (ᗡₖ ʻₖ U)
      fun α => symDesc (ᗡₖ ʻₖ T) fun β => α ⊂ₖ P̆ₖ ʻʻₖ β))) :=
  have h := q91_732 (S := S) P T U
  have p := qsyl (QL.t3_26 (S := S)
    (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam)) (T ≠ₖ U)) (QL.t3_26 _ _)
  have q := qsyl (QL.t3_26 (S := S)
    (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam)) (T ≠ₖ U)) (QL.t3_27 _ _)
  have a := qsyl (qpotidOut p) (qholdsLeft _ _ _)
  have b := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  qexOut h fun _ => qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    (qsyl (qmprIff (qlaterCdom (qweak (qweak p)) (QL.t3_27 _ _))
      (qgenSubAt P (qweak (qweak b)) (qweak (qweak a)))) (qorIn _ _))
    (qsyl (qmprIff (qlaterCdom (qweak (qweak q)) (QL.t3_27 _ _))
      (qgenSubAt P (qweak (qweak a)) (qweak (qweak b)))) (QL.t2_2 _ _))
/-- If H gives T, an extensional assertion about min⃗_P'ᗡ'T is equivalent under H to that about its class. -/
theorem qminUnder [Reducibility S] {H : QF V} (P : Sym V (.rel k k)) {T : Sym V (.rel l k)}
    (t : QThm S (imp H (symGiven T))) {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G) :
    QThm S (imp H (iff (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) G)
      (G (symMinCls P (symCdomCls T))))) :=
  qviaUnder (qrelMin P) (qcdomPut t (Kind.ext_eqL (Arg.isKind _) _) (qeqSelf (qput (qkfunCdom.1 T)))) hG
/-- If H gives T and U, disjointness of their minima for P is equivalent under H to its form with classes. -/
theorem qminMeetAt [Reducibility S] {H : QF V} (P : Sym V (.rel k k)) {T U : Sym V (.rel k k)}
    (t : QThm S (imp H (symGiven T))) (u : QThm S (imp H (symGiven U))) :
    QThm S (imp H (iff (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc
      (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ U)) fun β => α ∩ₖ β =ₖ Λₖ)
      (symMinCls P (symCdomCls T) ∩ₖ symMinCls P (symCdomCls U) =ₖ Λₖ))) :=
  qimpIffTrans (qdescIffUnder _ fun _ => qminUnder P u (qextInterEq _ _))
    (qminUnder P t (qextInterEqL _ _))
/-- If H implies α ⊂ P̆''β, the minima of α and β for P are disjoint under H. -/
theorem qminApart [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {α β : Sym V (.cls k)}
    (s : QThm S (imp H (α ⊂ₖ P̆ₖ ʻʻₖ β))) : QThm S (imp H (symMinCls P α ∩ₖ symMinCls P β =ₖ Λₖ)) :=
  qapartUnder fun _ => qrefute (qweak (qsubTake (qweak s) (qmeetL (qmeetL (QL.t3_27 _ _)))))
    (qlessNot (QL.t3_27 _ _))
/-- ✱93·24 `⊢ : S, T ∈ Potid'P . S ≠ T . ⊃ . min⃗_P'ᗡ'S ∩ min⃗_P'ᗡ'T = Λ`. PM's Dem. By ✱93·231: if ᗡ'S ⊂ ᗡ'(T | P), a
    common member would be in P̆''ᗡ'T (`qapartUnder`). -/
theorem q93_24 [Reducibility S] (P : Sym V (.rel k k)) (T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam)) (T ≠ₖ U))
      (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ)
      (fun γ => γ) (ᗡₖ ʻₖ U)) fun β => α ∩ₖ β =ₖ Λₖ)) :=
  have h := QL.t3_26 (S := S)
    (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam)) (T ≠ₖ U)
  have t := qsyl (qpotidOut (qsyl h (QL.t3_26 _ _))) (qholdsLeft _ _ _)
  have u := qsyl (qpotidOut (qsyl h (QL.t3_27 _ _))) (qholdsLeft _ _ _)
  qmprIff (qorOut (q93_231 P T U)
    (qminApart (qmpIff (QL.t3_27 _ _) (qweak (qgenSubAt P t u))))
    (qmeetTurn (qminApart (qmpIff (QL.t3_27 _ _) (qweak (qgenSubAt P u t)))))) (qminMeetAt P t u)
/-- ✱93·25 `⊢ . gen'P ∈ Cls² excl`. PM's Dem. From ✱93·24 and ✱84·1, two members of gen'P being put for the two T that
    give them. -/
theorem q93_25 [Reducibility S] (P : Sym V (.rel k k)) : QThm S (𝐠𝐞𝐧ʻP ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
  QThm.mp (q10_11 fun χ => q10_11 fun ψ =>
    let α := Arg.app (.cls k) χ
    let β := Arg.app (.cls k) ψ
    have h := QL.t3_26 (S := S) (QF.and (α ∈ₖ 𝐠𝐞𝐧ʻP) (β ∈ₖ 𝐠𝐞𝐧ʻP)) (α ≠ₖ β)
    qexOut (qsyl (qsyl h (QL.t3_26 _ _)) (qiffMp (qgenAt P α))) fun τ =>
      let T := Arg.app (.rel k k) τ
      have a := QL.t3_27 (S := S) _ (QF.and (symPotid P fun lam => T ∈ₖ lam) (α =ₖ symMinCls P (symCdomCls T)))
      qexOut (qweak (qsyl (qsyl h (QL.t3_27 _ _)) (qiffMp (qgenAt P β)))) fun σ =>
        let U := Arg.app (.rel k k) σ
        have b := QL.t3_27 (S := S) _ (QF.and (symPotid P fun lam => U ∈ₖ lam) (β =ₖ symMinCls P (symCdomCls U)))
        have t := qweak (qsyl a (QL.t3_26 _ _))
        have u := qsyl b (QL.t3_26 _ _)
        have e := qweak (qsyl a (QL.t3_27 _ _))
        have f := qsyl b (QL.t3_27 _ _)
        have n := qrefute (A := T =ₖ U) (qeqTransUnder (qweak e) (qeqTransUnder
          (qsyl (qsyl (QL.t3_27 _ _) (qkfunCdom.2 _ _)) ((qkfunMin P).2 _ _)) (qweak (qturnUnder f))))
          (qweak (qweak (qweak (QL.t3_27 _ _))))
        have d := qmpIff (qsyl (qcomp (qcomp t u) n) (q93_24 P T U))
          (qminMeetAt P (qput ((Arg.isKind _).red_p τ)) (qput ((Arg.isKind _).red_p σ)))
        qeqTransUnder (qsyl e (qmapInterL _ _ _)) (qeqTransUnder (qsyl f (qmapInterR _ _ _)) d))
    (qiffMpr (q84_1 (qgivenGen P)))
/-- If T belongs to Pot'P under H, then under H it is M | P for some M in Potid'P. -/
theorem qpotFactor [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)}
    (h : QThm S (imp H (symPot P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symEx fun M => QF.and (symPotid P fun lam => M ∈ₖ lam) (T =ₖ M ❘ₖ P))) :=
  qexOut (qsyl (qpotLeftImage h) (qiffMp ((qrelProdL P).mem T _))) fun τ =>
    let M := Arg.app (.rel k k) τ
    have p := qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qpotidUnder (qweak (qsyl h (qpotGiven P _))) (qextMemCls M))
    qsyl (qcomp p (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl p (q91_3 P M))))
      (q10_24 (fun σ => let U := Arg.app (.rel k k) σ
                       QF.and (symPotid P fun lam => U ∈ₖ lam) (T =ₖ U ❘ₖ P)) τ)
/-- ✱93·26 `⊢ : S, T ∈ Potid'P . T ∈ | S''Pot'P . ⊃ . min⃗_P'ᗡ'S ∩ min⃗_P'ᗡ'T = Λ`. PM's Dem. T | P = P | T by ✱91·3
    (`qpotFactor`), and P̆''ᗡ'T contains no member of the minimum (`qminApart`). -/
theorem q93_26 [Reducibility S] (P : Sym V (.rel k k)) (T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam))
      (symPot P fun lam => U ∈ₖ symProdR T ʻʻₖ lam)) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T))
      fun α => symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ U)) fun β => α ∩ₖ β =ₖ Λₖ)) :=
  have h := QL.t3_26 (S := S)
    (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam))
    (symPot P fun lam => U ∈ₖ symProdR T ʻʻₖ lam)
  have t := qsyl (qpotidOut (qsyl h (QL.t3_26 _ _))) (qholdsLeft _ _ _)
  have u := qsyl (qpotidOut (qsyl h (QL.t3_27 _ _))) (qholdsLeft _ _ _)
  have g := qsyl (qsyl h (QL.t3_26 _ _)) (qpotidGiven P _)
  have a := qmpIff (QL.t3_27 _ _) (qpotUnder g ((qmapImg (symProdR T)).ext (qextMemCls U)))
  qmprIff (qexOut (qsyl a (qiffMp ((qrelProdR T).mem U _))) fun σ =>
    let M := Arg.app (.rel k k) σ
    have p := qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qpotUnder (qweak g) (qextMemCls M))
    qexOut (qpotFactor p) fun _ => qmeetTurn (qminApart (qlaterCdom (qweak (qweak (qsyl h (QL.t3_26 _ _))))
      (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (Double.symRProd.2.1 _ _ T))))))
    (qminMeetAt P t u)
/-- If H gives x in the product of the converse domains of the powers of P and T ∈ Pot'P, then x ∈ ᗡ'T under H. -/
theorem qallPowTake [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {x : Sym V k}
    (m : QThm S (imp H (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P))) (t : QThm S (imp H (symPot P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (x ∈ₖ symCdomCls T)) :=
  qsyl (qcomp (qfunImgIn qrelCdom (qmpIff t (qpotUnder (qsyl t (qpotGiven P _)) (qextMemCls T)))) m)
    (q40_14 _ _ _)
/-- If H gives P and x in the product of the converse domains of its powers, then x ∈ ᗡ'P under H. -/
theorem qallPowBase [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {x : Sym V k}
    (g : QThm S (imp H (symGiven P))) (m : QThm S (imp H (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P))) :
    QThm S (imp H (x ∈ₖ symCdomCls P)) := qallPowTake m (qpotSelfUnder g)
/-- If H gives x in the product of the converse domains of the powers of P and T ∈ Potid'P, then x ∈ ᗡ'T under H. -/
theorem qallPowId [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {x : Sym V k}
    (m : QThm S (imp H (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P))) (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (x ∈ₖ symCdomCls T)) :=
  have i := qsymEqTrans (KMap.put (S := S) qkfunCdom.2 (qsymEqSymm (qlimIdent (symFldCls P))))
    (qdomLimIdent (qkfunField.1 P)).2
  have g := qsyl t (qpotidGiven P _)
  qorOut (qsyl (qpotidOut t) (qiffMp (q91_212 P T (qkfunLimIdent.1 _))))
    (qeqTakeR (qeqTransUnder (qsyl (QL.t3_27 _ _) (qkfunCdom.2 _ _)) (qput i))
      (qweak (qsubTake (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _))) (qallPowBase g m))))
    (qallPowTake (qweak m) (qpotIn (qextGet (G := fun Q => symHolds T P₍ₜₛ₎ₖ Q) (qextHoldsR _ _)
      (qweak (qlimAtField g (qput (qsym22_42 _))).2) (QL.t3_27 _ _))))
/-- ✱93·261 `⊢ . p'ᗡ''Pot'P = p'ᗡ''Potid'P . p'ᗡ''Pot'P ⊂ ᗡ'P`. PM's Dem. p'ᗡ''Potid'P is C'P ∩ p'ᗡ''Pot'P (✱91·212,
    ✱40·14), and ᗡ'P is one of the classes. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_261_without_given`). -/
theorem q93_261 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symPot P fun lam => symPotid P fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ)
      (symPot P fun lam => symDesc (ᗡₖ ʻₖ P) fun α => pʻᗡₖ ʻʻₖ lam ⊂ₖ α)) :=
  have a := qpotIs hP
  have b := qpotidIs hP
  have e := qsymEqI (S := S) (qgivenProduct (ᗡₖ ʻʻₖ symPotCls P)) (qgivenProduct (ᗡₖ ʻʻₖ symPotidCls P)) fun φ =>
    qiffI (qsyl (q10_11_21 fun _ => qded
        (qallPowId (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qiffMpr (b.at (qextMemCls _))))))
        (qiffMpr (qrelCdom.productAt _ φ)))
      (qsyl (q10_11_21 fun _ => qded (qsyl (qcomp (qfunImgIn qrelCdom
        (qsyl (qpotToId (qsyl (QL.t3_27 _ _) (qiffMpr (a.at (qextMemCls _)))))
          (qiffMp (b.at (qextMemCls _))))) (QL.t3_26 _ _)) (q40_14 _ _ _))) (qiffMpr (qrelCdom.productAt _ φ)))
  qandI (a.eq b (KMap.comp qproductCongr (qmapImg ᗡₖ)) (KMap.comp qproductCongr (qmapImg ᗡₖ)) e)
    (QThm.mp (q10_11 fun _ => qallPowBase (qput hP) (QL.t2_08 _))
      (qiffMpr (a.at2 (qrelCdom.is hP) (G := fun lam α => pʻᗡₖ ʻʻₖ lam ⊂ₖ α)
        (fun _ => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextSubL _)) fun _ => qextSubR _)))
/-- From x ∈ s'gen'P under H, infer C if it follows for every T in Potid'P with x in the minima of ᗡ'T under H. -/
theorem qgenSumOut [Reducibility S] {H C : QF V} {P : Sym V (.rel k k)} {x : Sym V k}
    (m : QThm S (imp H (x ∈ₖ sʻ𝐠𝐞𝐧ʻP))) (a : ∀ τ, QThm S (imp (QF.and H
      (QF.and (symPotid P fun lam => Arg.app (.rel k k) τ ∈ₖ lam)
        (x ∈ₖ symMinCls P (symCdomCls (Arg.app (.rel k k) τ))))) C)) : QThm S (imp H C) :=
  qexOut (qsyl m (qiffMp (q40_11 _ _))) fun _ =>
    qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qgenAt P _))) fun τ =>
      qsyl (qcomp (qweak (QL.t3_26 _ _)) (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qeqTake (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))) (a τ)
/-- If H gives x in ᗡ'T for every T in the class of powers of P and gives x, x lies in their product under H. -/
theorem qallPowIn [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {x : Sym V k}
    (g : QThm S (imp H (symGiven x))) (a : ∀ τ, QThm S (imp (QF.and H (Arg.app (.rel k k) τ ∈ₖ symPotCls P))
      (x ∈ₖ symCdomCls (Arg.app (.rel k k) τ)))) : QThm S (imp H (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P)) :=
  qmprIff (q10_11_21 fun τ => qded (a τ)) (qsyl g (qgivenImp
    (G := fun x => iff (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P) (symAll fun T => imp (T ∈ₖ symPotCls P) (x ∈ₖ symCdomCls T)))
    (Kind.ext_iff (qextMem _) (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) (qextMem _)))
    (qrelCdom.productAt _) x))
/-- ✱93·27 `⊢ :. x ∈ C'P . ⊃ : x ∼∈ s'gen'P . ≡ . x ∈ p'ᗡ''Pot'P`. PM's Dem. The induction is `qtsInd` on ᗡ'T, by which
    x is in every ᗡ'T if it is in no minimum. -/
theorem q93_27 [Reducibility S] (P : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ P) fun α => x ∈ₖ α) (iff (x ∼∈ₖ sʻ𝐠𝐞𝐧ʻP)
      (symPot P fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam))) :=
  have i := qsymEqTrans (KMap.put (S := S) qkfunCdom.2 (qsymEqSymm (qlimIdent (symFldCls P))))
    (qdomLimIdent (qkfunField.1 P)).2
  have g := qfieldGiven (S := S) P (fun α => x ∈ₖ α)
  have f := qmpIff (QL.t2_08 _) (qrelField.atUnder g (qextMemCls x))
  qimpIffTrans (qiffIn
    (qallPowIn (qweak (qsyl f (qmemGiven _ _))) fun τ =>
      let T := Arg.app (.rel k k) τ
      have t := qpotToId (qmprIff (QL.t3_27 _ _) (qpotUnder (qweak (qweak g)) (qextMemCls T)))
      qsyl (qtsInd (φ := fun U => QF.and (symHolds U P₍ₜₛ₎ₖ (𝐈ₖ ↾ₖ symFldCls P)) (x ∈ₖ symCdomCls U))
        (Kind.ext_and (qextHoldsL _ _) (qkfunCdom.ext (qextMemCls x))) (qpotidOut t)
        (fun _ =>
          have u := qpotidIn (qweak (qweak (qweak g))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_2 P _ _))
            (qsyl (qrefute (B := x ∈ₖ sʻ𝐠𝐞𝐧ʻP)
              (qsyl (qcomp (qgenIn (qweak u) (qweak (qturnUnder (qminPower u))))
                (qlessIn (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (QL.t3_27 _ _))) (q40_141 _ _ _))
              (qweak (qweak (qweak (QL.t3_27 _ _))))) (QL.t2_14 _)))
        (qcomp (qpotidOut (qgenZero (qweak (qweak g))))
          (qeqTakeR (qput i) (qweak (qweak f))))) (QL.t3_27 _ _))
    (qabsurd (qgenSumOut (QL.t3_27 _ _) fun _ =>
      qclash (qallPowTake (qweak (qweak (QL.t3_27 _ _))) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_28 P _)))
        (qlessNot (qeqTake (qminPower (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))))
    (qimpIffSymm (qpotUnder g ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextMemCls x))))
/-- If H gives P, its field less the sum of the generations is the product of the converse domains of its powers. -/
theorem qgenRest [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (g : QThm S (imp H (symGiven P))) :
    QThm S (imp H (symDiff (symFldCls P) (sʻ𝐠𝐞𝐧ʻP) =ₖ pʻᗡₖ ʻʻₖ symPotCls P)) :=
  qsymEqH (qgivenInter _ _) (qgivenProduct _) fun φ =>
    let x := Arg.app k φ
    have d := qrelField.atUnder g (qextMemCls x)
    have p := qpotUnder g ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextMemCls x))
    qiffIn (qmpIff (qmpIff (qlessNot (QL.t3_27 _ _)) (qsyl (qmprIff (qmeetL (QL.t3_27 _ _)) (qweak d))
        (q93_27 P x))) (qweak p))
      (have f := qsubTake (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _))) (qallPowBase (qweak g) (QL.t3_27 _ _))
       qlessIn f (qmprIff (qmprIff (QL.t3_27 _ _) (qweak p)) (qsyl (qmprIff f (qweak d)) (q93_27 P x))))
/-- ✱93·271 `⊢ . C'P − s'gen'P = p'ᗡ''Pot'P`. PM's Dem. At each member. That p'ᗡ''Pot'P is in C'P is had from ᗡ'P
    (`qallPowBase`), for ✱93·261. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_271_without_given`). -/
theorem q93_271 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α −ₖ (sʻ𝐠𝐞𝐧ʻP) =ₖ pʻᗡₖ ʻʻₖ lam) :=
  QThm.mp (QThm.mp hP (qgenRest (QL.t2_08 _))) (qiffMpr ((qrelField.is hP).at2 (qpotIs hP)
    (G := fun α lam => α −ₖ (sʻ𝐠𝐞𝐧ʻP) =ₖ pʻᗡₖ ʻʻₖ lam) (fun _ => (qmapDiffL _).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun _ => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- For every P the sum of its generations is contained in its field, for the class. -/
theorem qgenField [Reducibility S] (P : Sym V (.rel k k)) : QThm S (sʻ𝐠𝐞𝐧ʻP ⊂ₖ symFldCls P) :=
  q10_11 fun _ => qgenSumOut (QL.t2_08 _) fun _ => qmeetR (qmeetL (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- ✱93·272 `⊢ . s'gen'P ⊂ C'P`. PM's Dem. Each member of gen'P is in C'P by the factor of its formula (`qgenSumOut`). P
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star93_272_without_given`). -/
theorem q93_272 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => sʻ𝐠𝐞𝐧ʻP ⊂ₖ α) :=
  QThm.mp (qgenField P) (qiffMpr ((qrelField.is hP).at (qextSubR _)))
/-- ✱93·273 `⊢ . C'P − p'ᗡ''Pot'P = s'gen'P` [✱93·271·272 . ✱24·492] The hint. At each value, by the lemmas of ✱93·271
    and ✱93·272 (`qgenRest`, `qgenField`). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_273_without_given`). -/
theorem q93_273 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α −ₖ (pʻᗡₖ ʻʻₖ lam) =ₖ sʻ𝐠𝐞𝐧ʻP) :=
  have e := QThm.mp hP (qgenRest (QL.t2_08 _))
  have a := qsymEqI (S := S) (qgivenInter (symFldCls P) (−ₖ(pʻᗡₖ ʻʻₖ symPotCls P))) (qgivenSum (𝐠𝐞𝐧ʻP)) fun _ =>
    qiffI (qsyl (qrefute (qeqTake (qput e) (qlessIn (qweak (qmeetL (QL.t2_08 _))) (QL.t3_27 _ _)))
        (qweak (qlessNot (QL.t2_08 _)))) (QL.t2_14 _))
      (qlessIn (qsubTake (qput (qgenField P)) (QL.t2_08 _))
        (qrefute (QL.t3_26 _ _) (qlessNot (qeqTakeR (qput e) (QL.t3_27 _ _)))))
  QThm.mp a (qiffMpr ((qrelField.is hP).at2 (qpotIs hP)
    (G := fun α lam => α −ₖ (pʻᗡₖ ʻʻₖ lam) =ₖ sʻ𝐠𝐞𝐧ʻP)
    (fun _ => (qmapDiffL _).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun α => ((qmapDiffR α).comp (KMap.comp qproductCongr (qmapImg ᗡₖ))).ext (Kind.ext_eqL (Arg.isKind _) _)))
/-- If H gives P, its field under H is the sum of the generations and the product of all power converse domains. -/
theorem qgenSplit [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (g : QThm S (imp H (symGiven P))) :
    QThm S (imp H (symFldCls P =ₖ sʻ𝐠𝐞𝐧ʻP ∪ₖ pʻᗡₖ ʻʻₖ symPotCls P)) :=
  qeqTransUnder (qturnUnder (qlessBack (qput (qkfunField.1 P)) (qput (qgenField P))))
    (qeqTransUnder (qput (qsym22_57 _ _)) (qsyl (qgenRest g) (qmapUnionR _ _ _)))
/-- ✱93·274 `⊢ . C'P = s'gen'P ∪ p'ᗡ''Pot'P` [✱24·411 . ✱93·271·272] The hint. By the lemmas of ✱93·271 and ✱93·272 and
    ✱24·411 for the class (`qlessBack`). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_274_without_given`). -/
theorem q93_274 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α =ₖ sʻ𝐠𝐞𝐧ʻP ∪ₖ pʻᗡₖ ʻʻₖ lam) :=
  (qrelField.is hP).eq (qpotIs hP) KMap.id ((qmapUnionR _).comp (KMap.comp qproductCongr (qmapImg ᗡₖ)))
    (QThm.mp hP (qgenSplit (QL.t2_08 _)))
/-- ✱93·275 `⊢ . s'gen'P ∩ p'ᗡ''Pot'P = Λ` [✱93·271 . ✱24·21] The hint. By the lemma of ✱93·271 (`qgenRest`): α − β and
    β have no common member. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_275_without_given`). -/
theorem q93_275 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symPot P fun lam => sʻ𝐠𝐞𝐧ʻP ∩ₖ pʻᗡₖ ʻʻₖ lam =ₖ Λₖ) :=
  (qpotIs hP).eqL ((qmapInterR _).comp (KMap.comp qproductCongr (qmapImg ᗡₖ)))
    (QThm.mp hP (qeqTransUnder (qsyl (qturnUnder (qgenRest (QL.t2_08 _))) (qmapInterR _ _ _))
      (qremApartR _ _)))

/-! ## ✱93·3 to ✱93·431: generations of a one-many relation -/
/-- If H gives P ∈ 1 → Cls and T ∈ Potid'P, the minima of ᗡ'T are T̆''B⃗'P under H, for the classes. -/
theorem qgenImage [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)}
    (h : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symMinCls P (symCdomCls T) =ₖ T̆ₖ ʻʻₖ symBegCls P)) :=
  have g := qsyl h (qmemGiven _ _)
  have o := qsubTake (qmpIff (qsyl h (q92_1 P)) (qpotidUnder g (qextSubL _)))
    (qmpIff t (qpotidUnder g (qextMemCls T)))
  have s := qsubTrans (qput (QThm.mp (qsym33_161 T) (QL.t3_26 _ _))) (qpotidField t)
  have a := qeqTransUnder (qsym37_27 T̆ₖ (qmpIff s (qput (QThm.mp (qsym33_21 T) (qextSubL _ _ _)))))
    (qput (qsym33_2 T))
  have b := qeqTransUnder (qsyl (qturnUnder (qsyl t (q91_3 P T))) (qkfunCdom.2 _ _))
    (qput (qsym37_32c P T))
  have c := qsymEqTrans ((qmapDiffL _).put (qsym33_16 (S := S) P)) (qsumDiff _ _)
  qeqTransUnder (qminPower t) (qeqTransUnder (qsyl (qturnUnder a) (qmapDiffL _ _ _))
    (qeqTransUnder (qsyl b (qmapDiffR _ _ _)) (qeqTransUnder
      (qturnUnder (qsyl o (q71_38 T (symFldCls P) (symCdomCls P)))) (qput ((qmapImg T̆ₖ).put c)))))
/-- ✱93·3 `⊢ : P ∈ 1 → Cls . T ∈ Potid'P . ⊃ . min⃗_P'ᗡ'T = T̆''B⃗'P`. PM's Dem. P̆''T̆'' of a difference is the
    difference by ✱71·38, T being one-many by ✱92·1, which serves for I ↾ C'P too, so that PM's two cases are one. ✱91·3
    exchanges T and P. -/
theorem q93_3 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid P fun lam => T ∈ₖ lam)) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ)
      (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ T̆ₖ ʻʻₖ β)) :=
  have h := QL.t3_26 (S := S) (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid P fun lam => T ∈ₖ lam)
  have g := qsyl h (qmemGiven _ _)
  have t := qsyl (qpotidOut (QL.t3_27 (S := S) (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid P fun lam => T ∈ₖ lam)))
    (qholdsLeft _ _ _)
  qmprIff (qgenImage h (QL.t3_27 _ _)) (qimpIffTrans
    (qdescIffUnder _ fun _ => qrelBeg.atUnder g ((qmapImg T̆ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))
    (qminUnder P t (Kind.ext_eqL (Arg.isKind _) _)))
/-- If H implies P ∈ 1 → Cls, the image by P̆ of the minima of ᗡ'T is the minima of ᗡ'(T | P) under H for any T. -/
theorem qminNext [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {T : Sym V (.rel l k)}
    (h : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) :
    QThm S (imp H (P̆ₖ ʻʻₖ symMinCls P (symCdomCls T) =ₖ symMinCls P (symCdomCls (T ❘ₖ P)))) :=
  let α := symCdomCls T
  let β := P̆ₖ ʻʻₖ α
  have e : QThm S (P̆ₖ ʻʻₖ (α ∩ₖ symFldCls P) =ₖ β) :=
    qsymEqI (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ => qiffTrans (qsym37_105 _ _ _)
      (qiffTrans (q10_11_281 fun _ => qiffI (qcomp (qmeetL (QL.t3_26 _ _)) (QL.t3_27 _ _))
        (qcomp (qmeetIn (QL.t3_26 _ _) (qfieldLeft (QL.t3_27 _ _))) (QL.t3_27 _ _))) (qiffSymm (qsym37_105 _ _ _)))
  have s := qsubTrans (H := H) (S := S) (qput (qsym37_16 P α)) (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _)))
  qeqTransUnder (qsyl h (q71_38 P (α ∩ₖ symFldCls P) β)) (qeqTransUnder
    (qsyl (qeqTransUnder (qput e) (qturnUnder (qmpIff s (qsym22_621 _ (qput (qsymGivenImg _ _)))))) (qmapDiffL _ _ _))
    (qput (KMap.put (qkfunMin P).2 (qsymEqSymm (qsym37_32c T P)))))
/-- ✱93·31 `⊢ : P ∈ 1 → Cls . ⊃ . P̆''min⃗_P'ᗡ'T = min⃗_P'ᗡ'(T | P)`. PM's Dem. By ✱71·38 and ✱37·32, for any T and not
    only a power. P̆''(ᗡ'T ∩ C'P) is ᗡ'(T | P) by ✱37·16. The print (p. 613) lacks the ᗡ' before (T | P), and the
    formula has no meaning then. The Dem. has it, and so has the second edition (p. 585). T has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star93_31_without_given`). -/
theorem q93_31 [Reducibility S] (P : Sym V (.rel k k)) {T : Sym V (.rel l k)} (hT : QThm S (symGiven T)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc
      (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ (T ❘ₖ P))) fun β => P̆ₖ ʻʻₖ α =ₖ β)) :=
  qsyl (qminNext (T := T) (P := P) (QL.t2_08 _)) (qiffMpr (((qrelMin P).via1 (qrelCdom.is hT)).at2
    ((qrelMin P).via1 (qrelCdom.is (qgivenRProd T P))) (G := fun α β => P̆ₖ ʻʻₖ α =ₖ β)
    (fun _ => (qmapImg _).ext (Kind.ext_eqL (Arg.isKind _) _)) fun _ => Kind.ext_eqR (Arg.isKind _) _))
/-- ✱93·32 `⊢ :. P ∈ 1 → Cls . ⊃ : α ∈ gen'P . ≡ . (∃T) . T ∈ Potid'P . α = T̆''B⃗'P` [✱93·2·3] The hint. By the lemma
    of ✱93·3 under the existential (`qgenImage`). -/
theorem q93_32 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (α ∈ₖ 𝐠𝐞𝐧ʻP) (symEx fun T => QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ T̆ₖ ʻʻₖ β)))) :=
  have g := qmemGiven (S := S) P (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  qimpIffTransL (qgenAt P α) (Kind.qimpEx fun τ =>
    let T := Arg.app (.rel k k) τ
    qsyl (qded (qimpIffTrans (qsyl (qgenImage (QL.t3_26 _ _) (QL.t3_27 _ _)) (Kind.ext_eqR (Arg.isKind _) α _ _))
      (qimpIffSymm (qrelBeg.atUnder (qweak g) ((qmapImg T̆ₖ).ext (Kind.ext_eqR (Arg.isKind _) α))))))
      (qiffMp (QL.t5_32 _ _ _)))
/-- ✱93·33 `⊢ : P ∈ 1 → Cls . α ∈ gen'P . ⊃ . P̆''α ∈ gen'P` [✱93·2·31 . ✱91·28·281] The hint. By ✱91·28 and the lemma
    of ✱93·31 (`qminNext`). -/
theorem q93_33 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ∈ₖ 𝐠𝐞𝐧ʻP)) (P̆ₖ ʻʻₖ α ∈ₖ 𝐠𝐞𝐧ʻP)) :=
  have h := QL.t3_26 (S := S) (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ∈ₖ 𝐠𝐞𝐧ʻP)
  qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qgenAt P α))) fun τ =>
    let T := Arg.app (.rel k k) τ
    qgenIn (qpotToId (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_28 P T)))
      (qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qmapImg P̆ₖ _ _)) (qminNext (qweak h)))
/-- ✱93·34 `⊢ : P ∈ 1 → Cls . ⊃ . P̆''B⃗'P ∈ gen'P` [✱93·22·33] The hint. ✱93·33 at α = B⃗'P. -/
theorem q93_34 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => P̆ₖ ʻʻₖ α ∈ₖ 𝐠𝐞𝐧ʻP)) :=
  have g := qmemGiven (S := S) P (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  qmprIff (qsyl (qcomp (QL.t2_08 _) (qgenBeg g)) (q93_33 P (symBegCls P)))
    (qrelBeg.atUnder g ((qmapImg P̆ₖ).ext (qextMem _)))
/-- ✱93·35 `⊢ : P ∈ 1 → Cls . α ∈ gen'P . T ∈ Potid'P . ⊃ . T̆''α ∈ gen'P`. PM's Dem. By ✱91·341, with ✱93·32 for the
    class (`qgenImage`). -/
theorem q93_35 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ∈ₖ 𝐠𝐞𝐧ʻP)) (symPotid P fun lam => T ∈ₖ lam))
      (T̆ₖ ʻʻₖ α ∈ₖ 𝐠𝐞𝐧ʻP)) :=
  have h := QL.t3_26 (S := S) (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ∈ₖ 𝐠𝐞𝐧ʻP)) (symPotid P fun lam => T ∈ₖ lam)
  qexOut (qsyl (qsyl h (QL.t3_27 _ _)) (qiffMp (qgenAt P α))) fun τ =>
    let U := Arg.app (.rel k k) τ
    have a := qweak (qsyl h (QL.t3_26 _ _))
    have u := qsyl (QL.t3_27 (S := S) _ (QF.and (symPotid P fun lam => U ∈ₖ lam)
      (α =ₖ symMinCls P (symCdomCls U)))) (QL.t3_26 _ _)
    have p := qsyl (qcomp u (qweak (QL.t3_27 _ _))) (q91_341 P U T)
    have e := qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qgenImage a u)
    have d := qsymEqTrans ((qmapImgRel (symBegCls P)).put (qsym34_2 (S := S) U T)) (qsym37_33 _ _ _)
    qgenIn p (qeqTransUnder (qsyl e (qmapImg T̆ₖ _ _)) (qturnUnder (qeqTransUnder (qgenImage a p) (qput d))))
/-- If H gives P ∈ 1 → Cls, the sum of the generations is the image of its beginnings by P̆_✱ under H. -/
theorem qgenAnc [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (h : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) :
    QThm S (imp H (sʻ𝐠𝐞𝐧ʻP =ₖ P✱ₖ̆ₖ ʻʻₖ symBegCls P)) :=
  have g := qsyl h (qmemGiven _ _)
  qsymEqH (qgivenSum _) (qsymGivenImg _ _) fun φ => qiffIn
    (qgenSumOut (QL.t3_27 _ _) fun τ =>
      let T := Arg.app (.rel k k) τ
      have t := qsyl (QL.t3_27 (S := S) _ (QF.and (symPotid P fun lam => T ∈ₖ lam)
        (Arg.app k φ ∈ₖ symMinCls P (symCdomCls T)))) (QL.t3_26 _ _)
      qexOut (qsyl (qeqTake (qgenImage (qweak (qweak h)) t) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qiffMp (qsym37_105 _ _ _))) fun _ =>
          qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qconvIn
            (qrSubTake (qweak (qtsIdSubAnc (qpotidOut t))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))) (qimgHas _ _ _ _))
    (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_105 _ _ _))) fun _ =>
      qexOut (qsyl (qrSubTake (qput (qancPotidSum P)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qiffMp (q41_11 _ _ _))) fun τ =>
        let T := Arg.app (.rel k k) τ
        have t := qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qpotidUnder (qweak (qweak (qweak g))) (qextMemCls T))
        qsyl (qcomp (qgenIn t (qturnUnder (qgenImage (qweak (qweak (qweak h))) t)))
          (qsyl (qcomp (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
            (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qimgHas _ _ _ _)))
          (q40_141 _ _ _))
/-- ✱93·36 `⊢ : P ∈ 1 → Cls . ⊃ . s'gen'P = P̆_✱''B⃗'P`. PM's Dem., in which the print has R for P from the third line
    on (p. 614; the authors' errata correct it, and `check_star93_36_last_link` in PM/AsPrinted90.lean refutes the last
    link). By ✱93·32 for the class, ✱37·105 and ✱41·11; ṡ'Potid'P is P_✱ (`qancPotidSum`). -/
theorem q93_36 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => sʻ𝐠𝐞𝐧ʻP =ₖ P✱ₖ̆ₖ ʻʻₖ α)) :=
  qmprIff (qgenAnc (QL.t2_08 _)) (qrelBeg.atUnder (qmemGiven P _)
    ((qmapImg P✱ₖ̆ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱93·37 `⊢ : P ∈ 1 → Cls . ⊃ . C'P = P̆_✱''B⃗'P ∪ p'ᗡ''Pot'P` [✱93·274·36] The hint. By the lemmas of ✱93·274 and
    ✱93·36 (`qgenSplit`, `qgenAnc`). -/
theorem q93_37 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => symPot P
      fun lam => α =ₖ P✱ₖ̆ₖ ʻʻₖ β ∪ₖ pʻᗡₖ ʻʻₖ lam)) :=
  have g := qmemGiven (S := S) P (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  have e := qeqTransUnder (qgenSplit g) (qsyl (qgenAnc (S := S) (P := P) (QL.t2_08 _)) (qmapUnionL _ _ _))
  qmprIff e (qimpIffTrans (qdescIffUnder _ fun _ => qdescIffUnder _ fun _ =>
    qpotUnder g (G := fun lam => _ =ₖ _ ∪ₖ pʻᗡₖ ʻʻₖ lam)
      (((qmapUnionR _).comp (KMap.comp qproductCongr (qmapImg ᗡₖ))).ext (Kind.ext_eqR (Arg.isKind _) _)))
    (qrelField.at2Under qrelBeg g g (G := fun α β => α =ₖ P✱ₖ̆ₖ ʻʻₖ β ∪ₖ pʻᗡₖ ʻʻₖ symPotCls P)
      (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => ((qmapUnionL _).comp (qmapImg _)).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- If H gives P ∈ 1 → Cls, x lies in every power converse domain iff x is in C'P and every ancestor is in ᗡ'P. -/
theorem qancCdomTest [Reducibility S] {H : QF V} {P : Sym V (.rel k k)}
    (h : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (x : Sym V k) :
    QThm S (imp H (iff (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P) (QF.and (symRefCls P✱ₖ x ⊂ₖ symCdomCls P)
      (x ∈ₖ symFldCls P)))) :=
  have e := qeqTransUnder (qturnUnder (qgenRest (qsyl h (qmemGiven _ _)))) (qsyl (qgenAnc h) (qmapDiffR _ _ _))
  have b := qsymEqTrans ((qmapDiffL _).put (qsym33_16 (S := S) P)) (qsumDiff _ _)
  qimpIffTrans (qsyl e (qextMemCls x _ _)) (qiffIn
    (qcomp (q10_11_21 fun φ => qded
      (have r := qsyl (QL.t3_27 (S := S) _ (Arg.app k φ ∈ₖ symRefCls P✱ₖ x)) (qiffMp (qmemReferents _ _ _))
       qsyl (qrefute (qsyl (qcomp (qeqTake (qput b) (qlessIn (qweak (qancLeft r)) (QL.t3_27 _ _)))
          (qweak (qconvIn r))) (qimgHas _ _ _ _)) (qweak (qweak (qlessNot (QL.t3_27 _ _))))) (QL.t2_14 _)))
      (qmeetL (QL.t3_27 _ _)))
    (qlessIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qabsurd (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_105 _ _ _))) fun _ =>
      qclash (qsubTake (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMpr (qmemReferents _ _ _))))
          (qlessNot (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))))
/-- ✱93·38 `⊢ :. P ∈ 1 → Cls . ⊃ : x ∈ p'ᗡ''Pot'P . ≡ . P⃗_✱'x ⊂ ᗡ'P . x ∈ C'P`. PM's Dem. x is in p'ᗡ''Pot'P if it is
    in C'P and no z of B⃗'P has zP_✱x (`qancCdomTest`). ✱93·36 is not used by itself. -/
theorem q93_38 [Reducibility S] (P : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (symPot P fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam) (QF.and (symDesc (P✱ₖ⃗ₖ ʻₖ x)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β) (symDesc (𝐂ₖ ʻₖ P) fun α => x ∈ₖ α)))) :=
  have g := qmemGiven (S := S) P (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  have e := qrelField.atUnder g (qextMemCls x)
  qimpIffTrans (qpotUnder g ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextMemCls x)))
    (qimpIffTrans (qancCdomTest (QL.t2_08 _) x) (qiffIn
      (qcomp (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) ((qrelReferents P✱ₖ).at2Under qrelCdom
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qmemGiven _ _)) (qweak g) (G := symSub) qextSubL qextSubR))
        (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak e)))
      (have f := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak e)
       qcomp (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) ((qrelReferents P✱ₖ).at2Under qrelCdom
         (qsyl f (qmemGiven _ _))
         (qweak g) (G := symSub) qextSubL qextSubR)) f)))
/-- If H gives P ∈ Cls → 1, x lies in every power domain iff x is in C'P and every descendant is in D'P. -/
theorem qancDomTest [Reducibility S] {H : QF V} {P : Sym V (.rel k k)}
    (h : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (x : Sym V k) :
    QThm S (imp H (iff (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P̆ₖ) (QF.and (symRelCls P✱ₖ x ⊂ₖ symDomCls P)
      (x ∈ₖ symFldCls P)))) :=
  have turn : QThm S (symFldCls P̆ₖ =ₖ symFldCls P) :=
    qsymEqI (qkfunField.1 _) (qkfunField.1 _) fun _ => qiffTrans (qsym33_132 _ _)
      (qiffTrans (q10_11_281 fun _ => qiffTrans (qorIffCongr (qsym31_11 P _ _) (qsym31_11 P _ _)) (QL.t4_31 _ _))
        (qiffSymm (qsym33_132 P _)))
  have e : QThm S (symRefCls (P̆ₖ)✱ₖ x =ₖ symRelCls P✱ₖ x) :=
    qsymEqI ((qkfunReferents _).1 _) ((qkfunRelata _).1 _) fun _ => qiffTrans (qmemReferents _ _ _)
      (qiffTrans (QThm.mp (q90_132 P) (qextHoldsAny _ _ _ _))
        (qiffTrans (qsym31_11 _ _ _) (qiffSymm (qmemRelata _ _ _))))
  qimpIffTransR (qancCdomTest (qconvOne 𝐂𝐥𝐬ₖ 𝟏ₖ h) x)
    (qandIffCongr (qiffTrans (QThm.mp e (qextSubL _ _ _)) (QThm.mp (qsymEqSymm (qsym33_21 P)) (qextSubR _ _ _)))
      (QThm.mp turn (qextMemCls x _ _)))
/-- ✱93·381 `⊢ :. P ∈ Cls → 1 . ⊃ : x ∈ p'ᗡ''Pot'P̆ . ≡ . P⃖_✱'x ⊂ D'P . x ∈ C'P`. PM prints no proof. ✱93·38 for the
    converse (`qancCdomTest`), with ✱90·132 and ✱33·21. -/
theorem q93_381 [Reducibility S] (P : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symPot P̆ₖ fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam) (QF.and (symDesc (P✱ₖ⃖ₖ ʻₖ x)
      fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β) (symDesc (𝐂ₖ ʻₖ P) fun α => x ∈ₖ α)))) :=
  have g := qmemGiven (S := S) P (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  have e := qrelField.atUnder g (qextMemCls x)
  qimpIffTrans (qpotUnder (qput (qkfunConv.1 P)) ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextMemCls x)))
    (qimpIffTrans (qancDomTest (QL.t2_08 _) x) (qiffIn
      (qcomp (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) ((qrelRelata P✱ₖ).at2Under qrelDom
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qmemGiven _ _)) (qweak g) (G := symSub) qextSubL qextSubR))
        (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak e)))
      (have f := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak e)
       qcomp (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) ((qrelRelata P✱ₖ).at2Under qrelDom (qsyl f (qmemGiven _ _))
         (qweak g) (G := symSub) qextSubL qextSubR)) f)))
/-- If H gives x ∈ C'P, its ancestors in ᗡ'P and its descendants in D'P, both classes lie in D'P ∩ ᗡ'P under H. -/
theorem qancCover [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {x : Sym V k}
    (a : QThm S (imp H (symRefCls P✱ₖ x ⊂ₖ symCdomCls P))) (b : QThm S (imp H (symRelCls P✱ₖ x ⊂ₖ symDomCls P)))
    (f : QThm S (imp H (x ∈ₖ symFldCls P))) :
    QThm S (imp H (symRefCls P✱ₖ x ∪ₖ symRelCls P✱ₖ x ⊂ₖ symDomCls P ∩ₖ symCdomCls P)) :=
  have d := qsubTake b (qsyl (qancSelf f) (qiffMpr (qmemRelata _ _ _)))
  have c := qsubTake a (qsyl (qancSelf f) (qiffMpr (qmemReferents _ _ _)))
  q10_11_21 fun _ => qded (qjoinOut (QL.t3_27 _ _)
    (qmeetIn (qrJoinOut (qrEqTake (qput (qancFirst P)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _))))
      (qextPut (G := fun y => y ∈ₖ symDomCls P) (qextMem _)
        (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (q50_1 _ _))) (qweak (qweak (qweak d))))
      (qprodOut (QL.t3_27 _ _) fun _ => qdomHas (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
      (qsubTake (qweak (qweak a)) (QL.t3_27 _ _)))
    (qmeetIn (qsubTake (qweak (qweak b)) (QL.t3_27 _ _))
      (qrJoinOut (qrEqTake (qput (qancLast P)) (qsyl (QL.t3_27 _ _) (qiffMp (qmemRelata _ _ _))))
        (qextGet (G := fun y => y ∈ₖ symCdomCls P) (qextMem _)
          (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (q50_1 _ _))) (qweak (qweak (qweak c))))
        (qprodOut (QL.t3_27 _ _) fun _ => qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
/-- If H gives P and x, inclusion of the ancestors and descendants in D'P ∩ ᗡ'P may use descriptions under H. -/
theorem qancCoverAt [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {x : Sym V k}
    (g : QThm S (imp H (symGiven P))) (u : QThm S (imp H (symGiven x))) :
    QThm S (imp H (iff (symDesc (P✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (P✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (𝐃ₖ ʻₖ P) fun γ =>
      symDesc (ᗡₖ ʻₖ P) fun δ => α ∪ₖ β ⊂ₖ γ ∩ₖ δ)
      (symRefCls P✱ₖ x ∪ₖ symRelCls P✱ₖ x ⊂ₖ symDomCls P ∩ₖ symCdomCls P))) :=
  qimpIffTrans (qdescIffUnder _ fun _ => qdescIffUnder _ fun _ =>
    qrelDom.at2Under qrelCdom g g (G := fun γ δ => _ ⊂ₖ γ ∩ₖ δ)
      (fun δ => (qmapInterL δ).ext (qextSubR _)) fun γ => (qmapInterR γ).ext (qextSubR _))
    ((qrelReferents P✱ₖ).at2Under (qrelRelata P✱ₖ) u u (G := fun α β => α ∪ₖ β ⊂ₖ symDomCls P ∩ₖ symCdomCls P)
      (fun β => (qmapUnionL β).ext (qextSubL _)) fun α => (qmapUnionR α).ext (qextSubL _))
/-- ✱93·382 `⊢ :. P ∈ 1 → 1 . ⊃ : x ∈ p'ᗡ''Pot'P ∩ p'ᗡ''Pot'P̆ . ≡ . P⃗_✱'x ∪ P⃖_✱'x ⊂ D'P ∩ ᗡ'P . x ∈ C'P`
    [✱93·38·381·261 . ✱90·31·311] The hint. By the two tests of ✱93·38 and ✱93·381, x being its own ancestor and
    descendant. -/
theorem q93_382 [Reducibility S] (P : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (symPot P fun lam => symPot P̆ₖ fun ρ => x ∈ₖ pʻᗡₖ ʻʻₖ lam ∩ₖ pʻᗡₖ ʻʻₖ ρ)
      (QF.and (symDesc (P✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (P✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc
      (ᗡₖ ʻₖ P) fun δ => α ∪ₖ β ⊂ₖ γ ∩ₖ δ) (symDesc (𝐂ₖ ʻₖ P) fun α => x ∈ₖ α)))) :=
  have g := qmemGiven (S := S) P (𝟏ₖ ⟶ₖ 𝟏ₖ)
  have a := qancCdomTest (qoneL (QL.t2_08 (S := S) (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) x
  have b := qancDomTest (qoneR (QL.t2_08 (S := S) (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) x
  have c := qrelField.atUnder g (qextMemCls x)
  have d := qimpIffTrans (qdescIffUnder (P₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun φ =>
      qpotUnder (qput (qkfunConv.1 P)) (G := fun ρ => x ∈ₖ pʻᗡₖ ʻʻₖ Arg.app (.cls (.rel k k)) φ ∩ₖ pʻᗡₖ ʻʻₖ ρ)
        (((qmapInterR _).comp (KMap.comp qproductCongr (qmapImg ᗡₖ))).ext (qextMemCls x)))
    (qpotUnder g (G := fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam ∩ₖ pʻᗡₖ ʻʻₖ symPotCls P̆ₖ)
      (((qmapInterL _).comp (KMap.comp qproductCongr (qmapImg ᗡₖ))).ext (qextMemCls x)))
  qimpIffTrans d (qiffIn
    (have r := qmpIff (qmeetL (QL.t3_27 _ _)) (qweak a)
     have s := qmpIff (qmeetR (QL.t3_27 _ _)) (qweak b)
     qcomp (qmprIff (qancCover (qsyl r (QL.t3_26 _ _)) (qsyl s (QL.t3_26 _ _)) (qsyl r (QL.t3_27 _ _)))
       (qancCoverAt (qweak g) (qsyl (qsyl r (QL.t3_27 _ _)) (qmemGiven _ _))))
         (qmprIff (qsyl r (QL.t3_27 _ _)) (qweak c)))
    (have f := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak c)
     have u := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qancCoverAt (qweak g) (qsyl f (qmemGiven _ _)))
     qmeetIn (qmprIff (qcomp (q10_11_21 fun _ => qded (qmeetR (qsubTake (qweak u) (qjoinL (QL.t3_27 _ _))))) f)
         (qweak a))
       (qmprIff (qcomp (q10_11_21 fun _ => qded (qmeetL (qsubTake (qweak u) (qjoinR (QL.t3_27 _ _))))) f)
         (qweak b))))
/-- ✱93·4 `⊢ : P ∈ 1 → Cls . ᗡ'P ⊂ D'P . ∃!B⃗'P . T ∈ Potid'P . ⊃ . ∃!min⃗_P'ᗡ'T`. PM's Dem. The induction is `qtsInd`
    on ∃!min⃗_P'ᗡ'T, with the lemma of ✱93·31 for the step. -/
theorem q93_4 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P)
      fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => ∃!ₖ α)) (symPotid P fun lam => T ∈ₖ lam))
      (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => ∃!ₖ α)) :=
  let A := QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => ∃!ₖ α)
  let φ := fun U : Sym V (.rel k k) => ∃!ₖ symMinCls P (symCdomCls U)
  have h := QL.t3_26 (S := S) A (symPotid P fun lam => T ∈ₖ lam)
  have t := qpotidOut (QL.t3_27 (S := S) A (symPotid P fun lam => T ∈ₖ lam))
  have o := qsyl (qsyl h (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have g := qsyl o (qmemGiven _ _)
  have s := qmpIff (qsyl (qsyl h (QL.t3_26 _ _)) (QL.t3_27 _ _))
    (qrelCdom.at2Under qrelDom g g (G := symSub) qextSubL qextSubR)
  have b := qmpIff (qsyl h (QL.t3_27 _ _)) (qrelBeg.atUnder g qextNonempty)
  qmprIff (qtsInd (φ := φ) (qkfunCdom.ext ((qkfunMin P).ext qextNonempty)) t
    (fun τ =>
      let U := Arg.app (.rel k k) τ
      qextGet (G := fun α => ∃!ₖ α) qextNonempty (qminNext (T := U) (qweak o))
        (qexOut (QL.t3_27 _ _) fun χ =>
          have f := qmeetR (qmeetL (QL.t3_27 (S := S) _ (Arg.app k χ ∈ₖ symMinCls P (symCdomCls U))))
          qdomOut (qjoinOut (qeqTake (qput (qsym33_16 P)) f) (QL.t3_27 _ _)
            (qsubTake (qweak (qweak (qweak s))) (QL.t3_27 _ _))) fun _ =>
              qsyl (qsyl (qcomp (qweak (QL.t3_27 _ _)) (qconvIn (QL.t3_27 _ _))) (qimgHas _ _ _ _))
                (qexOfMem _ _)))
    (qextPut (G := fun α => ∃!ₖ α) qextNonempty (qput (qminFirst P)) b))
    (qminUnder P (qsyl t (qholdsLeft _ _ _)) qextNonempty)
/-- ✱93·41 `⊢ : P ∈ 1 → Cls . ᗡ'P ⊂ D'P . ∃!B⃗'P . ⊃ . gen'P ∈ Cls ex² excl` [✱93·2·4·25 . ✱84·13 . ✱24·63] The hint. By
    ✱93·4·25 and ✱84·13. That Λ is not a member is had from ✱93·4. -/
theorem q93_41 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P)
      fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => ∃!ₖ α)) (𝐠𝐞𝐧ʻP ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) :=
  qsyl (qcomp (qput (q93_25 P)) (qabsurd (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qgenAt P Λₖ))) fun τ =>
    let T := Arg.app (.rel k k) τ
    have a := qsyl (qcomp (qweak (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (q93_4 (S := S) P T)
    have b := qmpIff a (qminUnder P (qput ((Arg.isKind _).red_p τ)) qextNonempty)
    qclash (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qmpIff b (qsym24_54Under (qput ((qkfunMin _).1 _)))))))
    (qiffMpr (q84_13 _))
/-- If H gives P and x, and x lies under H in ᗡ'T for each T in Pot'P, x lies in their product under H. -/
theorem qallPowMake [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {x : Sym V k}
    (g : QThm S (imp H (symGiven P))) (u : QThm S (imp H (symGiven x)))
    (a : ∀ τ, QThm S (imp (QF.and H (symPot P fun lam => Arg.app (.rel k k) τ ∈ₖ lam))
      (x ∈ₖ symCdomCls (Arg.app (.rel k k) τ)))) : QThm S (imp H (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P)) :=
  qallPowIn u fun τ => qsyl (qcomp (QL.t3_26 _ _)
    (qmprIff (QL.t3_27 _ _) (qpotUnder (qweak g) (qextMemCls _)))) (a τ)
/-- If H gives P, the product of the converse domains of its powers is hereditary under H. -/
theorem qallPowHer [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (g : QThm S (imp H (symGiven P))) :
    QThm S (imp H (P̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ symPotCls P ⊂ₖ pʻᗡₖ ʻʻₖ symPotCls P)) :=
  qherMake fun _ θ => qallPowMake (qweak g) (qput ((Arg.isKind _).red_p θ)) fun _ =>
    qexOut (qpotFactor (QL.t3_27 _ _)) fun _ =>
      qeqTakeR (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qkfunCdom.2 _ _))
        (qcdomOut (qallPowId (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
          (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) fun _ =>
          qcdomHas (qprodIn (QL.t3_27 _ _) (qweak (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))))
/-- ✱93·412 `⊢ . P̆''p'ᗡ''Pot'P ⊂ p'ᗡ''Pot'P`. Shown at a term: each T of Pot'P is M | P for an M of Potid'P
    (`qpotFactor`). If xPy and x is in ᗡ'M, y is in ᗡ'(M | P). PM has it by a chain of classes, ✱93·261, ✱40·37, ✱43·411
    and ✱91·24. P has the premise that some φ! gives it, which PM does not print (`not_qthm_star93_412_without_given`).
    -/
theorem q93_412 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symPot P fun lam => symPot P fun ρ => P̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam ⊂ₖ pʻᗡₖ ʻʻₖ ρ) :=
  QThm.mp (QThm.mp hP (qallPowHer (QL.t2_08 _))) (qiffMpr ((qpotIs hP).at2 (qpotIs hP)
    (G := fun lam ρ => P̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam ⊂ₖ pʻᗡₖ ʻʻₖ ρ)
    (fun _ => ((qmapImg P̆ₖ).comp (KMap.comp qproductCongr (qmapImg ᗡₖ))).ext (qextSubL _))
      fun _ => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextSubR _)))
/-- ✱93·42 `⊢ : P ∈ 1 → Cls . ⊃ . P̆''p'ᗡ''Pot'P = p'ᗡ''Pot'P`. Shown at a term, beside ✱93·412: if yPx and x is in ᗡ'(T
    | P), what T reaches before x is y, since P ∈ 1 → Cls (`qoneOut`), and so y is in ᗡ'T. PM has it by a chain of
    identities between classes, ✱93·261, ✱72·34, ✱43·411 and ✱91·24. -/
theorem q93_42 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPot P fun lam => symPot P fun ρ => P̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ)) :=
  let D := pʻᗡₖ ʻʻₖ symPotCls P
  have o := QL.t2_08 (S := S) (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  have g := qmemGiven (S := S) P (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  have s : QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (D ⊂ₖ P̆ₖ ʻʻₖ D)) :=
    q10_11_21 fun φ => qded (qcdomOut (qallPowBase (qweak g) (QL.t3_27 _ _)) fun θ =>
      let x := Arg.app k φ
      let y := Arg.app k θ
      have r := QL.t3_27 (S := S) (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (x ∈ₖ D)) (symHolds y P x)
      have m := qallPowMake (qweak (qweak g)) (qput ((Arg.isKind _).red_p θ)) fun τ =>
        let T := Arg.app (.rel k k) τ
        qcdomOut (qallPowTake (qweak (qweak (QL.t3_27 _ _))) (qsyl (qpotToId (QL.t3_27 _ _)) (q91_28 P T)))
          fun _ => qprodOut (QL.t3_27 _ _) fun _ =>
            qextGet (G := fun z => z ∈ₖ symCdomCls T) (qextMem _)
              (qoneOut (qweak (qweak (qweak (qweak (qweak o)))))
                (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qweak (qweak r))))
              (qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      qsyl (qcomp m (qconvIn r)) (qimgHas _ _ _ _))
  have e := qmpIff (qcomp (qallPowHer g) s) (qsym22_41 (qput (qsymGivenImg _ _)) (qput (qgivenProduct _)))
  qmprIff e (qimpIffTrans (qdescIffUnder _ fun _ =>
    qpotUnder g ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (Kind.ext_eqR (Arg.isKind _) _)))
    (qpotUnder g (((qmapImg P̆ₖ).comp (KMap.comp qproductCongr (qmapImg ᗡₖ))).ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- ✱93·431 `⊢ . p'ᗡ''Pot'P = p'ᗡ''| P''Pot'P`. PM's Dem. The powers of P are P and the relations T | P, and ᗡ'(T | P)
    is in ᗡ'P by ✱91·3, so that ᗡ'P may be left out (✱91·283, ✱40·14). P has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star93_431_without_given`). -/
theorem q93_431 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symPot P fun lam => symPot P fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR P ʻʻₖ ρ) :=
  have a := qpotIs hP
  have s := QThm.mp (q91_283 hP) (qiffMp (a.at2 a (G := fun α β => symProdR P ʻʻₖ α ⊂ₖ β)
    (fun _ => (qmapImg _).ext (qextSubL _)) fun _ => qextSubR _))
  have e := qsymEqI (S := S) (qgivenProduct (ᗡₖ ʻʻₖ symPotCls P))
    (qgivenProduct (ᗡₖ ʻʻₖ symProdR P ʻʻₖ symPotCls P)) fun φ => qiffI
      (qsyl (q10_11_21 fun _ => qded (qsyl
        (qcomp (qfunImgIn qrelCdom (qsubTake (qput s) (QL.t3_27 _ _))) (QL.t3_26 _ _)) (q40_14 _ _ _)))
        (qiffMpr (qrelCdom.productAt _ φ)))
      (qallPowIn (qput ((Arg.isKind _).red_p φ)) fun τ =>
        let T := Arg.app (.rel k k) τ
        have e := qsyl (qpotToId (qsyl (QL.t3_27 _ _) (qiffMpr (a.at (qextMemCls T))))) (q91_3 P T)
        qsubTake (qput (qprodCdomIn P T)) (qeqTakeR (qsyl e (qkfunCdom.2 _ _))
          (qsyl (qcomp (qfunImgIn qrelCdom (qfunImgIn (x := T) (qrelProdR P) (QL.t3_27 _ _)))
            (QL.t3_26 _ _)) (q40_14 _ _ _))))
  a.eq a (KMap.comp qproductCongr (qmapImg ᗡₖ)) ((KMap.comp qproductCongr (qmapImg ᗡₖ)).comp (qmapImg (symProdR P))) e

/-! ## ✱93·5 to ✱93·56: propositions without proof -/
/-- If H gives T ∈ Potid'P, P⃗_ts'T and P⃗_st'T coincide under H, for the classes. -/
theorem qrefPower [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)}
    (h : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symRefCls P₍ₜₛ₎ₖ T =ₖ symRefCls P₍ₛₜ₎ₖ T)) :=
  have g := qsyl (qpotidOut h) (qholdsLeft _ _ _)
  have e := qsyl h (q91_3 P T)
  have r := (Arg.isKind (S := S) (.rel k k)).reflX (qgivenRProd P P)
  qsymEqH ((qkfunReferents _).1 _) ((qkfunReferents _).1 _) fun _ =>
    qimpIffTransL (qmemReferents _ _ _) (qimpIffTransR (qiffIn
      (qtsInd (φ := fun X => symHolds X P₍ₛₜ₎ₖ T) (qextHoldsL _ _) (QL.t3_27 _ _)
        (fun _ => qextGet (G := fun X => symHolds X P₍ₛₜ₎ₖ T) (qextHoldsL _ _)
          (qstCommute (QL.t3_27 _ _) (qweak (qweak e)) (qput r)) (qsyl (QL.t3_27 _ _) (q91_201 P T _)))
        (qancSelf (qweak (qsyl g (qfieldAll (qrelProdL P) _)))))
      (qstInd (φ := fun X => symHolds X P₍ₜₛ₎ₖ T) (qextHoldsL _ _) (QL.t3_27 _ _)
        (fun _ => qextPut (G := fun X => symHolds X P₍ₜₛ₎ₖ T) (qextHoldsL _ _)
          (qtsCommute (QL.t3_27 _ _) (qweak (qweak e)) (qput r)) (qsyl (QL.t3_27 _ _) (q91_2 P T _)))
        (qancSelf (qweak (qsyl g (qfieldAll (qrelProdR P) _))))))
      (qiffSymm (qmemReferents _ _ _)))
/-- ✱93·5 `⊢ : T ∈ Potid'P . ⊃ . P⃗_ts'T = P⃗_st'T = T |''Potid'P = | T''Potid'P`. PM prints no proof. By induction on
    both sides (`qtsImageId`), with ✱91·34. PM prints ✱93·5 to ✱93·56 "without proof, merely for the sake of their
    intrinsic interest" (p. 616). -/
theorem q93_5 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symPotid P fun lam => T ∈ₖ lam) (QF.and (QF.and (symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T) fun lam => symDesc
      (P₍ₛₜ₎ₖ⃗ₖ ʻₖ T) fun ρ => lam =ₖ ρ) (symDesc (P₍ₛₜ₎ₖ⃗ₖ ʻₖ T) fun lam => symPotid P
      fun ρ => lam =ₖ symProdL T ʻʻₖ ρ)) (symPotid P fun lam => symPotid P fun ρ => symProdL
      T ʻʻₖ lam =ₖ symProdR T ʻʻₖ ρ))) :=
  have h := QL.t2_08 (S := S) (symPotid P fun lam => T ∈ₖ lam)
  have g := qsyl h (qpotidGiven P _)
  have t := qsyl (qpotidOut h) (qholdsLeft _ _ _)
  have e := qrefPower h
  have d := qtsImageId P t (qsubTrans (qput (QThm.mp (qsym33_161 T) (QL.t3_27 _ _))) (qpotidField h))
  have c : QThm S (imp (symPotid P fun lam => T ∈ₖ lam)
      (symProdL T ʻʻₖ symPotidCls P =ₖ symProdR T ʻʻₖ symPotidCls P)) :=
    qsymEqH (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ => qimpIffTransL ((qrelProdL T).mem _ _)
      (qimpIffTransR (Kind.qimpEx fun τ =>
        let U := Arg.app (.rel k k) τ
        qsyl (qded (qsyl (qsyl (qcomp (qweak h) (qmprIff (QL.t3_27 _ _) (qpotidUnder (qweak g) (qextMemCls U))))
          (q91_34 P T U)) (Kind.ext_eqR (Arg.isKind _) _ _ _))) (qiffMp (QL.t5_32 _ _ _)))
        (qiffSymm ((qrelProdR T).mem _ _)))
  qcomp (qcomp (qmprIff e ((qrelReferents P₍ₜₛ₎ₖ).at2Under (qrelReferents P₍ₛₜ₎ₖ) t t (G := symEq)
      (Kind.ext_eqL (Arg.isKind _)) (Kind.ext_eqR (Arg.isKind _))))
    (qmprIff (qeqTransUnder (qturnUnder e) d) (qimpIffTrans (qdescIffUnder _ fun _ =>
      qpotidUnder g ((qmapImg (symProdL T)).ext (Kind.ext_eqR (Arg.isKind _) _)))
      ((qrelReferents P₍ₛₜ₎ₖ).atUnder t (Kind.ext_eqL (Arg.isKind _) _)))))
    (qmprIff c (qimpIffTrans (qdescIffUnder _ fun _ =>
      qpotidUnder g ((qmapImg (symProdR T)).ext (Kind.ext_eqR (Arg.isKind _) _)))
      (qpotidUnder g ((qmapImg (symProdL T)).ext (Kind.ext_eqL (Arg.isKind _) _)))))
/-- If H gives T ∈ Pot'P, then Pot'T ⊂ P⃗_ts'T ⊂ Pot'P under H, for the classes. -/
theorem qpowerRange [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)}
    (h : QThm S (imp H (symPot P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (QF.and (symPotCls T ⊂ₖ symRefCls P₍ₜₛ₎ₖ T) (symRefCls P₍ₜₛ₎ₖ T ⊂ₖ symPotCls P))) :=
  have t := qsyl (qpotOut h) (qholdsLeft _ _ _)
  have g := qsyl h (qpotGiven P _)
  have a := qpotSub (κ := symRefCls P₍ₜₛ₎ₖ T) t (qsyl (qancSelf (qsyl t (qfieldAll (qrelProdR P) T)))
    (qiffMpr (qmemReferents _ _ _))) fun τ =>
      let M := Arg.app (.rel k k) τ
      qsyl (qancTrans (qweak (qsyl (qpotOut h) (q91_241 P P T M)))
        (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _))) (q91_2 P T M))) (qiffMpr (qmemReferents _ _ _))
  qcomp (qmpIff a (qpotUnder t (qextSubL _))) (q10_11_21 fun τ => qded
    (qmpIff (qsyl (qcomp (qweak h) (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents _ _ _)))) (q91_43 P T _))
      (qpotUnder (qweak g) (qextMemCls (Arg.app (.rel k k) τ)))))
/-- ✱93·51 `⊢ : T ∈ Pot'P . ⊃ . Pot'T ⊂ P⃗_ts'T ⊂ Pot'P`. PM prints no proof. The first inclusion by ✱91·241·2
    (`qpotSub`), the second by ✱91·43. The chain is the product of its two links. -/
theorem q93_51 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symPot P fun lam => T ∈ₖ lam) (QF.and (symPot T fun lam => symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T)
      fun ρ => lam ⊂ₖ ρ) (symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T) fun lam => symPot P fun ρ => lam ⊂ₖ ρ))) :=
  have h := QL.t2_08 (S := S) (symPot P fun lam => T ∈ₖ lam)
  have t := qsyl (qpotOut h) (qholdsLeft _ _ _)
  have g := qsyl h (qpotGiven P _)
  have r := qpowerRange h
  qcomp (qmprIff (qsyl r (QL.t3_26 _ _)) ((qrelReferents T₍ₜₛ₎ₖ).at2Under (qrelReferents P₍ₜₛ₎ₖ) t t
      (G := symSub) qextSubL qextSubR))
    (qmprIff (qsyl r (QL.t3_27 _ _)) ((qrelReferents P₍ₜₛ₎ₖ).at2Under (qrelReferents P₍ₜₛ₎ₖ) t g
      (G := symSub) qextSubL qextSubR))
/-- If H gives M P_ts U, it gives (M | P) P_ts (U | P). -/
theorem qtsAdvance [Reducibility S] {H : QF V} {P M U : Sym V (.rel k k)}
    (h : QThm S (imp H (symHolds M P₍ₜₛ₎ₖ U))) : QThm S (imp H (symHolds (M ❘ₖ P) P₍ₜₛ₎ₖ (U ❘ₖ P))) :=
  qtsInd (φ := fun X => symHolds (X ❘ₖ P) P₍ₜₛ₎ₖ (U ❘ₖ P)) ((qrelProdR P).1.ext (qextHoldsL _ _)) h
    (fun _ => qsyl (QL.t3_27 _ _) (q91_2 P _ _))
    (qancSelf (qsyl (qput (qgivenRProd _ _)) (qfieldAll (qrelProdR P) _)))
/-- If H gives T and U in Pot'P, some power M of T satisfies M P_ts U under H. -/
theorem qpowBeyond [Reducibility S] {H : QF V} {P T U : Sym V (.rel k k)}
    (t : QThm S (imp H (symPot P fun lam => T ∈ₖ lam))) (u : QThm S (imp H (symPot P fun lam => U ∈ₖ lam))) :
    QThm S (imp H (symEx fun M => QF.and (symHolds M T₍ₜₛ₎ₖ T) (symHolds M P₍ₜₛ₎ₖ U))) :=
  have g := qsyl (qpotOut t) (qholdsLeft _ _ _)
  let D := fun X M : Sym V (.rel k k) => QF.and (symHolds M T₍ₜₛ₎ₖ T) (symHolds M P₍ₜₛ₎ₖ X)
  have e : ∀ X, Kind.Ext S (Arg.el (.rel k k)) (D X) := fun _ => Kind.ext_and (qextHoldsL _ _) (qextHoldsL _ _)
  qtsInd (φ := fun X => symEx (D X)) (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextHoldsR _ _))
    (qpotOut u) (fun σ => qexOut (QL.t3_27 _ _) fun τ =>
      let M := Arg.app (.rel k k) τ
      qexIn (G := D (Arg.app (.rel k k) σ ❘ₖ P)) (e _) (qput (qgivenRProd M T))
        (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_2 T T M))
          (qancTrans (qweak (qweak (qsyl (qpotOut t) (q91_241 P P T M))))
            (qtsAdvance (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
    (qexIn (G := D P) (e _) g (qcomp (qpotOut (qpotSelfUnder g)) (qpotOut t)))
/-- If H gives T ∈ Pot'P and x in every power converse domain of T, x is in every power converse domain of P. -/
theorem qallPowLift [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {x : Sym V k}
    (t : QThm S (imp H (symPot P fun lam => T ∈ₖ lam))) (m : QThm S (imp H (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls T))) :
    QThm S (imp H (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P)) :=
  qallPowMake (qsyl t (qpotGiven P _)) (qsyl m (qmemGiven _ _)) fun σ =>
    let U := Arg.app (.rel k k) σ
    have u := qpotToId (QL.t3_27 (S := S) H (symPot P fun lam => U ∈ₖ lam))
    qexOut (qpowBeyond (qweak t) (QL.t3_27 _ _)) fun _ =>
      qexOut (qtsFactor (qweak u) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) fun τ =>
        let N := Arg.app (.rel k k) τ
        have e := qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (qcomp (qweak (qweak u)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (q91_34 P U N))
        qsubTake (qput (qprodCdomIn N U)) (qeqTake (qsyl e (qkfunCdom.2 _ _))
          (qallPowTake (qweak (qweak (qweak m))) (qpotIn (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))))
/-- ✱93·52 `⊢ : T ∈ Pot'P . ⊃ . p'ᗡ''Pot'T = p'ᗡ''P⃗_ts'T = p'ᗡ''Pot'P`. PM prints no proof. A power of T is reached
    from every power of P (`qtsFactor`), with ✱91·34 and ✱40·16. -/
theorem q93_52 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symPot P fun lam => T ∈ₖ lam) (QF.and (symPot T fun lam => symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T)
      fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ) (symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T) fun lam => symPot P
      fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ))) :=
  have h := QL.t2_08 (S := S) (symPot P fun lam => T ∈ₖ lam)
  have t := qsyl (qpotOut h) (qholdsLeft _ _ _)
  have g := qsyl h (qpotGiven P _)
  have r := qpowerRange h
  have a := qsyl (qimgMono ᗡₖ (qsyl r (QL.t3_26 _ _))) (q40_16 _ _)
  have b := qsyl (qimgMono ᗡₖ (qsyl r (QL.t3_27 _ _))) (q40_16 _ _)
  have c := q10_11_21 fun φ => qded (qallPowLift (x := Arg.app k φ) (qweak h) (QL.t3_27 _ _))
  have d := qsym22_41 (H := symPot P fun lam => T ∈ₖ lam) (S := S)
    (qput (qgivenProduct _)) (qput (qgivenProduct _))
  qcomp (qmprIff (qmpIff (qcomp (qsubTrans c b) a) d)
    ((qrelReferents T₍ₜₛ₎ₖ).at2Under (qrelReferents P₍ₜₛ₎ₖ) t t
      (G := fun lam ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ)
      (fun _ => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (Kind.ext_eqR (Arg.isKind _) _)))
    (qmprIff (qmpIff (qcomp (qsubTrans a c) b) (qsym22_41 (qput (qgivenProduct _)) (qput (qgivenProduct _))))
      ((qrelReferents P₍ₜₛ₎ₖ).at2Under (qrelReferents P₍ₜₛ₎ₖ) t g
        (G := fun lam ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ)
        (fun _ => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (Kind.ext_eqL (Arg.isKind _) _))
        fun _ => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- If H gives T ∈ Pot'P and xTx, x lies in the product of the converse domains of the powers of P under H. -/
theorem qloopPowers [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {x : Sym V k}
    (t : QThm S (imp H (symPot P fun lam => T ∈ₖ lam))) (r : QThm S (imp H (symHolds x T x))) :
    QThm S (imp H (x ∈ₖ pʻᗡₖ ʻʻₖ symPotCls P)) :=
  qallPowLift t (qallPowMake (qsyl r (qholdsGivenM _ _ _)) (qsyl r (qholdsLeft _ _ _)) fun _ =>
    qcdomHas (qtsInd (φ := fun U => symHolds x U x) (qextHoldsAny x x) (qpotOut (QL.t3_27 _ _))
      (fun _ => qprodIn (QL.t3_27 _ _) (qweak (qweak r))) (qweak r)))
/-- ✱93·53 `⊢ : S, T ∈ Pot'P . xSx . ⊃ . (∃y) . y(S | T)x`. PM prints no proof. S | T is a power by ✱91·343, and x is in
    the converse domain of every power if xSx (`qloopPowers`). -/
theorem q93_53 [Reducibility S] (P : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (symPot P fun lam => T ∈ₖ lam) (symPot P fun lam => U ∈ₖ lam))
      (symHolds x T x)) (symEx fun y => symHolds y (T ❘ₖ U) x)) :=
  qsyl (qallPowTake (qloopPowers (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
    (qsyl (QL.t3_26 _ _) (q91_343 P T U))) (qiffMp (qsym33_131 _ _))
/-- ✱93·54 `⊢ : S ∈ Pot'P . xSx . ⊃ . x ∈ p'ᗡ''Pot'P`. PM prints no proof. xTx holds for every power T of S, by
    induction; so x is in p'ᗡ''Pot'S, and the lemma of ✱93·52 takes that to the powers of P (`qallPowLift`). -/
theorem q93_54 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (symPot P fun lam => T ∈ₖ lam) (symHolds x T x))
      (symPot P fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam)) :=
  qmprIff (qloopPowers (QL.t3_26 _ _) (QL.t3_27 _ _))
    (qpotUnder (qsyl (QL.t3_26 _ _) (qpotGiven P _)) ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextMemCls x)))
/-- If H gives x in the field of P_po ∩̇ I, H gives xP_pox. -/
theorem qloopAt [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {x : Sym V k}
    (h : QThm S (imp H (x ∈ₖ symFldCls (P₍ₚₒ₎ₖ ∩̇ₖ 𝐈ₖ)))) : QThm S (imp H (symHolds x P₍ₚₒ₎ₖ x)) :=
  qexOut (qsyl h (qiffMp (qsym33_132 _ _))) fun _ => qorOut (QL.t3_27 _ _)
    (qextPut (G := fun y => symHolds x P₍ₚₒ₎ₖ y) (qextHoldsR _ _)
      (qsyl (qrMeetR (QL.t3_27 _ _)) (qiffMp (q50_1 _ _))) (qrMeetL (QL.t3_27 _ _)))
    (qextGet (G := fun y => symHolds y P₍ₚₒ₎ₖ x) (qextHoldsL _ _)
      (qsyl (qrMeetR (QL.t3_27 _ _)) (qiffMp (q50_1 _ _))) (qrMeetL (QL.t3_27 _ _)))
/-- ✱93·55 `⊢ . C'(P_po ∩̇ I) ⊂ p'ᗡ''Pot'P`. PM prints no proof. xP_pox gives a power with xTx (`qrpoAt`), and then
    `qloopPowers`. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star93_55_without_given`). -/
theorem q93_55 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ (P₍ₚₒ₎ₖ ∩̇ₖ 𝐈ₖ)) fun α => symPot P fun lam => α ⊂ₖ pʻᗡₖ ʻʻₖ lam) :=
  QThm.mp (q10_11 fun _ => qexOut (qsyl (qloopAt (P := P) (QL.t2_08 _)) (qiffMp (qrpoAt P _ _))) fun _ =>
    qloopPowers (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
    (qiffMpr ((qrelField.is (qgivenRInter _ _)).at2 (qpotIs hP) (G := fun α lam => α ⊂ₖ pʻᗡₖ ʻʻₖ lam)
      (fun _ => qextSubL _) fun α => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextSubR α)))
/-- ✱93·56 `⊢ : ∃̇!(P_po ∩̇ I) . ⊃ . ∃!p'ᗡ''Pot'P`. PM prints no proof. From ✱93·54 at a point and a power that ✱33·24
    and the definition of P_po give. -/
theorem q93_56 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (∃̇!ₖ (P₍ₚₒ₎ₖ ∩̇ₖ 𝐈ₖ)) (symPot P fun lam => ∃!ₖ (pʻᗡₖ ʻʻₖ lam))) :=
  qexOut (qiffMpr (qsym33_24 _)) fun φ =>
    let x := Arg.app k φ
    qexOut (qsyl (qloopAt (QL.t3_27 _ _)) (qiffMp (qrpoAt P x x))) fun _ =>
      qsyl (qsyl (QL.t3_27 _ _) (q93_54 P _ x))
        (qdescMono (G := fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam) _ fun _ => qexOfMem x _)

/-! ## The printed form of ✱93·132 -/
/-- ✱93·132 as the print of 1910 has it (p. 611): `min⃗_P'ᗡ'T = ᗡ'T − ᗡ'(T | P)`. -/
@[reducible] def QF.printed93_132 (P : Sym V (.rel k k)) (T : Sym V (.rel l k)) : QF V :=
  symDesc (symFnVia (𝐦𝐢𝐧ₖ P)⃗ₖ (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (ᗡₖ ʻₖ T) fun β =>
    symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun γ => α =ₖ β −ₖ γ
/-- It is refuted by P = Λ̇ and T = I in every kind that has a thing x which some φ! gives. -/
theorem refute93_132 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (.neg (QF.printed93_132 (Λ̇ₖ : Sym V (.rel k k)) 𝐈ₖ)) :=
  let I : Sym V (.rel k k) := 𝐈ₖ
  let N : Sym V (.rel k k) := Λ̇ₖ
  have r := qrnone (S := S) (k := k) (l := k)
  have m : QThm S (x ∈ₖ symDiff (symCdomCls I) (symCdomCls (I ❘ₖ N))) := QThm.mp (qandI
    (QThm.mp (QThm.mp ((Arg.isKind _).reflX hx) (qiffMpr (q50_1 x x))) (qcdomHas (QL.t2_08 _)))
    (QThm.mp hx (qrefute (H := symGiven x) (qcdomOut (QL.t3_27 _ _) fun _ => qprodOut (QL.t3_27 _ _) fun _ =>
      qclash (C := symHolds x N x) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qput (r _ _))) (qput (r _ _)))))
        (qiffMpr (qsym22_32 _ _ x))
  have e := qiffMp (((qrelMin N).via1 (qrelCdom.is qgivenIdent)).at3 (qrelCdom.is qgivenIdent)
    (qrelCdom.is (qgivenRProd I N)) (G := fun α β γ => α =ₖ β −ₖ γ) (fun _ _ => Kind.ext_eqL (Arg.isKind _) _)
      (fun _ γ => (qmapDiffL γ).ext (Kind.ext_eqR (Arg.isKind _) _))
        fun _ β => (qmapDiffR β).ext (Kind.ext_eqR (Arg.isKind _) _))
  QThm.mp hx (qrefute (H := symGiven x) (B := x ∈ₖ symFldCls N)
    (qsyl (qeqTake (qturnUnder (qsyl (QL.t3_27 _ _) e)) (qput m)) (qsyl (qsyl (qsyl (qiffMp (qsym22_32 _ _ x))
      (QL.t3_26 _ _)) (qiffMp (qsym22_33 _ _ x))) (QL.t3_27 _ _)))
    (qput (qfieldNone x)))
/-- ✱93·132 is false as printed: with P = Λ̇ and T = I the left side is null, and the right side is V. The things are
    here classes, of which Λ is one. -/
theorem check_star93_132_as_printed [Reducibility S] :
    QThm S (.neg (QF.printed93_132 (Λ̇ₖ : Sym V (.rel (.cls k) (.cls k))) 𝐈ₖ)) := refute93_132 qgivenNull
/-- For relations between terms ✱93·132, ✱93·22 and ✱93·274 hold as printed, ✱93·132 with its mended right side: each
    premise on a letter is a theorem there. -/
theorem check_star93_terms [Reducibility S] {a b : Ty} (P : Sym V (.rel (.ind a) (.ind a)))
    (T : Sym V (.rel (.ind b) (.ind a))) :
    QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => symDesc
      (ᗡₖ ʻₖ T) fun γ => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun δ => α =ₖ (β ∩ₖ γ) −ₖ δ) ∧
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => α ∈ₖ 𝐠𝐞𝐧ʻP) ∧
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α =ₖ sʻ𝐠𝐞𝐧ʻP ∪ₖ pʻᗡₖ ʻʻₖ lam) :=
  ⟨q93_132 (Arg.given_rel P) (Arg.given_rel T),
    q93_22 (Arg.given_rel P),
    q93_274 (Arg.given_rel P)⟩
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱93·101 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about B⃗'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_101_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => symDesc (ᗡₖ ʻₖ P) fun γ => α =ₖ β −ₖ γ) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsFn _ _ _))
/-- ✱93·103 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about B⃗'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_103_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => symDesc (ᗡₖ ʻₖ P) fun γ => α =ₖ β −ₖ γ) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsFn _ _ _))
/-- ✱93·111 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_111_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (((𝐦𝐢𝐧ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β =ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α)) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qdescOut _ fun _ => qfieldGiven _ _))
/-- ✱93·111 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about
    min⃗_P'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star93_111_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (((𝐦𝐢𝐧ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β =ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α)) :=
        fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsFn _ _ _))
/-- ✱93·112 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about B⃗'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_112_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐃ₖ ʻₖ P))
        fun β => α =ₖ β) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐃ₖ ʻₖ P)) fun α => symDesc
        (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐂ₖ ʻₖ P)) fun β => α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_26 _ _) (qassertsFn _ _ _)))
/-- ✱93·113 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_113_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (((𝐦𝐢𝐧ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β ⊂ₖ α ∩ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qdescOut _ fun _ => qfieldGiven _ _))
/-- ✱93·113 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about
    min⃗_P'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star93_113_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (((𝐦𝐢𝐧ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β ⊂ₖ α ∩ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsFn _ _ _))
/-- ✱93·116 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_116_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (((𝐦𝐚𝐱ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β =ₖ (α ∩ₖ γ) −ₖ (P ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qdescOut _ fun _ => qfieldGiven _ _))
/-- ✱93·116 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about
    max⃗_P'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star93_116_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (((𝐦𝐚𝐱ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β =ₖ (α ∩ₖ γ) −ₖ (P ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsFn _ _ _))
/-- ✱93·117 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about ᗡ'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_117_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P))
        fun β => α =ₖ β) (symDesc (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P)) fun α => symDesc
        (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (𝐂ₖ ʻₖ P)) fun β => α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_26 _ _)
      (qdescOut _ fun _ => qassertsDesc fun _ => qassertsFn _ _ _)))
/-- ✱93·118 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_118_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (((𝐦𝐚𝐱ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β ⊂ₖ α ∩ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qdescOut _ fun _ => qfieldGiven _ _))
/-- ✱93·118 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about
    max⃗_P'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star93_118_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (((𝐦𝐚𝐱ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β ⊂ₖ α ∩ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qassertsFn _ _ _))
/-- ✱93·12 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about ᗡ'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (ᗡₖ ʻₖ P) fun β => symDesc (𝐃ₖ ʻₖ P) fun γ => α =ₖ β −ₖ
        γ) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ P)
        fun δ => α −ₖ β =ₖ γ −ₖ δ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_26 _ _)
      (qdescOut _ fun _ => qassertsFn _ _ _)))
/-- ✱93·13 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (symFnVia ᗡₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ P))) fun α => symDesc
        (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsDesc fun _ => qassertsDesc
      fun _ => qfieldGiven _ _))
/-- ✱93·131 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about ᗡ'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_131_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P)) fun α => symDesc (ᗡₖ ʻₖ P) fun β => symDesc
        (ᗡₖ ʻₖ (P ❘ₖ P)) fun γ => α =ₖ β −ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsDesc fun _ => qassertsFn _ _ _))
/-- ✱93·132 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_132_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => symDesc
        (ᗡₖ ʻₖ T) fun γ => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun δ => α =ₖ (β ∩ₖ γ) −ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λ̇ₖ)) (qdescOut _ fun _ => qfieldGiven _ _))
/-- ✱93·132 is not a theorem for every Lean function T of the type of a relation between classes, in any system: it is
    about ᗡ'T, and so asserts that some φ! gives T. -/
theorem not_qthm_star93_132_without_given_T (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => symDesc
        (ᗡₖ ʻₖ T) fun γ => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun δ => α =ₖ (β ∩ₖ γ) −ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qassertsDesc fun _ => qassertsFn _ _ _))
/-- ✱93·22 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about B⃗'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => α ∈ₖ 𝐠𝐞𝐧ʻP) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsFn _ _ _))
/-- ✱93·221 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about ᗡ'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_221_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ (P ❘ₖ P)) fun β => α −ₖ β ∈ₖ 𝐠𝐞𝐧ʻP) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsFn _ _ _))
/-- ✱93·23 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about B⃗'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_23_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (symFnVia ιₖ (fun γ => γ) (𝐁ₖ⃗ₖ ʻₖ P)) fun κ => symPot P fun lam => 𝐠𝐞𝐧ʻP =ₖ κ ∪ₖ
        (𝐦𝐢𝐧ₖ P)⃗ₖ ʻʻₖ ᗡₖ ʻʻₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qassertsDesc fun _ => qassertsFn _ _ _))
/-- ✱93·261 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about Pot'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_261_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symPot P fun lam => symPotid P fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ) (symPot P fun lam => symDesc
        (ᗡₖ ʻₖ P) fun α => pʻᗡₖ ʻʻₖ lam ⊂ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_26 _ _) (qpotGiven _ _)))
/-- ✱93·271 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_271_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α −ₖ (sʻ𝐠𝐞𝐧ʻP) =ₖ pʻᗡₖ ʻʻₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱93·272 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_272_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => sʻ𝐠𝐞𝐧ʻP ⊂ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱93·273 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_273_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α −ₖ (pʻᗡₖ ʻʻₖ lam) =ₖ sʻ𝐠𝐞𝐧ʻP) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱93·274 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about C'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_274_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α =ₖ sʻ𝐠𝐞𝐧ʻP ∪ₖ pʻᗡₖ ʻʻₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱93·275 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about Pot'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_275_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot P fun lam => sʻ𝐠𝐞𝐧ʻP ∩ₖ pʻᗡₖ ʻʻₖ lam =ₖ Λₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱93·31 is not a theorem for every Lean function T of the type of a relation between classes, in any system: at P =
    Λ̇ the hypothesis holds, and the consequent, which is about ᗡ'T, asserts that some φ! gives T. -/
theorem not_qthm_star93_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc
        (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ (T ❘ₖ P))) fun β => P̆ₖ ʻʻₖ α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp qnullOne.1 (qthm_withRed (h Λ̇ₖ taggedRel)))
      (qassertsDesc fun _ => qassertsFn _ _ _))
/-- ✱93·412 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about Pot'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_412_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot P fun lam => symPot P fun ρ => P̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam ⊂ₖ pʻᗡₖ ʻʻₖ ρ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱93·431 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about Pot'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_431_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot P fun lam => symPot P fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR P ʻʻₖ ρ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱93·55 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about Pot'P, and so asserts that some φ! gives P. -/
theorem not_qthm_star93_55_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ (P₍ₚₒ₎ₖ ∩̇ₖ 𝐈ₖ)) fun α => symPot P fun lam => α ⊂ₖ pʻᗡₖ ʻʻₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qdescOut _ fun _ => qpotGiven _ _))
end CounterModels
end PM

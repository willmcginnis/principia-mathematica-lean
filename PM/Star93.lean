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

  What the number is for: B⃗'P, the terms with which the families of P begin, and the generations of P: B⃗'P, the terms
  one step from it and no more, and so on. The terms of C'P that belong to no generation are those of p'ᗡ''Pot'P
  (✱93·274·275). ✱93·1 to ✱93·12 are "also used in the theory of series" (p. 609).

  State of the file: a draft. All 57 are stated; a proof that is still to be written is `sorry`. PM's S is `T` in Lean,
  where S names the system, and where S and T both occur PM's T is `U`.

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

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In min⃗_P'ᗡ'T, min⃗_P'ᗡ'(I ↾ C'P) and ι'B⃗'P the inner description has the scope of
  ✱30·02 (`QF.symFnVia`). In ῐ'(D'P − ᗡ'P) there are two, and they have the scope of the proposition.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The transcription numbers ✱93·12 and ✱93·2 as ✱92·12 and ✱92·2 and loses the ∼ in
  the Dem. of ✱93·27. Two statements are mended here, as in the second edition: ✱93·132 is false in the print
  (`check_star93_132_as_printed`), and ✱93·31 lacks a ᗡ'.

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
  qkfunDiff (qmapMeetL _) (qmapImg P̆ₖ)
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
      (qmapDiff (qmapMeetL _) (qmapImg P̆ₖ)).ext (qextMemCls x)⟩
/-- so that some φ! gives min_P, whatever P is. -/
theorem qgivenMin [Reducibility S] (P : Sym V (.rel k k)) : QThm S (symGiven (𝐦𝐢𝐧ₖ P)) :=
  qgivenRel (qextMin P).1 (qextMin P).2
/-- ✱93·1 `⊢ : xBP . ≡ . x ∈ D'P − ᗡ'P` [✱21·3 . (✱93·01)] -/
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
/-- ✱93·101 `⊢ . B⃗'P = D'P − ᗡ'P` [✱93·1 . ✱32·18] P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_101 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => symDesc (ᗡₖ ʻₖ P) fun γ => α =ₖ β −ₖ γ) :=
  QThm.mp ((Arg.isKind _).reflX (qkfunBeg.1 P)) (qiffMpr ((qrelBeg.is hP).at3 (qrelDom.is hP) (qrelCdom.is hP) (G :=
    fun α β γ => α =ₖ β −ₖ γ)
    (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ γ => (qmapDiffL γ).ext (Kind.ext_eqR (Arg.isKind _) _))
    fun _ β => (qmapDiffR β).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱93·102 `⊢ : x = B'P . ≡ . x = ῐ'(D'P − ᗡ'P) . ≡ . D'P − ᗡ'P ∈ 1 . x ∈ D'P − ᗡ'P` [✱93·101 . ✱53·4] -/
theorem q93_102 [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) :
    QThm S (QF.and (iff (symDesc (𝐁ₖ ʻₖ P) fun z => x =ₖ z) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
      fun β => symDesc (ιₖ̆ₖ ʻₖ (α −ₖ β)) fun z => x =ₖ z)) (iff (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
      fun β => symDesc (ιₖ̆ₖ ʻₖ (α −ₖ β)) fun z => x =ₖ z) (QF.and (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α −ₖ β ∈ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => x ∈ₖ α −ₖ β)))) := sorry
/-- ✱93·103 `⊢ . B⃗'P = C'P − ᗡ'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_103 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => symDesc (ᗡₖ ʻₖ P) fun γ => α =ₖ β −ₖ γ) := sorry
/-- ✱93·104 `⊢ : xBR . ⊃ . R⃗_✱'x = ι'x . R⃗_po'x = Λ` -/
theorem q93_104 [Reducibility S] (x : Sym V k) (R : Sym V (.rel k k)) :
    QThm S (imp (symHolds x 𝐁ₖ R) (QF.and (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
      (symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun α => α =ₖ Λₖ))) := sorry
/-- ✱93·11 `⊢ : x min_P α . ≡ . x ∈ α ∩ C'P − P̆''α` [(✱93·02)] -/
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
/-- ✱93·111 `⊢ . min⃗_P'α = α ∩ C'P − P̆''α` [✱93·11 . ✱32·18] P and α have the premise that some φ! gives each, which
    PM does not print. -/
theorem q93_111 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (((𝐦𝐢𝐧ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β =ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α)) :=
  QThm.mp ((Arg.isKind _).reflX ((qkfunMin P).1 α)) (qiffMpr (((qrelMin P).is hα).at2 (qrelField.is hP)
    (G := fun β γ => β =ₖ (α ∩ₖ γ) −ₖ (P̆ₖ ʻʻₖ α)) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => (KMap.comp (qmapDiffL _) (qmapInterR α)).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱93·112 `⊢ . B⃗'P = min⃗_P'D'P = min⃗_P'C'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_112 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐃ₖ ʻₖ P))
      fun β => α =ₖ β) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐃ₖ ʻₖ P)) fun α => symDesc
      (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (𝐂ₖ ʻₖ P)) fun β => α =ₖ β)) := sorry
/-- ✱93·113 `⊢ . min⃗_P'α ⊂ α ∩ C'P` [✱93·111] P and α have the premise that some φ! gives each, which PM does not
    print. -/
theorem q93_113 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (((𝐦𝐢𝐧ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β ⊂ₖ α ∩ₖ γ) := sorry
/-- ✱93·114 `⊢ . max_P = min(P̆)` [(✱93·021)] -/
theorem q93_114 [Reducibility S] (P : Sym V (.rel k k)) : QThm S (𝐦𝐚𝐱ₖ P =ₖ 𝐦𝐢𝐧ₖ P̆ₖ) :=
  (Arg.isKind _).reflX (qgivenMin P̆ₖ)
/-- ✱93·115 `⊢ : x max_P α . ≡ . x ∈ α ∩ C'P − P''α` [✱93·11·114] -/
theorem q93_115 [Reducibility S] (x : Sym V k) (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (symHolds x (𝐦𝐚𝐱ₖ P) α) (symDesc (𝐂ₖ ʻₖ P) fun γ => x ∈ₖ (α ∩ₖ γ) −ₖ (P ʻʻₖ α))) := sorry
/-- ✱93·116 `⊢ . max⃗_P'α = α ∩ C'P − P''α` [✱93·115 . ✱32·18] P and α have the premise that some φ! gives each, which
    PM does not print. -/
theorem q93_116 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (((𝐦𝐚𝐱ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β =ₖ (α ∩ₖ γ) −ₖ (P ʻʻₖ α)) := sorry
/-- ✱93·117 `⊢ . B⃗'P̆ = max⃗_P'ᗡ'P = max⃗_P'C'P` [✱93·112·114] P has the premise that some φ! gives it, which PM does
    not print. -/
theorem q93_117 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P))
      fun β => α =ₖ β) (symDesc (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P)) fun α => symDesc
      (symFnVia ((𝐦𝐚𝐱ₖ P)⃗ₖ) (fun γ => γ) (𝐂ₖ ʻₖ P)) fun β => α =ₖ β)) := sorry
/-- ✱93·118 `⊢ . max⃗_P'α ⊂ α ∩ C'P` [✱93·116] P and α have the premise that some φ! gives each, which PM does not
    print. -/
theorem q93_118 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (((𝐦𝐚𝐱ₖ P)⃗ₖ) ʻₖ α) fun β => symDesc (𝐂ₖ ʻₖ P) fun γ => β ⊂ₖ α ∩ₖ γ) := sorry
/-- ✱93·12 `⊢ . B⃗'P̆ = ᗡ'P − D'P = C'P − D'P` [✱93·101·103 . ✱33·2·21·22] P has the premise that some φ! gives it,
    which PM does not print. -/
theorem q93_12 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (ᗡₖ ʻₖ P) fun β => symDesc (𝐃ₖ ʻₖ P)
      fun γ => α =ₖ β −ₖ γ) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => symDesc (𝐂ₖ ʻₖ P)
      fun γ => symDesc (𝐃ₖ ʻₖ P) fun δ => α −ₖ β =ₖ γ −ₖ δ)) := sorry
/-- ✱93·13 `⊢ . min⃗_P'ᗡ'(I ↾ C'P) = B⃗'P` [✱50·5·52 . ✱93·112] P has the premise that some φ! gives it, which PM does
    not print. -/
theorem q93_13 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (symFnVia ᗡₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ P)))
      fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ β) := sorry

/-! ## ✱93·131 to ✱93·275: gen'P -/
/-- ✱93·131 `⊢ . min⃗_P'ᗡ'P = ᗡ'P − ᗡ'P²`. P² is P | P (✱34·02). P has the premise that some φ! gives it, which PM does
    not print. -/
theorem q93_131 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ P)) fun α => symDesc (ᗡₖ ʻₖ P) fun β => symDesc
      (ᗡₖ ʻₖ (P ❘ₖ P)) fun γ => α =ₖ β −ₖ γ) := sorry
/-- min⃗_P'ᗡ'T = C'P ∩ ᗡ'T − ᗡ'(T | P) for the classes (✱93·132), for any P and T. -/
theorem qminCdom [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel l k)) :
    QThm S (symMinCls P (symCdomCls T) =ₖ (symFldCls P ∩ₖ symCdomCls T) −ₖ (symCdomCls (T ❘ₖ P))) :=
  qsymEqTrans ((qmapDiffL _).put (qsym22_51 _ _)) ((qmapDiffR _).put (qsymEqSymm (qsym37_32c T P)))
/-- ✱93·132 `⊢ . min⃗_P'ᗡ'T = C'P ∩ ᗡ'T − ᗡ'(T | P)`. The print (p. 611) lacks the factor C'P. It is false then, as for
    P = Λ̇ and T = I: `check_star93_132_as_printed`. The second edition has the factor (p. 582). P and T have the
    premise that some φ! gives each, which PM does not print. -/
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
      (fun _ δ => (KMap.comp (qmapDiffL δ) (qmapMeetL _)).ext (Kind.ext_eqR (Arg.isKind _) _))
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
/-- ✱93·2 `⊢ : α ∈ gen'P . ≡ . (∃T) . T ∈ Potid'P . α = min⃗_P'ᗡ'T` [✱37·67 . (✱93·03)] -/
theorem q93_2 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝐠𝐞𝐧ʻP) (symEx fun T => QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun β => α =ₖ β))) :=
  qiffTrans (qgenAt P α) (q10_11_281 fun _ => qandCongrR _ (qiffSymm (((qrelMin P).via1 (qrelCdom.is
    ((Arg.isKind _).red_p _))).at (Kind.ext_eqR (Arg.isKind _) α))))
/-- ✱93·21 `⊢ : α ∈ gen'P . ≡ . (∃T) . T ∈ Potid'P . α = ᗡ'T − ᗡ'(T | P)` [✱93·2·132] -/
theorem q93_21 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝐠𝐞𝐧ʻP) (symEx fun T => QF.and (symPotid P fun lam => T ∈ₖ lam) (symDesc (ᗡₖ ʻₖ T)
      fun β => symDesc (ᗡₖ ʻₖ (T ❘ₖ P)) fun γ => α =ₖ β −ₖ γ))) := sorry
/-- ✱93·22 `⊢ . B⃗'P ∈ gen'P` [✱93·2·13 . ✱91·35] P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_22 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => α ∈ₖ 𝐠𝐞𝐧ʻP) := sorry
/-- ✱93·221 `⊢ . ᗡ'P − ᗡ'P² ∈ gen'P` [✱93·2·131 . ✱91·351·23] P has the premise that some φ! gives it, which PM does not
    print. -/
theorem q93_221 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ (P ❘ₖ P)) fun β => α −ₖ β ∈ₖ 𝐠𝐞𝐧ʻP) := sorry
/-- ✱93·23 `⊢ . gen'P = ι'B⃗'P ∪ min⃗_P''ᗡ''Pot'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_23 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (symFnVia ιₖ (fun γ => γ) (𝐁ₖ⃗ₖ ʻₖ P)) fun κ => symPot P fun lam => 𝐠𝐞𝐧ʻP =ₖ κ ∪ₖ
      (𝐦𝐢𝐧ₖ P)⃗ₖ ʻʻₖ ᗡₖ ʻʻₖ lam) := sorry
/-- ✱93·231 `⊢ :. S, T ∈ Potid'P . S ≠ T . ⊃ : ᗡ'S ⊂ P̆''ᗡ'T . ∨ . ᗡ'T ⊂ P̆''ᗡ'S` -/
theorem q93_231 [Reducibility S] (P : Sym V (.rel k k)) (T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam)) (T ≠ₖ U))
      (.or (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (ᗡₖ ʻₖ U) fun β => α ⊂ₖ P̆ₖ ʻʻₖ β) (symDesc (ᗡₖ ʻₖ U)
      fun α => symDesc (ᗡₖ ʻₖ T) fun β => α ⊂ₖ P̆ₖ ʻʻₖ β))) := sorry
/-- ✱93·24 `⊢ : S, T ∈ Potid'P . S ≠ T . ⊃ . min⃗_P'ᗡ'S ∩ min⃗_P'ᗡ'T = Λ` -/
theorem q93_24 [Reducibility S] (P : Sym V (.rel k k)) (T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam)) (T ≠ₖ U))
      (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ)
      (fun γ => γ) (ᗡₖ ʻₖ U)) fun β => α ∩ₖ β =ₖ Λₖ)) := sorry
/-- ✱93·25 `⊢ . gen'P ∈ Cls² excl` -/
theorem q93_25 [Reducibility S] (P : Sym V (.rel k k)) : QThm S (𝐠𝐞𝐧ʻP ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) := sorry
/-- ✱93·26 `⊢ : S, T ∈ Potid'P . T ∈ | S''Pot'P . ⊃ . min⃗_P'ᗡ'S ∩ min⃗_P'ᗡ'T = Λ` -/
theorem q93_26 [Reducibility S] (P : Sym V (.rel k k)) (T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => U ∈ₖ lam))
      (symPot P fun lam => U ∈ₖ symProdR T ʻʻₖ lam)) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T))
      fun α => symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ U)) fun β => α ∩ₖ β =ₖ Λₖ)) := sorry
/-- ✱93·261 `⊢ . p'ᗡ''Pot'P = p'ᗡ''Potid'P . p'ᗡ''Pot'P ⊂ ᗡ'P`. P has the premise that some φ! gives it, which PM does
    not print. -/
theorem q93_261 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (symPot P fun lam => symPotid P fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ)
      (symPot P fun lam => symDesc (ᗡₖ ʻₖ P) fun α => pʻᗡₖ ʻʻₖ lam ⊂ₖ α)) := sorry
/-- ✱93·27 `⊢ :. x ∈ C'P . ⊃ : x ∼∈ s'gen'P . ≡ . x ∈ p'ᗡ''Pot'P` -/
theorem q93_27 [Reducibility S] (P : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ P) fun α => x ∈ₖ α) (iff (x ∼∈ₖ sʻ𝐠𝐞𝐧ʻP)
      (symPot P fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam))) := sorry
/-- ✱93·271 `⊢ . C'P − s'gen'P = p'ᗡ''Pot'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_271 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α −ₖ (sʻ𝐠𝐞𝐧ʻP) =ₖ pʻᗡₖ ʻʻₖ lam) := sorry
/-- ✱93·272 `⊢ . s'gen'P ⊂ C'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_272 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => sʻ𝐠𝐞𝐧ʻP ⊂ₖ α) := sorry
/-- ✱93·273 `⊢ . C'P − p'ᗡ''Pot'P = s'gen'P` [✱93·271·272 . ✱24·492] P has the premise that some φ! gives it, which PM
    does not print. -/
theorem q93_273 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α −ₖ (pʻᗡₖ ʻʻₖ lam) =ₖ sʻ𝐠𝐞𝐧ʻP) := sorry
/-- ✱93·274 `⊢ . C'P = s'gen'P ∪ p'ᗡ''Pot'P` [✱24·411 . ✱93·271·272] P has the premise that some φ! gives it, which PM
    does not print. -/
theorem q93_274 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ P) fun α => symPot P fun lam => α =ₖ sʻ𝐠𝐞𝐧ʻP ∪ₖ pʻᗡₖ ʻʻₖ lam) := sorry
/-- ✱93·275 `⊢ . s'gen'P ∩ p'ᗡ''Pot'P = Λ` [✱93·271 . ✱24·21] P has the premise that some φ! gives it, which PM does not
    print. -/
theorem q93_275 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symPot P fun lam => sʻ𝐠𝐞𝐧ʻP ∩ₖ pʻᗡₖ ʻʻₖ lam =ₖ Λₖ) := sorry

/-! ## ✱93·3 to ✱93·431: generations of a one-many relation -/
/-- ✱93·3 `⊢ : P ∈ 1 → Cls . T ∈ Potid'P . ⊃ . min⃗_P'ᗡ'T = T̆''B⃗'P` -/
theorem q93_3 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid P fun lam => T ∈ₖ lam)) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ)
      (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ T̆ₖ ʻʻₖ β)) := sorry
/-- ✱93·31 `⊢ : P ∈ 1 → Cls . ⊃ . P̆''min⃗_P'ᗡ'T = min⃗_P'ᗡ'(T | P)`. The print (p. 613) lacks the ᗡ' before (T | P),
    and the formula has no meaning then. The Dem. has it, and so has the second edition (p. 585). T has the premise that
    some φ! gives it, which PM does not print. -/
theorem q93_31 [Reducibility S] (P : Sym V (.rel k k)) {T : Sym V (.rel l k)} (hT : QThm S (symGiven T)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => symDesc
      (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ (T ❘ₖ P))) fun β => P̆ₖ ʻʻₖ α =ₖ β)) := sorry
/-- ✱93·32 `⊢ :. P ∈ 1 → Cls . ⊃ : α ∈ gen'P . ≡ . (∃T) . T ∈ Potid'P . α = T̆''B⃗'P` [✱93·2·3] -/
theorem q93_32 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (α ∈ₖ 𝐠𝐞𝐧ʻP) (symEx fun T => QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ T̆ₖ ʻʻₖ β)))) := sorry
/-- ✱93·33 `⊢ : P ∈ 1 → Cls . α ∈ gen'P . ⊃ . P̆''α ∈ gen'P` [✱93·2·31 . ✱91·28·281] -/
theorem q93_33 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ∈ₖ 𝐠𝐞𝐧ʻP)) (P̆ₖ ʻʻₖ α ∈ₖ 𝐠𝐞𝐧ʻP)) := sorry
/-- ✱93·34 `⊢ : P ∈ 1 → Cls . ⊃ . P̆''B⃗'P ∈ gen'P` [✱93·22·33] -/
theorem q93_34 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => P̆ₖ ʻʻₖ α ∈ₖ 𝐠𝐞𝐧ʻP)) := sorry
/-- ✱93·35 `⊢ : P ∈ 1 → Cls . α ∈ gen'P . T ∈ Potid'P . ⊃ . T̆''α ∈ gen'P` -/
theorem q93_35 [Reducibility S] (P : Sym V (.rel k k)) (α : Sym V (.cls k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ∈ₖ 𝐠𝐞𝐧ʻP)) (symPotid P fun lam => T ∈ₖ lam))
      (T̆ₖ ʻʻₖ α ∈ₖ 𝐠𝐞𝐧ʻP)) := sorry
/-- ✱93·36 `⊢ : P ∈ 1 → Cls . ⊃ . s'gen'P = P̆_✱''B⃗'P` -/
theorem q93_36 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => sʻ𝐠𝐞𝐧ʻP =ₖ P✱ₖ̆ₖ ʻʻₖ α)) := sorry
/-- ✱93·37 `⊢ : P ∈ 1 → Cls . ⊃ . C'P = P̆_✱''B⃗'P ∪ p'ᗡ''Pot'P` [✱93·274·36] -/
theorem q93_37 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => symPot P
      fun lam => α =ₖ P✱ₖ̆ₖ ʻʻₖ β ∪ₖ pʻᗡₖ ʻʻₖ lam)) := sorry
/-- ✱93·38 `⊢ :. P ∈ 1 → Cls . ⊃ : x ∈ p'ᗡ''Pot'P . ≡ . P⃗_✱'x ⊂ ᗡ'P . x ∈ C'P` -/
theorem q93_38 [Reducibility S] (P : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (symPot P fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam) (QF.and (symDesc (P✱ₖ⃗ₖ ʻₖ x)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β) (symDesc (𝐂ₖ ʻₖ P) fun α => x ∈ₖ α)))) := sorry
/-- ✱93·381 `⊢ :. P ∈ Cls → 1 . ⊃ : x ∈ p'ᗡ''Pot'P̆ . ≡ . P⃖_✱'x ⊂ D'P . x ∈ C'P` -/
theorem q93_381 [Reducibility S] (P : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symPot P̆ₖ fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam) (QF.and (symDesc (P✱ₖ⃖ₖ ʻₖ x)
      fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β) (symDesc (𝐂ₖ ʻₖ P) fun α => x ∈ₖ α)))) := sorry
/-- ✱93·382 `⊢ :. P ∈ 1 → 1 . ⊃ : x ∈ p'ᗡ''Pot'P ∩ p'ᗡ''Pot'P̆ . ≡ . P⃗_✱'x ∪ P⃖_✱'x ⊂ D'P ∩ ᗡ'P . x ∈ C'P`
    [✱93·38·381·261 . ✱90·31·311] -/
theorem q93_382 [Reducibility S] (P : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (symPot P fun lam => symPot P̆ₖ fun ρ => x ∈ₖ pʻᗡₖ ʻʻₖ lam ∩ₖ pʻᗡₖ ʻʻₖ ρ)
      (QF.and (symDesc (P✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (P✱ₖ⃖ₖ ʻₖ x) fun β => symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc
      (ᗡₖ ʻₖ P) fun δ => α ∪ₖ β ⊂ₖ γ ∩ₖ δ) (symDesc (𝐂ₖ ʻₖ P) fun α => x ∈ₖ α)))) := sorry
/-- ✱93·4 `⊢ : P ∈ 1 → Cls . ᗡ'P ⊂ D'P . ∃!B⃗'P . T ∈ Potid'P . ⊃ . ∃!min⃗_P'ᗡ'T` -/
theorem q93_4 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P)
      fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => ∃!ₖ α)) (symPotid P fun lam => T ∈ₖ lam))
      (symDesc (symFnVia ((𝐦𝐢𝐧ₖ P)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ T)) fun α => ∃!ₖ α)) := sorry
/-- ✱93·41 `⊢ : P ∈ 1 → Cls . ᗡ'P ⊂ D'P . ∃!B⃗'P . ⊃ . gen'P ∈ Cls ex² excl` [✱93·2·4·25 . ✱84·13 . ✱24·63] -/
theorem q93_41 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P)
      fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => ∃!ₖ α)) (𝐠𝐞𝐧ʻP ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)) := sorry
/-- ✱93·412 `⊢ . P̆''p'ᗡ''Pot'P ⊂ p'ᗡ''Pot'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_412 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symPot P fun lam => symPot P fun ρ => P̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam ⊂ₖ pʻᗡₖ ʻʻₖ ρ) := sorry
/-- ✱93·42 `⊢ : P ∈ 1 → Cls . ⊃ . P̆''p'ᗡ''Pot'P = p'ᗡ''Pot'P` -/
theorem q93_42 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPot P fun lam => symPot P fun ρ => P̆ₖ ʻʻₖ pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ)) := sorry
/-- ✱93·431 `⊢ . p'ᗡ''Pot'P = p'ᗡ''| P''Pot'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_431 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symPot P fun lam => symPot P fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ symProdR P ʻʻₖ ρ) := sorry

/-! ## ✱93·5 to ✱93·56: propositions without proof -/
/-- ✱93·5 `⊢ : T ∈ Potid'P . ⊃ . P⃗_ts'T = P⃗_st'T = T |''Potid'P = | T''Potid'P`. PM prints ✱93·5 to ✱93·56 "without
    proof, merely for the sake of their intrinsic interest" (p. 616). -/
theorem q93_5 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symPotid P fun lam => T ∈ₖ lam) (QF.and (QF.and (symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T) fun lam => symDesc
      (P₍ₛₜ₎ₖ⃗ₖ ʻₖ T) fun ρ => lam =ₖ ρ) (symDesc (P₍ₛₜ₎ₖ⃗ₖ ʻₖ T) fun lam => symPotid P
      fun ρ => lam =ₖ symProdL T ʻʻₖ ρ)) (symPotid P fun lam => symPotid P fun ρ => symProdL
      T ʻʻₖ lam =ₖ symProdR T ʻʻₖ ρ))) := sorry
/-- ✱93·51 `⊢ : T ∈ Pot'P . ⊃ . Pot'T ⊂ P⃗_ts'T ⊂ Pot'P`. The chain is the product of its two links. -/
theorem q93_51 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symPot P fun lam => T ∈ₖ lam) (QF.and (symPot T fun lam => symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T)
      fun ρ => lam ⊂ₖ ρ) (symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T) fun lam => symPot P fun ρ => lam ⊂ₖ ρ))) := sorry
/-- ✱93·52 `⊢ : T ∈ Pot'P . ⊃ . p'ᗡ''Pot'T = p'ᗡ''P⃗_ts'T = p'ᗡ''Pot'P` -/
theorem q93_52 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symPot P fun lam => T ∈ₖ lam) (QF.and (symPot T fun lam => symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T)
      fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ) (symDesc (P₍ₜₛ₎ₖ⃗ₖ ʻₖ T) fun lam => symPot P
      fun ρ => pʻᗡₖ ʻʻₖ lam =ₖ pʻᗡₖ ʻʻₖ ρ))) := sorry
/-- ✱93·53 `⊢ : S, T ∈ Pot'P . xSx . ⊃ . (∃y) . y(S | T)x` -/
theorem q93_53 [Reducibility S] (P : Sym V (.rel k k)) (T U : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (QF.and (symPot P fun lam => T ∈ₖ lam) (symPot P fun lam => U ∈ₖ lam))
      (symHolds x T x)) (symEx fun y => symHolds y (T ❘ₖ U) x)) := sorry
/-- ✱93·54 `⊢ : S ∈ Pot'P . xSx . ⊃ . x ∈ p'ᗡ''Pot'P` -/
theorem q93_54 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (imp (QF.and (symPot P fun lam => T ∈ₖ lam) (symHolds x T x))
      (symPot P fun lam => x ∈ₖ pʻᗡₖ ʻʻₖ lam)) := sorry
/-- ✱93·55 `⊢ . C'(P_po ∩̇ I) ⊂ p'ᗡ''Pot'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q93_55 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐂ₖ ʻₖ (P₍ₚₒ₎ₖ ∩̇ₖ 𝐈ₖ)) fun α => symPot P fun lam => α ⊂ₖ pʻᗡₖ ʻʻₖ lam) := sorry
/-- ✱93·56 `⊢ : ∃̇!(P_po ∩̇ I) . ⊃ . ∃!p'ᗡ''Pot'P` -/
theorem q93_56 [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (∃̇!ₖ (P₍ₚₒ₎ₖ ∩̇ₖ 𝐈ₖ)) (symPot P fun lam => ∃!ₖ (pʻᗡₖ ʻʻₖ lam))) := sorry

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
end PM

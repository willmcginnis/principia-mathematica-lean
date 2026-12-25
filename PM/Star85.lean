import PM.Star84
import PM.KindCoupleClasses
import PM.KindRelationSums
import PM.KindSubclassSelections
/-!
  ✱85: miscellaneous propositions (1910 print, pp. 549–560; summary pp. 549–551, numbered items pp. 551–560). The print
  has 47 numbered items: the definition ✱85·5 (p. 556) and 46 propositions, ✱85·1 to ✱85·81, all proved here.

    ✱85·5   P ↧ y = ↓y''P⃗'y   Df   (`QF.symCouplesTo`; `QF.symCouplesOf`, `P↧ₖ`, for P↧)

  What the number is for: ✱85·44 "is the source of the associative law in cardinal multiplication" (p. 549); ✱85·53 and
  ✱85·54 reduce selections for any relation to selections from a class of classes; ✱85·63 is on Zermelo's axiom, which
  is not assumed. PM's S is `T` in Lean, where S names the system, and λ is `lam`.

  Types. The letters are of any kinds that the formula allows, but that in ✱85·601 α and κ have one kind of things below
  them, though nothing in the formula binds the two. In ✱85·22 to ✱85·44 X, M and N select from classes of relations,
  and in ✱85·3 to ✱85·34 P relates relations to things, as PM says (p. 554). In ✱85·7 to ✱85·71 R relates classes to
  classes or to classes of classes.

  Corrected here. ✱85·72 is false in the print, which has (S''β) ↿ S ∈ 1 → 1 where (S''λ) ↿ S ∈ 1 → 1 is needed. The
  second edition prints the same (p. 534), and no list of errata that was looked at has it. At the end of the file the
  printed form is refuted (`check_star85_72_as_printed`). ✱111·3 of Vol. II, which cites the proposition, has λ.

  Conditions that PM does not print. 27 of the 46 have a premise, on 38 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱85·24, ·241, ·245, ·25, ·26, ·27, ·41, ·43 and ·52.
  - On α: ✱85·63.
  - On κ: ✱85·61 and ·62.
  - On λ: ✱85·7, ·701, ·702 and ·71.
  - On P and x: ✱85·51.
  - On P and α: ✱85·53, ·54 and ·55.
  - On P and λ: ✱85·11.
  - On Q and λ: ✱85·1, ·112, ·12 and ·14.
  - On α and κ: ✱85·601.
  - On κ and λ: ✱85·45.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 19
  propositions ask nothing of their letters. Without the premises on any of its letters none of the 27 is a theorem
  for every Lean function in their place (the counter-models at the end, one for each of the 38 letters). For
  relations between terms and classes of terms each of the premises is a theorem; four such cases are in
  `check_star85_terms`.

  Scope, as in PM/Star51.lean, PM/Star80.lean and PM/Star81.lean: each printed description has the smallest printed
  proposition around it as its scope, and the one written first has the larger scope. In X'P_Δ'α, R'T'β, R'Cl'β,
  ᗡ'ṡ'D'X, ∈_Δ'D'R, ∈_Δ'Cl ex'α and ∈_Δ'(ι'∈_Δ'κ ∪ ι'∈_Δ'λ) the inner description has the scope of ✱30·02
  (`QF.symFnVia`). s'κ, ṡ'λ, R''κ and P_Δ''κ are classes or relations that PM defines, and no descriptions. P ↧ y is
  short for a formula with the description P⃗'y.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. Beside ✱85·72 no slip was found in a statement.
  Every line of the Dem.s was also read for a line that is false, or that needs a hypothesis that is not printed. Beside
  lines (3) and (4) of ✱85·72 none was found. That is one reading, and no program tried the lines.

  The ledger `data/star85_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q85_1` is ✱85·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k l : Arg}
/-- ✱85·5 `P ↧ y = ↓y''P⃗'y` Df (p. 556): "the class of all couples whose relatum is y while the referent has the
    relation P to y" (p. 551). P⃗'y is a description, so that this is a macro that takes the proposition around it, as x
    ↓ y is (✱55·01): `symCouplesTo P y G` is G(P ↧ y). -/
@[reducible] def symCouplesTo (P : Sym V (.rel k l)) (y : Sym V l) (G : Sym V (.cls (.rel k l)) → QF V) : QF V :=
  symDesc (symFn (symReferents P) y) fun α => G (symImg (symDownR y) α)
/-- P↧, by ✱38·01: μ̂ŷ(μ = P ↧ y). It stands in P↧''α (✱85·52) and in ∈↧'α (✱85·601). -/
@[reducible] def symCouplesOf (P : Sym V (.rel k l)) : Sym V (.rel (.cls (.rel k l)) l) := fun μ y =>
  symCouplesTo P y fun ν => symEq μ ν
end QF
/-- `P↧ₖ`, PM's P↧ (✱85·5 with ✱38·01) -/
scoped postfix:max "↧ₖ" => QF.symCouplesOf
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {i j k l : Arg}

/-! ## ✱85·1 to ✱85·14 -/
section Referents
variable (Q : Sym V (.rel k l)) (lam : Sym V (.cls l))
/-- ✱85·1 `⊢ : Q ↾ λ ∈ Cls → 1 . ⊃ . D''Q_Δ'λ = D''∈_Δ'Q⃗''λ`. By ✱81·3, once for Q and once for ∈, ∈⃗''Q⃗''λ being
    Q⃗''λ. PM has ✱84·412 for the second. Q and λ (`lam` in Lean) have the premise that some φ! gives each, which PM
    does not print (`not_qthm_star85_1_without_given_Q`, `not_qthm_star85_1_without_given_lambda`). -/
theorem q85_1 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) :=
  let κ := Q⃗ₖ ʻʻₖ lam
  have g : QThm S (symGiven κ) := (qkfunImg _).1 _
  have a := (qrelSels hQ).is hlam
  have b := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is g
  have u := qsyl (qcomp (QL.t2_08 _) (qeqSelf (qput g))) (q81_3 hQ hlam κ)
  have w := qsyl (qcomp (qrefMany Q lam) (qput (qmembersImage g))) (q81_3 qgivenMembership g κ)
  have r := qsyl u (qiffMp (a.at ((qkfunImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
  have t := qsyl w (qiffMp (b.at ((qkfunImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
  qsyl (qeqTransUnder r (qturnUnder t)) (qiffMpr (a.at2 b
    (fun _ => (qkfunImg _).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun _ => (qkfunImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- If H implies M ∈ P_Δ'Q''λ, it implies D'(M | Q ↾ λ) = D'M for the classes that the two are. -/
theorem qselsProdDom [Reducibility S] {H : QF V} {P M : Sym V (.rel j k)} {Q : Sym V (.rel k l)}
    {lam : Sym V (.cls l)} (m : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ))) :
    QThm S (imp H (symDomCls (M ❘ₖ (Q ↾ₖ lam)) =ₖ symDomCls M)) :=
  qdomOverAny M _ (qsubOfEq (qeqTransUnder (qselsCdom m) (qturnUnder (qput (qsym37_401 Q lam)))))
/-- If a predicative function gives λ and H implies M ∈ P_Δ'Q⃗''λ, then H implies M | Q⃗ ↾ λ ∈ (P | Q⃗)_Δ'λ. -/
theorem qselsByRefs [Reducibility S] {H : QF V} {P M : Sym V (.rel j (.cls k))}
    (Q : Sym V (.rel k l)) {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam))
    (m : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun μ => M ∈ₖ μ))) :
    QThm S (imp H (symDesc ((P ❘ₖ Q⃗ₖ)𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ (Q⃗ₖ ↾ₖ lam) ∈ₖ μ)) :=
  have t : QThm S (lam ⊂ₖ symCdomCls Q⃗ₖ) := q10_11 fun θ =>
    have g := (Arg.isKind (S := S) l).red_p θ
    qcdomHas (qput (QThm.mp ((Arg.isKind _).reflX ((qkfunReferents Q).1 (Arg.app l θ)))
      (qiffMpr ((qrelReferents Q).val _ g))))
  qselsProd m (qselsMake (qput (qkfunReferents Q).given) (qput (QThm.mp (qrelReferents Q).one (q71_26 _ _)))
    (qput (qsym35_441 _ _)) (qlimCdom (qput hlam) (qput t))) (qsubOfEq (qput (qsym37_401 _ _)))
/-- ✱85·11 `⊢ : Q⃗ ↾ λ ∈ 1 → 1 . ⊃ . D''(P | Q⃗)_Δ'λ = D''P_Δ'Q⃗''λ`. The two halves at each class, by the lemmas of
    ✱82·23, ✱82·231 and ✱82·2. PM takes it from ✱82·32. P and λ (`lam` in Lean) have the premise that some φ! gives
    each, which PM does not print (`not_qthm_star85_11_without_given_P`, `not_qthm_star85_11_without_given_lambda`).
    -/
theorem q85_11 [Reducibility S] {P : Sym V (.rel j (.cls k))} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp (Q⃗ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc ((P ❘ₖ Q⃗ₖ)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) :=
  let T := Q⃗ₖ
  let A := symSelectionCls (P ❘ₖ T) lam
  let B := symSelectionCls P (T ʻʻₖ lam)
  let H := T ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ
  have a := (qrelSels (S := S) (qgivenRProd P T)).is hlam
  have b := (qrelSels hP).is ((qkfunImg T).1 lam)
  have eq : QThm S (imp H (𝐃ₖ ʻʻₖ A =ₖ 𝐃ₖ ʻʻₖ B)) :=
    qsymEqH ((qkfunImg _).1 _) ((qkfunImg _).1 _) fun φ =>
      let X := Arg.app (.cls j) φ
      have u := a.at ((qkfunImg 𝐃ₖ).ext (qextMemCls X))
      have v := b.at ((qkfunImg 𝐃ₖ).ext (qextMemCls X))
      qimpIffTransL (qiffSymm u) (qimpIffTransR (qiffIn
        (qdomsOut (QL.t3_27 _ _) fun ρ =>
          let R := Arg.app (.rel j l) ρ
          let U := symDesc ((P ❘ₖ T)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ
          let W := QF.and (QF.and H (symDesc ((P ❘ₖ T)𝚫ₖ ʻₖ lam) fun μ => X ∈ₖ 𝐃ₖ ʻʻₖ μ))
            (QF.and U (X =ₖ symDomCls R))
          have r : QThm S (imp W U) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
          have t : QThm S (imp W H) := qweak (QL.t3_26 _ _)
          have m := qselsThrough (qput hP) t r
          have e := qsyl (qselsReturn (qoneR t) r) (qkfunDom.2 _ _)
          qdomsIn m (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qeqTransUnder e (qselsProdDom m))))
        (qdomsOut (QL.t3_27 _ _) fun ρ =>
          let M := Arg.app (.rel j (.cls k)) ρ
          let U := symDesc (P𝚫ₖ ʻₖ (T ʻʻₖ lam)) fun μ => M ∈ₖ μ
          let W := QF.and (QF.and H (symDesc (P𝚫ₖ ʻₖ (T ʻʻₖ lam)) fun μ => X ∈ₖ 𝐃ₖ ʻʻₖ μ))
            (QF.and U (X =ₖ symDomCls M))
          have m : QThm S (imp W U) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
          qdomsIn (qselsByRefs Q hlam m)
            (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qturnUnder (qselsProdDom m))))) v)
  qsyl eq (qiffMpr (a.at2 b (fun _ => (qkfunImg _).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun _ => (qkfunImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱85·111 `⊢ : M ∈ ∈_Δ'Q⃗''λ . ⊃ . D'(M | Q⃗ ↾ λ) = D'M` [✱82·3] By the lines of ✱82·3 (`qselsProdDom`). -/
theorem q85_111 [Reducibility S] (M : Sym V (.rel k (.cls k))) : QThm S (imp
    (symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun μ => M ∈ₖ μ)
    (symDesc (𝐃ₖ ʻₖ (M ❘ₖ (Q⃗ₖ ↾ₖ lam))) fun γ => symDesc (𝐃ₖ ʻₖ M) fun δ => γ =ₖ δ)) :=
  have m := QL.t2_08 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun μ => M ∈ₖ μ)
  qmprIff (qselsProdDom m) (qrelDom.at2Under qrelDom (qput (qgivenRProd _ _)) (qsyl (qselsOne m) (qmemGiven _ _))
    (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱85·112 `⊢ : M ∈ ∈_Δ'Q⃗''λ . ⊃ . M | Q⃗ ↾ λ ∈ Q_Δ'λ` [✱82·221 ∈, Q⃗/P, Q . ✱62·26] The hint, by the lines of
    ✱82·221 (`qselsByRefs`). Q and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star85_112_without_given_Q`, `not_qthm_star85_112_without_given_lambda`). -/
theorem q85_112 [Reducibility S] (M : Sym V (.rel k (.cls k))) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun μ => M ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ (Q⃗ₖ ↾ₖ lam) ∈ₖ μ)) :=
  qselsSwap (qselsByRefs Q hlam (QL.t2_08 _)) (qput hQ)
    (qturnUnder (qput (QThm.mp (q62_26 hQ) (qmapLimL lam _ _))))
/-- ✱85·12 `⊢ : Q⃗ ↾ λ ∈ 1 → 1 . ⊃ . D''Q_Δ'λ = D''∈_Δ'Q⃗''λ`. PM's Dem., with ✱85·11 for ✱82·32. Q and λ (`lam` in
    Lean) have the premise that some φ! gives each, which PM does not print (`not_qthm_star85_12_without_given_Q`,
    `not_qthm_star85_12_without_given_lambda`). -/
theorem q85_12 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp (Q⃗ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) :=
  let G := fun μ : Sym V (.cls (.rel k l)) =>
    symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν
  have g : Kind.Ext S (Arg.el (.cls (.rel k l))) G :=
    Kind.ext_desc (F := fun ν μ => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν) _ fun _ =>
      (qkfunImg _).ext (Kind.ext_eqL (Arg.isKind _) _)
  have a := qsyl (q85_11 Q qgivenMembership hlam) (qselsOut g)
  qsyl (qextPut g (qselsSame (qput hQ) (qput (qgivenRProd _ _)) (qput (QThm.mp (q62_26 hQ) (qmapLimL lam _ _)))) a)
    (qiffMpr (((qrelSels hQ).is hlam).at g))
/-- ✱85·13 `⊢ : Q⃗ ↾ λ ∈ 1 → 1 . R ∈ Q_Δ'λ . ⊃ . R | Cnv'Q⃗ ∈ ∈_Δ'Q⃗''λ`. PM adds that ✱82·231 requires only Q⃗ ↾ λ ∈
    Cls → 1 (p. 552). It is so for Q⃗, which is in 1 → Cls, but ✱82·231 is false with that hypothesis; the second
    edition has not the sentence (p. 527). PM's Dem., with the lemma of ✱82·23 (`qselsThrough`) for ✱82·231. -/
theorem q85_13 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (imp
    (QF.and (Q⃗ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
    (symDesc (𝐂𝐧𝐯ₖ ʻₖ Q⃗ₖ) fun N => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun μ => R ❘ₖ N ∈ₖ μ)) :=
  have r := QL.t3_27 (S := S) (Q⃗ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)
  have e := qsyl (qselsGivenRel r) (qgivenImp (G := fun P => P =ₖ ϵₖ ❘ₖ P⃗ₖ)
    (KMap.extEq .id (KMap.comp (Double.symRProd.2.2 ϵₖ) qkfunSagitta.2))
    (fun φ => q62_26 ((Arg.isKind _).red_p φ)) Q)
  have a := qselsSwap r (qput (qgivenRProd _ _)) (qsyl e (qmapLimL lam _ _))
  qsyl (qselsThrough (qput qgivenMembership) (QL.t3_26 _ _) a)
    (qiffMpr ((qrelCnv.is (qkfunReferents Q).given).at
      (KMap.ext (Double.symRProd.2.2 R) (qextMemDesc _))))
/-- ✱85·14 `⊢ : Q ↾ λ ∈ Cls → 1 . ⊃ . Q_Δ'λ sm ∈_Δ'Q⃗''λ`. PM's Dem., with ✱81·21 at ∈ for ✱84·41. Q and λ (`lam` in
    Lean) have the premise that some φ! gives each, which PM does not print (`not_qthm_star85_14_without_given_Q`,
    `not_qthm_star85_14_without_given_lambda`). -/
theorem q85_14 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  have g := (qkfunImg (S := S) Q⃗ₖ).1 lam
  have a := (qrelSels hQ).is hlam
  have b := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is g
  have u := qsyl (qsyl (q81_21 hQ hlam) (QL.t3_27 _ _)) (qiffMp (a.at2 a
    (fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsL 𝐬𝐦ₖ _)) fun _ => qextHoldsR 𝐬𝐦ₖ _))
  have v := qsyl (qsyl (qsyl (qrefMany Q lam) (q81_21 qgivenMembership g)) (QL.t3_27 _ _)) (qiffMp (b.at2 b
    (fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsL 𝐬𝐦ₖ _)) fun _ => qextHoldsR 𝐬𝐦ₖ _))
  have e := qsyl (q85_1 hQ hlam) (qiffMp (a.at2 b (fun _ => (qkfunImg _).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun _ => (qkfunImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
  have w := qextGet (G := fun X => symHolds X 𝐬𝐦ₖ (symSelectionCls Q lam)) (qextHoldsL _ _) e u
  qsyl (qsyl (qcomp (qsyl w (qsimTurn _ _)) v) (q73_32 _ _ _))
    (qiffMpr (a.at2 b (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => qextHoldsR 𝐬𝐦ₖ _))
end Referents

/-! ## ✱85·21 to ✱85·28 -/
section SumOfClasses
variable (P : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l))) (X : Sym V (.rel (.rel k l) (.cls (.rel k l))))
/-- ✱85·21 `⊢ : α ∈ κ . M ∈ P_Δ's'κ . ⊃ . M ↾ α ∈ P_Δ'α` [✱80·6 . ✱40·13] The hint, by the lemma of ✱80·6
    (`qselsLess`), since α is given by α ∈ κ only. -/
theorem q85_21 [Reducibility S] (M : Sym V (.rel k l)) (α : Sym V (.cls l)) : QThm S (imp
    (QF.and (α ∈ₖ κ) (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => M ∈ₖ μ)) (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ↾ₖ α ∈ₖ μ)) :=
  have a := QL.t3_26 (S := S) (α ∈ₖ κ) (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => M ∈ₖ μ)
  qselsLess (QL.t3_27 _ _) (qsyl a (qmemGiven _ _)) (qsyl a (q40_13 _ _))
/-- C under H, if H implies that R has to μ the relation (M↾) | (κ ↿ P̆_Δ), and C follows under H at every value α
    from α ∈ κ, R = M ↾ α, μP_Δα and μ = P_Δ'α, for the class that P_Δ'α is. -/
theorem qpartsOut [Reducibility S] {H C : QF V} {P M R : Sym V (.rel k l)} {κ : Sym V (.cls (.cls l))}
    {μ : Sym V (.cls (.rel k l))} (h : QThm S (imp H (symHolds R (symLimCdomL M ❘ₖ (κ ↿ₖ P𝚫ₖ̆ₖ)) μ)))
    (h1 : ∀ θ, QThm S (imp (QF.and H (QF.and (QF.and (Arg.app (.cls l) θ ∈ₖ κ) (R =ₖ M ↾ₖ Arg.app (.cls l) θ))
      (QF.and (symHolds μ P𝚫ₖ (Arg.app (.cls l) θ)) (μ =ₖ symSelectionCls P (Arg.app (.cls l) θ))))) C)) :
    QThm S (imp H C) :=
  qprodOut h fun θ =>
    have a := qsyl (QL.t3_27 (S := S) H (QF.and (symHolds R (symLimCdomL M) (Arg.app (.cls l) θ))
      (symHolds (Arg.app (.cls l) θ) (κ ↿ₖ P𝚫ₖ̆ₖ) μ))) (QL.t3_27 _ _)
    have b := qsyl a (qiffMp (qsym35_1 _ _ _ _))
    have s := qconvOut (qsyl b (QL.t3_27 _ _))
    qsyl (qcomp (QL.t3_26 _ _) (qcomp (qcomp (qsyl b (QL.t3_26 _ _)) (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      ((Double.symLimCdom.left M).half _ _))) (qcomp s (qsyl s (qsyl (qiffMp (qselsAt _ _ _)) (QL.t3_27 _ _)))))) (h1 θ)
/-- (M ↾ α) has to P_Δ'α, for the class that P_Δ'α is, the relation (M↾) | (κ ↿ P̆_Δ) under H, for a value α of the
    variable, if H implies α ∈ κ and that a predicative function gives P. -/
theorem qpartsIn [Reducibility S] {H : QF V} {P M : Sym V (.rel k l)} {κ : Sym V (.cls (.cls l))} {θ : V (Arg.cls l).ty}
    (hP : QThm S (imp H (symGiven P))) (h : QThm S (imp H (Arg.app (.cls l) θ ∈ₖ κ))) :
    QThm S (imp H (symHolds (M ↾ₖ Arg.app (.cls l) θ) (symLimCdomL M ❘ₖ (κ ↿ₖ P𝚫ₖ̆ₖ))
      (symSelectionCls P (Arg.app (.cls l) θ)))) :=
  have g := (Arg.isKind (V := V) (.cls l)).red_p (S := S) θ
  qprodIn (qput (QThm.mp ((Arg.isKind _).reflX (qgivenLimCdom _ _)) (qiffMpr ((Double.symLimCdom.left M).val _ g))))
    (qsyl (qcomp h (qconvIn (qsyl (qcomp (qcomp hP (qput g)) (qput ((Arg.isKind _).reflX ((qkfunSels _).1 _))))
      (qiffMpr (qselsAt _ _ _)))))
      (qiffMpr (qsym35_1 _ _ _ _)))
/-- R ∈ μ under H, if H implies M ∈ P_Δ's'κ, α ∈ κ, R = M ↾ α and μ = P_Δ'α, for the class that P_Δ'α is. -/
theorem qpartsMem [Reducibility S] {H : QF V} {P M R : Sym V (.rel k l)} {κ : Sym V (.cls (.cls l))}
    {α : Sym V (.cls l)} {μ : Sym V (.cls (.rel k l))} (m : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => M ∈ₖ μ)))
    (h : QThm S (imp H (α ∈ₖ κ))) (e : QThm S (imp H (R =ₖ M ↾ₖ α))) (e' : QThm S (imp H (μ =ₖ symSelectionCls P α))) :
    QThm S (imp H (R ∈ₖ μ)) :=
  qeqTakeR e' (qextPut (G := fun R => R ∈ₖ symSelectionCls P α) (qextMem _) e
    (qselsToCls (qselsLess m (qsyl h (qmemGiven _ _)) (qsyl h (q40_13 _ _)))))
/-- ✱85·22 `⊢ : M ∈ P_Δ's'κ . ⊃ . M↾ | κ ↿ P̆_Δ ∈ ∈_Δ'P_Δ''κ . ṡ'D'(M↾ | κ ↿ P̆_Δ) = M`. M↾ | κ ↿ P̆_Δ is (M↾) | (κ ↿
    P̆_Δ), and P̆_Δ is the converse of P_Δ (p. 552). PM's parts, had at values (`qpartsOut`, `qpartsIn`, `qpartsMem`).
    That one λ has one M ↾ α: if λ is P_Δ'α and P_Δ'β, a common member has α and β for its converse domain. PM goes by
    P_Δ ↾ κ ∈ 1 → 1, and by ✱41·35 for line (7). -/
theorem q85_22 [Reducibility S] (M : Sym V (.rel k l)) : QThm S (imp (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => M ∈ₖ μ) (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => symLimCdomL M ❘ₖ (κ ↿ₖ P𝚫ₖ̆ₖ) ∈ₖ μ)
    (symDesc (𝐃ₖ ʻₖ (symLimCdomL M ❘ₖ (κ ↿ₖ P𝚫ₖ̆ₖ))) fun γ => ṡʻγ =ₖ M))) :=
  let H := symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => M ∈ₖ μ
  let N := symLimCdomL M ❘ₖ (κ ↿ₖ P𝚫ₖ̆ₖ)
  have m : QThm S (imp H H) := QL.t2_08 _
  have hP : QThm S (imp H (symGiven P)) := qselsGivenRel m
  qcomp (qselsMake (qput qgivenMembership)
      (qoneMake (qgivenRProd _ _) fun φ ψ θ => qpartsOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun a =>
        qpartsOut (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) fun b =>
          let R := Arg.app (.rel k l) φ
          let T := Arg.app (.rel k l) ψ
          let μ := Arg.app (.cls (.rel k l)) θ
          let α := Arg.app (.cls l) a
          let β := Arg.app (.cls l) b
          let A := QF.and (QF.and (α ∈ₖ κ) (R =ₖ M ↾ₖ α)) (QF.and (symHolds μ P𝚫ₖ α) (μ =ₖ symSelectionCls P α))
          let B := QF.and (QF.and (β ∈ₖ κ) (T =ₖ M ↾ₖ β)) (QF.and (symHolds μ P𝚫ₖ β) (μ =ₖ symSelectionCls P β))
          let K := QF.and H (QF.and (symHolds R N μ) (symHolds T N μ))
          have u : QThm S (imp (QF.and (QF.and K A) B) A) := qweak (QL.t3_27 _ _)
          have w : QThm S (imp (QF.and (QF.and K A) B) B) := QL.t3_27 _ _
          have eR := qsyl u (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
          have eT := qsyl w (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
          have r := qpartsMem (qweak (qweak (qweak m))) (qsyl u (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) eR
            (qsyl u (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          have gP := qweak (A := B) (qweak (A := A) (qweak (A := QF.and (symHolds R N μ) (symHolds T N μ)) hP))
          have e := qselsArgEq (qselsOfCls gP (qeqTake (qsyl u (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) r))
            (qselsOfCls gP (qeqTake (qsyl w (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) r))
          qeqTransUnder eR (qeqTransUnder (qsyl e (qmapLim M _ _)) (qturnUnder eT)))
      (qrSubOf fun _ _ => qpartsOut (QL.t3_27 _ _) fun _ => qsyl (qpartsMem (qweak (qweak m))
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qiffMpr (q62_1 _ _)))
      (qclsEqUnder (qput (qkfunCdom.1 _)) (qput ((qkfunImg _).1 _)) fun θ => qiffIn
        (qcdomOut (QL.t3_27 _ _) fun _ => qpartsOut (QL.t3_27 _ _) fun _ =>
          have a := qsyl (QL.t3_27 (S := S) _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
          qsyl (qexIn (G := fun Y => QF.and (Y ∈ₖ κ) (symHolds (Arg.app (.cls (.rel k l)) θ) P𝚫ₖ Y))
            (Kind.ext_and (qextMem κ) (qextHoldsR P𝚫ₖ _)) (qsyl a (qmemGiven _ _))
            (qcomp a (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))) (qiffMpr (qsym37_1 _ _ _)))
        (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_1 _ _ _))) fun _ =>
          qextPut (G := fun μ => μ ∈ₖ symCdomCls N) (qextMem _)
            (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qiffMp (qselsAt _ _ _)) (QL.t3_27 _ _)))
            (qcdomHas (qpartsIn (qweak (qweak hP)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))))
    (qdomPut (qput (qgivenRProd _ _)) (qmapRSum.ext (Kind.ext_eqL (Arg.isKind _) _))
      (qrelEqUnder (qput (qgivenRSum _)) (qsyl (qselsOne m) (qmemGiven M _)) fun _ _ => qiffIn
        (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (q41_11 _ _ _))) fun _ =>
          qdomOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun _ => qpartsOut (QL.t3_27 _ _) fun _ =>
            qlimL (qrEqTake (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
              (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
        (qexOut (qsyl (qmpIff (qcdomHas (QL.t3_27 _ _)) (qselsArg (qweak m) _)) (qiffMp (q40_11 _ _))) fun _ =>
          qrSubTake (qsyl (qdomHas (qpartsIn (M := M) (qweak (qweak hP)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
            (q41_13 _ _)) (qlimIn (qweak (QL.t3_27 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
/-- P_Δ'α ∈ P_Δ''κ under H, for the class that P_Δ'α is, if some φ! gives P and H implies α ∈ κ. -/
theorem qselsImgIn [Reducibility S] {H : QF V} {P : Sym V (.rel k l)} {κ : Sym V (.cls (.cls l))} {α : Sym V (.cls l)}
    (hP : QThm S (symGiven P)) (a : QThm S (imp H (α ∈ₖ κ))) : QThm S (imp H (symSelectionCls P α ∈ₖ P𝚫ₖ ʻʻₖ κ)) :=
  qsyl (qexIn (G := fun Y => QF.and (Y ∈ₖ κ) (symSelectionCls P α =ₖ symSelectionCls P Y)) (Kind.ext_and (qextMem _)
    ((qkfunSels P).ext (Kind.ext_eqR (Arg.isKind _) _))) (qsyl a (qmemGiven _ _))
    (qcomp a (qeqSelf (qput ((qkfunSels P).1 _))))) (qiffMpr ((qrelSels hP).mem _ _))
/-- G(X'P_Δ'α) under H is G(X'P_Δ'α) with the class that P_Δ'α is, if H implies that predicative functions give P and
    α. -/
theorem qselsValuePut [Reducibility S] {m : Arg} {H : QF V} {P : Sym V (.rel k l)} {α : Sym V (.cls l)}
    (hP : QThm S (imp H (symGiven P))) (hα : QThm S (imp H (symGiven α))) (X : Sym V (.rel m (.cls (.rel k l))))
    (G : Sym V m → QF V) : QThm S (imp H (iff (symDesc (symFnVia X (fun μ => μ) (P𝚫ₖ ʻₖ α)) G)
      (symDesc (X ʻₖ symSelectionCls P α) G))) :=
  qdescCongrUnder G fun _ => qselsUnder hP hα (qextHoldsR X _)
/-- ✱85·24 `⊢ . P_Δ's'κ ⊂ ṡ''D''∈_Δ'P_Δ''κ`. PM's Dem. P has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star85_24_without_given`). -/
theorem q85_24 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => μ ⊂ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν) :=
  have p := qrelSels hP
  have e := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership
  QThm.mp (q10_11 fun φ =>
    have m := QL.t2_08 (S := S) (Arg.app (.rel k l) φ ∈ₖ symSelectionCls P (sʻκ))
    have a := qsyl (qselsOfCls (qput hP) m) (q85_22 P κ (Arg.app (.rel k l) φ))
    qsumDomsIn (qselsToCls (qsyl a (QL.t3_26 _ _))) (qturnUnder (qsyl a (qsyl (QL.t3_27 _ _)
      (qrelDom.imp _ (qmapRSum.ext (Kind.ext_eqL (Arg.isKind _) _)))))))
    (qiffMpr ((p.is (qgivenSum _)).at2 (e.is ((qkfunImg _).1 _)) (fun _ => qextSubL _)
      fun _ => (KMap.comp (qmapImg _) (qmapImg _)).ext (qextSubR _)))
/-- ✱85·241 `⊢ : X ∈ ∈_Δ'P_Δ''κ . α ∈ κ . ⊃ . X'P_Δ'α ∈ P_Δ'α`. PM's Dem. P has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star85_241_without_given`). -/
theorem q85_241 [Reducibility S] (α : Sym V (.cls l)) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ) (α ∈ₖ κ))
    (symDesc (symFnVia X (fun μ => μ) (P𝚫ₖ ʻₖ α)) fun M => symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ)) :=
  have x := QL.t3_26 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ) (α ∈ₖ κ)
  have a := QL.t3_27 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ) (α ∈ₖ κ)
  have g := qsyl a (qmemGiven _ _)
  have s := qsyl x (q83_2 X (P𝚫ₖ ʻʻₖ κ) (symSelectionCls P α))
  have v := qmpIff (qmpIff (qselsImgIn hP a) (qsyl s (QL.t3_26 _ _))) (qsyl s (QL.t3_27 _ _))
  qmprIff (qmprIff v (qdescIffUnder _ fun _ => qselsUnder (qput hP) g (qextMemCls _)))
    (qselsValuePut (qput hP) g X fun M => symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ)
/-- C under H, if H implies X ∈ ∈_Δ'P_Δ''κ and u(ṡ'D'X)y, for the class that D'X is, and C follows under H at all
    values R and α from α ∈ κ, y ∈ α, uRy, R ∈ P_Δ'α and RX(P_Δ'α), for the class that P_Δ'α is. -/
theorem qsumSelOut [Reducibility S] {H C : QF V} {P : Sym V (.rel k l)} {κ : Sym V (.cls (.cls l))}
    {X : Sym V (.rel (.rel k l) (.cls (.rel k l)))} {u : Sym V k} {y : Sym V l}
    (x : QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ)))
    (h : QThm S (imp H (symHolds u (ṡʻ(symDomCls X)) y)))
    (h1 : ∀ ρ θ, QThm S (imp (QF.and H (QF.and (QF.and (QF.and (Arg.app (.cls l) θ ∈ₖ κ) (y ∈ₖ Arg.app (.cls l) θ))
      (symHolds u (Arg.app (.rel k l) ρ) y))
      (QF.and (symDesc (P𝚫ₖ ʻₖ Arg.app (.cls l) θ) fun μ => Arg.app (.rel k l) ρ ∈ₖ μ)
        (symHolds (Arg.app (.rel k l) ρ) X (symSelectionCls P (Arg.app (.cls l) θ)))))) C)) : QThm S (imp H C) :=
  qexOut (qsyl h (qiffMp (q41_11 _ _ _))) fun ρ => qdomOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun μ =>
    let R := Arg.app (.rel k l) ρ
    let ν := Arg.app (.cls (.rel k l)) μ
    let K := QF.and (QF.and H (QF.and (R ∈ₖ symDomCls X) (symHolds u R y))) (symHolds R X ν)
    have r : QThm S (imp K (symHolds R X ν)) := QL.t3_27 _ _
    have x' : QThm S (imp K _) := qweak (qweak x)
    qexOut (qsyl (qmpIff (qcdomHas r) (qselsArg x' _)) (qiffMp (qsym37_1 _ _ _))) fun θ =>
      let α := Arg.app (.cls l) θ
      have a := QL.t3_27 (S := S) K (QF.and (α ∈ₖ κ) (symHolds ν P𝚫ₖ α))
      have s := qsyl (qsyl a (QL.t3_27 _ _)) (qiffMp (qselsAt _ _ _))
      have e := qsyl s (QL.t3_27 _ _)
      have m := qselsOfCls (qsyl s (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
        (qeqTake e (qweak (qsyl (qrSubTake (qselsSub x') r) (qiffMp (q62_1 _ _)))))
      have w : QThm S (imp _ (symHolds u R y)) := qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      qsyl (qcomp (qweak (qweak (QL.t3_26 _ _))) (qcomp (qcomp (qcomp (qsyl a (QL.t3_26 _ _))
        (qmpIff (qcdomHas w) (qselsArg m _))) w) (qcomp m
          (qextGet (G := fun ν => symHolds R X ν) (qextHoldsR X _) e (qweak r))))) (h1 ρ θ)
/-- α = β under H, if H implies κ ∈ Cls² excl, α, β ∈ κ, x ∈ α and x ∈ β. -/
theorem qexclSame [Reducibility S] {H : QF V} {κ : Sym V (.cls (.cls k))} {α β : Sym V (.cls k)} {x : Sym V k}
    (h : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))) (a : QThm S (imp H (α ∈ₖ κ))) (b : QThm S (imp H (β ∈ₖ κ)))
    (m : QThm S (imp H (x ∈ₖ α))) (n : QThm S (imp H (x ∈ₖ β))) : QThm S (imp H (α =ₖ β)) :=
  qmanyOut (qexclMany h) (qlimIn (qsyl m (qiffMpr (q62_1 _ _))) a) (qlimIn (qsyl n (qiffMpr (q62_1 _ _))) b)
/-- ✱85·243 `⊢ : κ ∈ Cls² excl . X ∈ ∈_Δ'P_Δ''κ . ⊃ . ṡ'D'X ∈ 1 → Cls`. At a common relatum of two members of D'X: it
    is in α and in β, so that α = β by ✱84·14 (`qsumSelOut`, `qexclSame`). PM shows the members identical if their
    converse domains meet, and uses ✱72·32. -/
theorem q85_243 [Reducibility S] :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ))
    (symDesc (𝐃ₖ ʻₖ X) fun γ => ṡʻγ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  let H := QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ)
  have x : QThm S (imp H _) := QL.t3_27 _ _
  qdomPut (qsyl (qselsOne x) (qmemGiven X _)) (qmapRSum.ext (qextMem _))
    (qoneMake (qgivenRSum _) fun φ ψ θ => qsumSelOut (qweak x) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun ρ a =>
      qsumSelOut (qweak (qweak x)) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) fun σ b =>
        let R := Arg.app (.rel k l) ρ
        let T := Arg.app (.rel k l) σ
        let α := Arg.app (.cls l) a
        let β := Arg.app (.cls l) b
        let y := Arg.app l θ
        let A := QF.and (QF.and (QF.and (α ∈ₖ κ) (y ∈ₖ α)) (symHolds (Arg.app k φ) R y))
          (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => R ∈ₖ μ) (symHolds R X (symSelectionCls P α)))
        let B := QF.and (QF.and (QF.and (β ∈ₖ κ) (y ∈ₖ β)) (symHolds (Arg.app k ψ) T y))
          (QF.and (symDesc (P𝚫ₖ ʻₖ β) fun μ => T ∈ₖ μ) (symHolds T X (symSelectionCls P β)))
        let K := QF.and H (QF.and (symHolds (Arg.app k φ) (ṡʻ(symDomCls X)) y)
          (symHolds (Arg.app k ψ) (ṡʻ(symDomCls X)) y))
        have u : QThm S (imp (QF.and (QF.and K A) B) A) := qweak (QL.t3_27 _ _)
        have w : QThm S (imp (QF.and (QF.and K A) B) B) := QL.t3_27 _ _
        have g : QThm S (imp (QF.and (QF.and K A) B) H) := qweak (qweak (QL.t3_26 _ _))
        have u1 := qsyl u (QL.t3_26 _ _)
        have w1 := qsyl w (QL.t3_26 _ _)
        have e := qexclSame (qsyl g (QL.t3_26 _ _)) (qsyl u1 (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
          (qsyl w1 (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qsyl u1 (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
          (qsyl w1 (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
        have eR := qoneOut (qselsOne (qsyl g x)) (qsyl w (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qextGet (G := fun ν => symHolds R X ν) (qextHoldsR X _) (qsyl e ((qkfunSels P).2 _ _))
            (qsyl u (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
        qoneOut (qselsOne (qsyl u (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qsyl u1 (QL.t3_27 _ _))
          (qrEqTake eR (qsyl w1 (QL.t3_27 _ _))))
/-- ✱85·244 `⊢ : X ∈ ∈_Δ'P_Δ''κ . ⊃ . ṡ'D'X ⪽ P`. At a couple of ṡ'D'X, by the lemma of ✱85·243. -/
theorem q85_244 [Reducibility S] :
    QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ) (symDesc (𝐃ₖ ʻₖ X) fun γ => ṡʻγ ⪽ₖ P)) :=
  have x := QL.t2_08 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ)
  qdomPut (qsyl (qselsOne x) (qmemGiven X _)) (qmapRSum.ext (qextRSubL _))
    (qrSubOf fun _ _ => qsumSelOut (qweak x) (QL.t3_27 _ _) fun _ _ =>
      qrSubTake (qselsSub (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
        (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
/-- ᗡ'ṡ'D'X = s'κ under H, for the classes that ᗡ'… and D'X are, if some φ! gives P and H implies X ∈ ∈_Δ'P_Δ''κ. -/
theorem qsumSelCdom [Reducibility S] {H : QF V} {P : Sym V (.rel k l)} {κ : Sym V (.cls (.cls l))}
    {X : Sym V (.rel (.rel k l) (.cls (.rel k l)))} (hP : QThm S (symGiven P))
    (x : QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ))) :
    QThm S (imp H (symCdomCls (ṡʻ(symDomCls X)) =ₖ sʻκ)) :=
  qclsEqUnder (qput (qkfunCdom.1 _)) (qput (qgivenSum _)) fun θ => qiffIn
    (qcdomOut (QL.t3_27 _ _) fun _ => qsumSelOut (qweak (qweak x)) (QL.t3_27 _ _) fun _ _ =>
      qsyl (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (q40_141 _ _ _))
    (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (q40_11 _ _))) fun _ =>
      have x' := qweak (qweak x)
      qcdomOut (qmprIff (qselsImgIn hP (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qselsArg x' _)) fun _ =>
        have r := qselsOfCls (qput hP) (qsyl (qrSubTake (qselsSub (qweak x')) (QL.t3_27 _ _)) (qiffMp (q62_1 _ _)))
        qcdomOut (qmprIff (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qselsArg r (Arg.app l θ))) fun _ =>
          qcdomHas (qrSubTake (qsyl (qdomHas (qweak (QL.t3_27 _ _))) (q41_13 _ _)) (QL.t3_27 _ _)))
/-- ✱85·245 `⊢ : X ∈ ∈_Δ'P_Δ''κ . ⊃ . ᗡ'ṡ'D'X = s'κ`. The two inclusions at each term, by the lemma of ✱85·243. PM has
    ᗡ''D'X = κ by ✱50·17, and then ✱41·44. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star85_245_without_given`). -/
theorem q85_245 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ)
    (symDesc (symFnVia ᗡₖ (fun γ => ṡʻγ) (𝐃ₖ ʻₖ X)) fun δ => δ =ₖ sʻκ)) :=
  have x := QL.t2_08 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ)
  qmprIff (qsumSelCdom hP x) (qviaPut qrelCdom qrelRSum.1 (qdomPut (qsyl (qselsOne x) (qmemGiven X _))
    (Kind.ext_eqL (Arg.isKind _) _) (qeqSelf (qput (qkfunDom.1 _)))) (Kind.ext_eqL (Arg.isKind _) _))
/-- ✱85·25 `⊢ : κ ∈ Cls² excl . X ∈ ∈_Δ'P_Δ''κ . ⊃ . ṡ'D'X ∈ P_Δ's'κ` [✱85·243·244·245 . ✱80·14] The hint. P has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star85_25_without_given`). -/
theorem q85_25 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ))
    (symDesc (𝐃ₖ ʻₖ X) fun γ => symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => ṡʻγ ∈ₖ μ)) :=
  let H := QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ)
  have x : QThm S (imp H _) := QL.t3_27 _ _
  qdomPut (qsyl (qselsOne x) (qmemGiven X _)) (qmapRSum.ext (qextMemDesc _)) (qselsMake (qput hP)
    (qsyl (q85_243 P κ X) (qrelDom.imp X (qmapRSum.ext (qextMem _))))
    (qsyl (qsyl x (q85_244 P κ X)) (qrelDom.imp X (qmapRSum.ext (qextRSubL _)))) (qsumSelCdom hP x))
/-- ✱85·26 `⊢ : κ ∈ Cls² excl . ⊃ . ṡ''D''∈_Δ'P_Δ''κ ⊂ P_Δ's'κ`. PM's Dem. P has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star85_26_without_given`). -/
theorem q85_26 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν ⊂ₖ μ)) :=
  have p := qrelSels hP
  have e := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership
  qmprIff (q10_11_21 fun _ => qded (qsumDomsOut (QL.t3_27 _ _) fun ξ =>
      qselsToCls (qextPut (G := fun M => symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => M ∈ₖ μ) (qextMemDesc _)
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qsyl (qcomp (qweak (QL.t3_26 _ _))
          (qselsOfCls (qput qgivenMembership) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (q85_25 κ (Arg.app _ ξ) hP))
          (qrelDom.imp _ (qmapRSum.ext (qextMemDesc _)))))))
    (qput ((e.is ((qkfunImg _).1 _)).at2 (p.is (qgivenSum _)) (G := fun ν μ => 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν ⊂ₖ μ)
      (fun _ => (KMap.comp (qmapImg _) (qmapImg _)).ext (qextSubL _)) fun _ => qextSubR _))
/-- P_Δ's'κ = ṡ''D''∈_Δ'P_Δ''κ under H, for the classes that the descriptions are, if some φ! gives P and H implies
    κ ∈ Cls² excl. -/
theorem qsumDomsAll [Reducibility S] {H : QF V} {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {κ : Sym V (.cls (.cls l))} (h : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))) :
    QThm S (imp H (symSelectionCls P (sʻκ) =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ (P𝚫ₖ ʻʻₖ κ))) :=
  have p := qrelSels hP
  have e := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership
  have m := KMap.comp (qmapImg (S := S) (𝐬̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))))
    (qmapImg (𝐃ₖ : Sym V (.rel (.cls (.rel k l)) (.rel (.rel k l) (.cls (.rel k l))))))
  qmpIff (qcomp (qput (QThm.mp (q85_24 κ hP) (qiffMp ((p.is (qgivenSum _)).at2 (e.is ((qkfunImg _).1 _))
      (fun _ => qextSubL _) fun _ => m.ext (qextSubR _)))))
    (qsyl (qsyl h (q85_26 κ hP)) (qiffMp ((e.is ((qkfunImg _).1 _)).at2 (p.is (qgivenSum _))
      (fun _ => m.ext (qextSubL _)) fun _ => qextSubR _))))
    (qsym22_41 (qput ((qkfunSels P).1 _)) (qput ((qkfunImg _).1 _)))
/-- ✱85·27 `⊢ : κ ∈ Cls² excl . ⊃ . P_Δ's'κ = ṡ''D''∈_Δ'P_Δ''κ` [✱85·24·26] The hint. P has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star85_27_without_given`). -/
theorem q85_27 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν)) :=
  qmprIff (qsumDomsAll hP (QL.t2_08 _)) (qput (((qrelSels hP).is (qgivenSum _)).at2
    ((qrelSels qgivenMembership).is ((qkfunImg _).1 _)) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
    fun _ => (KMap.comp (qmapImg _) (qmapImg _)).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱85·28 `⊢ : κ ∈ Cls² excl . ⊃ . ∈_Δ's'κ = ṡ''D''∈_Δ'∈_Δ''κ` [✱85·27 ∈/P] The hint. -/
theorem q85_28 [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))) : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (ϵₖ𝚫ₖ ʻʻₖ κ)) fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν)) :=
  q85_27 κ qgivenMembership
end SumOfClasses

/-! ## ✱85·3 to ✱85·34: P relates relations to things -/
section OfRelations
variable (P M N : Sym V (.rel (.rel i j) l)) (α : Sym V (.cls l))
/-- ✱85·3 `⊢ : M ∈ P_Δ'α . z ∈ α . ⊃ . M'z ⪽ ṡ'D'M . M'z ⪽ ṡ'P⃗'z`. "The conditions of significance here and in
    ✱85·31·32·33·34 require D'P ⊂ Rel" (p. 554): P relates relations to things. PM's Dem. -/
theorem q85_3 [Reducibility S] (z : Sym V l) : QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ) (z ∈ₖ α))
    (QF.and (symDesc (M ʻₖ z) fun R => symDesc (𝐃ₖ ʻₖ M) fun γ => R ⪽ₖ ṡʻγ)
      (symDesc (M ʻₖ z) fun R => symDesc (P⃗ₖ ʻₖ z) fun γ => R ⪽ₖ ṡʻγ))) :=
  let H := QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ) (z ∈ₖ α)
  have m : QThm S (imp H _) := QL.t3_26 _ _
  have a : QThm S (imp H _) := QL.t3_27 _ _
  have v := qsyl (qcomp (qselsOne m) (qmprIff a (qselsArg m z))) (qoneHas M z)
  qcomp (qimpMpH v (qdescMonoH _ fun _ => qded (qdomPut (qweak (qsyl (qselsOne m) (qmemGiven M _)))
      (qmapRSum.ext (qextRSubR _)) (qsyl (qdomHas (QL.t3_27 _ _)) (q41_13 _ _)))))
    (qimpMpH v (qdescMonoH _ fun _ => qded (qmprIff (qsyl (qsyl (qrSubTake (qweak (qselsSub m)) (QL.t3_27 _ _))
        (qiffMpr (qmemReferents P _ _))) (q41_13 _ _))
      ((qrelReferents P).atUnder (qweak (qsyl a (qmemGiven _ _))) (qmapRSum.ext (qextRSubR _))))))
/-- Q ⪽ Q' under H, at values of the variables, if H implies the hypothesis of ✱85·31, M, N ∈ P_Δ'α, ṡ'D'M = ṡ'D'N, for
    the classes that D'M and D'N are, QMz and Q'Nz: a couple of Q is in a member of D'N, and that is Q'. -/
theorem qvaluesSub [Reducibility S] {H : QF V} {P M N : Sym V (.rel (.rel i j) l)} {α : Sym V (.cls l)}
    {φ ψ : V (Arg.rel i j).ty} {θ : V l.ty}
    (d : QThm S (imp H (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => ṡʻγ ∩̇ₖ ṡʻδ =ₖ Λ̇ₖ))))
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ))) (b : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ α) fun μ => N ∈ₖ μ)))
    (e : QThm S (imp H (ṡʻ(symDomCls M) =ₖ ṡʻ(symDomCls N))))
    (h : QThm S (imp H (symHolds (Arg.app (.rel i j) φ) M (Arg.app l θ))))
    (h' : QThm S (imp H (symHolds (Arg.app (.rel i j) ψ) N (Arg.app l θ)))) :
    QThm S (imp H (Arg.app (.rel i j) φ ⪽ₖ Arg.app (.rel i j) ψ)) :=
  qrSubOf fun u v =>
    have c := QL.t3_27 (S := S) H (symHolds (Arg.app i u) (Arg.app (.rel i j) φ) (Arg.app j v))
    qexOut (qsyl (qrEqTake (qweak e) (qrSubTake (qsyl (qdomHas (qweak h)) (q41_13 _ _)) c)) (qiffMp (q41_11 _ _ _)))
      fun ρ => qdomOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun χ =>
        let K := QF.and (QF.and H (symHolds (Arg.app i u) (Arg.app (.rel i j) φ) (Arg.app j v)))
          (QF.and (Arg.app (.rel i j) ρ ∈ₖ symDomCls N) (symHolds (Arg.app i u) (Arg.app (.rel i j) ρ) (Arg.app j v)))
        let L := QF.and K (symHolds (Arg.app (.rel i j) ρ) N (Arg.app l χ))
        have n : QThm S (imp L _) := QL.t3_27 _ _
        have r : QThm S (imp L (symHolds (Arg.app i u) (Arg.app (.rel i j) ρ) (Arg.app j v))) :=
          qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        have up : ∀ {C : QF V}, QThm S (imp H C) → QThm S (imp L C) := fun x => qweak (qweak (qweak x))
        have z : QThm S (imp L (Arg.app l χ =ₖ Arg.app l θ)) := qdnegOut (qabsurd
          (have m := qrEqTake (qrefsApart (qweak (up d)) (qweak (qmpIff (qcdomHas n) (qselsArg (up b) _)))
              (qweak (qmpIff (qcdomHas (up h)) (qselsArg (up a) _))) (QL.t3_27 _ _))
            (qrMeetIn (qrSubTake (qsyl (qsyl (qrSubTake (qweak (qselsSub (up b))) (qweak n))
                (qiffMpr (qmemReferents P _ _))) (q41_13 _ _)) (qweak r))
              (qrSubTake (qsyl (qsyl (qrSubTake (qweak (qselsSub (up a))) (qweak (up h)))
                (qiffMpr (qmemReferents P _ _))) (q41_13 _ _)) (qweak (qweak (qweak c)))))
           qclash m (qput (qsym25_105 ((Arg.isKind i).red_p u) ((Arg.isKind j).red_p v)))))
        qrEqTake (qoneOut (qselsOne (up b)) (qextGet (G := fun y => symHolds (Arg.app (.rel i j) ρ) N y)
          (qextHoldsR N _) z n) (up h')) r
/-- QNz under H, at values of the variables, if H implies the hypothesis of ✱85·31, M, N ∈ P_Δ'α, ṡ'D'M = ṡ'D'N, for the
    classes that D'M and D'N are, and QMz. -/
theorem qvaluesPass [Reducibility S] {H : QF V} {P M N : Sym V (.rel (.rel i j) l)} {α : Sym V (.cls l)}
    {φ : V (Arg.rel i j).ty} {θ : V l.ty}
    (d : QThm S (imp H (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => ṡʻγ ∩̇ₖ ṡʻδ =ₖ Λ̇ₖ))))
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ))) (b : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ α) fun μ => N ∈ₖ μ)))
    (e : QThm S (imp H (ṡʻ(symDomCls M) =ₖ ṡʻ(symDomCls N))))
    (h : QThm S (imp H (symHolds (Arg.app (.rel i j) φ) M (Arg.app l θ)))) :
    QThm S (imp H (symHolds (Arg.app (.rel i j) φ) N (Arg.app l θ))) :=
  qcdomOut (qmprIff (qmpIff (qcdomHas h) (qselsArg a _)) (qselsArg b _)) fun ψ =>
    have n := QL.t3_27 (S := S) H (symHolds (Arg.app (.rel i j) ψ) N (Arg.app l θ))
    have s := qvaluesSub (qweak d) (qweak a) (qweak b) (qweak e) (qweak h) n
    have t := qvaluesSub (qweak d) (qweak b) (qweak a) (qturnUnder (qweak e)) n (qweak h)
    qextPut (G := fun X => symHolds X N (Arg.app l θ)) (qextHoldsL N _)
      (qrelEqUnder (qput ((Arg.isKind _).red_p φ)) (qput ((Arg.isKind _).red_p ψ)) fun _ _ =>
        qiffIn (qrSubTake (qweak s) (QL.t3_27 _ _)) (qrSubTake (qweak t) (QL.t3_27 _ _))) n
/-- ✱85·31 `⊢ :. z, w ∈ α . z ≠ w . ⊃_{z,w} . ṡ'P⃗'z ∩̇ ṡ'P⃗'w = Λ̇ : ⊃ : M, N ∈ P_Δ'α . ṡ'D'M = ṡ'D'N . ⊃ . M = N`.
    PM's argument at couples: if Q has M to z and Q' has N to z, then Q ⪽ Q' and Q' ⪽ Q (`qvaluesSub`), so that M and
    N hold of the same (`qvaluesPass`). PM has M'z = N'z and then ✱33·45. -/
theorem q85_31 [Reducibility S] : QThm S (imp
    (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => ṡʻγ ∩̇ₖ ṡʻδ =ₖ Λ̇ₖ))
    (imp (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ α) fun μ => N ∈ₖ μ))
      (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ)) (M =ₖ N))) :=
  qded (
    have d := QL.t3_26 (S := S) (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => ṡʻγ ∩̇ₖ ṡʻδ =ₖ Λ̇ₖ))
      (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ α) fun μ => N ∈ₖ μ))
        (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ))
    have m := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _)
    have a := qsyl m (QL.t3_26 _ _)
    have b := qsyl m (QL.t3_27 _ _)
    have gM := qsyl (qselsOne a) (qmemGiven M _)
    have gN := qsyl (qselsOne b) (qmemGiven N _)
    have e := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qrelDom.at2Under qrelDom gM gN
      (G := fun γ δ => ṡʻγ =ₖ ṡʻδ) (fun _ => qmapRSum.ext (Kind.ext_eqL (Arg.isKind _) _))
      (fun _ => qmapRSum.ext (Kind.ext_eqR (Arg.isKind _) _)))
    qrelEqUnder gM gN fun _ _ => qiffIn
      (qvaluesPass (qweak d) (qweak a) (qweak b) (qweak e) (QL.t3_27 _ _))
      (qvaluesPass (qweak d) (qweak b) (qweak a) (qturnUnder (qweak e)) (QL.t3_27 _ _)))
/-- ✱85·31 with another hypothesis A(P⃗'z, P⃗'w) for ṡ'P⃗'z ∩̇ ṡ'P⃗'w = Λ̇, if A implies that for classes of
    relations. -/
theorem qvaluesEqBy [Reducibility S] {A : Sym V (.cls (.rel i j)) → Sym V (.cls (.rel i j)) → QF V}
    (h : ∀ lam μ, QThm S (imp (A lam μ) (ṡʻlam ∩̇ₖ ṡʻμ =ₖ Λ̇ₖ))) (P M N : Sym V (.rel (.rel i j) l))
    (α : Sym V (.cls l)) : QThm S (imp
    (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => A γ δ))
    (imp (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ α) fun μ => N ∈ₖ μ))
      (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ)) (M =ₖ N))) :=
  qsyl (q10_11_21 fun φ => q10_11_21 fun θ => qsyl (q11_1 (fun φ θ =>
      imp (QF.and (QF.and (Arg.app l φ ∈ₖ α) (Arg.app l θ ∈ₖ α)) (Arg.app l φ ≠ₖ Arg.app l θ))
        (symDesc (P⃗ₖ ʻₖ Arg.app l φ) fun γ => symDesc (P⃗ₖ ʻₖ Arg.app l θ) fun δ => A γ δ)) φ θ)
    (QThm.mp (qdescMono _ fun _ => qdescMono _ fun _ => h _ _) (QL.t2_05 _ _ _))) (q85_31 P M N α)
/-- ✱85·32 `⊢ :. z, w ∈ α . z ≠ w . ⊃_{z,w} . s'C''P⃗'z ∩ s'C''P⃗'w = Λ : ⊃ : M, N ∈ P_Δ'α . ṡ'D'M = ṡ'D'N . ⊃ . M =
    N`. Because of C, the relations of D'P have their two sides of one type here. From ✱85·31 by one lemma for C, D
    and ᗡ (`qvaluesEqBy`, `qsidesApart`): a couple in two relations puts a term in both sides. -/
theorem q85_32 [Reducibility S] (P M N : Sym V (.rel (.rel j j) l)) : QThm S (imp
    (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => sʻ𝐂ₖ ʻʻₖ γ ∩ₖ sʻ𝐂ₖ ʻʻₖ δ =ₖ Λₖ))
    (imp (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ α) fun μ => N ∈ₖ μ))
      (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ)) (M =ₖ N))) :=
  qvaluesEqBy (A := fun γ δ => sʻ𝐂ₖ ʻʻₖ γ ∩ₖ sʻ𝐂ₖ ʻʻₖ δ =ₖ Λₖ) (qsidesApart qrelField (fun u _ => u) fun _ _ _ =>
    qsyl (qdomHas (QL.t2_08 _)) (qeqTakeR (qput (qsym33_16 _)) (qjoinL (QL.t2_08 _)))) P M N α
/-- ✱85·33 `⊢ :. z, w ∈ α . z ≠ w . ⊃_{z,w} . s'D''P⃗'z ∩ s'D''P⃗'w = Λ : ⊃ : M, N ∈ P_Δ'α . ṡ'D'M = ṡ'D'N . ⊃ . M =
    N` [✱41·43 . ✱33·32 . ✱85·31] By the lemma of ✱85·32. -/
theorem q85_33 [Reducibility S] : QThm S (imp
    (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => sʻ𝐃ₖ ʻʻₖ γ ∩ₖ sʻ𝐃ₖ ʻʻₖ δ =ₖ Λₖ))
    (imp (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ α) fun μ => N ∈ₖ μ))
      (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ)) (M =ₖ N))) :=
  qvaluesEqBy (A := fun γ δ => sʻ𝐃ₖ ʻʻₖ γ ∩ₖ sʻ𝐃ₖ ʻʻₖ δ =ₖ Λₖ) (qsidesApart qrelDom (fun u _ => u) fun _ _ _ =>
    qdomHas (QL.t2_08 _)) P M N α
/-- ✱85·34 `⊢ :. z, w ∈ α . z ≠ w . ⊃_{z,w} . s'ᗡ''P⃗'z ∩ s'ᗡ''P⃗'w = Λ : ⊃ : M, N ∈ P_Δ'α . ṡ'D'M = ṡ'D'N . ⊃ . M =
    N` [✱41·44 . ✱33·33 . ✱85·31] By the lemma of ✱85·32. -/
theorem q85_34 [Reducibility S] : QThm S (imp
    (symAll fun z => symAll fun w => imp (QF.and (QF.and (z ∈ₖ α) (w ∈ₖ α)) (z ≠ₖ w))
      (symDesc (P⃗ₖ ʻₖ z) fun γ => symDesc (P⃗ₖ ʻₖ w) fun δ => sʻᗡₖ ʻʻₖ γ ∩ₖ sʻᗡₖ ʻʻₖ δ =ₖ Λₖ))
    (imp (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ α) fun μ => N ∈ₖ μ))
      (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ)) (M =ₖ N))) :=
  qvaluesEqBy (A := fun γ δ => sʻᗡₖ ʻʻₖ γ ∩ₖ sʻᗡₖ ʻʻₖ δ =ₖ Λₖ) (qsidesApart qrelCdom (fun _ v => v) fun _ _ _ =>
    qcdomHas (QL.t2_08 _)) P M N α
end OfRelations

/-! ## ✱85·4 to ✱85·45: the associative law -/
section Associative
variable (P : Sym V (.rel k l)) (κ : Sym V (.cls (.cls l)))
/-- ✱85·4 `⊢ :. λ, μ ∈ κ . λ ≠ μ . ⊃_{λ,μ} . ṡ'λ ∩̇ ṡ'μ = Λ̇ : ⊃ : M, N ∈ ∈_Δ'κ . ṡ'D'M = ṡ'D'N . ⊃ . M = N` [✱85·31
    ∈/P . ✱62·2] κ is a class of classes of relations. The hint. -/
theorem q85_4 [Reducibility S]
    (κ : Sym V (.cls (.cls (.rel k l)))) (M N : Sym V (.rel (.rel k l) (.cls (.rel k l)))) : QThm S (imp
    (symAll fun lam => symAll fun μ => imp (QF.and (QF.and (lam ∈ₖ κ) (μ ∈ₖ κ)) (lam ≠ₖ μ)) (ṡʻlam ∩̇ₖ ṡʻμ =ₖ Λ̇ₖ))
    (imp (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => M ∈ₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => N ∈ₖ ν))
      (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ)) (M =ₖ N))) :=
  qsyl (q10_11_21 fun φ => q10_11_21 fun θ => qsyl (q11_1 (fun φ θ => imp (QF.and (QF.and
        (Arg.app (.cls (.rel k l)) φ ∈ₖ κ) (Arg.app (.cls (.rel k l)) θ ∈ₖ κ))
        (Arg.app (.cls (.rel k l)) φ ≠ₖ Arg.app (.cls (.rel k l)) θ))
        (ṡʻ(Arg.app (.cls (.rel k l)) φ) ∩̇ₖ ṡʻ(Arg.app (.cls (.rel k l)) θ) =ₖ Λ̇ₖ)) φ θ)
      (have g := fun φ => (Arg.isKind (V := V) (.cls (.rel k l))).red_p (S := S) φ
       have r := qrelReferents (S := S) (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))
       have s := fun φ => QThm.mp (qmembersSelf (g φ)) (qmapRSum _ _)
       QThm.mp (qsyl (qmpIff (QL.t2_08 _) (qput (qiffSymm (qeqMeets (s φ) (s θ)))))
        (qiffMpr (((r.is (g φ)).at2 (r.is (g θ)) (G := fun γ δ => ṡʻγ ∩̇ₖ ṡʻδ =ₖ Λ̇ₖ)
          (fun δ => (KMap.comp (qmapRInterL (ṡʻδ)) qmapRSum).ext (Kind.ext_eqL (Arg.isKind _) _))
          (fun γ => (KMap.comp (qmapRInterR (ṡʻγ)) qmapRSum).ext (Kind.ext_eqL (Arg.isKind _) _)))))) (QL.t2_05 _ _ _)))
    (q85_31 ϵₖ M N κ)
/-- ṡ'P_Δ'α ∩̇ ṡ'P_Δ'β = Λ̇ under H, for the classes that P_Δ'α and P_Δ'β are, if H implies κ ∈ Cls² excl, α, β ∈ κ and
    α ≠ β. -/
theorem qselsSumsApart [Reducibility S] {H : QF V} (P : Sym V (.rel k l)) {κ : Sym V (.cls (.cls l))}
    {α β : Sym V (.cls l)} (h : QThm S (imp H (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ))) (a : QThm S (imp H (α ∈ₖ κ)))
    (b : QThm S (imp H (β ∈ₖ κ))) (n : QThm S (imp H (α ≠ₖ β))) :
    QThm S (imp H (ṡʻ(symSelectionCls P α) ∩̇ₖ ṡʻ(symSelectionCls P β) =ₖ Λ̇ₖ)) :=
  have at' : ∀ {K : QF V} {γ : Sym V (.cls l)} {φ : V k.ty} {θ : V l.ty}, QThm S (imp K (symHolds (Arg.app k φ)
      (ṡʻ(symSelectionCls P γ)) (Arg.app l θ))) → QThm S (imp K (Arg.app l θ ∈ₖ γ)) := fun k =>
    qexOut (qsyl k (qiffMp (q41_11 _ _ _))) fun _ => qeqTake (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qiffMp (qselsIn _ _ _))) (QL.t3_27 _ _)) (qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
  qmprIff (q10_11_21 fun _ => q10_11_21 fun _ => qded (qabsurd (qclash (qexclSame (qweak (qweak h)) (qweak (qweak a))
    (qweak (qweak b)) (at' (qweak (QL.t3_27 _ _))) (at' (QL.t3_27 _ _))) (qweak (qweak n))))) (qput (qsym25_39 _ _))
/-- ✱85·41 `⊢ :. κ ∈ Cls² excl . ⊃ : α, β ∈ κ . α ≠ β . ⊃ . ṡ'P_Δ'α ∩̇ ṡ'P_Δ'β = Λ̇`. PM's Dem. P has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star85_41_without_given`). -/
theorem q85_41 [Reducibility S] (α β : Sym V (.cls l)) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β))
      (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => ṡʻμ ∩̇ₖ ṡʻν =ₖ Λ̇ₖ))) :=
  let H := QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β))
  have m : QThm S (imp H _) := QL.t3_27 _ _
  have a := qsyl m (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
  have b := qsyl m (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
  qded (qmprIff (qselsSumsApart P (QL.t3_26 _ _) a b (qsyl m (QL.t3_27 _ _)))
    ((qrelSels hP).at2Under (qrelSels hP) (qsyl a (qmemGiven _ _)) (qsyl b (qmemGiven _ _))
      (fun δ => (KMap.comp (qmapRInterL (ṡʻδ)) qmapRSum).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun γ => (KMap.comp (qmapRInterR (ṡʻγ)) qmapRSum).ext (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱85·42 `⊢ : κ ∈ Cls² excl . M, N ∈ ∈_Δ'P_Δ''κ . ṡ'D'M = ṡ'D'N . ⊃ . M = N`. PM's Dem. -/
theorem q85_42 [Reducibility S] (M N : Sym V (.rel (.rel k l) (.cls (.rel k l)))) : QThm S (imp
    (QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => M ∈ₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => N ∈ₖ ν)))
      (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ)) (M =ₖ N)) :=
  let H := QF.and (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => M ∈ₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => N ∈ₖ ν)))
      (symDesc (𝐃ₖ ʻₖ M) fun γ => symDesc (𝐃ₖ ʻₖ N) fun δ => ṡʻγ =ₖ ṡʻδ)
  have h : QThm S (imp H _) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  qimpMpH (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)) (qsyl
    (q10_11_21 fun φ => q10_11_21 fun θ => qded (
      let A := Arg.app (V := V) (.cls (.rel k l)) φ
      let B := Arg.app (V := V) (.cls (.rel k l)) θ
      have m := QL.t3_27 (S := S) H (QF.and (QF.and (A ∈ₖ P𝚫ₖ ʻʻₖ κ) (B ∈ₖ P𝚫ₖ ʻʻₖ κ)) (A ≠ₖ B))
      qexOut (qsyl (qsyl m (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qiffMp (qsym37_1 _ _ _))) fun _ =>
        qexOut (qweak (qsyl (qsyl m (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qiffMp (qsym37_1 _ _ _)))) fun _ =>
          have a := qweak (qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _))
          have b := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _)
          have e := qweak (qsyl (qsyl (QL.t3_27 (S := S) _ _) (QL.t3_27 _ _))
            (qsyl (qiffMp (qselsAt _ _ _)) (QL.t3_27 _ _)))
          have f := qsyl (qsyl (QL.t3_27 (S := S) _ _) (QL.t3_27 _ _)) (qsyl (qiffMp (qselsAt _ _ _)) (QL.t3_27 _ _))
          have n := qrefute (qeqTransUnder (qweak e) (qeqTransUnder (qsyl (QL.t3_27 _ _) ((qkfunSels P).2 _ _))
            (qturnUnder (qweak f)))) (qweak (qweak (qweak (qsyl m (QL.t3_27 _ _)))))
          qextPut (G := fun X => ṡʻX ∩̇ₖ ṡʻB =ₖ Λ̇ₖ) ((KMap.comp (qmapRInterL _) qmapRSum).ext
              (Kind.ext_eqL (Arg.isKind _) _)) e
            (qextPut (G := fun X => _ ∩̇ₖ ṡʻX =ₖ Λ̇ₖ) ((KMap.comp (qmapRInterR _) qmapRSum).ext
              (Kind.ext_eqL (Arg.isKind _) _)) f (qselsSumsApart P (qweak (qweak (qweak h))) a b n))))
    (q85_4 (P𝚫ₖ ʻʻₖ κ) M N))
/-- ✱85·43 `⊢ : κ ∈ Cls² excl . ⊃ . P_Δ's'κ sm ∈_Δ'P_Δ''κ`. PM's Dem.; the correlator is ṡ | D, limited (`qsameCorr`).
    P has the premise that some φ! gives it, which PM does not print (`not_qthm_star85_43_without_given`). -/
theorem q85_43 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  let H := κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ
  let E := symSelectionCls (V := V) (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))) (P𝚫ₖ ʻʻₖ κ)
  have p := qrelSels hP
  have e := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership
  have c := qsimOf (qsameCorr (H := H) (qrelSumDom (S := S)) (lam := E) ((qkfunSels _).1 _) fun φ θ => qded (
    let M := Arg.app (V := V) (.rel (.rel k l) (.cls (.rel k l))) φ
    let N := Arg.app (V := V) (.rel (.rel k l) (.cls (.rel k l))) θ
    have m := qselsOfCls (qput qgivenMembership) (qsyl (QL.t3_27 (S := S) H (QF.and (M ∈ₖ E) (N ∈ₖ E))) (QL.t3_26 _ _))
    have n := qselsOfCls (qput qgivenMembership) (qsyl (QL.t3_27 (S := S) H (QF.and (M ∈ₖ E) (N ∈ₖ E))) (QL.t3_27 _ _))
    qiffIn (qsyl (qcomp (qcomp (qweak (QL.t3_26 _ _)) (qcomp (qweak m) (qweak n)))
        (qsyl (QL.t3_27 _ _) (qiffMpr ((qrelDom.is ((Arg.isKind _).red_p φ)).at2 (qrelDom.is ((Arg.isKind _).red_p θ))
          (G := fun γ δ => ṡʻγ =ₖ ṡʻδ) (fun _ => qmapRSum.ext (Kind.ext_eqL (Arg.isKind _) _))
          fun _ => qmapRSum.ext (Kind.ext_eqR (Arg.isKind _) _))))) (q85_42 P κ M N))
      (qsyl (QL.t3_27 _ _) ((KMap.comp qmapRSum qkfunDom.2) _ _))))
  qmprIff (qextPut (G := fun μ => symHolds μ 𝐬𝐦ₖ E) (qextHoldsL _ _)
      (qeqTransUnder (qsumDomsAll hP (QL.t2_08 _)) (qturnUnder (qput (qsym37_33 _ _ _)))) c)
    (qput ((p.is (qgivenSum _)).at2 (e.is ((qkfunImg _).1 _)) (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
/-- ✱85·44 `⊢ : κ ∈ Cls² excl . ⊃ . ∈_Δ's'κ sm ∈_Δ'∈_Δ''κ` [✱85·43 ∈/P] ✱85·43 and ✱85·44 "are of fundamental
    importance, since they are the source of the associative law in cardinal arithmetic" (p. 555). The hint. -/
theorem q85_44 [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))) : QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (ϵₖ𝚫ₖ ʻʻₖ κ)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  q85_43 κ qgivenMembership
/-- P_Δ''(ι'α ∪ ι'β) = ι'P_Δ'α ∪ ι'P_Δ'β, for the classes that the descriptions are, if some φ! gives P, α and β. -/
theorem qselsCoupleImg [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {α β : Sym V (.cls l)}
    (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (P𝚫ₖ ʻʻₖ (symUnit α ∪ₖ symUnit β) =ₖ symUnit (symSelectionCls P α) ∪ₖ symUnit (symSelectionCls P β)) :=
  qsymEqI ((qkfunImg _).1 _) (qgivenUnion _ _) fun _ => qiffTrans ((qrelSels hP).mem _ _) (qiffTrans
    (QThm.mp (QL.t2_08 (symGiven α)) (qcoupleEx ((qkfunSels P).ext (Kind.ext_eqR (Arg.isKind _) _)) (qput hα)
      (qput hβ)))
    (qiffSymm (qmemCouple _ _ _)))
/-- ι'κ ∪ ι'λ ∈ Cls² excl under H, for the classes that ι'κ and ι'λ are, if H implies κ ∩ λ = Λ. -/
theorem qcoupleExcl [Reducibility S] {H : QF V} {α β : Sym V (.cls k)} (d : QThm S (imp H (α ∩ₖ β =ₖ Λₖ))) :
    QThm S (imp H (symUnit α ∪ₖ symUnit β ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => qded (
    let A := Arg.app (.cls k) φ
    let B := Arg.app (.cls k) θ
    let J := QF.and H (QF.and (QF.and (A ∈ₖ symUnit α ∪ₖ symUnit β) (B ∈ₖ symUnit α ∪ₖ symUnit β)) (A ≠ₖ B))
    have m := qsyl (QL.t3_27 (S := S) H (QF.and (QF.and (A ∈ₖ symUnit α ∪ₖ symUnit β) (B ∈ₖ symUnit α ∪ₖ symUnit β))
      (A ≠ₖ B))) (QL.t3_26 _ _)
    have n : QThm S (imp J (A ≠ₖ B)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have put : ∀ {K : QF V} {γ δ : Sym V (.cls k)}, QThm S (imp K (A =ₖ γ)) → QThm S (imp K (B =ₖ δ)) →
        QThm S (imp K (γ ∩ₖ δ =ₖ Λₖ)) → QThm S (imp K (A ∩ₖ B =ₖ Λₖ)) := fun a b h =>
      qextPut (G := fun X => X ∩ₖ B =ₖ Λₖ) ((qmapInterL B).ext (Kind.ext_eqL (Arg.isKind _) _)) a
        (qextPut (G := fun X => _ ∩ₖ X =ₖ Λₖ) ((qmapInterR _).ext (Kind.ext_eqL (Arg.isKind _) _)) b h)
    qorOut (qsyl (qsyl m (QL.t3_26 _ _)) (qiffMp (qmemCouple _ _ _)))
      (qorOut (qweak (qsyl (qsyl m (QL.t3_27 _ _)) (qiffMp (qmemCouple _ _ _))))
        (qclash (qeqTransUnder (qweak (QL.t3_27 _ _)) (qturnUnder (QL.t3_27 _ _))) (qweak (qweak n)))
        (put (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _) (qweak (qweak (qweak d)))))
      (qorOut (qweak (qsyl (qsyl m (QL.t3_27 _ _)) (qiffMp (qmemCouple _ _ _))))
        (put (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _) (qmeetTurn (qweak (qweak (qweak d)))))
        (qclash (qeqTransUnder (qweak (QL.t3_27 _ _)) (qturnUnder (QL.t3_27 _ _))) (qweak (qweak n))))))
    (qput (q84_1 (qgivenUnion _ _)))
/-- ✱85·45 `⊢ : κ ∩ λ = Λ . ⊃ . ∈_Δ'(κ ∪ λ) sm ∈_Δ'(ι'∈_Δ'κ ∪ ι'∈_Δ'λ)`. In ∈_Δ'(ι'∈_Δ'κ ∪ ι'∈_Δ'λ) the inner
    descriptions have the scope of ✱30·02. PM's Dem., with ι'κ ∪ ι'λ ∈ Cls² excl directly from κ ∩ λ = Λ
    (`qcoupleExcl`), so that κ = λ is no case of its own. κ and λ (`lam` in Lean) have the premise that some φ! gives
    each, which PM does not print (`not_qthm_star85_45_without_given_κ`, `not_qthm_star85_45_without_given_lambda`).
    -/
theorem q85_45 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc (fun X => symDesc (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ κ)) fun β =>
      symDesc (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ lam)) fun γ => symHolds X ϵₖ𝚫ₖ (β ∪ₖ γ)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  let F : Sym V (.cls (.cls k)) → Sym V (.cls (.rel k (.cls k))) := symSelectionCls ϵₖ
  let U := symUnit (F κ) ∪ₖ symUnit (F lam)
  let K := symUnit κ ∪ₖ symUnit lam
  have r : ∀ {k : Arg}, KRel S (ϵₖ : Sym V (.rel k (.cls k)))𝚫ₖ (symSelectionCls ϵₖ) := qrelSels qgivenMembership
  have b : KIs S (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ κ)) (symUnit (F κ)) := qrelIota.via1 (r.is hκ)
  have c : KIs S (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ lam)) (symUnit (F lam)) := qrelIota.via1 (r.is hlam)
  have v : KIs S (fun X => symDesc (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ κ)) fun β =>
      symDesc (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ lam)) fun γ => symHolds X ϵₖ𝚫ₖ (β ∪ₖ γ)) (symSelectionCls ϵₖ U) :=
    QThm.mp (r.is (qgivenUnion _ _)) (qiffMpr (Kind.descCongr _ fun _ =>
      b.at2 c (G := fun β γ => symHolds _ ϵₖ𝚫ₖ (β ∪ₖ γ)) (fun γ => (qmapUnionL γ).ext (qextHoldsR _ _))
        fun β => (qmapUnionR β).ext (qextHoldsR _ _)))
  have p : QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (symHolds (symSelectionCls ϵₖ (sʻK)) 𝐬𝐦ₖ (symSelectionCls ϵₖ (ϵₖ𝚫ₖ ʻʻₖ K)))) :=
    qsyl (qsyl (qcoupleExcl (QL.t2_08 _)) (q85_44 K)) (qiffMp ((r.is (qgivenSum _)).at2 (r.is ((qkfunImg _).1 _))
      (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
  qsyl p (qsyl (qsyl
    (qiffMp (QThm.mp (qsumCouple hκ hlam) ((qkfunSels _).ext (qextHoldsL _ _) _ _)))
    (qiffMp (QThm.mp (qselsCoupleImg qgivenMembership hκ hlam) ((qkfunSels _).ext (qextHoldsR _ _) _ _))))
    (qiffMpr ((r.is (qgivenUnion _ _)).at2 v (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _)))
end Associative

/-! ## ✱85·51 to ✱85·56: the couples contained in a relation -/
section Couples
variable (P : Sym V (.rel k l)) (α : Sym V (.cls l))
/-- ✱85·51 `⊢ . P_Δ'ι'x = ↓x''P⃗'x = P ↧ x` [✱80·45 . (✱85·5)] The hint. P and x have the premise that some φ! gives
    each, which PM does not print (`not_qthm_star85_51_without_given_P`, `not_qthm_star85_51_without_given_x`). -/
theorem q85_51 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {x : Sym V l} (hx : QThm S (symGiven x)) : QThm S (QF.and
    (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => symDesc (P⃗ₖ ʻₖ x) fun α => μ =ₖ (↓ₖ x) ʻʻₖ α)
    (symDesc (P⃗ₖ ʻₖ x) fun α => symCouplesTo P x fun ν => (↓ₖ x) ʻʻₖ α =ₖ ν)) :=
  qandI (q80_45 hP hx) (((qrelReferents P).is hx).eq ((qrelReferents P).is hx) (qkfunImg _).2 (qkfunImg _).2
    ((Arg.isKind _).reflX ((qkfunImg (↓ₖ x)).1 _)))
/-- (↓y)''P⃗'y for P ↧ y, with the class that P⃗'y is: identical y have identical classes of couples. -/
theorem qkfunCouplesTo [Reducibility S] (P : Sym V (.rel k l)) : KFun S fun y => (↓ₖ y) ʻʻₖ symRefCls P y :=
  ⟨fun _ => (qkfunImg _).1 _, fun Y Y' => qeqTransUnder (qsyl (qmapDownR Y Y') (qmapImgL (symRefCls P Y) _ _))
    (qsyl ((qkfunReferents P).2 Y Y') (qmapImg (↓ₖ Y') _ _))⟩
/-- G(P ↧ y) under H is G of (↓y)''P⃗'y, for the class that P⃗'y is, if H implies that a predicative function gives y.
    -/
theorem qcouplesTo [Reducibility S] {H : QF V} (P : Sym V (.rel k l)) {y : Sym V l} (hy : QThm S (imp H (symGiven y)))
    {G : Sym V (.cls (.rel k l)) → QF V} (hG : Kind.Ext S (Arg.el (.cls (.rel k l))) G) :
    QThm S (imp H (iff (symCouplesTo P y G) (G ((↓ₖ y) ʻʻₖ symRefCls P y)))) :=
  (qrelReferents P).atUnder hy ((qmapImg _).ext hG)
/-- P ↧ y is extensional in μ and in y, as a relation of μ to y: μ = P ↧ y. -/
theorem qextCouples [Reducibility S] (P : Sym V (.rel k l)) : (∀ y, Kind.Ext S (Arg.el _) fun μ => P↧ₖ μ y) ∧
    ∀ μ, Kind.Ext S (Arg.el _) (P↧ₖ μ) :=
  ⟨fun _ => Kind.ext_desc (F := fun α X => X =ₖ (↓ₖ _) ʻʻₖ α) _ fun _ => Kind.ext_eqL (Arg.isKind _) _,
    fun X Y Y' => qimpIffTrans (qcouplesTo P (qeqGivenL Y Y') (Kind.ext_eqR (Arg.isKind _) X)) (qimpIffTrans
      ((qkfunCouplesTo P).ext (Kind.ext_eqR (Arg.isKind _) X) Y Y')
      (qimpIffSymm (qcouplesTo P (qeqGivenR Y Y') (Kind.ext_eqR (Arg.isKind _) X))))⟩
/-- Some φ! gives P↧. -/
theorem qgivenCouples [Reducibility S] (P : Sym V (.rel k l)) : QThm S (symGiven P↧ₖ) :=
  qgivenRel (qextCouples P).1 (qextCouples P).2
/-- P↧ belongs to the function (↓y)''P⃗'y of y, with the class that P⃗'y is. -/
theorem qrelCouples [Reducibility S] (P : Sym V (.rel k l)) : KRel S P↧ₖ fun y => (↓ₖ y) ʻʻₖ symRefCls P y :=
  ⟨qkfunCouplesTo P, fun φ θ => qiffTrans (qsym21_3 (qextCouples P).1 (qextCouples P).2
      ((Arg.isKind _).red_p φ) ((Arg.isKind _).red_p θ))
    (((qrelReferents P).is ((Arg.isKind _).red_p θ)).at ((qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))⟩
/-- P_Δ'ι'y = (↓y)''P⃗'y, for the classes that the three descriptions are, if some φ! gives P and some φ! gives y. -/
theorem qselsUnitCls [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {y : Sym V l}
    (hy : QThm S (symGiven y)) : QThm S (symSelectionCls P (symUnit y) =ₖ (↓ₖ y) ʻʻₖ symRefCls P y) :=
  ((qrelSels hP).via1 (qrelIota.is hy)).out ((qrelReferents P).is hy) KMap.id (qmapImg _) (q80_45 hP hy)
/-- ✱85·52 `⊢ . P_Δ''ι''α = P↧''α` [✱37·35 . ✱85·51] The hint. P has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star85_52_without_given`). -/
theorem q85_52 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (P𝚫ₖ ʻʻₖ ιₖ ʻʻₖ α =ₖ P↧ₖ ʻʻₖ α) :=
  qsymEqI ((qkfunImg _).1 _) ((qkfunImg _).1 _) fun _ => QThm.mp (QThm.mp ((qrelCouples P).img1 (qrelSels hP) qrelIota
    (fun _ => QThm.mp (qselsUnitCls hP ((Arg.isKind _).red_p _)) (qiffMp (qsym13_16 _ _))) α)
    (qiffMp (qsym13_16 _ _))) (qextMemCls _ _ _)
/-- ι''α ∈ Cls² excl. -/
theorem qunitsExcl [Reducibility S] (α : Sym V (.cls k)) : QThm S (ιₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
  QThm.mp (QThm.mp (q84_241 α) (qiffMp (q84_13 _))) (QL.t3_26 _ _)
/-- ✱85·53 `⊢ . P_Δ'α = ṡ''D''∈_Δ'P↧''α`. PM's Dem. P and α have the premise that some φ! gives each, which PM does
    not print (`not_qthm_star85_53_without_given_P`, `not_qthm_star85_53_without_given_α`). -/
theorem q85_53 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν) :=
  have e := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership
  have m := KMap.comp (KMap.comp (qmapImg (S := S) (𝐬̇ₖ : Sym V (.rel (.rel k l) (.cls (.rel k l)))))
    (qmapImg (𝐃ₖ : Sym V (.rel (.cls (.rel k l)) (.rel (.rel k l) (.cls (.rel k l))))))) (qkfunSels (S := S) ϵₖ).2
  have c := QThm.mp hα (qsumDomsAll (H := symGiven α) hP (qput (qunitsExcl α)))
  (qrelSels hP).is hα |>.eq (e.is ((qkfunImg _).1 _)) KMap.id (KMap.comp (qmapImg _) (qmapImg _))
    (QThm.mp hα (qeqTransUnder (qput (QThm.mp (q53_22 hα) (qsyl (qiffMp (qsym13_16 _ _)) ((qkfunSels P).2 _ _))))
      (qeqTransUnder (qput c) (qput (m.put (q85_52 α hP))))))
/-- ✱85·54 `⊢ . P_Δ'α sm ∈_Δ'P↧''α`. It "reduces the question of the existence of P-selections to that of the
    existence of ∈-selections" (p. 551). PM's Dem. P and α have the premise that some φ! gives each, which PM does not
    print (`not_qthm_star85_54_without_given_P`, `not_qthm_star85_54_without_given_α`). -/
theorem q85_54 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ ν) :=
  have p := qrelSels hP
  have e := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership
  have c := QThm.mp (QThm.mp (qunitsExcl α) (q85_43 (ιₖ ʻʻₖ α) hP)) (qiffMp ((p.is (qgivenSum _)).at2
    (e.is ((qkfunImg _).1 _)) (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
  QThm.mp (QThm.mp (QThm.mp c (qiffMp (QThm.mp (q53_22 hα) ((qkfunSels P).ext (qextHoldsL _ _) _ _))))
    (qiffMp (QThm.mp (q85_52 α hP) ((qkfunSels ϵₖ).ext (qextHoldsR _ _) _ _))))
    (qiffMpr ((p.is hα).at2 (e.is ((qkfunImg _).1 _)) (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
/-- P↧''α ∈ Cls² excl: a couple in two such classes has its relatum in common. -/
theorem qcouplesExcl [Reducibility S] (P : Sym V (.rel k l)) (α : Sym V (.cls l)) :
    QThm S (P↧ₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) :=
  have r := qrelCouples (S := S) P
  QThm.mp (q10_11 fun φ => q10_11 fun θ =>
    let A := Arg.app (V := V) (.cls (.rel k l)) φ
    let B := Arg.app (V := V) (.cls (.rel k l)) θ
    have m := QL.t2_08 (S := S) (QF.and (QF.and (A ∈ₖ P↧ₖ ʻʻₖ α) (B ∈ₖ P↧ₖ ʻʻₖ α)) (∃!ₖ A ∩ₖ B))
    qexOut (qsyl (qsyl m (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qiffMp (r.mem _ _))) fun x =>
      qexOut (qweak (qsyl (qsyl m (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qiffMp (r.mem _ _)))) fun y =>
        have a := qweak (qsyl (QL.t3_27 (S := S) _ _) (QL.t3_27 _ _))
        have b := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_27 _ _)
        have n := qextGet (G := fun X => ∃!ₖ X ∩ₖ B) ((qmapInterL B).ext qextNonempty) a
          (qweak (qweak (qsyl m (QL.t3_27 _ _))))
        have e := qsyl (qsyl (qextGet (G := fun X => ∃!ₖ _ ∩ₖ X) (qextNonemptyInter _) b n) (qiffMp (qdownMeet
          ((Arg.isKind _).red_p x) ((Arg.isKind _).red_p y) _ _))) (QL.t3_26 _ _)
        qeqTransUnder a (qeqTransUnder (qsyl e (r.1.2 _ _)) (qturnUnder b)))
    (qiffMpr (q84_11 ((qkfunImg _).1 _)))
/-- ✱85·55 `⊢ . P_Δ'α sm D''∈_Δ'P↧''α . P↧''α ∈ Cls² excl`. The premises are for the first factor. PM's Dem., with one
    lemma on couples (`qdownMeet`) for x = y from a common member of P ↧ x and P ↧ y. P and α have the premise that
    some φ! gives each, which PM does not print (`not_qthm_star85_55_without_given_P`,
    `not_qthm_star85_55_without_given_α`). -/
theorem q85_55 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) : QThm S (QF.and
    (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))
    (P↧ₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) :=
  have p := qrelSels hP
  have e := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership
  have g := (qkfunImg (S := S) P↧ₖ).1 α
  have a := QThm.mp (q85_54 hP hα) (qiffMp ((p.is hα).at2 (e.is g) (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
  have b := QThm.mp (QThm.mp (qcouplesExcl P α) (qsyl (q84_41 (P↧ₖ ʻʻₖ α)) (QL.t3_27 _ _))) (qiffMp ((e.is g).at2
    (e.is g) (G := fun ν ρ => symHolds (𝐃ₖ ʻʻₖ ν) 𝐬𝐦ₖ ρ) (fun _ => (qmapImg _).ext (qextHoldsL _ _))
    fun _ => qextHoldsR _ _))
  qandI (QThm.mp (QThm.mp (qandI a (QThm.mp b (qsimTurn _ _))) (q73_32 _ _ _)) (qiffMpr ((p.is hα).at2 (e.is g)
    (G := fun μ ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν)) (fun _ => qextHoldsL _ _) fun _ => (qmapImg _).ext (qextHoldsR _ _))))
    (qcouplesExcl P α)
/-- ✱85·56 `⊢ : P ↾ α ∈ Cls → 1 . ⊃ . ∈_Δ'P⃗''α sm ∈_Δ'P↧''α` [✱85·14·54] Nothing is asked of P and α, although ✱85·14
    and ✱85·54 have premises on them. The hint, at P ⊍ Λ̇ and α ∪ Λ, which predicative functions give and which hold
    of the same as P and α. -/
theorem q85_56 [Reducibility S] : QThm S (imp (P ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ (P⃗ₖ ʻʻₖ α)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  let P' := P ⊍ₖ Λ̇ₖ
  let α' := α ∪ₖ Λₖ
  have hP := qgivenRUnion (S := S) P Λ̇ₖ
  have hα := qgivenUnion (S := S) α Λₖ
  have r : ∀ θ, QThm S (symRefCls P (Arg.app l θ) =ₖ symRefCls P' (Arg.app l θ)) := fun _ =>
    qsymEqI ((qkfunReferents P).1 _) ((qkfunReferents P').1 _) fun _ => qiffTrans (qmemReferents P _ _)
      (qiffTrans (qsumNullAt P _ _) (qiffSymm (qmemReferents P' _ _)))
  have e := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership
  have f := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel (.rel k l) (.cls (.rel k l))))) qgivenMembership
  have l : QThm S (P ↾ₖ α =ₖ P' ↾ₖ α') := qsymEqRI (qgivenLimCdom _ _) (qgivenLimCdom _ _) fun _ _ =>
    qiffTrans (qsym35_101 _ _ _ _) (qiffTrans (qandIffCongr (qsumNullAt P _ _) (qjoinNullAt α _))
      (qiffSymm (qsym35_101 _ _ _ _)))
  have a := qsyl (qsyl (qiffMp (QThm.mp l (qextMem _ _ _))) (q85_14 hP hα)) (qiffMp (((qrelSels hP).is hα).at2
    (e.is ((qkfunImg _).1 _)) (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
  have b := QThm.mp (q85_54 hP hα) (qiffMp (((qrelSels hP).is hα).at2
    (f.is ((qkfunImg _).1 _)) (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
  have c := qsyl (qcomp (qsyl a (qsimTurn _ _)) (qput b)) (q73_32 _ _ _)
  qsyl (qsyl (qsyl c
    (qiffMpr (QThm.mp (qimgAlike (qrelReferents P) (qrelReferents P') (qjoinNullAt α) r)
      ((qkfunSels ϵₖ).ext (qextHoldsL _ _) _ _))))
    (qiffMpr (QThm.mp (qimgAlike (qrelCouples P) (qrelCouples P') (qjoinNullAt α) fun _ => (qmapImg _).put (r _))
      ((qkfunSels ϵₖ).ext (qextHoldsR _ _) _ _))))
    (qiffMpr ((e.is ((qkfunImg _).1 _)).at2 (f.is ((qkfunImg _).1 _)) (fun _ => qextHoldsL _ _)
      fun _ => qextHoldsR _ _))
end Couples

/-! ## ✱85·6 to ✱85·63: Zermelo's axiom -/
section Zermelo
variable (κ : Sym V (.cls (.cls k)))
/-- ✱85·6 `⊢ . ∈_Δ''ι''κ = μ̂{(∃β) . β ∈ κ . μ = ↓β''β} = ∈↧''κ`. PM's Dem., ∈↧''κ being had first and ∈_Δ''ι''κ from
    it by ✱85·52. -/
theorem q85_6 [Reducibility S] : QThm S (QF.and
    (ϵₖ𝚫ₖ ʻʻₖ ιₖ ʻʻₖ κ =ₖ fun μ => symEx fun β => QF.and (β ∈ₖ κ) (μ =ₖ (↓ₖ β) ʻʻₖ β))
    ((fun μ => symEx fun β => QF.and (β ∈ₖ κ) (μ =ₖ (↓ₖ β) ʻʻₖ β)) =ₖ ϵₖ↧ₖ ʻʻₖ κ)) :=
  let F : Sym V (.cls (.cls (.rel k (.cls k)))) := fun μ => symEx fun β => QF.and (β ∈ₖ κ) (μ =ₖ (↓ₖ β) ʻʻₖ β)
  have x : Kind.Ext S (Arg.el (.cls (.rel k (.cls k)))) F := Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _)
    (Kind.ext_eqL (Arg.isKind _) _)
  have g : QThm S (symGiven F) := (Arg.isCls _).redOf (Arg.isKind _) x
  have b : QThm S (F =ₖ ϵₖ↧ₖ ʻʻₖ κ) := qsymEqI g ((qkfunImg _).1 _) fun φ => qiffTrans
    (qsym20_3 x ((Arg.isKind _).red_p φ)) (qiffTrans (q10_11_281 fun θ => qandCongrR _ (QThm.mp
      ((qmapImg (↓ₖ (Arg.app (.cls k) θ))).put (qmembersSelf ((Arg.isKind _).red_p θ)))
      (qsyl (qiffMp (qsym13_16 _ _)) (Kind.ext_eqR (Arg.isKind _) _ _ _)))) (qiffSymm ((qrelCouples ϵₖ).mem _ _)))
  qandI (QThm.mp g (qeqTransUnder (qput (q85_52 κ qgivenMembership)) (qturnUnder (qput b)))) b
/-- α = β under H, at values of the variables, if H implies (↓α)''α = (↓β)''β and x ∈ α, with the classes ∈⃗'α and
    ∈⃗'β for the second α and β. -/
theorem qcouplesSame [Reducibility S] {H : QF V} {φ : V k.ty} {θ χ : V (Arg.cls k).ty}
    (e : QThm S (imp H ((↓ₖ (Arg.app (.cls k) θ)) ʻʻₖ symRefCls ϵₖ (Arg.app (.cls k) θ) =ₖ
      ((↓ₖ (Arg.app (.cls k) χ)) ʻʻₖ symRefCls ϵₖ (Arg.app (.cls k) χ) : Sym V (.cls (.rel k (.cls k)))))))
    (h : QThm S (imp H (Arg.app k φ ∈ₖ Arg.app (.cls k) θ))) :
    QThm S (imp H (Arg.app (.cls k) θ =ₖ Arg.app (.cls k) χ)) :=
  let α := Arg.app (V := V) (.cls k) θ
  have gx := (Arg.isKind (V := V) k).red_p (S := S) φ
  have gα := (Arg.isKind (V := V) (.cls k)).red_p (S := S) θ
  have gβ := (Arg.isKind (V := V) (.cls k)).red_p (S := S) χ
  have m : QThm S (imp H (symPair (Arg.app k φ) α ∈ₖ (↓ₖ α) ʻʻₖ symRefCls ϵₖ α)) :=
    qsyl (qexIn (G := fun Y => QF.and (Y ∈ₖ symRefCls ϵₖ α) (symPair (Arg.app k φ) α =ₖ symPair Y α))
      (Kind.ext_and (qextMem _) ((qmapPairL α).ext (Kind.ext_eqR (Arg.isKind _) _))) (qput gx)
      (qcomp (qsyl (qsyl h (qiffMpr (q62_1 _ _))) (qiffMpr (qmemReferents _ _ _))) (qeqSelf (qput (qgivenPair _ _)))))
      (qiffMpr ((qrelDownR gα).mem _ _))
  qexOut (qsyl (qeqTake e m) (qiffMp ((qrelDownR gβ).mem _ _))) fun _ =>
    qsyl (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qpairEq (qput gx) (qput gα) (qput gβ))) (QL.t3_27 _ _)
/-- ✱85·601 `⊢ . ∈ ↧ α = ↓α''α . ∈ ↧ α sm α . ∈↧''κ sm κ . ∈↧ ∈ 1 → 1 . E!∈↧'α`. α is wanted for the first two factors
    and the last, κ for the third. PM's Dem. but for ∈↧ ∈ Cls → 1 where α = Λ: if neither α nor β has a member, both are
    Λ, by ✱24·51's analogue. PM goes by ✱73·47. α and κ have the premise that some φ! gives each, which PM does not
    print (`not_qthm_star85_601_without_given_α`, `not_qthm_star85_601_without_given_κ`). -/
theorem q85_601 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α))
    {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (QF.and (QF.and (QF.and (QF.and
    (symCouplesTo ϵₖ α fun μ => μ =ₖ (↓ₖ α) ʻʻₖ α) (symCouplesTo ϵₖ α fun μ => symHolds μ 𝐬𝐦ₖ α))
    (symHolds (ϵₖ↧ₖ ʻʻₖ κ) 𝐬𝐦ₖ κ)) ((ϵₖ : Sym V (.rel k (.cls k)))↧ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symE (ϵₖ↧ₖ ʻₖ α))) :=
  let H := symGiven α
  have r := qrelCouples (S := S) (ϵₖ : Sym V (.rel k (.cls k)))
  have e : QThm S ((↓ₖ α) ʻʻₖ symRefCls ϵₖ α =ₖ ((↓ₖ α) ʻʻₖ α : Sym V (.cls (.rel k (.cls k))))) :=
    (qmapImg _).put (qmembersSelf hα)
  have g : QThm S (symGiven ((ϵₖ : Sym V (.rel k (.cls k)))↧ₖ)) := qgivenCouples _
  have one : QThm S (imp H ((ϵₖ : Sym V (.rel k (.cls k)))↧ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qoneBoth
    (qoneMake g fun _ _ _ => qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (r.half _ _))
      (qturnUnder (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (r.half _ _))))
    (qmanyMake g fun φ θ χ =>
      let A := Arg.app (V := V) (.cls k) θ
      let B := Arg.app (V := V) (.cls k) χ
      have c := QL.t3_27 (S := S) H (QF.and (symHolds (Arg.app (.cls (.rel k (.cls k))) φ) ϵₖ↧ₖ A)
        (symHolds (Arg.app (.cls (.rel k (.cls k))) φ) ϵₖ↧ₖ B))
      have d := qeqTransUnder (qturnUnder (qsyl (qsyl c (QL.t3_26 _ _)) (r.half _ _)))
        (qsyl (qsyl c (QL.t3_27 _ _)) (r.half _ _))
      qcases (∃!ₖ A) (qexOut (QL.t3_27 _ _) fun _ => qcouplesSame (qweak (qweak d)) (QL.t3_27 _ _))
        (qcases (∃!ₖ B) (qturnUnder (qexOut (QL.t3_27 _ _) fun _ =>
            qcouplesSame (qturnUnder (qweak (qweak (qweak d)))) (QL.t3_27 _ _)))
          (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (qiffMp (qsym24_51n ((Arg.isKind _).red_p θ)))))
            (qturnUnder (qsyl (QL.t3_27 _ _) (qiffMp (qsym24_51n ((Arg.isKind _).red_p χ))))))))
  have one' := QThm.mp hα one
  qandI (qandI (qandI (qandI
    (QThm.mp e (qiffMpr (QThm.mp hα (qcouplesTo _ (QL.t2_08 _) (Kind.ext_eqL (Arg.isKind _) _)))))
    (QThm.mp (QThm.mp (QThm.mp (q73_611 hα hα) (QL.t3_26 _ _)) (qiffMpr (QThm.mp e (qextHoldsL 𝐬𝐦ₖ α _ _))))
      (qiffMpr (QThm.mp hα (qcouplesTo _ (QL.t2_08 _) (qextHoldsL 𝐬𝐦ₖ α))))))
    (QThm.mp (QThm.mp (qandI (q10_11 fun θ => (r.is ((Arg.isKind _).red_p θ)).exists1) one') (q73_26 _ hκ))
      (QL.t3_26 _ _))) one') (r.is hα).exists1
/-- ✱85·61 `⊢ . ∈↧''κ ∈ Cls² excl . ∈_Δ'κ = ṡ''D''∈_Δ'∈↧''κ . ∈_Δ'κ sm ∈_Δ'∈↧''κ` [✱85·53·54·55 ∈/P] The hint. κ has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star85_61_without_given`). -/
theorem q85_61 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (QF.and (QF.and (ϵₖ↧ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (ϵₖ↧ₖ ʻʻₖ κ)) fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (ϵₖ↧ₖ ʻʻₖ κ)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  qandI (qandI (qcouplesExcl ϵₖ κ) (q85_53 qgivenMembership hκ)) (q85_54 qgivenMembership hκ)
/-- ✱85·62 `⊢ : ∃!∈_Δ'κ . ≡ . ∃!∈_Δ'∈↧''κ` [✱85·61 . ✱73·36] The hint. κ has the premise that some φ! gives it, which
    PM does not print (`not_qthm_star85_62_without_given`). -/
theorem q85_62 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ (ϵₖ↧ₖ ʻʻₖ κ)) fun μ => ∃!ₖ μ)) :=
  have e := fun {m : Arg} => qrelSels (S := S) (P := (ϵₖ : Sym V (.rel m (.cls m)))) qgivenMembership
  have g := (qkfunImg (S := S) (ϵₖ : Sym V (.rel k (.cls k)))↧ₖ).1 κ
  have s := QThm.mp (QThm.mp (QThm.mp (q85_61 hκ) (QL.t3_27 _ _)) (qiffMp ((e.is hκ).at2 (e.is g)
    (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))) (q73_36 _ _)
  qiffTrans ((e.is hκ).at qextNonempty) (qiffTrans s (qiffSymm ((e.is g).at qextNonempty)))
/-- ✱85·63 `⊢ : ∈↧''Cl ex'α ∈ Cls ex² excl : ∃!∈_Δ'Cl ex'α . ≡ . ∃!∈_Δ'∈↧''Cl ex'α`. "(α) . ∃!∈_Δ'Cl ex'α is
    'Zermelo's axiom'" (p. 558). This proposition does not assert it. PM's Dem., with x ↓ β for a member of ↓β''β,
    where β has the member x. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star85_63_without_given`). -/
theorem q85_63 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (QF.and
    (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun μ => ϵₖ↧ₖ ʻʻₖ μ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)
    (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun μ => μ) (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) fun ν => ∃!ₖ ν)
      (symDesc (symFnVia ϵₖ𝚫ₖ (fun μ => ϵₖ↧ₖ ʻʻₖ μ) (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) fun ν => ∃!ₖ ν))) :=
  let C : Sym V (.cls (.cls k)) := symParts (fun β α => QF.and (β ⊂ₖ α) (∃!ₖ β)) α
  have c : KIs S (𝐂𝐥𝐞𝐱ₖ ʻₖ α) C := qrelClEx.is hα
  have g : QThm S (symGiven C) := c.given
  have e := fun {m : Arg} => qrelSels (S := S) (P := (ϵₖ : Sym V (.rel m (.cls m)))) qgivenMembership
  have r := qrelCouples (S := S) (ϵₖ : Sym V (.rel k (.cls k)))
  have n : QThm S (Λₖ ∼∈ₖ ϵₖ↧ₖ ʻʻₖ C) := QThm.mp g (qabsurd (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (r.mem _ _))) fun φ =>
    have b := QL.t3_27 (S := S) _ (QF.and (Arg.app (.cls k) φ ∈ₖ C) (Λₖ =ₖ (↓ₖ (Arg.app (.cls k) φ)) ʻʻₖ
      symRefCls ϵₖ (Arg.app (.cls k) φ)))
    qexOut (qsyl (qsyl b (QL.t3_26 _ _)) (qsyl (qiffMp (qrelClEx.partAt α φ)) (QL.t3_27 _ _))) fun ψ =>
      qclash (qeqTakeR (qweak (qsyl b (QL.t3_27 _ _))) (qsyl (qexIn (G := fun Y => QF.and
          (Y ∈ₖ symRefCls ϵₖ (Arg.app (.cls k) φ))
          (symPair (Arg.app k ψ) (Arg.app (.cls k) φ) =ₖ symPair Y (Arg.app (.cls k) φ)))
          (Kind.ext_and (qextMem _) ((qmapPairL _).ext (Kind.ext_eqR (Arg.isKind _) _)))
          (qput ((Arg.isKind _).red_p ψ)) (qcomp (qsyl (qsyl (QL.t3_27 _ _) (qiffMpr (q62_1 _ _)))
            (qiffMpr (qmemReferents _ _ _))) (qeqSelf (qput (qgivenPair _ _)))))
          (qiffMpr ((qrelDownR ((Arg.isKind _).red_p φ)).mem _ _))))
        (qput (qsym24_105 _))))
  qandI (QThm.mp (QThm.mp (qandI (qcouplesExcl ϵₖ C) n) (qiffMpr (q84_13 _)))
      (qiffMpr (c.at ((qkfunImg ϵₖ↧ₖ).ext (qextMem _)))))
    (qiffTrans ((e.via1 c).at qextNonempty) (qiffTrans (qiffSymm ((e.is g).at qextNonempty))
      (qiffTrans (q85_62 g) (qiffTrans ((e.is ((qkfunImg ϵₖ↧ₖ).1 C)).at qextNonempty)
        (qiffSymm ((e.via (qkfunImg ϵₖ↧ₖ) c).at qextNonempty))))))
end Zermelo

/-! ## ✱85·7 to ✱85·81: sub-classes of the classes selected from -/
section SubClasses
variable (R : Sym V (.rel (.cls k) (.cls k))) (lam : Sym V (.cls (.cls k)))
/-- ✱85·7 `⊢ :. β ∈ λ . ⊃_β . R'β ⊂ β : M ∈ ∈_Δ'R''λ : ⊃ . M | R ↾ λ ∈ ∈_Δ'λ . D'(M | R ↾ λ) = D'M`. PM's Dem., with a
    lemma on the domain of a product (`qselsProdDom`) for ✱74·44. λ, `lam` in Lean, has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star85_7_without_given`). -/
theorem q85_7 [Reducibility S] (M : Sym V (.rel k (.cls k)))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (symAll fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => γ ⊂ₖ β))
      (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ lam)) fun μ => M ∈ₖ μ))
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ (R ↾ₖ lam) ∈ₖ μ)
      (symDesc (𝐃ₖ ʻₖ (M ❘ₖ (R ↾ₖ lam))) fun γ => symDesc (𝐃ₖ ʻₖ M) fun δ => γ =ₖ δ))) :=
  let U := fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => γ ⊂ₖ β)
  let A := symAll U
  let B := symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ lam)) fun μ => M ∈ₖ μ
  let H := QF.and A B
  have m : QThm S (imp H B) := QL.t3_27 _ _
  have u : ∀ θ, QThm S (imp H (U (Arg.app (.cls k) θ))) := fun θ =>
    qsyl (QL.t3_26 _ _) (q10_1 (fun θ => U (Arg.app (.cls k) θ)) θ)
  have e : ∀ θ, QThm S (imp H (imp (Arg.app (.cls k) θ ∈ₖ lam) (symE (R ʻₖ Arg.app (.cls k) θ)))) :=
    fun θ => qimpImpTransR (u θ) (Kind.descE _)
  have one := qsyl (q10_11_21 fun θ => qded (qimpMpH (qmeetL (QL.t3_27 _ _)) (qweak (e θ))))
    (qiffMpr (qlimOne R lam))
  have c := qlimCdom (qput hlam) (q10_11_21 fun θ => qimpImpTransR (e θ) (qsym33_43 R _))
  have d := qeqTransUnder (qput (qsym37_401 R lam)) (qturnUnder (qselsCdom m))
  have sub : QThm S (imp H (M ❘ₖ (R ↾ₖ lam) ⪽ₖ ϵₖ)) := qrSubOf fun φ θ =>
    qprodOut (QL.t3_27 _ _) fun ψ =>
      let x := Arg.app k φ
      let β := Arg.app (.cls k) θ
      let γ := Arg.app (.cls k) ψ
      have a := QL.t3_27 (S := S) (QF.and H (symHolds x (M ❘ₖ (R ↾ₖ lam)) β))
        (QF.and (symHolds x M γ) (symHolds γ (R ↾ₖ lam) β))
      have r := qsyl a (QL.t3_27 _ _)
      have s := qimpMpH (qlimR r) (qweak (qweak (u θ)))
      have t := qmpIff s (qvalueAtH (qsyl s (Kind.descE _)) (qlimL r) (qextSubL β))
      have z := qrSubTake (qweak (qweak (qselsSub m))) (qsyl a (QL.t3_26 _ _))
      qsyl (qsubTake t (qsyl z (qiffMp (q62_1 _ _)))) (qiffMpr (q62_1 _ _))
  qcomp (qselsMake (qput qgivenMembership) (qsyl (qcomp (qselsOne m) one) (q71_25 _ _)) sub
      (qeqTransUnder (qcdomOver M _ (qsubOfEq d)) c))
    (qmprIff (qselsProdDom m) (qrelDom.at2Under qrelDom (qput (qgivenRProd _ _))
      (qsyl (qselsOne m) (qmemGiven _ _)) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => Kind.ext_eqR (Arg.isKind _) _))
/-- ✱85·701 `⊢ :. β ∈ λ . ⊃_β . R'β ⊂ β : ⊃ . D''∈_Δ'R''λ ⊂ D''∈_Δ'λ` [✱85·7] The hint. λ, `lam` in Lean, has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star85_701_without_given`). -/
theorem q85_701 [Reducibility S] {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symAll fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => γ ⊂ₖ β))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν)) :=
  let H := symAll fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => γ ⊂ₖ β)
  let A := symSelectionCls ϵₖ (R ʻʻₖ lam)
  have a := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is ((qkfunImg R).1 lam)
  have b := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is hlam
  qsyl (q10_11_21 fun φ => qded (
    let X := Arg.app (.cls k) φ
    have u := a.at ((qkfunImg 𝐃ₖ).ext (qextMemCls X))
    have v := b.at ((qkfunImg 𝐃ₖ).ext (qextMemCls X))
    qsyl (qdomsOut (qsyl (QL.t3_27 H (X ∈ₖ 𝐃ₖ ʻʻₖ A)) (qiffMpr u)) fun ρ =>
      let M := Arg.app (.rel k (.cls k)) ρ
      let U := symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ lam)) fun μ => M ∈ₖ μ
      have w := QL.t3_27 (S := S) (QF.and H (X ∈ₖ 𝐃ₖ ʻʻₖ A)) (QF.and U (X =ₖ symDomCls M))
      have m := qsyl w (QL.t3_26 _ _)
      have t := qsyl (qcomp (qweak (QL.t3_26 _ _)) m) (q85_7 R M hlam)
      qdomsIn (qsyl t (QL.t3_26 _ _)) (qeqTransUnder (qsyl w (QL.t3_27 _ _)) (qturnUnder (qselsProdDom m))))
      (qiffMp v))) (qiffMpr (a.at2 b (fun _ => (qkfunImg _).ext (qextSubL _))
        fun _ => (qkfunImg _).ext (qextSubR _)))
/-- ✱85·702 `⊢ :. β ∈ λ . ⊃_β . R'Cl'β ∈ Cl'β : ⊃ . D''∈_Δ'R''Cl''λ ⊂ D''∈_Δ'λ` [✱85·701 R | Cl/R] R relates classes
    to classes of classes here. The hint. λ, `lam` in Lean, has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star85_702_without_given`). -/
theorem q85_702 [Reducibility S] (R : Sym V (.rel (.cls k) (.cls (.cls k))))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (symAll fun β => imp (β ∈ₖ lam)
      (symDesc (symFnVia R (fun μ => μ) (𝐂𝐥ₖ ʻₖ β)) fun γ => symDesc (𝐂𝐥ₖ ʻₖ β) fun μ => γ ∈ₖ μ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ 𝐂𝐥ₖ ʻʻₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν)) :=
  have h := q10_11_27 (S := S) fun θ =>
    let β := Arg.app (.cls k) θ
    have g := (Arg.isKind (S := S) (.cls k)).red_p θ
    have u := qdescMono (symFnVia R (fun μ => μ) (𝐂𝐥ₖ ʻₖ β)) fun φ =>
      qiffMp (q60_2 g ((Arg.isKind _).red_p φ))
    qimpCongr (QL.t2_08 (β ∈ₖ lam)) (qsyl u (qiffMp (QThm.mp qrelCl.one (qviaProd R 𝐂𝐥ₖ β _))))
  let G := fun μ : Sym V (.cls (.rel k (.cls k))) =>
    symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν
  qsyl (qsyl h (q85_701 (R ❘ₖ 𝐂𝐥ₖ) hlam))
    (qiffMp (QThm.mp (qsym37_33 R 𝐂𝐥ₖ lam) (qextValue ϵₖ𝚫ₖ G _ _)))
/-- ✱85·71 `⊢ : R ∈ ∈_Δ'Cl''λ . ⊃ . D''∈_Δ'D'R ⊂ D''∈_Δ'λ` [✱85·702 . ✱83·2] "This proposition asserts that if we can
    select one sub-class out of each member of λ (where λ is a class of classes), then selections from the sub-classes
    so obtained are selections from λ" (p. 559). The hint. λ, `lam` in Lean, has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star85_71_without_given`). -/
theorem q85_71 [Reducibility S] (R : Sym V (.rel (.cls k) (.cls (.cls k))))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (symDesc (ϵₖ𝚫ₖ ʻₖ (𝐂𝐥ₖ ʻʻₖ lam)) fun μ => R ∈ₖ μ)
    (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν)) :=
  let κ := 𝐂𝐥ₖ ʻʻₖ lam
  let H := symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ
  have r := QL.t2_08 (S := S) H
  have h := q10_11_21 fun θ => qded (
    let β := Arg.app (.cls k) θ
    let A := symParts (fun γ δ => γ ⊂ₖ δ) β
    have g := (Arg.isKind (S := S) (.cls k)).red_p θ
    have c := qrelCl.is g
    have t : QThm S (symHolds A 𝐂𝐥ₖ β) := QThm.mp ((Arg.isKind _).reflX c.given) (qiffMpr (qrelCl.val _ g))
    have a := qsyl (qcomp (QL.t3_27 H (β ∈ₖ lam)) (qput t)) (qimgHas 𝐂𝐥ₖ A β lam)
    have u := qmprIff a (qweak (qselsArg r A))
    have v := qsyl (qcomp (qweak (qselsOne r)) u) (qoneHas R A)
    have w : QThm S (imp (QF.and H (β ∈ₖ lam)) (symDesc (R ʻₖ A) fun γ => γ ∈ₖ A)) :=
      qimpMpH v (qdescMonoH _ fun _ => qded
        (qsyl (qrSubTake (qweak (qweak (qselsSub r))) (QL.t3_27 _ _)) (qiffMp (q62_1 _ _))))
    qmprIff (qsyl w (qdescMono (G := fun γ => γ ∈ₖ A) _ fun φ => qiffMpr (c.at (qextMemCls (Arg.app _ φ)))))
      (qdescCongrUnder _ fun _ => qput (c.at (qextHoldsR R _))))
  let G := fun μ : Sym V (.cls (.rel k (.cls k))) =>
    symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν
  have g : Kind.Ext S (Arg.el (.cls (.rel k (.cls k)))) G :=
    Kind.ext_desc (F := fun ν μ => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν) _ fun _ => (qkfunImg _).ext (qextSubL _)
  have d := qsyl (qsyl (q80_34 ϵₖ R κ) (QL.t3_27 _ _)) (qdescMono _ fun _ => qiffMp (qsym13_16 _ _))
  qmprIff (qsyl (qsyl h (q85_702 R hlam)) (qselsOut g)) (qviaUnder (qrelSels qgivenMembership) d g)
/-- ✱85·72 `⊢ :. (S''λ) ↿ S ∈ 1 → 1 : β ∈ λ . ⊃_β . R'β ⊂ S'β : ⊃ . D''∈_Δ'R''λ ⊂ D''∈_Δ'S''λ`. The print of 1910 (p.
    559) has (S''β) ↿ S in the hypothesis, with a β that is not the β bound after it, and is false so
    (`check_star85_72_as_printed`). Lines (3) and (4) of the Dem. cite ✱74·53 and ✱74·171, which ask for (S''λ) ↿ S,
    and ✱111·3 has that. The second edition prints the same as the first (p. 534). PM's Dem. with (S''λ) ↿ S in lines
    (3) and (4) (`qbackProdAt`, `qbackProdImage`). -/
theorem q85_72 [Reducibility S] (R T : Sym V (.rel (.cls k) l)) (lam : Sym V (.cls l)) : QThm S (imp
    (QF.and ((T ʻʻₖ lam) ↿ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symAll fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => symDesc (T ʻₖ β) fun δ => γ ⊂ₖ δ)))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (T ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν)) :=
  let κ := T ʻʻₖ lam
  let U := fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => symDesc (T ʻₖ β) fun δ => γ ⊂ₖ δ)
  let H := QF.and (κ ↿ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll U)
  have u := qoneR (QL.t3_26 (S := S) (κ ↿ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll U))
  have v : ∀ θ, QThm S (imp H (U (Arg.app l θ))) := fun θ =>
    qsyl (QL.t3_27 _ _) (q10_1 (fun θ => U (Arg.app l θ)) θ)
  have c : QThm S (imp H (lam ⊂ₖ symCdomCls T)) := q10_11_21 fun θ =>
    qimpImpTransR (v θ) (qsyl (qdescE2 _ _ (fun γ δ => γ ⊂ₖ δ)) (qsym33_43 T _))
  have h : QThm S (imp H (symAll fun δ => imp (δ ∈ₖ κ) (symDesc ((R ❘ₖ T̆ₖ) ʻₖ δ) fun γ => γ ⊂ₖ δ))) :=
    q10_11_21 fun φ => qded (
      let δ := Arg.app (.cls k) φ
      have d := QL.t3_27 (S := S) H (δ ∈ₖ κ)
      qexOut (qsyl d (qiffMp (qsym37_1 T lam δ))) fun θ =>
        let β := Arg.app l θ
        have w := QL.t3_27 (S := S) (QF.and H (δ ∈ₖ κ)) (QF.and (β ∈ₖ lam) (symHolds δ T β))
        have t := qsyl w (QL.t3_27 _ _)
        have f := qimpMpH (qsyl w (QL.t3_26 _ _)) (qweak (qweak (v θ)))
        have e := qsyl f (qdescE2 _ _ (fun γ δ => γ ⊂ₖ δ))
        qmprIff (qimpMpH f (qdescMonoH _ fun _ => qsyl (qvalueAtH e t (qextSubR _)) (QL.t3_26 _ _)))
          (qbackProdAt (qweak (qweak u)) (qweak d) t R (fun γ => γ ⊂ₖ δ)))
  let G := fun μ : Sym V (.cls (.rel k (.cls k))) =>
    symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν
  qmpIff (qsyl h (q85_701 (R ❘ₖ T̆ₖ) ((qkfunImg T).1 lam))) (qsyl (qbackProdImage u c R) (qextValue ϵₖ𝚫ₖ G _ _))
/-- If H implies λ ∈ Cls² excl, s'ᗡ''T'α ⊂ α for each α ∈ λ, R ∈ ∈_Δ'T''λ, β ∈ λ, γTβ, P ∈ D'R for the class,
    xPy and y ∈ β, then H implies PRγ. -/
theorem qselRelAt [Reducibility S] {H : QF V} {lam : Sym V (.cls (.cls k))}
    {T : Sym V (.rel (.cls (.rel j k)) (.cls k))} {R : Sym V (.rel (.rel j k) (.cls (.rel j k)))}
    {β : Sym V (.cls k)} {γ : Sym V (.cls (.rel j k))} {P : Sym V (.rel j k)} {x : Sym V j} {y : Sym V k}
    (e : QThm S (imp H (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)))
    (s : QThm S (imp H (symAll fun α => imp (α ∈ₖ lam) (symDesc (T ʻₖ α) fun δ => sʻᗡₖ ʻʻₖ δ ⊂ₖ α))))
    (r : QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ (T ʻʻₖ lam)) fun μ => R ∈ₖ μ))) (b : QThm S (imp H (β ∈ₖ lam)))
    (t : QThm S (imp H (symHolds γ T β))) (p : QThm S (imp H (P ∈ₖ symDomCls R)))
    (a : QThm S (imp H (symHolds x P y))) (m : QThm S (imp H (y ∈ₖ β))) : QThm S (imp H (symHolds P R γ)) :=
  qdomOut p fun χ =>
    let δ := Arg.app (.cls (.rel j k)) χ
    have w := QL.t3_27 (S := S) H (symHolds P R δ)
    qexOut (qsyl (qmpIff (qcdomHas w) (qweak (qselsArg r δ))) (qiffMp (qsym37_1 T lam δ))) fun θ =>
      let α := Arg.app (.cls k) θ
      have u := QL.t3_27 (S := S) (QF.and H (symHolds P R δ)) (QF.and (α ∈ₖ lam) (symHolds δ T α))
      have l := qsyl u (QL.t3_26 _ _)
      have d := qsyl u (QL.t3_27 _ _)
      have c := qimpMpH l (qweak (qweak (qsyl s (q10_1 (fun θ =>
        let α := Arg.app (.cls k) θ
        imp (α ∈ₖ lam) (symDesc (T ʻₖ α) fun δ => sʻᗡₖ ʻʻₖ δ ⊂ₖ α)) θ))))
      have n := qrelMemberArg (qweak (qweak (qselsSub r))) c d (qweak w) (qweak (qweak a))
      have i := qmanyOut (qweak (qweak (qexclMany e))) (qlimIn (qsyl n (qiffMpr (q62_1 _ _))) l)
        (qweak (qweak (qlimIn (qsyl m (qiffMpr (q62_1 _ _))) b)))
      have g := qextPut (G := fun z => symHolds γ T z) (qextHoldsR T γ) i (qweak (qweak t))
      have f := qsyl c (Kind.descE _)
      qmpIff (qmprIff (qweak w) (qvalueAtH f d (qextHoldsR R P))) (qvalueAtH f g (qextHoldsR R P))
/-- ✱85·81 `⊢ :. λ ∈ Cls² excl : β ∈ λ . ⊃_β . s'ᗡ''T'β ⊂ β : R ∈ ∈_Δ'T''λ : ⊃ : β ∈ λ . ⊃_β . (ṡ'D'R) ↾ β = R'T'β`. T
    relates classes of relations to classes, and R relates relations to such classes. PM's Dem. at couples
    (`qselRelAt`). -/
theorem q85_81 [Reducibility S]
    (T : Sym V (.rel (.cls (.rel j k)) (.cls k))) (R : Sym V (.rel (.rel j k) (.cls (.rel j k)))) : QThm S (imp
    (QF.and (QF.and (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symAll fun β => imp (β ∈ₖ lam) (symDesc (T ʻₖ β) fun γ => sʻᗡₖ ʻʻₖ γ ⊂ₖ β)))
      (symDesc (ϵₖ𝚫ₖ ʻₖ (T ʻʻₖ lam)) fun μ => R ∈ₖ μ))
    (symAll fun β => imp (β ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ R) fun γ =>
      symDesc (symFnVia R (fun μ => μ) (T ʻₖ β)) fun Q => (ṡʻγ) ↾ₖ β =ₖ Q))) :=
  let U := fun β => imp (β ∈ₖ lam) (symDesc (T ʻₖ β) fun γ => sʻᗡₖ ʻʻₖ γ ⊂ₖ β)
  let A := QF.and (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symAll U)
  let B := symDesc (ϵₖ𝚫ₖ ʻₖ (T ʻʻₖ lam)) fun μ => R ∈ₖ μ
  let H := QF.and A B
  have e : QThm S (imp H (lam ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have s : QThm S (imp H (symAll U)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have r : QThm S (imp H B) := QL.t3_27 _ _
  q10_11_21 fun θ => qded (
    let β := Arg.app (.cls k) θ
    let L := (ṡʻsymDomCls R) ↾ₖ β
    have b := QL.t3_27 (S := S) H (β ∈ₖ lam)
    have c := qimpMpH b (qweak (qsyl s (q10_1 (fun θ => U (Arg.app (.cls k) θ)) θ)))
    qdomPut (qweak (qsyl (qselsOne r) (qmemGiven R _)))
      (qkfunRSum.ext ((qmapLimL β).ext (qextEqDesc _))) (
      qcdomOut (qsyl (qsyl c (Kind.descE _)) (qsym33_43 T β)) fun χ =>
        let γ := Arg.app (.cls (.rel j k)) χ
        let K := QF.and (QF.and H (β ∈ₖ lam)) (symHolds γ T β)
        have t : QThm S (imp K (symHolds γ T β)) := QL.t3_27 _ _
        have m := qsyl (qcomp (qweak b) t) (qimgHas T γ β lam)
        have u := qweak (A := symHolds γ T β) (qweak (A := β ∈ₖ lam) r)
        have one := qselsOne u
        have z := qmprIff m (qselsArg u γ)
        have h : QThm S (imp K (symDesc (R ʻₖ γ) fun Q => L =ₖ Q)) :=
          qcdomOut z fun ρ =>
            let Q := Arg.app (.rel j k) ρ
            let W := QF.and K (symHolds Q R γ)
            have q : QThm S (imp W (symHolds Q R γ)) := QL.t3_27 _ _
            have sub := qsyl (qdomHas q) (q41_13 _ _)
            have eq : QThm S (imp W (L =ₖ Q)) :=
              qrelEqUnder (qput (qgivenLimCdom _ _)) (qput ((Arg.isKind _).red_p ρ)) fun φ ψ =>
                let x := Arg.app j φ
                let y := Arg.app k ψ
                have v := QL.t3_27 (S := S) W (symHolds x L y)
                have w := QL.t3_27 (S := S) W (symHolds x Q y)
                qiffIn (qexOut (qsyl (qlimL v) (qiffMp (q41_11 _ x y))) fun σ =>
                  let P := Arg.app (.rel j k) σ
                  have a := QL.t3_27 (S := S) (QF.and W (symHolds x L y))
                    (QF.and (P ∈ₖ symDomCls R) (symHolds x P y))
                  have p := qselRelAt (qweak (qweak (qweak (qweak (qweak e)))))
                    (qweak (qweak (qweak (qweak (qweak s))))) (qweak (qweak (qweak u)))
                    (qweak (qweak (qweak (qweak b)))) (qweak (qweak (qweak t))) (qsyl a (QL.t3_26 _ _))
                    (qsyl a (QL.t3_27 _ _)) (qweak (qlimR v))
                  qrEqTake (qoneOut (qweak (qweak (qweak one))) p (qweak (qweak q))) (qsyl a (QL.t3_27 _ _)))
                  (qlimIn (qrSubTake (qweak sub) w) (qrelMemberArg (qweak (qweak (qselsSub u)))
                    (qweak (qweak (qweak c))) (qweak (qweak t)) (qweak q) w))
            qmprIff eq (qimpMpH q (qweak (qsyl one (qoneAt R Q γ (Kind.ext_eqR (Arg.isKind _) L)))))
        qmprIff h (qdescCongrUnder _ fun _ => qvalueAtH (qweak (qsyl c (Kind.descE _))) t (qextHoldsR R _))))
end SubClasses

/-! ## ✱85·72 as the print of 1910 has it

  The print has (S''β) ↿ S ∈ 1 → 1, and the β there is not the β that ⊃_β binds after it: it is a real variable, for a
  class of the things that the bound β stands for. So the proposition is asserted for every such class, and for the
  null-class among them, with which the condition says nothing. In the instance x and y are different things of one
  kind, R relates ι'x to x and ι'y to y, and S relates ι'x ∪ ι'y to both. -/
section Printed
/-- ✱85·72 as the print of 1910 has it (p. 559), with b for the first β, and T for S: `(S''β) ↿ S ∈ 1 → 1 : β ∈ λ . ⊃_β
    . R'β ⊂ S'β : ⊃ . D''∈_Δ'R''λ ⊂ D''∈_Δ'S''λ`. -/
@[reducible] def QF.printed85_72 (R T : Sym V (.rel (.cls k) l)) (b lam : Sym V (.cls l)) : QF V := imp
  (QF.and ((T ʻʻₖ b) ↿ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => symDesc (T ʻₖ β) fun δ => γ ⊂ₖ δ)))
  (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (T ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν)
/-- a ↓ b ∈ P_Δ'ι'b, if aPb. ι'b is written as the class that it is. -/
theorem qpairSelectedAt [Reducibility S] {a : Sym V k} {b : Sym V l} {P : Sym V (.rel k l)}
    (h : QThm S (symHolds a P b)) : QThm S (symDesc (P𝚫ₖ ʻₖ (symUnit b)) fun μ => symPair a b ∈ₖ μ) :=
  have ha := qholdsLeft (S := S) a P b
  QThm.mp h (qselsMake (qholdsGivenM a P b) (qoneL (qput (qpairOne a b)))
    (qmprIff (QL.t2_08 _) (qpairSub ha (qholdsRight a P b) P)) (qpairCdom ha b))
/-- a ↓ x ⊍ b ↓ y holds of a and x, and of b and y. -/
theorem qpairsHold [Reducibility S] {a b : Sym V k} {x y : Sym V l} (ha : QThm S (symGiven a))
    (hb : QThm S (symGiven b)) (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symHolds a (symPair a x ⊍ₖ symPair b y) x) ∧
    QThm S (symHolds b (symPair a x ⊍ₖ symPair b y) y) :=
  ⟨QThm.mp (qandI ((Arg.isKind _).reflX ha) ((Arg.isKind _).reflX hx))
      (qsyl (QL.t2_2 _ _) (qiffMpr (qpairsAt _ _ _ _ _ _))),
    QThm.mp (qandI ((Arg.isKind _).reflX hb) ((Arg.isKind _).reflX hy))
      (qsyl (qorIn _ _) (qiffMpr (qpairsAt _ _ _ _ _ _)))⟩
/-- It is in 1 → Cls, if x ≠ y. -/
theorem qpairsOneMany [Reducibility S] (a b : Sym V k) {x y : Sym V l} (hne : QThm S (x ≠ₖ y)) :
    QThm S (symPair a x ⊍ₖ symPair b y ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) :=
  QThm.mp hne (qoneMake (H := x ≠ₖ y) (qgivenRUnion _ _) fun φ ψ θ =>
    let H := QF.and (x ≠ₖ y) (QF.and (symHolds (Arg.app k φ) (symPair a x ⊍ₖ symPair b y) (Arg.app l θ))
      (symHolds (Arg.app k ψ) (symPair a x ⊍ₖ symPair b y) (Arg.app l θ)))
    have p : QThm S (imp H _) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qpairsAt _ _ _ _ _ _))
    have q : QThm S (imp H _) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qpairsAt _ _ _ _ _ _))
    have n : QThm S (imp H (x ≠ₖ y)) := QL.t3_26 _ _
    qorOut p
      (qorOut (qweak q)
        (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
        (qclash (qeqTransUnder (qturnUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qweak (qweak n))))
      (qorOut (qweak q)
        (qclash (qeqTransUnder (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qweak (qweak n)))
        (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          (qturnUnder (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))))
variable {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
include hx hy in
/-- ✱85·72 as printed is refuted by any two different things x and y of one kind. -/
theorem refute85_72 [Reducibility S] (hne : QThm S (x ≠ₖ y)) :
    let C := symUnit x ∪ₖ symUnit y
    QThm S (.neg (QF.printed85_72 (symPair (symUnit x) x ⊍ₖ symPair (symUnit y) y) (symPair C x ⊍ₖ symPair C y)
      Λₖ C)) :=
  let A := symUnit x
  let B := symUnit y
  let C := A ∪ₖ B
  let R := symPair A x ⊍ₖ symPair B y
  let T := symPair C x ⊍ₖ symPair C y
  have gA : QThm S (symGiven A) := qkfunUnit.1 x
  have gB : QThm S (symGiven B) := qkfunUnit.1 y
  have gC : QThm S (symGiven C) := qgivenUnion A B
  have r := qpairsHold gA gB hx hy
  have t := qpairsHold gC gC hx hy
  have xC : QThm S (x ∈ₖ C) := QThm.mp hx (qjoinL (qunitHas (QL.t2_08 _)))
  have yC : QThm S (y ∈ₖ C) := QThm.mp hy (qjoinR (qunitHas (QL.t2_08 _)))
  have oR := qpairsOneMany (S := S) A B hne
  have oT := qpairsOneMany (S := S) C C hne
  -- T is C's relation alone
  have tC : ∀ φ θ, QThm S (imp (symHolds (Arg.app (.cls k) φ) T (Arg.app k θ)) (Arg.app (.cls k) φ =ₖ C)) :=
    fun _ _ =>
    qsyl (qiffMp (qpairsAt _ _ _ _ _ _)) (qorOut (QL.t2_08 _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
  -- the condition on S says nothing at the null-class
  have h1 : QThm S ((T ʻʻₖ Λₖ) ↿ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := QThm.mp hne (qoneEmpty (qgivenLimDom _ _) fun φ _ =>
    qrefute (H := x ≠ₖ y) (B := Arg.app (.cls k) φ ∈ₖ Λₖ)
      (qeqTake (qput (qsym37_29 T)) (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qsym35_1 _ T _ _)) (QL.t3_26 _ _))))
      (qput (qsym24_105 _)))
  -- R'β ⊂ S'β, from β = z, ARz, CSz and A ⊂ C
  have v : ∀ (θ : V k.ty) {D : Sym V (.cls k)} {z : Sym V k}, QThm S (symHolds D R z) → QThm S (symHolds C T z) →
      QThm S (D ⊂ₖ C) → QThm S (imp (Arg.app k θ =ₖ z)
        (symDesc (R ʻₖ Arg.app k θ) fun γ => symDesc (T ʻₖ Arg.app k θ) fun δ => γ ⊂ₖ δ)) := fun θ D z a b s =>
    have a' := qextPut (S := S) (H := Arg.app k θ =ₖ z) (G := fun y => symHolds D R y) (qextHoldsR R D) (QL.t2_08 _)
      (qput a)
    have b' := qextPut (S := S) (H := Arg.app k θ =ₖ z) (G := fun y => symHolds C T y) (qextHoldsR T C) (QL.t2_08 _)
      (qput b)
    qmprIff (qmprIff (qput s) (qimpMpH b' (qput (QThm.mp oT (qoneAt T C (Arg.app k θ) (qextSubR D))))))
      (qimpMpH a' (qput (QThm.mp oR (qoneAt R D (Arg.app k θ)
        (Kind.ext_desc (F := fun δ γ => γ ⊂ₖ δ) _ fun _ => qextSubL _)))))
  have h2 : QThm S (symAll fun β => imp (β ∈ₖ C) (symDesc (R ʻₖ β) fun γ => symDesc (T ʻₖ β) fun δ => γ ⊂ₖ δ)) :=
    q10_11 fun θ => qjoinOut (QL.t2_08 _)
      (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ x))) (v θ r.1 t.1 (QThm.mp (qsym22_58 A B) (QL.t3_26 _ _))))
      (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ y))) (v θ r.2 t.2 (QThm.mp (qsym22_58 A B) (QL.t3_27 _ _))))
  -- M = x ↓ ι'x ⊍ y ↓ ι'y selects x from ι'x and y from ι'y
  let M : Sym V (.rel k (.cls k)) := symPair x A ⊍ₖ symPair y B
  have nAB : QThm S (A ≠ₖ B) := QThm.mp hne (QThm.mp (qiffMp (QThm.mp hx (qunitEq (QL.t2_08 _)))) (QL.t2_16 _ _))
  have m1 := qpairSelectedAt (S := S) (a := x) (b := A) (P := ϵₖ)
    (QThm.mp hx (qsyl (qunitHas (QL.t2_08 _)) (qiffMpr (q62_1 _ _))))
  have m2 := qpairSelectedAt (S := S) (a := y) (b := B) (P := ϵₖ)
    (QThm.mp hy (qsyl (qunitHas (QL.t2_08 _)) (qiffMpr (q62_1 _ _))))
  have m3 := QThm.mp nAB (qselsSum (qput qgivenMembership) (qput m1) (qput m2) (qunitsApart (QL.t2_08 _))
    (qselsSub (qput m1)) (qselsSub (qput m2)))
  have e : QThm S (symUnit A ∪ₖ symUnit B =ₖ R ʻʻₖ C) := qsymEqI (qgivenUnion _ _) ((qkfunImg R).1 C) fun _ => qiffI
    (qjoinOut (QL.t2_08 _)
      (qextPut (G := fun X => X ∈ₖ R ʻʻₖ C) (qextMem _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ _)))
        (qput (QThm.mp (qandI xC r.1) (qimgHas R A x C))))
      (qextPut (G := fun X => X ∈ₖ R ʻʻₖ C) (qextMem _) (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit _ _)))
        (qput (QThm.mp (qandI yC r.2) (qimgHas R B y C)))))
    (qexOut (qiffMp (qsym37_1 R C _)) fun _ =>
      qorOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qpairsAt _ _ _ _ _ _)))
        (qjoinL (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMpr (qmemUnit _ _))))
        (qjoinR (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMpr (qmemUnit _ _)))))
  have sel : QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ C)) fun μ => M ∈ₖ μ) :=
    have i := QL.t2_08 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ (symUnit A ∪ₖ symUnit B)) fun μ => M ∈ₖ μ)
    QThm.mp m3 (qselsMake (qput qgivenMembership) (qselsOne i) (qselsSub i) (qeqTransUnder (qselsCdom i) (qput e)))
  have dom : QThm S (C =ₖ symDomCls M) := QThm.mp gA (qturnUnder (qeqTransUnder (qput (qsym33_26 _ _))
    (qeqTransUnder (qsyl (qpairDom x (qput gA)) (qmapUnionL _ _ _)) (qsyl (qpairDom y (qput gB)) (qmapUnionR _ _ _)))))
  let C1 := symSelectionCls ϵₖ (R ʻʻₖ C)
  let C2 := symSelectionCls ϵₖ (T ʻʻₖ C)
  let H := 𝐃ₖ ʻʻₖ C1 ⊂ₖ 𝐃ₖ ʻʻₖ C2
  have k1 := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is ((qkfunImg R).1 C)
  have k2 := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is ((qkfunImg T).1 C)
  have c1 : QThm S (C ∈ₖ 𝐃ₖ ʻʻₖ C1) := QThm.mp (QThm.mp dom (qexIn (G := fun N => QF.and (N ∈ₖ C1) (C =ₖ symDomCls N))
    (Kind.ext_and (qextMem _) (qkfunDom.ext (Kind.ext_eqR (Arg.isKind _) C))) (qput (qgivenRUnion _ _))
    (qcomp (qput (QThm.mp sel (qiffMp (k1.at (qextMemCls _))))) (QL.t2_08 _)))) (qiffMpr (qrelDom.mem C C1))
  -- what a selection from S''λ relates to x or y is ι'x ∪ ι'y
  have only : ∀ φ, QThm S (imp (Arg.app (.cls k) φ ∈ₖ T ʻʻₖ C) (Arg.app (.cls k) φ =ₖ C)) := fun φ =>
    qexOut (qiffMp (qsym37_1 T C _)) fun θ => qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (tC φ θ)
  qrefuteImp (qandI h1 h2) (qsyl (qiffMp (k1.at2 k2 (fun _ => (qkfunImg _).ext (qextSubL _))
      fun _ => (qkfunImg _).ext (qextSubR _)))
    (qexOut (H := H) (qsyl (qsubTake (QL.t2_08 H) (qput c1)) (qiffMp (qrelDom.mem C C2))) fun ρ =>
      let N := Arg.app (.rel k (.cls k)) ρ
      let K := QF.and H (QF.and (N ∈ₖ C2) (C =ₖ symDomCls N))
      have w : QThm S (imp K (QF.and (N ∈ₖ C2) (C =ₖ symDomCls N))) := QL.t3_27 _ _
      have n := qselsOfCls (qput (H := K) qgivenMembership) (qsyl w (QL.t3_26 _ _))
      have h : ∀ {z : Sym V k}, QThm S (z ∈ₖ C) → QThm S (imp K (symHolds z N C)) := fun {z} hz =>
        qdomOut (qeqTake (qsyl w (QL.t3_27 _ _)) (qput hz)) fun θ =>
          qextGet (G := fun γ => symHolds z N γ) (qextHoldsR N z)
            (qsyl (qmpIff (qcdomHas (QL.t3_27 _ _)) (qselsArg (qweak n) _)) (only θ)) (QL.t3_27 _ _)
      qoneOut (qselsOne n) (h xC) (h yC))) hne
/-- ✱85·72 is false in the print of 1910. The letters: x is V and y is Λ, the universal class and the null-class of
    classes; R relates ι'x to x and ι'y to y; S relates ι'x ∪ ι'y to x and to y; λ is ι'x ∪ ι'y, and the first β is the
    null-class. -/
theorem check_star85_72_as_printed [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := 𝐕ₖ; let y : Sym V (.cls (.cls k)) := Λₖ; let C := symUnit x ∪ₖ symUnit y
    QThm S (.neg (QF.printed85_72 (symPair (symUnit x) x ⊍ₖ symPair (symUnit y) y) (symPair C x ⊍ₖ symPair C y)
      Λₖ C)) :=
  refute85_72 qgivenUniv qgivenNull qunivNotNull
end Printed
/-- For relations between terms and classes of terms ✱85·14, ✱85·27, ✱85·43 and ✱85·54 hold as printed: each premise on
    a letter is a theorem there. -/
theorem check_star85_terms [Reducibility S] {a b : Ty} (P : Sym V (.rel (.ind a) (.ind b))) (α : Sym V (.cls (.ind b)))
    (κ : Sym V (.cls (.cls (.ind b)))) :
    QThm S (imp (P ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P⃗ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) ∧
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν)) ∧
    QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)
      (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) ∧
    QThm S (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ ν) :=
  ⟨q85_14 (Arg.given_rel P) (Arg.given_cls α), q85_27 κ (Arg.given_rel P), q85_43 κ (Arg.given_rel P),
    q85_54 (Arg.given_rel P) (Arg.given_cls α)⟩
/-- A proposition about P ↧ y asserts that a predicative function gives y. -/
theorem qcouplesToGiven [Reducibility S] (P : Sym V (.rel k l)) (y : Sym V l) (G : Sym V (.cls (.rel k l)) → QF V) :
    QThm S (imp (symCouplesTo P y G) (symGiven y)) :=
  qsyl (Kind.descE fun α => G ((↓ₖ y) ʻʻₖ α)) (qfnGiven P⃗ₖ y)
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱85·1 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at λ = Λ
    the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives Q. -/
theorem not_qthm_star85_1_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam))
          fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _)
      (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))))
/-- ✱85·1 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at Q = Λ̇, if no
    φ! gives λ, then the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star85_1_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam))
          fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _)))))
/-- ✱85·11 is not a theorem for every Lean function P of the type of a relation of classes to classes of classes, in any
    system: at Q = Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'Q⃗''λ, asserts that some φ!
    gives P. -/
theorem not_qthm_star85_11_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl (.cls cl))),
      QThm S (imp (Q⃗ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((P ❘ₖ Q⃗ₖ)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam))
          fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRelTo_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedRelTo))
      (qdescOut _ fun _ => (qselsNeedsRel _ _ _)) (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)))
/-- ✱85·11 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = Λ̇,
    if no φ! gives λ, then the hypothesis holds, and the consequent, which is about (P | Q⃗)_Δ'λ, asserts that some φ!
    gives λ. -/
theorem not_qthm_star85_11_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl (.cls cl))),
      QThm S (imp (Q⃗ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((P ❘ₖ Q⃗ₖ)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam))
          fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _))))
/-- ✱85·112 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at M =
    Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives Q. -/
theorem not_qthm_star85_112_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (M : Sym tagModel.den (.rel cl (.cls cl))),
      QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun μ => M ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ
          (Q⃗ₖ ↾ₖ lam) ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ Λ̇ₖ)) (qselsNeedsRel _ _ _)
      (qnoneSel qgivenMembership (qsymGivenImg _ _) (qnoneImg _ qnoneNull)))
/-- ✱85·112 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at Q = M = Λ̇,
    if no φ! gives λ, then the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives λ.
    -/
theorem not_qthm_star85_112_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (M : Sym tagModel.den (.rel cl (.cls cl))),
      QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam)) fun μ => M ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ
          (Q⃗ₖ ↾ₖ lam) ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qnoneSel qgivenMembership (qsymGivenImg _ _) (qnoneImg _ (qnoneOff _))))
/-- ✱85·12 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at λ = Λ
    the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives Q. -/
theorem not_qthm_star85_12_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q⃗ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam))
          fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _)
      (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)))
/-- ✱85·12 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at Q = Λ̇, if no
    φ! gives λ, then the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star85_12_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q⃗ₖ ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam))
          fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _))))
/-- ✱85·14 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at λ = Λ
    the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives Q. -/
theorem not_qthm_star85_14_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam))
          fun ν => symHolds μ 𝐬𝐦ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _)
      (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))))
/-- ✱85·14 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at Q = Λ̇, if no
    φ! gives λ, then the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star85_14_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (Q⃗ₖ ʻʻₖ lam))
          fun ν => symHolds μ 𝐬𝐦ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _)))))
/-- ✱85·24 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    it is about P_Δ's'κ, and so asserts that some φ! gives P. -/
theorem not_qthm_star85_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls (.cls cl))),
      QThm S (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => μ ⊂ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _))
/-- ✱85·241 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at X =
    Λ̇, κ = V and α = Λ, if no φ! gives P, then the hypothesis holds, and the consequent, which is about P_Δ'α, asserts
    that some φ! gives P. -/
theorem not_qthm_star85_241_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls (.cls cl)))
        (X : Sym tagModel.den (.rel (.rel cl cl) (.cls (.rel cl cl)))) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ) (α ∈ₖ κ))
          (symDesc (symFnVia X (fun μ => μ) (P𝚫ₖ ʻₖ α)) fun M => symDesc (P𝚫ₖ ʻₖ α) fun μ => M ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel 𝐕ₖ Λ̇ₖ Λₖ))
      (qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (qexGives fun _ => (qselsNeedsRel _ _ _)))
        (qcomp (qnoneSel qgivenMembership (qsymGivenImg _ _) (qnoneImgR _ (qnoneSelsOf _)))
          (qput (qsym24_104 qgivenNull))))
/-- ✱85·245 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at X =
    Λ̇ and κ = V, if no φ! gives P, then P_Δ''κ has no member and the hypothesis holds; but the consequent, ᗡ'ṡ'D'Λ̇ =
    s'V, is refutable, since Λ is a member of s'V. -/
theorem not_qthm_star85_245_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls (.cls cl)))
        (X : Sym tagModel.den (.rel (.rel cl cl) (.cls (.rel cl cl)))),
      QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ) (symDesc (symFnVia ᗡₖ (fun γ => ṡʻγ) (𝐃ₖ ʻₖ X))
          fun δ => δ =ₖ sʻκ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel 𝐕ₖ Λ̇ₖ))
      (qclash (qextPut (G := fun δ => Λₖ ∈ₖ δ) (qextMemCls _)
      (qiffMp ((qrelCdom.via qrelRSum.1 (qrelDom.is qgivenRNull)).at (Kind.ext_eqL (Arg.isKind _) _)))
      (qsubTake (qput (QThm.mp (qsym24_104 qgivenUniv) (q40_13 _ 𝐕ₖ))) (qput (qsym24_104 qgivenNull))))
      (qnoneAny (qnoneSides (qnoneRSum (qnoneSides qnoneRNull).1)).2 Λₖ))
      (qnoneSel qgivenMembership (qsymGivenImg _ _) (qnoneImgR _ (qnoneSelsOf _))))
/-- ✱85·25 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at X =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about P_Δ's'κ, asserts that some φ! gives P. -/
theorem not_qthm_star85_25_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (P : Sym tagModel.den (.rel cl cl))
        (X : Sym tagModel.den (.rel (.rel cl cl) (.cls (.rel cl cl)))),
      QThm S (imp (QF.and (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun μ => X ∈ₖ μ))
          (symDesc (𝐃ₖ ʻₖ X) fun γ => symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => ṡʻγ ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λₖ taggedRel Λ̇ₖ)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qnoneExcl qgivenNull qnoneNull) (qnoneSel qgivenMembership (qsymGivenImg _ _) (qnoneImg _ qnoneNull))))
/-- ✱85·26 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    the hypothesis holds, and the consequent, which is about P_Δ's'κ, asserts that some φ! gives P. -/
theorem not_qthm_star85_26_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ)) fun ν => symDesc (P𝚫ₖ ʻₖ sʻκ)
          fun μ => 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν ⊂ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λₖ taggedRel)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qnoneExcl qgivenNull qnoneNull))
/-- ✱85·27 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    the hypothesis holds, and the consequent, which is about P_Δ's'κ, asserts that some φ! gives P. -/
theorem not_qthm_star85_27_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ))
          fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λₖ taggedRel)) (qselsNeedsRel _ _ _)
      (qnoneExcl qgivenNull qnoneNull))
/-- ✱85·41 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at α = Λ
    and β = V, κ = ι'Λ ∪ ι'V is a class of mutually exclusive classes, and the consequent, which is about P_Δ'Λ, asserts
    that some φ! gives P. -/
theorem not_qthm_star85_41_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (imp (QF.and (QF.and (α ∈ₖ κ) (β ∈ₖ κ)) (α ≠ₖ β))
          (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => ṡʻμ ∩̇ₖ ṡʻν =ₖ Λ̇ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (qandI
      (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenNull) (QL.t2_2 _ _)) (qiffMpr (qmemCouple _ _ _)))
      (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenUniv) (qorIn _ _)) (qiffMpr (qmemCouple _ _ _))))
      (qsym24_1 (k := cl) (tagModel.lam1 fun _ => true)))
      (QThm.mp (QThm.mp (QThm.mp ((Arg.isKind _).reflX qgivenNull) (qsym24_34 Λₖ 𝐕ₖ)) (qcoupleExcl (QL.t2_08 _)))
        (qthm_withRed (h (symUnit Λₖ ∪ₖ symUnit 𝐕ₖ) Λₖ 𝐕ₖ taggedRel))))
      (qselsNeedsRel _ _ _))
/-- ✱85·43 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    the hypothesis holds, and the consequent, which is about P_Δ's'κ, asserts that some φ! gives P. -/
theorem not_qthm_star85_43_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (P𝚫ₖ ʻₖ sʻκ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P𝚫ₖ ʻʻₖ κ))
          fun ν => symHolds μ 𝐬𝐦ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λₖ taggedRel)) (qselsNeedsRel _ _ _)
      (qnoneExcl qgivenNull qnoneNull))
/-- ✱85·45 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ, if no
    φ! gives κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star85_45_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc
          (fun X => symDesc (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ κ)) fun β => symDesc
            (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ lam)) fun γ => symHolds X ϵₖ𝚫ₖ (β ∪ₖ γ)) fun ν => symHolds μ 𝐬𝐦ₖ ν))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λₖ)) (qdescOut _ fun _ =>
      (qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (qexGives fun _ =>
        (qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (qexGives fun _ => (qselsNeedsCls _ _ _))))))
          (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneOff _)) qnoneNull))
/-- ✱85·45 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ the
    hypothesis holds, and the consequent, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star85_45_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc
          (fun X => symDesc (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ κ)) fun β => symDesc
            (symFnVia ιₖ (fun ρ => ρ) (ϵₖ𝚫ₖ ʻₖ lam)) fun γ => symHolds X ϵₖ𝚫ₖ (β ∪ₖ γ)) fun ν => symHolds μ 𝐬𝐦ₖ ν))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ taggedCls)) (qdescOut _ fun _ =>
      (qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (qexGives fun _ =>
        (qdescOut _ fun _ => (qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf)
          (qexGives fun _ => (qselsNeedsCls _ _ _))))))) (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ qnoneNull)
            qnoneNull))
/-- ✱85·51 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at x = Λ
    it is about P_Δ'ι'x, and so asserts that some φ! gives P. -/
theorem not_qthm_star85_51_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (x : Sym tagModel.den cl),
      QThm S (QF.and (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => symDesc (P⃗ₖ ʻₖ x) fun α => μ =ₖ (↓ₖ x)
          ʻʻₖ α) (symDesc (P⃗ₖ ʻₖ x) fun α => symCouplesTo P x fun ν => (↓ₖ x) ʻʻₖ α =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qsyl (QL.t3_26 _ _)
      (qsyl (qselsViaGiven _ _ _ _) (QL.t3_26 _ _))))
/-- ✱85·51 is not a theorem for every Lean function x of the type of a class of classes, in any system: at P = Λ̇ it is
    about P_Δ'ι'x, and so asserts that some φ! gives x. -/
theorem not_qthm_star85_51_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => symDesc (P⃗ₖ ʻₖ x) fun α => μ =ₖ (↓ₖ x)
          ʻʻₖ α) (symDesc (P⃗ₖ ʻₖ x) fun α => symCouplesTo P x fun ν => (↓ₖ x) ʻʻₖ α =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (QL.t3_26 _ _)
      (qsyl (qselsViaGiven _ _ _ _) (qsyl (QL.t3_27 _ _) (qfnGiven _ _)))))
/-- ✱85·52 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at α =
    V, if no φ! gives P, then P_Δ''ι''α has no member; but P ↧ Λ is a member of P↧''α. -/
theorem not_qthm_star85_52_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (P𝚫ₖ ʻʻₖ ιₖ ʻʻₖ α =ₖ P↧ₖ ʻʻₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedMem (X := (↓ₖ Λₖ) ʻʻₖ symRefCls taggedRel Λₖ)
      (QThm.mp (QThm.mp (qandI (qsym24_104 qgivenNull)
      (QThm.mp ((Arg.isKind _).reflX ((qkfunCouplesTo taggedRel).1 Λₖ))
        (qiffMpr ((qrelCouples taggedRel).val _ qgivenNull))))
      (qimgHas _ _ _ _)) (qiffMpr (QThm.mp (qthm_withRed (h taggedRel 𝐕ₖ)) (qextMemCls _ _ _))))
        (qnoneImgR _ (qnoneSelsOf _)))
/-- ✱85·53 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at α = Λ
    it is about P_Δ'α, and so asserts that some φ! gives P. -/
theorem not_qthm_star85_53_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _))
/-- ✱85·53 is not a theorem for every Lean function α of the type of a class of classes, in any system: at P = Λ̇ it is
    about P_Δ'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star85_53_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _))
/-- ✱85·54 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at α = Λ
    it is about P_Δ'α, and so asserts that some φ! gives P. -/
theorem not_qthm_star85_54_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _))
/-- ✱85·54 is not a theorem for every Lean function α of the type of a class of classes, in any system: at P = Λ̇ it is
    about P_Δ'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star85_54_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _))
/-- ✱85·55 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at α = Λ
    it is about P_Δ'α, and so asserts that some φ! gives P. -/
theorem not_qthm_star85_55_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))
          (P↧ₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _)))
/-- ✱85·55 is not a theorem for every Lean function α of the type of a class of classes, in any system: at P = Λ̇ it is
    about P_Δ'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star85_55_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (P↧ₖ ʻʻₖ α)) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))
          (P↧ₖ ʻʻₖ α ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱85·601 is not a theorem for every Lean function α of the type of a class of classes, in any system: at κ = Λ it is
    about ∈ ↧ α, and so asserts that some φ! gives α. -/
theorem not_qthm_star85_601_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls (.cls cl))),
      QThm S (QF.and (QF.and (QF.and (QF.and (symCouplesTo ϵₖ α fun μ => μ =ₖ (↓ₖ α) ʻʻₖ α)
          (symCouplesTo ϵₖ α fun μ => symHolds μ 𝐬𝐦ₖ α)) (symHolds (ϵₖ↧ₖ ʻʻₖ κ) 𝐬𝐦ₖ κ))
            ((ϵₖ : Sym tagModel.den (.rel cl (.cls cl)))↧ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symE (ϵₖ↧ₖ ʻₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls Λₖ)) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qcouplesToGiven _ _ _))))))
/-- ✱85·601 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at α = Λ it
    says that a relation holds between a class and κ, and so asserts that some φ! gives κ. -/
theorem not_qthm_star85_601_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.ind .ind))) (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (QF.and (QF.and (QF.and (QF.and (symCouplesTo ϵₖ α fun μ => μ =ₖ (↓ₖ α) ʻʻₖ α)
          (symCouplesTo ϵₖ α fun μ => symHolds μ 𝐬𝐦ₖ α)) (symHolds (ϵₖ↧ₖ ʻʻₖ κ) 𝐬𝐦ₖ κ))
            ((ϵₖ : Sym tagModel.den (.rel (.ind .ind) (.cls (.ind .ind))))↧ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symE (ϵₖ↧ₖ ʻₖ α)))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λₖ taggedCls)) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qholdsRight _ _ _)))))
/-- ✱85·61 is not a theorem for every Lean function κ of the type of a class of classes, in any system: it is about
    ∈_Δ'κ, and so asserts that some φ! gives κ. -/
theorem not_qthm_star85_61_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (QF.and (QF.and (ϵₖ↧ₖ ʻʻₖ κ ∈ₖ 𝐂𝐥𝐬²𝐞𝐱𝐜𝐥ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (ϵₖ↧ₖ ʻʻₖ κ))
          fun ν => μ =ₖ 𝐬̇ₖ ʻʻₖ 𝐃ₖ ʻʻₖ ν)) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (ϵₖ↧ₖ ʻʻₖ κ))
              fun ν => symHolds μ 𝐬𝐦ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _))))
/-- ✱85·62 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the right member holds; the left, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star85_62_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ (ϵₖ↧ₖ ʻʻₖ κ)) fun μ => ∃!ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qselsNeedsCls _ _ _)
      (qdescHas (qnoneSel qgivenMembership (qsymGivenImg _ _) (qnoneImg _ (qnoneOff _)))))
/-- ✱85·63 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about Cl
    ex'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star85_63_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun μ => ϵₖ↧ₖ ʻʻₖ μ ∈ₖ 𝐂𝐥𝐬𝐞𝐱²𝐞𝐱𝐜𝐥ₖ)
          (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun μ => μ) (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) fun ν => ∃!ₖ ν)
            (symDesc (symFnVia ϵₖ𝚫ₖ (fun μ => ϵₖ↧ₖ ʻʻₖ μ) (𝐂𝐥𝐞𝐱ₖ ʻₖ α)) fun ν => ∃!ₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (QL.t3_26 _ _)
      (qsyl (Kind.descE _) (qfnGiven _ _))))
/-- ✱85·7 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at R = M = Λ̇, if
    no φ! gives λ, then the hypothesis holds, and the consequent, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star85_7_without_given (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))) (R : Sym tagModel.den
        (.rel (.cls (.ind .ind)) (.cls (.ind .ind)))) (M : Sym tagModel.den (.rel (.ind .ind) (.cls (.ind .ind)))),
      QThm S (imp (QF.and (symAll fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => γ ⊂ₖ β))
          (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ lam)) fun μ => M ∈ₖ μ)) (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ
            (R ↾ₖ lam) ∈ₖ μ) (symDesc (𝐃ₖ ʻₖ (M ❘ₖ (R ↾ₖ lam))) fun γ => symDesc (𝐃ₖ ʻₖ M) fun δ => γ =ₖ δ)))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λ̇ₖ Λ̇ₖ)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))
      (qcomp (q10_11_21 fun φ => qsyl (qnoneOff _ φ) (QL.t2_21 _ _)) (qnoneSel qgivenMembership (qsymGivenImg _ _)
        (qnoneImg _ (qnoneOff _)))))
/-- ✱85·701 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at R = Λ̇, if
    no φ! gives λ, then the hypothesis holds, and the consequent, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star85_701_without_given (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))) (R : Sym tagModel.den
        (.rel (.cls (.ind .ind)) (.cls (.ind .ind)))),
      QThm S (imp (symAll fun β => imp (β ∈ₖ lam) (symDesc (R ʻₖ β) fun γ => γ ⊂ₖ β))
          (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λ̇ₖ)) (qdescOut _ fun _ => (qselsNeedsCls _ _ _))
      (q10_11_21 fun φ => qsyl (qnoneOff _ φ) (QL.t2_21 _ _)))
/-- ✱85·702 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at R = Λ̇, if
    no φ! gives λ, then the hypothesis holds, and the consequent, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star85_702_without_given (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))) (R : Sym tagModel.den
        (.rel (.cls (.ind .ind)) (.cls (.cls (.ind .ind))))),
      QThm S (imp (symAll fun β => imp (β ∈ₖ lam) (symDesc (symFnVia R (fun μ => μ) (𝐂𝐥ₖ ʻₖ β)) fun γ => symDesc
          (𝐂𝐥ₖ ʻₖ β) fun μ => γ ∈ₖ μ)) (symDesc (ϵₖ𝚫ₖ ʻₖ (R ʻʻₖ 𝐂𝐥ₖ ʻʻₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ lam)
            fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λ̇ₖ)) (qdescOut _ fun _ => (qselsNeedsCls _ _ _))
      (q10_11_21 fun φ => qsyl (qnoneOff _ φ) (QL.t2_21 _ _)))
/-- ✱85·71 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at R = Λ̇, if no
    φ! gives λ, then the hypothesis holds, and the consequent, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star85_71_without_given (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))) (R : Sym tagModel.den
        (.rel (.cls (.ind .ind)) (.cls (.cls (.ind .ind))))),
      QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ (𝐂𝐥ₖ ʻʻₖ lam)) fun μ => R ∈ₖ μ) (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => γ) (𝐃ₖ ʻₖ R))
          fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => 𝐃ₖ ʻʻₖ μ ⊂ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λ̇ₖ)) (qdescOut _ fun _ => (qselsNeedsCls _ _ _))
      (qnoneSel qgivenMembership (qsymGivenImg _ _) (qnoneImg _ (qnoneOff _))))
end CounterModels
end PM

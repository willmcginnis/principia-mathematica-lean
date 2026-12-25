import PM.Star82
import PM.KindTypeClasses
import PM.KindSelectedClasses
/-!
  ✱83: selections from classes of classes (1910 print, pp. 531–539; summary pp. 531–532, numbered items pp. 532–539).
  The print has 54 numbered items, ✱83·1 to ✱83·904. All are propositions, and all are proved here. PM's S is
  `T` in Lean, where S names the system, and λ is `lam`.

  What the number is for: it puts ∈ for P in ✱80. A member R of ∈_Δ'κ picks out of each class α that is a member of κ a
  "representative" R'α (p. 531).

  Types. κ and λ are classes of classes of things of any one kind, α and β classes of such things, and R, S, M and Q
  relations of such things to classes of them. ∈ is `ϵₖ` (✱62). ✱83·8 and ✱83·81 are about types; the four definitions
  of ✱63 and ✱64 that they need are in PM/KindTypeClasses.lean.

  Conditions that PM does not print. 27 of the 54 have a premise, on 34 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On R: ✱83·27 and ·271.
  - On α: ✱83·4, ·41, ·7 and ·71.
  - On κ: ✱83·12, ·13, ·43, ·44, ·55, ·56, ·57, ·58, ·72, ·73, ·74, ·8, ·81 and ·904.
  - On κ and λ: ✱83·3, ·31, ·63, ·64, ·641, ·65 and ·902.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 27
  propositions ask nothing of their letters. Without the premises on any of its letters none of the 27 is a theorem
  for every Lean function in their place (the counter-models at the end, one for each of the 34 letters). For classes
  of terms the premise on α is a theorem (`check_star83_terms`). κ and λ are classes of classes at every type.

  Scope, as in PM/Star51.lean, PM/Star80.lean and PM/Star81.lean: each printed description has the smallest printed
  proposition around it as its scope, and the one written first has the larger scope. In ∈_Δ'ι'α, ∈_Δ'(κ ∪ ι'α),
  ∈_Δ'(ι'α ∪ ι'β), Q_Δ'ᗡ'Q and ι'R'α the inner description has the scope of ✱30·02 (`QF.symFnVia`, `QF.symFnUnion`). In
  (R'α) ↓ α the description R'α stands outside the couple, as in ✱71·6 and ✱80·41. s'κ is the class that ✱40·02 defines,
  and no description.

  Brackets. R ⊍ ῐ ↾ λ is R ⊍ (ῐ ↾ λ), S ∸ ῐ ↾ λ is S ∸ (ῐ ↾ λ), and R ⊍ x ↓ α ∈ ∈_Δ'(κ ∪ ι'α) is (R ⊍ x ↓ α) ∈ ∈_Δ'(κ ∪
  ι'α).

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. No slip was found in a statement; one line of the Dem. of ✱83·74 has ∈_Δ'κ for
  D''∈_Δ'κ.
  Every line of the Dem.s was also read for a line that is false, or that needs a hypothesis that is not printed. Beside
  the line of ✱83·74 none was found. That is one reading, and no program tried the lines.

  The ledger `data/star83_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q83_1` is ✱83·1, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k : Arg}

/-! ## ✱83·1 to ✱83·29 -/
section First
variable (R : Sym V (.rel k (.cls k))) (κ : Sym V (.cls (.cls k)))
/-- ✱83·1 `⊢ : ∃!∈_Δ'κ . ⊃ . Λ ∼∈ κ`. PM's Dem. -/
theorem q83_1 [Reducibility S] : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (Λₖ ∼∈ₖ κ)) :=
  qsyl (q80_2 ϵₖ κ) (qiffMp (q62_231 κ))
/-- ✱83·11 `⊢ : Λ ∈ κ . ⊃ . ∈_Δ'κ = Λ` [✱83·1 . Transp] From ✱80·21, Λ ∈ κ giving ∼(κ ⊂ ᗡ'∈) by ✱62·231, and not from
    ✱83·1. -/
theorem q83_11 [Reducibility S] : QThm S (imp (Λₖ ∈ₖ κ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) :=
  qsyl (qrefute (qweak (QL.t2_08 _)) (qsyl (QL.t3_27 _ _) (qiffMp (q62_231 κ)))) (q80_21 κ qgivenMembership)
/-- ✱83·12 `⊢ . ∈_Δ'κ = (∈ ↾ κ)_Δ'κ` [✱80·23] The hint. κ has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star83_12_without_given`). -/
theorem q83_12 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc ((ϵₖ ↾ₖ κ)𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν) :=
  q80_23 qgivenMembership hκ
/-- ✱83·13 `⊢ : Λ ∼∈ κ . Q = ∈ ↾ κ . ⊃ . ∈_Δ'κ = Q_Δ'ᗡ'Q` [✱80·24 . ✱62·231] The hint. κ has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star83_13_without_given`). -/
theorem q83_13 [Reducibility S] (Q : Sym V (.rel k (.cls k)))
    {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (imp (QF.and (Λₖ ∼∈ₖ κ) (Q =ₖ ϵₖ ↾ₖ κ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) :=
  qsyl (qandMono (qiffMpr (q62_231 κ)) (QL.t2_08 _)) (q80_24 ϵₖ Q hκ)
/-- ✱83·14 `⊢ : ∃!∈_Δ'κ . Q = ∈ ↾ κ . ⊃ . ∈_Δ'κ = Q_Δ'ᗡ'Q` [✱83·1·13] Nothing is asked of κ, although ✱83·13 has a
    premise on that letter. From ✱80·25 at ∈, and not from ✱83·1·13. -/
theorem q83_14 [Reducibility S] (Q : Sym V (.rel k (.cls k))) :
    QThm S (imp (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (Q =ₖ ϵₖ ↾ₖ κ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) :=
  q80_25 ϵₖ Q κ
/-- ✱83·15 `⊢ . ∈_Δ'Λ = ι'Λ̇` [✱80·26] "Hence a product of 0 factors is 1" (p. 533). Λ is the null-class of classes.
    The hint. -/
theorem q83_15 [Reducibility S] :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ Λₖ) fun μ => symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k (.cls k)))) fun ν => μ =ₖ ν) :=
  q80_26 qgivenMembership
/-- ✱83·16 `⊢ : ∃!κ . ⊃ . Λ̇ ∼∈ ∈_Δ'κ` [✱80·28] The hint. -/
theorem q83_16 [Reducibility S] : QThm S (imp (∃!ₖ κ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => Λ̇ₖ ∼∈ₖ μ)) :=
  q80_28 κ qgivenMembership
/-- ✱83·2 `⊢ :. R ∈ ∈_Δ'κ . ⊃ : α ∈ κ . ≡ . E!R'α . ≡ . R'α ∈ α` [✱80·32 . ✱62·2] "Here R'α is the 'representative' of
    α" (p. 531). The hint; R'α ∈ α is had from R ⪽ ∈ at each value of R'α. -/
theorem q83_2 [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (QF.and (iff (α ∈ₖ κ) (symE (R ʻₖ α))) (iff (symE (R ʻₖ α)) (symDesc (R ʻₖ α) fun x => x ∈ₖ α)))) :=
  have h := QL.t2_08 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  qcomp (qsyl (q80_32 ϵₖ R κ α) (QL.t3_26 _ _)) (qiffUnder
    (qimpImpTrans (qput (qsym30_32 (R ʻₖ α))) (qdescMonoH _ fun φ =>
      qded (qsyl (qrSubTake (qweak (qselsSub h)) (QL.t3_27 _ _)) (qiffMp (q62_1 (Arg.app k φ) α)))))
    (qput (Kind.descE _)))
/-- ✱83·21 `⊢ : R ∈ ∈_Δ'κ . ⊃ . D'R ⊂ s'κ` [✱80·33 . ✱62·3] The hint. -/
theorem q83_21 [Reducibility S] :
    QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ sʻκ)) :=
  have h := QL.t2_08 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  qdomPut (qsyl (qselsOne h) (qmemGiven R _)) (qextSubL _) (qextGet (G := fun γ => symDomCls R ⊂ₖ γ) (qextSubR _)
    (qput (q62_3 κ)) (qsyl (q80_33 ϵₖ R κ) (qrelDom.imp R (qextSubL _))))
/-- ✱83·22 `⊢ : R ∈ ∈_Δ'κ . ⊃ . E!!R''κ . R''κ = D'R` [✱80·34] The hint. -/
theorem q83_22 [Reducibility S] : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (QF.and (E‼ₖ R ʻʻ κ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R ʻʻₖ κ =ₖ γ))) :=
  q80_34 ϵₖ R κ
/-- ✱83·23 `⊢ : R ∈ ∈_Δ'κ . ⊃ . D'R = x̂{(∃α) . α ∈ κ . x = R'α}` [✱80·35] The hint. -/
theorem q83_23 [Reducibility S] : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (𝐃ₖ ʻₖ R) fun γ =>
    γ =ₖ fun x => symEx fun α => QF.and (α ∈ₖ κ) (symDesc (R ʻₖ α) fun z => x =ₖ z))) :=
  q80_35 ϵₖ R κ
/-- ✱83·24 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . x ∈ α . ⊃ . [{R ∸ (R'α) ↓ α} ⊍ x ↓ α] ∈ ∈_Δ'κ` [✱80·41] The hint. -/
theorem q83_24 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) : QThm S (imp
    (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)) (x ∈ₖ α))
    (symDesc (R ʻₖ α) fun z => symCouple z α fun Q => symCouple x α fun M => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ =>
      (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) :=
  qsyl (qandMono (QL.t2_08 _) (qiffMpr (q62_1 x α))) (q80_41 ϵₖ R κ x α)
/-- ✱83·25 `⊢ : ∃!∈_Δ'κ . ⊃ . ṡ'∈_Δ'κ = ∈ ↾ κ` [✱80·42] The hint. -/
theorem q83_25 [Reducibility S] :
    QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ṡʻμ =ₖ ϵₖ ↾ₖ κ)) :=
  q80_42 ϵₖ κ
/-- ✱83·26 `⊢ : Q = ∈ ↾ κ . ∃!Q_Δ'κ . ⊃ . ṡ'Q_Δ'κ = Q` [✱83·12·25] From ✱80·42 for Q, Q ↾ κ being Q, and not by
    ✱83·12·25. -/
theorem q83_26 [Reducibility S] (Q : Sym V (.rel k (.cls k))) :
    QThm S (imp (QF.and (Q =ₖ ϵₖ ↾ₖ κ) (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ))
    (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => ṡʻμ =ₖ Q)) :=
  have e := QL.t3_26 (S := S) (Q =ₖ ϵₖ ↾ₖ κ) (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
  have d := qeqTransUnder (qsyl e (qmapLimL κ _ _)) (qeqTransUnder (qput (qlimSelf ϵₖ κ)) (qturnUnder e))
  qimpMpH (qsyl (QL.t3_27 _ _) (q80_42 Q κ)) (qdescMonoH _ fun _ =>
    qded (qeqTransUnder (QL.t3_27 _ _) (qweak d)))
/-- ✱83·27 `⊢ :. R ⪽ ∈ . R ∈ 1 → Cls . ≡ : α ∈ ᗡ'R . ⊃_α . R'α ∈ α` [✱62·45 . ✱71·16] The hint. R has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star83_27_without_given`). -/
theorem q83_27 [Reducibility S] {R : Sym V (.rel k (.cls k))} (hR : QThm S (symGiven R)) :
    QThm S (iff (QF.and (R ⪽ₖ ϵₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
    (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun γ => α ∈ₖ γ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) :=
  qiffTrans (qandCongrR _ (q71_16 R)) (q62_45 hR)
/-- ✱83·271 `⊢ :. R ∈ ∈_Δ'ᗡ'R . ≡ : α ∈ ᗡ'R . ⊃_α . R'α ∈ α` [✱83·27 . ✱80·14] The hint, membership of ∈_Δ'ᗡ'R being
    read off the class (`qselsIn`). R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star83_271_without_given`). -/
theorem q83_271 [Reducibility S] {R : Sym V (.rel k (.cls k))} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => R ∈ₖ μ)
    (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun γ => α ∈ₖ γ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) :=
  have c := qrelCdom.is hR
  qiffTrans (((qrelSels qgivenMembership).via1 c).at (qextMemCls R))
    (qiffTrans (qselsIn ϵₖ _ R) (qiffTrans (QL.t4_3 _ _) (qiffTrans
      (qand_true_left ((Arg.isKind _).reflX c.given)) (qiffTrans (QL.t4_3 _ _) (q83_27 hR)))))
/-- ✱83·28 `⊢ :. R ∈ ∈_Δ'κ . ≡ : α ∈ κ . ⊃_α . R'α ∈ α : ᗡ'R = κ` [✱83·27 . ✱80·14 . ✱14·15] Nothing is asked of R and
    κ: each member asserts ᗡ'R = κ. The hint. -/
theorem q83_28 [Reducibility S] : QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (QF.and
    (symAll fun α => imp (α ∈ₖ κ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α)) (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ κ))) :=
  have g := qcdomGiven (S := S) R (fun γ => γ =ₖ κ)
  have c := qrelCdom.imp (S := S) R (Kind.ext_eqL (Arg.isKind _) κ)
  have u := qimpIffTransL (qiffTrans (QL.t4_3 _ _) (qandCongrR (R ⪽ₖ ϵₖ) (q71_16 R))) (qsyl g (qselectUnder R))
  qiffTrans (q80_14 R κ qgivenMembership) (qiffTrans (QL.t4_3 _ _) (qiffTrans (QThm.mp
    (qimpIffTrans u (Kind.qimpAll fun θ =>
      let α := Arg.app (.cls k) θ
      qsyl (qimpIffTrans (qrelCdom.atUnder g (qextMemCls α)) (qsyl c (qextMemCls α _ _))) (QL.t4_84 _ _ _)))
    (qiffMp (QL.t5_32 _ _ _))) (QL.t4_3 _ _)))
/-- ✱83·29 `⊢ :. R ∈ ∈_Δ'κ . ≡ : α ∈ κ . ≡_α . R'α ∈ α : ᗡ'R = κ` [✱83·2·28] The hint. -/
theorem q83_29 [Reducibility S] : QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (QF.and
    (symAll fun α => iff (α ∈ₖ κ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α)) (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ κ))) :=
  have e := q83_28 (S := S) R κ
  qiffI (qcomp (q10_11_21 fun θ =>
      have h := q83_2 (S := S) R κ (Arg.app (.cls k) θ)
      qimpIffTrans (qsyl h (QL.t3_26 _ _)) (qsyl h (QL.t3_27 _ _))) (qsyl (qiffMp e) (QL.t3_27 _ _)))
    (qsyl (qandMono (q10_11_21 fun θ => qsyl (q10_1 (fun θ =>
      let α := Arg.app (.cls k) θ
      iff (α ∈ₖ κ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α)) θ) (QL.t3_26 _ _)) (QL.t2_08 _)) (qiffMpr e))
end First

/-! ## ✱83·3 to ✱83·44 -/
section Units
variable (κ lam : Sym V (.cls (.cls k))) (α : Sym V (.cls k))
/-- ✱83·3 `⊢ :. κ ∩ λ = Λ . ⊃ : M ∈ ∈_Δ'(κ ∪ λ) . ≡ . (∃R, S) . R ∈ ∈_Δ'κ . S ∈ ∈_Δ'λ . M = R ⊍ S` [✱80·66] The hint.
    κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star83_3_without_given_κ`, `not_qthm_star83_3_without_given_lambda`). -/
theorem q83_3 [Reducibility S] (M : Sym V (.rel k (.cls k)))
    {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
    (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T =>
      QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T)))) :=
  q80_66 ϵₖ M hκ hlam
/-- ✱83·31 `⊢ :. κ ∩ λ = Λ . ⊃ : R ∈ ∈_Δ'κ . S ∈ ∈_Δ'λ . ≡ . (∃M) . M ∈ ∈_Δ'(κ ∪ λ) . R = M ↾ κ . S = M ↾ λ` [✱80·67]
    The hint. κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star83_31_without_given_κ`, `not_qthm_star83_31_without_given_lambda`). -/
theorem q83_31 [Reducibility S] (R T : Sym V (.rel k (.cls k)))
    {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
    (iff (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M =>
      QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) :=
  q80_67 ϵₖ R T hκ hlam
/-- ✱83·4 `⊢ . ∈_Δ'ι'α = ↓α''α` [✱80·45 . ✱62·2] The hint. α has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star83_4_without_given`). -/
theorem q83_4 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => μ =ₖ (↓ₖ α) ʻʻₖ α) :=
  QThm.mp (q80_45 qgivenMembership hα) (qdescMono _ fun _ =>
    qiffMp (KIs.at (q62_2 hα) ((qmapImg (↓ₖ α)).ext (Kind.ext_eqR (Arg.isKind _) _))))
/-- ✱83·41 `⊢ . ∈_Δ'ι'α sm α` [✱83·4 . ✱73·611] "This proposition shows that a cardinal product of one factor is equal
    to that one factor" (p. 533). The hint. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star83_41_without_given`). -/
theorem q83_41 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => symHolds μ 𝐬𝐦ₖ α) :=
  QThm.mp (QThm.mp (q73_611 hα hα) (QL.t3_26 _ _)) (qiffMpr (KIs.at (q83_4 hα) (qextHoldsL 𝐬𝐦ₖ α)))
/-- ῐ ↾ κ selects from 1 ∩ κ under H, for any κ. -/
theorem qselsIotaPart [Reducibility S] {H : QF V} :
    QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ (𝟏ₖ ∩ₖ κ)) fun μ => ιₖ̆ₖ ↾ₖ κ ∈ₖ μ)) :=
  qselsPart (qselsMake (qput qgivenMembership) (qoneL (qput q72_181)) (qput q62_5) (qput qcdomIotaInv)) κ
/-- If H implies R ∈ ∈_Δ'κ, λ ⊂ κ and λ ⊂ 1, then R ↾ λ = ῐ ↾ λ under H. -/
theorem qselsOnUnits [Reducibility S] {H : QF V} {R : Sym V (.rel k (.cls k))} {κ lam : Sym V (.cls (.cls k))}
    (h : QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)))
    (s : QThm S (imp H (lam ⊂ₖ κ))) (u : QThm S (imp H (lam ⊂ₖ 𝟏ₖ))) :
    QThm S (imp H (R ↾ₖ lam =ₖ ιₖ̆ₖ ↾ₖ lam)) :=
  have e := qsyl u (q62_55 lam)
  qsymEqRH (qgivenLimCdom _ _) (qgivenLimCdom _ _) fun φ θ => qiffIn
    (qrEqTake (qweak e) (qlimIn (qrSubTake (qweak (qselsSub h)) (qlimL (QL.t3_27 _ _))) (qlimR (QL.t3_27 _ _))))
    (have a := QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (ιₖ̆ₖ ↾ₖ lam) (Arg.app (.cls k) θ))
     have b := qlimR a
     qcdomOut (qeqTakeR (qweak (qselsCdom h)) (qsubTake (qweak s) b)) fun _ =>
       have c := qrEqTake (qweak (qweak e)) (qlimIn (qrSubTake (qweak (qweak (qselsSub h))) (QL.t3_27 _ _)) (qweak b))
       qlimIn (qextPut (G := fun x => symHolds x R (Arg.app (.cls k) θ)) (qextHoldsL R _)
         (qoneOut (qoneL (qput q72_181)) (qweak (qlimL a)) (qlimL c))
         (QL.t3_27 _ _)) (qweak b))
/-- If a predicative function gives κ and κ ⊂ 1, the class of selections from κ is the unit class of ῐ ↾ κ. -/
theorem qselsUnits [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (symSelectionCls ϵₖ κ =ₖ symUnit (ιₖ̆ₖ ↾ₖ κ))) :=
  have m := qselsMove (qselsIotaPart κ) (qeqTransUnder (qput (qsym22_51 _ _))
    (qmpIff (QL.t2_08 _) (qsym22_621 𝟏ₖ (qput hκ))))
  qsymEqH ((qkfunSels _).1 _) (qkfunUnit.1 _) fun ρ => qimpIffTransR (qiffIn
    (have r := qselsOfCls (qput qgivenMembership) (QL.t3_27 (S := S) (κ ⊂ₖ 𝟏ₖ)
       (Arg.app (.rel k (.cls k)) ρ ∈ₖ symSelectionCls ϵₖ κ))
     qeqTransUnder (qsyl r (q80_29 _ _ _)) (qselsOnUnits r (qput (qsym22_42 κ)) (QL.t3_26 _ _)))
    (qextPut (G := fun R => R ∈ₖ symSelectionCls ϵₖ κ) (qextMem _) (QL.t3_27 _ _) (qweak (qselsToCls m))))
      (qiffSymm (qmemUnit _ _))
/-- ✱83·42 `⊢ . ∈_Δ'ι''α = ι'(α ↿ ῐ) = ι'(ῐ ↾ ι''α)`. "This proposition shows that a cardinal product whose factors
    are all 1 is 1" (p. 534). By the lemma of ✱83·43 for κ ⊂ 1 (`qselsUnits`), with ✱52·3 and ✱62·56, and not by
    ✱82·21. -/
theorem q83_42 [Reducibility S] : QThm S (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ (ιₖ ʻʻₖ α)) fun μ => symDesc (ιₖ ʻₖ (α ↿ₖ ιₖ̆ₖ)) fun ν => μ =ₖ ν)
    (symDesc (ιₖ ʻₖ (α ↿ₖ ιₖ̆ₖ)) fun μ => symDesc (ιₖ ʻₖ (ιₖ̆ₖ ↾ₖ (ιₖ ʻʻₖ α))) fun ν => μ =ₖ ν)) :=
  have g := qsymGivenImg (S := S) ιₖ α
  have e := QThm.mp (q62_56 (S := S) α) (QL.t3_27 _ _)
  have d := QThm.mp e (qkfunUnit.2 _ _)
  have a := qrelIota.is (S := S) (qgivenLimDom α ιₖ̆ₖ)
  qandI (((qrelSels qgivenMembership).is g).eq a .id .id (qsymEqTrans (QThm.mp (q52_3 α) (qselsUnits g)) d))
    (a.eq (qrelIota.is (qgivenLimCdom _ _)) .id .id (qsymEqSymm d))
/-- ✱83·43 `⊢ : κ ⊂ 1 . ⊃ . ∈_Δ'κ = ι'(ῐ ↾ κ) = ι'(∈ ↾ κ)`. ῐ ↾ κ is a selection from κ, and each selection is ῐ ↾ κ
    (`qselsUnits`). PM has it from ✱83·42 by ✱52·31. κ has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star83_43_without_given`). -/
theorem q83_43 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (imp (κ ⊂ₖ 𝟏ₖ) (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ιₖ ʻₖ (ιₖ̆ₖ ↾ₖ κ)) fun ν => μ =ₖ ν)
    (symDesc (ιₖ ʻₖ (ιₖ̆ₖ ↾ₖ κ)) fun μ => symDesc (ιₖ ʻₖ (ϵₖ ↾ₖ κ)) fun ν => μ =ₖ ν))) :=
  have i := qrelIota.is (S := S) (qgivenLimCdom ιₖ̆ₖ κ)
  have a := (qrelSels (S := S) qgivenMembership).is hκ
  qcomp (qsyl (qselsUnits hκ) (qiffMpr (a.at2 i (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => Kind.ext_eqR (Arg.isKind _) _)))
    (qsyl (qsyl (qturnUnder (q62_55 κ)) (qkfunUnit.2 _ _)) (qiffMpr
      (i.at2 (qrelIota.is (qgivenLimCdom ϵₖ κ)) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
        fun _ => Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱83·44 `⊢ : κ ⊂ 1 . ⊃ . ∈_Δ'κ ∈ 1` [✱83·43 . ✱52·22] The hint, by the lemma of ✱83·43. κ has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star83_44_without_given`). -/
theorem q83_44 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ ∈ₖ 𝟏ₖ)) :=
  qsyl (qextPut (G := fun μ => μ ∈ₖ 𝟏ₖ) (qextMem _) (qselsUnits hκ)
    (qput (qunitOne (qgivenLimCdom ιₖ̆ₖ κ)))) (qiffMpr (((qrelSels qgivenMembership).is hκ).at (qextMem 𝟏ₖ)))
end Units

/-! ## ✱83·5 to ✱83·58 -/
section Changes
variable (R T : Sym V (.rel k (.cls k))) (κ lam : Sym V (.cls (.cls k))) (α : Sym V (.cls k)) (x : Sym V k)
/-- ✱83·5 `⊢ : R ∈ ∈_Δ'κ . α ∼∈ κ . x ∈ α . ⊃ . R ⊍ x ↓ α ∈ ∈_Δ'(κ ∪ ι'α)`. PM's Dem. -/
theorem q83_5 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∼∈ₖ κ)) (x ∈ₖ α))
    (symCouple x α fun Q => symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ ∪ₖ β) (ιₖ ʻₖ α)) fun μ => R ⊍ₖ Q ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∼∈ₖ κ)) (x ∈ₖ α)
  have a := qsyl (QL.t3_27 (S := S) (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∼∈ₖ κ)) (x ∈ₖ α))
    (qiffMpr (q62_1 x α))
  have g := qsyl a (qholdsRight _ _ _)
  have d := qmeetTurn (qmpIff (qsyl h (QL.t3_27 _ _)) (qunitNull g κ))
  have m := qsyl (qcomp (qcomp d (qsyl h (QL.t3_26 _ _))) (qselsPair a)) (q80_65 ϵₖ R _ κ _)
  qmprIff (qselsViaIn ⟨fun _ => qgivenUnion _ _, qmapUnionR κ⟩ g m)
    (qcoupleUnder (qsyl a (qholdsLeft _ _ _)) g ((qmapRUnionR R).ext (qextMemDesc _)))
/-- ✱83·51 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . ⊃ . R ∸ (R'α) ↓ α ∈ ∈_Δ'(κ − ι'α)` [✱80·78] The hint. -/
theorem q83_51 [Reducibility S] : QThm S (imp
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ))
    (symDesc (R ʻₖ α) fun z => symCouple z α fun Q =>
      symDesc (symFnVia ϵₖ𝚫ₖ (fun β => κ −ₖ β) (ιₖ ʻₖ α)) fun μ => R ∩̇ₖ ∸ₖQ ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)
  qimpMpH (qsyl (qcomp (qselsOne h) (qmprIff (QL.t3_27 _ _) (qselsArg h α))) (qoneHas R α))
    (qdescMonoH _ fun φ => qded (qsyl (qcomp (qweak h) (QL.t3_27 _ _)) (q80_78 ϵₖ R κ (Arg.app k φ) α)))
/-- ✱83·52 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . x ∈ α . ⊃ . {R ∸ (R'α) ↓ α} ⊍ x ↓ α ∈ ∈_Δ'κ` [✱80·41] It is ✱83·24. The hint. -/
theorem q83_52 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)) (x ∈ₖ α))
    (symDesc (R ʻₖ α) fun z => symCouple z α fun Q => symCouple x α fun M => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ =>
      (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) :=
  q83_24 R κ α x
/-- ✱83·54 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . R ∈ ∈_Δ'κ . ⊃ . R ⊍ ῐ ↾ λ ∈ ∈_Δ'(κ ∪ λ)`. From ✱80·65, with ῐ ↾ λ ∈ ∈_Δ'(1 ∩ λ)
    for line (2), so that nothing is asked of λ (`qselsIotaPart`). The factor κ ∩ λ = Λ is not needed
    (`check_star83_54_without_factor`). -/
theorem q83_54 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam) ∈ₖ μ)) :=
  let A := QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  have a := QL.t3_26 (S := S) A (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  have d := qapartSub (qsyl a (QL.t3_26 _ _)) (qput (qsym22_42 κ))
    (q10_11_21 fun θ => qded (qmeetR (QL.t3_27 _ (Arg.app (.cls k) θ ∈ₖ 𝟏ₖ ∩ₖ lam))))
  qselsMove (qsyl (qcomp (qcomp d (QL.t3_27 _ _)) (qselsIotaPart lam)) (q80_65 ϵₖ R _ κ _))
    (qsymEqH (qgivenUnion _ _) (qgivenUnion _ _) fun _ => qiffIn
      (qjoinOut (QL.t3_27 _ _) (qjoinL (QL.t3_27 _ _)) (qjoinR (qmeetR (QL.t3_27 _ _))))
      (qjoinOut (QL.t3_27 _ _) (qjoinL (QL.t3_27 _ _)) (qjoinR (qmeetIn
        (qsubTake (qweak (qweak (qsyl a (QL.t3_27 _ _)))) (QL.t3_27 _ _)) (QL.t3_27 _ _)))))
/-- ✱83·55 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . S ∈ ∈_Δ'(κ ∪ λ) . ⊃ . S ∸ ῐ ↾ λ ∈ ∈_Δ'κ`. S ∸ ῐ ↾ λ is S ↾ κ, since κ ∩ λ = Λ and
    ∈ ↾ λ = ῐ ↾ λ, and that is a selection by the lemma of ✱80·6 (`qselsLess`). PM takes S apart by ✱80·66. κ has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star83_55_without_given`). -/
theorem q83_55 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => T ∈ₖ μ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => T ∩̇ₖ ∸ₖ(ιₖ̆ₖ ↾ₖ lam) ∈ₖ μ)) :=
  let A := QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  have m := QL.t3_27 (S := S) A (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => T ∈ₖ μ)
  have d := qsyl (QL.t3_26 (S := S) A (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => T ∈ₖ μ)) (QL.t3_26 _ _)
  have e := qeqTransUnder (qlimOther (qselsCdom m) d) (qlimLess lam (qselsSub m))
  qextGet (qextMemDesc _) (qeqTransUnder e (qsyl (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (q62_55 lam))
    (qmapRDiffR T _ _))) (qselsLess m (qput hκ) (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _))))
/-- ✱83·56 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . ⊃ . ∈_Δ'(κ ∪ λ) = M̂{(∃R) . R ∈ ∈_Δ'κ . M = R ⊍ ῐ ↾ λ}`. From left to right with M
    ↾ κ for R, M ↾ λ being ῐ ↾ λ (`qselsOnUnits`); from right to left ✱83·54. PM goes by ✱80·66. The factor κ ∩ λ = Λ
    is not needed (`check_star83_56_without_factor`). κ has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star83_56_without_given`). -/
theorem q83_56 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => μ =ₖ fun M => symEx fun R =>
      QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (M =ₖ R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam)))) :=
  let H := QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  have s := (qrelSels (S := S) qgivenMembership).is (qgivenUnion κ lam)
  qsyl (qsymEqMemH (qselsExt ϵₖ (κ ∪ₖ lam)) fun φ =>
    let M := Arg.app (V := V) (.rel k (.cls k)) φ
    qiffIn
      (have m := qselsOfCls (qput qgivenMembership) (QL.t3_27 (S := S) H (M ∈ₖ symSelectionCls ϵₖ (κ ∪ₖ lam)))
       have a := qselsLess m (qput hκ) (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _)))
       have b := qselsOnUnits m (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_27 _ _))) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
       qexIn (G := fun R => QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (M =ₖ R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam)))
         (Kind.ext_and (qextMemDesc _) ((qmapRUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _)))
         (qput (qgivenLimCdom M κ)) (qcomp a (qeqTransUnder (qselsSplit m) (qsyl b (qmapRUnionR _ _ _)))))
      (qexOut (QL.t3_27 _ _) fun ρ =>
        qselsToCls (qextPut (qextMemDesc _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (qcomp (qweak (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
            (q83_54 (Arg.app _ ρ) κ lam))))) (qiffMpr (s.at (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱83·57 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . ⊃ . ∈_Δ'(κ ∪ λ) sm ∈_Δ'κ`. PM's Dem., R being had again from R ⊍ ῐ ↾ λ as its part
    limited to κ (`qselsBack`) and not by ∸. The factor κ ∩ λ = Λ is not needed (`check_star83_57_without_factor`). κ
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star83_57_without_given`). -/
theorem q83_57 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  let H := QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  let N := ιₖ̆ₖ ↾ₖ lam
  let B := symSelectionCls ϵₖ κ
  have f : KFun S (fun R => R ⊍ₖ N) := ⟨fun R => qgivenRUnion R N, qmapRUnionL N⟩
  have a := (qrelSels (S := S) qgivenMembership).is (qgivenUnion κ lam)
  have b := (qrelSels (S := S) qgivenMembership).is hκ
  have m := qsyl (q83_56 lam hκ) (qiffMp (a.at (Kind.ext_eqL (Arg.isKind _) _)))
  have c := qsameCorr (H := H) f.toRel b.given fun φ θ => qded (
    have t := QL.t3_27 (S := S) H (QF.and (Arg.app _ φ ∈ₖ B) (Arg.app _ θ ∈ₖ B))
    have d := qapartSub (qsyl (QL.t3_26 H (QF.and (Arg.app _ φ ∈ₖ B) (Arg.app _ θ ∈ₖ B))) (QL.t3_26 _ _))
      (qput (qsym22_42 κ)) (q10_11_21 fun ρ => qded (qmeetR (QL.t3_27 _ (Arg.app (.cls k) ρ ∈ₖ 𝟏ₖ ∩ₖ lam))))
    have r := qselsBack (qselsOfCls (qput qgivenMembership) (qsyl t (QL.t3_26 _ _))) (qselsIotaPart lam) d
    have s := qselsBack (qselsOfCls (qput qgivenMembership) (qsyl t (QL.t3_27 _ _))) (qselsIotaPart lam) d
    qiffUnder (qded (qeqTransUnder (qweak r) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapLimL κ _ _))
      (qweak (qturnUnder s))))) (qput (qmapRUnionL N _ _)))
  qsyl (qextPut (G := fun μ => symHolds μ 𝐬𝐦ₖ B) (qextHoldsL _ _) (qeqTransUnder m (qturnUnder
    (qsymEqMemH (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextHoldsL _ _)) fun χ =>
      qput (qiffTrans (f.toRel.mem (Arg.app _ χ) B) (q10_11_281 fun _ =>
        qandCongrL _ (qiffSymm (b.at (qextMemCls _)))))))) (qsimOf c))
    (qiffMpr (a.at2 b (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
/-- ✱83·58 `⊢ . ∈_Δ'κ sm ∈_Δ'(κ − 1)`. "This proposition shows that in a product any number of factors each equal to 1
    may be omitted without altering the value of the product" (p. 536). PM's Dem. κ has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star83_58_without_given`). -/
theorem q83_58 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (κ −ₖ 𝟏ₖ)) fun ν => symHolds μ 𝐬𝐦ₖ ν) :=
  let β := κ −ₖ 𝟏ₖ
  let γ := κ ∩ₖ 𝟏ₖ
  have s := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership
  have g := qgivenInter (S := S) κ (−ₖ𝟏ₖ)
  have d := QThm.mp hκ (qmeetTurn (qsplitApart κ 𝟏ₖ))
  have u : QThm S (γ ⊂ₖ 𝟏ₖ) := q10_11 fun _ => qmeetR (QL.t2_08 _)
  have e := qsymEqTrans (qsym22_57 β γ) (QThm.mp hκ (qsym24_41 (QL.t2_08 _) 𝟏ₖ))
  have t := QThm.mp (qandI d u) (q83_57 γ g)
  have a := QThm.mp t (qiffMp ((s.is (qgivenUnion β γ)).at2 (s.is g)
    (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
  QThm.mp (QThm.mp a (qiffMp (QThm.mp (QThm.mp e (s.1.2 _ _)) (qextHoldsL 𝐬𝐦ₖ _ _ _))))
    (qiffMpr ((s.is hκ).at2 (s.is g) (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
end Changes

/-! ## ✱83·6 to ✱83·74 -/
section Domains
variable (R : Sym V (.rel k (.cls k))) (κ lam : Sym V (.cls (.cls k))) (α μ : Sym V (.cls k))
/-- ✱83·6 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . ⊃ . ∃!α ∩ D'R`. At an x that has R to α: x ∈ α and x ∈ D'R. PM takes R'α. -/
theorem q83_6 [Reducibility S] :
    QThm S (imp (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)) (symDesc (𝐃ₖ ʻₖ R) fun γ => ∃!ₖ α ∩ₖ γ)) :=
  have h := QL.t3_26 (S := S) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)
  qdomPut (qsyl (qselsOne h) (qmemGiven R _)) (qextNonemptyInter α)
    (qcdomOut (qeqTakeR (qselsCdom h) (QL.t3_27 _ _)) fun _ =>
      qsyl (qmeetIn (qsyl (qrSubTake (qweak (qselsSub h)) (QL.t3_27 _ _)) (qiffMp (q62_1 _ _)))
        (qdomHas (QL.t3_27 _ _))) (qexOfMem _ _))
/-- ✱83·61 `⊢ : R ∈ ∈_Δ'κ . α ∈ κ . α ∩ s'(κ − ι'α) = Λ . ⊃ . α ∩ D'R = ι'R'α`. At each x: if xRβ and x ∈ α, then β =
    α, or x would be in α ∩ s'(κ − ι'α). PM transforms x ∈ α ∩ D'R by ✱83·23. -/
theorem q83_61 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ))
      (symDesc (ιₖ ʻₖ α) fun β => α ∩ₖ sʻ(κ −ₖ β) =ₖ Λₖ))
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (symFnVia ιₖ (fun x => x) (R ʻₖ α)) fun β => α ∩ₖ γ =ₖ β)) :=
  let A := QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (α ∈ₖ κ)
  let B := symDesc (ιₖ ʻₖ α) fun β => α ∩ₖ sʻ(κ −ₖ β) =ₖ Λₖ
  have a := QL.t3_26 (S := S) A B
  have h := qsyl a (QL.t3_26 _ _)
  have m := qsyl a (QL.t3_27 _ _)
  have d := qmpIff (QL.t3_27 A B) (qiotaUnder (qsyl m (qmemGiven α κ))
    (G := fun β => α ∩ₖ sʻ(κ −ₖ β) =ₖ Λₖ) fun β γ =>
      qsyl (qsyl (qmapDiffR κ β γ) (qsumCongr _ _)) (qextInterEq α Λₖ _ _))
  qmprIff (qclsEqUnder (qput (qgivenInter _ _)) (qput ((qkfunReferents R).1 α)) fun φ =>
    let x := Arg.app (V := V) k φ
    have t := QL.t3_27 (S := S) (QF.and A B) (x ∈ₖ α ∩ₖ symDomCls R)
    qiffIn (qdomOut (qmeetR t) fun θ =>
      let β := Arg.app (V := V) (.cls k) θ
      have r := QL.t3_27 (S := S) (QF.and (QF.and A B) (x ∈ₖ α ∩ₖ symDomCls R)) (symHolds x R β)
      have v := qrSubTake (qweak (qweak (qselsLim h))) r
      qcases (β ∈ₖ symUnit α)
        (qsyl (qextGet (G := fun γ => symHolds x R γ) (qextHoldsR R x)
          (qsyl (QL.t3_27 _ _) (qiffMp (qmemUnit β α))) (qweak r)) (qiffMpr (qmemReferents _ _ _)))
        (qapart (qweak (qweak (qweak d))) (qweak (qweak (qmeetL t)))
          (qsyl (qcomp (qlessIn (qweak (qlimR v)) (QL.t3_27 _ _))
            (qweak (qsyl (qlimL v) (qiffMp (q62_1 x β))))) (q40_141 _ _ _))))
      (have r := qsyl (QL.t3_27 (QF.and A B) _) (qiffMp (qmemReferents R x α))
       qmeetIn (qsyl (qrSubTake (qweak (qselsSub h)) r) (qiffMp (q62_1 x α))) (qdomHas r)))
    (qdescPut2 (E := fun γ β => α ∩ₖ γ =ₖ β) (qrelDom.atUnder (qsyl (qselsOne h) (qmemGiven R _)))
      (qvalueUnder R (qselsValueIs h m)) (qextInterEq α) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱83·62 `⊢ : μ ∈ D''∈_Δ'κ . ⊃ . μ ⊂ s'κ` [✱83·21 . ✱37·63] The hint, at each selection. -/
theorem q83_62 [Reducibility S] : QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (μ ⊂ₖ sʻκ)) :=
  qdomsOut (QL.t2_08 _) fun ρ =>
    let M := Arg.app (V := V) (.rel k (.cls k)) ρ
    qextPut (G := fun γ => γ ⊂ₖ sʻκ) (qextSubL _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (q83_21 M κ) (qrelDom.imp M (qextSubL _))))
/-- ✱83·63 `⊢ : s'κ ∩ s'λ = Λ . μ ∈ D''∈_Δ'(κ ∪ λ) . ⊃ . μ ∩ s'κ ∈ D''∈_Δ'κ . μ ∩ s'λ ∈ D''∈_Δ'λ`. PM's Dem. κ and λ
    (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star83_63_without_given_κ`, `not_qthm_star83_63_without_given_lambda`). -/
theorem q83_63 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∩ₖ sʻκ ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => μ ∩ₖ sʻlam ∈ₖ 𝐃ₖ ʻʻₖ ν))) :=
  let H := QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
  qdomsOut (QL.t3_27 _ _) fun φ =>
    let M := Arg.app (V := V) (.rel k (.cls k)) φ
    have f := QL.t3_27 (S := S) H (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => M ∈ₖ ν) (μ =ₖ symDomCls M))
    have m := qsyl f (QL.t3_26 _ _)
    have h := qsyl m (q80_62 ϵₖ M hκ hlam)
    have a := qsyl h (QL.t3_26 _ _)
    have b := qsyl h (QL.t3_27 _ _)
    have u := qsyl (qsyl a (q83_21 _ _)) (qrelDom.imp _ (qextSubL _))
    have v := qsyl (qsyl b (q83_21 _ _)) (qrelDom.imp _ (qextSubL _))
    have e := qeqTransUnder (qsyl f (QL.t3_27 _ _))
      (qeqTransUnder (qsyl (qselsSplit m) (qkfunDom.2 _ _)) (qput (qsym33_26 _ _)))
    have d := qweak (QL.t3_26 (S := S) (sʻκ ∩ₖ sʻlam =ₖ Λₖ) _)
    qcomp (qdomsIn a (qmeetPart (qput (qkfunDom.1 _)) e u v d))
      (qdomsIn b (qmeetPart (qput (qkfunDom.1 _)) (qeqTransUnder e (qput (qsym22_57 _ _))) v u (qmeetTurn d)))
/-- Under H, μ ∈ D''P_Δ'(κ ∪ λ) if H gives κ ∩ λ = Λ, ρ ∈ D''P_Δ'κ, σ ∈ D''P_Δ'λ and μ = ρ ∪ σ. -/
theorem qdomsUnionIn [Reducibility S] {l : Arg} {H : QF V} {P : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    {μ ρ σ : Sym V (.cls k)} (d : QThm S (imp H (κ ∩ₖ lam =ₖ Λₖ)))
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν)))
    (b : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν)))
    (e : QThm S (imp H (μ =ₖ ρ ∪ₖ σ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)) :=
  qdomsOut a fun φ => qdomsOut (qweak b) fun ψ =>
    let R := Arg.app (V := V) (.rel k l) φ
    let T := Arg.app (V := V) (.rel k l) ψ
    let A := QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (ρ =ₖ symDomCls R)
    have r := qweak (QL.t3_27 (S := S) H A)
    have t := QL.t3_27 (S := S) (QF.and H A) (QF.and (symDesc (P𝚫ₖ ʻₖ lam) fun ν => T ∈ₖ ν) (σ =ₖ symDomCls T))
    qdomsIn (qsyl (qcomp (qcomp (qweak (qweak d)) (qsyl r (QL.t3_26 _ _))) (qsyl t (QL.t3_26 _ _)))
      (q80_65 P R T κ lam)) (qeqTransUnder (qweak (qweak e)) (qeqTransUnder
        (qsyl (qsyl r (QL.t3_27 _ _)) (qmapUnionL σ _ _)) (qeqTransUnder
          (qsyl (qsyl t (QL.t3_27 _ _)) (qmapUnionR _ _ _)) (qturnUnder (qput (qsym33_26 R T))))))
/-- ✱83·64 `⊢ :. κ ∩ λ = Λ . ⊃ : μ ∈ D''∈_Δ'(κ ∪ λ) . ≡ . (∃ρ, σ) . ρ ∈ D''∈_Δ'κ . σ ∈ D''∈_Δ'λ . μ = ρ ∪ σ`. "Observe
    that the hypothesis required here is κ ∩ λ = Λ, not s'κ ∩ s'λ = Λ as in ✱83·63" (p. 537). The two halves apart: ρ
    and σ are D'(M ↾ κ) and D'(M ↾ λ), and back by ✱80·65 (`qdomsUnionIn`). PM has a chain of equivalences from
    ✱80·66. κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star83_64_without_given_κ`, `not_qthm_star83_64_without_given_lambda`). -/
theorem q83_64 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
    (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symEx fun ρ => symEx fun σ =>
      QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν))
        (μ =ₖ ρ ∪ₖ σ)))) :=
  let D := fun (γ : Sym V (.cls (.cls k))) (ρ : Sym V (.cls k)) =>
    symDesc (ϵₖ𝚫ₖ ʻₖ γ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν
  let G := fun ρ σ => QF.and (QF.and (D κ ρ) (D lam σ)) (μ =ₖ ρ ∪ₖ σ)
  let H := κ ∩ₖ lam =ₖ Λₖ
  qiffIn (qdomsOut (QL.t3_27 _ _) fun φ =>
    let M := Arg.app (V := V) (.rel k (.cls k)) φ
    have f := QL.t3_27 (S := S) (QF.and H (D (κ ∪ₖ lam) μ))
      (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => M ∈ₖ ν) (μ =ₖ symDomCls M))
    have m := qsyl f (QL.t3_26 _ _)
    have h := qsyl m (q80_62 ϵₖ M hκ hlam)
    have e := qeqTransUnder (qsyl f (QL.t3_27 _ _))
      (qeqTransUnder (qsyl (qselsSplit m) (qkfunDom.2 _ _)) (qput (qsym33_26 _ _)))
    qexIn (G := fun ρ => symEx (G ρ)) (Kind.ext_ex fun _ =>
        Kind.ext_and (Kind.ext_and (qextDoms _) (Kind.ext_const _)) (qextEqUnionL μ _))
      (qput (qkfunDom.1 (M ↾ₖ κ))) (qexIn (G := G (symDomCls (M ↾ₖ κ)))
        (Kind.ext_and (Kind.ext_and (Kind.ext_const _) (qextDoms _)) (qextEqUnionR μ _))
        (qput (qkfunDom.1 (M ↾ₖ lam))) (qcomp (qcomp
          (qdomsIn (qsyl h (QL.t3_26 _ _)) (qeqSelf (qput (qkfunDom.1 _))))
          (qdomsIn (qsyl h (QL.t3_27 _ _)) (qeqSelf (qput (qkfunDom.1 _))))) e)))
    (qexOut (QL.t3_27 _ _) fun φ => qexOut (QL.t3_27 _ _) fun ψ =>
      have f := QL.t3_27 (S := S) (QF.and (QF.and H _) _) (G (Arg.app (.cls k) φ) (Arg.app (.cls k) ψ))
      have g := qsyl f (QL.t3_26 _ _)
      qdomsUnionIn (qweak (qweak (QL.t3_26 _ _))) (qsyl g (QL.t3_26 _ _)) (qsyl g (QL.t3_27 _ _))
        (qsyl f (QL.t3_27 _ _)))
/-- ✱83·641 `⊢ :. s'κ ∩ s'λ = Λ . ⊃ : μ ∈ D''∈_Δ'(κ ∪ λ) . ≡ . (∃ρ, σ) . ρ ∈ D''∈_Δ'κ . σ ∈ D''∈_Δ'λ . μ = ρ ∪ σ`.
    Each member of the equivalence asserts ∃!∈_Δ'κ, which with s'κ ∩ s'λ = Λ gives κ ∩ λ = Λ, and so ✱83·64. PM takes
    the cases κ ∩ λ = Λ and κ ∩ λ = ι'Λ of ✱53·25. κ and λ (`lam` in Lean) have the premise that some φ! gives each,
    which PM does not print (`not_qthm_star83_641_without_given_κ`, `not_qthm_star83_641_without_given_lambda`). -/
theorem q83_641 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp (sʻκ ∩ₖ sʻlam =ₖ Λₖ)
    (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symEx fun ρ => symEx fun σ =>
      QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν))
        (μ =ₖ ρ ∪ₖ σ)))) :=
  let A := symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ∃!ₖ ν
  let B := sʻκ ∩ₖ sʻlam =ₖ Λₖ
  have d : QThm S (imp (QF.and A B) (κ ∩ₖ lam =ₖ Λₖ)) :=
    qdescHasOut (QL.t3_26 _ _) fun φ =>
      let R := Arg.app (V := V) (.rel k (.cls k)) φ
      have h := QL.t3_27 (S := S) (QF.and A B) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
      qapartUnder fun _ => qcdomOut (qeqTakeR (qweak (qselsCdom h)) (QL.t3_27 _ _)) fun _ =>
        have m := qsyl (qrSubTake (qweak (qweak (qselsSub h))) (QL.t3_27 _ _)) (qiffMp (q62_1 _ _))
        qabsurd (qapart (qweak (qweak (qweak (qweak (QL.t3_27 _ _)))))
          (qsyl (qcomp (qweak (qweak (QL.t3_27 _ _))) (qweak m)) (q40_141 _ _ _))
          (qsyl (qcomp (QL.t3_27 _ _) (qweak m)) (q40_141 _ _ _)))
  qiffOfBothH (r := A)
    (qdomsOut (QL.t2_08 _) fun _ => qdescHas (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (q80_62 ϵₖ _ hκ hlam) (QL.t3_26 _ _))))
    (qexOut (QL.t2_08 _) fun _ => qexOut (QL.t3_27 _ _) fun _ =>
      qdomsOut (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) fun _ =>
        qdescHas (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
    (qded (qsyl d (q83_64 μ hκ hlam)))
/-- ✱83·65 `⊢ : s'κ ∩ s'λ = Λ . μ ∈ D''∈_Δ'(κ ∪ λ) . ⊃ . μ − s'κ ∈ D''∈_Δ'λ . μ − s'λ ∈ D''∈_Δ'κ`. PM's Dem. κ and λ
    (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star83_65_without_given_κ`, `not_qthm_star83_65_without_given_lambda`). -/
theorem q83_65 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => μ −ₖ sʻκ ∈ₖ 𝐃ₖ ʻʻₖ ν)
      (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ −ₖ sʻlam ∈ₖ 𝐃ₖ ʻʻₖ ν))) :=
  have d := QL.t3_26 (S := S) (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
  have s := qextPut (G := fun γ => μ ⊂ₖ γ) (qextSubR μ) (qput (q40_171 κ lam))
    (qsyl (QL.t3_27 (sʻκ ∩ₖ sʻlam =ₖ Λₖ) _) (q83_62 _ μ))
  have t := qextGet (G := fun γ => μ ⊂ₖ γ) (qextSubR μ) (qput (qsym22_57 _ _)) s
  have h := q83_63 μ hκ hlam
  qcomp (qextPut (qextDoms _) (qdiffOther s d) (qsyl h (QL.t3_27 _ _)))
    (qextPut (qextDoms _) (qdiffOther t (qmeetTurn d)) (qsyl h (QL.t3_26 _ _)))
/-- ✱83·66 `⊢ : ∃!∈_Δ'κ . ⊃ . s'D''∈_Δ'κ = s'κ`. "The hypothesis here cannot be dispensed with unless we assume the
    multiplicative axiom" (p. 532); nothing is proved here about that. PM's Dem. -/
theorem q83_66 [Reducibility S] :
    QThm S (imp (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => sʻ(𝐃ₖ ʻʻₖ μ) =ₖ sʻκ)) :=
  qsyl (q83_25 κ) (qdescMono _ fun φ =>
    qeqTransUnder (qturnUnder (qput (qdomRSum (Arg.app (.cls (.rel k (.cls k))) φ))))
      (qeqTransUnder (qkfunDom.2 _ _) (qput (qdomSelect κ))))
/-- ✱83·7 `⊢ . D''∈_Δ'ι'α = ι''α` [✱83·4 . ✱55·261] The hint. α has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star83_7_without_given`). -/
theorem q83_7 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ ιₖ ʻʻₖ α) :=
  QThm.mp (q83_4 hα) (qdescMono _ fun _ => qeqTransUnder (qmapImg 𝐃ₖ _ _) (qput (q55_261 hα α)))
/-- If a predicative function gives κ and κ ⊂ 1, the class D''∈_Δ'κ is the unit class of s'κ. -/
theorem qdomsUnits [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (𝐃ₖ ʻʻₖ symSelectionCls ϵₖ κ =ₖ symUnit (sʻκ))) :=
  let H := κ ⊂ₖ 𝟏ₖ
  let N := ϵₖ ↾ₖ κ
  have h := qsyl (q10_11_21 (S := S) fun θ => qded (qsyl (qsubTake (QL.t3_26 H _)
    (QL.t3_27 _ (Arg.app (.cls k) θ ∈ₖ κ))) (qiffMpr (QThm.mp (q62_52 _) (QL.t3_26 _ _)))))
      (qiffMp (q71_571 qgivenMembership κ))
  have o := qsyl h (QL.t3_26 _ _)
  have n := qselsMake (qput qgivenMembership) o (qput (qsym35_441 ϵₖ κ))
    (qlimCdom (qput hκ) (qsyl (qsyl h (QL.t3_27 _ _)) (qrelCdom.imp ϵₖ (qextSubR κ))))
  have s := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is hκ
  qsymEqH (qsymGivenImg _ _) (qkfunUnit.1 _) fun φ =>
    let μ := Arg.app (V := V) (.cls k) φ
    let A := symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν
    qimpIffTransL (qiffSymm (s.at ((qmapImg 𝐃ₖ).ext (qextMemCls μ)))) (qimpIffTransR (qiffIn
      (qdomsOut (QL.t3_27 _ _) fun ψ =>
        let R := Arg.app (V := V) (.rel k (.cls k)) ψ
        let B := QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (μ =ₖ symDomCls R)
        have f := QL.t3_27 (S := S) (QF.and H A) B
        have r := qsyl f (QL.t3_26 _ _)
        have e := qrelEqUnder (qsyl (qselsOne r) (qmemGiven R _)) (qput (qgivenLimCdom ϵₖ κ)) fun χ θ =>
          let x := Arg.app (V := V) k χ
          let α := Arg.app (V := V) (.cls k) θ
          have v := QL.t3_27 (S := S) (QF.and (QF.and H A) B) (symHolds x N α)
          qiffIn (qrSubTake (qweak (qselsLim r)) (QL.t3_27 _ _))
            (qcdomOut (qeqTakeR (qweak (qselsCdom r)) (qlimR v)) fun _ =>
              qextPut (G := fun y => symHolds y R α) (qextHoldsL R α)
                (qoneOut (qweak (qweak (qweak (qweak o)))) (qweak v)
                  (qrSubTake (qweak (qweak (qselsLim r))) (QL.t3_27 _ _))) (QL.t3_27 _ _))
        qeqTransUnder (qsyl f (QL.t3_27 _ _)) (qeqTransUnder (qsyl e (qkfunDom.2 _ _)) (qput (qdomSelect κ))))
      (qdomsIn (qweak n) (qeqTransUnder (QL.t3_27 _ _) (qturnUnder (qput (qdomSelect κ))))))
      (qiffSymm (qmemUnit μ (sʻκ))))
/-- ✱83·71 `⊢ . D''∈_Δ'ι''α = ι'α . D'α ↿ ῐ = α`. D'α ↿ ῐ is D'(α ↿ ῐ). By a lemma for κ ⊂ 1 (`qdomsUnits`), with
    ✱52·3 and s'ι''α = α. PM goes by ✱83·42. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star83_71_without_given`). -/
theorem q83_71 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ (ιₖ ʻʻₖ α)) fun μ => symDesc (ιₖ ʻₖ α) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ ν)
    (symDesc (𝐃ₖ ʻₖ (α ↿ₖ ιₖ̆ₖ)) fun γ => γ =ₖ α)) :=
  have s := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is (qsymGivenImg ιₖ α)
  have e := q62_56 (S := S) α
  have r := qsymEqTrans (QThm.mp e (QL.t3_26 _ _)) (QThm.mp e (QL.t3_27 _ _))
  qandI (s.eq (qrelIota.is hα) (qmapImg 𝐃ₖ) .id (qsymEqTrans
      (QThm.mp (q52_3 α) (qdomsUnits (qsymGivenImg ιₖ α))) (QThm.mp (q53_22 hα) (qkfunUnit.2 _ _))))
    ((qrelDom.is (qgivenLimDom α ιₖ̆ₖ)).eqL .id (qsymEqTrans (qsymEqSymm (QThm.mp r (qkfunDom.2 _ _)))
      (qsymEqTrans (qdomSelect _) (q53_22 hα))))
/-- ✱83·72 `⊢ : κ ⊂ 1 . ⊃ . D''∈_Δ'κ = ι's'κ`. ∈ ↾ κ is the one selection from κ, and D'∈ ↾ κ is s'κ (`qdomsUnits`).
    PM has it from ✱83·43. κ has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star83_72_without_given`). -/
theorem q83_72 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (κ ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ιₖ ʻₖ (sʻκ)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ ν)) :=
  have s := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is hκ
  qsyl (qdomsUnits hκ) (qiffMpr (s.at2 (qrelIota.is (qgivenSum κ)) (G := fun μ ν => 𝐃ₖ ʻʻₖ μ =ₖ ν)
    (fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _)) fun _ => Kind.ext_eqR (Arg.isKind _) _))
/-- ✱83·73 `⊢ : κ ∩ λ = Λ . λ ⊂ 1 . ⊃ . D''∈_Δ'(κ ∪ λ) = σ̂{(∃ρ) . ρ ∈ D''∈_Δ'κ . σ = ρ ∪ s'λ}`. From ✱83·64, with the
    lemma of ✱83·72 for λ. PM goes by ✱83·56. The factor κ ∩ λ = Λ is not needed (`check_star83_73_without_factor`). κ
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star83_73_without_given`). -/
theorem q83_73 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun σ => symEx fun ρ =>
      QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (σ =ₖ ρ ∪ₖ sʻlam))) :=
  let δ := lam ∪ₖ lam
  have g := qgivenUnion (S := S) lam lam
  have d := QL.t3_26 (S := S) (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  have b := QL.t3_27 (S := S) (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  have u := qsyl (qcomp b b) (qiffMp (qsym22_59 _ _ _))
  have l := QThm.mp (qandI (qsym22_42 (S := S) lam) (qsym22_42 lam)) (qiffMp (qsym22_59 _ _ _))
  have a := qapartSub d (qput (qsym22_42 κ)) (qput l)
  have e := qsymEqI (S := S) (qgivenUnion κ lam) (qgivenUnion κ δ) fun _ =>
    qiffTrans (qsym22_34 _ _ _) (qiffTrans (qorIffCongr (QL.t4_2 _)
      (qiffTrans (QL.t4_25 _) (qiffSymm (qsym22_34 _ _ _)))) (qiffSymm (qsym22_34 _ _ _)))
  have t := qsymEqTrans (qsymEqSymm (q40_171 (S := S) lam lam)) (qsym22_56 (qgivenSum lam))
  have s := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership
  have v := qeqTransUnder (qsyl u (qdomsUnits g)) (qput (QThm.mp t (qkfunUnit.2 _ _)))
  have r := QThm.mp (QThm.mp e ((qkfunSels ϵₖ).2 _ _)) (qmapImg 𝐃ₖ _ _)
  qmprIff (qeqTransUnder (qput r) (qsymEqMemH (qsymExtImg _ _) fun φ =>
    let σ := Arg.app (V := V) (.cls k) φ
    qimpIffTransL (qiffSymm ((s.is (qgivenUnion κ δ)).at ((qmapImg 𝐃ₖ).ext (qextMemCls σ))))
      (qimpIffTrans (qsyl a (q83_64 σ hκ g)) (Kind.qimpEx fun ψ =>
        let ρ := Arg.app (V := V) (.cls k) ψ
        qimpIffTransR (Kind.qimpEx fun χ =>
          let τ := Arg.app (V := V) (.cls k) χ
          have c := qimpIffTransL ((s.is g).at ((qmapImg 𝐃ₖ).ext (qextMemCls τ)))
            (qimpIffTransR (qsyl v (qextMemCls τ _ _)) (qmemUnit τ (sʻlam)))
          qimpIffTransL (QL.t4_32 (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) _ _)
            (qsyl (qsyl c (QL.t4_36 _ _ _)) (qandCongrRImp _ _ _)))
          (qiffTrans (q10_35 _ _) (qandCongrR _ (qexAt (G := fun τ => σ =ₖ ρ ∪ₖ τ)
            (qextEqUnionR σ ρ) (qgivenSum lam))))))))
    (qput ((s.is (qgivenUnion κ lam)).at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- ✱83·731 `⊢ :. λ ⊂ 1 . ⊃ : s'κ ∩ s'λ = Λ . ⊃ . κ ∩ λ = Λ`. At an α in κ and in λ: α ∈ 1, so that α has a member,
    and that is in s'κ ∩ s'λ. PM goes by ✱53·25. -/
theorem q83_731 [Reducibility S] : QThm S (imp (lam ⊂ₖ 𝟏ₖ) (imp (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (κ ∩ₖ lam =ₖ Λₖ))) :=
  qded (qapartUnder fun θ =>
    let α := Arg.app (V := V) (.cls k) θ
    have m := QL.t3_27 (S := S) (QF.and (lam ⊂ₖ 𝟏ₖ) (sʻκ ∩ₖ sʻlam =ₖ Λₖ)) (α ∈ₖ κ)
    qabsurd (qexOut (qsyl (qsubTake (qweak (qweak (QL.t3_26 _ _))) (QL.t3_27 _ _))
      (qsyl (qiffMp (q52_16 α)) (QL.t3_26 _ _))) fun _ =>
        qapart (qweak (qweak (qweak (QL.t3_27 _ _))))
          (qsyl (qcomp (qweak (qweak m)) (QL.t3_27 _ _)) (q40_141 _ _ _))
          (qsyl (qcomp (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)) (q40_141 _ _ _))))
/-- ✱83·74 `⊢ : s'κ ∩ s'λ = Λ . λ ⊂ 1 . ⊃ . D''∈_Δ'(κ ∪ λ) sm D''∈_Δ'κ`. A line of the Dem., "μ, ν ∈ ∈_Δ'κ . ⊃ : μ ∩
    s'λ = Λ", has no meaning in the print of 1910, since such a μ is a relation; the second edition has "μ, ν ∈
    D''∈_Δ'κ" (p. 515). PM's Dem., with that line for D''∈_Δ'κ. κ has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star83_74_without_given`). -/
theorem q83_74 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => symHolds (𝐃ₖ ʻʻₖ μ) 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) :=
  let C := 𝐃ₖ ʻʻₖ symSelectionCls ϵₖ κ
  let H := QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  have s := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership
  have f : KFun S (fun μ => μ ∪ₖ sʻlam) := ⟨fun _ => qgivenUnion _ _, qmapUnionL _⟩
  have d := QL.t3_26 (S := S) (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  have b := QL.t3_27 (S := S) (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)
  have a := qimpMpH d (qsyl b (q83_731 κ lam))
  have e := qmpIff (qsyl (qcomp a b) (q83_73 lam hκ))
    (qput ((s.is (qgivenUnion κ lam)).at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
  have i := qsymEqMemH (qsymExtImg (fun σ ρ => σ =ₖ ρ ∪ₖ sʻlam) C) (H := H) (S := S)
    (χ := fun σ => symEx fun ρ => QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (σ =ₖ ρ ∪ₖ sʻlam))
    fun _ => qput (qiffTrans (f.toRel.mem _ C) (q10_11_281 fun _ =>
      qandCongrL _ (qiffSymm ((s.is hκ).at ((qmapImg 𝐃ₖ).ext (qextMemCls _))))))
  have sub : ∀ μ, QThm S (imp (μ ∈ₖ C) (μ ⊂ₖ sʻκ)) := fun μ =>
    qsyl (qiffMpr ((s.is hκ).at ((qmapImg 𝐃ₖ).ext (qextMemCls μ)))) (q83_62 κ μ)
  have h := qsimOf (qsameCorr f.toRel (qsymGivenImg 𝐃ₖ (symSelectionCls ϵₖ κ)) fun φ θ =>
    let μ := Arg.app (V := V) (.cls k) φ
    let ν := Arg.app (V := V) (.cls k) θ
    have p := QL.t3_27 (S := S) H (QF.and (μ ∈ₖ C) (ν ∈ₖ C))
    qded (qjoinCancel (qput ((Arg.isKind _).red_p φ)) (qput ((Arg.isKind _).red_p θ))
      (qsyl (qsyl p (QL.t3_26 _ _)) (sub μ)) (qsyl (qsyl p (QL.t3_27 _ _)) (sub ν)) (qweak d)))
  qmprIff (qextPut (G := fun γ => symHolds γ 𝐬𝐦ₖ C) (qextHoldsL _ _) (qeqTransUnder e (qturnUnder i)) h)
    (qput ((s.is (qgivenUnion κ lam)).at2 (s.is hκ) (G := fun μ ν => symHolds (𝐃ₖ ʻʻₖ μ) 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))
      (fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsL _ _)) fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsR _ _)))
end Domains

/-! ## ✱83·8 and ✱83·81: the types of ∈_Δ'κ and D''∈_Δ'κ -/
section TypesOf
/-- ✱83·8 `⊢ . ∈_Δ'κ ⊂ t₁₀'κ . ∈_Δ'κ ∈ t't₁₀'κ`. t₁₀'κ is the class of all relations of the type of those of things of
    the type of the members of members of κ to things of the type of the members of κ (`QF.symTypeOneZero`). Every
    relation of the type is a member of t₁₀'κ, a class and its complement being the whole type (`qtypeAny`). PM goes
    by R ⪽ s'κ ↑ κ and propositions of ✱63 and ✱64, which are not proved here. κ has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star83_8_without_given`). -/
theorem q83_8 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOneZero κ fun ν => μ ⊂ₖ ν)
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOneZero κ fun ν => symTypeOf ν fun ρ => μ ∈ₖ ρ)) :=
  let P := symTypeOne κ ⇡ₖ symTypeZero κ
  have g := qgivenArrow (S := S) (symTypeOne κ) (symTypeZero κ)
  have s := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is hκ
  have h : QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOneZero κ fun ν => μ ⊂ₖ ν) :=
    QThm.mp (qtypeOf g (qextSubR (symSelectionCls ϵₖ κ))
      (q10_11 fun φ => qput (qtypeAny ((Arg.isKind _).red_p φ) _)))
      (qiffMpr (s.at (G := fun μ => symTypeOneZero κ fun ν => μ ⊂ₖ ν) (Kind.ext_desc
        (F := fun α μ => symDesc (ιₖ ʻₖ P) fun β => μ ⊂ₖ α ∪ₖ −ₖβ) _ fun _ =>
          Kind.ext_desc (F := fun β μ => μ ⊂ₖ _ ∪ₖ −ₖβ) _ fun _ => qextSubL _)))
  qandI h (QThm.mp h (qdescMono _ fun φ =>
    let μ := Arg.app (V := V) (.cls (.rel k (.cls k))) φ
    qdescMono (ιₖ ʻₖ P) (G := fun α => symDesc (ιₖ ʻₖ P) fun β => μ ⊂ₖ α ∪ₖ −ₖβ)
      (G' := fun α => symDesc (ιₖ ʻₖ P) fun β => symTypeOf (α ∪ₖ −ₖβ) fun ρ => μ ∈ₖ ρ)
      fun _ => qdescMono (ιₖ ʻₖ P) fun _ =>
        qput (qtypeOf (qgivenUnion _ _) (qextMemCls μ) (qtypeAny ((Arg.isKind _).red_p φ) _))))
/-- ✱83·81 `⊢ . D''∈_Δ'κ ⊂ t₀'κ . D''∈_Δ'κ ∈ t'κ`. "The type of D''∈_Δ'κ is the same as that of κ" (p. 532). As ✱83·8.
    PM goes by ✱83·62 and propositions of ✱63, which are not proved here. κ has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star83_81_without_given`). -/
theorem q83_81 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) : QThm S (QF.and
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => 𝐃ₖ ʻʻₖ μ ⊂ₖ symTypeZero κ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOf κ fun ρ => 𝐃ₖ ʻʻₖ μ ∈ₖ ρ)) :=
  have s := qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership
  qandI (QThm.mp (q10_11 fun φ => qput (qtypeAny ((Arg.isKind _).red_p φ) κ))
      (qiffMpr ((s.is hκ).at ((qkfunImg 𝐃ₖ).ext (qextSubL _)))))
    (QThm.mp (qtypeOf hκ (qextMemCls _) (qtypeAny ((qkfunImg 𝐃ₖ).1 (symSelectionCls ϵₖ κ)) _))
      (qiffMpr ((s.is hκ).at (G := fun μ => symTypeOf κ fun ρ => 𝐃ₖ ʻʻₖ μ ∈ₖ ρ) (Kind.ext_desc
        (F := fun α μ => symDesc (ιₖ ʻₖ κ) fun β => 𝐃ₖ ʻʻₖ μ ∈ₖ α ∪ₖ −ₖβ) _ fun _ => Kind.ext_desc
          (F := fun β μ => 𝐃ₖ ʻʻₖ μ ∈ₖ _ ∪ₖ −ₖβ) _ fun _ => (qkfunImg 𝐃ₖ).ext (qextMem _)))))
end TypesOf

/-! ## ✱83·9 to ✱83·904 -/
section Existence
variable (α β : Sym V (.cls k))
/-- ✱83·9 `⊢ . ∃!∈_Δ'Λ` [✱83·15] The hint. -/
theorem q83_9 [Reducibility S] : QThm S (symDesc ((ϵₖ : Sym V (.rel k (.cls k)))𝚫ₖ ʻₖ Λₖ) fun μ => ∃!ₖ μ) :=
  QThm.mp q83_15 (qdescMono _ fun _ =>
    qsyl (qeqTakeR (qrelIota.imp Λ̇ₖ (Kind.ext_eqR (Arg.isKind _) _)) (qunitHas (qput qgivenRNull)))
      (qexOfMem _ _))
/-- ✱83·901 `⊢ : ∃!∈_Δ'ι'α . ≡ . ∃!α` [✱80·46 . ✱62·2] The hint. -/
theorem q83_901 [Reducibility S] :
    QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => ∃!ₖ μ) (∃!ₖ α)) :=
  qiffTrans (QThm.mp (q80_46 ϵₖ α) (QL.t4_22 _ _ _))
    (qiffTrans (qinCdom ϵₖ α) (qcdomMembershipAt α))
/-- ✱83·902 `⊢ : ∃!∈_Δ'(κ ∪ λ) . ≡ . ∃!∈_Δ'κ . ∃!∈_Δ'λ` [✱80·69] The hint. κ and λ (`lam` in Lean) have the premise
    that some φ! gives each, which PM does not print (`not_qthm_star83_902_without_given_κ`,
    `not_qthm_star83_902_without_given_lambda`). -/
theorem q83_902 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    {lam : Sym V (.cls (.cls k))} (hlam : QThm S (symGiven lam)) :
    QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ)
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) :=
  q80_69 ϵₖ hκ hlam
/-- ✱83·903 `⊢ : ∃!∈_Δ'(ι'α ∪ ι'β) . ≡ . ∃!α . ∃!β` [✱83·901·902] From ✱80·93 at ∈, and not by ✱83·902, so that
    nothing is asked of α and β. -/
theorem q83_903 [Reducibility S] :
    QThm S (iff (symDesc (symFnUnion ϵₖ𝚫ₖ α β) fun μ => ∃!ₖ μ) (QF.and (∃!ₖ α) (∃!ₖ β))) :=
  qiffTrans (q80_93 ϵₖ α β) (qandIffCongr (qiffTrans (qinCdom ϵₖ α) (qcdomMembershipAt α))
    (qiffTrans (qinCdom ϵₖ β) (qcdomMembershipAt β)))
/-- ✱83·904 `⊢ : ∃!∈_Δ'(κ ∪ ι'β) . ≡ . ∃!∈_Δ'κ . ∃!β` [✱83·901·902] "✱83·9·904 lead to an inductive proof (to be given
    later) of ∃!∈_Δ'κ whenever κ is a finite class of classes none of which is Λ" (p. 539). From ✱80·94 at ∈. κ has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star83_904_without_given`). -/
theorem q83_904 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => κ ∪ₖ γ) (ιₖ ʻₖ β)) fun μ => ∃!ₖ μ)
    (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (∃!ₖ β))) :=
  qiffTrans (q80_94 ϵₖ β hκ) (qandCongrR _ (qiffTrans (qinCdom ϵₖ β) (qcdomMembershipAt β)))
end Existence
/-- For classes of terms ✱83·4, ✱83·41 and ✱83·7 hold as printed: the premise on α is a theorem there. -/
theorem check_star83_terms [Reducibility S] {a : Ty} (α : Sym V (.cls (.ind a))) :
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => μ =ₖ (↓ₖ α) ʻʻₖ α) ∧
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => symHolds μ 𝐬𝐦ₖ α) ∧
    QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ ιₖ ʻʻₖ α) :=
  ⟨q83_4 (Arg.given_cls α), q83_41 (Arg.given_cls α), q83_7 (Arg.given_cls α)⟩
/-! ### ✱83·54, ·56, ·57 and ·73 without κ ∩ λ = Λ

  A unit class has one selection only. So if λ ⊂ 1, a selection from κ and ῐ ↾ λ agree where κ and λ have a member in
  common, and the four propositions hold without the factor κ ∩ λ = Λ of their hypotheses. PM has the factor. -/
section WithoutFactor
variable (R : Sym V (.rel k (.cls k))) (lam : Sym V (.cls (.cls k)))
/-- R ⊍ ῐ ↾ λ ∈ ∈_Δ'(κ ∪ λ) under H, if H implies λ ⊂ 1 and R ∈ ∈_Δ'κ. -/
theorem qselsAddUnits [Reducibility S] {H : QF V} {R : Sym V (.rel k (.cls k))} {κ lam : Sym V (.cls (.cls k))}
    (u : QThm S (imp H (lam ⊂ₖ 𝟏ₖ))) (r : QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam) ∈ₖ μ)) :=
  let N : Sym V (.rel k (.cls k)) := ιₖ̆ₖ ↾ₖ lam
  have n := qselsIotaPart (S := S) (H := H) lam
  have e := qsyl u (q62_55 lam)
  -- what has R ⊍ N to a member α of λ has N to it, since it is a member of α
  have a : ∀ {K : QF V} {x : Sym V k} {α : Sym V (.cls k)}, QThm S (imp K H) → QThm S (imp K (α ∈ₖ lam)) →
      QThm S (imp K (symHolds x R α)) → QThm S (imp K (symHolds x N α)) := fun h m x =>
    qrEqTake (qsyl h e) (qlimIn (qrSubTake (qsyl h (qselsSub r)) x) m)
  qselsMake (qput qgivenMembership)
    (qoneMake (qgivenRUnion R N) fun φ ψ θ =>
      let U := QF.and (symHolds (Arg.app k φ) (R ⊍ₖ N) (Arg.app (.cls k) θ))
        (symHolds (Arg.app k ψ) (R ⊍ₖ N) (Arg.app (.cls k) θ))
      have p := qsyl (QL.t3_27 (S := S) H U) (QL.t3_26 _ _)
      have q := qsyl (QL.t3_27 (S := S) H U) (QL.t3_27 _ _)
      qrJoinOut p
        (qrJoinOut (qweak q) (qoneOut (qweak (qweak (qweak (qselsOne r)))) (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))
          (qoneOut (qweak (qweak (qweak (qselsOne n)))) (a (qweak (qweak (QL.t3_26 _ _))) (qlimR (QL.t3_27 _ _))
            (qweak (QL.t3_27 _ _))) (QL.t3_27 _ _)))
        (qrJoinOut (qweak q) (qoneOut (qweak (qweak (qweak (qselsOne n)))) (qweak (QL.t3_27 _ _))
          (a (qweak (qweak (QL.t3_26 _ _))) (qweak (qlimR (QL.t3_27 _ _))) (QL.t3_27 _ _)))
          (qoneOut (qweak (qweak (qweak (qselsOne n)))) (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))))
    (qrSubOf fun _ _ => qrJoinOut (QL.t3_27 _ _) (qrSubTake (qweak (qweak (qselsSub r))) (QL.t3_27 _ _))
      (qrSubTake (qweak (qweak (qselsSub n))) (QL.t3_27 _ _)))
    (qeqTransUnder (qput (qsym33_261 R N)) (qeqTransUnder (qsyl (qselsCdom r) (qmapUnionL _ _ _))
      (qeqTransUnder (qsyl (qselsCdom n) (qmapUnionR _ _ _)) (qsymEqH (qgivenUnion _ _) (qgivenUnion _ _)
        fun _ => qiffIn
        (qjoinOut (QL.t3_27 _ _) (qjoinL (QL.t3_27 _ _)) (qjoinR (qmeetR (QL.t3_27 _ _))))
        (qjoinOut (QL.t3_27 _ _) (qjoinL (QL.t3_27 _ _)) (qjoinR (qmeetIn
          (qsubTake (qweak (qweak u)) (QL.t3_27 _ _)) (QL.t3_27 _ _))))))))
/-- ✱83·54 without its factor κ ∩ λ = Λ: `λ ⊂ 1 . R ∈ ∈_Δ'κ . ⊃ . R ⊍ ῐ ↾ λ ∈ ∈_Δ'(κ ∪ λ)`. -/
theorem check_star83_54_without_factor [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (imp
    (QF.and (lam ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam) ∈ₖ μ)) := qselsAddUnits (QL.t3_26 _ _) (QL.t3_27 _ _)
/-- ✱83·56 without its factor κ ∩ λ = Λ: `λ ⊂ 1 . ⊃ . ∈_Δ'(κ ∪ λ) = M̂{(∃R) . R ∈ ∈_Δ'κ . M = R ⊍ ῐ ↾ λ}`, if some φ!
    gives κ. The proof is that of ✱83·56. -/
theorem check_star83_56_without_factor [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (lam ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => μ =ₖ fun M => symEx fun R =>
      QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (M =ₖ R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam)))) :=
  let H := lam ⊂ₖ 𝟏ₖ
  have s := (qrelSels (S := S) qgivenMembership).is (qgivenUnion κ lam)
  qsyl (qsymEqMemH (qselsExt ϵₖ (κ ∪ₖ lam)) fun φ =>
    let M := Arg.app (V := V) (.rel k (.cls k)) φ
    qiffIn
      (have m := qselsOfCls (qput qgivenMembership) (QL.t3_27 (S := S) H (M ∈ₖ symSelectionCls ϵₖ (κ ∪ₖ lam)))
       have a := qselsLess m (qput hκ) (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _)))
       have b := qselsOnUnits m (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_27 _ _))) (QL.t3_26 _ _)
       qexIn (G := fun R => QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν) (M =ₖ R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam)))
         (Kind.ext_and (qextMemDesc _) ((qmapRUnionL _).ext (Kind.ext_eqR (Arg.isKind _) _)))
         (qput (qgivenLimCdom M κ)) (qcomp a (qeqTransUnder (qselsSplit m) (qsyl b (qmapRUnionR _ _ _)))))
      (qexOut (QL.t3_27 _ _) fun _ => qselsToCls (qextPut (qextMemDesc _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qselsAddUnits (qweak (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))))
    (qiffMpr (s.at (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱83·57 without its factor κ ∩ λ = Λ: `λ ⊂ 1 . ⊃ . ∈_Δ'(κ ∪ λ) sm ∈_Δ'κ`, if some φ! gives κ. R is had again from R ⊍
    ῐ ↾ λ by ✱72·92, as its part limited to κ. -/
theorem check_star83_57_without_factor [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (lam ⊂ₖ 𝟏ₖ)
    (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  let H := lam ⊂ₖ 𝟏ₖ
  let N : Sym V (.rel k (.cls k)) := ιₖ̆ₖ ↾ₖ lam
  let B := symSelectionCls ϵₖ κ
  have f : KFun S (fun R => R ⊍ₖ N) := ⟨fun R => qgivenRUnion R N, qmapRUnionL N⟩
  have a := (qrelSels (S := S) qgivenMembership).is (qgivenUnion κ lam)
  have b := (qrelSels (S := S) qgivenMembership).is hκ
  have m := qsyl (check_star83_56_without_factor lam hκ) (qiffMp (a.at (Kind.ext_eqL (Arg.isKind _) _)))
  have back : ∀ {K : QF V} (ρ), QThm S (imp K H) → QThm S (imp K (Arg.app (.rel k (.cls k)) ρ ∈ₖ B)) →
      QThm S (imp K (Arg.app (.rel k (.cls k)) ρ =ₖ (Arg.app (.rel k (.cls k)) ρ ⊍ₖ N) ↾ₖ κ)) := fun ρ h r =>
    have s := qselsOfCls (qput qgivenMembership) r
    qeqTransUnder (qsyl (qsyl (qcomp (qselsOne (qselsAddUnits h s)) (qrSubL (qput (qsym23_42 _)) N))
      (q72_92 _ ((Arg.isKind _).red_p ρ))) (qrelCdom.imp _ ((qkfunLimCdom _).ext (Kind.ext_eqR (Arg.isKind _) _))))
      (qsyl (qselsCdom s) ((qkfunLimCdom _).2 _ _))
  have c := qsameCorr (H := H) f.toRel b.given fun φ θ => qded (
    have t := QL.t3_27 (S := S) H (QF.and (Arg.app _ φ ∈ₖ B) (Arg.app _ θ ∈ₖ B))
    have r := back φ (QL.t3_26 _ _) (qsyl t (QL.t3_26 _ _))
    have s := back θ (QL.t3_26 _ _) (qsyl t (QL.t3_27 _ _))
    qiffUnder (qded (qeqTransUnder (qweak r) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapLimL κ _ _))
      (qweak (qturnUnder s))))) (qput (qmapRUnionL N _ _)))
  qsyl (qextPut (G := fun μ => symHolds μ 𝐬𝐦ₖ B) (qextHoldsL _ _) (qeqTransUnder m (qturnUnder
    (qsymEqMemH (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextHoldsL _ _)) fun χ =>
      qput (qiffTrans (f.toRel.mem (Arg.app _ χ) B) (q10_11_281 fun _ =>
        qandCongrL _ (qiffSymm (b.at (qextMemCls _)))))))) (qsimOf c))
    (qiffMpr (a.at2 b (fun _ => qextHoldsL _ _) fun _ => qextHoldsR _ _))
/-- ✱83·73 without its factor κ ∩ λ = Λ: `λ ⊂ 1 . ⊃ . D''∈_Δ'(κ ∪ λ) = σ̂{(∃ρ) . ρ ∈ D''∈_Δ'κ . σ = ρ ∪ s'λ}`, if some
    φ! gives κ. A selection M from κ ∪ λ has D'(M ↾ κ) ∪ D'(M ↾ λ) for its domain, and M ↾ λ is ∈ ↾ λ. -/
theorem check_star83_73_without_factor [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (lam ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun σ => symEx fun ρ =>
      QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (σ =ₖ ρ ∪ₖ sʻlam))) :=
  let H := lam ⊂ₖ 𝟏ₖ
  let N : Sym V (.rel k (.cls k)) := ιₖ̆ₖ ↾ₖ lam
  have s := (qrelSels (S := S) (P := (ϵₖ : Sym V (.rel k (.cls k)))) qgivenMembership).is (qgivenUnion κ lam)
  have e : QThm S (imp H (N =ₖ ϵₖ ↾ₖ lam)) := qturnUnder (q62_55 lam)
  have d : ∀ {K : QF V} {T : Sym V (.rel k (.cls k))}, QThm S (imp K H) → QThm S (imp K (T =ₖ N)) →
      QThm S (imp K (symDomCls T =ₖ sʻlam)) := fun h t =>
    qeqTransUnder (qsyl (qeqTransUnder t (qsyl h e)) (qkfunDom.2 _ _)) (qput (qdomSelect lam))
  qsyl (qsymEqMemH (qsymExtImg _ _) fun φ =>
    let σ := Arg.app (V := V) (.cls k) φ
    qimpIffTransL (qiffSymm (s.at ((qmapImg 𝐃ₖ).ext (qextMemCls σ)))) (qiffIn
      (qdomsOut (QL.t3_27 _ _) fun ρ =>
        let M := Arg.app (V := V) (.rel k (.cls k)) ρ
        have w := QL.t3_27 (S := S) (QF.and H (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν))
          (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => M ∈ₖ ν) (σ =ₖ symDomCls M))
        have m := qsyl w (QL.t3_26 _ _)
        have h : QThm S (imp _ H) := qweak (QL.t3_26 _ _)
        have a := qselsLess m (qput hκ) (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _)))
        have b := qselsOnUnits m (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_27 _ _))) h
        qexIn (G := fun ρ => QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν) (σ =ₖ ρ ∪ₖ sʻlam))
          (Kind.ext_and (qextDoms _) (qextEqUnionL σ _)) (qput (qkfunDom.1 (M ↾ₖ κ)))
          (qcomp (qdomsIn a (qeqSelf (qput (qkfunDom.1 _)))) (qeqTransUnder (qsyl w (QL.t3_27 _ _))
            (qeqTransUnder (qsyl (qselsSplit m) (qkfunDom.2 _ _)) (qeqTransUnder (qput (qsym33_26 _ _))
              (qsyl (d h b) (qmapUnionR _ _ _)))))))
      (qexOut (QL.t3_27 _ _) fun ψ => qdomsOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun ρ =>
        let R := Arg.app (V := V) (.rel k (.cls k)) ρ
        have h : QThm S (imp _ H) := qweak (qweak (QL.t3_26 _ _))
        have r := qsyl (QL.t3_27 (S := S) _ (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
          (Arg.app (.cls k) ψ =ₖ symDomCls R))) (QL.t3_26 _ _)
        qdomsIn (qselsAddUnits h r) (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qmapUnionL _ _ _))
            (qturnUnder (qeqTransUnder (qput (qsym33_26 R N))
              (qsyl (d h (qeqSelf (qput (qgivenLimCdom _ _)))) (qmapUnionR _ _ _)))))))))
    (qiffMpr (s.at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))
end WithoutFactor
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱83·12 is not a theorem for every Lean function κ of the type of a class of classes, in any system: it is about
    ∈_Δ'κ, and so asserts that some φ! gives κ. -/
theorem not_qthm_star83_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc ((ϵₖ ↾ₖ κ)𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qselsNeedsCls _ _ _))
/-- ✱83·13 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at Q = Λ̇, if no
    φ! gives κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (Q : Sym tagModel.den (.rel (.ind .ind) (.cls (.ind .ind)))),
      QThm S (imp (QF.and (Λₖ ∼∈ₖ κ) (Q =ₖ ϵₖ ↾ₖ κ)) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc
          (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qnoneAny (qnoneOff _) _) (qnoneREq qgivenRNull (qgivenLimCdom _ _) qnoneRNull (qnoneLim _ (qnoneOff _)))))
/-- ✱83·27 is not a theorem for every Lean function R of the type of a relation of classes to classes of classes, in any
    system: if no φ! gives R, then the right member holds; the left, which says that R is a member of a class, asserts
    that some φ! gives R. -/
theorem not_qthm_star83_27_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl (.cls cl))),
      QThm S (iff (QF.and (R ⪽ₖ ϵₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun γ => α ∈ₖ γ)
          (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRelTo_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRelTo))) (qsyl (QL.t3_27 _ _) (qmemGiven _ _))
      (q10_11_21 fun _ => qnotGiven (qcdomGiven _ _)))
/-- ✱83·271 is not a theorem for every Lean function R of the type of a relation of classes to classes of classes, in
    any system: if no φ! gives R, then the right member holds; the left, which is about ∈_Δ'ᗡ'R, asserts that some φ!
    gives R. -/
theorem not_qthm_star83_271_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl (.cls cl))),
      QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => R ∈ₖ μ)
          (symAll fun α => imp (symDesc (ᗡₖ ʻₖ R) fun γ => α ∈ₖ γ) (symDesc (R ʻₖ α) fun x => x ∈ₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRelTo_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRelTo)))
      (qsyl (qselsViaGiven _ _ _ _) (qsyl (QL.t3_27 _ _) (qfnGiven _ _)))
        (q10_11_21 fun _ => qnotGiven (qcdomGiven _ _)))
/-- ✱83·3 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at M = Λ̇ and λ =
    Λ, if no φ! gives κ, then the hypothesis and the left member of the equivalence hold; the right, which is about
    ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_3_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (M : Sym tagModel.den (.rel (.ind .ind) (.cls (.ind .ind)))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
          (symEx fun R => symEx fun T => QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
            (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h taggedCls Λₖ Λ̇ₖ)) (qnoneEq (qgivenInter _ _) qgivenNull
      (qnoneMeet _ (qnoneOff _)) qnoneNull) (qnoneSel qgivenMembership (qgivenUnion _ _)
        (qnoneJoin (qnoneOff _) qnoneNull)) (qexGives fun _ => (qexGives fun _ =>
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))))))
/-- ✱83·3 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at M = Λ̇ and κ =
    Λ, if no φ! gives λ, then the hypothesis and the left member of the equivalence hold; the right, which is about
    ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star83_3_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (M : Sym tagModel.den (.rel (.ind .ind) (.cls (.ind .ind)))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
          (symEx fun R => symEx fun T => QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
            (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λₖ taggedCls Λ̇ₖ)) (qnoneEq (qgivenInter _ _) qgivenNull
      (qnoneMeet _ qnoneNull) qnoneNull) (qnoneSel qgivenMembership (qgivenUnion _ _)
        (qnoneJoin qnoneNull (qnoneOff _))) (qexGives fun _ => (qexGives fun _ =>
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _))))))
/-- ✱83·31 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at R = T = Λ̇
    and λ = Λ, if no φ! gives κ, then κ ∪ λ = Λ, and the hypothesis and, with M = Λ̇ ⊍ Λ̇, the right member of the
    equivalence hold; the left, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_31_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (R : Sym tagModel.den (.rel (.ind .ind) (.cls (.ind .ind)))) (T : Sym tagModel.den
          (.rel (.ind .ind) (.cls (.ind .ind)))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
          (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M => QF.and
            (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h taggedCls Λₖ Λ̇ₖ Λ̇ₖ))
      (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneOff _)) qnoneNull)
      (qjoinedIn (qselsNull (qput qgivenMembership) (qnullSum Λₖ).1 (qoffJoin _)) (qturnUnder (qnullSum _).2)
      (qturnUnder (qnullSum _).2)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱83·31 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at R = T = Λ̇
    and κ = Λ, if no φ! gives λ, then κ ∪ λ = Λ, and the hypothesis and, with M = Λ̇ ⊍ Λ̇, the right member of the
    equivalence hold; the left, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star83_31_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (R : Sym tagModel.den (.rel (.ind .ind) (.cls (.ind .ind)))) (T : Sym tagModel.den
          (.rel (.ind .ind) (.cls (.ind .ind)))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
          (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M => QF.and
            (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λₖ taggedCls Λ̇ₖ Λ̇ₖ))
      (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ qnoneNull) qnoneNull)
      (qjoinedIn (qselsNull (qput qgivenMembership) (qnullSum Λₖ).1 (qoffJoinR _)) (qturnUnder (qnullSum _).2)
      (qturnUnder (qnullSum _).2)) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)))
/-- ✱83·4 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about
    ∈_Δ'ι'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star83_4_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => μ =ₖ (↓ₖ α) ʻʻₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qselsViaGiven _ _ _ _)
      (qsyl (QL.t3_27 _ _) (qfnGiven _ _))))
/-- ✱83·41 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about
    ∈_Δ'ι'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star83_41_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => symHolds μ 𝐬𝐦ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qselsViaGiven _ _ _ _)
      (qsyl (QL.t3_27 _ _) (qfnGiven _ _))))
/-- ✱83·43 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_43_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (κ ⊂ₖ 𝟏ₖ) (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ιₖ ʻₖ (ιₖ̆ₖ ↾ₖ κ)) fun ν => μ =ₖ ν)
          (symDesc (ιₖ ʻₖ (ιₖ̆ₖ ↾ₖ κ)) fun μ => symDesc (ιₖ ʻₖ (ϵₖ ↾ₖ κ)) fun ν => μ =ₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))
      (qnoneSub _ (qnoneOff _)))
/-- ✱83·44 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_44_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (κ ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => μ ∈ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qselsNeedsCls _ _ _) (qnoneSub _ (qnoneOff _)))
/-- ✱83·55 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at T = Λ̇ and λ
    = Λ, if no φ! gives κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ!
    gives κ. -/
theorem not_qthm_star83_55_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (T : Sym tagModel.den (.rel (.ind .ind) (.cls (.ind .ind)))),
      QThm S (imp (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => T ∈ₖ μ))
          (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => T ∩̇ₖ ∸ₖ(ιₖ̆ₖ ↾ₖ lam) ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λₖ Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneOff _)) qnoneNull) (qnoneSub _ qnoneNull))
        (qnoneSel qgivenMembership (qgivenUnion _ _) (qnoneJoin (qnoneOff _) qnoneNull))))
/-- ✱83·56 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ, if no
    φ! gives κ, then κ ∪ λ = Λ, the hypothesis holds, and Λ̇ is a member of ∈_Δ'(κ ∪ λ); that it is one of the class on
    the right asserts that some φ! gives κ. -/
theorem not_qthm_star83_56_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam))
          fun μ => μ =ₖ fun M => symEx fun R => QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)
              (M =ₖ R ⊍ₖ (ιₖ̆ₖ ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedIn (W := fun μ => μ) (X := Λ̇ₖ) (qthm_withRed (h taggedCls Λₖ)) (qextMemCls _)
      (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneOff _)) qnoneNull) (qnoneSub _ qnoneNull))
      (qnoneSel qgivenMembership (qgivenUnion _ _) (qnoneJoin (qnoneOff _) qnoneNull))
      (qinCap (fun _ => qexGives fun _ => qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) _))
/-- ✱83·57 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ, if no
    φ! gives κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_57_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ κ)
          fun ν => symHolds μ 𝐬𝐦ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λₖ)) (qdescOut _ fun _ => (qselsNeedsCls _ _ _))
      (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneOff _)) qnoneNull) (qnoneSub _ qnoneNull)))
/-- ✱83·58 is not a theorem for every Lean function κ of the type of a class of classes, in any system: it is about
    ∈_Δ'κ, and so asserts that some φ! gives κ. -/
theorem not_qthm_star83_58_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ (κ −ₖ 𝟏ₖ)) fun ν => symHolds μ 𝐬𝐦ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qselsNeedsCls _ _ _))
/-- ✱83·63 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = μ = Λ, if
    no φ! gives κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_63_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
          (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∩ₖ sʻκ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ lam)
            fun ν => μ ∩ₖ sʻlam ∈ₖ 𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λₖ Λₖ)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))
      (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneSum (qnoneOff _))) qnoneNull)
        (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _) (qnoneJoin (qnoneOff _) qnoneNull)))))
/-- ✱83·63 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = μ = Λ, if
    no φ! gives λ, then the hypothesis holds, and the consequent, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star83_63_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
          (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ ∩ₖ sʻκ ∈ₖ 𝐃ₖ ʻʻₖ ν) (symDesc (ϵₖ𝚫ₖ ʻₖ lam)
            fun ν => μ ∩ₖ sʻlam ∈ₖ 𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ taggedCls Λₖ)) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _))
      (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneSum qnoneNull)) qnoneNull)
        (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _) (qnoneJoin qnoneNull (qnoneOff _))))))
/-- ✱83·64 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = μ = Λ, if
    no φ! gives κ, then the hypothesis and the left member of the equivalence hold; the right, which is about ∈_Δ'κ,
    asserts that some φ! gives κ. -/
theorem not_qthm_star83_64_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
          (symEx fun ρ => symEx fun σ => QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν)
            (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν)) (μ =ₖ ρ ∪ₖ σ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h taggedCls Λₖ Λₖ)) (qnoneEq (qgivenInter _ _) qgivenNull
      (qnoneMeet _ (qnoneOff _)) qnoneNull) (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _)
        (qnoneJoin (qnoneOff _) qnoneNull))) (qexGives fun _ => (qexGives fun _ =>
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))))))
/-- ✱83·64 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = μ = Λ, if
    no φ! gives λ, then the hypothesis and the left member of the equivalence hold; the right, which is about ∈_Δ'λ,
    asserts that some φ! gives λ. -/
theorem not_qthm_star83_64_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
          (symEx fun ρ => symEx fun σ => QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν)
            (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν)) (μ =ₖ ρ ∪ₖ σ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λₖ taggedCls Λₖ)) (qnoneEq (qgivenInter _ _) qgivenNull
      (qnoneMeet _ qnoneNull) qnoneNull) (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _)
        (qnoneJoin qnoneNull (qnoneOff _)))) (qexGives fun _ => (qexGives fun _ =>
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _))))))
/-- ✱83·641 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = μ = Λ,
    if no φ! gives κ, then the hypothesis and the left member of the equivalence hold; the right, which is about ∈_Δ'κ,
    asserts that some φ! gives κ. -/
theorem not_qthm_star83_641_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
          (symEx fun ρ => symEx fun σ => QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν)
            (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν)) (μ =ₖ ρ ∪ₖ σ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h taggedCls Λₖ Λₖ)) (qnoneEq (qgivenInter _ _) qgivenNull
      (qnoneMeet _ (qnoneSum (qnoneOff _))) qnoneNull) (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _)
        (qnoneJoin (qnoneOff _) qnoneNull))) (qexGives fun _ => (qexGives fun _ =>
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))))))
/-- ✱83·641 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = μ = Λ,
    if no φ! gives λ, then the hypothesis and the left member of the equivalence hold; the right, which is about ∈_Δ'λ,
    asserts that some φ! gives λ. -/
theorem not_qthm_star83_641_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν)
          (symEx fun ρ => symEx fun σ => QF.and (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν)
            (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => σ ∈ₖ 𝐃ₖ ʻʻₖ ν)) (μ =ₖ ρ ∪ₖ σ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λₖ taggedCls Λₖ)) (qnoneEq (qgivenInter _ _) qgivenNull
      (qnoneMeet _ (qnoneSum qnoneNull)) qnoneNull) (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _)
        (qnoneJoin qnoneNull (qnoneOff _)))) (qexGives fun _ => (qexGives fun _ =>
          (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _))))))
/-- ✱83·65 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = μ = Λ, if
    no φ! gives κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_65_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
          (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => μ −ₖ sʻκ ∈ₖ 𝐃ₖ ʻʻₖ ν)
            (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ −ₖ sʻlam ∈ₖ 𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λₖ Λₖ)) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _))
      (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneSum (qnoneOff _))) qnoneNull)
        (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _) (qnoneJoin (qnoneOff _) qnoneNull)))))
/-- ✱83·65 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = μ = Λ, if
    no φ! gives λ, then the hypothesis holds, and the consequent, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star83_65_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind))))
        (μ : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ ∈ₖ 𝐃ₖ ʻʻₖ ν))
          (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun ν => μ −ₖ sʻκ ∈ₖ 𝐃ₖ ʻʻₖ ν)
            (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => μ −ₖ sʻlam ∈ₖ 𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ taggedCls Λₖ)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))
      (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneSum qnoneNull)) qnoneNull)
        (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _) (qnoneJoin qnoneNull (qnoneOff _))))))
/-- ✱83·7 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about
    ∈_Δ'ι'α, and so asserts that some φ! gives α. -/
theorem not_qthm_star83_7_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (symFnVia ϵₖ𝚫ₖ (fun β => β) (ιₖ ʻₖ α)) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ ιₖ ʻʻₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qselsViaGiven _ _ _ _)
      (qsyl (QL.t3_27 _ _) (qfnGiven _ _))))
/-- ✱83·71 is not a theorem for every Lean function α of the type of a class of classes, in any system: it is about ι'α,
    and so asserts that some φ! gives α. -/
theorem not_qthm_star83_71_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ (ιₖ ʻʻₖ α)) fun μ => symDesc (ιₖ ʻₖ α) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ ν)
          (symDesc (𝐃ₖ ʻₖ (α ↿ₖ ιₖ̆ₖ)) fun γ => γ =ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (QL.t3_26 _ _)
      (qdescOut _ fun _ => (qsyl (Kind.descE _) (qfnGiven _ _)))))
/-- ✱83·72 is not a theorem for every Lean function κ of the type of a class of classes, in any system: if no φ! gives
    κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_72_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (κ ⊂ₖ 𝟏ₖ) (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symDesc (ιₖ ʻₖ (sʻκ)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qselsNeedsCls _ _ _) (qnoneSub _ (qnoneOff _)))
/-- ✱83·73 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ, if no
    φ! gives κ, then κ ∪ λ = Λ, the hypothesis holds, and Λ is a member of D''∈_Δ'(κ ∪ λ); that it is one of the class
    on the right asserts that some φ! gives κ. -/
theorem not_qthm_star83_73_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam))
          fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun σ => symEx fun ρ => QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun ν => ρ ∈ₖ 𝐃ₖ ʻʻₖ ν)
              (σ =ₖ ρ ∪ₖ sʻlam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedIn (W := fun μ => 𝐃ₖ ʻʻₖ μ) (X := Λₖ) (qthm_withRed (h taggedCls Λₖ))
      ((qkfunImg 𝐃ₖ).ext (qextMemCls _))
      (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneOff _)) qnoneNull) (qnoneSub _ qnoneNull))
      (qnoneDoms (qnoneSel qgivenMembership (qgivenUnion _ _) (qnoneJoin (qnoneOff _) qnoneNull)))
      (qinCap (fun _ => qexGives fun _ => qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) _))
/-- ✱83·74 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ, if no
    φ! gives κ, then the hypothesis holds, and the consequent, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_74_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (imp (QF.and (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (lam ⊂ₖ 𝟏ₖ)) (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc (ϵₖ𝚫ₖ ʻₖ κ)
          fun ν => symHolds (𝐃ₖ ʻʻₖ μ) 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls Λₖ)) (qdescOut _ fun _ => (qselsNeedsCls _ _ _))
      (qcomp (qnoneEq (qgivenInter _ _) qgivenNull (qnoneMeet _ (qnoneSum (qnoneOff _))) qnoneNull)
        (qnoneSub _ qnoneNull)))
/-- ✱83·8 is not a theorem for every Lean function κ of the type of a class of classes, in any system: it is about
    ∈_Δ'κ, and so asserts that some φ! gives κ. -/
theorem not_qthm_star83_8_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOneZero κ fun ν => μ ⊂ₖ ν)
          (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOneZero κ fun ν => symTypeOf ν fun ρ => μ ∈ₖ ρ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱83·81 is not a theorem for every Lean function κ of the type of a class of classes, in any system: it is about
    ∈_Δ'κ, and so asserts that some φ! gives κ. -/
theorem not_qthm_star83_81_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => 𝐃ₖ ʻʻₖ μ ⊂ₖ symTypeZero κ)
          (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => symTypeOf κ fun ρ => 𝐃ₖ ʻʻₖ μ ∈ₖ ρ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱83·902 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ, if no
    φ! gives κ, then the left member holds; the right, which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_902_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ) (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
          (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls Λₖ)))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qdescHas (qnoneSel qgivenMembership (qgivenUnion _ _)
        (qnoneJoin (qnoneOff _) qnoneNull))))
/-- ✱83·902 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ, if no
    φ! gives λ, then the left member holds; the right, which is about ∈_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star83_902_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (lam : Sym tagModel.den (.cls (.cls (.ind .ind)))),
      QThm S (iff (symDesc (ϵₖ𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ) (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
          (symDesc (ϵₖ𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h Λₖ taggedCls)))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)) (qdescHas (qnoneSel qgivenMembership (qgivenUnion _ _)
        (qnoneJoin qnoneNull (qnoneOff _)))))
/-- ✱83·904 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at β = V, if no
    φ! gives κ, then κ ∪ ι'β = ι'β and the left member holds, since V, a class of individuals, has a member; the right,
    which is about ∈_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star83_904_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls (.ind .ind)))) (β : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (iff (symDesc (symFnVia ϵₖ𝚫ₖ (fun γ => κ ∪ₖ γ) (ιₖ ʻₖ β)) fun μ => ∃!ₖ μ)
          (QF.and (symDesc (ϵₖ𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (∃!ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls 𝐕ₖ)))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))
      (qnoneAdd _ (QThm.mp (qsym24_104 (Arg.given_ind (a := .ind) oneInd)) (qiffMpr (q62_1 _ _)))))
end CounterModels
end PM

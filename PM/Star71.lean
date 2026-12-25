import PM.Star70
import PM.Star61
/-!
  ✱71: one-many, many-one and one-one relations (1910 print, pp. 446–461; summary pp. 446–449, numbered items pp.
  449–461). The print has 139 numbered items, ✱71·01 to ✱71·701. All are propositions, ✱71·01 to ✱71·04 too, and all
  139 are proved here.

  1 → Cls, Cls → 1 and 1 → 1 are α → β (✱70·01) with 1 (✱52·01) and Cls (✱20·03) for α and β; there is no sign for
  them alone. PM's S is `T` in Lean, where S names the system, and T is PM's own letter in ✱71·61 to ✱71·613.

  Types. R relates things of any kind to things of any kind (`Arg`, PM/Star38.lean), so that ✱71 is here also for
  relations of classes to terms, of relations to classes, and so on, as in ✱72. The types of 1 and Cls are those
  that R requires.
  - In ✱71·182 and ✱71·243 R relates things of one kind, since x stands on both sides of it, or because of C'R.
  - ✱71·532 prints y as an argument of R' and of R̆', which makes R such a relation too. Lean has two letters for the
    two, and the printed formula is the case in which they are one.

  The many-one propositions. PM omits their proofs: they "result from those of one-many relations by means of ✱70·5",
  or "we may repeat the various steps of any proof", with R and R̆, D and ᗡ, R⃗ and R⃖ interchanged (p. 446). Both ways
  are used here: R̆ is put for R by `qconvMany`, or the lines are repeated.

  ✱71·25. The hypothesis is about one-many relations, but the 1910 Dem. argues as for many-one ones: it takes ✱71·17 to
  give xRy . xRz . ⊃ . y = z, as ✱71·171 does for many-one relations. With many-one relations in the hypothesis and
  ✱71·171 for ✱71·17, its lines prove ✱71·251. The authors correct it in a list of errata in Vol. II, and the corrected
  Dem. is followed. PM's other Dem., from ✱70·6, is `check_star71_25_alternative`.

  Conditions that PM does not print. 48 of the 139 have a premise on one letter.
  - 30 on R, that some φ! gives it (`symGiven`), as PM proves of every relation (✱21·151): ✱71·11 to ✱71·152, ✱71·163
    to ✱71·165, ✱71·17 to ✱71·182, ✱71·21 to ✱71·212, ✱71·571, ✱71·58 and ✱71·59. One member of each asserts that some
    φ! gives R (R ∈ 1 → Cls does so, and so do β ⊂ ᗡ'R and, for any one y, y ∈ ᗡ'R), and the other holds if none
    does, or, in the last three, holds at β = Λ.
  - Six on S, the same: ✱71·22, ·221, ·222, ·35, ·351 and ·352.
  - Six on α or β, the same for a class: ✱71·46, ·461, ·47, ·471, ·49 and ·491.
  - Six on ψ, that identical things have equivalent ψ, which for terms is ✱13·12: ✱71·32, ·321, ·33, ·331, ·44 and
    ·441. ✱71·45 and ✱71·451 hold for any ψ.
  Without its premise none of the 48 is a theorem for every Lean function (the counter-models at the end, one for each).
  For relations between terms, classes of terms and functions of terms each of the premises is a theorem
  (`check_star71_terms`). The other 91 ask nothing of their letters.

  Scope, as in PM/Star51.lean: each printed R'y, R⃗'y, ᗡ'R, D'R, C'R, ι'Λ, Rl'R, Cl'α and Clex'α has the smallest
  printed proposition around it as its scope, and the description written first has the larger scope. In Cl'D'R,
  Cl'ᗡ'R, ῐ'R⃗'y and ῐ'R⃖'x the inner description has the scope of ✱30·02. In ψ(R'y) the scope of R'y is ψ(R'y). A
  chain of ≡ is the product of its links.

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription. Beside the Dem. of ✱71·25 two slips were found in the print, both in the dots after
  ⊢: "⊢ ." for "⊢ :" in ✱71·25 as the summary quotes it (p. 448), and in lines (1) and (2) of the Dem. of ✱71·19 (p.
  451). The second edition has both, has the corrected Dem. of ✱71·25, and changes no statement of ✱71 (1925, pp.
  428–440). The transcription has R̆ for R̂ in ✱71·01, ·02 and ·03, and has lost the braces in ✱71·41.

  The ledger `data/star71_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q71_1` is ✱71·1,
  and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## ✱71·01 to ✱71·04 -/
/-- ✱71·01 `⊢ . 1 → Cls = R̂(R⃗''ᗡ'R ⊂ 1)` [✱70·4] With 1 for α. -/
theorem q71_01 [Reducibility S] : QThm S
    ((𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) =ₖ fun R : Sym V (.rel k l) => symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ⊂ₖ 𝟏ₖ) := q70_4 𝟏ₖ
/-- ✱71·02 `⊢ . Cls → 1 = R̂(R⃖''D'R ⊂ 1)` [✱70·41] With 1 for β. -/
theorem q71_02 [Reducibility S] : QThm S
    ((𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) =ₖ fun R : Sym V (.rel k l) => symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ 𝟏ₖ) := q70_41 𝟏ₖ
/-- ✱71·03 `⊢ . 1 → 1 = R̂(R⃗''ᗡ'R ⊂ 1 . R⃖''D'R ⊂ 1)` [✱20·2 . (✱70·01)] The two members have one expression in Lean,
    the definition ✱70·01 being a macro. -/
theorem q71_03 [Reducibility S] : QThm S ((𝟏ₖ ⟶ₖ 𝟏ₖ) =ₖ fun R : Sym V (.rel k l) =>
    QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ⊂ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ 𝟏ₖ)) :=
  (Arg.isKind _).reflX (qgivenSided _ _)
/-- ✱71·04 `⊢ . 1 → 1 = (1 → Cls) ∩ (Cls → 1)` [✱70·42] With 1 for α and β. -/
theorem q71_04 [Reducibility S] :
    QThm S ((𝟏ₖ ⟶ₖ 𝟏ₖ : Sym V (.cls (.rel k l))) =ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := q70_42 𝟏ₖ 𝟏ₖ

/-! ## ✱71·1 to ✱71·152 -/
/-- `X ∈ κ . ≡ . ψX`, if κ = X̂(ψX) is proved, ψ is extensional and ψX implies that a predicative function gives X
    (✱20·3). -/
theorem qmemOf [Reducibility S] {κ ψ : Sym V (.cls k)} (e : QThm S (κ =ₖ ψ)) (hψ : Kind.Ext S (Arg.el k) ψ)
    {X : Sym V k}
    (h : QThm S (imp (ψ X) (symGiven X))) : QThm S (iff (X ∈ₖ κ) (ψ X)) :=
  qiffTrans (QThm.mp e (qextMemCls X _ _)) (qsymMem hψ h)
section Any
variable (R : Sym V (.rel k l))
/-- ✱71·1 `⊢ : R ∈ 1 → Cls . ≡ . R⃗''ᗡ'R ⊂ 1` [✱20·33 . ✱71·01] The hint, for any R (`qmemOf`). -/
theorem q71_1 [Reducibility S] :
    QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ⊂ₖ 𝟏ₖ)) :=
  qmemOf q71_01 (qextLeft 𝟏ₖ) (qcdomGiven R _)
/-- ✱71·101 `⊢ : R ∈ Cls → 1 . ≡ . R⃖''D'R ⊂ 1` [✱20·33 . ✱71·02] The hint, for any R (`qmemOf`). -/
theorem q71_101 [Reducibility S] :
    QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ 𝟏ₖ)) :=
  qmemOf q71_02 (qextRight 𝟏ₖ) (qdomGiven R _)
/-- ✱71·102 `⊢ : R ∈ 1 → 1 . ≡ . R⃗''ᗡ'R ⊂ 1 . R⃖''D'R ⊂ 1` [✱20·33 . ✱71·03] The hint, for any R (`qmemOf`). -/
theorem q71_102 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => R⃗ₖ ʻʻₖ γ ⊂ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R⃖ₖ ʻʻₖ γ ⊂ₖ 𝟏ₖ))) :=
  qmemOf q71_03 (Kind.ext_and (qextLeft 𝟏ₖ) (qextRight 𝟏ₖ)) (qsyl (QL.t3_26 _ _) (qcdomGiven R _))
/-- ✱71·103 `⊢ : R ∈ 1 → 1 . ≡ . R ∈ 1 → Cls . R ∈ Cls → 1` [✱22·33 . ✱71·04] The hint. -/
theorem q71_103 [Reducibility S] :
    QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) :=
  qiffTrans (QThm.mp q71_04 (qextMemCls R _ _)) (qsym22_33 _ _ R)
end Any
section Given
variable {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
include hR
/-- ✱71·11 `⊢ : R ∈ 1 → Cls . ≡ . R⃗''V ⊂ 1 ∪ ι'Λ` [✱70·44] With 1 for α. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star71_11_without_given`). -/
theorem q71_11 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ)) := q70_44 𝟏ₖ hR
/-- ✱71·111 `⊢ : R ∈ Cls → 1 . ≡ . R⃖''V ⊂ 1 ∪ ι'Λ` [✱70·441] With 1 for β. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star71_111_without_given`). -/
theorem q71_111 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ)) := q70_441 𝟏ₖ hR
/-- ✱71·112 `⊢ : R ∈ 1 → 1 . ≡ . R⃗''V ⊂ 1 ∪ ι'Λ . R⃖''V ⊂ 1 ∪ ι'Λ` [✱70·12] With 1 for α and β. R has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star71_112_without_given`). -/
theorem q71_112 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ))) :=
  q70_12 hR 𝟏ₖ 𝟏ₖ
/-- ✱71·12 `⊢ : R ∈ 1 → Cls . ≡ . (y) . R⃗'y ∈ 1 ∪ ι'Λ` [✱70·45] With 1 for α. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star71_12_without_given`). -/
theorem q71_12 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ 𝟏ₖ ∪ₖ κ)) := q70_45 𝟏ₖ hR
/-- ✱71·121 `⊢ : R ∈ Cls → 1 . ≡ . (x) . R⃖'x ∈ 1 ∪ ι'Λ` [✱70·451] With 1 for β. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star71_121_without_given`). -/
theorem q71_121 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ 𝟏ₖ ∪ₖ κ)) := q70_451 𝟏ₖ hR
/-- ✱71·122 `⊢ :. R ∈ 1 → 1 . ≡ : (y) . R⃗'y ∈ 1 ∪ ι'Λ : (x) . R⃖'x ∈ 1 ∪ ι'Λ` [✱70·13] With 1 for α and β. R has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star71_122_without_given`). -/
theorem q71_122 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ 𝟏ₖ ∪ₖ κ)
      (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ 𝟏ₖ ∪ₖ κ))) := q70_13 hR 𝟏ₖ 𝟏ₖ
/-- ✱71·13 `⊢ :. R ∈ 1 → Cls . ≡ : (y) : R⃗'y ∈ 1 . ∨ . R⃗'y = Λ` [✱70·46] With 1 for α. R has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star71_13_without_given`). -/
theorem q71_13 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => .or (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ 𝟏ₖ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ =ₖ Λₖ))) := q70_46 𝟏ₖ hR
/-- ✱71·131 `⊢ :. R ∈ Cls → 1 . ≡ : (x) : R⃖'x ∈ 1 . ∨ . R⃖'x = Λ` [✱70·461] With 1 for β. R has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star71_131_without_given`). -/
theorem q71_131 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun x => .or (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ 𝟏ₖ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ =ₖ Λₖ))) := q70_461
        𝟏ₖ hR
/-- ✱71·132 `⊢ :: R ∈ 1 → 1 . ≡ :. (y) : R⃗'y ∈ 1 . ∨ . R⃗'y = Λ :. (x) : R⃖'x ∈ 1 . ∨ . R⃖'x = Λ` [✱70·14] With 1 for
    α and β. R has the premise that some φ! gives it, which PM does not print (`not_qthm_star71_132_without_given`).
    -/
theorem q71_132 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symAll fun y => .or (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ 𝟏ₖ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ =ₖ Λₖ))
      (symAll fun x => .or (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ 𝟏ₖ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ =ₖ Λₖ)))) := q70_14 hR
          𝟏ₖ 𝟏ₖ
/-- ✱71·14 `⊢ :. R ∈ 1 → Cls . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ 1` [✱70·47] With 1 for α. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star71_14_without_given`). -/
theorem q71_14 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ 𝟏ₖ))) := q70_47 𝟏ₖ hR
/-- ✱71·141 `⊢ :. R ∈ Cls → 1 . ≡ : ∃!R⃖'x . ⊃_x . R⃖'x ∈ 1` [✱70·471] With 1 for β. R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star71_141_without_given`). -/
theorem q71_141 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ 𝟏ₖ))) := q70_471 𝟏ₖ hR
/-- ✱71·142 `⊢ :. R ∈ 1 → 1 . ≡ : ∃!R⃗'y . ⊃_y . R⃗'y ∈ 1 : ∃!R⃖'x . ⊃_x . R⃖'x ∈ 1` [✱70·15] With 1 for α and β. R
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star71_142_without_given`). -/
theorem q71_142 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ 𝟏ₖ))
      (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ 𝟏ₖ)))) := q70_15 hR
          𝟏ₖ 𝟏ₖ
/-- ✱71·15 `⊢ : R ∈ 1 → Cls . ≡ . D'R⃗ ⊂ 1 ∪ ι'Λ` [✱70·48] With 1 for α. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star71_15_without_given`). -/
theorem q71_15 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ 𝟏ₖ ∪ₖ κ)) := q70_48 𝟏ₖ hR
/-- ✱71·151 `⊢ : R ∈ Cls → 1 . ≡ . D'R⃖ ⊂ 1 ∪ ι'Λ` [✱70·481] With 1 for β. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star71_151_without_given`). -/
theorem q71_151 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ 𝟏ₖ ∪ₖ κ)) := q70_481 𝟏ₖ hR
/-- ✱71·152 `⊢ : R ∈ 1 → 1 . ≡ . D'R⃗ ⊂ 1 ∪ ι'Λ . D'R⃖ ⊂ 1 ∪ ι'Λ` [✱70·16] With 1 for α and β. R has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star71_152_without_given`). -/
theorem q71_152 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ 𝟏ₖ ∪ₖ κ)
      (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ 𝟏ₖ ∪ₖ κ))) := q70_16 hR 𝟏ₖ 𝟏ₖ
end Given

/-! ## ✱71·16 to ✱71·168 -/
/-- `E!R̆'x . ≡ . R⃖'x ∈ 1`, for the class that R⃖'x is, and any R and x: ✱53·3 for R̆. -/
theorem qrelataOne [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) :
    QThm S (iff (symE (R̆ₖ ʻₖ x)) (symRelCls R x ∈ₖ 𝟏ₖ)) :=
  qiffTrans (qreferentsOne R̆ₖ x) (QThm.mp (qrefConv R x) (qextMem 𝟏ₖ _ _))
section Exist
variable (R : Sym V (.rel k l))
/-- ✱71·16 `⊢ : R ∈ 1 → Cls . ≡ . E!!R''ᗡ'R`. PM's Dem., within the scope of ᗡ'R. -/
theorem q71_16 [Reducibility S] :
    QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => E‼ₖ R ʻʻ γ)) :=
  qiffTrans (q71_1 R) (qdescIff _ fun φ => qiffTrans ((qrelReferents R).allImg (Arg.app _ φ) (qextMem 𝟏ₖ))
    (q10_11_271 fun _ => QThm.mp (qiffSymm (qreferentsOne R _)) (QL.t4_85 _ _ _)))
/-- ✱71·161 `⊢ : R ∈ Cls → 1 . ≡ . E!!R̆''D'R`. The lines of ✱71·16, with D'R, R⃖ and R̆ for ᗡ'R, R⃗ and R
    (`qrelataOne`). -/
theorem q71_161 [Reducibility S] :
    QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => E‼ₖ R̆ₖ ʻʻ γ)) :=
  qiffTrans (q71_101 R) (qdescIff _ fun φ => qiffTrans ((qrelRelata R).allImg (Arg.app _ φ) (qextMem 𝟏ₖ))
    (q10_11_271 fun _ => QThm.mp (qiffSymm (qrelataOne R _)) (QL.t4_85 _ _ _)))
/-- ✱71·162 `⊢ : R ∈ 1 → 1 . ≡ . E!!R''ᗡ'R . E!!R̆''D'R`. ✱71·16 and ✱71·161, by ✱71·103. -/
theorem q71_162 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => E‼ₖ R ʻʻ γ) (symDesc (𝐃ₖ ʻₖ R) fun γ => E‼ₖ R̆ₖ ʻʻ γ))) :=
  qiffTrans (q71_103 R) (qandIffCongr (q71_16 R) (q71_161 R))
end Exist
/-- `E!!A''C . ≡ : Y ∈ C . ≡_Y . E!A'Y`, if E!A'Y implies Y ∈ C at every value of the apparent variable Y: line (1) of
    ✱71·163. -/
theorem qexistsAll {A : Sym V (.rel m l)} {C : Sym V (.cls l)}
    (h : ∀ θ, QThm S (imp (symE (A ʻₖ Arg.app l θ)) (Arg.app l θ ∈ₖ C))) :
    QThm S (iff (E‼ₖ A ʻʻ C) (symAll fun Y => iff (Y ∈ₖ C) (symE (A ʻₖ Y)))) :=
  q10_11_271 fun θ => qiffI (QThm.mp (h θ) (QL.t3_21 _ _)) (QL.t3_26 _ _)
/-- `E!R̆'x . ⊃ . x ∈ D'R`, for the class that D'R is, and any R and x (✱33·43 for R̆). -/
theorem qconvValueDom [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) :
    QThm S (imp (symE (R̆ₖ ʻₖ x)) (x ∈ₖ symDomCls R)) :=
  qsyl (qsym33_43 R̆ₖ x) (qiffMpr (QThm.mp (qsym33_21 R) (qextMemCls x _ _)))
section Exist2
variable {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
include hR
/-- ✱71·163 `⊢ :. R ∈ 1 → Cls . ≡ : y ∈ ᗡ'R . ≡_y . E!R'y`. PM's Dem.; line (1) is `qexistsAll`, for the class that
    ᗡ'R is. R has the premise that some φ! gives it, which PM does not print (`not_qthm_star71_163_without_given`). -/
theorem q71_163 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => iff (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symE (R ʻₖ y)))) :=
  qiffTrans (q71_16 R) (qiffTrans ((qrelCdom.is hR).at (qextImgE R)) (qiffTrans (qexistsAll fun _ => qsym33_43 R _)
    (q10_11_271 fun _ => QThm.mp (qiffSymm (qinCdom R _)) (QL.t4_86 _ _ _))))
/-- ✱71·164 `⊢ :. R ∈ Cls → 1 . ≡ : x ∈ D'R . ≡_x . E!R̆'x`. The lines of ✱71·163, from ✱71·161. R has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star71_164_without_given`). -/
theorem q71_164 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun x => iff (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symE (R̆ₖ ʻₖ x)))) :=
  qiffTrans (q71_161 R) (qiffTrans ((qrelDom.is hR).at (qextImgE R̆ₖ))
      (qiffTrans (qexistsAll fun _ => qconvValueDom R _)
    (q10_11_271 fun _ => QThm.mp (qiffSymm (qinDom R _)) (QL.t4_86 _ _ _))))
/-- ✱71·165 `⊢ :. R ∈ 1 → 1 . ≡ : y ∈ ᗡ'R . ≡_y . E!R'y : x ∈ D'R . ≡_x . E!R̆'x`. ✱71·163 and ✱71·164, by ✱71·103. R
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star71_165_without_given`). -/
theorem q71_165 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symAll fun y => iff (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symE (R ʻₖ y)))
      (symAll fun x => iff (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symE (R̆ₖ ʻₖ x))))) :=
  qiffTrans (q71_103 R) (qandIffCongr (q71_163 hR) (q71_164 hR))
end Exist2
section Exist3
variable (R : Sym V (.rel k l))
/-- ✱71·166 `⊢ : (y) . E!R'y . ⊃ . R ∈ 1 → Cls`. PM's Dem. The conclusion is about ᗡ'R and asserts that some φ! gives
    R; so does the hypothesis (`qgivenAll`), so that nothing is asked of R. -/
theorem q71_166 [Reducibility S] : QThm S (imp (symAll fun y => symE (R ʻₖ y)) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qsyl (qcdomPut (qgivenAll R fun _ θ => qsyl (q10_1 _ θ) (qvalueGivenRel R _)) (qextImgE R)
    (q10_11_27 fun _ => QL.t2_02 _ _)) (qiffMpr (q71_16 R))
/-- ✱71·167 `⊢ : (x) . E!R̆'x . ⊃ . R ∈ Cls → 1`. The lines of ✱71·166, from ✱71·161. Nothing is asked of R. -/
theorem q71_167 [Reducibility S] : QThm S (imp (symAll fun x => symE (R̆ₖ ʻₖ x)) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl (qdomPut (qgivenAll R fun φ _ => qsyl (q10_1 _ φ)
      (qsyl (qconvValueDom R _) (qsyl (qiffMpr (qinDom R _)) (qdomGiven R _))))
    (qextImgE R̆ₖ) (q10_11_27 fun _ => QL.t2_02 _ _)) (qiffMpr (q71_161 R))
/-- ✱71·168 `⊢ :. (y) . E!R'y : (x) . E!R̆'x : ⊃ . R ∈ 1 → 1`. ✱71·166 and ✱71·167, by ✱71·103. -/
theorem q71_168 [Reducibility S] : QThm S
    (imp (QF.and (symAll fun y => symE (R ʻₖ y)) (symAll fun x => symE (R̆ₖ ʻₖ x)))
    (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qsyl (qandMono (q71_166 R) (q71_167 R)) (qiffMpr (q71_103 R))
end Exist3

/-! ## ✱71·17 to ✱71·192 -/
section Unique
variable {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
include hR
/-- ✱71·17 `⊢ :. R ∈ 1 → Cls . ≡ : xRz . yRz . ⊃_{x,y,z} . x = y`. PM's Dem., with ✱52·4 for the class that R⃗'z is. R
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star71_17_without_given`). -/
theorem q71_17 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun x => symAll fun y => symAll fun z => imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y))) :=
  qiffTrans (q71_12 hR) (qiffTrans (q10_11_271 fun ζ =>
    let z := Arg.app (V := V) l ζ
    have g := (qkfunReferents (S := S) R).1 z
    qiffTrans (((qrelReferents R).is ((Arg.isKind l).red_p ζ)).at
        (Kind.ext_desc _ fun μ => qextMem (𝟏ₖ ∪ₖ Arg.app _ μ)))
      (qiffTrans (q52_4 g) (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp
        (qandIffCongr (qmemReferents R _ z) (qmemReferents R _ z)) (QL.t4_84 _ _ _))))
    (q11_21 fun ζ ξ η => imp (QF.and (symHolds (Arg.app k ξ) R (Arg.app l ζ))
        (symHolds (Arg.app k η) R (Arg.app l ζ)))
      (Arg.app k ξ =ₖ Arg.app k η)))
/-- ✱71·171 `⊢ :. R ∈ Cls → 1 . ≡ : xRy . xRz . ⊃_{x,y,z} . y = z`. The lines of ✱71·17, from ✱71·121. R has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star71_171_without_given`). -/
theorem q71_171 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun x => symAll fun y => symAll fun z => imp (QF.and (symHolds x R y) (symHolds x R z)) (y =ₖ z))) :=
  qiffTrans (q71_121 hR) (q10_11_271 fun ξ =>
    let x := Arg.app (V := V) k ξ
    have g := (qkfunRelata (S := S) R).1 x
    qiffTrans (((qrelRelata R).is ((Arg.isKind k).red_p ξ)).at (Kind.ext_desc _ fun μ => qextMem (𝟏ₖ ∪ₖ Arg.app _ μ)))
      (qiffTrans (q52_4 g) (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp
        (qandIffCongr (qmemRelata R x _) (qmemRelata R x _)) (QL.t4_84 _ _ _))))
/-- ✱71·172 `⊢ :. R ∈ 1 → 1 . ≡ : xRz . yRz . ⊃_{x,y,z} . x = y : xRy . xRz . ⊃_{x,y,z} . y = z`. ✱71·17 and ✱71·171,
    by ✱71·103. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star71_172_without_given`). -/
theorem q71_172 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and
    (symAll fun x => symAll fun y => symAll fun z => imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y))
    (symAll fun x => symAll fun y => symAll fun z => imp (QF.and (symHolds x R y) (symHolds x R z)) (y =ₖ z)))) :=
  qiffTrans (q71_103 R) (qandIffCongr (q71_17 hR) (q71_171 hR))
end Unique
namespace QF
/-- The right member of ✱71·17: `xRz . yRz . ⊃_{x,y,z} . x = y`. -/
@[reducible] def symUniqL (R : Sym V (.rel k l)) : QF V :=
  symAll fun x => symAll fun y => symAll fun z => imp (QF.and (symHolds x R z) (symHolds y R z)) (symEq x y)
/-- The right member of ✱71·171: `xRy . xRz . ⊃_{x,y,z} . y = z`. -/
@[reducible] def symUniqR (R : Sym V (.rel k l)) : QF V :=
  symAll fun x => symAll fun y => symAll fun z => imp (QF.and (symHolds x R y) (symHolds x R z)) (symEq y z)
end QF
section Unique2
variable {H : QF V} {R : Sym V (.rel k l)}
/-- The right member of ✱71·17 is extensional in R, -/
theorem qextUniqL [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) (symUniqL : Sym V (.rel k l) → QF V) :=
  Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_imp
    (Kind.ext_and (qextHoldsAny _ _) (qextHoldsAny _ _)) (Kind.ext_const _)
/-- and so is that of ✱71·171. -/
theorem qextUniqR [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) (symUniqR : Sym V (.rel k l) → QF V) :=
  Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_imp
    (Kind.ext_and (qextHoldsAny _ _) (qextHoldsAny _ _)) (Kind.ext_const _)
/-- ✱71·17 under H, if H implies that a predicative function gives R, -/
theorem qoneUnder [Reducibility S] (hR : QThm S (imp H (symGiven R))) : QThm S
    (imp H (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symUniqL R))) :=
  qsyl hR (qgivenImp (G := fun R => iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symUniqL R)) (Kind.ext_iff (qextMem _) qextUniqL)
    (fun _ => q71_17 ((Arg.isKind _).red_p _)) R)
/-- and ✱71·171, likewise. -/
theorem qoneUnderR [Reducibility S] (hR : QThm S (imp H (symGiven R))) : QThm S
    (imp H (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symUniqR R))) :=
  qsyl hR (qgivenImp (G := fun R => iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symUniqR R)) (Kind.ext_iff (qextMem _) qextUniqR)
    (fun _ => q71_171 ((Arg.isKind _).red_p _)) R)
/-- From R ∈ 1 → Cls under H, the right member of ✱71·17 under H: R ∈ 1 → Cls asserts that a predicative function
    gives R. -/
theorem qoneGives [Reducibility S] (h : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) : QThm S (imp H (symUniqL R)) :=
  qmpIff h (qoneUnder (qsyl h (qmemGiven R _)))
/-- From R ∈ Cls → 1 under H, the right member of ✱71·171 under H. -/
theorem qoneGivesR [Reducibility S] (h : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) : QThm S (imp H (symUniqR R)) :=
  qmpIff h (qoneUnderR (qsyl h (qmemGiven R _)))
/-- `xRz . yRz . ⊃ . x = y` for any x, y and z, from the right member of ✱71·17. -/
theorem quniqAny [Reducibility S] (R : Sym V (.rel k l)) (x y : Sym V k) (z : Sym V l) :
    QThm S (imp (symUniqL R) (imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y))) :=
  let K := QF.and (symUniqL R) (QF.and (symHolds x R z) (symHolds y R z))
  have gx : QThm S (imp K (symGiven x)) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (qholdsGiven x R z) (QL.t3_26 _ _))
  have gz : QThm S (imp K (symGiven z)) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (qholdsGiven x R z) (QL.t3_27 _ _))
  have gy : QThm S (imp K (symGiven y)) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qsyl (qholdsGiven y R z) (QL.t3_26 _ _))
  have hk := Arg.isKind (S := S) (V := V) k
  have a := qimpMpH (QL.t3_26 _ _) (qallUnder (G := fun x => symAll fun y => symAll fun z =>
    imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y)) (Kind.ext_all fun _ => Kind.ext_all fun _ => Kind.ext_imp
      (Kind.ext_and (qextHoldsL R _) (Kind.ext_const _)) (Kind.ext_eqL hk _)) gx)
  have b := qimpMpH a (qallUnder (G := fun y => symAll fun z =>
    imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y)) (Kind.ext_all fun _ => Kind.ext_imp
      (Kind.ext_and (Kind.ext_const _) (qextHoldsL R _)) (Kind.ext_eqR hk _)) gy)
  have c := qimpMpH b (qallUnder (G := fun z =>
    imp (QF.and (symHolds x R z) (symHolds y R z)) (x =ₖ y)) (Kind.ext_imp
      (Kind.ext_and (qextHoldsR R _) (qextHoldsR R _)) (Kind.ext_const _)) gz)
  QThm.mp (qimpMpH (QL.t3_27 _ _) c) (QL.t3_3 _ _ _)
end Unique2
/-- `∃!(α ∩ β) . ≡ . (∃x) . Fx . Gx`, if x ∈ α is equivalent to Fx, and x ∈ β to Gx, at every value of the apparent
    variable x (✱22·33). -/
theorem qmeetEx [Reducibility S] (α β : Sym V (.cls k)) {F G : V k.ty → QF V}
    (hF : ∀ φ, QThm S (iff (Arg.app k φ ∈ₖ α) (F φ))) (hG : ∀ φ, QThm S (iff (Arg.app k φ ∈ₖ β) (G φ))) :
    QThm S (iff (∃!ₖ α ∩ₖ β) (ex fun φ => QF.and (F φ) (G φ))) :=
  q10_11_281 fun φ => qiffTrans (qsym22_33 α β _) (qandIffCongr (hF φ) (hG φ))
/-- ✱71·18 `⊢ :. R ∈ 1 → Cls . ≡ : ∃!R⃖'x ∩ R⃖'y . ⊃_{x,y} . x = y`. PM's Dem., from ✱71·17 back; ✱22·33 is used in
    `qmeetEx`, and ✱32·181 for the class that R⃖'x is (`qmemRelata`). R has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star71_18_without_given`). -/
theorem q71_18 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun x => symAll fun y => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ y) fun δ => ∃!ₖ γ ∩ₖ δ)
        (x =ₖ y))) :=
  qiffTrans (q71_17 hR) (q10_11_271 fun φ => q10_11_271 fun θ =>
    have g := fun φ => (qrelRelata R).is ((Arg.isKind (S := S) k).red_p φ)
    qiffTrans (q10_23 _ _) (QThm.mp (qiffSymm (qiffTrans ((g φ).at2 (g θ) (fun δ => (qmapInterL δ).ext qextNonempty)
      qextNonemptyInter) (qmeetEx _ _ (fun _ => qmemRelata R _ _) fun _ => qmemRelata R _ _))) (QL.t4_84 _ _ _)))
/-- ✱71·181 `⊢ :. R ∈ Cls → 1 . ≡ : ∃!R⃗'y ∩ R⃗'z . ⊃_{y,z} . y = z`. The lines of ✱71·18, from ✱71·171. R has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star71_181_without_given`). -/
theorem q71_181 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun y => symAll fun z => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (R⃗ₖ ʻₖ z) fun δ => ∃!ₖ γ ∩ₖ δ)
        (y =ₖ z))) :=
  qiffTrans (q71_171 hR) (qiffTrans (q11_21 fun ξ φ θ => imp (QF.and (symHolds (Arg.app k ξ) R (Arg.app l φ))
      (symHolds (Arg.app k ξ) R (Arg.app l θ))) (Arg.app l φ =ₖ Arg.app l θ)) (q10_11_271 fun φ => q10_11_271 fun θ =>
    have g := fun φ => (qrelReferents R).is ((Arg.isKind (S := S) l).red_p φ)
    qiffTrans (q10_23 _ _) (QThm.mp (qiffSymm (qiffTrans ((g φ).at2 (g θ) (fun δ => (qmapInterL δ).ext qextNonempty)
      qextNonemptyInter) (qmeetEx _ _ (fun _ => qmemReferents R _ _) fun _ => qmemReferents R _ _)))
          (QL.t4_84 _ _ _))))
/-- ✱71·182 `⊢ :: R ∈ 1 → 1 . ≡ :. ∃!R⃖'x ∩ R⃖'y . ∨ . ∃!R⃗'x ∩ R⃗'y : ⊃_{x,y} . x = y`. ✱71·18 and ✱71·181 joined by
    ✱4·77. R relates things of one kind, since x stands on both sides of it. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star71_182_without_given`). -/
theorem q71_182 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun x => symAll fun y => imp (.or (symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ y) fun δ => ∃!ₖ γ ∩ₖ δ)
      (symDesc (R⃗ₖ ʻₖ x) fun γ => symDesc (R⃗ₖ ʻₖ y) fun δ => ∃!ₖ γ ∩ₖ δ)) (x =ₖ y))) :=
  qiffTrans (q71_103 R) (qiffTrans (qandIffCongr (q71_18 hR) (q71_181 hR)) (qiffTrans (q11_31 _ _)
    (q10_11_271 fun _ => q10_11_271 fun _ => QL.t4_77 _ _ _)))
/-- `R | T = I ↾ D . ≡ : xRz . yRz . ⊃_{x,y,z} . x = y`, if zTx and xRz are equivalent, and x ∈ D and (∃z) . xRz, at
    every value of the apparent variables: the lines of ✱71·19, in which T is R̆ and D is D'R. -/
theorem qprodSelf [Reducibility S] {R : Sym V (.rel k l)} {T : Sym V (.rel l k)} {D : Sym V (.cls k)}
    (hT : ∀ φ θ, QThm S (iff (symHolds (Arg.app l θ) T (Arg.app k φ)) (symHolds (Arg.app k φ) R (Arg.app l θ))))
    (hD : ∀ φ, QThm S (iff (Arg.app k φ ∈ₖ D) (symEx fun z => symHolds (Arg.app k φ) R z))) :
    QThm S (iff (R ❘ₖ T =ₖ 𝐈ₖ ↾ₖ D) (symUniqL R)) :=
  qiffTrans (qsym21_43 (qgivenRProd R T) (qgivenLimCdom 𝐈ₖ D)) (q10_11_271 fun φ => q10_11_271 fun θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) k θ
    let A := symEx fun z => QF.and (symHolds x R z) (symHolds y R z)
    have a : QThm S (iff (symHolds x (R ❘ₖ T) y) A) := qiffTrans (qsym34_1 R T x y)
        (q10_11_281 fun _ => qandCongrR _ (hT _ _))
    have b : QThm S (iff (symHolds x (𝐈ₖ ↾ₖ D) y) (QF.and (x =ₖ y) A)) :=
      qiffTrans (qsym35_101 𝐈ₖ D x y) (qiffTrans (qandIffCongr (q50_1 x y) (hD θ)) (QThm.mp (Kind.qimpEx fun ζ =>
        qiffUnder (QThm.mp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (qsyl (qextHoldsL R (Arg.app l ζ) x y) (QL.t3_27 _ _)))
            (QL.t3_27 _ _))
          (qsyl (qcomp (qimpMpH (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _)) (QL.t2_08 _))) (QL.t3_3 _ _ _))
          (qput (QL.t3_27 _ _))) (qiffMp (QL.t5_32 _ _ _))))
    qiffTrans (qiffIffCongr a b) (qiffTrans (qiffTrans (QThm.mp (QL.t4_3 _ _) (qiffCongrRImp _ _ _))
        (qiffSymm (QL.t4_71 _ _)))
      (qiffSymm (q10_23 _ _))))
/-- The right member of ✱71·17 for R̆ is equivalent to that of ✱71·171 for R, for any R. -/
theorem quniqConv [Reducibility S] (R : Sym V (.rel k l)) : QThm S (iff (symUniqL R̆ₖ) (symUniqR R)) :=
  qiffTrans (q10_11_271 fun _ => q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp
    (qandIffCongr (qsym31_11 R _ _) (qsym31_11 R _ _)) (QL.t4_84 _ _ _)) (qiffSymm (q11_21 fun ξ φ θ => imp (QF.and
      (symHolds (Arg.app k ξ) R (Arg.app l φ)) (symHolds (Arg.app k ξ) R (Arg.app l θ)))
          (Arg.app l φ =ₖ Arg.app l θ)))
section Squares
variable (R : Sym V (.rel k l))
/-- P = I ↾ γ is extensional in γ. -/
theorem qextProdIdent [Reducibility S] (P : Sym V (.rel k k)) :
    Kind.Ext S (Arg.el (.cls k)) fun γ => P =ₖ 𝐈ₖ ↾ₖ γ := qkfunLimIdent.ext (Kind.ext_eqR (Arg.isKind _) P)
/-- ✱71·19 `⊢ : R ∈ 1 → Cls . ≡ . R | R̆ = I ↾ D'R`. PM's Dem. (`qprodSelf`), under the condition that some φ! gives
    R, which each member implies. -/
theorem q71_19 [Reducibility S] :
    QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R ❘ₖ R̆ₖ =ₖ 𝐈ₖ ↾ₖ γ)) :=
  qiffOfBoth (qmemGiven R _) (qdomGiven R _) (qimpIffTrans (qoneUnder (QL.t2_08 _)) (qimpIffSymm
    (qimpIffTransR (qrelDom.atUnder (QL.t2_08 _) (qextProdIdent _))
      (qprodSelf (fun _ _ => qsym31_11 R _ _) fun _ => qsym33_13 R _))))
/-- ✱71·191 `⊢ : R ∈ Cls → 1 . ≡ . R̆ | R = I ↾ ᗡ'R`. The lines of ✱71·19 for R̆. -/
theorem q71_191 [Reducibility S] :
    QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => R̆ₖ ❘ₖ R =ₖ 𝐈ₖ ↾ₖ γ)) :=
  qiffOfBoth (qmemGiven R _) (qcdomGiven R _) (qimpIffTrans (qoneUnderR (QL.t2_08 _)) (qimpIffSymm
    (qimpIffTransR (qrelCdom.atUnder (QL.t2_08 _) (qextProdIdent _))
      (qiffTrans (qprodSelf (R := R̆ₖ) (fun _ _ => qiffSymm (qsym31_11 R _ _)) fun φ => qiffTrans
          (qsym33_131 R (Arg.app l φ))
        (q10_11_281 fun _ => qiffSymm (qsym31_11 R _ (Arg.app l φ)))) (quniqConv R)))))
/-- ✱71·192 `⊢ : R ∈ 1 → 1 . ≡ . R | R̆ = I ↾ D'R . R̆ | R = I ↾ ᗡ'R`. ✱71·19 and ✱71·191, by ✱71·103. -/
theorem q71_192 [Reducibility S] : QThm S
    (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => R ❘ₖ R̆ₖ =ₖ 𝐈ₖ ↾ₖ γ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => R̆ₖ ❘ₖ R =ₖ 𝐈ₖ ↾ₖ γ))) := qiffTrans (q71_103 R) (qandIffCongr (q71_19 R) (q71_191 R))
end Squares

/-! ## ✱71·2 to ✱71·235 -/
/-- ✱71·2 `⊢ . Cls → 1 = Cnv''(1 → Cls) . 1 → Cls = Cnv''(Cls → 1) . 1 → 1 = Cnv''(1 → 1)` [✱70·22] The hint, three
    times. -/
theorem q71_2 [Reducibility S] : QThm S (QF.and (QF.and
    ((𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ : Sym V (.cls (.rel l k))) =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
        ((𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ : Sym V (.cls (.rel l k))) =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    ((𝟏ₖ ⟶ₖ 𝟏ₖ : Sym V (.cls (.rel l k))) =ₖ 𝐂𝐧𝐯ₖ ʻʻₖ (𝟏ₖ ⟶ₖ 𝟏ₖ))) := qandI (qandI (q70_22 _ _) (q70_22 _ _))
        (q70_22 _ _)
section Converse
variable {R : Sym V (.rel k l)}
/-- R̆ ∈ β → α under H, from R ∈ α → β under H. -/
theorem qconvOne [Reducibility S] {H : QF V} (α : Sym V (.cls (.cls k))) (β : Sym V (.cls (.cls l)))
    (h : QThm S (imp H (R ∈ₖ α ⟶ₖ β))) : QThm S (imp H (R̆ₖ ∈ₖ β ⟶ₖ α)) :=
  qmprIff h (qsidedConv α β (qsyl h (qmemGiven R _)))
variable (hR : QThm S (symGiven R))
include hR
/-- ✱71·21 `⊢ : R ∈ 1 → Cls . ≡ . R̆ ∈ Cls → 1`. By `qsidedConv`, `R̆ ∈ β → α . ≡ . R ∈ α → β`, with 1 and Cls. PM
    goes by ✱71·2 with ✱37·62. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star71_21_without_given`). -/
theorem q71_21 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qiffSymm (QThm.mp hR (qsidedConv 𝟏ₖ 𝐂𝐥𝐬ₖ (QL.t2_08 _)))
/-- ✱71·211 `⊢ : R ∈ Cls → 1 . ≡ . R̆ ∈ 1 → Cls`. As ✱71·21, with Cls and 1. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star71_211_without_given`). -/
theorem q71_211 [Reducibility S] : QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qiffSymm (QThm.mp hR (qsidedConv 𝐂𝐥𝐬ₖ 𝟏ₖ (QL.t2_08 _)))
/-- ✱71·212 `⊢ : R ∈ 1 → 1 . ≡ . R̆ ∈ 1 → 1`. As ✱71·21, with 1 and 1. R has the premise that some φ! gives it, which
    PM does not print (`not_qthm_star71_212_without_given`). -/
theorem q71_212 [Reducibility S] : QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qiffSymm (QThm.mp hR (qsidedConv 𝟏ₖ 𝟏ₖ (QL.t2_08 _)))
end Converse
section Sub
variable {H : QF V} {R T : Sym V (.rel k l)}
/-- S ∈ 1 → Cls under H, from R ∈ 1 → Cls and S ⪽ R under H, if H implies that a predicative function gives S: PM's
    lines of ✱71·22. -/
theorem qoneClsSub [Reducibility S] (hT : QThm S (imp H (symGiven T))) (h1 : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (h2 : QThm S (imp H (T ⪽ₖ R))) : QThm S (imp H (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun ζ =>
    have s := fun φ => qsyl h2 (qsyl (q10_1 _ φ) (q10_1 (fun ζ => imp (symHolds (Arg.app k φ) T (Arg.app l ζ))
      (symHolds (Arg.app k φ) R (Arg.app l ζ))) ζ))
    qimpImpTrans (qsyl (qcomp (s φ) (s θ)) (QL.t3_47 _ _ _ _)) (qsyl (qoneGives h1) (quniqAny R _ _ _)))
        (qoneUnder hT)
/-- The same with Cls → 1 for 1 → Cls: the lines of ✱71·221. -/
theorem qoneClsSubR [Reducibility S] (hT : QThm S (imp H (symGiven T))) (h1 : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (h2 : QThm S (imp H (T ⪽ₖ R))) : QThm S (imp H (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qmprIff (q10_11_21 fun ζ => q10_11_21 fun φ => q10_11_21 fun θ =>
    have s := fun φ => qsyl h2 (qsyl (q10_1 _ ζ) (q10_1 (fun φ => imp (symHolds (Arg.app k ζ) T (Arg.app l φ))
      (symHolds (Arg.app k ζ) R (Arg.app l φ))) φ))
    qimpImpTrans (qsyl (qcomp (s φ) (s θ)) (QL.t3_47 _ _ _ _))
        (qsyl (qoneGivesR h1) (qsyl (q10_1 _ ζ) (qsyl (q10_1 _ φ) (q10_1 _ θ)))))
    (qoneUnderR hT)
/-- R ∈ 1 → 1 under H, from R ∈ 1 → Cls and R ∈ Cls → 1 under H (✱71·103). -/
theorem qoneBoth [Reducibility S] {R : Sym V (.rel k l)} (h1 : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (h2 : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qsyl (qcomp h1 h2)
        (qiffMpr (q71_103 R))
/-- R ∈ 1 → Cls under H, from R ∈ 1 → 1 under H, -/
theorem qoneL [Reducibility S] {R : Sym V (.rel k l)} (h : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) : QThm S
    (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qsyl h (qsyl (qiffMp (q71_103 R)) (QL.t3_26 _ _))
/-- and R ∈ Cls → 1 likewise. -/
theorem qoneR [Reducibility S] {R : Sym V (.rel k l)} (h : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) : QThm S
    (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl h (qsyl (qiffMp (q71_103 R)) (QL.t3_27 _ _))
end Sub
section Sub2
variable (R : Sym V (.rel k l)) {T : Sym V (.rel k l)} (hT : QThm S (symGiven T))
include hT
/-- ✱71·22 `⊢ : R ∈ 1 → Cls . S ⪽ R . ⊃ . S ∈ 1 → Cls`. PM's Dem. (`qoneClsSub`). S, `T` in Lean, has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star71_22_without_given`). -/
theorem q71_22 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qoneClsSub (qput hT) (QL.t3_26 _ _) (QL.t3_27 _ _)
/-- ✱71·221 `⊢ : R ∈ Cls → 1 . S ⪽ R . ⊃ . S ∈ Cls → 1`. The lines of ✱71·22, from ✱71·171. S, `T` in Lean, has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star71_221_without_given`). -/
theorem q71_221 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qoneClsSubR (qput hT) (QL.t3_26 _ _) (QL.t3_27 _ _)
/-- ✱71·222 `⊢ : R ∈ 1 → 1 . S ⪽ R . ⊃ . S ∈ 1 → 1`. ✱71·22 and ✱71·221, by ✱71·103. S, `T` in Lean, has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star71_222_without_given`). -/
theorem q71_222 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qoneBoth (qoneClsSub (qput hT) (qoneL (QL.t3_26 _ _)) (QL.t3_27 _ _))
      (qoneClsSubR (qput hT) (qoneR (QL.t3_26 _ _)) (QL.t3_27 _ _))
end Sub2
section Sub3
variable (R : Sym V (.rel k l))
/-- `R ∈ κ . ⊃ . Rl'R ⊂ κ`, if `R ∈ κ . S ⪽ R . ⊃ . S ∈ κ` is proved at every value of the apparent variable S. -/
theorem qrlSub [Reducibility S] (κ : Sym V (.cls (.rel k l)))
    (h : ∀ φ, QThm S (imp (QF.and (R ∈ₖ κ) (Arg.app _ φ ⪽ₖ R)) (Arg.app _ φ ∈ₖ κ))) :
    QThm S (imp (R ∈ₖ κ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun μ => μ ⊂ₖ κ)) :=
  qmprIff (q10_11_21 fun φ => QThm.mp (qsyl (qandR (qiffMp (qrelRl.partAt R φ))) (h φ)) (QL.t3_3 _ _ _))
    (qrelRl.atUnder (qmemGiven R κ) (qextSubL κ))
/-- ✱71·223 `⊢ : R ∈ 1 → Cls . ⊃ . Rl'R ⊂ 1 → Cls` [✱71·22 . ✱61·2] The hint, ✱61·2 being used for each value of the
    apparent variable S (`qrlSub`). -/
theorem q71_223 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun μ => μ ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qrlSub R _ fun _ => q71_22 R ((Arg.isKind _).red_p _)
/-- ✱71·224 `⊢ : R ∈ Cls → 1 . ⊃ . Rl'R ⊂ Cls → 1`. As ✱71·223, from ✱71·221. -/
theorem q71_224 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun μ => μ ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qrlSub R _ fun _ => q71_221 R ((Arg.isKind _).red_p _)
/-- ✱71·225 `⊢ : R ∈ 1 → 1 . ⊃ . Rl'R ⊂ 1 → 1`. As ✱71·223, from ✱71·222. -/
theorem q71_225 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun μ => μ ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qrlSub R _ fun _ => q71_222 R ((Arg.isKind _).red_p _)
/-- `p . ⊃ . r`, if `p . q . ⊃ . r` and q are proved. Here q is a proposition T ⪽ R. -/
theorem qsubIn {A B C : QF V} (h : QThm S (imp (QF.and A B) C)) (b : QThm S B) : QThm S (imp A C) :=
  qsyl (qcomp (QL.t2_08 _) (qput b)) h
variable (T : Sym V (.rel k l))
/-- ✱71·23 `⊢ : R ∈ 1 → Cls . ⊃ . R ∩̇ S ∈ 1 → Cls` [✱71·22 . ✱23·43] The hint. A predicative function gives R ∩̇ S
    whatever S is, so that nothing is asked here. -/
theorem q71_23 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ∩̇ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qsubIn (q71_22 R (qgivenRInter R T)) (qsym23_43 R T)
/-- ✱71·231 `⊢ : R ∈ Cls → 1 . ⊃ . R ∩̇ S ∈ Cls → 1`. As ✱71·23, from ✱71·221. -/
theorem q71_231 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∩̇ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsubIn (q71_221 R (qgivenRInter R T)) (qsym23_43 R T)
/-- ✱71·232 `⊢ : R ∈ 1 → 1 . ⊃ . R ∩̇ S ∈ 1 → 1`. As ✱71·23, from ✱71·222. -/
theorem q71_232 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ∩̇ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qsubIn (q71_222 R (qgivenRInter R T)) (qsym23_43 R T)
end Sub3
section Sub4
variable (R : Sym V (.rel k l)) (T : Sym V (.rel l k))
/-- ✱71·233 `⊢ : R, S ∈ 1 → Cls . ⊃ . R ∩̇ S̆ ∈ 1 → 1`. PM's Dem.; S̆ ∈ Cls → 1 is had by `qconvOne`, and for its
    citation of ✱71·231 R ∩̇ S̆ ⪽ S̆ is used. -/
theorem q71_233 [Reducibility S] :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (R ∩̇ₖ T̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qoneBoth (qsyl (QL.t3_26 _ _) (q71_23 R T̆ₖ)) (qoneClsSubR (qput (qgivenRInter R T̆ₖ))
    (qconvOne 𝟏ₖ 𝐂𝐥𝐬ₖ (QL.t3_27 _ _)) (qput (qinterSubR R T̆ₖ)))
/-- ✱71·234 `⊢ : R, S ∈ Cls → 1 . ⊃ . R ∩̇ S̆ ∈ 1 → 1`. The lines of ✱71·233, with 1 → Cls and Cls → 1 exchanged. -/
theorem q71_234 [Reducibility S] :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (R ∩̇ₖ T̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qoneBoth (qoneClsSub (qput (qgivenRInter R T̆ₖ)) (qconvOne 𝐂𝐥𝐬ₖ 𝟏ₖ (QL.t3_27 _ _)) (qput (qinterSubR R T̆ₖ)))
    (qsyl (QL.t3_26 _ _) (q71_231 R T̆ₖ))
/-- ✱71·235 `⊢ : R ∈ 1 → Cls . S ∈ Cls → 1 . ⊃ . R ∩̇ S ∈ 1 → 1`. The lines of ✱71·233, with S for S̆. -/
theorem q71_235 [Reducibility S] (T : Sym V (.rel k l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (R ∩̇ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qoneBoth (qsyl (QL.t3_26 _ _) (q71_23 R T))
      (qoneClsSubR (qput (qgivenRInter R T)) (QL.t3_27 _ _) (qput (qinterSubR R T)))
end Sub4

/-! ## ✱71·24 to ✱71·29 -/
section Sums
variable (R T : Sym V (.rel k l))
/-- ✱71·24 `⊢ : R, S ∈ 1 → Cls . ᗡ'R ∩ ᗡ'S = Λ . ⊃ . R ⊍ S ∈ 1 → Cls` [✱70·54] The hint, with the factors of the
    hypothesis exchanged. -/
theorem q71_24 [Reducibility S] : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
    (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)) (R ⊍ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qsyl (QL.t3_22 _ _) (q70_54 𝟏ₖ R T)
/-- ✱71·241 `⊢ : R, S ∈ Cls → 1 . D'R ∩ D'S = Λ . ⊃ . R ⊍ S ∈ Cls → 1` [✱70·55] The hint, with the factors of the
    hypothesis exchanged. -/
theorem q71_241 [Reducibility S] : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)) (R ⊍ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl (QL.t3_22 _ _) (q70_55 𝟏ₖ R T)
/-- ✱71·242 `⊢ : R, S ∈ 1 → 1 . D'R ∩ D'S = Λ . ᗡ'R ∩ ᗡ'S = Λ . ⊃ . R ⊍ S ∈ 1 → 1` [✱70·56] The hint, with the factors
    of the hypothesis in another order. -/
theorem q71_242 [Reducibility S] : QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
    (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ))
    (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)) (R ⊍ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl (qiffMp (qiffTrans (QL.t4_32 _ _ _) (QL.t4_3 _ _))) (q70_56 𝟏ₖ 𝟏ₖ R T)
/-- ✱71·243 `⊢ : R, S ∈ 1 → 1 . C'R ∩ C'S = Λ . ⊃ . R ⊍ S ∈ 1 → 1` [✱70·57] The hint, with the factors of the
    hypothesis exchanged. C'R asks that R relate things of one kind. -/
theorem q71_243 [Reducibility S] (R T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (𝐂ₖ ʻₖ R) fun γ => symDesc (𝐂ₖ ʻₖ T) fun δ => γ ∩ₖ δ =ₖ Λₖ)) (R ⊍ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl (QL.t3_22 _ _) (q70_57 𝟏ₖ 𝟏ₖ R T)
/-- `a ∨ b . c ∨ d . ⊃ . e` under H, if each of the products a . c, a . d, b . c and b . d gives e under H (✱3·43·44).
    -/
theorem qfourCases {H a b c d e : QF V} (h1 : QThm S (imp H (imp a (imp c e))))
    (h2 : QThm S (imp H (imp a (imp d e))))
    (h3 : QThm S (imp H (imp b (imp c e)))) (h4 : QThm S (imp H (imp b (imp d e)))) :
    QThm S (imp H (imp (QF.and (.or a b) (.or c d)) e)) :=
  have two := fun {p : QF V} (u : QThm S (imp H (imp p (imp c e)))) (v : QThm S (imp H (imp p (imp d e)))) =>
    qsyl (qcomp u v) (qsyl (QL.t3_43 p _ _) (QThm.mp (QL.t3_44 e c d) (QL.t2_05 p _ _)))
  qsyl (qsyl (qcomp (two h1 h2) (two h3 h4)) (QL.t3_44 _ a b)) (QL.t3_31 _ _ _)
/-- ✱71·244 `⊢ : R, S ∈ 1 → Cls . R ↾ ᗡ'S ⪽ S . ⊃ . R ⊍ S ∈ 1 → Cls`. PM's Dem. The four products of its line (1) are
    joined in `qfourCases`. -/
theorem q71_244 [Reducibility S] : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
    (symDesc (ᗡₖ ʻₖ T) fun γ => R ↾ₖ γ ⪽ₖ T)) (R ⊍ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  have uR := qoneGives (qsyl (QL.t3_26 _ _) (QL.t3_26 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
  have uT := qoneGives (qsyl (QL.t3_26 _ _) (QL.t3_27 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
  have e := fun {H p q r : QF V} (h : QThm S (imp H (imp (QF.and p q) r))) => qsyl h (QL.t3_3 p q r)
  have sub : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (ᗡₖ ʻₖ T) fun γ => R ↾ₖ γ ⪽ₖ T))
      (R ↾ₖ symCdomCls T ⪽ₖ T)) := qsyl (QL.t3_27 _ _) (qrelCdom.imp T ((KMap.ext (F := fun γ => R ↾ₖ γ)
        ((Double.symLimCdom (S := S)).2.2 R)) (qextRSubL T)))
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun ζ =>
    -- (3) and (4): xRz . yTz . ⊃ . xTz
    have s := fun φ => qsyl sub (qsyl (q10_1 _ φ)
        (q10_1 (fun ζ => imp (symHolds (Arg.app k φ) (R ↾ₖ symCdomCls T) (Arg.app l ζ))
      (symHolds (Arg.app k φ) T (Arg.app l ζ))) ζ))
    have put := fun φ θ => qimpImpTrans (qput (qsyl (qandR (qsyl (qsym33_14 T θ ζ) (QL.t3_27 _ _)))
      (qiffMpr (qsym35_101 R (symCdomCls T) (Arg.app k φ) (Arg.app l ζ))))) (s φ)
    have tt := qsyl uT (quniqAny T (Arg.app k φ) (Arg.app k θ) (Arg.app l ζ))
    qsyl (qfourCases (e (qsyl uR (quniqAny R _ _ _)))
      (e (qimpImpTrans (qunderBoth (put φ θ) (qput (QL.t3_27 _ _)) (QL.t2_08 _)) tt))
      (e (qimpImpTrans (qunderBoth (qput (QL.t3_26 _ _)) (qimpImpTrans (qput (QL.t3_22 _ _)) (put θ φ)) (QL.t2_08 _))
          tt)) (e tt))
      (QThm.mp (qandMono (qiffMp (qsym23_34 R T _ _)) (qiffMp (qsym23_34 R T _ _))) (QL.t2_06 _ _ _)))
    (qoneUnder (qput (qgivenRUnion R T)))
/-- ✱71·245 `⊢ : R, S ∈ Cls → 1 . (D'S) ↿ R ⪽ S . ⊃ . R ⊍ S ∈ Cls → 1`. The lines of ✱71·244, with ✱35·1 for ✱35·101.
    -/
theorem q71_245 [Reducibility S] : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
    (symDesc (𝐃ₖ ʻₖ T) fun γ => γ ↿ₖ R ⪽ₖ T)) (R ⊍ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  have a1 := fun {φ θ ζ} {H : QF V} {R : Sym V (.rel k l)} (h : QThm S (imp H (symUniqR R))) =>
    qsyl h (qsyl (q10_1 (fun ζ => symAll fun y => symAll fun z => imp (QF.and (symHolds (Arg.app k ζ) R y)
      (symHolds (Arg.app k ζ) R z)) (y =ₖ z)) ζ)
          (qsyl (q10_1 _ φ) (q10_1 (fun θ => imp (QF.and (symHolds (Arg.app k ζ) R (Arg.app l φ))
      (symHolds (Arg.app k ζ) R (Arg.app l θ))) (Arg.app l φ =ₖ Arg.app l θ)) θ)))
  have uR := qoneGivesR (qsyl (QL.t3_26 _ _) (QL.t3_26 (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
  have uT := qoneGivesR (qsyl (QL.t3_26 _ _) (QL.t3_27 (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
  have e := fun {H p q r : QF V} (h : QThm S (imp H (imp (QF.and p q) r))) => qsyl h (QL.t3_3 p q r)
  have sub : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (𝐃ₖ ʻₖ T) fun γ => γ ↿ₖ R ⪽ₖ T))
      (symDomCls T ↿ₖ R ⪽ₖ T)) := qsyl (QL.t3_27 _ _) (qrelDom.imp T ((KMap.ext (F := fun γ => γ ↿ₖ R)
        (fun γ γ' => (Double.symLimDom (S := S)).2.1 γ γ' R)) (qextRSubL T)))
  qmprIff (q10_11_21 fun ζ => q10_11_21 fun φ => q10_11_21 fun θ =>
    have s := fun φ => qsyl sub (qsyl (q10_1 _ ζ)
        (q10_1 (fun φ => imp (symHolds (Arg.app k ζ) (symDomCls T ↿ₖ R) (Arg.app l φ))
      (symHolds (Arg.app k ζ) T (Arg.app l φ))) φ))
    have put := fun φ θ => qimpImpTrans (qput
        (qsyl (qsyl (QL.t3_22 _ _) (QThm.mp (qsyl (qsym33_14 T ζ θ) (QL.t3_26 _ _)) (QL.t3_45 _ _ _)))
      (qiffMpr (qsym35_1 (symDomCls T) R (Arg.app k ζ) (Arg.app l φ))))) (s φ)
    have tt := a1 (φ := φ) (θ := θ) (ζ := ζ) uT
    qsyl (qfourCases (e (a1 uR))
      (e (qimpImpTrans (qunderBoth (put φ θ) (qput (QL.t3_27 _ _)) (QL.t2_08 _)) tt))
      (e (qimpImpTrans (qunderBoth (qput (QL.t3_26 _ _)) (qimpImpTrans (qput (QL.t3_22 _ _)) (put θ φ)) (QL.t2_08 _))
          tt)) (e tt))
      (QThm.mp (qandMono (qiffMp (qsym23_34 R T _ _)) (qiffMp (qsym23_34 R T _ _))) (QL.t2_06 _ _ _)))
    (qoneUnderR (qput (qgivenRUnion R T)))
end Sums
section Products
variable (R : Sym V (.rel k l)) (T : Sym V (.rel l m))
/-- ✱71·25 `⊢ : R, S ∈ 1 → Cls . ⊃ . R | S ∈ 1 → Cls`. PM's Dem., as corrected in the list of errata in Vol. II. The
    1910 Dem. has lines that prove ✱71·251 with its many-one hypothesis and ✱71·171 for ✱71·17; under the one-many
    hypothesis that is printed two of them are false (`check_star71_25_first_line`, `check_star71_25_line_2`).
    `check_star71_25_alternative` is PM's other Dem. -/
theorem q71_25 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (R ❘ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  have uR := qoneGives (QL.t3_26 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
  have uT := qoneGives (QL.t3_27 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun ζ =>
    let u := Arg.app (V := V) k φ
    let v := Arg.app (V := V) k θ
    let x := Arg.app (V := V) m ζ
    have one : ∀ η ξ, QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
        (imp (QF.and (QF.and (symHolds u R (Arg.app l η)) (symHolds (Arg.app l η) T x))
          (QF.and (symHolds v R (Arg.app l ξ)) (symHolds (Arg.app l ξ) T x))) (u =ₖ v))) := fun η ξ =>
      have yz := qimpImpTrans (qput (qsyl (qiffMp (qandCross _ _ _ _)) (QL.t3_27 _ _))) (qsyl uT (quniqAny T _ _ _))
      qimpImpTrans (qunderBoth (qput (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
          (qunderBoth yz (qput (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          (qsyl (QThm.mp (qsyl (qextHoldsR R v (Arg.app l η) (Arg.app l ξ)) (QL.t3_27 _ _)) (QL.t3_31 _ _ _))
              (QL.t2_08 _)))
        (QL.t2_08 _)) (qsyl uR (quniqAny R u v (Arg.app l η)))
    qimpImpTrans (qput (qsyl (qandMono (qiffMp (qsym34_1 R T u x)) (qiffMp (qsym34_1 R T v x)))
        (qiffMpr (q11_54 _ _))))
      (qsyl (q10_11_21 fun η => q10_11_21 fun ξ => one η ξ) (qiffMp (q11_35 _ _))))
    (qoneUnder (qput (qgivenRProd R T)))
/-- ✱71·251 `⊢ : R, S ∈ Cls → 1 . ⊃ . R | S ∈ Cls → 1`. The lines of ✱71·25 for R̆ and S̆. -/
theorem q71_251 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (R ❘ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  have uR := qsyl (qoneGivesR (QL.t3_26 (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (qiffMpr (quniqConv R))
  have uT := qsyl (qoneGivesR (QL.t3_27 (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (qiffMpr (quniqConv T))
  have cR := fun x y => qiffMpr (qsym31_11 (S := S) R x y)
  have cT := fun x y => qiffMpr (qsym31_11 (S := S) T x y)
  qmprIff (q10_11_21 fun ζ => q10_11_21 fun φ => q10_11_21 fun θ =>
    let x := Arg.app (V := V) k ζ
    let z := Arg.app (V := V) m φ
    let w := Arg.app (V := V) m θ
    have one : ∀ η ξ, QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
        (imp (QF.and (QF.and (symHolds x R (Arg.app l η)) (symHolds (Arg.app l η) T z))
          (QF.and (symHolds x R (Arg.app l ξ)) (symHolds (Arg.app l ξ) T w))) (z =ₖ w))) := fun η ξ =>
      have yz := qimpImpTrans (qput (qsyl (qsyl (qiffMp (qandCross _ _ _ _)) (QL.t3_26 _ _))
          (qandMono (cR _ _) (cR _ _))))
        (qsyl uR (quniqAny R̆ₖ _ _ _))
      qimpImpTrans (qimpImpTrans (qunderBoth (qput (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
          (qunderBoth yz (qput (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
          (QThm.mp (qsyl (qextHoldsL T w (Arg.app l η) (Arg.app l ξ)) (QL.t3_27 _ _)) (QL.t3_31 _ _ _)))
        (QL.t2_08 _)) (qput (qandMono (cT _ _) (cT _ _)))) (qsyl uT (quniqAny T̆ₖ z w (Arg.app l η)))
    qimpImpTrans (qput (qsyl (qandMono (qiffMp (qsym34_1 R T x z)) (qiffMp (qsym34_1 R T x w)))
        (qiffMpr (q11_54 _ _))))
      (qsyl (q10_11_21 fun η => q10_11_21 fun ξ => one η ξ) (qiffMp (q11_35 _ _))))
    (qoneUnderR (qput (qgivenRProd R T)))
/-- ✱71·252 `⊢ : R, S ∈ 1 → 1 . ⊃ . R | S ∈ 1 → 1`. ✱71·25 and ✱71·251, by ✱71·103. -/
theorem q71_252 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (R ❘ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qoneBoth (qsyl (qcomp (qoneL (QL.t3_26 _ _)) (qoneL (QL.t3_27 _ _))) (q71_25 R T))
    (qsyl (qcomp (qoneR (QL.t3_26 _ _)) (qoneR (QL.t3_27 _ _))) (q71_251 R T))
end Products
section Limits
variable (β : Sym V (.cls k)) (R : Sym V (.rel k l)) (γ : Sym V (.cls l))
/-- ✱71·26 `⊢ : R ∈ 1 → Cls . ⊃ . R ↾ γ ∈ 1 → Cls` [✱70·62] With 1 for α. -/
theorem q71_26 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := q70_62 𝟏ₖ R γ
/-- ✱71·261 `⊢ : R ∈ Cls → 1 . ⊃ . β ↿ R ∈ Cls → 1` [✱70·63] With 1 for β, and β for δ. -/
theorem q71_261 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (β ↿ₖ R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := q70_63 𝟏ₖ R β
/-- ✱71·27 `⊢ : R ∈ 1 → Cls . ⊃ . β ↿ R ∈ 1 → Cls` [✱35·44 . ✱71·22] The hint. -/
theorem q71_27 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qsubIn (q71_22 R (qgivenLimDom β R)) (qsym35_44 β R)
/-- ✱71·271 `⊢ : R ∈ Cls → 1 . ⊃ . R ↾ γ ∈ Cls → 1`. From ✱35·441 and ✱71·221. -/
theorem q71_271 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ γ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsubIn (q71_221 R (qgivenLimCdom R γ)) (qsym35_441 R γ)
/-- ✱71·28 `⊢ : R ∈ 1 → Cls . ⊃ . β ↿ R ↾ γ ∈ 1 → Cls` [✱35·442 . ✱71·22] The hint. -/
theorem q71_28 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symLimBoth β R γ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qsubIn (q71_22 R (qgivenLimBoth β R γ)) (qsym35_442 β R γ)
/-- ✱71·281 `⊢ : R ∈ Cls → 1 . ⊃ . β ↿ R ↾ γ ∈ Cls → 1`. From ✱35·442 and ✱71·221. -/
theorem q71_281 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symLimBoth β R γ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qsubIn (q71_221 R (qgivenLimBoth β R γ)) (qsym35_442 β R γ)
/-- ✱71·29 `⊢ : R ∈ 1 → 1 . ⊃ . β ↿ R, R ↾ γ, β ↿ R ↾ γ ∈ 1 → 1`. A product of three propositions, each by ✱71·103
    from two of the numbers ✱71·26 to ✱71·281. -/
theorem q71_29 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (QF.and (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symLimBoth β R γ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) :=
  have h1 := qoneL (QL.t2_08 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
  have h2 := qoneR (QL.t2_08 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
  qcomp (qcomp (qoneBoth (qsyl h1 (q71_27 β R)) (qsyl h2 (q71_261 β R)))
      (qoneBoth (qsyl h1 (q71_26 R γ)) (qsyl h2 (q71_271 R γ))))
    (qoneBoth (qsyl h1 (q71_28 β R γ)) (qsyl h2 (q71_281 β R γ)))
end Limits

/-! ## ✱71·31 to ✱71·362 -/
section Helpers
variable {H E A A' B B' C C' : QF V}
/-- `A . ≡ . B` under H, if E gives it, A implies E, and B implies E under H. PM joins the cases E and ∼E by ✱5·21 and
    ✱4·83. -/
theorem qiffOfE (h : QThm S (imp E (iff A B))) (hA : QThm S (imp A E)) (hB : QThm S (imp H (imp B E))) :
    QThm S (imp H (iff A B)) :=
  qiffUnder (qput (qimpOfUnder hA h))
    (QThm.mp (qmprIff (QL.t3_27 H B) (qsyl (QThm.mp hB (QL.t3_31 _ _ _)) h)) (QL.t3_3 _ _ _))
/-- The three members of a chain of two equivalences, proved under H, are replaced by equivalents. -/
theorem qlinks (h : QThm S (imp H (QF.and (iff A B) (iff B C)))) (a : QThm S (iff A A')) (b : QThm S (iff B B'))
    (c : QThm S (iff C C')) : QThm S (imp H (QF.and (iff A' B') (iff B' C'))) :=
  qsyl h (qandMono (qiffMp (qiffIffCongr a b)) (qiffMp (qiffIffCongr b c)))
end Helpers
section Values
variable (R : Sym V (.rel k l)) (y : Sym V l)
/-- ✱71·163 at any y, from left to right: `R ∈ 1 → Cls . ⊃ : y ∈ ᗡ'R . ≡ . E!R'y`, for the class that ᗡ'R is. -/
theorem qoneExists [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (y ∈ₖ symCdomCls R) (symE (R ʻₖ y)))) :=
  have hE : Kind.Ext S (Arg.el l) fun y => symE (R ʻₖ y) :=
    Kind.ext_ex fun _ => Kind.ext_all fun χ => Kind.ext_iff (qextHoldsR R (Arg.app k χ)) (Kind.ext_const _)
  qiffUnder (QThm.mp (qofMem (G := fun y => imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symE (R ʻₖ y)))
      (Kind.ext_imp (Kind.ext_const _) hE)
    (symCdomCls R) (fun θ => QThm.mp (qsyl (qiffMp (q71_16 R)) (qsyl (qrelCdom.imp R (qextImgE R)) (q10_1 _ θ)))
        (QL.t2_04 _ _ _)) y)
      (QL.t2_04 _ _ _)) (qput (qsym33_43 R y))
/-- So `R ∈ 1 → Cls . y ∈ ᗡ'R . ⊃ . E!R'y`, for any y and the class that ᗡ'R is, -/
theorem qoneE [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (y ∈ₖ symCdomCls R)) (symE (R ʻₖ y))) :=
  QThm.mp (qsyl (qoneExists R y) (QL.t3_26 _ _)) (QL.t3_31 _ _ _)
/-- and `R ∈ 1 → Cls . ⊃ : xRy . ⊃ . E!R'y`, for any x and y. -/
theorem qholdsE [Reducibility S] (x : Sym V k) : QThm S
    (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (imp (symHolds x R y) (symE (R ʻₖ y)))) :=
  qimpImpTrans (qput (qofHolds (G := fun _ y => y ∈ₖ symCdomCls R) (fun _ => Kind.ext_const _) (fun _ => qextMem _) R
    (fun φ θ => qsyl (qsym33_14 R φ θ) (QL.t3_27 _ _)) x y)) (qsyl (qoneExists R y) (QL.t3_26 _ _))
/-- ✱71·31 with the class that ᗡ'R is. -/
theorem qoneHas [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (y ∈ₖ symCdomCls R))
    (symDesc (R ʻₖ y) fun x => symHolds x R y)) := qsyl (qoneE R y) (qsym30_32 _)
/-- The first link of ✱71·33, for any ψ, extensional or not. -/
theorem qoneSome [Reducibility S] (ψ : Sym V k → QF V) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symDesc (R ʻₖ y) ψ) (symEx fun x => QF.and (symHolds x R y) (ψ x)))) :=
  qiffOfE ((Arg.isKind k).d30_33 ψ) (Kind.descE _) (qsyl (q10_11_21 fun φ => qimpImpTrans (qput (QL.t3_26 _ _))
    (qholdsE R y (Arg.app k φ))) (qiffMp (q10_23 _ _)))
/-- ✱71·32 with the class that ᗡ'R is, for an extensional ψ. -/
theorem qoneBothWays [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (y ∈ₖ symCdomCls R)) (QF.and
      (iff (symDesc (R ʻₖ y) ψ) (symEx fun x => QF.and (symHolds x R y) (ψ x)))
      (iff (symEx fun x => QF.and (symHolds x R y) (ψ x)) (symAll fun x => imp (symHolds x R y) (ψ x))))) :=
  have a := qsyl (qoneE R y) ((Arg.isKind (S := S) k).d30_33 (Φ := R ʻₖ y) ψ)
  qcomp a (qimpIffTrans (qimpIffSymm a) (qsyl (qoneE R y) ((Arg.isKind (S := S) k).d30_33_all hψ)))
/-- ✱71·33 with the class that ᗡ'R is, for an extensional ψ: PM's lines (1) to (3). -/
theorem qoneChain [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and
      (iff (symDesc (R ʻₖ y) ψ) (symEx fun x => QF.and (symHolds x R y) (ψ x)))
      (iff (symEx fun x => QF.and (symHolds x R y) (ψ x))
        (QF.and (y ∈ₖ symCdomCls R) (symAll fun x => imp (symHolds x R y) (ψ x)))))) :=
  have three : QThm S (imp (symEx fun x => QF.and (symHolds x R y) (ψ x)) (y ∈ₖ symCdomCls R)) :=
    qsyl (q10_5 _ _) (qsyl (QL.t3_26 _ _) (qiffMpr (qsym33_131 R y)))
  qcomp (qoneSome R y ψ) (qimpIffTransL (qiffTrans (QThm.mp three (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _))
    (qsyl (qsyl (QThm.mp (qoneBothWays R y hψ) (QL.t3_3 _ _ _)) (QThm.mp (QL.t3_27 _ _) (QL.t2_05 _ _ _)))
        (qiffMp (QL.t5_32 _ _ _))))
end Values
/-- `R ∈ Cls → 1 . ⊃ . R̆ ∈ 1 → Cls`, for any R. Many of the propositions about Cls → 1 are had by it from those about
    1 → Cls, with R̆ for R. -/
theorem qconvMany [Reducibility S] (R : Sym V (.rel k l)) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qconvOne 𝐂𝐥𝐬ₖ 𝟏ₖ (QL.t2_08 _)
/-- `x ∈ D'R . ≡ . x ∈ ᗡ'R̆`, D'R being the description and ᗡ'R̆ the class, for any R and x. -/
theorem qinDomConv [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V k) :
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (x ∈ₖ symCdomCls R̆ₖ)) :=
  qiffTrans (qinDom R x) (QThm.mp (qsym33_21 R) (qextMemCls x _ _))
section Numbered
variable (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l)
/-- ✱71·31 `⊢ : R ∈ 1 → Cls . y ∈ ᗡ'R . ⊃ . (R'y)Ry` [✱30·32 . ✱71·163] The hint. -/
theorem q71_31 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ))
    (symDesc (R ʻₖ y) fun x => symHolds x R y)) := qsyl (qandR (qiffMp (qinCdom R y))) (qoneHas R y)
/-- ✱71·311 `⊢ : R ∈ Cls → 1 . x ∈ D'R . ⊃ . xR(R̆'x)`. ✱71·31 for R̆. -/
theorem q71_311 [Reducibility S] : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (symDesc (R̆ₖ ʻₖ x) fun y => symHolds x R y)) :=
  qsyl (qandMono (qconvMany R) (qiffMp (qinDomConv R x)))
      (qsyl (qoneHas R̆ₖ x) (qiffMp (qdescIff _ fun _ => qsym31_11 R x _)))
/-- ✱71·312 `⊢ : R ∈ 1 → 1 . x ∈ D'R . y ∈ ᗡ'R . ⊃ . xR(R̆'x) . (R'y)Ry`. ✱71·311 and ✱71·31. -/
theorem q71_312 [Reducibility S] : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ)) (QF.and (symDesc (R̆ₖ ʻₖ x) fun y => symHolds x R y)
        (symDesc (R ʻₖ y) fun x => symHolds x R y))) :=
  qcomp (qsyl (QL.t3_26 _ _) (qsyl (QThm.mp (qoneR (QL.t2_08 _)) (QL.t3_45 _ _ _)) (q71_311 R x)))
    (qsyl (QThm.mp (qoneL (QL.t3_26 _ _)) (QL.t3_45 _ _ _)) (q71_31 R y))
/-- ✱71·32 `⊢ :: R ∈ 1 → Cls . y ∈ ᗡ'R . ⊃ :. ψ(R'y) . ≡ : (∃x) . xRy . ψx : ≡ : xRy . ⊃_x . ψx` [✱30·33 . ✱71·163]
    The hint. ψ has the premise that identical things have equivalent ψ, which PM does not print
    (`not_qthm_star71_32_without_ext`). -/
theorem q71_32 [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ)) (QF.and
      (iff (symDesc (R ʻₖ y) ψ) (symEx fun x => QF.and (symHolds x R y) (ψ x)))
      (iff (symEx fun x => QF.and (symHolds x R y) (ψ x)) (symAll fun x => imp (symHolds x R y) (ψ x))))) :=
  qsyl (qandR (qiffMp (qinCdom R y))) (qoneBothWays R y hψ)
/-- `(∃y) . yR̆x . ψy . ≡ . (∃y) . xRy . ψy`, for any R, x and ψ, -/
theorem qconvSome [Reducibility S] (ψ : Sym V l → QF V) : QThm S (iff (symEx fun y => QF.and (symHolds y R̆ₖ x) (ψ y))
    (symEx fun y => QF.and (symHolds x R y) (ψ y))) := q10_11_281 fun _ => qandCongrL _ (qsym31_11 R x _)
/-- and `yR̆x . ⊃_y . ψy : ≡ : xRy . ⊃_y . ψy`. -/
theorem qconvEvery [Reducibility S] (ψ : Sym V l → QF V) : QThm S (iff (symAll fun y => imp (symHolds y R̆ₖ x) (ψ y))
    (symAll fun y => imp (symHolds x R y) (ψ y))) := q10_11_271 fun _ => QThm.mp (qsym31_11 R x _) (QL.t4_84 _ _ _)
/-- ✱71·321 `⊢ :: R ∈ Cls → 1 . x ∈ D'R . ⊃ :. ψ(R̆'x) . ≡ : (∃y) . xRy . ψy : ≡ : xRy . ⊃_y . ψy`. ✱71·32 for R̆. ψ
    has the premise that identical things have equivalent ψ, which PM does not print
    (`not_qthm_star71_321_without_ext`). -/
theorem q71_321 [Reducibility S] {ψ : Sym V l → QF V} (hψ : Kind.Ext S (Arg.el l) ψ) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)) (QF.and
      (iff (symDesc (R̆ₖ ʻₖ x) ψ) (symEx fun y => QF.and (symHolds x R y) (ψ y)))
      (iff (symEx fun y => QF.and (symHolds x R y) (ψ y)) (symAll fun y => imp (symHolds x R y) (ψ y))))) :=
  qlinks (qsyl (qandMono (qconvMany R) (qiffMp (qinDomConv R x))) (qoneBothWays R̆ₖ x hψ)) (QL.t4_2 _)
      (qconvSome R x ψ) (qconvEvery R x ψ)
/-- ✱71·33 `⊢ :: R ∈ 1 → Cls . ⊃ :. ψ(R'y) : ≡ : (∃x) . xRy . ψx : ≡ : y ∈ ᗡ'R : xRy . ⊃_x . ψx`. PM's Dem.
    (`qoneChain`). Its first link holds for any ψ (`qoneSome`). ψ has the premise that identical things have
    equivalent ψ, which PM does not print (`not_qthm_star71_33_without_ext`). -/
theorem q71_33 [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and
      (iff (symDesc (R ʻₖ y) ψ) (symEx fun x => QF.and (symHolds x R y) (ψ x)))
      (iff (symEx fun x => QF.and (symHolds x R y) (ψ x))
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symAll fun x => imp (symHolds x R y) (ψ x)))))) :=
  qlinks (qoneChain R y hψ) (QL.t4_2 _) (QL.t4_2 _) (qandCongrL _ (qiffSymm (qinCdom R y)))
/-- ✱71·331 `⊢ :: R ∈ Cls → 1 . ⊃ :. ψ(R̆'x) . ≡ : (∃y) . xRy . ψy : ≡ : x ∈ D'R : xRy . ⊃_y . ψy`. ✱71·33 for R̆. ψ
    has the premise that identical things have equivalent ψ, which PM does not print
    (`not_qthm_star71_331_without_ext`). -/
theorem q71_331 [Reducibility S] {ψ : Sym V l → QF V} (hψ : Kind.Ext S (Arg.el l) ψ) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and
      (iff (symDesc (R̆ₖ ʻₖ x) ψ) (symEx fun y => QF.and (symHolds x R y) (ψ y)))
      (iff (symEx fun y => QF.and (symHolds x R y) (ψ y))
        (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symAll fun y => imp (symHolds x R y) (ψ y)))))) :=
  qlinks (qsyl (qconvMany R) (qoneChain R̆ₖ x hψ)) (QL.t4_2 _) (qconvSome R x ψ)
    (qandIffCongr (qiffSymm (qinDomConv R x)) (qconvEvery R x ψ))
/-- For a relation A that belongs to F, and any y and α: if x ∈ Fy and Gx are equivalent, and Gx implies that a
    predicative function gives y, at every value of the apparent variable x, then `(∃x) . Gx . x ∈ α . ≡ . ∃!A'y ∩ α`;
    and `p : Gx . ⊃_x . x ∈ α : ≡ . p . A'y ⊂ α`, for a p which implies that a predicative function gives y. So
    ✱71·332 and ✱71·333 follow from ✱71·33 and ✱71·331. -/
theorem qmeetParts [Reducibility S] {A : Sym V (.rel (.cls m) j)} {F : Sym V j → Sym V (.cls m)} (h : KRel S A F)
    (y : Sym V j)
    {G : Sym V m → QF V} (hF : ∀ φ, QThm S (iff (Arg.app m φ ∈ₖ F y) (G (Arg.app m φ))))
        (hG : ∀ φ, QThm S (imp (G (Arg.app m φ)) (symGiven y)))
    (α : Sym V (.cls m)) : QThm S (iff (symEx fun x => QF.and (G x) (x ∈ₖ α))
        (symDesc (A ʻₖ y) fun γ => ∃!ₖ γ ∩ₖ α)) ∧
      ∀ {p : QF V}, QThm S (imp p (symGiven y)) →
        QThm S (iff (QF.and p (symAll fun x => imp (G x) (x ∈ₖ α))) (QF.and p (symDesc (A ʻₖ y) fun γ => γ ⊂ₖ α))) :=
  ⟨qiffOfBoth (QThm.mp (q10_11 fun φ => qsyl (QL.t3_26 _ _) (hG φ)) (qiffMp (q10_23 _ _)))
      (qsyl (Kind.descE _) (qfnGiven A y)) (qimpIffTransL (qiffSymm (qmeetEx (F y) α hF fun _ => QL.t4_2 _))
        (qimpIffSymm (h.atUnder (QL.t2_08 _) ((qmapInterL α).ext qextNonempty)))),
    fun hp => QThm.mp (qsyl hp (qimpIffTransL (q10_11_271 fun φ => QThm.mp (qiffSymm (hF φ)) (QL.t4_84 _ _ _))
      (qimpIffSymm (h.atUnder (QL.t2_08 _) (qextSubL α))))) (qiffMp (QL.t5_32 _ _ _))⟩
/-- ✱71·332 `⊢ :. R ∈ 1 → Cls . ⊃ : R'y ∈ α . ≡ . ∃!R⃗'y ∩ α . ≡ . y ∈ ᗡ'R . R⃗'y ⊂ α` [✱71·33 with x ∈ α for ψx] The
    hint; ✱32·18 and ✱22·33 turn xRy . x ∈ α into x ∈ R⃗'y ∩ α (`qmeetParts`). -/
theorem q71_332 [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and
    (iff (symDesc (R ʻₖ y) fun x => x ∈ₖ α) (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ ∩ₖ α))
    (iff (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ ∩ₖ α)
      (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ⊂ₖ α))))) :=
  have p := qmeetParts (S := S) (qrelReferents R) y (G := fun x => symHolds x R y) (fun _ => qmemReferents R _ y)
    (fun _ => qsyl (qholdsGiven _ R y) (QL.t3_27 _ _)) α
  qlinks (q71_33 R y (qextMem α)) (QL.t4_2 _) p.1 (p.2 (qsyl (qiffMp (qinCdom R y)) (qmemGiven y _)))
/-- ✱71·333 `⊢ :. R ∈ Cls → 1 . ⊃ : R̆'x ∈ α . ≡ . ∃!R⃖'x ∩ α . ≡ . x ∈ D'R . R⃖'x ⊂ α`. As ✱71·332, from ✱71·331. -/
theorem q71_333 [Reducibility S] (α : Sym V (.cls l)) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and
    (iff (symDesc (R̆ₖ ʻₖ x) fun y => y ∈ₖ α) (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ ∩ₖ α))
    (iff (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ ∩ₖ α)
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ⊂ₖ α))))) :=
  have p := qmeetParts (S := S) (qrelRelata R) x (G := fun y => symHolds x R y) (fun _ => qmemRelata R x _)
    (fun _ => qsyl (qholdsGiven x R _) (QL.t3_26 _ _)) α
  qlinks (q71_331 R x (qextMem α)) (QL.t4_2 _) p.1 (p.2 (qsyl (qiffMp (qinDom R x)) (qmemGiven x _)))
end Numbered
section Same
variable (R T : Sym V (.rel k l))
/-- ✱71·34 with the class that ᗡ'R is. -/
theorem qoneSame [Reducibility S] (y : Sym V l) : QThm S
    (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R =ₖ T)) (y ∈ₖ symCdomCls R))
    (symDesc (R ʻₖ y) fun x => symDesc (T ʻₖ y) fun z => x =ₖ z)) :=
  qmpIff (qsyl (qsyl (QThm.mp (QL.t3_26 _ _) (QL.t3_45 _ _ _)) (qoneE R y))
      (qiffMpr (qdescSameEq fun _ => QL.t4_2 _)))
    (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
        (Kind.ext_desc (R ʻₖ y) (F := fun x T => symDesc (T ʻₖ y) fun z => x =ₖ z)
      (fun _ => qextValueRel y _) R T))
/-- ✱71·34 `⊢ : R ∈ 1 → Cls . R = S . y ∈ ᗡ'R . ⊃ . R'y = S'y` [✱30·36 . ✱71·163] The hint. -/
theorem q71_34 [Reducibility S] (y : Sym V l) : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R =ₖ T))
    (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ)) (symDesc (R ʻₖ y) fun x => symDesc (T ʻₖ y) fun z => x =ₖ z)) :=
  qsyl (qandR (qiffMp (qinCdom R y))) (qoneSame R T y)
/-- ✱71·341 `⊢ : R ∈ Cls → 1 . R = S . x ∈ D'R . ⊃ . R̆'x = S̆'x`. ✱71·34 for R̆ and S̆. -/
theorem q71_341 [Reducibility S] (x : Sym V k) : QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R =ₖ T))
    (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)) (symDesc (R̆ₖ ʻₖ x) fun y => symDesc (T̆ₖ ʻₖ x) fun z => y =ₖ z)) :=
  qsyl (qandMono (qandMono (qconvMany R) (qkfunConv.2 R T)) (qiffMp (qinDomConv R x))) (qoneSame R̆ₖ T̆ₖ x)
/-- ✱71·35 with the classes that ᗡ'R and ᗡ'S are, for an S that a predicative function gives. -/
theorem qoneEqual [Reducibility S] (hT : QThm S (symGiven T)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symAll fun y => imp (y ∈ₖ symCdomCls R ∪ₖ symCdomCls T)
        (symDesc (R ʻₖ y) fun x => symDesc (T ʻₖ y) fun z => x =ₖ z))
      (R =ₖ T))) :=
  qiffUnder (QThm.mp (qrelEqUnder (qsyl (QL.t3_26 _ _) (qmemGiven R _)) (qput hT) fun φ θ =>
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) l θ
      have i := fun (U : Sym V (.rel k l)) => qsyl (qsym33_14 (S := S) U φ θ) (QL.t3_27 _ _)
      have u := qsym22_34 (S := S) (symCdomCls R) (symCdomCls T) y
      have off : QThm S (imp (.neg (y ∈ₖ symCdomCls R ∪ₖ symCdomCls T)) (iff (symHolds x R y) (symHolds x T y))) :=
        qsyl (qcomp (QThm.mp (qsyl (qsyl (i R) (QL.t2_2 _ _)) (qiffMpr u)) (QL.t2_16 _ _))
          (QThm.mp (qsyl (qsyl (i T) (qorIn _ _)) (qiffMpr u)) (QL.t2_16 _ _))) (QL.t5_21 _ _)
      qsyl (qcomp (qimpImpTransR (qsyl (QL.t3_27 _ _) (q10_1 _ θ)) ((Arg.isKind k).descEqGives φ)) (qput off))
        (qiffMp (QL.t4_83 _ _))) (QL.t3_3 _ _ _))
    (QThm.mp (q10_11_21 fun θ =>
      let y := Arg.app (V := V) l θ
      have back : QThm S (imp (R =ₖ T) (imp (y ∈ₖ symCdomCls R ∪ₖ symCdomCls T) (y ∈ₖ symCdomCls R))) :=
        qimpImpTrans (qput (qiffMp (qsym22_34 _ _ _))) (qsyl (qcomp (qput (QL.t2_08 _)) (qsyl (qsyl (qkfunCdom.2 R T)
          (qextMemCls y _ _)) (QL.t3_27 _ _))) (QL.t3_44 _ _ _))
      qimpImpTrans (qsyl (QL.t3_27 _ _) back) (QThm.mp (qoneSame R T y) (QL.t3_3 _ _ _))) (QL.t3_3 _ _ _))
/-- y ∈ ᗡ'R ∪ ᗡ'S for the classes and for the descriptions are equivalent under H, if H implies that a predicative
    function gives R, for an S that a predicative function gives. -/
theorem qinCdomSum [Reducibility S] {H : QF V} (hR : QThm S (imp H (symGiven R))) (hT : QThm S (symGiven T))
    (y : Sym V l) :
    QThm S (imp H (iff (y ∈ₖ symCdomCls R ∪ₖ symCdomCls T)
        (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => y ∈ₖ γ ∪ₖ δ))) :=
  qimpIffSymm (qimpIffTransR (qrelCdom.atUnder hR (Kind.ext_desc _ fun δ => (qextMemUnion y).1 (Arg.app _ δ)))
    ((qrelCdom.is hT).at ((qextMemUnion y).2 _)))
/-- The same of x ∈ D'R ∪ D'S, the classes being those that ᗡ'R̆ and ᗡ'S̆ are. -/
theorem qinDomSum [Reducibility S] {H : QF V} (hR : QThm S (imp H (symGiven R))) (hT : QThm S (symGiven T))
    (x : Sym V k) :
    QThm S (imp H (iff (x ∈ₖ symCdomCls R̆ₖ ∪ₖ symCdomCls T̆ₖ)
        (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => x ∈ₖ γ ∪ₖ δ))) :=
  qimpIffSymm (qimpIffTransR (qrelDom.atUnder hR (Kind.ext_desc _ fun δ => (qextMemUnion x).1 (Arg.app _ δ)))
    (qiffTrans ((qrelDom.is hT).at ((qextMemUnion x).2 _))
        (qiffTrans (QThm.mp (qsym33_21 R) ((qextMemUnion x).1 _ _ _))
      (QThm.mp (qsym33_21 T) ((qextMemUnion x).2 _ _ _)))))
/-- `R̆ = S̆ . ≡ . R = S` under H, if H implies that a predicative function gives R, for an S that a predicative
    function gives (✱31·32). -/
theorem qconvEq [Reducibility S] {H : QF V} (hR : QThm S (imp H (symGiven R))) (hT : QThm S (symGiven T)) :
    QThm S (imp H (iff (R̆ₖ =ₖ T̆ₖ) (R =ₖ T))) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel k l)
  qiffUnder (qsyl hR (qgivenImp (G := fun R => imp (R̆ₖ =ₖ T̆ₖ) (R =ₖ T))
      (Kind.ext_imp (qkfunConv.ext (Kind.ext_eqL (Arg.isKind _) _))
    (Kind.ext_eqL hK T)) (fun φ => qsyl (qkfunConv.2 _ _)
        (qsyl (qiffMp (QThm.mp (qconvTwice (hK.red_p φ)) (hK.congrL _ _ _)))
      (qiffMp (QThm.mp (qconvTwice hT) (hK.congrR _ _ _))))) R)) (qput (qkfunConv.2 R T))
/-- ✱71·35 `⊢ :: R ∈ 1 → Cls . ⊃ :. y ∈ ᗡ'R ∪ ᗡ'S . ⊃_y . R'y = S'y : ≡ . R = S`. PM's Dem. for the implication from
    right to left. For the other PM cites ✱33·45; here R'y = S'y gives `xRy . ≡ . xSy` for a y in ᗡ'R ∪ ᗡ'S, and for
    another y both are false (✱5·21, ✱4·83). S, `T` in Lean, has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star71_35_without_given`). -/
theorem q71_35 [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => y ∈ₖ γ ∪ₖ δ)
      (symDesc (R ʻₖ y) fun x => symDesc (T ʻₖ y) fun z => x =ₖ z)) (R =ₖ T))) :=
  qimpIffTrans (Kind.qimpAll fun θ => qsyl (qimpIffSymm (qinCdomSum R T (qmemGiven R _) hT (Arg.app l θ)))
      (QL.t4_84 _ _ _))
    (qoneEqual R T hT)
/-- ✱71·351 `⊢ :: R ∈ Cls → 1 . ⊃ :. x ∈ D'R ∪ D'S . ⊃_x . R̆'x = S̆'x : ≡ . R = S`. ✱71·35 for R̆ and S̆, with
    ✱31·32. S, `T` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star71_351_without_given`). -/
theorem q71_351 [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (iff (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => x ∈ₖ γ ∪ₖ δ)
      (symDesc (R̆ₖ ʻₖ x) fun y => symDesc (T̆ₖ ʻₖ x) fun z => y =ₖ z)) (R =ₖ T))) :=
  qimpIffTrans (Kind.qimpAll fun θ => qsyl (qimpIffSymm (qinDomSum R T (qmemGiven R _) hT (Arg.app k θ)))
      (QL.t4_84 _ _ _))
    (qimpIffTrans (qsyl (qconvMany R) (qoneEqual R̆ₖ T̆ₖ (qkfunConv.1 T))) (qconvEq R T (qmemGiven R _) hT))
/-- ✱71·352 `⊢ :: R ∈ 1 → 1 . ⊃ :. y ∈ ᗡ'R ∪ ᗡ'S . ⊃_y . R'y = S'y : ≡ : R = S : ≡ : x ∈ D'R ∪ D'S . ⊃_x . R̆'x =
    S̆'x`. ✱71·35 and ✱71·351; the chain is the product of its two links. S, `T` in Lean, has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star71_352_without_given`). -/
theorem q71_352 [Reducibility S] {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)) : QThm S
    (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and
    (iff (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => y ∈ₖ γ ∪ₖ δ)
      (symDesc (R ʻₖ y) fun x => symDesc (T ʻₖ y) fun z => x =ₖ z)) (R =ₖ T))
    (iff (R =ₖ T) (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => x ∈ₖ γ ∪ₖ δ)
      (symDesc (R̆ₖ ʻₖ x) fun y => symDesc (T̆ₖ ʻₖ x) fun z => y =ₖ z))))) :=
  qcomp (qsyl (qoneL (QL.t2_08 _)) (q71_35 R hT)) (qimpIffSymm (qsyl (qoneR (QL.t2_08 _)) (q71_351 R hT)))
end Same
section Holds
variable (R : Sym V (.rel k l)) (x : Sym V k) (y : Sym V l)
/-- ✱71·36 `⊢ :. R ∈ 1 → Cls . ⊃ : x = R'y . ≡ . xRy`. PM's Dem.; its cases E!R'y and ∼E!R'y are joined in `qiffOfE`.
    -/
theorem q71_36 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symDesc (R ʻₖ y) fun z => x =ₖ z) (symHolds x R y))) :=
  qiffOfE (qsym30_4 (qextHoldsL R y) (qsyl (qholdsGiven x R y) (QL.t3_26 _ _))) (Kind.descE _) (qholdsE R y x)
/-- ✱71·361 `⊢ :. R ∈ Cls → 1 . ⊃ : y = R̆'x . ≡ . xRy`. ✱71·36 for R̆. -/
theorem q71_361 [Reducibility S] : QThm S
    (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symDesc (R̆ₖ ʻₖ x) fun z => y =ₖ z) (symHolds x R y))) :=
  qimpIffTransR (qsyl (qconvMany R) (q71_36 R̆ₖ y x)) (qsym31_11 R x y)
/-- ✱71·362 `⊢ :. R ∈ 1 → 1 . ⊃ : x = R'y . ≡ . xRy . ≡ . y = R̆'x`. ✱71·36 and ✱71·361; the chain is the product of
    its two links. -/
theorem q71_362 [Reducibility S] : QThm S
    (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (iff (symDesc (R ʻₖ y) fun z => x =ₖ z) (symHolds x R y))
    (iff (symHolds x R y) (symDesc (R̆ₖ ʻₖ x) fun z => y =ₖ z)))) :=
  qcomp (qsyl (qoneL (QL.t2_08 _)) (q71_36 R x y)) (qimpIffSymm (qsyl (qoneR (QL.t2_08 _)) (q71_361 R x y)))
end Holds

/-! ## ✱71·37 to ✱71·491 -/
section Images
variable (R : Sym V (.rel k l))
/-- ✱71·37 `⊢ :. R ∈ 1 → Cls . ⊃ : y ∈ R̆''α . ≡ . R'y ∈ α`. PM's Dem. -/
theorem q71_37 [Reducibility S] (y : Sym V l) (α : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (y ∈ₖ R̆ₖ ʻʻₖ α) (symDesc (R ʻₖ y) fun x => x ∈ₖ α))) :=
  qimpIffSymm (qimpIffTransR (qsyl (q71_33 R y (qextMem α)) (QL.t3_26 _ _))
    (qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (qiffSymm (qsym37_105 R α y))))
/-- ✱71·371 `⊢ :. R ∈ Cls → 1 . ⊃ : x ∈ R''α . ≡ . R̆'x ∈ α`. The lines of ✱71·37, from ✱71·331 and ✱37·1. -/
theorem q71_371 [Reducibility S] (x : Sym V k) (α : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (x ∈ₖ R ʻʻₖ α) (symDesc (R̆ₖ ʻₖ x) fun y => y ∈ₖ α))) :=
  qimpIffSymm (qimpIffTransR (qsyl (q71_331 R x (qextMem α)) (QL.t3_26 _ _))
    (qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _) (qiffSymm (qsym37_1 R α x))))
/-- The lines of ✱71·38: `U''(α − β) = U''α − U''β` under H, if H implies `x ∈ U''γ . ≡ . A'x ∈ γ` for every γ, at
    every value of the apparent variable x. -/
theorem qimgDiffH [Reducibility S] {H : QF V} {U : Sym V (.rel j m)} {A : Sym V (.rel m j)}
    (h : ∀ φ γ, QThm S (imp H (iff (Arg.app j φ ∈ₖ U ʻʻₖ γ) (symDesc (A ʻₖ Arg.app j φ) fun x => x ∈ₖ γ))))
        (α β : Sym V (.cls m)) :
    QThm S (imp H (U ʻʻₖ (α −ₖ β) =ₖ (U ʻʻₖ α) −ₖ U ʻʻₖ β)) :=
  qsymEqH (qsymGivenImg U _) (qgivenInter _ _) fun φ => qimpIffTrans (h φ (α −ₖ β)) (qimpIffTransL
    (qiffTrans (qdescIff _ fun _ => qsym22_32 α β _) (qdescButNot _ (qextMem α) (qextMem β)))
    (qimpIffTransR (qimpIffSymm (Kind.qimpAndIffCongr (h φ α) (qnegUnder (h φ β)))) (qiffSymm (qsym22_32 _ _ _))))
/-- ✱71·38 `⊢ : R ∈ 1 → Cls . ⊃ . R̆''(α − β) = R̆''α − R̆''β`. PM's Dem. (`qimgDiffH`); its step by ✱14·21 is
    `qdescButNot`. -/
theorem q71_38 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ʻʻₖ (α −ₖ β) =ₖ (R̆ₖ ʻʻₖ α) −ₖ R̆ₖ ʻʻₖ β)) := qimgDiffH
        (fun _ γ => q71_37 R _ γ) α β
/-- ✱71·381 `⊢ : R ∈ Cls → 1 . ⊃ . R''(α − β) = R''α − R''β`. The lines of ✱71·38, from ✱71·371. -/
theorem q71_381 [Reducibility S] (α β : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ʻʻₖ (α −ₖ β) =ₖ (R ʻʻₖ α) −ₖ R ʻʻₖ β)) := qimgDiffH (fun _ γ => q71_371 R _ γ)
        α β
/-- ✱71·4 `⊢ : R ∈ 1 → Cls . ⊃ . R''β = x̂{(∃y) . y ∈ β . x = R'y}` [✱37·1 . ✱71·36] The hint. -/
theorem q71_4 [Reducibility S] (β : Sym V (.cls l)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (R ʻʻₖ β =ₖ fun x => symEx fun y => QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) fun z => x =ₖ z))) :=
  qsymEqMemH (qsymExtImg R β) fun _ => qimpIffTransL (qsym37_1 R β _) (Kind.qimpEx fun θ =>
    qsyl (qimpIffSymm (q71_36 R _ (Arg.app l θ))) (qandCongrRImp _ _ _))
/-- ✱71·401 `⊢ : R ∈ Cls → 1 . ⊃ . R̆''β = ŷ{(∃x) . x ∈ β . y = R̆'x}`. ✱71·4 for R̆. -/
theorem q71_401 [Reducibility S] (β : Sym V (.cls k)) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (R̆ₖ ʻʻₖ β =ₖ fun y => symEx fun x => QF.and (x ∈ₖ β) (symDesc (R̆ₖ ʻₖ x) fun z => y =ₖ z))) :=
  qsyl (qconvMany R) (q71_4 R̆ₖ β)
/-- ✱71·41 with the class that D'R is. -/
theorem qoneDomain [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDomCls R =ₖ fun x => symEx fun y => symDesc (R ʻₖ y) fun z => x =ₖ z)) :=
  qsymEqMemH (Kind.ext_ex fun θ => qextHoldsL R (Arg.app l θ)) fun _ => qimpIffTransL (qsym33_13 R _)
      (Kind.qimpEx fun θ =>
    qimpIffSymm (q71_36 R _ (Arg.app l θ)))
/-- ✱71·41 `⊢ : R ∈ 1 → Cls . ⊃ . D'R = x̂{(∃y) . x = R'y}` [✱33·11 . ✱71·36] The hint. -/
theorem q71_41 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (𝐃ₖ ʻₖ R) fun γ => γ =ₖ fun x => symEx fun y => symDesc (R ʻₖ y) fun z => x =ₖ z)) :=
  qdomPut (qmemGiven R _) (Kind.ext_eqL (Arg.isKind _) _) (qoneDomain R)
/-- ✱71·411 `⊢ : R ∈ Cls → 1 . ⊃ . ᗡ'R = ŷ{(∃x) . y = R̆'x}`. ✱71·41 for R̆; D'R̆ is ᗡ'R (✱33·2). -/
theorem q71_411 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ fun y => symEx fun x => symDesc (R̆ₖ ʻₖ x) fun z => y =ₖ z)) :=
  qcdomPut (qmemGiven R _) (Kind.ext_eqL (Arg.isKind _) _) (qsyl (qsyl (qconvMany R) (qoneDomain R̆ₖ))
    (qiffMp (QThm.mp (qsym33_2 R) ((Arg.isKind _).congrL _ _ _))))
/-- `R ∈ 1 → Cls . β ⊂ ᗡ'R . ⊃ . E!!R''β`, for the class that ᗡ'R is (✱71·16). -/
theorem qoneImgE [Reducibility S] (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (β ⊂ₖ symCdomCls R)) (E‼ₖ R ʻʻ β)) :=
  q10_11_21 fun θ => qimpImpTrans (qsyl (QL.t3_27 _ _) (q10_1 _ θ))
      (qsyl (QL.t3_26 _ _) (qsyl (qoneExists R (Arg.app l θ)) (QL.t3_26 _ _)))
/-- β ⊂ ᗡ'R implies the like of the class that ᗡ'R is, -/
theorem qsubCdom [Reducibility S] (β : Sym V (.cls l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ) (β ⊂ₖ symCdomCls R)) := qrelCdom.imp R (qextSubR β)
/-- and β ⊂ D'R the like of the class that ᗡ'R̆ is. -/
theorem qsubDom [Reducibility S] (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun γ => β ⊂ₖ γ) (β ⊂ₖ symCdomCls R̆ₖ)) :=
  qsyl (qrelDom.imp R (qextSubR β)) (qiffMp (QThm.mp (qsym33_21 R) (qextSubR β _ _)))
/-- ✱71·42 `⊢ :: R ∈ 1 → Cls . β ⊂ ᗡ'R . ⊃ :. R''β ⊂ α . ≡ : y ∈ β . ⊃_y . R'y ∈ α` [✱37·61 . ✱71·16] The hint, with
    ✱37·63 for ✱37·61. -/
theorem q71_42 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (iff (R ʻʻₖ β ⊂ₖ α) (symAll fun y => imp (y ∈ₖ β) (symDesc (R ʻₖ y) fun x => x ∈ₖ α)))) :=
  qsyl (qandR (qsubCdom R β)) (qsyl (qoneImgE R β) (qsym37_63 R β (qextMem α)))
/-- ✱71·421 `⊢ :: R ∈ Cls → 1 . α ⊂ D'R . ⊃ :. R̆''α ⊂ β . ≡ : x ∈ α . ⊃_x . R̆'x ∈ β`. ✱71·42 for R̆. -/
theorem q71_421 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (iff (R̆ₖ ʻʻₖ α ⊂ₖ β) (symAll fun x => imp (x ∈ₖ α) (symDesc (R̆ₖ ʻₖ x) fun y => y ∈ₖ β)))) :=
  qsyl (qandMono (qconvMany R) (qsubDom R α)) (qsyl (qoneImgE R̆ₖ α) (qsym37_63 R̆ₖ α (qextMem β)))
/-- `y ∈ α . xRy . ⊃ . x ∈ R''α`, for any R, x, y and α. -/
theorem qimgHas [Reducibility S] (x : Sym V k) (y : Sym V l) (α : Sym V (.cls l)) :
    QThm S (imp (QF.and (y ∈ₖ α) (symHolds x R y)) (x ∈ₖ R ʻʻₖ α)) :=
  qsyl (qimpMpH (QL.t2_08 _) (qexUnder (G := fun y => QF.and (y ∈ₖ α) (symHolds x R y))
      (Kind.ext_and (qextMem α) (qextHoldsR R x))
    (qsyl (QL.t3_26 _ _) (qmemGiven y α)))) (qiffMpr (qsym37_1 R α x))
/-- ✱71·43 with the class that ᗡ'R is. -/
theorem qoneIn [Reducibility S] (y : Sym V l) (α : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (y ∈ₖ α ∩ₖ symCdomCls R)) (symDesc (R ʻₖ y) fun x => x ∈ₖ R ʻʻₖ α)) :=
  have i := qsyl (QL.t3_27 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) _) (qiffMp (qsym22_33 (S := S) α (symCdomCls R) y))
  qimpMpH (qsyl (qcomp (QL.t3_26 _ _) (qsyl i (QL.t3_27 _ _))) (qoneHas R y))
    (qsyl (qsyl i (QL.t3_26 _ _)) (qdescMonoH _ fun φ => QThm.mp (qimgHas R (Arg.app k φ) y α) (QL.t3_3 _ _ _)))
/-- ✱71·43 `⊢ : R ∈ 1 → Cls . y ∈ α ∩ ᗡ'R . ⊃ . R'y ∈ R''α` [✱37·62 . ✱71·16] From ✱71·31 and ✱37·1, for any y, where
    the hint has ✱37·62 and ✱71·16. -/
theorem q71_43 [Reducibility S] (y : Sym V l) (α : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ α ∩ₖ γ))
        (symDesc (R ʻₖ y) fun x => x ∈ₖ R ʻʻₖ α)) :=
  qsyl (qandR (qrelCdom.imp R ((qmapInterR α).ext (qextMemCls y)))) (qoneIn R y α)
/-- ✱71·431 `⊢ : R ∈ Cls → 1 . x ∈ α ∩ D'R . ⊃ . R̆'x ∈ R̆''α`. ✱71·43 for R̆. -/
theorem q71_431 [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ α ∩ₖ γ))
        (symDesc (R̆ₖ ʻₖ x) fun y => y ∈ₖ R̆ₖ ʻʻₖ α)) :=
  qsyl (qandMono (qconvMany R) (qsyl (qrelDom.imp R ((qmapInterR α).ext (qextMemCls x)))
    (qiffMp (QThm.mp (qsym33_21 R) ((qmapInterR α).ext (qextMemCls x) _ _))))) (qoneIn R̆ₖ x α)
/-- ✱71·44 `⊢ :: R ∈ 1 → Cls . α ⊂ ᗡ'R . ⊃ :. x ∈ R''α . ⊃_x . ψx : ≡ : y ∈ α . ⊃_y . ψ(R'y)` [✱37·63 . ✱71·16] The
    hint. ψ has the premise that identical things have equivalent ψ, which PM does not print
    (`not_qthm_star71_44_without_ext`). -/
theorem q71_44 [Reducibility S] (α : Sym V (.cls l)) {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (iff (symAll fun x => imp (x ∈ₖ R ʻʻₖ α) (ψ x)) (symAll fun y => imp (y ∈ₖ α) (symDesc (R ʻₖ y) ψ)))) :=
  qsyl (qandR (qsubCdom R α)) (qsyl (qoneImgE R α) (qsym37_63 R α hψ))
/-- ✱71·441 `⊢ :: R ∈ Cls → 1 . α ⊂ D'R . ⊃ :. y ∈ R̆''α . ⊃_y . ψy : ≡ : x ∈ α . ⊃_x . ψ(R̆'x)`. ✱71·44 for R̆. ψ has
    the premise that identical things have equivalent ψ, which PM does not print (`not_qthm_star71_441_without_ext`).
    -/
theorem q71_441 [Reducibility S] (α : Sym V (.cls k)) {ψ : Sym V l → QF V} (hψ : Kind.Ext S (Arg.el l) ψ) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ))
      (iff (symAll fun y => imp (y ∈ₖ R̆ₖ ʻʻₖ α) (ψ y)) (symAll fun x => imp (x ∈ₖ α) (symDesc (R̆ₖ ʻₖ x) ψ)))) :=
  qsyl (qandMono (qconvMany R) (qsubDom R α)) (qsyl (qoneImgE R̆ₖ α) (qsym37_63 R̆ₖ α hψ))
/-- ✱71·45 `⊢ :. R ∈ 1 → Cls . ⊃ : (∃x) . x ∈ R''α . ψx . ≡ . (∃y) . y ∈ α . ψ(R'y)`. By the first link of ✱71·33 and
    an exchange of the two apparent variables; so ψ may be any function, extensional or not. PM goes by ✱37·64 and
    ✱37·26. -/
theorem q71_45 [Reducibility S] (α : Sym V (.cls l)) (ψ : Sym V k → QF V) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symEx fun x => QF.and (x ∈ₖ R ʻʻₖ α) (ψ x)) (symEx fun y => QF.and (y ∈ₖ α) (symDesc (R ʻₖ y) ψ)))) :=
  qimpIffSymm (qimpIffTransR (Kind.qimpEx fun θ => qsyl (qoneSome R (Arg.app l θ) ψ) (qandCongrRImp _ _ _))
    (qiffTrans (q10_11_281 fun _ => qandCongrR _ (q10_11_281 fun _ => QL.t4_3 _ _)) (qiffTrans (Kind.qexSwap _ _ _)
      (q10_11_281 fun φ => qandCongrL _ (qiffSymm (qsym37_1 R α (Arg.app k φ)))))))
/-- ✱71·451 `⊢ :. R ∈ Cls → 1 . ⊃ : (∃y) . y ∈ R̆''α . ψy . ≡ . (∃x) . x ∈ α . ψ(R̆'x)`. ✱71·45 for R̆. -/
theorem q71_451 [Reducibility S] (α : Sym V (.cls k)) (ψ : Sym V l → QF V) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (iff (symEx fun y => QF.and (y ∈ₖ R̆ₖ ʻʻₖ α) (ψ y)) (symEx fun x => QF.and (x ∈ₖ α) (symDesc (R̆ₖ ʻₖ x) ψ)))) :=
  qsyl (qconvMany R) (q71_45 R̆ₖ α ψ)
end Images
section Inverse
variable {A : Sym V (.rel k l)} {T : Sym V (.rel l k)}
  (hT : ∀ φ θ, QThm S (iff (symHolds (Arg.app l θ) T (Arg.app k φ)) (symHolds (Arg.app k φ) A (Arg.app l θ))))
include hT
/-- `α ⊂ A''β . ⊃ . α = A''(T''α ∩ β)`, under the condition `xAz . yAz . ⊃_{x,y,z} . x = y`, for a T of which yTx and
    xAy are equivalent at every value of the apparent variables, an α that a predicative function gives, and any β:
    ✱71·46, in which T is the converse of A. -/
theorem qimgOfConv [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (symUniqL A) (α ⊂ₖ A ʻʻₖ β)) (α =ₖ A ʻʻₖ (T ʻʻₖ α ∩ₖ β))) :=
  qsymEqH hα (qsymGivenImg A _) fun φ =>
    let x := Arg.app (V := V) k φ
    have m := fun θ => qsym22_33 (S := S) (T ʻʻₖ α) β (Arg.app l θ)
    qiffUnder (QThm.mp (qsyl (qcomp (QL.t3_27 _ _)
        (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ φ)))))
        (qsyl (qsyl (qandR (qiffMp (qsym37_1 A β x))) (qiffMpr (q10_35 _ _))) (qsyl (q10_11_28 fun θ =>
          qcomp (qsyl (qcomp (qsyl (qcomp (QL.t3_26 _ _)
              (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMpr (hT φ θ)))) (qimgHas T _ x α))
            (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qiffMpr (m θ))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
                (qiffMpr (qsym37_1 A _ x))))) (QL.t3_3 _ _ _))
      (qsyl (QL.t3_26 _ _) (QThm.mp (qsyl (qandR (qiffMp (qsym37_1 A _ x))) (qexR fun θ =>
        qsyl (qcomp (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
            (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
                (qsyl (qiffMp (m θ)) (qsyl (QL.t3_26 _ _) (qiffMp (qsym37_1 T α (Arg.app l θ)))))))
          (qexR fun ξ => qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (qsyl (qcomp
            (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (hT ξ θ))) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
              (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (QThm.mp
                  (QThm.mp (quniqAny A (Arg.app k ξ) x (Arg.app l θ)) (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)))
            (qsyl (qextMem α (Arg.app k ξ) x) (QL.t3_26 _ _)))))) (QL.t3_3 _ _ _)))
/-- `α ⊂ A''β . ≡ . (∃γ) . γ ⊂ β . α = A''γ`, under the same condition, for T, α and β as in `qimgOfConv`: ✱71·47. -/
theorem qimgParts [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) :
    QThm S (imp (symUniqL A) (iff (α ⊂ₖ A ʻʻₖ β) (symEx fun γ => QF.and (γ ⊂ₖ β) (α =ₖ A ʻʻₖ γ)))) :=
  qiffUnder (QThm.mp (qsyl (qcomp (qput (q10_11 fun θ => qsyl (qiffMp (qsym22_33 (T ʻʻₖ α) β (Arg.app l θ)))
      (QL.t3_27 _ _)))
      (qimgOfConv hT hα β)) (Kind.ex_at (G := fun γ => QF.and (γ ⊂ₖ β) (α =ₖ A ʻʻₖ γ)) (Kind.ext_and (qextSubL β)
        ((qmapImg A).ext (Kind.ext_eqR (Arg.isKind _) α))) (qgivenInter _ _))) (QL.t3_3 _ _ _))
    (qput (QThm.mp (q10_11 fun ψ =>
      let γ := Arg.app (V := V) (.cls l) ψ
      have s : QThm S (imp (γ ⊂ₖ β) (A ʻʻₖ γ ⊂ₖ A ʻʻₖ β)) := q10_11_21 fun φ =>
        qimpImpTransR (qimpImpTrans (qput (qiffMp (qsym37_1 A γ (Arg.app k φ)))) (qsyl (q10_11_21 fun θ =>
          qsyl (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ γ) (Arg.app l θ ∈ₖ β)) θ) (QL.t3_45 _ _ _)) (q10_28 _ _)))
          (qiffMpr (qsym37_1 A β (Arg.app k φ)))
      qmprIff (qsyl (QL.t3_26 _ _) s) (qsyl (QL.t3_27 _ _) (qextSubL (A ʻʻₖ β) α (A ʻʻₖ γ))))
      (qiffMp (q10_23 (fun ψ => QF.and (Arg.app (.cls l) ψ ⊂ₖ β) (α =ₖ A ʻʻₖ Arg.app (.cls l) ψ)) _))))
end Inverse
section Parts
variable (R : Sym V (.rel k l))
/-- ✱71·46 `⊢ : R ∈ 1 → Cls . α ⊂ R''β . ⊃ . α = R''(R̆''α ∩ β)`. Member by member (`qimgOfConv`). PM goes by ✱37·65
    and ✱37·26. α has the premise that some φ! gives it, which PM does not print (`not_qthm_star71_46_without_given`).
    -/
theorem q71_46 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ⊂ₖ R ʻʻₖ β)) (α =ₖ R ʻʻₖ (R̆ₖ ʻʻₖ α ∩ₖ β))) :=
  qsyl (QThm.mp (qoneGives (QL.t2_08 _)) (QL.t3_45 _ _ _)) (qimgOfConv (fun _ _ => qsym31_11 R _ _) hα β)
/-- ✱71·461 `⊢ : R ∈ Cls → 1 . β ⊂ R̆''α . ⊃ . β = R̆''(R''β ∩ α)`. The lines of ✱71·46 for R̆. β has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star71_461_without_given`). -/
theorem q71_461 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (β ⊂ₖ R̆ₖ ʻʻₖ α)) (β =ₖ R̆ₖ ʻʻₖ (R ʻʻₖ β ∩ₖ α))) :=
  qsyl (QThm.mp (qsyl (qoneGivesR (QL.t2_08 _)) (qiffMpr (quniqConv R))) (QL.t3_45 _ _ _))
    (qimgOfConv (fun _ _ => qiffSymm (qsym31_11 R _ _)) hβ α)
/-- ✱71·47 `⊢ :. R ∈ 1 → Cls . ⊃ : α ⊂ R''β . ≡ . (∃γ) . γ ⊂ β . α = R''γ`. PM's Dem. (`qimgParts`). α has the premise
    that some φ! gives it, which PM does not print (`not_qthm_star71_47_without_given`). -/
theorem q71_47 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (β : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (α ⊂ₖ R ʻʻₖ β) (symEx fun γ => QF.and (γ ⊂ₖ β) (α =ₖ R ʻʻₖ γ)))) :=
  qsyl (qoneGives (QL.t2_08 _)) (qimgParts (fun _ _ => qsym31_11 R _ _) hα β)
/-- ✱71·471 `⊢ :. R ∈ Cls → 1 . ⊃ : β ⊂ R̆''α . ≡ . (∃γ) . γ ⊂ α . β = R̆''γ`. The lines of ✱71·47 for R̆. β has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star71_471_without_given`). -/
theorem q71_471 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) (α : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (β ⊂ₖ R̆ₖ ʻʻₖ α) (symEx fun γ => QF.and (γ ⊂ₖ α) (β =ₖ R̆ₖ ʻʻₖ γ)))) :=
  qsyl (qsyl (qoneGivesR (QL.t2_08 _)) (qiffMpr (quniqConv R)))
      (qimgParts (fun _ _ => qiffSymm (qsym31_11 R _ _)) hβ α)
/-- ✱71·48 with the classes that D'A_∈, D'A and Cl'D'A are. -/
theorem qdomEps [Reducibility S] (A : Sym V (.rel k l)) :
    QThm S (imp (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDomCls (symEps A) =ₖ symParts (fun β α => β ⊂ₖ α) (symDomCls A))) :=
  qsymEqH (qkfunDom.1 _) (qrelCl.1.1 _) fun φ =>
    let α := Arg.app (V := V) (.cls k) φ
    have hα := (Arg.isKind (S := S) (.cls k)).red_p φ
    have hC := Arg.isKind (S := S) (V := V) (.cls l)
    qimpIffTransL (qiffTrans (qsym33_13 (symEps A) α) (q10_11_281 fun ψ => qiffTrans (qsym37_101 A α (hC.red_p ψ))
      (qiffSymm (qand_true_left (qsym24_11 (Arg.app (.cls l) ψ)))))) (qimpIffTransR (qimpIffSymm (q71_47 A hα 𝐕ₖ))
      (qiffTrans (QThm.mp (qsym37_28 A) (qextSubR α _ _)) (qiffSymm (qrelCl.partAt _ φ))))
/-- `G(A'(ιY)(ΦY)) . ≡ . G(FX)` under H, if H implies (ιY)(ΦY) = X, for a relation A that belongs to F and an
    extensional G. The inner description has the scope of ✱30·02. -/
theorem qviaUnder [Reducibility S] {H : QF V} {A : Sym V (.rel m j)} {F : Sym V j → Sym V m} (h : KRel S A F)
    {Φ : Sym V j → QF V}
    {X : Sym V j} (hX : QThm S (imp H (symDesc Φ fun T => T =ₖ X))) {G : Sym V m → QF V}
        (hG : Kind.Ext S (Arg.el m) G) :
    QThm S (imp H (iff (symDesc (symFnVia A (fun Y => Y) Φ) G) (G (F X)))) :=
  qsyl hX (QThm.mp (q10_11 fun θ => qimpIffTrans (qsyl (QL.t3_26 _ _) (h.viaUnder Φ θ hG))
      (qsyl (QL.t3_27 _ _) (h.1.ext hG _ _)))
    (qiffMp (q10_23 _ _)))
/-- ✱71·48 `⊢ : R ∈ 1 → Cls . ⊃ . D'R_∈ = Cl'D'R`. From ✱71·47 with V for β, since R''V is D'R (✱37·28). PM proves the
    two inclusions, by ✱37·24 and ✱37·25. In Cl'D'R the inner D'R has the scope of ✱30·02. -/
theorem q71_48 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ symEps R) fun κ =>
    symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => κ =ₖ μ)) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls (.cls k))
  qsyl (qmprIff (qdomEps R) (qviaUnder qrelCl
      (qdomPut (qmemGiven R _) (Kind.ext_eqL (Arg.isKind _) _) (qput ((Arg.isKind _).reflX (qkfunDom.1 R))))
    (Kind.ext_eqR hK _))) (qiffMpr ((qrelDom.is (qkfunImg R).given).at (Kind.ext_desc _ fun _ => Kind.ext_eqL hK _)))
/-- ✱71·481 `⊢ : R ∈ Cls → 1 . ⊃ . D'(R̆)_∈ = Cl'ᗡ'R`. ✱71·48 for R̆. In Cl'ᗡ'R the inner ᗡ'R has the scope of ✱30·02.
    -/
theorem q71_481 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps R̆ₖ) fun κ =>
    symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => κ =ₖ μ)) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls (.cls l))
  qsyl (qmprIff (qsyl (qconvMany R) (qdomEps R̆ₖ))
      (qviaUnder qrelCl (qcdomPut (qmemGiven R _) (Kind.ext_eqL (Arg.isKind _) _) (qput (qsymEqSymm (qsym33_2 R))))
    (Kind.ext_eqR hK _))) (qiffMpr ((qrelDom.is (qkfunImg R̆ₖ).given).at
        (Kind.ext_desc _ fun _ => Kind.ext_eqL hK _)))
/-- `β ⊂ ᗡ'A . ⊃ : ∃!β . ≡ . ∃!A''β`, for the class that ᗡ'A is, and any A and β (✱37·43). -/
theorem qimgExists [Reducibility S] (A : Sym V (.rel k l)) (β : Sym V (.cls l)) :
    QThm S (imp (β ⊂ₖ symCdomCls A) (iff (∃!ₖ β) (∃!ₖ A ʻʻₖ β))) :=
  qiffUnder (qsyl (q10_11_21 fun θ => qsyl (q10_1 _ θ)
      (QThm.mp (qsyl (qsyl (qandR (qiffMp (qsym33_131 A _))) (qiffMpr (q10_35 _ _)))
      (q10_11_28 fun φ => qimgHas A (Arg.app k φ) (Arg.app l θ) β)) (QL.t2_05 _ _ _) |> fun h => qsyl
          (QL.t4_7 _ _ |> qiffMp) h)) (qiffMp (q10_23 _ _)))
    (qput (QThm.mp (q10_11 fun _ => qsyl (qiffMp (qsym37_1 A β _)) (q10_11_28 fun _ => QL.t3_26 _ _))
        (qiffMp (q10_23 _ _))))
/-- `p . ⊃ : b . ≡ . c` gives `p . b . q : ≡ : p . q . d`, if q implies that d and c are equivalent. -/
theorem qpartMove {p q b c d : QF V} (h : QThm S (imp q (iff d c))) :
    QThm S (imp (imp p (iff b c)) (iff (QF.and (QF.and p b) q) (QF.and (QF.and p q) d))) :=
  qiffUnder
    (QThm.mp (qcomp (qcomp (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qmprIff (qmpIff (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
        (qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (QL.t3_26 _ _)))
        (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) h))) (QL.t3_3 _ _ _))
    (QThm.mp (qcomp (qcomp (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (qmprIff (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (qsyl (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) h))
        (qimpMpH (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (QL.t3_26 _ _))))
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))) (QL.t3_3 _ _ _))
/-- ✱71·49 with the class that ᗡ'A is, for an α that a predicative function gives. -/
theorem qclsImg [Reducibility S] (A : Sym V (.rel k l)) {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ⊂ₖ symCdomCls A)) (QF.and
      (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ (A ʻʻₖ α)) fun μ => A ʻʻʻₖ κ =ₖ μ)
      (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ (A ʻʻₖ α)) fun μ => A ʻʻʻₖ κ =ₖ μ))) :=
  have hK := Arg.isKind (S := S) (V := V) (.cls (.cls k))
  have gI := qsymGivenImg (S := S) A α
  have F1 : KMap S fun κ : Sym V (.cls (.cls l)) => A ʻʻʻₖ κ := qmapImg (symEps A)
  have H := fun φ => (Arg.isKind (S := S) (V := V) (.cls k)).red_p φ
  have line1 := fun φ => qsyl (QL.t3_26 _ (α ⊂ₖ symCdomCls A)) (q71_47 A (H φ) α)
  have p := fun {B : Sym V (.cls l) → Sym V (.cls l) → QF V} {E : Sym V (.rel (.cls (.cls l)) (.cls l))}
      (h : KRel S E (symParts B)) φ =>
    qiffTrans (qsym37_103 (S := S) A (Arg.app (.cls k) φ) (symParts B α))
        (q10_11_281 fun θ => qandCongrL _ (h.partAt α θ))
  qcomp
    (qmprIff (qsymEqH (qsymGivenImg _ _) (qrelCl.1.1 _) fun φ => qimpIffTransL (p qrelCl φ)
        (qimpIffTransR (qimpIffSymm (line1 φ))
      (qiffSymm (qrelCl.partAt _ φ))))
      (qput ((qrelCl.is hα).at2 (qrelCl.is gI) (fun _ => F1.ext (Kind.ext_eqL hK _)) fun _ => Kind.ext_eqR hK _)))
    (qmprIff (qsymEqH (qsymGivenImg _ _) (qrelClEx.1.1 _) fun φ => qimpIffTransL (p qrelClEx φ)
      (qimpIffTrans (Kind.qimpEx fun θ =>
        let β := Arg.app (V := V) (.cls l) θ
        let γ := Arg.app (V := V) (.cls k) φ
        -- β ⊂ α . ⊃ : ∃!β . ≡ . ∃!A''β
        have ne : QThm S (imp (QF.and (A ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ⊂ₖ symCdomCls A))
            (imp (β ⊂ₖ α) (iff (∃!ₖ β) (∃!ₖ (A ʻʻₖ β))))) :=
          QThm.mp (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
              (qsyl (qsym22_44 β α (symCdomCls A)) (qimgExists A β)))
            (QL.t3_3 _ _ _)
        qsyl ne (qpartMove (qextNonempty γ (A ʻʻₖ β))))
            (qimpIffTrans (qput (qiffTrans (qex_and_perm _ _) (QL.t4_2 _)))
          (qsyl (qimpIffSymm (line1 φ)) (QL.t4_36 _ _ _))))
      |> fun h => qimpIffTransR h (qiffSymm (qrelClEx.partAt _ φ)))
      (qput ((qrelClEx.is hα).at2 (qrelClEx.is gI) (fun _ => F1.ext (Kind.ext_eqL hK _)) fun _ => Kind.ext_eqR hK _)))
/-- ✱71·49 `⊢ : R ∈ 1 → Cls . α ⊂ ᗡ'R . ⊃ . R'''Cl'α = Cl'R''α . R'''Clex'α = Clex'R''α`. PM's Dem., for each of the
    two identities (`qclsImg`). α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star71_49_without_given`). -/
theorem q71_49 [Reducibility S] {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (QF.and
      (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ (R ʻʻₖ α)) fun μ => R ʻʻʻₖ κ =ₖ μ)
      (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ (R ʻʻₖ α)) fun μ => R ʻʻʻₖ κ =ₖ μ))) :=
  qsyl (qandR (qsubCdom R α)) (qclsImg R hα)
/-- ✱71·491 `⊢ : R ∈ Cls → 1 . α ⊂ D'R . ⊃ . R̆'''Cl'α = Cl'R̆''α . R̆'''Clex'α = Clex'R̆''α`. ✱71·49 for R̆. α has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star71_491_without_given`). -/
theorem q71_491 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (QF.and
      (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ (R̆ₖ ʻʻₖ α)) fun μ => R̆ₖ ʻʻʻₖ κ =ₖ μ)
      (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ (R̆ₖ ʻʻₖ α)) fun μ => R̆ₖ ʻʻʻₖ κ =ₖ μ))) :=
  qsyl (qandMono (qconvMany R) (qsubDom R α)) (qclsImg R̆ₖ hα)
end Parts

/-! ## ✱71·5 to ✱71·59 -/
section Only
variable (R : Sym V (.rel k l))
/-- `x = R'y . ≡ . x = ῐ'R⃗'y`, for any R, x and y: the first and the last member of ✱53·4. -/
theorem qvalueOnly [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (iff (symDesc (R ʻₖ y) fun z => x =ₖ z)
    (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃗ₖ ʻₖ y)) fun z => x =ₖ z)) :=
  have h := q53_4 (S := S) x R y
  qiffTrans (qiffTrans (QThm.mp h (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (QThm.mp h (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))) (QThm.mp h (QL.t3_27 _ _))
/-- G(B'A'x), with the scope of ✱30·02 for A'x, is extensional in A, for any B, x and G. -/
theorem qextOnly [Reducibility S] {B : Sym V (.rel j m)} (x : Sym V l) (G : Sym V j → QF V) :
    Kind.Ext S (Arg.el (.rel m l)) fun A => symDesc (symFnVia B (fun α => α) (A ʻₖ x)) G :=
  Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_all fun χ => Kind.ext_iff
      (qextValueRel x fun α => symHolds (Arg.app j χ) B α)
    (Kind.ext_const _)) (Kind.ext_const _)
/-- `G(ῐ'sg'R̆'x) . ≡ . G(ῐ'R⃖'x)`, for any R, x and G: sg'R̆ is R⃖. -/
theorem qonlyConv [Reducibility S] (x : Sym V k) (G : Sym V l → QF V) :
    QThm S (iff (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R̆ₖ⃗ₖ ʻₖ x)) G)
        (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃖ₖ ʻₖ x)) G)) :=
  QThm.mp (qreferentsOfConv R) (qextOnly x G _ _)
/-- ✱71·5 `⊢ :. R ∈ 1 → Cls . ⊃ : xRy . ≡ . x = ῐ'R⃗'y`. PM's Dem., with ✱53·4 for its last step (`qvalueOnly`). In
    ῐ'R⃗'y the inner R⃗'y has the scope of ✱30·02. -/
theorem q71_5 [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (symHolds x R y)
    (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃗ₖ ʻₖ y)) fun z => x =ₖ z))) :=
  qimpIffTransR (qimpIffSymm (q71_36 R x y)) (qvalueOnly R x y)
/-- ✱71·501 `⊢ :. R ∈ Cls → 1 . ⊃ : xRy . ≡ . y = ῐ'R⃖'x`. ✱71·5 for R̆, with sg'R̆ = R⃖ (`qonlyConv`). -/
theorem q71_501 [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symHolds x R y)
    (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃖ₖ ʻₖ x)) fun z => y =ₖ z))) :=
  qimpIffTransL (qiffSymm (qsym31_11 R x y)) (qimpIffTransR (qsyl (qconvMany R) (q71_5 R̆ₖ y x)) (qonlyConv R x _))
/-- `R'y = ῐ'R⃗'y . ≡ . E!R'y`, for any R and y. -/
theorem qvalueSame [Reducibility S] (y : Sym V l) : QThm S (iff
    (symDesc (R ʻₖ y) fun x => symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃗ₖ ʻₖ y)) fun z => x =ₖ z) (symE (R ʻₖ y))) :=
  have h := fun θ => qvalueOnly (S := S) R (Arg.app k θ) y
  qiffTrans (qdescSameEq h) (qiffTrans (qsym14_204 _)
      (qiffTrans (q10_11_281 fun θ => qiffSymm (h θ)) (qiffSymm (qsym14_204 _))))
/-- ✱71·51 `⊢ : R ∈ 1 → Cls . y ∈ ᗡ'R . ⊃ . R'y = ῐ'R⃗'y`. From E!R'y (✱71·163) by ✱53·4 (`qvalueSame`), where PM
    cites ✱53·31 and ✱51·51. -/
theorem q71_51 [Reducibility S] (y : Sym V l) : QThm S
    (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ))
    (symDesc (R ʻₖ y) fun x => symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃗ₖ ʻₖ y)) fun z => x =ₖ z)) :=
  qsyl (qandR (qiffMp (qinCdom R y))) (qsyl (qoneE R y) (qiffMpr (qvalueSame R y)))
/-- ✱71·511 `⊢ : R ∈ Cls → 1 . x ∈ D'R . ⊃ . R̆'x = ῐ'R⃖'x`. ✱71·51 for R̆. -/
theorem q71_511 [Reducibility S] (x : Sym V k) : QThm S
    (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (symDesc (R̆ₖ ʻₖ x) fun y => symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃖ₖ ʻₖ x)) fun z => y =ₖ z)) :=
  qsyl (qandMono (qconvMany R) (qiffMp (qinDomConv R x))) (qsyl (qoneE R̆ₖ x) (qsyl (qiffMpr (qvalueSame R̆ₖ x))
    (qiffMp (qdescIff _ fun _ => qonlyConv R x _))))
/-- The lines of ✱71·52: `R''α = ῐ''A''α` under H, for a relation A that belongs to F, if H implies `xRy . ≡ . xῐ(Fy)`
    at every value of the apparent variables. -/
theorem qimgOnly [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {A : Sym V (.rel (.cls k) l)}
    {F : Sym V l → Sym V (.cls k)} (h : KRel S A F)
    (e : ∀ φ θ, QThm S (imp H (iff (symHolds (Arg.app k φ) R (Arg.app l θ))
        (symHolds (Arg.app k φ) ιₖ̆ₖ (F (Arg.app l θ))))))
    (α : Sym V (.cls l)) : QThm S (imp H (R ʻʻₖ α =ₖ ιₖ̆ₖ ʻʻₖ A ʻʻₖ α)) :=
  qsymEqH (qsymGivenImg R α) (qsymGivenImg _ _) fun φ => qimpIffTransL (qsym37_1 R α _) (qimpIffTransR
    (Kind.qimpEx fun θ => qsyl (e φ θ) (qandCongrRImp _ _ _))
        (qiffSymm (qiffTrans (qsym37_1 ιₖ̆ₖ (A ʻʻₖ α) (Arg.app k φ))
      (h.exImg α (qextHoldsR ιₖ̆ₖ (Arg.app k φ))))))
/-- `xῐα . ⊃ . x ∈ α`, for a value of the apparent variable x and any α. -/
theorem qonlyIn [Reducibility S] (φ : V k.ty) (α : Sym V (.cls k)) : QThm S
    (imp (symHolds (Arg.app k φ) ιₖ̆ₖ α) (Arg.app k φ ∈ₖ α)) :=
  have g := (Arg.isKind (S := S) (V := V) k).red_p φ
  qsyl (qiffMp (qiffTrans (qsym31_11 ιₖ α (Arg.app k φ)) (qrelIota.val α g)))
    (qmprIff (qput (QThm.mp ((Arg.isKind k).reflX g) (qiffMpr (qmemUnit _ _)))) (qextMemCls (Arg.app k φ) α _))
/-- `R ∈ 1 → Cls . ⊃ : xRy . ≡ . xῐR⃗'y`, for the class that R⃗'y is and values of the apparent variables x and y. -/
theorem qoneOnly [Reducibility S] (φ : V k.ty) (θ : V l.ty) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) ιₖ̆ₖ (symRefCls R (Arg.app l θ))))) :=
  have m := qmemReferents (S := S) R (Arg.app k φ) (Arg.app l θ)
  qiffUnder (QThm.mp (qmpIff (qsyl (QL.t3_27 _ _) (qiffMpr m))
      (qsyl (QThm.mp (qholdsE R (Arg.app l θ) (Arg.app k φ)) (QL.t3_31 _ _ _))
      (qsyl (qiffMp (qreferentsOne R _)) (qoneConv _ _)))) (QL.t3_3 _ _ _)) (qput (qsyl (qonlyIn φ _) (qiffMp m)))
/-- ✱71·52 `⊢ : R ∈ 1 → Cls . ⊃ . R''α = ῐ''R⃗''α`. PM's lines, turned: `xRy . ≡ . xῐ(R⃗'y)` for each x and y
    (`qoneOnly`), and then ✱37·1 and ✱37·7 (`qimgOnly`). -/
theorem q71_52 [Reducibility S] (α : Sym V (.cls l)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ʻʻₖ α =ₖ ιₖ̆ₖ ʻʻₖ R⃗ₖ ʻʻₖ α)) := qimgOnly (qrelReferents R) (qoneOnly R) α
/-- ✱71·521 `⊢ : R ∈ Cls → 1 . ⊃ . R̆''α = ῐ''R⃖''α`. The lines of ✱71·52 for R̆. -/
theorem q71_521 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ʻʻₖ α =ₖ ιₖ̆ₖ ʻʻₖ R⃖ₖ ʻʻₖ α)) :=
  qimgOnly (qrelRelata R) (fun φ θ => qimpIffTransR (qsyl (qconvMany R) (qoneOnly R̆ₖ φ θ))
    (QThm.mp (qrefConv R (Arg.app k θ)) (qextHoldsR ιₖ̆ₖ (Arg.app l φ) _ _))) α
end Only
section Equal
variable (R : Sym V (.rel k l))
/-- `R'y = R'z . ⊃ . (∃x) . xRy . xRz`, for any R, y and z. -/
theorem qsameHas [Reducibility S] (y z : Sym V l) : QThm S
    (imp (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)
    (symEx fun x => QF.and (symHolds x R y) (symHolds x R z))) :=
  qsyl (qdescTake _ _) (q10_11_28 fun _ => qandR
      (qeqDescTake (qextHoldsL R z) (qsyl (qholdsGiven _ R z) (QL.t3_26 _ _))))
/-- Line (1) of ✱71·54, for any y and z: `R ∈ 1 → Cls . ⊃ : (∃x) . xRy . xRz . ≡ . R'y = R'z`. -/
theorem qoneSameIff [Reducibility S] (y z : Sym V l) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (iff (symEx fun x => QF.and (symHolds x R y) (symHolds x R z))
        (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))) :=
  qimpIffSymm (qimpIffTransR (qoneSome R y fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (QL.t4_2 _) |> fun h =>
    qimpIffTrans h (Kind.qimpEx fun φ => qsyl (q71_36 R (Arg.app k φ) z) (qandCongrRImp _ _ _)))
/-- ✱71·53 `⊢ : R ∈ 1 → Cls . R̆'x = R̆'y . ⊃ . x = y`. R̆'x = R̆'y gives a z with xRz . yRz (`qsameHas`), and ✱71·17
    gives x = y. PM has R̆'y itself for z. -/
theorem q71_53 [Reducibility S] (x y : Sym V k) : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (R̆ₖ ʻₖ y) fun v => u =ₖ v)) (x =ₖ y)) :=
  qsyl (qandMono (qoneGives (QL.t2_08 _)) (qsameHas R̆ₖ x y))
      (qexR fun θ => qsyl (qandR (qandMono (qiffMp (qsym31_11 R x _))
    (qiffMp (qsym31_11 R y _)))) (QThm.mp (quniqAny R x y (Arg.app l θ)) (QL.t3_31 _ _ _)))
/-- ✱71·531 `⊢ : R ∈ Cls → 1 . R'y = R'z . ⊃ . y = z`. The lines of ✱71·53, from ✱71·171. -/
theorem q71_531 [Reducibility S] (y z : Sym V l) : QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ z)) :=
  qsyl (qandMono (qsyl (qoneGivesR (QL.t2_08 _)) (qiffMpr (quniqConv R))) (qsameHas R y z))
      (qexR fun θ => qsyl (qandR (qandMono
    (qiffMpr (qsym31_11 R _ y)) (qiffMpr (qsym31_11 R _ z))))
        (QThm.mp (quniqAny R̆ₖ y z (Arg.app k θ)) (QL.t3_31 _ _ _)))
/-- ✱71·532 `⊢ :. R ∈ 1 → 1 . ⊃ : R'y = R'z . ⊃ . y = z : R̆'x = R̆'y . ⊃ . x = y`. ✱71·531 and ✱71·53. PM prints the
    letter y in both halves, in the first as an argument of R' and in the second as one of R̆', so that x, y and z are
    things of one kind there. Lean has y and y'; the printed formula is the case in which they are one. -/
theorem q71_532 [Reducibility S] (x y' : Sym V k) (y z : Sym V l) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and
    (imp (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))
    (imp (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (R̆ₖ ʻₖ y') fun v => u =ₖ v) (x =ₖ y')))) :=
  qcomp (qsyl (qoneR (QL.t2_08 _)) (QThm.mp (q71_531 R y z) (QL.t3_3 _ _ _)))
    (qsyl (qoneL (QL.t2_08 _)) (QThm.mp (q71_53 R x y') (QL.t3_3 _ _ _)))
/-- ✱71·54 `⊢ :: R ∈ 1 → Cls . ⊃ :. R ∈ 1 → 1 . ≡ : R'y = R'z . ⊃_{y,z} . y = z`. PM's Dem.; its line (1) is
    `qoneSameIff`. -/
theorem q71_54 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun y => symAll fun z => imp (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))) :=
  have three : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) :=
    qimpIffTransR (QL.t4_73 _ _) (qiffTrans (QL.t4_3 _ _) (qiffSymm (q71_103 R)))
  qimpIffSymm (qimpIffTrans (qimpIffTrans (Kind.qimpAll fun φ => Kind.qimpAll fun θ =>
      qsyl (qimpIffSymm (qoneSameIff R (Arg.app l φ) (Arg.app l θ))) (QL.t4_84 _ _ _))
    (qimpIffTransL (qiffTrans (q10_11_271 fun _ => q10_11_271 fun _ => qiffSymm (q10_23 _ _))
        (qiffSymm (q11_21 fun ξ φ θ =>
      imp (QF.and (symHolds (Arg.app k ξ) R (Arg.app l φ)) (symHolds (Arg.app k ξ) R (Arg.app l θ)))
          (Arg.app l φ =ₖ Arg.app l θ))))
      (qimpIffSymm (qoneUnderR (qmemGiven R _))))) three)
/-- ✱35·7 for any G: `G{(R ↾ β)'y} . ≡ . y ∈ β . G(R'y)`, for any R, β and y, -/
theorem qsym35_7 [Reducibility S] (β : Sym V (.cls l)) (y : Sym V l) (G : Sym V k → QF V) :
    QThm S (iff (symDesc ((R ↾ₖ β) ʻₖ y) G) (QF.and (y ∈ₖ β) (symDesc (R ʻₖ y) G))) :=
  have a := fun φ => qsym35_101 (S := S) R β (Arg.app k φ) y
  qiffOfUnder (E := y ∈ₖ β) (qimpIffTrans (qdescCongrUnder G fun φ => qimpIffTransL (a φ)
      (qimpIffSymm (QL.t4_73 _ _)))
      (qimpIffTransR (QL.t4_73 _ _) (QL.t4_3 _ _)))
    (qsyl (Kind.descE _) (qsyl (Arg.isKind k).exOf
        (QThm.mp (q10_11 fun φ => qsyl (qiffMp (a φ)) (QL.t3_27 _ _)) (qiffMp (q10_23 _ _)))))
    (QL.t3_26 _ _)
/-- and `E!(R ↾ β)'y . ≡ . y ∈ β . E!R'y`. -/
theorem qsym35_7E [Reducibility S] (β : Sym V (.cls l)) (y : Sym V l) :
    QThm S (iff (symE ((R ↾ₖ β) ʻₖ y)) (QF.and (y ∈ₖ β) (symE (R ʻₖ y)))) :=
  have a := fun φ => qsym35_101 (S := S) R β (Arg.app k φ) y
  qiffOfUnder (E := y ∈ₖ β) (qimpIffTrans (Kind.qimpEx fun _ => Kind.qimpAll fun φ => qimpIffIffCongr
      (qimpIffTransL (a φ) (qimpIffSymm (QL.t4_73 _ _))) (qput (QL.t4_2 _)))
          (qimpIffTransR (QL.t4_73 _ _) (QL.t4_3 _ _)))
    (qsyl (Arg.isKind k).exOf (QThm.mp (q10_11 fun φ => qsyl (qiffMp (a φ)) (QL.t3_27 _ _)) (qiffMp (q10_23 _ _))))
    (QL.t3_26 _ _)
/-- `(R ↾ β)'y = (R ↾ β)'z . ≡ . y, z ∈ β . R'y = R'z`, for any R, β, y and z. -/
theorem qlimSame [Reducibility S] (β : Sym V (.cls l)) (y z : Sym V l) :
    QThm S (iff (symDesc ((R ↾ₖ β) ʻₖ y) fun u => symDesc ((R ↾ₖ β) ʻₖ z) fun v => u =ₖ v)
      (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))) :=
  qiffTrans (qsym35_7 R β y _) (qiffTrans (qandCongrR _
      (qiffTrans (qdescIff _ fun φ => qiffTrans (qsym35_7 R β z fun v => Arg.app k φ =ₖ v)
    (QL.t4_3 _ _)) (qiffTrans (qiffSymm (qdescAnd _ _ _)) (QL.t4_3 _ _)))) (qiffSymm (QL.t4_32 _ _ _)))
/-- ✱71·55 `⊢ :: R ∈ 1 → Cls . ⊃ :. R ↾ β ∈ 1 → 1 . ≡ : y, z ∈ β . R'y = R'z . ⊃_{y,z} . y = z`. PM's Dem., with ✱35·7
    for both terms (`qlimSame`). -/
theorem q71_55 [Reducibility S] (β : Sym V (.cls l)) : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β))
      (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ z)))) :=
  qimpIffTransR (qsyl (q71_26 R β) (q71_54 (R ↾ₖ β)))
      (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp (qlimSame R β _ _) (QL.t4_84 _ _ _))
/-- `E!R'y . ⊃ : y = z . ⊃ . R'y = R'z`, for any R, y and z (✱30·37). -/
theorem qsameValue [Reducibility S] (y z : Sym V l) : QThm S (imp (symE (R ʻₖ y)) (imp (y =ₖ z)
    (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v))) :=
  QThm.mp (qmpIff (qsyl (QL.t3_26 _ _) (qiffMpr (qdescSameEq fun _ => QL.t4_2 _))) (qsyl (QL.t3_27 _ _)
    (Kind.ext_desc (R ʻₖ y) (F := fun u z => symDesc (R ʻₖ z) fun v => u =ₖ v) (fun _ => qextValue R _) y z)))
        (QL.t3_3 _ _ _)
/-- ✱71·56 with the class that ᗡ'R is. -/
theorem qoneOneSame [Reducibility S] (y z : Sym V l) : QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (y ∈ₖ symCdomCls R))
    (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))) :=
  qiffUnder (qsyl (qsyl (QL.t3_26 _ _) (qoneR (QL.t2_08 _))) (QThm.mp (q71_531 R y z) (QL.t3_3 _ _ _)))
    (qsyl (qsyl (QThm.mp (qoneL (QL.t2_08 _)) (QL.t3_45 _ _ _)) (qoneE R y)) (qsameValue R y z))
/-- ✱71·56 `⊢ :. R ∈ 1 → 1 . y ∈ ᗡ'R . ⊃ : R'y = R'z . ≡ . y = z`. PM's Dem.; ✱30·37 is `qsameValue`. -/
theorem q71_56 [Reducibility S] (y z : Sym V l) : QThm S
    (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ))
    (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))) :=
  qsyl (qandR (qiffMp (qinCdom R y))) (qoneOneSame R y z)
/-- ✱71·561 `⊢ :. R ∈ 1 → 1 . x ∈ D'R . ⊃ : R̆'x = R̆'y . ≡ . x = y`. ✱71·56 for R̆. -/
theorem q71_561 [Reducibility S] (x y : Sym V k) : QThm S
    (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ))
    (iff (symDesc (R̆ₖ ʻₖ x) fun u => symDesc (R̆ₖ ʻₖ y) fun v => u =ₖ v) (x =ₖ y))) :=
  qsyl (qandMono (qconvOne 𝟏ₖ 𝟏ₖ (QL.t2_08 _)) (qiffMp (qinDomConv R x))) (qoneOneSame R̆ₖ x y)
/-- ✱71·57 `⊢ :. R'y = R'z . ≡_{y,z} . y = z : ≡ : R ∈ 1 → 1 : (y) . E!R'y`. PM's Dem. The left member gives E!R'y for
    every y, and that asserts that some φ! gives R; so nothing is asked of R. -/
theorem q71_57 [Reducibility S] : QThm S (iff
    (symAll fun y => symAll fun z => iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z))
    (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun y => symE (R ʻₖ y)))) :=
  have one := q10_11_21 fun θ => qsyl (qsyl
      (q11_1 (fun φ θ => iff (symDesc (R ʻₖ Arg.app l φ) fun u => symDesc (R ʻₖ Arg.app l θ) fun v => u =ₖ v)
      (Arg.app l φ =ₖ Arg.app l θ)) θ θ) (qiffElimOf (S := S) ((Arg.isKind l).refl θ))) (Kind.descE _)
  have two := qsyl one (q71_166 R)
  qiffI (qcomp (qmprIff (q10_11_27 fun _ => q10_11_27 fun _ => QL.t3_26 _ _) (qsyl two (q71_54 R))) one)
    (q10_11_21 fun φ => q10_11_21 fun θ => qsyl (qandR (qsyl (q10_1 _ φ) (qsym33_43 R _)))
        (qoneOneSame R _ (Arg.app l θ)))
/-- Line (1) of ✱71·571, for the class that ᗡ'R is: `R ↾ β ∈ 1 → Cls . ≡ : y ∈ β ∩ ᗡ'R . ⊃_y . E!R'y`, for any R and
    β. -/
theorem qlimOne [Reducibility S] (β : Sym V (.cls l)) : QThm S (iff (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun y => imp (y ∈ₖ β ∩ₖ symCdomCls R) (symE (R ʻₖ y)))) :=
  qiffTrans (q71_16 (R ↾ₖ β)) (qiffTrans ((qrelCdom.is (qgivenLimCdom R β)).at (qextImgE _)) (q10_11_271 fun θ =>
    let y := Arg.app (V := V) l θ
    have e := qsym22_33 (S := S) β (symCdomCls R) y
    qiffTrans (qimpIffCongr (QThm.mp (qsym35_64 R β) (qextMemCls y _ _)) (qsym35_7E R β y))
      (qiffI (QThm.mp (QL.t3_27 _ _) (QL.t2_05 _ _ _))
          (qsyl (qcomp (qput (qsyl (qiffMp e) (QL.t3_26 _ _))) (QL.t2_08 _)) (QL.t3_43 _ _ _)))))
/-- ✱71·571 `⊢ :. y ∈ β . ⊃_y . E!R'y : ≡ . R ↾ β ∈ 1 → Cls . β ⊂ ᗡ'R`. PM's Dem.; line (1) is `qlimOne`. Its other
    lines are taken y by y, with ✱10·22. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star71_571_without_given`). -/
theorem q71_571 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)) :
    QThm S (iff (symAll fun y => imp (y ∈ₖ β) (symE (R ʻₖ y)))
      (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))) :=
  qiffTrans (qiffTrans (q10_11_271 fun θ =>
    let y := Arg.app (V := V) l θ
    have e := qsym22_33 (S := S) β (symCdomCls R) y
    qiffI (qcomp (QThm.mp (qsyl (qiffMp e) (QL.t3_26 _ _)) (QL.t2_06 _ _ _))
        (QThm.mp (qsym33_43 R y) (QL.t2_05 _ _ _)))
      (QThm.mp (qimpMpH (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) |> fun h => qsyl
          (qcomp (QL.t3_27 _ _) h) (qiffMpr e))
        (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (QL.t3_3 _ _ _))) (q10_22 _ _))
    (qiffSymm (qandIffCongr (qlimOne R β) ((qrelCdom.is hR).at (qextSubR β))))
/-- ✱71·572 `⊢ :. y ∈ β ∩ ᗡ'R . ⊃_y . E!R'y : ≡ . R ↾ β ∈ 1 → Cls` [✱71·571 . ✱35·351 . ✱22·43] From line (1) of
    ✱71·571 (`qlimOne`). Nothing is asked of R. -/
theorem q71_572 [Reducibility S] (β : Sym V (.cls l)) : QThm S (iff
    (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ β ∩ₖ γ) (symE (R ʻₖ y))) (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qiffTrans (q10_11_271 fun θ => QThm.mp (qiffOfBoth (qcdomGiven R _)
      (qsyl (qiffMp (qsym22_33 β (symCdomCls R) (Arg.app l θ)))
      (qsyl (QL.t3_27 _ _) (qsyl (qiffMpr (qinCdom R _)) (qcdomGiven R _))))
    (qrelCdom.atUnder (QL.t2_08 _) ((qmapInterR β).ext (qextMemCls (Arg.app l θ))))) (QL.t4_84 _ _ _))
        (qiffSymm (qlimOne R β))
section Pairs
variable {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l))
include hR
/-- ✱71·58 `⊢ :: y, z ∈ β . ⊃_{y,z} : R'y = R'z . ≡ . y = z :. ⊃ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡ'R`. PM's Dem., with ✱35·7 for
    both terms (`qlimSame`). R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star71_58_without_given`). -/
theorem q71_58 [Reducibility S] : QThm S (imp
    (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
      (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
    (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))) :=
  have one := qsyl (q10_11_21 fun θ => qsyl (q11_1 (fun φ θ => imp (QF.and (Arg.app l φ ∈ₖ β) (Arg.app l θ ∈ₖ β))
      (iff (symDesc (R ʻₖ Arg.app l φ) fun u => symDesc (R ʻₖ Arg.app l θ) fun v => u =ₖ v)
          (Arg.app l φ =ₖ Arg.app l θ))) θ θ)
      (qimpCongr (qiffMp (QL.t4_24 _)) (qsyl (qiffElimOf (S := S) ((Arg.isKind l).refl θ)) (Kind.descE _))))
          (qiffMp (q71_571 hR β))
  qcomp (qmprIff (q10_11_27 fun _ => q10_11_27 fun _ => qsyl (QThm.mp (QL.t3_26 _ _) (QL.t2_05 _ _ _))
      (qsyl (QL.t3_31 _ _ _) (QThm.mp (qiffMp (qlimSame R β _ _)) (QL.t2_06 _ _ _))))
    (qsyl (qsyl one (QL.t3_26 _ _)) (q71_54 (R ↾ₖ β)))) (qsyl one (QL.t3_27 _ _))
/-- ✱71·59 `⊢ :: y, z ∈ β . ⊃_{y,z} : R'y = R'z . ≡ . y = z :. ≡ . R ↾ β ∈ 1 → 1 . β ⊂ ᗡ'R`. PM's Dem., with ✱71·56
    for R ↾ β. R has the premise that some φ! gives it, which PM does not print (`not_qthm_star71_59_without_given`).
    -/
theorem q71_59 [Reducibility S] : QThm S (iff
    (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
      (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
    (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))) :=
  qiffI (q71_58 hR β) (q10_11_21 fun φ => q10_11_21 fun θ =>
    let y := Arg.app (V := V) l φ
    let z := Arg.app (V := V) l θ
    have inC : QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ) (imp (y ∈ₖ β) (y ∈ₖ symCdomCls (R ↾ₖ β)))) :=
      qimpImpTransR (qsyl (qcomp (qput (QL.t2_08 _)) (qsyl (qsubCdom R β) (q10_1 _ φ))) (QL.t3_43 _ _ _))
        (qsyl (qiffMpr (qsym22_33 _ _ y)) (qiffMpr (QThm.mp (qsym35_64 R β) (qextMemCls y _ _))))
    have h : QThm S (imp (QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
        (QF.and (y ∈ₖ β) (z ∈ₖ β)))
        (iff (symDesc ((R ↾ₖ β) ʻₖ y) fun u => symDesc ((R ↾ₖ β) ʻₖ z) fun v => u =ₖ v) (y =ₖ z))) :=
      qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
          (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) inC)))
        (qoneOneSame (R ↾ₖ β) y z)
    QThm.mp (qimpIffTrans (qsyl (QL.t3_27 _ _)
        (qimpIffTransR (QL.t4_73 _ _) (qiffTrans (QL.t4_3 _ _) (qiffSymm (qlimSame R β y z))))) h) (QL.t3_3 _ _ _))
end Pairs
end Equal

/-! ## ✱71·6 to ✱71·701 -/
section Couples
variable (R : Sym V (.rel k l))
/-- The class P̂{(∃y) . y ∈ ᗡ'R . P = (R'y) ↓ y} of ✱71·6. -/
@[reducible] def QF.symArrows (R : Sym V (.rel k l)) : Sym V (.cls (.rel k l)) := fun P =>
  symEx fun y => QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symDesc (R ʻₖ y) fun x => symCouple x y fun Q => P =ₖ Q)
/-- Its defining function is extensional. -/
theorem qextArrows [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) (symArrows R) :=
  Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_desc _ fun _ =>
    qextCouple fun _ => Kind.ext_eqL (Arg.isKind _) _)
/-- ✱71·6 `⊢ : R ∈ 1 → Cls . ⊃ . R = ṡ'P̂{(∃y) . y ∈ ᗡ'R . P = (R'y) ↓ y}`. Pair by pair, as in PM's Dem.: xRz gives P
    = (R'z) ↓ z with P = x ↓ z, and a P = (R'y) ↓ y that x has to z gives x = R'y and z = y (✱55·13). In (R'y) ↓ y the
    description R'y has the scope P = (R'y) ↓ y. -/
theorem q71_6 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R =ₖ ṡʻ(fun P => symEx fun y =>
    QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symDesc (R ʻₖ y) fun x => symCouple x y fun Q => P =ₖ Q)))) :=
  have hK := Arg.isKind (S := S) (V := V) (.rel k l)
  have gk := (Arg.isKind (S := S) (V := V) k).red_p
  have gl := (Arg.isKind (S := S) (V := V) l).red_p
  -- P = (R'y) ↓ y . ≡ . (∃w) . wRy . P = w ↓ y
  have s := fun P θ => qimpIffTransR (qoneSome (S := S) R (Arg.app l θ) fun x => symCouple x (Arg.app l θ) fun Q => P
      =ₖ Q)
    (q10_11_281 fun φ => qandCongrR _ (qcouple (gk φ) (gl θ) (Kind.ext_eqR hK P)))
  qrelEqUnder (qmemGiven R _) (qput (qgivenRSum _)) fun φ θ =>
    let x := Arg.app (V := V) k φ
    let z := Arg.app (V := V) l θ
    qiffUnder
      -- P is x ↓ z
      (QThm.mp (qsyl (qcomp
          (qsyl (qcomp (qsyl (QL.t3_27 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symHolds x R z))
              (qsyl (qsyl (qsym33_14 R φ θ) (QL.t3_27 _ _)) (qiffMpr (qinCdom R z))))
            (qmprIff (qsyl (qsyl (QL.t3_27 _ _) (qsyl (QL.t2_08 _)
                (QThm.mp (hK.reflX (qgivenPair x z)) (QL.t3_21 _ _))))
              (q10_24 (fun φ => QF.and (symHolds (Arg.app k φ) R z) (symPair x z =ₖ symPair (Arg.app k φ) z)) φ))
              (qsyl (QL.t3_26 _ _) (s (symPair x z) θ))))
                  (qsyl (q10_24 (fun θ => QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => Arg.app l θ ∈ₖ γ)
                (symDesc (R ʻₖ Arg.app l θ) fun w => symCouple w (Arg.app l θ) fun Q => symPair x z =ₖ Q)) θ)
                (qiffMpr (qsym20_3 (qextArrows R) (qgivenPair x z)))))
          (qput (QThm.mp (qandI ((Arg.isKind k).refl φ) ((Arg.isKind l).refl θ)) (qiffMpr (qpairAt x x z z)))))
        (qsyl (Kind.ex_at (G := fun P => QF.and (P ∈ₖ symArrows R) (symHolds x P z))
            (Kind.ext_and (qextMem _) (qextHoldsAny x z)) (qgivenPair x z))
          (qiffMpr (q41_11 (symArrows R) x z)))) (QL.t3_3 _ _ _))
      (qimpImpTrans (qput (qiffMp (q41_11 (symArrows R) x z))) (QThm.mp (qexR fun π =>
        let P := Arg.app (V := V) (.rel k l) π
        have c2 : ∀ η ω, QThm S (imp (QF.and (symHolds (Arg.app k ω) R (Arg.app l η))
            (P =ₖ symPair (Arg.app k ω) (Arg.app l η)))
            (imp (symHolds x P z) (symHolds x R z))) := fun η ω =>
          let w := Arg.app (V := V) k ω
          let y := Arg.app (V := V) l η
          have e := qsyl (qimpMpH (QL.t3_27 (QF.and (symHolds w R y) (P =ₖ symPair w y)) (symHolds x P z))
            (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl (qextHoldsAny x z P (symPair w y)) (QL.t3_26 _ _))))
                (qiffMp (qpairAt x w z y))
          QThm.mp (qmprIff (qmprIff (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
              (qsyl (qsyl e (QL.t3_26 _ _)) (qextHoldsL R y x w)))
            (qsyl (qsyl e (QL.t3_27 _ _)) (qextHoldsR R x z y))) (QL.t3_3 _ _ _)
        qsyl (qcomp (qsyl (qandR (qsyl (QL.t3_26 _ _) (qiffMp (qsym20_3 (qextArrows R) (hK.red_p π))))) (qexR fun η =>
            qsyl (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (s P η)))
              (QThm.mp (q10_11 fun ω => c2 η ω) (qiffMp (q10_23 _ _))))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
                  (qsyl (QL.t3_22 _ _) (QL.t3_35 _ _))) (QL.t3_3 _ _ _)))
end Couples
section Images2
/-- `T ∈ 1 → Cls . ⊃ : wTx . ⊃ . T⃗'x = ι'w`, for the classes that T⃗'x and ι'w are, and values of the apparent
    variables w and x. -/
theorem qoneReferents [Reducibility S] (T : Sym V (.rel k l)) (φ : V k.ty) (θ : V l.ty) : QThm S
    (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (imp (symHolds (Arg.app k φ) T (Arg.app l θ)) (symRefCls T (Arg.app l θ) =ₖ symUnit (Arg.app k φ)))) :=
  let w := Arg.app (V := V) k φ
  let x := Arg.app (V := V) l θ
  QThm.mp (qclsEqUnder (qput ((qkfunReferents T).1 x)) (qput (qkfunUnit.1 w)) fun η =>
    qimpIffTransL (qmemReferents T _ x) (qimpIffTransR (qiffUnder
      (QThm.mp (qimpMpH (qsyl (QL.t2_08 _) (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
        (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (qoneGives (QL.t2_08 _)) (quniqAny T (Arg.app k η) w x))))
            (QL.t3_3 _ _ _))
      (qsyl (QL.t3_27 _ _) (QThm.mp (qsyl (qextHoldsL T x (Arg.app k η) w) (QL.t3_27 _ _)) (QL.t2_04 _ _ _))))
      (qiffSymm (qmemUnit _ w)))) (QL.t3_3 _ _ _)
/-- The lines of ✱71·61 to ✱71·613: `T ∈ 1 → Cls . ⊃ . Q'''A''(C ∩ α) = B''T''α`, for a relation A that belongs to F
    and a relation B that belongs to E, if Fx and the class that T⃗'x is agree at every value of the apparent variable
    x, Ew and the class that Q⃗'w is agree at every value of the apparent variable w, and x ∈ C is equivalent to (∃w)
    . wTx at every value of the apparent variable x; any Q and α. -/
theorem qtwoImages [Reducibility S] {T : Sym V (.rel k l)} {A : Sym V (.rel (.cls k) l)}
    {F : Sym V l → Sym V (.cls k)}
    (hA : KRel S A F) (hF : ∀ θ, QThm S (F (Arg.app l θ) =ₖ symRefCls T (Arg.app l θ))) {Q : Sym V (.rel j k)}
    {B : Sym V (.rel (.cls j) k)} {E : Sym V k → Sym V (.cls j)} (hB : KRel S B E)
    (hE : ∀ φ, QThm S (E (Arg.app k φ) =ₖ symRefCls Q (Arg.app k φ))) {C : Sym V (.cls l)}
    (hC : ∀ θ, QThm S (iff (Arg.app l θ ∈ₖ C) (symEx fun w => symHolds w T (Arg.app l θ)))) (α : Sym V (.cls l)) :
    QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (Q ʻʻʻₖ A ʻʻₖ (C ∩ₖ α) =ₖ B ʻʻₖ T ʻʻₖ α)) :=
  qsymEqH (qsymGivenImg _ _) (qsymGivenImg _ _) fun ψ =>
    let β := Arg.app (V := V) (.cls j) ψ
    have hj := Arg.isKind (S := S) (V := V) (.cls j)
    have hψ : Kind.Ext S (Arg.el (.cls k)) fun γ => β =ₖ Q ʻʻₖ γ := (qmapImg Q).ext (Kind.ext_eqR hj β)
    have two : ∀ φ θ, QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (imp (symHolds (Arg.app k φ) T (Arg.app l θ))
        (iff (β =ₖ Q ʻʻₖ F (Arg.app l θ)) (β =ₖ E (Arg.app k φ))))) := fun φ θ =>
      qimpImpTransR (qoneReferents T φ θ) (qsyl (hψ _ _) (qiffMp (qiffIffCongr
        (qiffSymm (QThm.mp (hF θ) (hψ _ _))) (qiffTrans
            (QThm.mp (QThm.mp ((Arg.isKind k).red_p φ) (qimgUnit Q (QL.t2_08 _)))
          (hj.congrR _ _ β)) (qiffSymm (QThm.mp (hE φ) (hj.congrR _ _ β)))))))
    qimpIffTransL (qiffTrans (qsym37_103 Q β _) (hA.exImg _ hψ)) (qimpIffTransR (qimpIffTrans (Kind.qimpEx fun θ =>
        let x := Arg.app (V := V) l θ
        qimpIffTransL (qiffTrans (qandCongrL _ (qiffTrans (qsym22_33 C α x)
            (qiffTrans (qandCongrL _ (hC θ)) (QL.t4_3 _ _))))
          (qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (qiffSymm (qex_and_perm _ _)))))
          (qsyl (qimpIffTrans (Kind.qimpEx fun φ => qsyl (two φ θ) (qiffMp (QL.t5_32 _ _ _)))
            (qimpIffSymm (qoneSome T x fun w => β =ₖ E w))) (qandCongrRImp _ _ _)))
      (qimpIffSymm (q71_45 T α fun w => β =ₖ E w))) (qiffSymm (hB.mem β _)))
variable (T : Sym V (.rel k l))
/-- ✱71·61 `⊢ : T ∈ 1 → Cls . ⊃ . Q'''T⃗''(ᗡ'T ∩ α) = Q⃗''T''α`. PM's Dem. (`qtwoImages`): for x ∈ ᗡ'T ∩ α, Q''T⃗'x =
    Q⃗'T'x, by ✱53·31 and ✱53·301. -/
theorem q71_61 [Reducibility S] (Q : Sym V (.rel j k)) (α : Sym V (.cls l)) : QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ T) fun γ => Q ʻʻʻₖ T⃗ₖ ʻʻₖ (γ ∩ₖ α) =ₖ Q⃗ₖ ʻʻₖ T ʻʻₖ α)) :=
  have r := fun {n i : Arg} (R : Sym V (.rel n i)) θ => (Arg.isKind (S := S) (V := V) _).reflX
      ((qkfunReferents R).1 (Arg.app i θ))
  qcdomPut (qmemGiven T _) ((KMap.comp (qmapImg (symEps Q)) (KMap.comp (qmapImg T⃗ₖ) (qmapInterL α))).ext
      (Kind.ext_eqL (Arg.isKind _) _))
    (qtwoImages (qrelReferents T) (r T) (qrelReferents Q) (r Q) (fun _ => qsym33_131 T _) α)
/-- ✱71·611 `⊢ : T ∈ Cls → 1 . ⊃ . Q'''T⃖''(D'T ∩ α) = Q⃗''T̆''α`. The lines of ✱71·61 for T̆. -/
theorem q71_611 [Reducibility S] (Q : Sym V (.rel j l)) (α : Sym V (.cls k)) : QThm S (imp (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐃ₖ ʻₖ T) fun γ => Q ʻʻʻₖ T⃖ₖ ʻʻₖ (γ ∩ₖ α) =ₖ Q⃗ₖ ʻʻₖ T̆ₖ ʻʻₖ α)) :=
  qdomPut (qmemGiven T _) ((KMap.comp (qmapImg (symEps Q)) (KMap.comp (qmapImg T⃖ₖ) (qmapInterL α))).ext
      (Kind.ext_eqL (Arg.isKind _) _))
    (qsyl (qconvMany T) (qtwoImages (qrelRelata T) (fun _ => qsymEqSymm (qrefConv T _)) (qrelReferents Q)
      (fun θ => (Arg.isKind _).reflX ((qkfunReferents Q).1 (Arg.app _ θ))) (fun θ => qiffTrans (qsym33_13 T _)
        (q10_11_281 fun _ => qiffSymm (qsym31_11 T (Arg.app k θ) _))) α))
/-- ✱71·612 `⊢ : T ∈ 1 → Cls . ⊃ . Q̆'''T⃗''(ᗡ'T ∩ α) = Q⃖''T''α`. The lines of ✱71·61 for Q̆. -/
theorem q71_612 [Reducibility S] (Q : Sym V (.rel k j)) (α : Sym V (.cls l)) : QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ T) fun γ => Q̆ₖ ʻʻʻₖ T⃗ₖ ʻʻₖ (γ ∩ₖ α) =ₖ Q⃖ₖ ʻʻₖ T ʻʻₖ α)) :=
  qcdomPut (qmemGiven T _) ((KMap.comp (qmapImg (symEps Q̆ₖ)) (KMap.comp (qmapImg T⃗ₖ) (qmapInterL α))).ext
      (Kind.ext_eqL (Arg.isKind _) _))
    (qtwoImages (qrelReferents T) (fun θ => (Arg.isKind _).reflX ((qkfunReferents T).1 (Arg.app _ θ))) (qrelRelata Q)
      (fun _ => qsymEqSymm (qrefConv Q _)) (fun _ => qsym33_131 T _) α)
/-- ✱71·613 `⊢ : T ∈ Cls → 1 . ⊃ . Q̆'''T⃖''(D'T ∩ α) = Q⃖''T̆''α`. The lines of ✱71·61 for Q̆ and T̆. -/
theorem q71_613 [Reducibility S] (Q : Sym V (.rel l j)) (α : Sym V (.cls k)) : QThm S (imp (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐃ₖ ʻₖ T) fun γ => Q̆ₖ ʻʻʻₖ T⃖ₖ ʻʻₖ (γ ∩ₖ α) =ₖ Q⃖ₖ ʻʻₖ T̆ₖ ʻʻₖ α)) :=
  qdomPut (qmemGiven T _) ((KMap.comp (qmapImg (symEps Q̆ₖ)) (KMap.comp (qmapImg T⃖ₖ) (qmapInterL α))).ext
      (Kind.ext_eqL (Arg.isKind _) _))
    (qsyl (qconvMany T) (qtwoImages (qrelRelata T) (fun _ => qsymEqSymm (qrefConv T _)) (qrelRelata Q)
      (fun _ => qsymEqSymm (qrefConv Q _)) (fun θ => qiffTrans (qsym33_13 T _)
        (q10_11_281 fun _ => qiffSymm (qsym31_11 T (Arg.app k θ) _))) α))
/-- ✱71·7 `⊢ :. Q ∈ 1 → Cls . ⊃ : xP | Qz . ≡ . xP(Q'z)`. By the first link of ✱71·33 with xPy for ψy (`qoneSome`),
    and ✱34·1; PM has ✱71·36 with ✱13·195 for it. -/
theorem q71_7 [Reducibility S] (Q : Sym V (.rel k l)) (P : Sym V (.rel j k)) (x : Sym V j) (z : Sym V l) :
    QThm S (imp (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (symHolds x (P ❘ₖ Q) z) (symDesc (Q ʻₖ z) fun y => symHolds x P y))) :=
  qimpIffTransL (qiffTrans (qsym34_1 P Q x z) (q10_11_281 fun _ => QL.t4_3 _ _))
      (qimpIffSymm (qoneSome Q z fun y => symHolds x P y))
/-- ✱71·701 `⊢ :. Q ∈ Cls → 1 . ⊃ : xQ | Pz . ≡ . (Q̆'x)Pz`. ✱71·7 for Q̆. -/
theorem q71_701 [Reducibility S] (Q : Sym V (.rel k l)) (P : Sym V (.rel l m)) (x : Sym V k) (z : Sym V m) :
    QThm S (imp (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (symHolds x (Q ❘ₖ P) z) (symDesc (Q̆ₖ ʻₖ x) fun y => symHolds y P z))) :=
  qimpIffTransL (qiffTrans (qsym34_1 Q P x z) (q10_11_281 fun _ => qandCongrL _ (qiffSymm (qsym31_11 Q x _))))
    (qimpIffSymm (qsyl (qconvMany Q) (qoneSome Q̆ₖ x fun y => symHolds y P z)))
/-- PM's other Dem. of ✱71·25 (pp. 453–454), from ✱70·6. In ✱70·6 α occurs in both members, so that R relates things
    of one kind; PM puts 1 for it, and with R and S as in ✱71·25 the two 1's may be of different kinds. `qprodSided`
    has a letter of its own for the second. -/
theorem check_star71_25_alternative [Reducibility S] (R : Sym V (.rel j k)) (T : Sym V (.rel k l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (R ❘ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  have one : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ιₖ ʻₖ Λₖ) fun κ => R ʻʻʻₖ 𝟏ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ)) :=
    qmprIff (qmprIff (q10_11_21 fun ψ => QThm.mp
        (qoneElim (S := S) (k := k) (C := fun γ => imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ʻʻₖ γ ∈ₖ 𝟏ₖ ∪ₖ symUnit Λₖ))
        (Kind.ext_imp (Kind.ext_const _) ((qmapImg R).ext (qextMem _))) (fun φ => qmprIff
          (qsyl (qmpIff (QL.t2_08 _) (qleftAll 𝟏ₖ (qmemGiven R _))) (q10_1 _ φ))
          (qput (QThm.mp (QThm.mp ((Arg.isKind k).red_p φ) (qimgUnit R (QL.t2_08 _))) (qextMem _ _ _))))
              (Arg.app (.cls k) ψ)) (QL.t2_04 _ _ _))
      (qput ((qrelEps R).allImg 𝟏ₖ (qextMem _)))) (qput (qnullIs.at (qextSubUnion _ 𝟏ₖ)))
  qsyl (qsyl (QL.t3_22 _ _) (qandR one)) (qprodSided 𝟏ₖ R T 𝟏ₖ)
end Images2

/-! ## The notions for terms -/

/-- ✱71·17, ✱71·33 and ✱71·46 without a premise, for a relation R between terms, any function ψ of a term, and classes
    α and β of terms. In the first the right member is in the notation of the earlier files. -/
theorem check_star71_terms [Reducibility S] {a b : Ty} (R : Sym V (.rel (.ind a) (.ind b))) (y : V b)
    (ψ : V a → QF V) (α : Sym V (.cls (.ind a))) (β : Sym V (.cls (.ind b))) :
    QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (.all fun x : V a => .all fun x' : V a => .all fun z : V b =>
      imp (QF.and (relHolds x R z) (relHolds x' R z)) (ident x x'))) ∧
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and
      (iff (symDesc (R ʻₖ y) ψ) (symEx fun x => QF.and (symHolds x R y) (ψ x)))
      (iff (symEx fun x => QF.and (symHolds x R y) (ψ x))
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symAll fun x => imp (symHolds x R y) (ψ x)))))) ∧
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ⊂ₖ R ʻʻₖ β)) (α =ₖ R ʻʻₖ (R̆ₖ ʻʻₖ α ∩ₖ β))) :=
  ⟨q71_17 (Arg.given_rel R), q71_33 R y (Kind.ext_ind ψ), q71_46 R (Arg.given_cls α) β⟩

/-! ## What the premises are for -/

/-- R ∈ 1 → 1 under H, if xRy is false for every x and y under H, for an R that a predicative function gives. -/
theorem qoneEmpty [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} (hR : QThm S (symGiven R))
    (h : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) R (Arg.app l θ))))) :
    QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qsyl (qcomp
    (q10_11_21 fun φ => q10_11_21 fun _ => q10_11_21 fun ζ => qsyl (h φ ζ)
        (qsyl (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
      (QL.t2_21 _ _)))
    (q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun _ => qsyl (h φ θ)
        (qsyl (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
      (QL.t2_21 _ _)))) (qiffMpr (q71_172 hR))
/-- Λ̇ is in 1 → Cls, in Cls → 1 and in 1 → 1 (✱72·1). -/
theorem qnullOne [Reducibility S] : QThm S ((Λ̇ₖ : Sym V (.rel k l)) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∧
    QThm S ((Λ̇ₖ : Sym V (.rel k l)) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) ∧ QThm S ((Λ̇ₖ : Sym V (.rel k l)) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  have n := QThm.mp ((Arg.isKind (.rel k l)).reflX qgivenRNull)
      (qoneEmpty (S := S) (V := V) (k := k) (l := l) qgivenRNull
    fun φ θ => qput (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)))
  ⟨QThm.mp n (qoneL (QL.t2_08 _)), QThm.mp n (qoneR (QL.t2_08 _)), n⟩
/-- 𝐈 is in 1 → Cls and in Cls → 1 (so ✱72·17, by ✱71·103). -/
theorem qidentOne [Reducibility S] : QThm S ((𝐈ₖ : Sym V (.rel k k)) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∧
    QThm S ((𝐈ₖ : Sym V (.rel k k)) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) :=
  have hK := Arg.isKind (S := S) (V := V) k
  ⟨QThm.mp (q10_11 fun _ => q10_11 fun _ => q10_11 fun _ => qsyl (qandMono (qiffMp (q50_1 _ _))
      (qsyl (qiffMp (q50_1 _ _)) (hK.symm _ _))) (hK.trans _ _ _)) (qiffMpr (q71_17 qgivenIdent)),
    QThm.mp (q10_11 fun _ => q10_11 fun _ => q10_11 fun _ => qsyl (qandMono (qsyl (qiffMp (q50_1 _ _)) (hK.symm _ _))
      (qiffMp (q50_1 _ _))) (hK.trans _ _ _)) (qiffMpr (q71_171 qgivenIdent))⟩
/-- `∃!(A'Y ∩ A'Z) . ⊃ . g`, if ∃!FY implies g for every Y, for a relation A that belongs to the function F. -/
theorem qoffMeet [Reducibility S] {A : Sym V (.rel (.cls m) l)} {F : Sym V l → Sym V (.cls m)} {g : QF V}
    (h : KRel S A F)
    (hF : ∀ θ, QThm S (imp (∃!ₖ F (Arg.app l θ)) g)) (φ θ : V l.ty) :
    QThm S (imp (symDesc (A ʻₖ Arg.app l φ) fun γ => symDesc (A ʻₖ Arg.app l θ) fun δ => ∃!ₖ γ ∩ₖ δ) g) :=
  have g := fun φ => h.is ((Arg.isKind (S := S) l).red_p φ)
  qsyl (qiffMp ((g φ).at2 (g θ) (fun δ => (qmapInterL δ).ext qextNonempty) qextNonemptyInter)) (qsyl
    (q10_11_28 fun _ => qsyl (qiffMp (qsym22_33 _ _ _)) (QL.t3_26 _ _)) (hF φ))
/-- If no predicative function gives R, then R̆ is in 1 → 1, -/
theorem qoffConv [Reducibility S] (R : Sym V (.rel k l)) : QThm S (imp (.neg (symGiven R)) (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qoneEmpty (qkfunConv.1 R) fun φ θ => QThm.mp (qsyl (qiffMp (qsym31_11 R (Arg.app k θ) (Arg.app l φ)))
    (qholdsGivenM _ R _)) (QL.t2_16 _ _)
/-- and `R ⪽ T` for any T. -/
theorem qoffSub [Reducibility S] (R T : Sym V (.rel k l)) : QThm S (imp (.neg (symGiven R)) (R ⪽ₖ T)) :=
  q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qholdsGivenM _ R _)
/-- Identical things φ and θ have ψφ and ψθ equivalent, if the half `(∃x) . x = φ . ψx . ⊃ : x = φ . ⊃_x . ψx` holds
    for every φ. J stands for the relation of identity. -/
theorem qextOfOne [Reducibility S] {ψ : Sym V k → QF V} {J : V k.ty → V k.ty → QF V}
    (hJ : ∀ θ φ, QThm S (iff (J θ φ) (Arg.app k θ =ₖ Arg.app k φ)))
    (h : ∀ φ, QThm S (imp (ex fun θ => QF.and (J θ φ) (ψ (Arg.app k θ)))
        (.all fun θ => imp (J θ φ) (ψ (Arg.app k θ)))))
    (φ θ : V k.ty) : QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (iff (ψ (Arg.app k θ)) (ψ (Arg.app k φ)))) :=
  qextOfHalf (fun φ θ => qsyl (qiffMpr (hJ θ φ)) (QThm.mp (qsyl (qsyl (qcomp
    (qput (QThm.mp ((Arg.isKind k).refl φ) (qiffMpr (hJ φ φ)))) (QL.t2_08 _))
      (q10_24 (fun θ => QF.and (J θ φ) (ψ (Arg.app k θ))) φ)) (qsyl (h φ) (q10_1 _ θ))) (QL.t2_04 _ _ _))) φ θ
/-- The same from ✱71·44 for the class ι'φ, for a J in 1 → Cls that is the relation of identity. -/
theorem qextOfImg [Reducibility S] {ψ : Sym V k → QF V} {J : Sym V (.rel k k)}
    (hJ : ∀ θ φ, QThm S (iff (symHolds (Arg.app k θ) J (Arg.app k φ)) (Arg.app k θ =ₖ Arg.app k φ)))
    (m : QThm S (J ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (h : ∀ φ, QThm S
        (iff (symAll fun x => imp (x ∈ₖ J ʻʻₖ symUnit (Arg.app k φ)) (ψ x))
      (symAll fun y => imp (y ∈ₖ symUnit (Arg.app k φ)) (symDesc (J ʻₖ y) ψ))))
    (φ θ : V k.ty) : QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (iff (ψ (Arg.app k θ)) (ψ (Arg.app k φ)))) :=
  have b : ∀ φ η, QThm S (imp (ψ (Arg.app k φ))
      (imp (Arg.app k η ∈ₖ symUnit (Arg.app k φ)) (symDesc (J ʻₖ Arg.app k η) ψ))) :=
    fun φ η => QThm.mp (qsyl (qcomp (qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qmemUnit _ _)) (qsyl ((Arg.isKind k).symm _ _)
        (qiffMpr (hJ φ η))))) (QL.t3_26 _ _))
      (qsyl (q10_24 (fun θ => QF.and (symHolds (Arg.app k θ) J (Arg.app k η)) (ψ (Arg.app k θ))) φ)
        (qiffMpr (QThm.mp m (qoneSome J (Arg.app k η) ψ))))) (QL.t3_3 _ _ _)
  qextOfHalf (fun φ θ => qsyl
    (qsyl (qcomp (qput (QThm.mp ((Arg.isKind k).refl φ) (qiffMpr (qmemUnit _ _)))) (qiffMpr (hJ θ φ)))
      (qimgHas J (Arg.app k θ) (Arg.app k φ) (symUnit (Arg.app k φ))))
    (QThm.mp (qsyl (q10_11_21 (b φ)) (qsyl (qiffMpr (h φ)) (q10_1 _ θ))) (QL.t2_04 _ _ _))) φ θ

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱71·11 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if
    no φ! gives R, then xRy is false for every x and y, the right member holds, and the left asserts that one does. -/
theorem not_qthm_star71_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffAll (qrelReferents _) (qreferentsGiven _) _))
/-- The same for ✱71·111. -/
theorem not_qthm_star71_111_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffAll (qrelRelata _) (qrelataGiven _) _))
/-- The same for ✱71·112. -/
theorem not_qthm_star71_112_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ 𝟏ₖ ∪ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qcomp (qoffAll (qrelReferents _) (qreferentsGiven _) _) (qoffAll (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱71·12. -/
theorem not_qthm_star71_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ 𝟏ₖ ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffAdd (qrelReferents _) (qreferentsGiven _) _))
/-- The same for ✱71·121. -/
theorem not_qthm_star71_121_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ 𝟏ₖ ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffAdd (qrelRelata _) (qrelataGiven _) _))
/-- The same for ✱71·122. -/
theorem not_qthm_star71_122_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (QF.and (symAll fun y => symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ 𝟏ₖ ∪ₖ κ)
        (symAll fun x => symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ Λₖ) fun κ => γ ∈ₖ 𝟏ₖ ∪ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qcomp (qoffAdd (qrelReferents _) (qreferentsGiven _) _) (qoffAdd (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱71·13. -/
theorem not_qthm_star71_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun y => .or (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ 𝟏ₖ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffOr (qrelReferents _) (qreferentsGiven _) _))
/-- The same for ✱71·131. -/
theorem not_qthm_star71_131_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (symAll fun x => .or (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ 𝟏ₖ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ =ₖ Λₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffOr (qrelRelata _) (qrelataGiven _) _))
/-- The same for ✱71·132. -/
theorem not_qthm_star71_132_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (symAll fun y => .or (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ 𝟏ₖ)
        (symDesc (R⃗ₖ ʻₖ y) fun γ => γ =ₖ Λₖ)) (symAll fun x => .or (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ 𝟏ₖ)
        (symDesc (R⃖ₖ ʻₖ x) fun γ => γ =ₖ Λₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qcomp (qoffOr (qrelReferents _) (qreferentsGiven _) _) (qoffOr (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱71·14. -/
theorem not_qthm_star71_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ 𝟏ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffSome (qrelReferents _) (qreferentsGiven _) _))
/-- The same for ✱71·141. -/
theorem not_qthm_star71_141_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ 𝟏ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffSome (qrelRelata _) (qrelataGiven _) _))
/-- The same for ✱71·142. -/
theorem not_qthm_star71_142_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (QF.and (symAll fun y => imp (symDesc (R⃗ₖ ʻₖ y) fun γ => ∃!ₖ γ) (symDesc (R⃗ₖ ʻₖ y) fun γ => γ ∈ₖ 𝟏ₖ))
        (symAll fun x => imp (symDesc (R⃖ₖ ʻₖ x) fun γ => ∃!ₖ γ) (symDesc (R⃖ₖ ʻₖ x) fun γ => γ ∈ₖ 𝟏ₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qcomp (qoffSome (qrelReferents _) (qreferentsGiven _) _) (qoffSome (qrelRelata _) (qrelataGiven _) _)))
/-- The same for ✱71·15. -/
theorem not_qthm_star71_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ 𝟏ₖ ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffDom (qrelReferents _) (qreferentsGiven _) _ (qkfunReferents _).given))
/-- The same for ✱71·151. -/
theorem not_qthm_star71_151_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ 𝟏ₖ ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffDom (qrelRelata _) (qrelataGiven _) _ (qkfunRelata _).given))
/-- The same for ✱71·152. -/
theorem not_qthm_star71_152_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (QF.and (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ 𝟏ₖ ∪ₖ κ)
        (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun μ => symDesc (ιₖ ʻₖ Λₖ) fun κ => μ ⊂ₖ 𝟏ₖ ∪ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qcomp (qoffDom (qrelReferents _) (qreferentsGiven _) _ (qkfunReferents _).given)
        (qoffDom (qrelRelata _) (qrelataGiven _) _ (qkfunRelata _).given)))
/-- The same for ✱71·163. -/
theorem not_qthm_star71_163_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (symAll fun y => iff (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symE (R ʻₖ y)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (q10_11_21 fun _ => qsyl (qcomp (QThm.mp (qcdomGiven _ _) (QL.t2_16 _ _)) (QThm.mp (qvalueGivenRel _ _)
      (QL.t2_16 _ _))) (QL.t5_21 _ _)))
/-- The same for ✱71·164. -/
theorem not_qthm_star71_164_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (symAll fun x => iff (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symE (R̆ₖ ʻₖ x)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (q10_11_21 fun _ => qsyl (qcomp (QThm.mp (qdomGiven _ _) (QL.t2_16 _ _))
        (QThm.mp (qsyl (qconvValueDom _ _) (qsyl (qiffMpr (qinDom _ _)) (qdomGiven _ _)))
      (QL.t2_16 _ _))) (QL.t5_21 _ _)))
/-- The same for ✱71·165. -/
theorem not_qthm_star71_165_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (QF.and (symAll fun y => iff (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symE (R ʻₖ y)))
        (symAll fun x => iff (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symE (R̆ₖ ʻₖ x))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qcomp (q10_11_21 fun _ => qsyl (qcomp (QThm.mp (qcdomGiven _ _) (QL.t2_16 _ _)) (QThm.mp (qvalueGivenRel _ _)
      (QL.t2_16 _ _))) (QL.t5_21 _ _))
    (q10_11_21 fun _ => qsyl (qcomp (QThm.mp (qdomGiven _ _) (QL.t2_16 _ _))
        (QThm.mp (qsyl (qconvValueDom _ _) (qsyl (qiffMpr (qinDom _ _)) (qdomGiven _ _)))
      (QL.t2_16 _ _))) (QL.t5_21 _ _))))
/-- The same for ✱71·17. -/
theorem not_qthm_star71_17_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symAll fun x => symAll fun y => symAll fun z => imp (QF.and
        (symHolds x R z) (symHolds y R z)) (x =ₖ y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (q10_11_21 fun _ => q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_26 _ _) (qholdsGivenM _ _ _))))
/-- The same for ✱71·171. -/
theorem not_qthm_star71_171_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symAll fun x => symAll fun y => symAll fun z => imp (QF.and
        (symHolds x R y) (symHolds x R z)) (y =ₖ z))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (q10_11_21 fun _ => q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_26 _ _) (qholdsGivenM _ _ _))))
/-- The same for ✱71·172. -/
theorem not_qthm_star71_172_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (symAll fun x => symAll fun y => symAll fun z => imp (QF.and
        (symHolds x R z) (symHolds y R z)) (x =ₖ y)) (symAll fun x => symAll fun y => symAll fun z => imp
        (QF.and (symHolds x R y) (symHolds x R z)) (y =ₖ z)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qcomp (q10_11_21 fun _ => q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven
        (qsyl (QL.t3_26 _ _) (qholdsGivenM _ _ _)))
    (q10_11_21 fun _ => q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_26 _ _) (qholdsGivenM _ _ _)))))
/-- The same for ✱71·18. -/
theorem not_qthm_star71_18_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symAll fun x => symAll fun y => imp
        (symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ y) fun δ => ∃!ₖ γ ∩ₖ δ) (x =ₖ y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qoffMeet (qrelRelata _) (qrelataGiven _) _ _)))
/-- The same for ✱71·181. -/
theorem not_qthm_star71_181_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symAll fun y => symAll fun z => imp
        (symDesc (R⃗ₖ ʻₖ y) fun γ => symDesc (R⃗ₖ ʻₖ z) fun δ => ∃!ₖ γ ∩ₖ δ) (y =ₖ z))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven (qoffMeet (qrelReferents _) (qreferentsGiven _) _ _)))
/-- The same for ✱71·182. -/
theorem not_qthm_star71_182_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
        (symAll fun x => symAll fun y => imp (.or (symDesc (R⃖ₖ ʻₖ x) fun γ => symDesc (R⃖ₖ ʻₖ y) fun δ => ∃!ₖ γ ∩ₖ δ)
        (symDesc (R⃗ₖ ʻₖ x) fun γ => symDesc (R⃗ₖ ʻₖ y) fun δ => ∃!ₖ γ ∩ₖ δ)) (x =ₖ y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (q10_11_21 fun _ => q10_11_21 fun _ => qnotGiven
        (QThm.mp (qandI (qoffMeet (qrelRelata _) (qrelataGiven _) _ _)
        (qoffMeet (qrelReferents _) (qreferentsGiven _) _ _))
    (QL.t3_44 _ _ _))))
/-- The same for ✱71·21. -/
theorem not_qthm_star71_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R̆ₖ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoneR (qoffConv _)))
/-- The same for ✱71·211. -/
theorem not_qthm_star71_211_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoneL (qoffConv _)))
/-- The same for ✱71·212. -/
theorem not_qthm_star71_212_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qmemGiven _ _)
    (qoffConv _))
/-- ✱71·22 is not a theorem for every Lean function S (here `T`) of the type of a relation between classes, in any
    system, although a predicative function gives R: at R = Λ̇, if no φ! gives S, then S ⪽ Λ̇ holds, and the
        consequent
    asserts that one does. -/
theorem not_qthm_star71_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (T ⪽ₖ R)) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel)) (qmemGiven _ _)
      (qcomp (qput qnullOne.1) (qoffSub _ _)))
/-- The same for ✱71·221. -/
theorem not_qthm_star71_221_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel)) (qmemGiven _ _)
      (qcomp (qput qnullOne.2.1) (qoffSub _ _)))
/-- The same for ✱71·222. -/
theorem not_qthm_star71_222_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ⪽ₖ R)) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel)) (qmemGiven _ _)
      (qcomp (qput qnullOne.2.2) (qoffSub _ _)))
/-- ✱71·35 is not a theorem for every such function S, in any system, although a predicative function gives R: at R
    = Λ̇, if no φ! gives S, then y ∈ ᗡ'R ∪ ᗡ'S, a proposition about ᗡ'S, is false for every y, so that the left member
    holds, and the right asserts that one does. -/
theorem not_qthm_star71_35_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
        (iff (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => y ∈ₖ γ ∪ₖ δ)
        (symDesc (R ʻₖ y) fun x => symDesc (T ʻₖ y) fun z => x =ₖ z)) (R =ₖ T))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (QThm.mp qnullOne.1 (qthm_withRed (h Λ̇ₖ taggedRel)))) (qeqGivenR _ _)
    (q10_11_21 fun _ => qnotGiven (qdescOut _ fun _ => qcdomGiven _ _)))
/-- The same for ✱71·351. -/
theorem not_qthm_star71_351_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
        (iff (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => x ∈ₖ γ ∪ₖ δ)
        (symDesc (R̆ₖ ʻₖ x) fun y => symDesc (T̆ₖ ʻₖ x) fun z => y =ₖ z)) (R =ₖ T))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (QThm.mp qnullOne.2.1 (qthm_withRed (h Λ̇ₖ taggedRel))))
      (qeqGivenR _ _)
    (q10_11_21 fun _ => qnotGiven (qdescOut _ fun _ => qdomGiven _ _)))
/-- The same for ✱71·352, by its first link. -/
theorem not_qthm_star71_352_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R T : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and
        (iff (symAll fun y => imp (symDesc (ᗡₖ ʻₖ R) fun γ => symDesc (ᗡₖ ʻₖ T) fun δ => y ∈ₖ γ ∪ₖ δ)
        (symDesc (R ʻₖ y) fun x => symDesc (T ʻₖ y) fun z => x =ₖ z)) (R =ₖ T))
        (iff (R =ₖ T) (symAll fun x => imp (symDesc (𝐃ₖ ʻₖ R) fun γ => symDesc (𝐃ₖ ʻₖ T) fun δ => x ∈ₖ γ ∪ₖ δ)
        (symDesc (R̆ₖ ʻₖ x) fun y => symDesc (T̆ₖ ʻₖ x) fun z => y =ₖ z))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (QThm.mp (QThm.mp qnullOne.2.2 (qthm_withRed (h Λ̇ₖ taggedRel)))
    (QL.t3_26 _ _))) (qeqGivenR _ _) (q10_11_21 fun _ => qnotGiven (qdescOut _ fun _ => qcdomGiven _ _)))
/-- ✱71·32 is not a theorem for every Lean function ψ of a class, in any system. Its second link at R = 𝐈 would give
    that identical x have equivalent ψx. -/
theorem not_qthm_star71_32_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (y : Sym tagModel.den cl) (ψ : Sym tagModel.den cl → QF tagModel.den),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ)) (QF.and (iff (symDesc
        (R ʻₖ y) ψ) (symEx fun x => QF.and (symHolds x R y) (ψ x))) (iff (symEx fun x => QF.and
        (symHolds x R y) (ψ x)) (symAll fun x => imp (symHolds x R y) (ψ x))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩)
      (qextOfOne (k := cl) (ψ := tagExpr) (fun _ _ => q50_1 _ _) fun φ => qiffMp (QThm.mp (QThm.mp (qandI qidentOne.1
    (QThm.mp (QThm.mp (QThm.mp ((Arg.isKind _).refl φ) (qiffMpr (q50_1 _ _)))
        (qsyl (qsym33_14 𝐈ₖ φ φ) (QL.t3_27 _ _)))
      (qiffMpr (qinCdom 𝐈ₖ _))))
    (qthm_withRed (h 𝐈ₖ (Arg.app cl φ) tagExpr))) (QL.t3_27 _ _)))
/-- The same for ✱71·321, with y for x. -/
theorem not_qthm_star71_321_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (x : Sym tagModel.den cl) (ψ : Sym tagModel.den cl → QF tagModel.den),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ)) (QF.and (iff
        (symDesc (R̆ₖ ʻₖ x) ψ) (symEx fun y => QF.and (symHolds x R y) (ψ y))) (iff (symEx fun y => QF.and
        (symHolds x R y) (ψ y)) (symAll fun y => imp (symHolds x R y) (ψ y))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩)
      (qextOfOne (k := cl) (ψ := tagExpr) (fun _ _ => qiffTrans (q50_1 _ _)
      (qiffI ((Arg.isKind _).symm _ _) ((Arg.isKind _).symm _ _)))
    fun φ => qiffMp (QThm.mp (QThm.mp (qandI qidentOne.2
    (QThm.mp (QThm.mp (QThm.mp ((Arg.isKind _).refl φ) (qiffMpr (q50_1 _ _)))
        (qsyl (qsym33_14 𝐈ₖ φ φ) (QL.t3_26 _ _)))
      (qiffMpr (qinDom 𝐈ₖ _))))
    (qthm_withRed (h 𝐈ₖ (Arg.app cl φ) tagExpr))) (QL.t3_27 _ _)))
/-- The same for ✱71·33. -/
theorem not_qthm_star71_33_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (y : Sym tagModel.den cl) (ψ : Sym tagModel.den cl → QF tagModel.den),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and
        (iff (symDesc (R ʻₖ y) ψ) (symEx fun x => QF.and (symHolds x R y) (ψ x)))
        (iff (symEx fun x => QF.and (symHolds x R y) (ψ x))
        (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => y ∈ₖ γ) (symAll fun x => imp (symHolds x R y) (ψ x)))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩)
      (qextOfOne (k := cl) (ψ := tagExpr) (fun _ _ => q50_1 _ _) fun φ => qsyl (qiffMp (QThm.mp (QThm.mp qidentOne.1
    (qthm_withRed (h 𝐈ₖ (Arg.app cl φ) tagExpr))) (QL.t3_27 _ _))) (QL.t3_27 _ _))
/-- The same for ✱71·331, with y for x. -/
theorem not_qthm_star71_331_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (x : Sym tagModel.den cl) (ψ : Sym tagModel.den cl → QF tagModel.den),
      QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and
        (iff (symDesc (R̆ₖ ʻₖ x) ψ) (symEx fun y => QF.and (symHolds x R y) (ψ y)))
        (iff (symEx fun y => QF.and (symHolds x R y) (ψ y))
        (QF.and (symDesc (𝐃ₖ ʻₖ R) fun γ => x ∈ₖ γ) (symAll fun y => imp (symHolds x R y) (ψ y)))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩)
      (qextOfOne (k := cl) (ψ := tagExpr) (fun _ _ => qiffTrans (q50_1 _ _)
      (qiffI ((Arg.isKind _).symm _ _) ((Arg.isKind _).symm _ _)))
    fun φ => qsyl (qiffMp (QThm.mp (QThm.mp qidentOne.2
    (qthm_withRed (h 𝐈ₖ (Arg.app cl φ) tagExpr))) (QL.t3_27 _ _))) (QL.t3_27 _ _))
/-- ✱71·44 is not a theorem for every Lean function ψ of a class, in any system: at R = 𝐈 and a unit class for α it
    would give that identical x have equivalent ψx. -/
theorem not_qthm_star71_44_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl))
        (ψ : Sym tagModel.den cl → QF tagModel.den),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (iff (symAll fun x =>
        imp (x ∈ₖ R ʻʻₖ α) (ψ x)) (symAll fun y => imp (y ∈ₖ α) (symDesc (R ʻₖ y) ψ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩)
      (qextOfImg (k := cl) (ψ := tagExpr) (J := 𝐈ₖ) (fun _ _ => q50_1 _ _)
    qidentOne.1 fun φ => QThm.mp (qandI qidentOne.1
        (QThm.mp (q10_11 fun θ => qput (QThm.mp (QThm.mp ((Arg.isKind _).refl θ)
      (qiffMpr (q50_1 _ _))) (qsyl (qsym33_14 𝐈ₖ θ θ) (QL.t3_27 _ _))))
          (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _)))))
    (qthm_withRed (h 𝐈ₖ (symUnit (Arg.app cl φ)) tagExpr)))
/-- The same for ✱71·441, with y for x: the converse of 𝐈 is 𝐈. -/
theorem not_qthm_star71_441_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl))
        (ψ : Sym tagModel.den cl → QF tagModel.den),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (iff (symAll fun y =>
        imp (y ∈ₖ R̆ₖ ʻʻₖ α) (ψ y)) (symAll fun x => imp (x ∈ₖ α) (symDesc (R̆ₖ ʻₖ x) ψ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfImg (k := cl) (ψ := tagExpr) (J := 𝐈ₖ̆ₖ)
    (fun _ _ => qiffTrans (qsym31_11 𝐈ₖ _ _) (qiffTrans (q50_1 _ _)
        (qiffI ((Arg.isKind _).symm _ _) ((Arg.isKind _).symm _ _))))
    (QThm.mp qidentOne.2 (qconvMany 𝐈ₖ)) fun φ => QThm.mp
        (qandI qidentOne.2 (QThm.mp (q10_11 fun θ => qput (QThm.mp (QThm.mp
      ((Arg.isKind _).refl θ) (qiffMpr (q50_1 _ _))) (qsyl (qsym33_14 𝐈ₖ θ θ) (QL.t3_26 _ _))))
      (qiffMpr ((qrelDom.is qgivenIdent).at (qextSubR _))))) (qthm_withRed (h 𝐈ₖ (symUnit (Arg.app cl φ)) tagExpr)))
/-- ✱71·46 is not a theorem for every Lean function α of the type of a class of classes, in any system: at R = Λ̇,
    if no φ! gives α, then α has no members, so that α ⊂ R''β holds, and the consequent asserts that one does. -/
theorem not_qthm_star71_46_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (α ⊂ₖ R ʻʻₖ β)) (α =ₖ R ʻʻₖ (R̆ₖ ʻʻₖ α ∩ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λₖ)) (qeqGivenL _ _)
    (qcomp (qput qnullOne.1) (qnoMembers taggedCls _)))
/-- The same for ✱71·461 and β. -/
theorem not_qthm_star71_461_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (β ⊂ₖ R̆ₖ ʻʻₖ α)) (β =ₖ R̆ₖ ʻʻₖ (R ʻʻₖ β ∩ₖ α))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls)) (qeqGivenL _ _)
    (qcomp (qput qnullOne.2.1) (qnoMembers taggedCls _)))
/-- The same for ✱71·47 and α. -/
theorem not_qthm_star71_47_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls cl)),
      QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (α ⊂ₖ R ʻʻₖ β) (symEx fun γ => QF.and (γ ⊂ₖ β) (α =ₖ R ʻʻₖ γ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (QThm.mp qnullOne.1 (qthm_withRed (h Λ̇ₖ taggedCls Λₖ))))
    (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (qeqGivenL _ _)) (qiffMp (q10_23 _ _))) (qnoMembers taggedCls _))
/-- The same for ✱71·471 and β. -/
theorem not_qthm_star71_471_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α β : Sym tagModel.den (.cls cl)),
      QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (iff (β ⊂ₖ R̆ₖ ʻʻₖ α)
        (symEx fun γ => QF.and (γ ⊂ₖ α) (β =ₖ R̆ₖ ʻʻₖ γ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (QThm.mp qnullOne.2.1 (qthm_withRed (h Λ̇ₖ Λₖ taggedCls))))
    (QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _) (qeqGivenL _ _)) (qiffMp (q10_23 _ _))) (qnoMembers taggedCls _))
/-- ✱71·49 is not a theorem for every Lean function α of the type of a class of classes, in any system: at R = Λ̇,
    if no φ! gives α, then α ⊂ ᗡ'R holds, and the consequent is about Cl'α. -/
theorem not_qthm_star71_49_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (QF.and
        (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ (R ʻʻₖ α)) fun μ => R ʻʻʻₖ κ =ₖ μ)
        (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ (R ʻʻₖ α)) fun μ => R ʻʻʻₖ κ =ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
    (qsyl (QL.t3_26 _ _) (qsyl (Kind.descE _) (qfnGiven 𝐂𝐥ₖ _))) (qcomp (qput qnullOne.1)
      (qsyl (qnoMembers taggedCls _) (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubR _))))))
/-- The same for ✱71·491. -/
theorem not_qthm_star71_491_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => α ⊂ₖ γ)) (QF.and
        (symDesc (𝐂𝐥ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥ₖ ʻₖ (R̆ₖ ʻʻₖ α)) fun μ => R̆ₖ ʻʻʻₖ κ =ₖ μ)
        (symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ α) fun κ => symDesc (𝐂𝐥𝐞𝐱ₖ ʻₖ (R̆ₖ ʻʻₖ α)) fun μ => R̆ₖ ʻʻʻₖ κ =ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
    (qsyl (QL.t3_26 _ _) (qsyl (Kind.descE _) (qfnGiven 𝐂𝐥ₖ _))) (qcomp (qput qnullOne.2.1)
      (qsyl (qnoMembers taggedCls _) (qiffMpr ((qrelDom.is qgivenRNull).at (qextSubR _))))))
/-- ✱71·571 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at
    β = Λ the left member holds, and the right, which is about ᗡ'R, asserts that some φ! gives R. -/
theorem not_qthm_star71_571_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (symAll fun y => imp (y ∈ₖ β) (symE (R ʻₖ y)))
        (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (q10_11 fun φ => QThm.mp (qsym24_105 (Arg.app cl φ))
    (QL.t2_21 _ _)) (qiffMp (qthm_withRed (h taggedRel Λₖ)))) (qsyl (QL.t3_27 _ _) (qcdomGiven _ _)))
/-- The same for ✱71·58, whose hypothesis holds at β = Λ. -/
theorem not_qthm_star71_58_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp
        (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
        (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
        (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (q10_11 fun φ => q10_11 fun _ => qsyl (QL.t3_26 _ _)
    (QThm.mp (qsym24_105 (Arg.app cl φ)) (QL.t2_21 _ _))) (qthm_withRed (h taggedRel Λₖ)))
    (qsyl (QL.t3_27 _ _) (qcdomGiven _ _)))
/-- The same for ✱71·59. -/
theorem not_qthm_star71_59_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff
        (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
        (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))
        (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (q10_11 fun φ => q10_11 fun _ => qsyl (QL.t3_26 _ _)
    (QThm.mp (qsym24_105 (Arg.app cl φ)) (QL.t2_21 _ _))) (qiffMp (qthm_withRed (h taggedRel Λₖ))))
    (qsyl (QL.t3_27 _ _) (qcdomGiven _ _)))
end CounterModels
end PM

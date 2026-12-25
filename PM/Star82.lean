import PM.Star81
import PM.KindProductSteps
import PM.KindProductMaps
/-!
  ✱82: selections from relative products (1910 print, pp. 524–530; summary p. 524, numbered items pp. 524–530). The
  print has 32 numbered items, ✱82·2 to ✱82·53. All are propositions, and all are proved here. PM's S is `T` in
  Lean, where S names the system, and λ is `lam`.

  What the number is for: under a suitable hypothesis on Q, the class (P | Q)_Δ'λ consists of the members of P_Δ'Q''λ,
  each multiplied by Q (✱82·27 to ✱82·272), has the same domains (✱82·32), and is similar to it (✱82·45). ✱85 puts ∈ for
  P and Q⃗ for Q.

  Types. P relates things of any kind to things of any second kind, and Q things of the second to things of any third; κ
  is a class of things of the second and λ of the third. In ✱82·4 to ✱82·43 T stands before P, and P relates things to
  those of which λ is a class.

  Corrected here. Four of the 32 are false in the print, which has Cls → 1 where 1 → 1 is needed: ✱82·23, ✱82·231,
  ✱82·41 (in its second factor) and ✱82·411. The second edition mends the first two (p. 502) and not the others (p.
  505). No list of errata that was looked at has them. They are stated here with 1 → 1, ✱82·41 with its two factors
  apart, and at the end of the file each printed form is refuted (`check_star82_23_as_printed` and the three like it).
  PM uses the four at ✱82·24, ·241, ·251 and ·42 and at ✱85·13, where the hypothesis is 1 → 1.

  Conditions that PM does not print. 27 of the 32 have a premise, on 44 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱82·23, ·231, ·251, ·272, ·291, ·33, ·41 and ·52.
  - On λ: ✱82·21 and ·221.
  - On P and R: ✱82·53.
  - On P and κ: ✱82·24, ·25, ·26 and ·27.
  - On P and λ: ✱82·261, ·271, ·28, ·29, ·32, ·4, ·411, ·42, ·43, ·45, ·5 and ·51.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other five
  propositions ask nothing of their letters. Without its premises none of the 27 is a theorem for every Lean function in
  the place of the letter (the counter-models at the end, one for each of the 44 letters). For relations between terms
  and classes of terms each of the premises is a theorem; three such cases are in `check_star82_terms`.

  Scope, as in PM/Star51.lean, PM/Star80.lean and PM/Star81.lean: each printed description has the smallest printed
  proposition around it as its scope, and the one written first has the larger scope. In P_Δ'κ for the class Q''λ or
  Q̆''κ the argument is a class and no description. (T | P)_Δ, |Q and T| are relations that ✱80·01, ✱38·02 and ✱38·01
  define.

  Brackets. M | Q ↾ λ is M | (Q ↾ λ), T | P ↾ λ | Q̆ is T | (P ↾ λ) | Q̆, and R | Q̆ | Q ↾ λ is (R | Q̆) | (Q ↾ λ).

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. In ✱82·43, line (2) of the Dem., the sign | before (λ ↿ Q̆)''P_Δ'λ is missing in
  the print, and the space for it is there.
  Every line of the Dem.s was also read for a line that is false, or that needs a hypothesis that is not printed. Beside
  the lines of the four corrected propositions none was found. That is one reading, and no program tried the lines.

  What each proof has in common with PM's Dem. or hint, and where it departs, is recorded in `data/star82_ledger.json`,
  with a row for each, and the principal changes are in its docstring too.

  Names: `q82_2` is ✱82·2, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## ✱82·2 to ✱82·291 -/
section Products
variable (P : Sym V (.rel j k)) (Q : Sym V (.rel k l)) (κ : Sym V (.cls k)) (lam : Sym V (.cls l))
    (M : Sym V (.rel j k)) (R : Sym V (.rel j l))
/-- From M ∈ P_Δ'κ, N ∈ Q_Δ'λ and D'N ⊂ κ under H, for the class that D'N is: M | N ∈ (P | Q)_Δ'λ under H. -/
theorem qselsProd [Reducibility S] {j k l : Arg} {H : QF V} {P M : Sym V (.rel j k)} {Q N : Sym V (.rel k l)}
    {κ : Sym V (.cls k)} {lam : Sym V (.cls l)} (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ)))
    (b : QThm S (imp H (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => N ∈ₖ μ))) (s : QThm S (imp H (symDomCls N ⊂ₖ κ))) :
    QThm S (imp H (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ N ∈ₖ μ)) :=
  qselsMake (qput (qgivenRProd P Q)) (qsyl (qcomp (qselsOne a) (qselsOne b)) (q71_25 M N))
    (qprodMono (qselsSub a) (qselsSub b))
    (qeqTransUnder (qcdomOver M N (qextPut (G := fun γ => symDomCls N ⊂ₖ γ) (qextSubR _) (qselsCdom a) s))
      (qselsCdom b))
/-- From R ∈ (P | Q)_Δ'λ under H: what R holds of, P and Q hold of with a middle term, and the relatum is a λ. So C is
    so under H, if xRy gives it with xPz . zQy . y ∈ λ at every value z. -/
theorem qselsMid [Reducibility S] {j k l : Arg} {H C : QF V} {P : Sym V (.rel j k)} {Q : Sym V (.rel k l)}
    {R : Sym V (.rel j l)} {lam : Sym V (.cls l)} {x : Sym V j} {y : Sym V l}
    (a : QThm S (imp H (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))) (r : QThm S (imp H (symHolds x R y)))
    (h : ∀ θ, QThm S (imp (QF.and H (QF.and (QF.and (symHolds x P (Arg.app k θ)) (symHolds (Arg.app k θ) Q y))
      (y ∈ₖ lam))) C)) : QThm S (imp H C) :=
  qprodOut (qrSubTake (qselsSub a) r) fun θ => qsyl (qcomp (QL.t3_26 _ _) (qcomp (QL.t3_27 _ _)
    (qweak (qmpIff (qcdomHas r) (qselsArg a y))))) (h θ)
/-- The second factor of ✱82·231 with the hypothesis of the print of 1910: from Q ↾ λ ∈ Cls → 1 and R ∈ (P | Q)_Δ'λ
    under H, R = R | Q̆ | Q ↾ λ under H. -/
theorem qselsReturn [Reducibility S] {j k l : Arg} {H : QF V} {P : Sym V (.rel j k)} {Q : Sym V (.rel k l)}
    {R : Sym V (.rel j l)} {lam : Sym V (.cls l)} (q : QThm S (imp H (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ (Q ↾ₖ lam))) :=
  qrelEqUnder (qsyl (qselsOne a) (qmemGiven R _)) (qput (qgivenRProd _ _)) fun φ θ => qiffIn
    (qselsMid (qweak a) (QL.t3_27 _ _) fun ψ =>
      have t := QL.t3_27 (S := S) (QF.and H (symHolds (Arg.app j φ) R (Arg.app l θ)))
        (QF.and (QF.and (symHolds (Arg.app j φ) P (Arg.app k ψ)) (symHolds (Arg.app k ψ) Q (Arg.app l θ)))
          (Arg.app l θ ∈ₖ lam))
      have q := qsyl t (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
      qprodIn (qprodIn (qweak (QL.t3_27 _ _)) (qconvIn q)) (qlimIn q (qsyl t (QL.t3_27 _ _))))
    (qprodOut (QL.t3_27 _ _) fun ψ =>
      have t := QL.t3_27 (S := S) (QF.and H (symHolds (Arg.app j φ) (R ❘ₖ Q̆ₖ ❘ₖ (Q ↾ₖ lam)) (Arg.app l θ)))
        (QF.and (symHolds (Arg.app j φ) (R ❘ₖ Q̆ₖ) (Arg.app k ψ)) (symHolds (Arg.app k ψ) (Q ↾ₖ lam) (Arg.app l θ)))
      qprodOut (qsyl t (QL.t3_26 _ _)) fun χ =>
        have u := QL.t3_27 (S := S) (QF.and (QF.and H (symHolds (Arg.app j φ) (R ❘ₖ Q̆ₖ ❘ₖ (Q ↾ₖ lam)) (Arg.app l θ)))
            (QF.and (symHolds (Arg.app j φ) (R ❘ₖ Q̆ₖ) (Arg.app k ψ))
              (symHolds (Arg.app k ψ) (Q ↾ₖ lam) (Arg.app l θ))))
          (QF.and (symHolds (Arg.app j φ) R (Arg.app l χ)) (symHolds (Arg.app l χ) Q̆ₖ (Arg.app k ψ)))
        have r := qsyl u (QL.t3_26 _ _)
        qextGet (G := fun y => symHolds (Arg.app j φ) R y) (qextHoldsR R _)
          (qmanyOut (qweak (qweak (qweak q)))
            (qlimIn (qconvOut (qsyl u (QL.t3_27 _ _))) (qmpIff (qcdomHas r) (qselsArg (qweak (qweak (qweak a))) _)))
            (qweak (qsyl t (QL.t3_27 _ _)))) r)
/-- ✱82·23 with Q''λ for κ: from Q ↾ λ ∈ 1 → 1 and R ∈ (P | Q)_Δ'λ under H, for a P that some φ! gives, R | Q̆ ∈
    P_Δ'Q''λ under H. -/
theorem qselsThrough [Reducibility S] {j k l : Arg} {H : QF V} {P : Sym V (.rel j k)} (hP : QThm S (imp H (symGiven P)))
    {Q : Sym V (.rel k l)} {R : Sym V (.rel j l)} {lam : Sym V (.cls l)} (q : QThm S (imp H (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ)) :=
  qselsMake hP
    (qoneMake (qgivenRProd _ _) fun φ ψ θ =>
      let B := QF.and (symHolds (Arg.app j φ) (R ❘ₖ Q̆ₖ) (Arg.app k θ))
        (symHolds (Arg.app j ψ) (R ❘ₖ Q̆ₖ) (Arg.app k θ))
      have b := QL.t3_27 (S := S) H B
      qprodOut (qsyl b (QL.t3_26 _ _)) fun χ => qprodOut (qweak (qsyl b (QL.t3_27 _ _))) fun ω =>
        let U := QF.and (symHolds (Arg.app j φ) R (Arg.app l χ)) (symHolds (Arg.app l χ) Q̆ₖ (Arg.app k θ))
        let W := QF.and (symHolds (Arg.app j ψ) R (Arg.app l ω)) (symHolds (Arg.app l ω) Q̆ₖ (Arg.app k θ))
        have u : QThm S (imp (QF.and (QF.and (QF.and H B) U) W) U) := qweak (QL.t3_27 _ _)
        have w : QThm S (imp (QF.and (QF.and (QF.and H B) U) W) W) := QL.t3_27 _ _
        have a' : QThm S (imp (QF.and (QF.and (QF.and H B) U) W) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)) :=
          qweak (qweak (qweak a))
        have r := qsyl u (QL.t3_26 _ _)
        have r' := qsyl w (QL.t3_26 _ _)
        qoneOut (qselsOne a') r (qextPut (G := fun y => symHolds (Arg.app j ψ) R y) (qextHoldsR R _)
          (qmanyOut (qoneR (qweak (qweak (qweak q))))
            (qlimIn (qconvOut (qsyl u (QL.t3_27 _ _))) (qmpIff (qcdomHas r) (qselsArg a' _)))
            (qlimIn (qconvOut (qsyl w (QL.t3_27 _ _))) (qmpIff (qcdomHas r') (qselsArg a' _)))) r'))
    (qrSubOf fun φ θ => qprodOut (QL.t3_27 _ _) fun χ =>
      let B := symHolds (Arg.app j φ) (R ❘ₖ Q̆ₖ) (Arg.app k θ)
      let U := QF.and (symHolds (Arg.app j φ) R (Arg.app l χ)) (symHolds (Arg.app l χ) Q̆ₖ (Arg.app k θ))
      have u := QL.t3_27 (S := S) (QF.and H B) U
      qselsMid (P := P) (Q := Q) (qweak (qweak a)) (qsyl u (QL.t3_26 _ _)) fun ω =>
        let W := QF.and (QF.and (symHolds (Arg.app j φ) P (Arg.app k ω)) (symHolds (Arg.app k ω) Q (Arg.app l χ)))
          (Arg.app l χ ∈ₖ lam)
        have w := QL.t3_27 (S := S) (QF.and (QF.and H B) U) W
        have y := qsyl w (QL.t3_27 _ _)
        qextGet (G := fun z => symHolds (Arg.app j φ) P z) (qextHoldsR P _)
          (qoneOut (qoneL (qweak (qweak (qweak q)))) (qlimIn (qsyl w (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) y)
            (qlimIn (qconvOut (qweak (qsyl u (QL.t3_27 _ _)))) y)) (qsyl w (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
    (qeqTransUnder (qput (qsym37_32c R Q̆ₖ)) (qeqTransUnder (qput (qimgConvTwice Q _))
      (qsyl (qselsCdom a) ((qkfunImg Q).2 _ _))))
/-- ✱82·2 `⊢ : M ∈ P_Δ'κ . N ∈ Q_Δ'λ . Q''λ ⊂ κ . ⊃ . M | N ∈ (P | Q)_Δ'λ`. PM's Dem., with one change (`qselsProd`):
    ᗡ'(M | N) = ᗡ'N is had from D'N ⊂ κ, where PM goes by N̆''κ, and D'N ⊂ Q''λ is ✱80·33. -/
theorem q82_2 [Reducibility S] (N : Sym V (.rel k l)) : QThm S (imp
    (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => N ∈ₖ μ)) (Q ʻʻₖ lam ⊂ₖ κ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ N ∈ₖ μ)) :=
  have a := QL.t3_26 (S := S) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => N ∈ₖ μ))
    (Q ʻʻₖ lam ⊂ₖ κ)
  have b := qsyl a (QL.t3_27 _ _)
  qselsProd (qsyl a (QL.t3_26 _ _)) b (qsyl (qcomp (qsyl (qsyl b (q80_33 Q N lam)) (qrelDom.imp N (qextSubL _)))
    (QL.t3_27 _ _)) (qsym22_44 _ _ _))
/-- Q ↾ λ ∈ Q_Δ'λ under H if H gives λ, Q ↾ λ ∈ 1 → Cls and λ ⊂ ᗡ'Q. -/
theorem qselsLimit [Reducibility S] {H : QF V} {Q : Sym V (.rel k l)} {lam : Sym V (.cls l)}
    (g : QThm S (imp H (symGiven lam)))
    (a : QThm S (imp H (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)))) :
    QThm S (imp H (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => Q ↾ₖ lam ∈ₖ μ)) :=
  have b := qsyl a (QL.t3_27 _ _)
  qselsMake (qsyl b (qsyl (Kind.descE _) (qfnGiven ᗡₖ Q))) (qsyl a (QL.t3_26 _ _))
    (qput (qsym35_441 Q lam)) (qlimCdom g (qsyl b (qrelCdom.imp Q (qextSubR lam))))
/-- ✱82·21 `⊢ : Q ↾ λ ∈ 1 → Cls . λ ⊂ ᗡ'Q . ⊃ . Q_Δ'λ = ι'Q ↾ λ`. ι'Q ↾ λ is ι'(Q ↾ λ). PM's Dem. (`qselsLimit` for
    line (2)). λ, `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star82_21_without_given`). -/
theorem q82_21 [Reducibility S] {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
    (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ιₖ ʻₖ (Q ↾ₖ lam)) fun ν => μ =ₖ ν)) :=
  let A := Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ
  let B := symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ
  have m := qselsLimit (qput hlam) (QL.t2_08 (S := S) (QF.and A B))
  have g := qselsGivenRel m
  qmprIff (qsymEqH ((qkfunSels Q).1 lam) (qkfunUnit.1 _) fun φ =>
    let R := Arg.app (.rel k l) φ
    have r := qselsOfCls (qweak g) (QL.t3_27 _ (R ∈ₖ symSelectionCls Q lam))
    have e := qsyl (qsyl (qcomp (qweak (QL.t3_26 A B)) (qselsLim r))
      (q72_92 (Q ↾ₖ lam) ((Arg.isKind _).red_p φ)))
      (qrelCdom.imp R ((qkfunLimCdom _).ext (Kind.ext_eqR (Arg.isKind _) R)))
    qimpIffTransR (qiffIn (qeqTransUnder e (qeqTransUnder
        (qsyl (qselsCdom r) ((qkfunLimCdom (Q ↾ₖ lam)).2 _ _)) (qput (qlimSelf Q lam))))
      (qextPut (G := fun T => T ∈ₖ symSelectionCls Q lam) (qextMem _) (QL.t3_27 _ _)
        (qweak (qselsToCls m)))) (qiffSymm (qmemUnit _ _)))
    (qdescPut2 (E := fun μ ν => μ =ₖ ν) (qselsUnder g (qput hlam))
      (qiotaUnder (qput (qgivenLimCdom Q lam))) (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱82·22 `⊢ : Q ↾ λ ∈ 1 → Cls . λ = Q̆''κ . M ∈ P_Δ'κ . ⊃ . M | Q ∈ (P | Q)_Δ'λ`. PM's Dem. -/
theorem q82_22 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ κ)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ Q ∈ₖ μ)) :=
  let A := QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ κ)
  let B := symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ
  have a := QL.t3_26 (S := S) A B
  have b := QL.t3_27 (S := S) A B
  have e := qeqTransUnder (qput (qsym37_32c M Q))
    (qeqTransUnder (qsyl (qselsCdom b) ((qkfunImg Q̆ₖ).2 _ _)) (qturnUnder (qsyl a (QL.t3_27 _ _))))
  qselsMake (qput (qgivenRProd _ _))
    (qextGet (G := fun T => T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (qextMem _) (qprodLimitEq e)
      (qsyl (qcomp (qselsOne b) (qsyl a (QL.t3_26 _ _))) (q71_25 _ _)))
    (qprodMono (qselsSub b) (qput (qsym23_42 Q))) e
/-- ✱82·221 `⊢ : Q ↾ λ ∈ 1 → Cls . λ ⊂ ᗡ'Q . M ∈ P_Δ'Q''λ . ⊃ . M | Q ↾ λ ∈ (P | Q)_Δ'λ`. By the lemma of ✱82·2
    (`qselsProd`), with Q ↾ λ ∈ Q_Δ'λ (`qselsLimit`) and D'(Q ↾ λ) = Q''λ. PM shows the three parts of ✱80·14. λ,
    `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star82_221_without_given`). -/
theorem q82_221 [Reducibility S] {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
      (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ (Q ↾ₖ lam) ∈ₖ μ)) :=
  qselsProd (QL.t3_27 _ _) (qselsLimit (qput hlam) (QL.t3_26 _ _))
    (qsubOfEq (qput (qsym37_401 Q lam)))
/-- ✱82·23 `⊢ : Q ↾ λ ∈ 1 → 1 . κ = Q''λ . R ∈ (P | Q)_Δ'λ . ⊃ . R | Q̆ ∈ P_Δ'κ`. The print of 1910 (p. 525) has Cls →
    1 for 1 → 1, and is false so (`check_star82_23_as_printed`). Its Dem. cites ✱72·59, which needs Q ↾ λ ∈ 1 → Cls,
    beside ✱71·25, which needs Cls → 1. The second edition has 1 → 1 (p. 502). PM's three parts, had at couples and
    their middle terms (`qselsThrough`): line (5), R | Q̆ ⪽ P, does not go by ✱72·59. P has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star82_23_without_given`). -/
theorem q82_23 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P)) : QThm S (imp
    (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ)) :=
  let A := QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam)
  let B := symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ
  have a := QL.t3_26 (S := S) A B
  have s := qselsThrough (qput hP) (qsyl a (QL.t3_26 _ _)) (QL.t3_27 A B)
  qselsMake (qput hP) (qselsOne s) (qselsSub s) (qeqTransUnder (qselsCdom s) (qturnUnder (qsyl a (QL.t3_27 _ _))))
/-- ✱82·231 `⊢ : Q ↾ λ ∈ 1 → 1 . R ∈ (P | Q)_Δ'λ . ⊃ . R | Q̆ ∈ P_Δ'Q''λ . R = R | Q̆ | Q ↾ λ`. The print of 1910 (p.
    526) has Cls → 1 for 1 → 1. So its first factor is false (`check_star82_231_as_printed`); the second holds
    (`qselsReturn`). The second edition has 1 → 1 (p. 502). Both factors at couples, by the lemma of ✱82·23 and one
    for R = R | Q̆ | Q ↾ λ (`qselsReturn`). PM goes by identities of relations. P has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star82_231_without_given`). -/
theorem q82_231 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P)) : QThm S (imp
    (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
    (QF.and (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ) (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ (Q ↾ₖ lam)))) :=
  qcomp (qselsThrough (qput hP) (QL.t3_26 _ _) (QL.t3_27 _ _)) (qselsReturn (qoneR (QL.t3_26 _ _)) (QL.t3_27 _ _))
/-- R = R | Q̆ | Q under H if H implies Q ↾ λ ∈ Cls → 1, R ∈ (P | Q)_Δ'λ and λ = Q̆''Q''λ. -/
theorem qselsReturnFull [Reducibility S] {H : QF V} {P : Sym V (.rel j k)} {Q : Sym V (.rel k l)}
    {lam : Sym V (.cls l)} {R : Sym V (.rel j l)} (q : QThm S (imp H (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (b : QThm S (imp H (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)))
    (e : QThm S (imp H (lam =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ lam))) : QThm S (imp H (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ Q)) :=
  have c := qeqTransUnder (qput (qsym37_32c R Q̆ₖ)) (qeqTransUnder (qput (qimgConvTwice Q _))
    (qsyl (qselsCdom b) (qmapImg Q _ _)))
  qeqTransUnder (qselsReturn q b) (qprodLimitEq (qeqTransUnder (qput (qsym37_32c _ Q))
    (qeqTransUnder (qsyl c (qmapImg Q̆ₖ _ _)) (qturnUnder e))))
/-- ✱82·24 `⊢ : Q ↾ λ ∈ 1 → 1 . κ ⊂ D'Q . λ = Q̆''κ . R ∈ (P | Q)_Δ'λ . ⊃ . κ = Q''λ . R | Q̆ ∈ P_Δ'κ . R = R | Q̆ |
    Q`. PM's Dem., with the lemma of ✱82·231 for line (3) (`qselsReturnFull`). P and κ have the premise that some φ!
    gives each, which PM does not print (`not_qthm_star82_24_without_given_P`, `not_qthm_star82_24_without_given_κ`).
    -/
theorem q82_24 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {κ : Sym V (.cls k)} (hκ : QThm S (symGiven κ)) : QThm S (imp
    (QF.and (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
      (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
    (QF.and (QF.and (κ =ₖ Q ʻʻₖ lam) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ)) (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ Q))) :=
  let A := QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ)
  let B := symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ
  have a := QL.t3_26 (S := S) A B
  have b := QL.t3_27 (S := S) A B
  have q := qsyl a (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
  have e := qsyl (qcomp (qcomp (qoneL q) (qsyl a (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
    (qsyl a (QL.t3_27 _ _))) (q74_16 Q hκ lam)
  qcomp (qcomp e (qsyl (qcomp (qcomp q e) b) (q82_23 Q κ lam R hP)))
    (qselsReturnFull (qoneR q) b (qeqTransUnder (qsyl a (QL.t3_27 _ _)) (qsyl e (qmapImg Q̆ₖ _ _))))
/-- ✱82·241 `⊢ : Q ↾ λ ∈ 1 → 1 . λ ∈ D'(Q̆)_∈ . R ∈ (P | Q)_Δ'λ . ⊃ . R = R | Q̆ | Q`. λ = Q̆''Q''λ is ✱74·3, and the
    rest the lemma of ✱82·24 (`qselsReturnFull`). -/
theorem q82_241 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q̆ₖ) fun μ => lam ∈ₖ μ))
      (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)) (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ Q)) :=
  let A := QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q̆ₖ) fun μ => lam ∈ₖ μ)
  let B := symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ
  have a := QL.t3_26 (S := S) A B
  have q := qsyl a (QL.t3_26 _ _)
  qselsReturnFull (qoneR q) (QL.t3_27 _ _) (qturnUnder (qsyl (qcomp (qoneL q)
    (qsyl a (qsyl (QL.t3_27 _ _) (qiffMp (qinDomEps Q̆ₖ lam))))) (q74_3 Q lam)))
/-- If H implies M ∈ P_Δ'κ and R = M | Q, then under H some member of P_Δ'κ multiplied by Q is R. -/
theorem qselsFactor [Reducibility S] {H : QF V} {P M : Sym V (.rel j k)} {Q : Sym V (.rel k l)}
    {κ : Sym V (.cls k)} {R : Sym V (.rel j l)}
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ))) (e : QThm S (imp H (R =ₖ M ❘ₖ Q))) :
    QThm S (imp H (symEx fun N => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => N ∈ₖ μ) (R =ₖ N ❘ₖ Q))) :=
  qexIn (G := fun N => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => N ∈ₖ μ) (R =ₖ N ❘ₖ Q))
    (Kind.ext_and (qextMemDesc _) ((qrelProdR Q).1.ext (Kind.ext_eqR (Arg.isKind _) R)))
    (qsyl (qselsOne a) (qmemGiven M _)) (qcomp a e)
/-- ✱82·25 `⊢ : Q ↾ λ ∈ 1 → 1 . κ ⊂ D'Q . λ = Q̆''κ . R ∈ (P | Q)_Δ'λ . ⊃ . (∃M) . M ∈ P_Δ'κ . R = M | Q` [✱82·24 .
    ✱10·24] The hint. P and κ have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star82_25_without_given_P`, `not_qthm_star82_25_without_given_κ`). -/
theorem q82_25 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {κ : Sym V (.cls k)} (hκ : QThm S (symGiven κ)) : QThm S (imp
    (QF.and (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
      (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
    (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q))) :=
  have a := q82_24 (S := S) Q lam R hP hκ
  qselsFactor (qsyl a (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl a (QL.t3_27 _ _))
/-- ✱82·251 `⊢ : Q ↾ λ ∈ 1 → 1 . R ∈ (P | Q)_Δ'λ . ⊃ . (∃M) . M ∈ P_Δ'Q''λ . R = M | Q ↾ λ` [✱82·231 . ✱10·24] The
    hint. P has the premise that some φ! gives it, which PM does not print (`not_qthm_star82_251_without_given`). -/
theorem q82_251 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P)) : QThm S (imp
    (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
    (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ (Q ↾ₖ lam)))) :=
  have a := q82_231 (S := S) Q lam R hP
  qselsFactor (qsyl a (QL.t3_26 _ _)) (qsyl a (QL.t3_27 _ _))
/-- ✱82·26 `⊢ :. Q ↾ λ ∈ 1 → 1 . κ ⊂ D'Q . λ = Q̆''κ . ⊃ : R ∈ (P | Q)_Δ'λ . ≡ . (∃M) . M ∈ P_Δ'κ . R = M | Q`
    [✱82·22·25] The hint. P and κ have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star82_26_without_given_P`, `not_qthm_star82_26_without_given_κ`). -/
theorem q82_26 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {κ : Sym V (.cls k)} (hκ : QThm S (symGiven κ)) : QThm S (imp
    (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
    (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)
      (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q)))) :=
  qiffIn (q82_25 Q lam R hP hκ) (qexR fun φ =>
    qextPut (G := fun T => symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ) (qextMemDesc _)
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qsyl (qandMono (qcomp (qoneL (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (QL.t3_27 _ _)) (QL.t3_26 _ _))
        (q82_22 P Q κ lam (Arg.app _ φ))))
/-- ✱82·261 `⊢ :. Q ↾ λ ∈ 1 → 1 . λ ⊂ ᗡ'Q . ⊃ : R ∈ (P | Q)_Δ'λ . ≡ . (∃M) . M ∈ P_Δ'Q''λ . R = M | Q ↾ λ`
    [✱82·221·251] The hint. P and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star82_261_without_given_P`, `not_qthm_star82_261_without_given_lambda`). -/
theorem q82_261 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
    (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)
      (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ (Q ↾ₖ lam))))) :=
  qiffIn (qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (q82_251 Q lam R hP)) (qexR fun φ =>
    qextPut (G := fun T => symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ) (qextMemDesc _)
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qsyl (qandMono (qandMono (qoneL (QL.t2_08 _)) (QL.t2_08 _)) (QL.t3_26 _ _))
        (q82_221 P Q (Arg.app _ φ) hlam)))
/-- For given P and U, if H gives κ and λ and makes the U-selections from λ exactly the products M | T with
    M ∈ P_Δ'κ, then U_Δ'λ = |T''P_Δ'κ under H. -/
theorem qselsProdImage [Reducibility S] {H : QF V} {P : Sym V (.rel j k)} {U : Sym V (.rel j l)}
    {T : Sym V (.rel k l)} {κ : Sym V (.cls k)} {lam : Sym V (.cls l)}
    (hP : QThm S (symGiven P)) (hU : QThm S (symGiven U))
    (g : QThm S (imp H (symGiven κ))) (g' : QThm S (imp H (symGiven lam)))
    (h : ∀ R, QThm S (imp H (iff (symDesc (U𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)
      (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ T))))) :
    QThm S (imp H (symDesc (U𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR T ʻʻₖ ν)) :=
  have m := fun {a : Arg} {A : Sym V (.rel j a)} (ha : QThm S (symGiven A)) (α : Sym V (.cls a))
      (R : Sym V (.rel j a)) =>
    qiffI (qselsToCls (QL.t2_08 (S := S) (symDesc (A𝚫ₖ ʻₖ α) fun μ => R ∈ₖ μ)))
      (qselsOfCls (qput ha) (QL.t2_08 _))
  qmprIff (qsymEqH ((qkfunSels U).1 lam) (qsymGivenImg _ _) fun φ =>
    let R := Arg.app (.rel j l) φ
    qimpIffTransL (qiffSymm (m hU lam R)) (qimpIffTransR (h R)
      (qiffTrans (q10_11_281 fun _ => qandCongrL _ (m hP κ _)) (qiffSymm ((qrelProdR T).mem R _)))))
    ((qrelSels hU).at2Under (qrelSels hP) g' g (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => (qkfunImg _).ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱82·27 `⊢ : Q ↾ λ ∈ 1 → 1 . κ ⊂ D'Q . λ = Q̆''κ . ⊃ . (P | Q)_Δ'λ = |Q''P_Δ'κ` [✱82·26 . ✱43·121 . ✱37·6] The
    hint, by a lemma for any relation whose selections are the products M | Q (`qselsProdImage`). P and κ have the
    premise that some φ! gives each, which PM does not print (`not_qthm_star82_27_without_given_P`,
    `not_qthm_star82_27_without_given_κ`). -/
theorem q82_27 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {κ : Sym V (.cls k)} (hκ : QThm S (symGiven κ)) : QThm S (imp
    (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) :=
  qselsProdImage hP (qgivenRProd P Q) (qput hκ) (qsyl (QL.t3_27 _ _) (qeqGivenL _ _))
    fun R => q82_26 Q lam R hP hκ
/-- ✱82·271 `⊢ : Q ↾ λ ∈ 1 → 1 . λ ⊂ ᗡ'Q . ⊃ . (P | Q)_Δ'λ = |(Q ↾ λ)''P_Δ'Q''λ` [✱82·261 . ✱43·121 . ✱37·6] The hint,
    by the lemma of ✱82·27. P and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star82_271_without_given_P`, `not_qthm_star82_271_without_given_lambda`). -/
theorem q82_271 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => μ =ₖ symProdR (Q ↾ₖ lam) ʻʻₖ ν)) :=
  qselsProdImage hP (qgivenRProd P Q) (qput (qsymGivenImg Q lam)) (qput hlam)
    fun R => q82_261 Q R hP hlam
/-- For given P, if H implies Q ↾ λ ∈ 1 → 1, κ = Q''λ and λ = Q̆''κ, then under H the selections R from λ
    for P | Q are exactly the products M | Q with M ∈ P_Δ'κ. -/
theorem qselsFactors [Reducibility S] {H : QF V} {P : Sym V (.rel j k)} {Q : Sym V (.rel k l)}
    {κ : Sym V (.cls k)} {lam : Sym V (.cls l)} (R : Sym V (.rel j l)) (hP : QThm S (symGiven P))
    (q : QThm S (imp H (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (e : QThm S (imp H (κ =ₖ Q ʻʻₖ lam)))
    (f : QThm S (imp H (lam =ₖ Q̆ₖ ʻʻₖ κ))) : QThm S (imp H (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)
      (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q)))) :=
  qiffIn (qselsFactor (qsyl (qandMono (qcomp q e) (QL.t2_08 _)) (q82_23 Q κ lam R hP))
    (qselsReturnFull (qweak (qoneR q)) (QL.t3_27 _ _) (qweak (qeqTransUnder f (qsyl e (qmapImg Q̆ₖ _ _))))))
    (qexR fun φ =>
      qextPut (G := fun T => symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ) (qextMemDesc _)
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qsyl (qandMono (qcomp (qoneL q) f) (QL.t3_26 _ _)) (q82_22 P Q κ lam (Arg.app _ φ))))
/-- ✱82·272 `⊢ : Q ↾ λ ∈ 1 → 1 . λ ∈ D'(Q̆)_∈ . ⊃ . (P | Q)_Δ'λ = |Q''P_Δ'Q''λ`. Not from ✱82·27: λ = Q̆''Q''λ is had
    by ✱74·3 from (∃μ) . λ = Q̆''μ, so that no μ is limited to D'Q, and then the lines of ✱82·26 and ✱82·27
    (`qselsFactors`, `qselsProdImage`). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star82_272_without_given`). -/
theorem q82_272 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P)) : QThm S (imp
    (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q̆ₖ) fun μ => lam ∈ₖ μ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) :=
  have q := QL.t3_26 (S := S) (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q̆ₖ) fun μ => lam ∈ₖ μ)
  have e := qturnUnder (qsyl (qcomp (qoneL q) (qsyl (QL.t3_27 _ _) (qiffMp (qinDomEps Q̆ₖ lam)))) (q74_3 Q lam))
  qselsProdImage hP (qgivenRProd P Q) (qput (qsymGivenImg Q lam)) (qsyl e (qeqGivenL _ _))
    fun R => qselsFactors R hP q (qput ((Arg.isKind _).reflX (qsymGivenImg Q lam))) e
/-- ✱82·28 `⊢ :. κ ↿ Q ∈ 1 → 1 . λ ⊂ ᗡ'Q . κ = Q''λ . ⊃ : R ∈ (P | Q)_Δ'λ . ≡ . (∃M) . M ∈ P_Δ'κ . R = M | Q` [✱82·26
    . ✱74·26] By the lines of ✱82·26 (`qselsFactors`), and not from it, since κ is given only under the hypothesis.
    For ✱74·26 its parts are used, ✱74·251 and ✱74·161. P and λ (`lam` in Lean) have the premise that some φ! gives
    each, which PM does not print (`not_qthm_star82_28_without_given_P`, `not_qthm_star82_28_without_given_lambda`).
    -/
theorem q82_28 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
    (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)
      (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q)))) :=
  let A := QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)
  have a := QL.t3_26 (S := S) A (κ =ₖ Q ʻʻₖ lam)
  have t := qsyl a (QL.t3_26 _ _)
  have b := qcomp (qcomp (qoneR t) (qsyl a (QL.t3_27 _ _))) (QL.t3_27 _ _)
  qselsFactors R hP (qmpIff t (qsyl (qsyl b (q74_251 Q κ lam)) (qsyl (QL.t3_26 _ _) (qextMem _ _ _))))
    (QL.t3_27 _ _) (qsyl b (q74_161 Q κ hlam))
/-- ✱82·29 `⊢ : κ ↿ Q ∈ 1 → 1 . λ ⊂ ᗡ'Q . κ = Q''λ . ⊃ . (P | Q)_Δ'λ = |Q''P_Δ'κ` [✱82·27 . ✱74·26] From ✱82·28 by the
    lemma of ✱82·27. P and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star82_29_without_given_P`, `not_qthm_star82_29_without_given_lambda`). -/
theorem q82_29 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) :=
  qselsProdImage hP (qgivenRProd P Q) (qsyl (QL.t3_27 _ _) (qeqGivenL _ _)) (qput hlam)
    fun R => q82_28 Q κ R hP hlam
/-- ✱82·291 `⊢ : κ ↿ Q ∈ 1 → 1 . κ ∈ D'Q_∈ . ⊃ . (P | Q)_Δ'Q̆''κ = |Q''P_Δ'κ` [Proof as in ✱82·272] As ✱82·272, with κ
    = Q''Q̆''κ and Q ↾ Q̆''κ ∈ 1 → 1 from the hypothesis (`qimageSides`). P has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star82_291_without_given`). -/
theorem q82_291 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P)) : QThm S (imp
    (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) :=
  have a := qimageSides (S := S) Q κ
  have e := qsyl a (QL.t3_27 _ _)
  qselsProdImage hP (qgivenRProd P Q) (qsyl e (qeqGivenL _ _)) (qput (qsymGivenImg Q̆ₖ κ))
    fun R => qselsFactors R hP (qsyl a (QL.t3_26 _ _)) e (qput ((Arg.isKind _).reflX (qsymGivenImg Q̆ₖ κ)))
end Products

/-! ## ✱82·3 to ✱82·33 -/
section Domains
variable (P : Sym V (.rel j k)) (Q : Sym V (.rel k l)) (κ : Sym V (.cls k)) (lam : Sym V (.cls l))
/-- ✱82·3 `⊢ : M ∈ P_Δ'Q''λ . ⊃ . D'(M | Q ↾ λ) = D'M`. PM's Dem., with a lemma on the domain of a product
    (`qdomOverAny`) for ✱74·42. -/
theorem q82_3 [Reducibility S] (M : Sym V (.rel j k)) : QThm S (imp
    (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ)
    (symDesc (𝐃ₖ ʻₖ (M ❘ₖ (Q ↾ₖ lam))) fun γ => symDesc (𝐃ₖ ʻₖ M) fun δ => γ =ₖ δ)) :=
  have a := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ)
  qmprIff (qdomOverAny M (Q ↾ₖ lam)
      (qsubOfEq (qeqTransUnder (qselsCdom a) (qput (qsymEqSymm (qsym37_401 Q lam))))))
    (qrelDom.at2Under qrelDom (qput (qgivenRProd _ _)) (qsyl (qselsOne a) (qmemGiven M _))
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱82·31 `⊢ : R ∈ (P | Q)_Δ'λ . ⊃ . D'(R | Q̆) = D'R`. D'(R | Q̆) = D'R follows from ᗡ'R ⊂ D'Q̆ (`qdomOverAny`), and
    that is had at each relatum by its middle term. PM goes by ✱34·36. -/
theorem q82_31 [Reducibility S] (R : Sym V (.rel j l)) : QThm S (imp
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)
    (symDesc (𝐃ₖ ʻₖ (R ❘ₖ Q̆ₖ)) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ =ₖ δ)) :=
  have a := QL.t2_08 (S := S) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)
  qmprIff (qdomOverAny R Q̆ₖ (q10_11_21 fun _ => qded (qcdomOut (QL.t3_27 _ _) fun _ =>
      qselsMid (qweak (qweak a)) (QL.t3_27 _ _) fun _ =>
        qdomHas (qconvIn (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))))))
    (qrelDom.at2Under qrelDom (qput (qgivenRProd _ _)) (qsyl (qselsOne a) (qmemGiven R _))
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱82·32 `⊢ : Q ↾ λ ∈ 1 → 1 . λ ⊂ ᗡ'Q . ⊃ . D''(P | Q)_Δ'λ = D''P_Δ'Q''λ`. From ✱82·271, D'(M | Q ↾ λ) being D'M for
    each M: one identity of images (`qimageComposeOn`). PM shows the two inclusions. P and λ (`lam` in Lean) have the
    premise that some φ! gives each, which PM does not print (`not_qthm_star82_32_without_given_P`,
    `not_qthm_star82_32_without_given_lambda`). -/
theorem q82_32 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) :=
  have u := (qrelSels (S := S) (qgivenRProd P Q)).is hlam
  have v := (qrelSels (S := S) hP).is (qsymGivenImg Q lam)
  have a := qmpIff (q82_271 Q hP hlam) (qput (u.at2 v (fun _ => Kind.ext_eqL (Arg.isKind _) _)
    fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
  qmprIff (qeqTransUnder (qsyl a (qmapImg 𝐃ₖ _ _))
    (qimageComposeOn qrelDom (qrelProdR (Q ↾ₖ lam)) qrelDom _ fun φ =>
      have m := qselsOfCls (qput hP) (QL.t3_27 _ (Arg.app (.rel j k) φ ∈ₖ symSelectionCls P (Q ʻʻₖ lam)))
      qdomOverAny _ _ (qsubOfEq (qeqTransUnder (qselsCdom m) (qput (qsymEqSymm (qsym37_401 Q lam)))))))
    (qput (u.at2 v (fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱82·33 `⊢ : κ ↿ Q ∈ 1 → 1 . κ ∈ D'Q_∈ . ⊃ . D''(P | Q)_Δ'Q̆''κ = D''P_Δ'κ`. From ✱82·291 as ✱82·32 from ✱82·271.
    PM applies ✱82·32 to a λ with κ = Q''λ. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star82_33_without_given`). -/
theorem q82_33 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P)) : QThm S (imp
    (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) :=
  have a := qimageSides (S := S) Q κ
  have e := qsyl a (QL.t3_27 _ _)
  have u := qrelSels (S := S) (qgivenRProd P Q)
  have v := qrelSels hP
  have g := qput (S := S) (H := QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ))
    (qsymGivenImg Q̆ₖ κ)
  have b := qmpIff (q82_291 Q κ hP) (u.at2Under v g (qsyl e (qeqGivenL _ _))
    (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _))
  qmprIff (qeqTransUnder (qsyl b (qmapImg 𝐃ₖ _ _)) (qimageComposeOn qrelDom (qrelProdR Q) qrelDom _ fun φ =>
    have m := qselsOfCls (qput hP) (QL.t3_27 _ (Arg.app (.rel j k) φ ∈ₖ symSelectionCls P κ))
    qdomOverAny _ _ (qsyl (qcomp (qsubOfEq (qeqTransUnder (qselsCdom m) (qweak e)))
      (qput (qsym37_15 Q _))) (qsym22_44 _ _ _))))
    (u.at2Under v g (qsyl e (qeqGivenL _ _)) (fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqR (Arg.isKind _) _))
end Domains

/-! ## ✱82·4 to ✱82·43 -/
section LeftProducts
variable (T : Sym V (.rel j k)) (P : Sym V (.rel k l)) (lam : Sym V (.cls l))
/-- The first factor of ✱82·41: from T ∈ Cls → 1 and M ∈ (T | P)_Δ'λ under H, for a P that some φ! gives, T̆ | M ∈ P_Δ'λ
    under H. -/
theorem qselsLeft [Reducibility S] {j k l : Arg} {H : QF V} {T : Sym V (.rel j k)} {P : Sym V (.rel k l)}
    {M : Sym V (.rel j l)} {lam : Sym V (.cls l)} (hP : QThm S (imp H (symGiven P)))
    (t : QThm S (imp H (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (a : QThm S (imp H (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => M ∈ₖ μ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T̆ₖ ❘ₖ M ∈ₖ μ)) :=
  qselsMake hP
    (qoneMake (qgivenRProd _ _) fun φ ψ θ =>
      let B := QF.and (symHolds (Arg.app k φ) (T̆ₖ ❘ₖ M) (Arg.app l θ))
        (symHolds (Arg.app k ψ) (T̆ₖ ❘ₖ M) (Arg.app l θ))
      have b := QL.t3_27 (S := S) H B
      qprodOut (qsyl b (QL.t3_26 _ _)) fun χ => qprodOut (qweak (qsyl b (QL.t3_27 _ _))) fun ω =>
        let U := QF.and (symHolds (Arg.app k φ) T̆ₖ (Arg.app j χ)) (symHolds (Arg.app j χ) M (Arg.app l θ))
        let W := QF.and (symHolds (Arg.app k ψ) T̆ₖ (Arg.app j ω)) (symHolds (Arg.app j ω) M (Arg.app l θ))
        have u : QThm S (imp (QF.and (QF.and (QF.and H B) U) W) U) := qweak (QL.t3_27 _ _)
        have w : QThm S (imp (QF.and (QF.and (QF.and H B) U) W) W) := QL.t3_27 _ _
        have w' := qconvOut (qsyl w (QL.t3_26 _ _))
        qmanyOut (qweak (qweak (qweak t))) (qconvOut (qsyl u (QL.t3_26 _ _)))
          (qextPut (G := fun x => symHolds x T (Arg.app k ψ)) (qextHoldsL T _)
            (qoneOut (qselsOne (qweak (qweak (qweak a)))) (qsyl u (QL.t3_27 _ _)) (qsyl w (QL.t3_27 _ _))) w'))
    (qrSubOf fun φ θ => qprodOut (QL.t3_27 _ _) fun χ =>
      let B := symHolds (Arg.app k φ) (T̆ₖ ❘ₖ M) (Arg.app l θ)
      let U := QF.and (symHolds (Arg.app k φ) T̆ₖ (Arg.app j χ)) (symHolds (Arg.app j χ) M (Arg.app l θ))
      have u := QL.t3_27 (S := S) (QF.and H B) U
      qprodOut (qrSubTake (qselsSub (qweak (qweak a))) (qsyl u (QL.t3_27 _ _))) fun ω =>
        have w := QL.t3_27 (S := S) (QF.and (QF.and H B) U)
          (QF.and (symHolds (Arg.app j χ) T (Arg.app k ω)) (symHolds (Arg.app k ω) P (Arg.app l θ)))
        qextPut (G := fun z => symHolds z P (Arg.app l θ)) (qextHoldsL P _)
          (qmanyOut (qweak (qweak (qweak t))) (qconvOut (qweak (qsyl u (QL.t3_26 _ _)))) (qsyl w (QL.t3_26 _ _)))
          (qsyl w (QL.t3_27 _ _)))
    (qeqTransUnder (qcdomOver T̆ₖ M (q10_11_21 fun _ => qded (qdomOut (QL.t3_27 _ _) fun _ =>
      qprodOut (qrSubTake (qselsSub (qweak (qweak a))) (QL.t3_27 _ _)) fun _ =>
        qcdomHas (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))) (qselsCdom a))
/-- The second factor of ✱82·41: from T ∈ 1 → 1 and M ∈ (T | P)_Δ'λ under H, M = T | T̆ | M under H. -/
theorem qselsLeftReturn [Reducibility S] {j k l : Arg} {H : QF V} {T : Sym V (.rel j k)} {P : Sym V (.rel k l)}
    {M : Sym V (.rel j l)} {lam : Sym V (.cls l)} (t : QThm S (imp H (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => M ∈ₖ μ))) : QThm S (imp H (M =ₖ T ❘ₖ T̆ₖ ❘ₖ M)) :=
  qrelEqUnder (qsyl (qselsOne a) (qmemGiven M _)) (qput (qgivenRProd _ _)) fun φ θ => qiffIn
    (qprodOut (qrSubTake (qselsSub (qweak a)) (QL.t3_27 _ _)) fun ψ =>
      have w := qsyl (QL.t3_27 (S := S) (QF.and H (symHolds (Arg.app j φ) M (Arg.app l θ)))
        (QF.and (symHolds (Arg.app j φ) T (Arg.app k ψ)) (symHolds (Arg.app k ψ) P (Arg.app l θ)))) (QL.t3_26 _ _)
      qprodIn (qprodIn w (qconvIn w)) (qweak (QL.t3_27 _ _)))
    (qprodOut (QL.t3_27 _ _) fun ψ =>
      let B := symHolds (Arg.app j φ) (T ❘ₖ T̆ₖ ❘ₖ M) (Arg.app l θ)
      let U := QF.and (symHolds (Arg.app j φ) (T ❘ₖ T̆ₖ) (Arg.app j ψ)) (symHolds (Arg.app j ψ) M (Arg.app l θ))
      have u := QL.t3_27 (S := S) (QF.and H B) U
      qprodOut (qsyl u (QL.t3_26 _ _)) fun χ =>
        have w := QL.t3_27 (S := S) (QF.and (QF.and H B) U)
          (QF.and (symHolds (Arg.app j φ) T (Arg.app k χ)) (symHolds (Arg.app k χ) T̆ₖ (Arg.app j ψ)))
        qextPut (G := fun x => symHolds x M (Arg.app l θ)) (qextHoldsL M _)
          (qoneOut (qoneL (qweak (qweak (qweak t)))) (qsyl w (QL.t3_26 _ _)) (qconvOut (qsyl w (QL.t3_27 _ _))))
          (qweak (qsyl u (QL.t3_27 _ _))))
/-- ✱82·4 `⊢ : T ∈ 1 → Cls . P''λ ⊂ ᗡ'T . ⊃ . T|''P_Δ'λ ⊂ (T | P)_Δ'λ`. PM's Dem. P and λ (`lam` in Lean) have the
    premise that some φ! gives each, which PM does not print (`not_qthm_star82_4_without_given_P`,
    `not_qthm_star82_4_without_given_lambda`). -/
theorem q82_4 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ))
    (symDesc (P𝚫ₖ ʻₖ lam) fun ν => symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symProdL T ʻʻₖ ν ⊂ₖ μ)) :=
  let H := QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ)
  let C := symSelectionCls P lam
  qmprIff (q10_11_21 fun φ => qded (
    let M := Arg.app (.rel j l) φ
    let K := QF.and H (M ∈ₖ symProdL T ʻʻₖ C)
    qexOut (qsyl (QL.t3_27 H _) (qiffMp ((qrelProdL T).mem M C))) fun θ =>
      let N := Arg.app (.rel k l) θ
      have w := QL.t3_27 (S := S) K (QF.and (N ∈ₖ C) (M =ₖ T ❘ₖ N))
      have a := qselsOfCls (qput hP) (qsyl w (QL.t3_26 _ _))
      have d := qsyl (qsyl a (q80_33 P N lam)) (qrelDom.imp N (qextSubL _))
      have s := qsyl (qcomp d (qweak (qweak (qsyl (QL.t3_27 _ _) (qsubCdom T _))))) (qsym22_44 _ _ _)
      qextPut (G := fun R => R ∈ₖ symSelectionCls (T ❘ₖ P) lam) (qextMem _) (qsyl w (QL.t3_27 _ _))
        (qselsToCls (qselsMake (qput (qgivenRProd T P))
          (qsyl (qcomp (qweak (qweak (QL.t3_26 _ _))) (qselsOne a)) (q71_25 T N))
          (qprodMono (qput (qsym23_42 T)) (qselsSub a)) (qeqTransUnder (qcdomOver T N s) (qselsCdom a))))))
    (qput (((qrelSels hP).is hlam).at2 ((qrelSels (qgivenRProd T P)).is hlam)
      (fun _ => (qmapImg _).ext (qextSubL _)) fun _ => qextSubR _))
/-- ✱82·41 `⊢ :. T ∈ Cls → 1 . M ∈ (T | P)_Δ'λ . ⊃ . T̆ | M ∈ P_Δ'λ :. T ∈ 1 → 1 . M ∈ (T | P)_Δ'λ . ⊃ . M = T | T̆ |
    M`. The print of 1910 (p. 528) has one hypothesis, `T ∈ Cls → 1 . M ∈ (T | P)_Δ'λ`, for the product of the two.
    The first factor holds with it. The second is false so (`check_star82_41_as_printed`), and no line of the Dem. is
    about it; it needs T ∈ 1 → Cls (✱72·59). So the two stand apart here. The second edition prints the same as the
    first (p. 505). Each factor is had at couples and their middle terms (`qselsLeft`, `qselsLeftReturn`), the first
    in PM's three parts. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star82_41_without_given`). -/
theorem q82_41 [Reducibility S] (M : Sym V (.rel j l)) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (QF.and
    (imp (QF.and (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => M ∈ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T̆ₖ ❘ₖ M ∈ₖ μ))
    (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => M ∈ₖ μ)) (M =ₖ T ❘ₖ T̆ₖ ❘ₖ M))) :=
  have g := qput (H := QF.and (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => M ∈ₖ μ)) hP
  qandI (qselsLeft g (QL.t3_26 _ _) (QL.t3_27 _ _)) (qselsLeftReturn (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱82·411 `⊢ : T ∈ 1 → 1 . ⊃ . (T | P)_Δ'λ ⊂ T|''P_Δ'λ` [✱82·41] The print of 1910 (p. 529) has Cls → 1 for 1 → 1,
    and is false so (`check_star82_411_as_printed`). The second edition prints the same (p. 505). ✱82·42, for which PM
    needs it, has 1 → 1. The hint. P and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not
    print (`not_qthm_star82_411_without_given_P`, `not_qthm_star82_411_without_given_lambda`). -/
theorem q82_411 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ lam) fun ν => μ ⊂ₖ symProdL T ʻʻₖ ν)) :=
  qmprIff (q10_11_21 fun φ => qded (
      let M := Arg.app (.rel j l) φ
      let K := QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (M ∈ₖ symSelectionCls (T ❘ₖ P) lam)
      have t : QThm S (imp K (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := QL.t3_26 _ _
      have a := qselsOfCls (qput (H := K) (qgivenRProd T P)) (QL.t3_27 _ _)
      have b := qselsLeft (qput hP) (qoneR t) a
      qsyl (qexIn (G := fun N => QF.and (N ∈ₖ symSelectionCls P lam) (M =ₖ T ❘ₖ N))
          (Kind.ext_and (qextMem _) ((qrelProdL T).1.ext (Kind.ext_eqR (Arg.isKind _) M))) (qput (qgivenRProd _ _))
          (qcomp (qmpIff b (qput (((qrelSels hP).is hlam).at (qextMemCls _))))
            (qeqTransUnder (qselsLeftReturn t a) (qput (qsym34_21 T T̆ₖ M)))))
        (qiffMpr ((qrelProdL T).mem M _))))
    (qput (((qrelSels (qgivenRProd T P)).is hlam).at2 ((qrelSels hP).is hlam) (fun _ => qextSubL _) fun _ =>
      (qkfunImg _).ext (qextSubR _)))
/-- ✱82·42 `⊢ : T ∈ 1 → 1 . P''λ ⊂ ᗡ'T . ⊃ . (T | P)_Δ'λ = T|''P_Δ'λ` [✱82·4·411] The hint. P and λ (`lam` in Lean)
    have the premise that some φ! gives each, which PM does not print (`not_qthm_star82_42_without_given_P`,
    `not_qthm_star82_42_without_given_lambda`). -/
theorem q82_42 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ))
    (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ lam) fun ν => μ =ₖ symProdL T ʻʻₖ ν)) :=
  have u := (qrelSels (S := S) (qgivenRProd T P)).is hlam
  have v := (qrelSels (S := S) hP).is hlam
  have a := qmpIff (q82_411 T hP hlam)
    (qput (u.at2 v (fun _ => qextSubL _) fun _ => (qmapImg _).ext (qextSubR _)))
  have b := qmpIff (q82_4 T hP hlam)
    (qput (v.at2 u (fun _ => (qmapImg _).ext (qextSubL _)) fun _ => qextSubR _))
  qmprIff (qmpIff (qcomp (qweak a) (qsyl (qandMono (qoneL (QL.t2_08 _)) (QL.t2_08 _)) b))
    (qsym22_41 (qput ((qkfunSels _).1 _)) (qput (qsymGivenImg _ _))))
    (qput (u.at2 v (fun _ => Kind.ext_eqL (Arg.isKind _) _)
      fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱82·43 `⊢ : T, Q ↾ λ ∈ 1 → 1 . P''λ ⊂ ᗡ'T . λ ⊂ ᗡ'Q . κ = Q''λ . ⊃ . (T | P ↾ λ | Q̆)_Δ'κ = (T ‖ Q̆)''P_Δ'λ`. From
    ✱82·42, and from ✱82·27 with T | P for P and Cnv'(Q ↾ λ) for Q. PM puts λ ↿ Q̆ for Q first and T | P for P after
    that. In line (2) of the Dem. (p. 529) the sign | before (λ ↿ Q̆)''P_Δ'λ is missing in the print; the space for it
    is there. P and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star82_43_without_given_P`, `not_qthm_star82_43_without_given_lambda`). -/
theorem q82_43 [Reducibility S] (Q : Sym V (.rel m l)) (κ : Sym V (.cls m))
    {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) :
    QThm S (imp
    (QF.and (QF.and (QF.and (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
    (symDesc ((T ❘ₖ (P ↾ₖ lam) ❘ₖ Q̆ₖ)𝚫ₖ ʻₖ κ) fun μ => symDesc (P𝚫ₖ ʻₖ lam) fun ν => μ =ₖ (T ‖ₖ Q̆ₖ) ʻʻₖ ν)) :=
  let U := Q ↾ₖ lam
  let A := QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (U ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
  let B := symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ
  let C := symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ
  let E := κ =ₖ Q ʻʻₖ lam
  let H := QF.and (QF.and (QF.and A B) C) E
  have a := QL.t3_26 (S := S) (QF.and (QF.and A B) C) E
  have e := QL.t3_27 (S := S) (QF.and (QF.and A B) C) E
  have b := qsyl a (QL.t3_26 _ _)
  have c := qsyl b (QL.t3_26 _ _)
  have t := qsyl (qcomp (qsyl c (QL.t3_26 _ _)) (qsyl b (QL.t3_27 _ _))) (q82_42 T hP hlam)
  have q := qconvOne 𝟏ₖ 𝟏ₖ (qsyl c (QL.t3_27 _ _))
  have r := qsyl (qcomp q (qput (qsym35_441 Ŭₖ κ))) (q71_222 Ŭₖ (qgivenLimCdom _ _))
  have d := qlimCdom (qput hlam) (qsyl a (qsyl (QL.t3_27 _ _) (qsubCdom Q lam)))
  have s := qdomPut (qput (qkfunConv.1 U)) (qextSubR lam)
    (qsubOfEq (qturnUnder (qeqTransUnder (qput (qsym33_2 U)) d)))
  have i := qeqTransUnder (qput (qimgConvTwice U lam)) (qeqTransUnder (qsyl (qturnUnder d) (qmapImg U _ _))
    (qeqTransUnder (qput (qsym37_25 U)) (qput (qsym37_401 Q lam))))
  have z := qsyl (qcomp (qcomp r s) (qeqTransUnder e (qturnUnder i))) (q82_27 Ŭₖ κ (qgivenRProd T P) hlam)
  have u := (qrelSels (S := S) (qgivenRProd T P)).is hlam
  have v := (qrelSels (S := S) hP).is hlam
  have g := qsyl e (qeqGivenL _ _)
  have lft := qmpIff t (qput (u.at2 v (fun _ => Kind.ext_eqL (Arg.isKind _) _)
    fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
  have rgt := qmpIff z ((qrelSels (qgivenRProd (T ❘ₖ P) Ŭₖ)).at2Under (qrelSels (qgivenRProd T P)) g (qput hlam)
    (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _))
  have f := qselsSame (qput (H := H) (qgivenRProd (T ❘ₖ (P ↾ₖ lam)) Q̆ₖ)) (qput (qgivenRProd (T ❘ₖ P) Ŭₖ))
    (qput ((qmapLimL κ).put (qprodTurnLim T P Q lam)))
  have h := qimageComposeOn (H := H) (qrelProdR Ŭₖ) (qrelProdL T) (qrelPar T Q̆ₖ) (symSelectionCls P lam) fun φ =>
    let N := Arg.app (.rel k l) φ
    have n := qselsOfCls (qput hP) (QL.t3_27 H (N ∈ₖ symSelectionCls P lam))
    qturnUnder (qeqTransUnder (qsyl (qsyl n (q80_29 P N lam)) (qmapProdBoth T Q̆ₖ _ _))
      (qput (qprodTurnLim T N Q lam)))
  qmprIff (qeqTransUnder f (qeqTransUnder rgt (qeqTransUnder (qsyl lft (qmapImg (symProdR Ŭₖ) _ _)) h)))
    ((qrelSels (qgivenRProd (T ❘ₖ (P ↾ₖ lam)) Q̆ₖ)).at2Under (qrelSels hP) g (qput hlam)
      (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _))
end LeftProducts

/-! ## ✱82·45 to ✱82·53 -/
section Similar
variable (P : Sym V (.rel j k)) (Q : Sym V (.rel k l)) (κ : Sym V (.cls k)) (lam : Sym V (.cls l))
/-- ✱82·45 `⊢ : Q ↾ λ ∈ 1 → 1 . λ ⊂ ᗡ'Q . ⊃ . (P | Q)_Δ'λ sm P_Δ'Q''λ`. PM's Dem., by ✱74·72 for Q ↾ λ. That asks for
    ᗡ'R ⊂ D'(Q ↾ λ), which ᗡ'R = Q''λ gives; the Dem. has ᗡ'R ⊂ D'Q. P and λ (`lam` in Lean) have the premise that
    some φ! gives each, which PM does not print (`not_qthm_star82_45_without_given_P`,
    `not_qthm_star82_45_without_given_lambda`). -/
theorem q82_45 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) :=
  let C := symSelectionCls P (Q ʻʻₖ lam)
  let H := QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)
  have u := (qrelSels (S := S) (qgivenRProd P Q)).is hlam
  have v := (qrelSels (S := S) hP).is (qsymGivenImg Q lam)
  have e := qmpIff (q82_271 Q hP hlam) (qput (u.at2 v (fun _ => Kind.ext_eqL (Arg.isKind _) _)
    fun _ => (qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
  have a := qsyl (qcomp (qoneL (QL.t3_26 _ _)) (q10_11_21 fun φ => qded (
    have m := qselsOfCls (qput hP) (QL.t3_27 H (Arg.app (.rel j k) φ ∈ₖ C))
    qsubBothPut qrelCdom qrelDom (qput ((Arg.isKind _).red_p φ)) (qput (qgivenLimCdom Q lam))
      (qsubOfEq (qeqTransUnder (qselsCdom m) (qput (qsymEqSymm (qsym37_401 Q lam))))))))
    (q74_72 (Q ↾ₖ lam) ((qkfunSels P).1 (Q ʻʻₖ lam)))
  qmprIff (qextPut (G := fun μ => symHolds μ 𝐬𝐦ₖ C) (qextHoldsL _ _) e (qsimOf a))
    (qput (u.at2 v (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => qextHoldsR 𝐬𝐦ₖ _))
/-- ✱82·5 `⊢ : P ↾ Q''λ ∈ Cls → 1 . Q ↾ λ ∈ 1 → 1 . λ ⊂ ᗡ'Q . ⊃ . (P | Q)_Δ'λ sm D''P_Δ'Q''λ` [✱82·45 . ✱81·21] The
    hint. P and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star82_5_without_given_P`, `not_qthm_star82_5_without_given_lambda`). -/
theorem q82_5 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (QF.and (P ↾ₖ (Q ʻʻₖ lam) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) :=
  have u := (qrelSels (S := S) (qgivenRProd P Q)).is hlam
  have v := (qrelSels (S := S) hP).is (qsymGivenImg Q lam)
  have a := qmpIff (q82_45 Q hP hlam) (qput (u.at2 v (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => qextHoldsR 𝐬𝐦ₖ _))
  have b := qmpIff (qsyl (q81_21 hP (qsymGivenImg Q lam)) (QL.t3_27 _ _))
    (qput (v.at2 v (fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsL 𝐬𝐦ₖ _)) fun _ => qextHoldsR 𝐬𝐦ₖ _))
  qmprIff (qsyl (qcomp (qsyl (qandMono (QL.t3_27 _ _) (QL.t2_08 _)) a)
      (qweak (qweak (qsyl b (qiffMp (q73_31 _ _)))))) (q73_32 _ _ _))
    (qput (u.at2 v (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsR 𝐬𝐦ₖ _)))
/-- ✱82·51 `⊢ : P ↾ κ ∈ Cls → 1 . κ ↿ Q ∈ 1 → 1 . λ ⊂ ᗡ'Q . κ = Q''λ . ⊃ . (P | Q)_Δ'λ sm D''P_Δ'κ` [✱82·5 . ✱74·251]
    The hint. P and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star82_51_without_given_P`, `not_qthm_star82_51_without_given_lambda`). -/
theorem q82_51 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
      (κ =ₖ Q ʻʻₖ lam))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) :=
  let A := QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)
  have a := QL.t3_26 (S := S) A (κ =ₖ Q ʻʻₖ lam)
  have e := QL.t3_27 (S := S) A (κ =ₖ Q ʻʻₖ lam)
  have b := qsyl a (QL.t3_26 _ _)
  have c := qsyl a (QL.t3_27 _ _)
  have t := qsyl b (QL.t3_27 _ _)
  have f := qsyl (qsyl (qcomp (qcomp (qoneR t) c) e) (q74_251 Q κ lam)) (QL.t3_26 _ _)
  have p := qmpIff (qsyl b (QL.t3_26 _ _)) (qsyl e ((qmapLim P).ext (qextMem _) _ _))
  have d := qsyl (qcomp (qcomp p (qmpIff t (qsyl f (qextMem _ _ _)))) c) (q82_5 Q hP hlam)
  have u := qrelSels (S := S) (qgivenRProd P Q)
  have v := qrelSels hP
  have s := qmpIff d (qput ((u.is hlam).at2 (v.is (qsymGivenImg Q lam))
    (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsR 𝐬𝐦ₖ _)))
  qmprIff (qextPut (G := fun ν => symHolds (symSelectionCls (P ❘ₖ Q) lam) 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))
      ((qmapImg 𝐃ₖ).ext (qextHoldsR 𝐬𝐦ₖ _)) (qsyl e ((qkfunSels P).2 _ _)) s)
    (u.at2Under v (qput hlam) (qsyl e (qeqGivenL _ _))
      (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsR 𝐬𝐦ₖ _))
/-- ✱82·52 `⊢ : P ↾ κ ∈ Cls → 1 . κ ↿ Q ∈ 1 → 1 . κ ∈ D'Q_∈ . ⊃ . (P | Q)_Δ'Q̆''κ sm D''P_Δ'κ`. From ✱82·51 with Q ↾
    Q̆''κ for Q and Q̆''κ for λ, and κ = Q''Q̆''κ (`qimageSides`). PM takes any λ with κ = Q''λ and λ ⊂ ᗡ'Q. P has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star82_52_without_given`). -/
theorem q82_52 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P)) : QThm S (imp
    (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ))
    (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) :=
  let lam := Q̆ₖ ʻʻₖ κ
  let U := Q ↾ₖ lam
  let A := QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
  let B := symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ
  have a := QL.t3_26 (S := S) A B
  have b := qsyl (qandMono (QL.t3_27 _ _) (QL.t2_08 B)) (qimageSides (S := S) Q κ)
  have g := qsymGivenImg (S := S) Q̆ₖ κ
  have c := qlimCdom (qput (H := QF.and A B) g) (qput (qsym37_16 Q κ))
  have s := qcdomPut (qput (qgivenLimCdom Q lam)) (qextSubR lam) (qsubOfEq (qturnUnder c))
  have e := qeqTransUnder (qsyl b (QL.t3_27 _ _)) (qturnUnder (qeqTransUnder
    (qsyl (qturnUnder c) (qmapImg U _ _)) (qeqTransUnder (qput (qsym37_25 U)) (qput (qsym37_401 Q lam)))))
  have t := qsyl (qcomp (qsyl b (QL.t3_26 _ _)) (qput (qsym35_44 κ U))) (q71_222 U (qgivenLimDom κ U))
  have d := qsyl (qcomp (qcomp (qcomp (qsyl a (QL.t3_26 _ _)) t) s) e) (q82_51 U κ hP g)
  have v := qrelSels hP
  have gκ := qsyl e (qeqGivenL _ _)
  have r := qmpIff d ((qrelSels (qgivenRProd P U)).at2Under v (qput g) gκ
    (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsR 𝐬𝐦ₖ _))
  have f := qselsSame (qput (H := QF.and A B) (qgivenRProd P U)) (qput (qgivenRProd P Q))
    (qeqTransUnder (qput ((qmapLimL lam).put (qsym35_23 P Q lam))) (qput (qlimSelf _ _)))
  qmprIff (qextGet (G := fun μ => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ symSelectionCls P κ)) (qextHoldsL _ _) f r)
    ((qrelSels (qgivenRProd P Q)).at2Under v (qput g) gκ
      (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsR 𝐬𝐦ₖ _))
/-- For given P, if H gives κ, P ↾ κ ∈ Cls → 1, Γ = P⃗''κ and s'Γ = δ, then D''P_Δ'κ consists under H of the
    subclasses of δ meeting each member of Γ in a unit class. -/
theorem qselsDomainsOfImage [Reducibility S] {H : QF V} {P : Sym V (.rel j k)} {κ : Sym V (.cls k)}
    {Γ : Sym V (.cls (.cls j))} {δ : Sym V (.cls j)} (hP : QThm S (symGiven P))
    (g : QThm S (imp H (symGiven κ))) (p : QThm S (imp H (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (e : QThm S (imp H (Γ =ₖ P⃗ₖ ʻʻₖ κ))) (d : QThm S (imp H (sʻΓ =ₖ δ))) :
    QThm S (imp H (𝐃ₖ ʻʻₖ symSelectionCls P κ =ₖ fun μ =>
      QF.and (symAll fun α => imp (α ∈ₖ Γ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ δ))) :=
  let F := fun (β μ : Sym V (.cls j)) => QF.and (symAll fun α => imp (α ∈ₖ Γ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ β)
  have hF : KFun S F := .ofCls (fun β => Kind.ext_and
    (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) ((qmapInterL _).ext (qextMem 𝟏ₖ))) (qextSubL β))
    fun μ => Kind.ext_and (Kind.ext_const _) (qextSubR μ)
  have a := qgivenImp (S := S) (G := fun γ => imp
    (QF.and (P ↾ₖ γ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Γ =ₖ P⃗ₖ ʻʻₖ γ)) (𝐃ₖ ʻʻₖ symSelectionCls P γ =ₖ F (sʻΓ)))
    (Kind.ext_imp (Kind.ext_and ((qmapLim P).ext (qextMem _))
      ((qmapImg P⃗ₖ).ext (Kind.ext_eqR (Arg.isKind _) Γ)))
      ((qkfunSels P).ext ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _)))) (fun φ =>
        have t := (Arg.isKind (S := S) (V := V) (.cls k)).red_p φ
        qsyl (q81_3 hP t Γ) (qiffMp (((qrelSels hP).is t).at ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))))) κ
  qeqTransUnder (qimpMpH (qcomp p e) (qsyl g a)) (qsyl d (hF.2 _ _))
/-- ✱82·53 `⊢ : P ↾ κ, R ↾ κ ∈ Cls → 1 . κ ↿ Q ∈ 1 → 1 . κ ∈ D'Q_∈ . P⃗''κ = R⃗''κ . ⊃ . (P | Q)_Δ'Q̆''κ sm (R |
    Q)_Δ'Q̆''κ . D''(P | Q)_Δ'Q̆''κ = D''(R | Q)_Δ'Q̆''κ = μ̂{α ∈ P⃗''κ . ⊃_α . μ ∩ α ∈ 1 : μ ⊂ P''κ} = D''P_Δ'κ =
    D''R_Δ'κ`. The last conjunct is a chain of four links. PM's Dem., with ✱81·3 for ✱81·31: D''P_Δ'κ and D''R_Δ'κ are
    each the class of the third link (`qselsDomainsOfImage`). P and R have the premise that some φ! gives each, which
    PM does not print (`not_qthm_star82_53_without_given_P`, `not_qthm_star82_53_without_given_R`). -/
theorem q82_53 [Reducibility S] {P : Sym V (.rel j k)} (hP : QThm S (symGiven P))
    {R : Sym V (.rel j k)} (hR : QThm S (symGiven R)) : QThm S (imp
    (QF.and (QF.and (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ)) (P⃗ₖ ʻʻₖ κ =ₖ R⃗ₖ ʻʻₖ κ))
    (QF.and
      (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun ν => symHolds μ 𝐬𝐦ₖ ν)
      (QF.and (QF.and (QF.and
        (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun ν =>
          𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)
        (symDesc ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ =>
          QF.and (symAll fun α => imp (α ∈ₖ P⃗ₖ ʻʻₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ)))
        (symDesc (P𝚫ₖ ʻₖ κ) fun ν => (fun μ =>
          QF.and (symAll fun α => imp (α ∈ₖ P⃗ₖ ʻʻₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ)) =ₖ 𝐃ₖ ʻʻₖ ν))
        (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (R𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)))) :=
  let A := QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  let B := κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ
  let C := symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ
  let E := P⃗ₖ ʻʻₖ κ =ₖ R⃗ₖ ʻʻₖ κ
  let H := QF.and (QF.and (QF.and A B) C) E
  let lam := Q̆ₖ ʻʻₖ κ
  have a := QL.t3_26 (S := S) (QF.and (QF.and A B) C) E
  have b := qsyl a (QL.t3_26 _ _)
  have p := qsyl b (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
  have r := qsyl b (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
  have q := qcomp (qsyl b (QL.t3_27 _ _)) (qsyl a (QL.t3_27 _ _))
  have g := qsyl (qsyl q (qimageSides Q κ)) (qsyl (QL.t3_27 _ _) (qeqGivenL _ _))
  have gl := qput (H := H) (qsymGivenImg (S := S) Q̆ₖ κ)
  have d := qselsDomainsOfImage hP g p (qput ((Arg.isKind _).reflX (qsymGivenImg P⃗ₖ κ))) (qput (q40_5 P κ))
  have f := qselsDomainsOfImage hR g r (QL.t3_27 _ _) (qput (q40_5 P κ))
  have e := qeqTransUnder d (qturnUnder f)
  have u := qrelSels (S := S) (qgivenRProd P Q)
  have v := qrelSels (S := S) (qgivenRProd R Q)
  have x := qrelSels hP
  have y := qrelSels hR
  have dp := qmpIff (qsyl q (q82_33 Q κ hP)) (u.at2Under x gl g
    (fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqR (Arg.isKind _) _))
  have dr := qmpIff (qsyl q (q82_33 Q κ hR)) (v.at2Under y gl g
    (fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqR (Arg.isKind _) _))
  have sp := qmpIff (qsyl (qcomp (qcomp p (qsyl b (QL.t3_27 _ _))) (qsyl a (QL.t3_27 _ _))) (q82_52 Q κ hP))
    (u.at2Under x gl g (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsR 𝐬𝐦ₖ _))
  have sr := qmpIff (qsyl (qcomp (qcomp r (qsyl b (QL.t3_27 _ _))) (qsyl a (QL.t3_27 _ _))) (q82_52 Q κ hR))
    (v.at2Under y gl g (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => (qmapImg 𝐃ₖ).ext (qextHoldsR 𝐬𝐦ₖ _))
  have sim := qsyl (qcomp (qextGet (G := fun α => symHolds (symSelectionCls (P ❘ₖ Q) lam) 𝐬𝐦ₖ α)
    (qextHoldsR _ _) e sp) (qsyl sr (qsimTurn _ _))) (q73_32 _ _ _)
  qcomp (qmprIff sim (u.at2Under v gl gl (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => qextHoldsR 𝐬𝐦ₖ _))
    (qcomp (qcomp (qcomp
      (qmprIff (qeqTransUnder dp (qeqTransUnder e (qturnUnder dr))) (u.at2Under v gl gl
        (fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))
        fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))
      (qmprIff (qeqTransUnder dr f) (v.atUnder gl ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _)))))
      (qmprIff (qturnUnder d) (x.atUnder g ((qmapImg 𝐃ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))))
      (qmprIff e (x.at2Under y g g (fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _))
        fun _ => (qmapImg 𝐃ₖ).ext (Kind.ext_eqR (Arg.isKind _) _))))
end Similar

/-! ## ✱82·23, ✱82·231, ✱82·41 and ✱82·411 as the print of 1910 has them

  Each is false with Cls → 1. The instance has one shape for all four: x and y are different things of one kind, and two
  relations are needed, x ↓ x ⊍ y ↓ x, which has two referents for one relatum, and x ↓ x. Each formula is a definition
  here, with the letters that the print has, so that it can be compared with the page. The four theorems take the
  null-class and the universal class of classes for x and y. These are two in every type of classes of classes, and no
  variable is needed to show it. -/
section Printed
/-- ✱82·23 as the print of 1910 has it (p. 525): `Q ↾ λ ∈ Cls → 1 . κ = Q''λ . R ∈ (P | Q)_Δ'λ . ⊃ . R | Q̆ ∈ P_Δ'κ`. -/
@[reducible] def QF.printed82_23 (P : Sym V (.rel j k)) (Q : Sym V (.rel k l)) (κ : Sym V (.cls k))
    (lam : Sym V (.cls l)) (R : Sym V (.rel j l)) : QF V := imp
  (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
  (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ)
/-- ✱82·231 as the print of 1910 has it (p. 526): `Q ↾ λ ∈ Cls → 1 . R ∈ (P | Q)_Δ'λ . ⊃ . R | Q̆ ∈ P_Δ'Q''λ . R = R |
    Q̆ | Q ↾ λ`. -/
@[reducible] def QF.printed82_231 (P : Sym V (.rel j k)) (Q : Sym V (.rel k l)) (lam : Sym V (.cls l))
    (R : Sym V (.rel j l)) : QF V := imp
  (QF.and (Q ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
  (QF.and (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ) (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ (Q ↾ₖ lam)))
/-- ✱82·41 as the print of 1910 has it (p. 528): `T ∈ Cls → 1 . M ∈ (T | P)_Δ'λ . ⊃ . T̆ | M ∈ P_Δ'λ . M = T | T̆ | M`.
    -/
@[reducible] def QF.printed82_41 (T : Sym V (.rel j k)) (P : Sym V (.rel k l)) (lam : Sym V (.cls l))
    (M : Sym V (.rel j l)) : QF V := imp
  (QF.and (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => M ∈ₖ μ))
  (QF.and (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T̆ₖ ❘ₖ M ∈ₖ μ) (M =ₖ T ❘ₖ T̆ₖ ❘ₖ M))
/-- ✱82·411 as the print of 1910 has it (p. 529): `T ∈ Cls → 1 . ⊃ . (T | P)_Δ'λ ⊂ T|''P_Δ'λ`. -/
@[reducible] def QF.printed82_411 (T : Sym V (.rel j k)) (P : Sym V (.rel k l)) (lam : Sym V (.cls l)) : QF V := imp
  (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ lam) fun ν => μ ⊂ₖ symProdL T ʻʻₖ ν)

/-- The universal class of classes is not the null-class of classes: Λ itself is a member of the first. -/
theorem qunivNotNull [Reducibility S] : QThm S ((𝐕ₖ : Sym V (.cls (.cls k))) ≠ₖ Λₖ) :=
  QThm.mp ((Arg.isKind _).reflX qgivenUniv) (qrefute (H := (𝐕ₖ : Sym V (.cls (.cls k))) =ₖ 𝐕ₖ)
    (qeqTake (QL.t3_27 _ _) (qput (qsym24_104 qgivenNull))) (qput (qsym24_105 (Λₖ : Sym V (.cls k)))))
/-- An implication is false if its hypothesis is proved, and its conclusion, under the implication, gives A, which is
    refuted. -/
theorem qrefuteImp {A B C : QF V} (hA : QThm S A) (h : QThm S (imp B C)) (hC : QThm S (.neg C)) :
    QThm S (.neg (imp A B)) :=
  QThm.mp hC (QThm.mp (qsyl (qimpMpH (qput hA) (QL.t2_08 (imp A B))) h) (QL.t2_16 _ _))
variable {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
include hx in
/-- x ↓ x ∈ P_Δ'ι'x, if xPx. ι'x is written as the class that it is. -/
theorem qpairSelected [Reducibility S] {P : Sym V (.rel k k)} (h : QThm S (symHolds x P x)) :
    QThm S (symDesc (P𝚫ₖ ʻₖ (symUnit x)) fun μ => symPair x x ∈ₖ μ) :=
  QThm.mp h (qselsMake (qholdsGivenM x P x) (qput (qoneL (H := symHolds x P x) (qput (qpairOne x x)) |> QThm.mp h))
    (qmprIff (QL.t2_08 _) (qpairSub (qput hx) (qput hx) P)) (qpairCdom (qput hx) x))
include hx in
/-- x ↓ x holds of x and x. -/
theorem qpairSelf [Reducibility S] : QThm S (symHolds x (symPair x x) x) :=
  QThm.mp (qandI ((Arg.isKind _).reflX hx) ((Arg.isKind _).reflX hx)) (qiffMpr (qpairAt x x x x))
include hx in
/-- x ↓ x ⊍ y ↓ x is in Cls → 1: its relata are all x. -/
theorem qtwoMany [Reducibility S] : QThm S (symPair x x ⊍ₖ symPair y x ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) :=
  have e : ∀ φ θ, QThm S (imp (symHolds (Arg.app k φ) (symPair x x ⊍ₖ symPair y x) (Arg.app k θ)) (Arg.app k θ =ₖ x)) :=
    fun _ _ => qsyl (qiffMp (qpairsAt _ _ _ _ _ _)) (qorOut (QL.t2_08 _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
  QThm.mp ((Arg.isKind _).reflX hx) (qmanyMake (H := x =ₖ x) (qgivenRUnion _ _) fun φ θ χ =>
    qeqTransUnder (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (e φ θ)))
      (qturnUnder (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (e φ χ)))))
include hx hy in
/-- It holds of x and x and of y and x. -/
theorem qtwoHolds [Reducibility S] : QThm S (symHolds x (symPair x x ⊍ₖ symPair y x) x) ∧
    QThm S (symHolds y (symPair x x ⊍ₖ symPair y x) x) :=
  have r := fun {z : Sym V k} (hz : QThm S (symGiven z)) => (Arg.isKind (S := S) (V := V) k).reflX hz
  ⟨QThm.mp (qandI (r hx) (r hx)) (qsyl (QL.t2_2 _ _) (qiffMpr (qpairsAt _ _ _ _ _ _))),
    QThm.mp (qandI (r hy) (r hx)) (qsyl (qorIn _ _) (qiffMpr (qpairsAt _ _ _ _ _ _)))⟩
include hx hy in
/-- ✱82·23 as printed is refuted by any two different things x and y of one kind. -/
theorem refute82_23 [Reducibility S] (hne : QThm S (y ≠ₖ x)) : QThm S (.neg (QF.printed82_23 (symPair x x)
    (symPair x x ⊍ₖ symPair y x) ((symPair x x ⊍ₖ symPair y x) ʻʻₖ symUnit x) (symUnit x) (symPair x x))) :=
  let Q := symPair x x ⊍ₖ symPair y x
  have t := qtwoHolds hx hy
  have m := QThm.mp (qtwoMany (y := y) hx) (qsyl (QL.t2_08 _) (qoneClsSubR (T := Q ↾ₖ symUnit x)
    (qput (qgivenLimCdom Q _)) (QL.t2_08 _) (qput (qsym35_441 Q _))))
  qrefuteImp (qandI (qandI m ((Arg.isKind _).reflX ((qkfunImg Q).1 _)))
      (qpairSelected hx (QThm.mp (qtwoHolds hx hy).1 (qprodIn (qput (qpairSelf hx)) (QL.t2_08 _)))))
    (qsyl (qrSubTake (qselsSub (QL.t2_08 _))
        (qput (QThm.mp t.2 (qprodIn (qput (qpairSelf hx)) (qconvIn (QL.t2_08 _))))))
      (qsyl (qiffMp (qpairAt x x y x)) (QL.t3_27 _ _))) hne
include hx hy in
/-- ✱82·231 as printed is refuted by any two different things x and y of one kind. -/
theorem refute82_231 [Reducibility S] (hne : QThm S (y ≠ₖ x)) : QThm S (.neg (QF.printed82_231 (symPair x x)
    (symPair x x ⊍ₖ symPair y x) (symUnit x) (symPair x x))) :=
  let Q := symPair x x ⊍ₖ symPair y x
  have t := qtwoHolds hx hy
  have m := QThm.mp (qtwoMany (y := y) hx) (qsyl (QL.t2_08 _) (qoneClsSubR (T := Q ↾ₖ symUnit x)
    (qput (qgivenLimCdom Q _)) (QL.t2_08 _) (qput (qsym35_441 Q _))))
  qrefuteImp (qandI m (qpairSelected hx (QThm.mp t.1 (qprodIn (qput (qpairSelf hx)) (QL.t2_08 _)))))
    (qsyl (QL.t3_26 _ _) (qsyl (qrSubTake (qselsSub (QL.t2_08 _))
        (qput (QThm.mp t.2 (qprodIn (qput (qpairSelf hx)) (qconvIn (QL.t2_08 _))))))
      (qsyl (qiffMp (qpairAt x x y x)) (QL.t3_27 _ _)))) hne
include hx hy in
/-- ✱82·41 as printed is refuted by any two different things x and y of one kind. -/
theorem refute82_41 [Reducibility S] (hne : QThm S (y ≠ₖ x)) : QThm S (.neg (QF.printed82_41
    (symPair x x ⊍ₖ symPair y x) (symPair x x) (symUnit x) (symPair x x))) :=
  have t := qtwoHolds hx hy
  have p := qpairSelf (S := S) hx
  qrefuteImp (qandI (qtwoMany hx) (qpairSelected hx (QThm.mp t.1 (qprodIn (QL.t2_08 _) (qput p)))))
    (qsyl (QL.t3_27 _ _) (qsyl (qrEqTake (qturnUnder (QL.t2_08 _))
        (qput (QThm.mp p (qprodIn (qput (QThm.mp t.2 (qprodIn (QL.t2_08 _) (qconvIn (qput t.1))))) (QL.t2_08 _)))))
      (qsyl (qiffMp (qpairAt y x x x)) (QL.t3_26 _ _)))) hne
include hx hy in
/-- ✱82·411 as printed is refuted by any two different things x and y of one kind. -/
theorem refute82_411 [Reducibility S] (hne : QThm S (y ≠ₖ x)) : QThm S (.neg (QF.printed82_411
    (symPair x x ⊍ₖ symPair y x) (symPair x x) (symUnit x))) :=
  let T := symPair x x ⊍ₖ symPair y x
  let P := symPair x x
  have t := qtwoHolds hx hy
  have p := qpairSelf (S := S) hx
  have g := (qkfunUnit (S := S)).1 x
  have a := qpairSelected hx (QThm.mp t.1 (qprodIn (QL.t2_08 _) (qput p)))
  qrefuteImp (qtwoMany hx) (
    let H := symSelectionCls (T ❘ₖ P) (symUnit x) ⊂ₖ symProdL T ʻʻₖ symSelectionCls P (symUnit x)
    qsyl (qiffMp (((qrelSels (qgivenRProd T P)).is g).at2 ((qrelSels (qgivenPair x x)).is g) (fun _ => qextSubL _)
        fun _ => (qkfunImg _).ext (qextSubR _)))
      (qexOut (H := H) (qsyl (qsubTake (QL.t2_08 H) (qput (QThm.mp a (qiffMp (((qrelSels (qgivenRProd T P)).is g).at
          (qextMemCls _)))))) (qiffMp ((qrelProdL T).mem P _))) fun ρ =>
        have w := QL.t3_27 (S := S) H (QF.and (Arg.app (.rel k k) ρ ∈ₖ symSelectionCls P (symUnit x))
          (P =ₖ T ❘ₖ Arg.app (.rel k k) ρ))
        have n := qselsOfCls (qput (qgivenPair x x)) (qsyl w (QL.t3_26 _ _))
        qselsTake n (qput (QThm.mp hx (qunitHas (QL.t2_08 _)))) fun φ =>
          have r := QL.t3_27 (S := S) (QF.and H (QF.and (Arg.app (.rel k k) ρ ∈ₖ symSelectionCls P (symUnit x))
            (P =ₖ T ❘ₖ Arg.app (.rel k k) ρ))) (symHolds (Arg.app k φ) (Arg.app (.rel k k) ρ) x)
          have e := qsyl (qrSubTake (qselsSub (qweak n)) r) (qsyl (qiffMp (qpairAt _ _ _ _)) (QL.t3_26 _ _))
          qsyl (qrEqTake (qturnUnder (qweak (qsyl w (QL.t3_27 _ _)))) (qprodIn (qput t.2)
              (qextGet (G := fun z => symHolds z (Arg.app (.rel k k) ρ) x) (qextHoldsL _ _) e r)))
            (qsyl (qiffMp (qpairAt y x x x)) (QL.t3_26 _ _)))) hne

/-- ✱82·23 is false in the print of 1910. The letters: Q is Λ ↓ Λ ⊍ V ↓ Λ, P and R are Λ ↓ Λ, λ is ι'Λ and κ is Q''λ,
    where Λ and V are the null-class and the universal class of classes. -/
theorem check_star82_23_as_printed [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ; let Q := symPair x x ⊍ₖ symPair y x
    QThm S (.neg (QF.printed82_23 (symPair x x) Q (Q ʻʻₖ symUnit x) (symUnit x) (symPair x x))) :=
  refute82_23 qgivenNull qgivenUniv qunivNotNull
/-- ✱82·231 is false in the print of 1910, with the letters of `check_star82_23_as_printed`; the factor that fails is
    the first. -/
theorem check_star82_231_as_printed [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed82_231 (symPair x x) (symPair x x ⊍ₖ symPair y x) (symUnit x) (symPair x x))) :=
  refute82_231 qgivenNull qgivenUniv qunivNotNull
/-- ✱82·41 is false in the print of 1910. The letters: T is Λ ↓ Λ ⊍ V ↓ Λ, P and M are Λ ↓ Λ, and λ is ι'Λ; the factor
    that fails is the second. -/
theorem check_star82_41_as_printed [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed82_41 (symPair x x ⊍ₖ symPair y x) (symPair x x) (symUnit x) (symPair x x))) :=
  refute82_41 qgivenNull qgivenUniv qunivNotNull
/-- ✱82·411 is false in the print of 1910, with the letters of `check_star82_41_as_printed`. -/
theorem check_star82_411_as_printed [Reducibility S] :
    let x : Sym V (.cls (.cls k)) := Λₖ; let y : Sym V (.cls (.cls k)) := 𝐕ₖ
    QThm S (.neg (QF.printed82_411 (symPair x x ⊍ₖ symPair y x) (symPair x x) (symUnit x))) :=
  refute82_411 qgivenNull qgivenUniv qunivNotNull
end Printed
/-- For relations between terms and classes of terms ✱82·27, ✱82·45 and ✱82·5 hold as printed: each premise on a letter
    is a theorem there. -/
theorem check_star82_terms [Reducibility S] {a b c : Ty} (P : Sym V (.rel (.ind a) (.ind b)))
    (Q : Sym V (.rel (.ind b) (.ind c))) (κ : Sym V (.cls (.ind b))) (lam : Sym V (.cls (.ind c))) :
    QThm S (imp
      (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
      (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) ∧
    QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
      (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) ∧
    QThm S (imp
      (QF.and (QF.and (P ↾ₖ (Q ʻʻₖ lam) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
      (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) :=
  ⟨q82_27 Q lam (Arg.given_rel P) (Arg.given_cls κ), q82_45 Q (Arg.given_rel P) (Arg.given_cls lam),
    q82_5 Q (Arg.given_rel P) (Arg.given_cls lam)⟩
/-! ### What the counter-models of ✱82 to ✱85 use: classes with no member and relations that hold between nothing

  Under ∼(some φ! gives α) no φ!'s object is a member of α, and under ∼(some φ! gives R) R holds between no two; the
  same is a theorem of Λ and Λ̇. The lemmas carry it through ↾, ↿, '', ∩, ∪ and s, and draw what a hypothesis asks. -/
section Nothing
variable {j : Arg} {H A : QF V} {R T : Sym V (.rel k l)} {α γ : Sym V (.cls k)} {β : Sym V (.cls l)}
/-- ∼A under H, if A implies (∃x) . Bx and H implies ∼Bx for every x. -/
theorem qnoneOut {τ : Ty} {B : V τ → QF V} (a : QThm S (imp A (ex B))) (h : ∀ x, QThm S (imp H (.neg (B x)))) :
    QThm S (imp H (.neg A)) :=
  qsyl (qsyl (q10_11_21 h) (qiffMpr (q10_252 _))) (QThm.mp a (QL.t2_16 _ _))
/-- Λ has no member, -/
theorem qnoneNull [Reducibility S] (φ) : QThm S (imp H (.neg (Arg.app k φ ∈ₖ (Λₖ : Sym V (.cls k))))) :=
  qput (qsym24_105 _)
/-- nor has α, if no predicative function gives it; -/
theorem qnoneOff [Reducibility S] (α : Sym V (.cls k)) (φ) :
    QThm S (imp (.neg (symGiven α)) (.neg (Arg.app k φ ∈ₖ α))) := QThm.mp (qmemGivenR _ α) (QL.t2_16 _ _)
/-- Λ̇ holds between nothing, -/
theorem qnoneRNull [Reducibility S] (φ θ) :
    QThm S (imp H (.neg (symHolds (Arg.app k φ) (Λ̇ₖ : Sym V (.rel k l)) (Arg.app l θ)))) :=
  qput (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ))
/-- nor does R, if no predicative function gives it. -/
theorem qnoneROff [Reducibility S] (R : Sym V (.rel k l)) (φ θ) :
    QThm S (imp (.neg (symGiven R)) (.neg (symHolds (Arg.app k φ) R (Arg.app l θ)))) :=
  QThm.mp (qholdsGivenM _ R _) (QL.t2_16 _ _)
/-- So R''β has no member, if β has none -/
theorem qnoneImg [Reducibility S] (R : Sym V (.rel k l)) (b : ∀ θ, QThm S (imp H (.neg (Arg.app l θ ∈ₖ β)))) (φ) :
    QThm S (imp H (.neg (Arg.app k φ ∈ₖ R ʻʻₖ β))) :=
  qnoneOut (qiffMp (qsym37_1 R β _)) fun θ => qsyl (b θ) (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
/-- or if R holds between nothing; -/
theorem qnoneImgR [Reducibility S] (β : Sym V (.cls l))
    (r : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) R (Arg.app l θ))))) (φ) :
    QThm S (imp H (.neg (Arg.app k φ ∈ₖ R ʻʻₖ β))) :=
  qnoneOut (qiffMp (qsym37_1 R β _)) fun θ => qsyl (r φ θ) (QThm.mp (QL.t3_27 _ _) (QL.t2_16 _ _))
/-- R ↾ β holds between nothing, if β has no member; -/
theorem qnoneLim [Reducibility S] (R : Sym V (.rel k l)) (b : ∀ θ, QThm S (imp H (.neg (Arg.app l θ ∈ₖ β)))) (φ θ) :
    QThm S (imp H (.neg (symHolds (Arg.app k φ) (R ↾ₖ β) (Arg.app l θ)))) :=
  qsyl (b θ) (QThm.mp (qlimR (QL.t2_08 _)) (QL.t2_16 _ _))
/-- or R holds between nothing, -/
theorem qnoneLimR [Reducibility S] (β : Sym V (.cls l))
    (r : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) R (Arg.app l θ))))) (φ θ) :
    QThm S (imp H (.neg (symHolds (Arg.app k φ) (R ↾ₖ β) (Arg.app l θ)))) :=
  qsyl (r φ θ) (QThm.mp (qlimL (QL.t2_08 _)) (QL.t2_16 _ _))
/-- and α ↿ R likewise. -/
theorem qnoneLimL [Reducibility S] (R : Sym V (.rel k l)) (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α)))) (φ θ) :
    QThm S (imp H (.neg (symHolds (Arg.app k φ) (α ↿ₖ R) (Arg.app l θ)))) :=
  qsyl (a φ) (QThm.mp (qsyl (qiffMp (qsym35_1 α R _ _)) (QL.t3_26 _ _)) (QL.t2_16 _ _))
/-- α ∩ γ has no member, if α has none, -/
theorem qnoneMeet [Reducibility S] (γ : Sym V (.cls k)) (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α)))) (φ) :
    QThm S (imp H (.neg (Arg.app k φ ∈ₖ α ∩ₖ γ))) :=
  qsyl (a φ) (QThm.mp (qsyl (qiffMp (qsym22_33 α γ _)) (QL.t3_26 _ _)) (QL.t2_16 _ _))
/-- α ∪ γ has none, if neither has, -/
theorem qnoneJoin [Reducibility S] (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α))))
    (c : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ γ)))) (φ) : QThm S (imp H (.neg (Arg.app k φ ∈ₖ α ∪ₖ γ))) :=
  qabsurd (qjoinOut (QL.t3_27 _ _) (qclash (QL.t3_27 _ _) (qweak (qweak (a φ))))
    (qclash (QL.t3_27 _ _) (qweak (qweak (c φ)))))
/-- and s'κ has none, if κ has none. -/
theorem qnoneSum [Reducibility S] {κ : Sym V (.cls (.cls k))}
    (b : ∀ φ, QThm S (imp H (.neg (Arg.app (.cls k) φ ∈ₖ κ)))) (φ) : QThm S (imp H (.neg (Arg.app k φ ∈ₖ sʻκ))) :=
  qnoneOut (qiffMp (q40_11 κ _)) fun θ => qsyl (b θ) (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
/-- Two classes that have no member are identical, if predicative functions give them; -/
theorem qnoneEq [Reducibility S] (ha : QThm S (symGiven α)) (hc : QThm S (symGiven γ))
    (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α)))) (c : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ γ)))) :
    QThm S (imp H (α =ₖ γ)) := qclsEqUnder (qput ha) (qput hc) fun φ =>
  qiffIn (qclash (QL.t3_27 _ _) (qweak (a φ))) (qclash (QL.t3_27 _ _) (qweak (c φ)))
/-- and two such relations. -/
theorem qnoneREq [Reducibility S] (hR : QThm S (symGiven R)) (hT : QThm S (symGiven T))
    (r : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) R (Arg.app l θ)))))
    (t : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) T (Arg.app l θ))))) :
    QThm S (imp H (R =ₖ T)) := qrelEqUnder (qput hR) (qput hT) fun φ θ =>
  qiffIn (qclash (QL.t3_27 _ _) (qweak (r φ θ))) (qclash (QL.t3_27 _ _) (qweak (t φ θ)))
/-- A class that has no member is contained in any class, -/
theorem qnoneSub [Reducibility S] (γ : Sym V (.cls k)) (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α)))) :
    QThm S (imp H (α ⊂ₖ γ)) := q10_11_21 fun φ => qsyl (a φ) (QL.t2_21 _ _)
/-- in D'Λ̇ -/
theorem qnoneDom [Reducibility S] (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α)))) :
    QThm S (imp H (symDesc (𝐃ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun γ => α ⊂ₖ γ)) :=
  qsyl (qnoneSub _ a) (qiffMpr ((qrelDom.is qgivenRNull).at (qextSubR α)))
/-- and in ᗡ'Λ̇. -/
theorem qnoneCdom [Reducibility S] (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α)))) :
    QThm S (imp H (symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel l k))) fun γ => α ⊂ₖ γ)) :=
  qsyl (qnoneSub _ a) (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubR α)))
/-- Λ̇ ∈ P_Δ'β, if β has no member and predicative functions give P and β. -/
theorem qnoneSel [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hβ : QThm S (symGiven β))
    (b : ∀ θ, QThm S (imp H (.neg (Arg.app l θ ∈ₖ β)))) : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ β) fun μ => Λ̇ₖ ∈ₖ μ)) :=
  qselsNull (qput hP) qnullIs0 (qnoneEq hβ qgivenNull b qnoneNull)
/-- R | T holds between nothing, if R does; -/
theorem qnoneProd [Reducibility S] {R : Sym V (.rel k l)} (T : Sym V (.rel l j))
    (r : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) R (Arg.app l θ))))) (φ θ) :
    QThm S (imp H (.neg (symHolds (Arg.app k φ) (R ❘ₖ T) (Arg.app j θ)))) :=
  qnoneOut (qiffMp (qsym34_1 R T _ _)) fun χ => qsyl (r φ χ) (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
/-- so that (∃M) . M ∈ P_Δ'β . Λ̇ = M | Q, for M = Λ̇, if β has no member. -/
theorem qnoneFactor [Reducibility S] (Q : Sym V (.rel l j)) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P))
    (hβ : QThm S (symGiven β)) (b : ∀ θ, QThm S (imp H (.neg (Arg.app l θ ∈ₖ β)))) : QThm S (imp H
    (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ β) fun μ => M ∈ₖ μ) (Λ̇ₖ =ₖ M ❘ₖ Q))) :=
  qselsFactor (qnoneSel hP hβ b) (qnoneREq qgivenRNull (qgivenRProd _ _) qnoneRNull (qnoneProd Q qnoneRNull))
/-- Λ ∈ D'R_∈, since Λ = R''Λ. -/
theorem qnoneEps [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp H (symDesc (𝐃ₖ ʻₖ symEps R) fun μ => Λₖ ∈ₖ μ)) :=
  qput (QThm.mp (QThm.mp (qsymEqSymm (qsym37_29 R)) (Kind.ex_at ((qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _))
    qgivenNull)) (qiffMpr (qinDomEps _ _)))
/-- X ∈ α is refuted for any X, if no φ!'s object is a member of α. -/
theorem qnoneAny [Reducibility S] (a : ∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ α)))) (X : Sym V k) :
    QThm S (imp H (X ∼∈ₖ α)) := qnoneOut (qexOfMem X α) a
/-- P_Δ holds between nothing, if no predicative function gives P. -/
theorem qnoneSelsOf [Reducibility S] (P : Sym V (.rel k l)) (φ θ) :
    QThm S (imp (.neg (symGiven P)) (.neg (symHolds (Arg.app (.cls (.rel k l)) φ) P𝚫ₖ (Arg.app (.cls l) θ)))) :=
  QThm.mp (qsyl (qiffMp (qselsAt P _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (QL.t2_16 _ _)
/-- Λ ∈ D''(ιν)(Φν) under H, if H implies Λ̇ ∈ (ιν)(Φν). -/
theorem qnoneDoms [Reducibility S] {Φ : Sym V (.cls (.rel k l)) → QF V}
    (h : QThm S (imp H (symDesc Φ fun ν => Λ̇ₖ ∈ₖ ν))) : QThm S (imp H (symDesc Φ fun ν => Λₖ ∈ₖ 𝐃ₖ ʻʻₖ ν)) :=
  qdomsIn h (qput (qsymEqSymm qnullSides.2))
/-- D'R has no member and ᗡ'R none, for the classes that the two are, if R holds between nothing; -/
theorem qnoneSides [Reducibility S] (r : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) R (Arg.app l θ))))) :
    (∀ φ, QThm S (imp H (.neg (Arg.app k φ ∈ₖ symDomCls R)))) ∧ ∀ θ, QThm S
      (imp H (.neg (Arg.app l θ ∈ₖ symCdomCls R))) :=
  ⟨fun φ => qabsurd (qdomOut (QL.t3_27 _ _) fun θ => qclash (QL.t3_27 _ _) (qweak (qweak (r φ θ)))),
    fun θ => qabsurd (qcdomOut (QL.t3_27 _ _) fun φ => qclash (QL.t3_27 _ _) (qweak (qweak (r φ θ))))⟩
/-- and ṡ'λ holds between nothing, if λ has no member. -/
theorem qnoneRSum [Reducibility S] {lam : Sym V (.cls (.rel k l))}
    (b : ∀ ρ, QThm S (imp H (.neg (Arg.app (.rel k l) ρ ∈ₖ lam)))) (φ θ) :
    QThm S (imp H (.neg (symHolds (Arg.app k φ) (ṡʻlam) (Arg.app l θ)))) :=
  qnoneOut (qiffMp (q41_11 lam _ _)) fun ρ => qsyl (b ρ) (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
/-- What Fx implies for every x, X ∈ x̂(Fx) implies. -/
theorem qinCap [Reducibility S] {F : Sym V (.cls k)} {g : QF V} (h : ∀ φ, QThm S (imp (F (Arg.app k φ)) g))
    (X : Sym V k) : QThm S (imp (X ∈ₖ F) g) :=
  qofMem (G := fun _ => g) (Kind.ext_const _) F (fun φ => qsyl (qimpMpH (QL.t2_08 _) (qsyl (qmemGivenR _ F)
    (qsyl (qmemRed F φ) (QL.t3_26 _ _)))) (h φ)) X
/-- g is proved, if a proposition Wμ = F about a description μ, which ∼g implies, has X ∈ F as a consequence because ∼g
    implies X ∈ Wμ, and X ∈ F implies g. -/
theorem qneedIn [Reducibility S] {A g : QF V} {Φ : Sym V k → QF V} {W : Sym V k → Sym V (.cls j)} {F : Sym V (.cls j)}
    {X : Sym V j} (h : QThm S (imp A (symDesc Φ fun μ => W μ =ₖ F))) (hW : Kind.Ext S (Arg.el k) fun μ => X ∈ₖ W μ)
    (a : QThm S (imp (.neg g) A)) (m : QThm S (imp (.neg g) (symDesc Φ fun μ => X ∈ₖ W μ)))
    (c : QThm S (imp (X ∈ₖ F) g)) : QThm S g :=
  QThm.mp (qsyl (qsyl (qsyl (qcomp (qsyl a h) m) (qdescJoin Φ _ hW)) (qdescOut _ fun _ =>
    qmpIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qextMemCls X _ _)))) c) (QL.t2_18 _)
/-- g is proved, if X ∈ α is a theorem and α has no member under ∼g. -/
theorem qneedMem [Reducibility S] {g : QF V} {X : Sym V k} (h : QThm S (X ∈ₖ α))
    (a : ∀ φ, QThm S (imp (.neg g) (.neg (Arg.app k φ ∈ₖ α)))) : QThm S g :=
  QThm.mp (qclash (qput h) (qnoneAny a X)) (QL.t2_18 _)
/-- ∃!P_Δ'(κ ∪ ι'z), if x has the relation P to z and no predicative function gives κ, so that κ ∪ ι'z = ι'z. -/
theorem qnoneAdd [Reducibility S] (κ : Sym V (.cls l)) {P : Sym V (.rel k l)} {x : Sym V k} {z : Sym V l}
    (h : QThm S (symHolds x P z)) :
    QThm S (imp (.neg (symGiven κ)) (symDesc (symFnVia P𝚫ₖ (fun α => κ ∪ₖ α) (ιₖ ʻₖ z)) fun μ => ∃!ₖ μ)) :=
  qdescHas (qselsViaIn ⟨fun _ => qgivenUnion _ _, qmapUnionR κ⟩ (qput (QThm.mp h (qholdsRight x P z)))
    (qselsMove (qselsPair (qput h)) (qturnUnder (qoffUnion κ (qkfunUnit.1 z)))))
end Nothing
/-! ### A relation that no predicative function gives -/
/-- X̂Ŷ(tagExpr X), a relation of classes of terms to things of any kind l that no predicative function gives; for the
    classes of terms it is `taggedRel`. -/
@[reducible] def taggedRelTo {l : Arg} : Sym tagModel.den (.rel (.cls (.ind .ind)) l) := fun X _ => tagExpr X
/-- That some φ! gives it is not a theorem of any system. o is any thing of the kind l. -/
theorem not_qthm_taggedRelTo_given (S : Sys tagModel.den) :
    ¬ QThm S (symGiven (taggedRelTo (l := .cls (.cls (.ind .ind))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let k : Arg := .cls (.ind .ind)
  let l : Arg := .cls (.cls (.ind .ind))
  let o : tagModel.den l.ty := tagModel.lam1 fun _ => true
  have r := fun φ => QThm.mp (qthm_withRed h) ((Arg.isRel k l).holdsRed (Arg.isKind k) (Arg.isKind l) taggedRelTo φ o)
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qimpIffTransL (qiffSymm (r θ)) (qimpIffTransR (qextHoldsL taggedRelTo (Arg.app l o) (pf θ) (pf φ)) (r φ))
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱82·21 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at Q = Λ̇, if no
    φ! gives λ, then the hypothesis holds, and the consequent, which is about Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star82_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => symDesc (ιₖ ʻₖ (Q ↾ₖ lam)) fun ν => μ =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qcomp (qoneL (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _)))) (qnoneCdom (qnoneOff _))))
/-- ✱82·221 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = M =
    Λ̇, if no φ! gives λ, then the hypothesis holds, and the consequent, which is about (P | Q)_Δ'λ, asserts that some
    φ! gives λ. -/
theorem not_qthm_star82_221_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl))
        (M : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => M ❘ₖ (Q ↾ₖ lam) ∈ₖ μ))
            := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λ̇ₖ Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qcomp (qoneL (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _)))) (qnoneCdom (qnoneOff _)))
        (qnoneSel qgivenRNull (qsymGivenImg _ _) (qnoneImg _ (qnoneOff _)))))
/-- ✱82·23 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q = R
    = Λ̇ and κ = λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_23_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ Λₖ taggedRel Λ̇ₖ)) (qselsNeedsRel _ _ _)
      (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))
        (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull)))
          (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull)))
/-- ✱82·231 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    R = Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'Q''λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_231_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl))
        (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
          (QF.and (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ) (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ (Q ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedRel Λ̇ₖ))
      (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _)) (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))
        (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull)))
/-- ✱82·24 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q = R
    = Λ̇ and κ = λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_24_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ))
          (lam =ₖ Q̆ₖ ʻʻₖ κ)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
            (QF.and (QF.and (κ =ₖ Q ʻʻₖ lam) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ)) (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ Q)))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ Λₖ taggedRel Λ̇ₖ))
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qselsNeedsRel _ _ _)))
        (qcomp (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneDom qnoneNull))
          (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull)))
            (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull)))
/-- ✱82·24 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Q = R =
    Λ̇ and λ = Λ, if no φ! gives κ, then the hypothesis holds, and the consequent, which says that κ is identical with
    something, asserts that some φ! gives κ. -/
theorem not_qthm_star82_24_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ))
          (lam =ₖ Q̆ₖ ʻʻₖ κ)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
            (QF.and (QF.and (κ =ₖ Q ʻʻₖ lam) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ❘ₖ Q̆ₖ ∈ₖ μ)) (R =ₖ R ❘ₖ Q̆ₖ ❘ₖ Q)))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls Λ̇ₖ Λ̇ₖ))
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qeqGivenL _ _))) (qcomp
        (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneDom (qnoneOff _)))
          (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ (qnoneOff _))))
            (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull)))
/-- ✱82·25 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q = R
    = Λ̇ and κ = λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_25_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ))
          (lam =ₖ Q̆ₖ ʻʻₖ κ)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
            (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ Λₖ taggedRel Λ̇ₖ))
      (qexGives fun _ => (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _))) (qcomp
        (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneDom qnoneNull))
          (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull)))
            (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull)))
/-- ✱82·25 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Q = R =
    Λ̇ and λ = Λ, if no φ! gives κ, then the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that
    some φ! gives κ. -/
theorem not_qthm_star82_25_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ))
          (lam =ₖ Q̆ₖ ʻʻₖ κ)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
            (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls Λ̇ₖ Λ̇ₖ))
      (qexGives fun _ => (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))) (qcomp
        (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneDom (qnoneOff _)))
          (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ (qnoneOff _))))
            (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull)))
/-- ✱82·251 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    R = Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'Q''λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_251_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl))
        (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))
          (symEx fun M => QF.and (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ (Q ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedRel Λ̇ₖ))
      (qexGives fun _ => (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _))) (qcomp
        (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull)))
/-- ✱82·26 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q = R
    = Λ̇ and κ = λ = Λ the hypothesis and the left member of the equivalence hold; the right, which is about P_Δ'κ,
    asserts that some φ! gives P. -/
theorem not_qthm_star82_26_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
          (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ) (symEx fun M => QF.and
            (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λₖ Λₖ taggedRel Λ̇ₖ))
      (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneDom qnoneNull))
        (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull)))
          (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull) (qexGives fun _ =>
            (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _))))
/-- ✱82·26 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Q = R =
    Λ̇ and λ = Λ, if no φ! gives κ, then the hypothesis and the left member of the equivalence hold; the right, which is
    about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star82_26_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
          (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ) (symEx fun M => QF.and
            (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λₖ taggedCls Λ̇ₖ Λ̇ₖ))
      (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneDom (qnoneOff _)))
        (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ (qnoneOff _))))
          (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull) (qexGives fun _ =>
            (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _))))
/-- ✱82·261 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    R = Λ̇ and λ = Λ the hypothesis and the left member of the equivalence hold; the right, which is about P_Δ'Q''λ,
    asserts that some φ! gives P. -/
theorem not_qthm_star82_261_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl))
        (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ) (symEx fun M => QF.and
            (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ (Q ↾ₖ lam))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λₖ taggedRel Λ̇ₖ))
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneCdom qnoneNull))
        (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull) (qexGives fun _ =>
          (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _))))
/-- ✱82·261 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = R =
    Λ̇, if no φ! gives λ, then the hypothesis and the right member of the equivalence hold; the left, which is about (P
    | Q)_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star82_261_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl))
        (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ) (symEx fun M => QF.and
            (symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ (Q ↾ₖ lam))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λ̇ₖ taggedCls Λ̇ₖ Λ̇ₖ))
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _))) (qnoneCdom (qnoneOff _)))
        (qnoneFactor _ qgivenRNull (qsymGivenImg _ _) (qnoneImg _ (qnoneOff _))) (qselsNeedsCls _ _ _))
/-- ✱82·27 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_27_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ Λₖ taggedRel))
      (qdescOut _ fun _ => (qselsNeedsRel _ _ _)) (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))
        (qnoneDom qnoneNull)) (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull))))
/-- ✱82·27 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Q = Λ̇
    and λ = Λ, if no φ! gives κ, then the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some
    φ! gives κ. -/
theorem not_qthm_star82_27_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (κ : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls Λ̇ₖ))
      (qdescOut _ fun _ => (qselsNeedsCls _ _ _)) (qcomp (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))
        (qnoneDom (qnoneOff _))) (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ (qnoneOff _)))))
/-- ✱82·271 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'Q''λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_271_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => μ =ₖ symProdR (Q ↾ₖ lam) ʻʻₖ ν))
            := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedRel)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneCdom qnoneNull)))
/-- ✱82·271 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = Λ̇,
    if no φ! gives λ, then the hypothesis holds, and the consequent, which is about (P | Q)_Δ'λ, asserts that some φ!
    gives λ. -/
theorem not_qthm_star82_271_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => μ =ₖ symProdR (Q ↾ₖ lam) ʻʻₖ ν))
            := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _))) (qnoneCdom (qnoneOff _))))
/-- ✱82·272 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'Q''λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_272_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q̆ₖ) fun μ => lam ∈ₖ μ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => μ =ₖ symProdR Q ʻʻₖ ν))
            := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedRel)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneEps _)))
/-- ✱82·28 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q = R
    = Λ̇ and κ = λ = Λ the hypothesis and the left member of the equivalence hold; the right, which is about P_Δ'κ,
    asserts that some φ! gives P. -/
theorem not_qthm_star82_28_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
          (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ) (symEx fun M => QF.and
            (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedR (qthm_withRed (h Λₖ Λ̇ₖ Λₖ taggedRel Λ̇ₖ))
      (qcomp (qcomp (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull)) (qnoneCdom qnoneNull))
        (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull)))
          (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull) (qexGives fun _ =>
            (qsyl (QL.t3_26 _ _) (qselsNeedsRel _ _ _))))
/-- ✱82·28 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = R =
    Λ̇ and κ = Λ, if no φ! gives λ, then the hypothesis and the right member of the equivalence hold; the left, which is
    about (P | Q)_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star82_28_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
          (iff (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ) (symEx fun M => QF.and
            (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ) (R =ₖ M ❘ₖ Q)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λₖ Λ̇ₖ taggedCls Λ̇ₖ Λ̇ₖ))
      (qcomp (qcomp (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull)) (qnoneCdom (qnoneOff _)))
        (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ (qnoneOff _))))
          (qnoneFactor _ qgivenRNull qgivenNull qnoneNull) (qselsNeedsCls _ _ _))
/-- ✱82·29 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_29_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λₖ Λ̇ₖ Λₖ taggedRel))
      (qdescOut _ fun _ => (qselsNeedsRel _ _ _)) (qcomp (qcomp (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull))
        (qnoneCdom qnoneNull)) (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull))))
/-- ✱82·29 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = Λ̇
    and κ = Λ, if no φ! gives λ, then the hypothesis holds, and the consequent, which is about (P | Q)_Δ'λ, asserts that
    some φ! gives λ. -/
theorem not_qthm_star82_29_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λₖ Λ̇ₖ taggedCls Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qcomp (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull)) (qnoneCdom (qnoneOff _)))
        (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ (qnoneOff _)))))
/-- ✱82·291 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_291_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => μ =ₖ symProdR Q ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λₖ Λ̇ₖ taggedRel)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull)) (qnoneEps _)))
/-- ✱82·32 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'Q''λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_32_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedRel)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneCdom qnoneNull)))
/-- ✱82·32 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = Λ̇,
    if no φ! gives λ, then the hypothesis holds, and the consequent, which is about (P | Q)_Δ'λ, asserts that some φ!
    gives λ. -/
theorem not_qthm_star82_32_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _))) (qnoneCdom (qnoneOff _))))
/-- ✱82·33 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_33_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc (P𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λₖ Λ̇ₖ taggedRel)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull)) (qnoneEps _)))
/-- ✱82·4 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at T = Λ̇
    and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_4_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ))
          (symDesc (P𝚫ₖ ʻₖ lam) fun ν => symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symProdL T ʻʻₖ ν ⊂ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel Λₖ)) (qselsNeedsRel _ _ _)
      (qcomp (qoneL (qoneEmpty qgivenRNull qnoneRNull)) (qnoneCdom (qnoneImg _ qnoneNull))))
/-- ✱82·4 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = T = Λ̇, if
    no φ! gives λ, then the hypothesis holds, and the consequent, which is about P_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star82_4_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ))
          (symDesc (P𝚫ₖ ʻₖ lam) fun ν => symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symProdL T ʻʻₖ ν ⊂ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qcomp (qoneL (qoneEmpty qgivenRNull qnoneRNull)) (qnoneCdom (qnoneImg _ (qnoneOff _)))))
/-- ✱82·41 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at T = M
    = Λ̇ and λ = Λ the hypothesis of the first factor holds, and the consequent, which is about P_Δ'λ, asserts that some
    φ! gives P. -/
theorem not_qthm_star82_41_without_given (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (M : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (imp (QF.and (T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => M ∈ₖ μ))
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T̆ₖ ❘ₖ M ∈ₖ μ)) (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
            (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => M ∈ₖ μ)) (M =ₖ T ❘ₖ T̆ₖ ❘ₖ M))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel Λₖ Λ̇ₖ)) (QL.t3_26 _ _))
      (qselsNeedsRel _ _ _) (qcomp (qoneR (qoneEmpty qgivenRNull qnoneRNull))
        (qnoneSel (qgivenRProd _ _) qgivenNull qnoneNull)))
/-- ✱82·411 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at T =
    Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_411_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ lam)
          fun ν => μ ⊂ₖ symProdL T ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel Λₖ)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qoneEmpty qgivenRNull qnoneRNull))
/-- ✱82·411 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = T = Λ̇
    the hypothesis holds, and the consequent, which is about (T | P)_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star82_411_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ lam)
          fun ν => μ ⊂ₖ symProdL T ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qoneEmpty qgivenRNull qnoneRNull))
/-- ✱82·42 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at T =
    Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_42_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ))
          (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ lam) fun ν => μ =ₖ symProdL T ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel Λₖ)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qoneEmpty qgivenRNull qnoneRNull) (qnoneCdom (qnoneImg _ qnoneNull))))
/-- ✱82·42 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = T = Λ̇,
    if no φ! gives λ, then the hypothesis holds, and the consequent, which is about (T | P)_Δ'λ, asserts that some φ!
    gives λ. -/
theorem not_qthm_star82_42_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ))
          (symDesc ((T ❘ₖ P)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ lam) fun ν => μ =ₖ symProdL T ʻʻₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qcomp (qoneEmpty qgivenRNull qnoneRNull) (qnoneCdom (qnoneImg _ (qnoneOff _)))))
/-- ✱82·43 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q = T
    = Λ̇ and κ = λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_43_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
            (symDesc ((T ❘ₖ (P ↾ₖ lam) ❘ₖ Q̆ₖ)𝚫ₖ ʻₖ κ) fun μ => symDesc (P𝚫ₖ ʻₖ lam) fun ν => μ =ₖ (T ‖ₖ Q̆ₖ) ʻʻₖ ν))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λₖ taggedRel Λₖ))
      (qdescOut _ fun _ => (qselsNeedsRel _ _ _)) (qcomp (qcomp (qcomp (qcomp (qoneEmpty qgivenRNull qnoneRNull)
        (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))) (qnoneCdom (qnoneImg _ qnoneNull)))
          (qnoneCdom qnoneNull)) (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull))))
/-- ✱82·43 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = T =
    Λ̇ and κ = Λ, if no φ! gives λ, then the hypothesis holds, and the consequent, which is about P_Δ'λ, asserts that
    some φ! gives λ. -/
theorem not_qthm_star82_43_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (T : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl))
        (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ T) fun γ => P ʻʻₖ lam ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
            (symDesc ((T ❘ₖ (P ↾ₖ lam) ❘ₖ Q̆ₖ)𝚫ₖ ʻₖ κ) fun μ => symDesc (P𝚫ₖ ʻₖ lam) fun ν => μ =ₖ (T ‖ₖ Q̆ₖ) ʻʻₖ ν))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls Λ̇ₖ Λₖ))
      (qdescOut _ fun _ => (qselsNeedsCls _ _ _)) (qcomp (qcomp (qcomp (qcomp (qoneEmpty qgivenRNull qnoneRNull)
        (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _)))) (qnoneCdom (qnoneImg _ (qnoneOff _))))
          (qnoneCdom (qnoneOff _))) (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ (qnoneOff _)))))
/-- ✱82·45 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'Q''λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_45_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedRel)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)) (qnoneCdom qnoneNull)))
/-- ✱82·45 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = Λ̇,
    if no φ! gives λ, then the hypothesis holds, and the consequent, which is about (P | Q)_Δ'λ, asserts that some φ!
    gives λ. -/
theorem not_qthm_star82_45_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam)) fun ν => symHolds μ 𝐬𝐦ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λ̇ₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _))) (qnoneCdom (qnoneOff _))))
/-- ✱82·5 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q = Λ̇
    and λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'Q''λ, asserts that some φ! gives P. -/
theorem not_qthm_star82_5_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (P ↾ₖ (Q ʻʻₖ lam) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam))
            fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λ̇ₖ Λₖ)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qcomp (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneImg _ qnoneNull))))
        (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))) (qnoneCdom qnoneNull)))
/-- ✱82·5 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = Λ̇, if
    no φ! gives λ, then the hypothesis holds, and the consequent, which is about (P | Q)_Δ'λ, asserts that some φ! gives
    λ. -/
theorem not_qthm_star82_5_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (P ↾ₖ (Q ʻʻₖ lam) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc (P𝚫ₖ ʻₖ (Q ʻʻₖ lam))
            fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qcomp (qcomp (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneImg _ (qnoneOff _)))))
        (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ (qnoneOff _)))) (qnoneCdom (qnoneOff _))))
/-- ✱82·51 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = λ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_51_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc
            (P𝚫ₖ ʻₖ κ) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ Λ̇ₖ Λₖ))
      (qdescOut _ fun _ => (qselsNeedsRel _ _ _)) (qcomp (qcomp (qcomp (qoneR
        (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))) (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull)))
          (qnoneCdom qnoneNull)) (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ qnoneNull))))
/-- ✱82·51 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Q = Λ̇
    and κ = Λ, if no φ! gives λ, then the hypothesis holds, and the consequent, which is about (P | Q)_Δ'λ, asserts that
    some φ! gives λ. -/
theorem not_qthm_star82_51_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ lam) fun μ => symDesc
            (P𝚫ₖ ʻₖ κ) fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qcomp (qcomp (qcomp (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)))
        (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull))) (qnoneCdom (qnoneOff _)))
          (qnoneEq qgivenNull (qsymGivenImg _ _) qnoneNull (qnoneImg _ (qnoneOff _)))))
/-- ✱82·52 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_52_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ)) (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc (P𝚫ₖ ʻₖ κ)
            fun ν => symHolds μ 𝐬𝐦ₖ (𝐃ₖ ʻʻₖ ν))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ Λ̇ₖ)) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))
      (qcomp (qcomp (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)))
        (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull))) (qnoneEps _)))
/-- ✱82·53 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q = R
    = Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star82_53_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl))
        (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ)) (P⃗ₖ ʻʻₖ κ =ₖ R⃗ₖ ʻʻₖ κ))
            (QF.and (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ))
              fun ν => symHolds μ 𝐬𝐦ₖ ν) (QF.and (QF.and (QF.and (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc
                  ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)
                    (symDesc ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ => QF.and
                      (symAll fun α => imp (α ∈ₖ P⃗ₖ ʻʻₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ)))
                        (symDesc (P𝚫ₖ ʻₖ κ) fun ν => (fun μ => QF.and (symAll fun α => imp (α ∈ₖ P⃗ₖ ʻʻₖ κ)
                          (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ)) =ₖ 𝐃ₖ ʻʻₖ ν))
                            (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (R𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν))))
                              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ Λ̇ₖ Λ̇ₖ))
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qselsNeedsRel _ _ _))))
        (qcomp (qcomp (qcomp (qcomp (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)))
          (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))))
            (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull))) (qnoneEps _))
              (qnoneEq (qsymGivenImg _ _) (qsymGivenImg _ _) (qnoneImg _ qnoneNull) (qnoneImg _ qnoneNull))))
/-- ✱82·53 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at P = Q
    = Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about R_Δ'κ, asserts that some φ! gives R. -/
theorem not_qthm_star82_53_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl))
        (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (QF.and (QF.and (QF.and (P ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (κ ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => κ ∈ₖ μ)) (P⃗ₖ ʻʻₖ κ =ₖ R⃗ₖ ʻʻₖ κ))
            (QF.and (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ))
              fun ν => symHolds μ 𝐬𝐦ₖ ν) (QF.and (QF.and (QF.and (symDesc ((P ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun μ => symDesc
                  ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν)
                    (symDesc ((R ❘ₖ Q)𝚫ₖ ʻₖ (Q̆ₖ ʻʻₖ κ)) fun ν => 𝐃ₖ ʻʻₖ ν =ₖ fun μ => QF.and
                      (symAll fun α => imp (α ∈ₖ P⃗ₖ ʻʻₖ κ) (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ)))
                        (symDesc (P𝚫ₖ ʻₖ κ) fun ν => (fun μ => QF.and (symAll fun α => imp (α ∈ₖ P⃗ₖ ʻʻₖ κ)
                          (μ ∩ₖ α ∈ₖ 𝟏ₖ)) (μ ⊂ₖ P ʻʻₖ κ)) =ₖ 𝐃ₖ ʻʻₖ ν))
                            (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (R𝚫ₖ ʻₖ κ) fun ν => 𝐃ₖ ʻʻₖ μ =ₖ 𝐃ₖ ʻʻₖ ν))))
                              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedRel Λ̇ₖ))
      (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => (qselsNeedsRel _ _ _))))
        (qcomp (qcomp (qcomp (qcomp (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull)))
          (qoneR (qoneEmpty (qgivenLimCdom _ _) (qnoneLim _ qnoneNull))))
            (qoneEmpty (qgivenLimDom _ _) (qnoneLimL _ qnoneNull))) (qnoneEps _))
              (qnoneEq (qsymGivenImg _ _) (qsymGivenImg _ _) (qnoneImg _ qnoneNull) (qnoneImg _ qnoneNull))))
end CounterModels
end PM

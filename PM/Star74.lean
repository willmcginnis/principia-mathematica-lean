import PM.Star73
import PM.KindLimits
import PM.KindCorrelates
/-!
  ✱74: one-many and many-one relations with limited fields (1910 print, pp. 490–499; summary pp. 490–491, numbered items
  pp. 491–499). The print has 86 numbered items, ✱74·1 to ✱74·843. All are propositions, and all are proved here. PM's S
  is `T` in Lean, where S names the system, and λ is `lam`. The T of ✱74·6 and ✱74·61 is `T`.

  What the number is for, in PM's words: "to collect together various propositions in which we have such hypotheses as
  R ↾ λ ∈ 1 → Cls, κ ↿ R ∈ 1 → Cls, etc. or in which such hypotheses are shown to be deducible from others" (p. 490).
  PM says that it repeats earlier propositions "for the sake of completeness" (p. 490). ✱74·11 to ✱74·15 are among them:
  they are ✱71·571 and ·59 and ✱72·45, ·451, ·55, ·551 and ·57, two of them with the class named that the earlier one
  writes out.

  Types. R, Q, P and S relate things of any kind to things of any kind (`Arg`, PM/Star38.lean), as in ✱71 to ✱73.
  - ✱74·632 has C'P, so its P and Q relate things of one kind.
  - The λ of ✱74·63 to ✱74·632 and of ✱74·72 to ✱74·775 is a class of relations, and the κ of ✱74·81 and ✱74·811 and
    of ✱74·84 to ✱74·843 a class of classes. The κ and λ of ✱74·6 and ✱74·61 are classes of classes, of the types of
    D'T and ᗡ'T. In the other propositions κ and λ are classes of things of any kind.

  ✱74·511 is corrected here. The print has P̆ ↾ β twice, where β ↿ P̆ is what is wanted: the hypothesis
  P⃖'x ⊂ β makes β a class of things of the type of the domain of P̆, and P̆ ↾ β would make it one of things of the type
  of x, the converse domain. The second edition (1925, p. 472) has β ↿ P̆.

  ✱74·761 begins with "Hp ✱74·76", PM's abbreviation for the hypothesis of ✱74·76, which is Q ∈ Cls → 1 . R ∈ 1 → Cls .
  Q | P | R = Q | P' | R. Its last factor is also the first member of the equivalence that ✱74·761 asserts, and
  the Dem. of ✱74·77 uses ✱74·761 without it. In Lean the hypothesis has the first two factors alone. That is the
  stronger proposition, and the one with the whole hypothesis follows from it (`check_star74_761_whole_hp`).

  Conditions that PM does not print. 30 of the 86 have a premise, on 35 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - R in ✱74·11 and ·12; Q in ·15, ·151, ·31, ·311, ·43 and ·44; P in ·4;
  - κ in ✱74·16 and ·17; λ in ·161 and ·171;
  - α and β in ✱74·26; Q and β in ·27; Q and α in ·271; κ and λ in ·6 and ·61;
  - λ, a class of relations, in ✱74·72, ·721, ·73, ·731, ·74, ·741, ·75, ·751, ·77, ·771, ·773 and ·775.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter. Without the
  premise on a letter none of the 30 is a theorem for every Lean function in the place of that letter: see the
  counter-models at the end, one for each of the 35 letters. Where a proposition has two such letters, the counter-model
  for one keeps the premise on the other. For relations between terms and classes of terms each of the premises is a
  theorem; two such cases are in `check_star74_terms`. The κ and λ of ✱74·6 and ·61 are classes of classes, and the λ of
  ✱74·72 to ·775 is a class of relations, at every type. The other 56 ask nothing of their letters.

  Scope, as in PM/Star51.lean: each printed R'y, P⃗'y, D'R, ᗡ'R, C'R, Cl'D'R and D'R_∈ has the smallest printed
  proposition around it as its scope, and the description written first has the larger scope. In S̆'S'y and Cl'ᗡ'T the
  inner description has the scope of ✱30·02. So the two D'Q of ✱74·7 are two descriptions. s'κ and ṡ'λ are the class
  and the relation that ✱40·02 and ✱41·02 define. A chain of ≡ or of = is the product of its links.

  Brackets. P | Q ↾ λ is (P | Q) ↾ λ, by ✱35·25, in ✱74·42, ·43 and ·44, and so is ∈ | D ↾ λ in ✱74·63 and ·631. PM
  prints the brackets of P | (Q ↾ λ) in ✱74·4. P | κ ↿ Q in ✱74·41 is P | (κ ↿ Q), the one way in which it can be read.
  `|Q''λ` is `(|Q)''λ`, and `R↾''κ` is `(R↾)''κ`.

  The print. The statements, hints and Dem.s were read from the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. Beside ✱74·511 these slips were found, one in a hint and
  the others in the Dem.s:
  - ✱74·71 (p. 496): the hint cites ✱34·28, R = R' . ⊃ . P | R = P | R', where ✱34·27, R = R' . ⊃ . R | P = R' | P, is
    what is wanted;
  - ✱74·774, line (1) (p. 497): "R̆ ∈ Cls → 1", from ✱71·166. It is true (`check_star74_774_line_1`), but ✱74·71 with R̆
    for Q, by which line (3) follows, has R̆ ∈ 1 → Cls in its hypothesis. That is had from R ∈ Cls → 1 by ✱71·211;
  - ✱74·8, first line (p. 498): "⊢ :" where "⊢ :." is wanted, since ": ≡ :" stands within;
  - ✱74·8, second line (p. 498): the reference to ✱10·41, which is about (x) . φx . ∨ . (x) . ψx. The step is ✱4·77 and
    ✱10·22;
  - ✱74·82, the step to z ∈ R̆''(β − γ) in line (1) (p. 498): ✱10·28 for ✱10·23, since x is not in the consequent;
  - ✱74·82, line (4) (p. 498): "ᗡ'(β − γ) ↿ R" for "ᗡ'{(β − γ) ↿ R}";
  - ✱74·84, the line after (3) (p. 499): "↿R''κ ∈ 1 → Cls" for "↿R''κ ⊂ 1 → Cls";
  - ✱74·84, line (4) (p. 499): the reference to ✱37·1, which is about R''β, for ✱35·1, which is about α ↿ R;
  - ✱74·84, line (4) (p. 499): "s'κ ↿ R" without the brackets that it has elsewhere.
  The second edition (1925, pp. 473 and 475–477, read on one scan) corrects ⊂ in ✱74·84, and has the others as they are
  here.

  The first line of (3) in the Dem. of ✱74·84 has β and γ alone among its subscripts, so that it is about one x and one
  z. The equivalence that it asserts does not hold from right to left (`check_star74_84_line_3`); the Dem. uses it from
  left to right, where it holds, and goes through. No other line of the 26 Dem.s was found, in reading them, to lack a
  hypothesis.

  In the statements the transcription has P‘ for P' in ✱74·7, a second ✱ in the hint of ✱74·251, and has lost the curly
  brackets of ✱74·775.

  The ledger `data/star74_ledger.json` has a row for each proof of a numbered proposition, which
  compares its citations with those of PM's Dem. or hint where PM gives one. The row and the
  docstring describe some differences of steps. Names: `q74_1` is ✱74·1, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m n : Arg}

/-! ## ✱74·1 to ✱74·171 -/
section Limited
variable (R : Sym V (.rel k l))
/-- ✱74·1 `⊢ :: R ↾ β ∈ 1 → Cls . ⊃ :. R ↾ β ∈ 1 → 1 . ≡ : y, z ∈ β . R'y = R'z . ⊃_{y,z} . y = z`. From ✱71·54 for R
    ↾ β, with ✱35·7 for both terms (`qlimSame`), where PM has ✱71·55 for R ↾ β and ✱35·31·7. -/
theorem q74_1 [Reducibility S] (β : Sym V (.cls l)) : QThm S (imp (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (iff (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β))
      (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v)) (y =ₖ z)))) :=
  qimpIffTransR (q71_54 (R ↾ₖ β))
    (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp (qlimSame R β _ _) (QL.t4_84 _ _ _))
/-- ✱74·11 `⊢ :. R ↾ β ∈ 1 → Cls . β ⊂ ᗡ'R . ≡ : E!!R''β` [✱71·571 . (✱37·05)] The hint. R has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star74_11_without_given`). -/
theorem q74_11 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)) :
    QThm S (iff (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (E‼ₖ R ʻʻ β)) :=
  qiffSymm (q71_571 hR β)
/-- ✱74·12 `⊢ :: R ↾ β ∈ 1 → 1 . β ⊂ ᗡ'R . ≡ :. y, z ∈ β . ⊃_{y,z} : R'y = R'z . ≡ . y = z` [✱71·59] The hint. R has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star74_12_without_given`). -/
theorem q74_12 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (β : Sym V (.cls l)) :
    QThm S (iff (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
        (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))) := qiffSymm (q71_59 hR β)
/-- ✱74·13 `⊢ : R ∈ 1 → Cls . ⊃ . (R̆)_∈ ↾ Cl'D'R ∈ 1 → 1` [✱72·45] The hint. -/
theorem q74_13 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ R)) fun μ => symEps R̆ₖ ↾ₖ μ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := q72_45 R
/-- ✱74·131 `⊢ : R ∈ Cls → 1 . ⊃ . R_∈ ↾ Cl'ᗡ'R ∈ 1 → 1` [✱72·451] The hint. -/
theorem q74_131 [Reducibility S] : QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ R)) fun μ => symEps R ↾ₖ μ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := q72_451 R
/-- ✱74·14 `⊢ : R ∈ 1 → Cls . β = R̆''α . ⊃ . α ↿ R = R ↾ β = α ↿ R ↾ β` [✱72·55] The hint, with β put for R̆''α
    (`qchainPut`). -/
theorem q74_14 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (β =ₖ R̆ₖ ʻʻₖ α))
      (QF.and (α ↿ₖ R =ₖ R ↾ₖ β) (R ↾ₖ β =ₖ symLimBoth α R β))) :=
  qchainPut R α (qturnUnder (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (q72_55 R α))
/-- ✱74·141 `⊢ : R ∈ Cls → 1 . α = R''β . ⊃ . α ↿ R = R ↾ β = α ↿ R ↾ β` [✱72·551] The hint, with α put for R''β. The
    first link of ✱72·551 is turned, since the chain here begins with α ↿ R. -/
theorem q74_141 [Reducibility S] (α : Sym V (.cls k)) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (α =ₖ R ʻʻₖ β))
      (QF.and (α ↿ₖ R =ₖ R ↾ₖ β) (R ↾ₖ β =ₖ symLimBoth α R β))) :=
  have c := qsyl (QL.t3_26 _ (α =ₖ R ʻʻₖ β)) (q72_551 R β)
  have e := qturnUnder (QL.t3_27 (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (α =ₖ R ʻʻₖ β))
  have l := qeqTransUnder (qsyl c (QL.t3_26 _ _)) (qsyl e (Double.symLimDom.2.1 _ _ R))
  qcomp (qturnUnder l) (qeqTransUnder (qsyl c (QL.t3_26 _ _)) (qeqTransUnder (qsyl c (QL.t3_27 _ _))
    (qsyl e (qLimBothPutL R β _ _))))
end Limited
section Return
variable (Q : Sym V (.rel k l))
/-- ✱74·15 `⊢ : Q ↾ λ ∈ 1 → Cls . λ = Q̆''κ . ⊃ . κ ∩ D'Q = Q''λ` [✱72·57] The hint. Q has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star74_15_without_given`). -/
theorem q74_15 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) (κ : Sym V (.cls k))
    (lam : Sym V (.cls l)) : QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ κ))
      (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Q ʻʻₖ lam)) := q72_57 hQ lam κ
/-- ✱74·151 `⊢ : κ ↿ Q ∈ Cls → 1 . κ = Q''λ . ⊃ . λ ∩ ᗡ'Q = Q̆''κ`. ✱72·57 for Q̆, whose domain is ᗡ'Q. Q has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star74_151_without_given`). -/
theorem q74_151 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) (κ : Sym V (.cls k))
    (lam : Sym V (.cls l)) : QThm S (imp (QF.and (κ ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam))
      (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ∩ₖ γ =ₖ Q̆ₖ ʻʻₖ κ)) :=
  let H := QF.and (κ ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam)
  have eL := fun C => (qmapInterR (S := S) lam).ext (Kind.ext_eqL (Arg.isKind _) C)
  -- the hypothesis of ✱72·57 for Q̆: Q̆ ↾ κ ∈ 1 → Cls and κ = Q̆̆''λ
  have a : QThm S (imp H (Q̆ₖ ↾ₖ κ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qmpIff (qsyl (QL.t3_26 _ _) (qconvMany (κ ↿ₖ Q)))
    (qput (QThm.mp (qsym35_51 κ Q) (qextMem _ _ _)))
  have b : QThm S (imp H (κ =ₖ Q̆ₖ̆ₖ ʻʻₖ lam)) := qeqTransUnder (QL.t3_27 _ _) (qput (qsymEqSymm (qimgConvTwice Q lam)))
  have c := qsyl (qsyl (qcomp a b) (q72_57 (qkfunConv.1 Q) κ lam)) (qiffMp ((qrelDom.is (qkfunConv.1 Q)).at (eL _)))
  qcdomPut (qput hQ) (eL _) (qsyl c (qiffMp (QThm.mp (qsym33_2 Q) (eL _ _ _))))
/-- ✱74·16 `⊢ : Q ↾ λ ∈ 1 → Cls . κ ⊂ D'Q . λ = Q̆''κ . ⊃ . κ = Q''λ` [✱74·15 . ✱22·621] The hint. ✱74·15, which is
    ✱72·57 over again, is had for the class that D'Q is and for any Q (`qreturnDom`), since ✱74·15 has a premise on Q.
    κ has the premise that some φ! gives it, which PM does not print (`not_qthm_star74_16_without_given`). -/
theorem q74_16 [Reducibility S] {κ : Sym V (.cls k)} (hκ : QThm S (symGiven κ)) (lam : Sym V (.cls l)) :
    QThm S (imp (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
      (κ =ₖ Q ʻʻₖ lam)) :=
  have s := qsyl (QL.t3_26 _ (lam =ₖ Q̆ₖ ʻʻₖ κ)) (qsyl (QL.t3_27 (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) _)
    (qrelDom.imp Q (qextSubR κ)))
  qeqTransUnder (qturnUnder (qmpIff s (qsym22_621 _ (qput hκ))))
    (qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (qreturnDom Q κ lam))
/-- ✱74·161 `⊢ : κ ↿ Q ∈ Cls → 1 . λ ⊂ ᗡ'Q . κ = Q''λ . ⊃ . λ = Q̆''κ`. The lines of ✱74·16, with ✱74·151 for the
    class that ᗡ'Q is and for any Q (`qreturnCdom`). λ, `lam` in Lean, has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star74_161_without_given`). -/
theorem q74_161 [Reducibility S] (κ : Sym V (.cls k)) {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (QF.and (κ ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
      (lam =ₖ Q̆ₖ ʻʻₖ κ)) :=
  have s := qsyl (QL.t3_26 _ (κ =ₖ Q ʻʻₖ lam)) (qsyl (QL.t3_27 (κ ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) _) (qsubCdom Q lam))
  qeqTransUnder (qturnUnder (qmpIff s (qsym22_621 _ (qput hlam))))
    (qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (qreturnCdom Q κ lam))
/-- ✱74·17 `⊢ : Q ↾ Q̆''κ ∈ 1 → Cls . κ ⊂ D'Q . ⊃ . κ = Q''Q̆''κ` [✱74·16] The hint, with Q̆''κ for λ. κ has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star74_17_without_given`). -/
theorem q74_17 [Reducibility S] {κ : Sym V (.cls k)} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (Q ↾ₖ (Q̆ₖ ʻʻₖ κ) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ))
      (κ =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ κ)) :=
  qsyl (qcomp (QL.t2_08 _) (qput ((Arg.isKind _).reflX (qsymGivenImg Q̆ₖ κ)))) (q74_16 Q hκ (Q̆ₖ ʻʻₖ κ))
/-- ✱74·171 `⊢ : (Q''λ) ↿ Q ∈ Cls → 1 . λ ⊂ ᗡ'Q . ⊃ . λ = Q̆''Q''λ`. ✱74·161 with Q''λ for κ. λ, `lam` in Lean, has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star74_171_without_given`). -/
theorem q74_171 [Reducibility S] {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and ((Q ʻʻₖ lam) ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
      (lam =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ lam)) :=
  qsyl (qcomp (QL.t2_08 _) (qput ((Arg.isKind _).reflX (qsymGivenImg Q lam)))) (q74_161 Q (Q ʻʻₖ lam) hlam)
end Return

/-! ## ✱74·2 to ✱74·271 -/
section Sides
variable (Q : Sym V (.rel k l)) (α : Sym V (.cls k)) (β : Sym V (.cls l))
/-- ✱74·2 `⊢ : Q̆''α ⊂ β . ⊃ . α ↿ Q = α ↿ Q ↾ β`. At each x and y, by ✱37·171 and ✱4·71 (`qbothOfDom`), where PM has
    ✱37·4 and ✱35·454. -/
theorem q74_2 [Reducibility S] : QThm S (imp (Q̆ₖ ʻʻₖ α ⊂ₖ β) (α ↿ₖ Q =ₖ symLimBoth α Q β)) :=
  qbothOfDom Q α β (QL.t2_08 _)
/-- ✱74·201 `⊢ : Q''β ⊂ α . ⊃ . Q ↾ β = α ↿ Q ↾ β` [Similar proof] The proof is like that of ✱74·2 here, by ✱37·1
    (`qbothOfCdom`), and not like PM's lines there. -/
theorem q74_201 [Reducibility S] : QThm S (imp (Q ʻʻₖ β ⊂ₖ α) (Q ↾ₖ β =ₖ symLimBoth α Q β)) :=
  qbothOfCdom Q α β (QL.t2_08 _)
/-- ✱74·21 `⊢ . α ↿ Q = α ↿ Q ↾ Q̆''α` [✱74·2] The hint, with Q̆''α for β. -/
theorem q74_21 [Reducibility S] : QThm S (α ↿ₖ Q =ₖ symLimBoth α Q (Q̆ₖ ʻʻₖ α)) :=
  QThm.mp (qsym22_42 _) (q74_2 Q α (Q̆ₖ ʻʻₖ α))
/-- ✱74·211 `⊢ . Q ↾ β = (Q''β) ↿ Q ↾ β` [✱74·201] The hint, with Q''β for α. -/
theorem q74_211 [Reducibility S] : QThm S (Q ↾ₖ β =ₖ symLimBoth (Q ʻʻₖ β) Q β) :=
  QThm.mp (qsym22_42 _) (q74_201 Q (Q ʻʻₖ β) β)
/-- ✱74·22 `⊢ : D'Q ⊂ α . ⊃ . Q = α ↿ Q` [✱35·451] The lines of ✱35·451 under the hypothesis, which alone says that
    some φ! gives Q. -/
theorem q74_22 [Reducibility S] : QThm S (imp (symDesc (𝐃ₖ ʻₖ Q) fun γ => γ ⊂ₖ α) (Q =ₖ α ↿ₖ Q)) :=
  qrelEqUnder (qdomGiven Q _) (qput (qgivenLimDom α Q)) fun φ θ =>
    qimpIffTransR (qsyl (qrelDom.imp Q (qextSubL α)) (qsymDomIn Q α φ θ))
      (qiffSymm (qiffTrans (qsym35_1 α Q _ _) (QL.t4_3 _ _)))
/-- ✱74·221 `⊢ : ᗡ'Q ⊂ β . ⊃ . Q = Q ↾ β` [✱35·452] The hint, with the premise of ✱35·452 under the hypothesis
    (`qlimAll`). -/
theorem q74_221 [Reducibility S] : QThm S (imp (symDesc (ᗡₖ ʻₖ Q) fun γ => γ ⊂ₖ β) (Q =ₖ Q ↾ₖ β)) :=
  qturnUnder (qlimAll (qcdomGiven Q _) (qrelCdom.imp Q (qextSubL β)))
/-- ✱74·23 `⊢ : α = Q''Q̆''α . ⊃ . α ↿ Q = Q ↾ Q̆''α = α ↿ Q ↾ Q̆''α` [✱74·21·211] The hint, α being put for Q''Q̆''α.
    -/
theorem q74_23 [Reducibility S] : QThm S (imp (α =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ α)
    (QF.and (α ↿ₖ Q =ₖ Q ↾ₖ (Q̆ₖ ʻʻₖ α)) (Q ↾ₖ (Q̆ₖ ʻʻₖ α) =ₖ symLimBoth α Q (Q̆ₖ ʻʻₖ α)))) :=
  have two := qeqTransUnder (qput (q74_211 Q (Q̆ₖ ʻʻₖ α)))
    (qsyl (qturnUnder (QL.t2_08 (α =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ α))) (qLimBothPutL Q (Q̆ₖ ʻʻₖ α) _ _))
  qcomp (qeqTransUnder (qput (q74_21 Q α)) (qturnUnder two)) two
/-- ✱74·231 `⊢ : β = Q̆''Q''β . ⊃ . Q ↾ β = (Q''β) ↿ Q = (Q''β) ↿ Q ↾ β` [✱74·21·211] The hint, β being put for
    Q̆''Q''β. -/
theorem q74_231 [Reducibility S] : QThm S (imp (β =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ β)
    (QF.and (Q ↾ₖ β =ₖ (Q ʻʻₖ β) ↿ₖ Q) ((Q ʻʻₖ β) ↿ₖ Q =ₖ symLimBoth (Q ʻʻₖ β) Q β))) :=
  have two := qeqTransUnder (qput (q74_21 Q (Q ʻʻₖ β)))
    (qsyl (qturnUnder (QL.t2_08 (β =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ β))) (qLimBothPut Q (Q ʻʻₖ β) _ _))
  qcomp (qeqTransUnder (qput (q74_211 Q β)) (qturnUnder two)) two
/-- ✱74·24 `⊢ : α = Q''β . β = Q̆''α . ⊃ . α ↿ Q = Q ↾ β = α ↿ Q ↾ β` [✱74·23] The hint: the hypothesis gives α =
    Q''Q̆''α, and β is put for Q̆''α (`qchainPut`). -/
theorem q74_24 [Reducibility S] : QThm S (imp (QF.and (α =ₖ Q ʻʻₖ β) (β =ₖ Q̆ₖ ʻʻₖ α))
    (QF.and (α ↿ₖ Q =ₖ Q ↾ₖ β) (Q ↾ₖ β =ₖ symLimBoth α Q β))) :=
  qchainPut Q α (qturnUnder (QL.t3_27 _ _))
    (qsyl (qeqTransUnder (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qmapImg Q _ _))) (q74_23 Q α))
/-- `α ↿ Q = Q ↾ β = α ↿ Q ↾ β` under H, if H implies Q̆''α ⊂ β and Q''β ⊂ α, for any Q, α and β: ✱74·2 and
    ✱74·201 together. -/
theorem qsameSides [Reducibility S] {H : QF V} (h1 : QThm S (imp H (Q̆ₖ ʻʻₖ α ⊂ₖ β)))
    (h2 : QThm S (imp H (Q ʻʻₖ β ⊂ₖ α))) : QThm S (imp H
      (QF.and (α ↿ₖ Q =ₖ Q ↾ₖ β) (Q ↾ₖ β =ₖ symLimBoth α Q β))) :=
  have two := qsyl h2 (q74_201 Q α β)
  qcomp (qeqTransUnder (qsyl h1 (q74_2 Q α β)) (qturnUnder two)) two
/-- ✱74·25 `⊢ : Q ↾ β ∈ 1 → Cls . α ⊂ D'Q . β = Q̆''α . ⊃ . α ↿ Q = Q ↾ β = α ↿ Q ↾ β` [✱74·16·24] Not by the hint.
    Q̆''α ⊂ β and Q''β ⊂ α give the two links by ✱74·2 and ✱74·201 (`qsameSides`), the second being had from ✱72·57
    (`qreturnDom`). ✱74·16 has a premise on α, and nothing is asked of α here. The factor α ⊂ D'Q is not used. -/
theorem q74_25 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (β =ₖ Q̆ₖ ʻʻₖ α))
    (QF.and (α ↿ₖ Q =ₖ Q ↾ₖ β) (Q ↾ₖ β =ₖ symLimBoth α Q β))) :=
  qsameSides Q α β (qsubOfEq (qturnUnder (QL.t3_27 _ _))) (qmpIff (qput (qsym22_43 α (symDomCls Q)))
    (qsyl (qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (qreturnDom Q α β)) (qextSubL α _ _)))
/-- ✱74·251 `⊢ : α ↿ Q ∈ Cls → 1 . β ⊂ ᗡ'Q . α = Q''β . ⊃ . α ↿ Q = Q ↾ β = α ↿ Q ↾ β` [✱74·161·24] The proof is that
    of ✱74·25, with ✱72·57 for Q̆ (`qreturnCdom`), and not the hint. Nothing is asked of β, and the factor β ⊂ ᗡ'Q is
    not used. -/
theorem q74_251 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (α ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ)) (α =ₖ Q ʻʻₖ β))
    (QF.and (α ↿ₖ Q =ₖ Q ↾ₖ β) (Q ↾ₖ β =ₖ symLimBoth α Q β))) :=
  qsameSides Q α β (qmpIff (qput (qsym22_43 β (symCdomCls Q)))
      (qsyl (qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (qreturnCdom Q α β)) (qextSubL β _ _)))
    (qsubOfEq (qturnUnder (QL.t3_27 _ _)))
/-- ✱74·26 `⊢ : Q ↾ β ∈ 1 → 1 . α ⊂ D'Q . β = Q̆''α . ≡ . α ↿ Q ∈ 1 → 1 . β ⊂ ᗡ'Q . α = Q''β`. PM's lines (1) to (5).
    "Similarly" is ✱74·251, ✱13·12, ✱37·15 and ✱74·161. α and β have the premise that some φ! gives each, which PM
    does not print (`not_qthm_star74_26_without_given_α`, `not_qthm_star74_26_without_given_β`). -/
theorem q74_26 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)) : QThm S (iff
      (QF.and (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (β =ₖ Q̆ₖ ʻʻₖ α))
      (QF.and (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ)) (α =ₖ Q ʻʻₖ β))) :=
  have l := qandMono (qandMono (qoneL (QL.t2_08 (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (QL.t2_08 (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)))
    (QL.t2_08 (β =ₖ Q̆ₖ ʻʻₖ α))
  have r := qandMono (qandMono (qoneR (QL.t2_08 (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (QL.t2_08 (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ)))
    (QL.t2_08 (α =ₖ Q ʻʻₖ β))
  qiffI
    (qcomp (qcomp
      (qmprIff (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
        (qsyl (qsyl (qsyl l (q74_25 Q α β)) (QL.t3_26 _ _)) (qextMem _ _ _)))
      (qimgSubCdom Q (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qdomGiven Q _))) α β (QL.t3_27 _ _)))
      (qsyl l (q74_16 Q hα β)))
    (qcomp (qcomp
      (qmpIff (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
        (qsyl (qsyl (qsyl r (q74_251 Q α β)) (QL.t3_26 _ _)) (qextMem _ _ _)))
      (qimgSubDom Q (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qcdomGiven Q _))) α β (QL.t3_27 _ _)))
      (qsyl r (q74_161 Q α hβ)))
/-- ✱74·27 `⊢ : Q ↾ β ∈ 1 → 1 . β = Q̆''Q''β . ≡ . (Q''β) ↿ Q ∈ 1 → 1 . β ⊂ ᗡ'Q`. PM's Dem. Q and β have the premise
    that some φ! gives each, which PM does not print (`not_qthm_star74_27_without_given_Q`,
    `not_qthm_star74_27_without_given_β`). -/
theorem q74_27 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) {β : Sym V (.cls l)}
    (hβ : QThm S (symGiven β)) : QThm S (iff
      (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (β =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ β))
      (QF.and ((Q ʻʻₖ β) ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ))) :=
  have s := QThm.mp (qsym37_15 Q β) (qiffMpr ((qrelDom.is hQ).at (qextSubR (Q ʻʻₖ β))))
  qiffTrans (qandCongrL _ (QThm.mp s (QL.t4_73 _ _))) (qiffTrans (q74_26 Q (qsymGivenImg Q β) hβ)
    (qiffSymm (QThm.mp ((Arg.isKind _).reflX (qsymGivenImg Q β)) (QL.t4_73 _ _))))
/-- ✱74·271 `⊢ : α ↿ Q ∈ 1 → 1 . α = Q''Q̆''α . ≡ . Q ↾ Q̆''α ∈ 1 → 1 . α ⊂ D'Q` [✱74·26 with Q̆''α for β] The hint,
    with ✱37·16 and ✱20·2 for the two factors that drop out. Q and α have the premise that some φ! gives each, which
    PM does not print (`not_qthm_star74_271_without_given_Q`, `not_qthm_star74_271_without_given_α`). -/
theorem q74_271 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) {α : Sym V (.cls k)}
    (hα : QThm S (symGiven α)) : QThm S (iff
      (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (α =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ α))
      (QF.and (Q ↾ₖ (Q̆ₖ ʻʻₖ α) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ))) :=
  have s := QThm.mp (qsym37_16 Q α) (qiffMpr ((qrelCdom.is hQ).at (qextSubR (Q̆ₖ ʻʻₖ α))))
  qiffTrans (qandCongrL _ (QThm.mp s (QL.t4_73 _ _))) (qiffTrans (qiffSymm (q74_26 Q hα (qsymGivenImg Q̆ₖ α)))
    (qiffSymm (QThm.mp ((Arg.isKind _).reflX (qsymGivenImg Q̆ₖ α)) (QL.t4_73 _ _))))

/-! ## ✱74·3 to ✱74·32 -/
/-- ✱74·3 `⊢ :. Q ↾ β ∈ 1 → Cls : (∃α) . β = Q̆''α : ⊃ . Q̆''Q''β = β`. PM's Dem. ✱74·15, which is ✱72·57 over again,
    is had for the class that D'Q is and for any Q (`qreturnDom`), since ✱74·15 has a premise on Q. Nothing is asked
    of Q. -/
theorem q74_3 [Reducibility S] : QThm S (imp
    (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symEx fun α => β =ₖ Q̆ₖ ʻʻₖ α)) (Q̆ₖ ʻʻₖ Q ʻʻₖ β =ₖ β)) :=
  qexR fun θ =>
    let α := Arg.app (V := V) (.cls k) θ
    qeqTransUnder (qsyl (qturnUnder (qreturnDom Q α β)) (qmapImg Q̆ₖ _ _))
      (qeqTransUnder (qput (qimgDomWithin Q α)) (qturnUnder (QL.t3_27 _ _)))
/-- ✱74·301 `⊢ :. α ↿ Q ∈ Cls → 1 : (∃β) . α = Q''β : ⊃ . Q''Q̆''α = α` [Similar proof] Similar to that of ✱74·3 here
    too, with ✱74·151 for the class that ᗡ'Q is (`qreturnCdom`) and ✱37·26. -/
theorem q74_301 [Reducibility S] : QThm S (imp
    (QF.and (α ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symEx fun β => α =ₖ Q ʻʻₖ β)) (Q ʻʻₖ Q̆ₖ ʻʻₖ α =ₖ α)) :=
  qexR fun θ =>
    let β := Arg.app (V := V) (.cls l) θ
    qeqTransUnder (qsyl (qturnUnder (qreturnCdom Q α β)) (qmapImg Q _ _))
      (qeqTransUnder (qput (qsym37_26 Q β)) (qturnUnder (QL.t3_27 _ _)))
/-- ✱74·31 `⊢ : Q ↾ β ∈ 1 → Cls . β ∈ D'(Q̆)_∈ . ⊃ . β = Q̆''Q''β . β ⊂ ᗡ'Q . Q ↾ β = (Q''β) ↿ Q . (Q''β) ↿ Q ∈ 1 →
    Cls`. PM's lines (1) to (4). ✱37·23 is had for one β (`qinDomEps`). Q has the premise that some φ! gives it, which
    PM does not print (`not_qthm_star74_31_without_given`). -/
theorem q74_31 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) (β : Sym V (.cls l)) :
    QThm S (imp (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q̆ₖ) fun μ => β ∈ₖ μ))
      (QF.and (QF.and (QF.and (β =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ β) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ))
        (Q ↾ₖ β =ₖ (Q ʻʻₖ β) ↿ₖ Q)) ((Q ʻʻₖ β) ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) :=
  have a := qturnUnder (qsyl (qandR (qiffMp (qinDomEps Q̆ₖ β))) (q74_3 Q β))
  have c := qsyl (qsyl a (q74_231 Q β)) (QL.t3_26 _ _)
  qcomp (qcomp (qcomp a (qimgSubCdom Q (qput hQ) (Q ʻʻₖ β) β a)) c)
    (qmpIff (QL.t3_26 _ _) (qsyl c (qextMem _ _ _)))
/-- ✱74·311 `⊢ : α ↿ Q ∈ Cls → 1 . α ∈ D'Q_∈ . ⊃ . α = Q''Q̆''α . α ⊂ D'Q . α ↿ Q = Q ↾ Q̆''α . Q ↾ Q̆''α ∈ Cls → 1`
    [Similar proof] Similar to that of ✱74·31 here too, from ✱74·301, ✱37·15 and ✱74·23. Q has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star74_311_without_given`). -/
theorem q74_311 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => α ∈ₖ μ))
      (QF.and (QF.and (QF.and (α =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ α) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ))
        (α ↿ₖ Q =ₖ Q ↾ₖ (Q̆ₖ ʻʻₖ α))) (Q ↾ₖ (Q̆ₖ ʻʻₖ α) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) :=
  have a := qturnUnder (qsyl (qandR (qiffMp (qinDomEps Q α))) (q74_301 Q α))
  have c := qsyl (qsyl a (q74_23 Q α)) (QL.t3_26 _ _)
  qcomp (qcomp (qcomp a (qimgSubDom Q (qput hQ) α (Q̆ₖ ʻʻₖ α) a)) c)
    (qmpIff (QL.t3_26 _ _) (qsyl c (qextMem _ _ _)))
end Sides
/-- ✱74·32 `⊢ : κ ⊂ ᗡ'R . R ↾ κ ∈ Cls → 1 . ⊃ . R⃗ ↾ κ ∈ 1 → 1`. PM's lines, with the class that R⃗'y is. The x with
    xRy is had from κ ⊂ ᗡ'R, and xRz from the identity, where PM has ✱33·41. That R⃗ ∈ 1 → Cls, which ✱71·55 asks, is
    ✱72·12, and PM does not name it. -/
theorem q74_32 [Reducibility S] (R : Sym V (.rel k l)) (κ : Sym V (.cls l)) : QThm S (imp
    (QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => κ ⊂ₖ γ) (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (R⃗ₖ ↾ₖ κ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qmprIff (q10_11_21 fun φ => q10_11_21 fun θ => QThm.mp (
    let y := Arg.app (V := V) l φ
    let z := Arg.app (V := V) l θ
    let H := QF.and (symDesc (ᗡₖ ʻₖ R) fun γ => κ ⊂ₖ γ) (R ↾ₖ κ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    let I := QF.and (y ∈ₖ κ) (z ∈ₖ κ)
    let E := symDesc (R⃗ₖ ʻₖ y) fun u => symDesc (R⃗ₖ ʻₖ z) fun v => u =ₖ v
    have iy := qsyl (QL.t3_27 H (QF.and I E)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    have iz := qsyl (QL.t3_27 H (QF.and I E)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    have e : QThm S (imp (QF.and H (QF.and I E)) (symRefCls R y =ₖ symRefCls R z)) :=
      qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) ((qrelReferents R).at2Under (qrelReferents R)
        (qput ((Arg.isKind _).red_p φ)) (qput ((Arg.isKind _).red_p θ)) (fun δ => Kind.ext_eqL (Arg.isKind _) δ)
        fun γ => Kind.ext_eqR (Arg.isKind _) γ)
    have x := qsyl (qsyl (qcomp iy (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsubCdom R κ))))
      (qsym22_46 κ (symCdomCls R) y)) (qiffMp (qsym33_131 R y))
    qsyl (qcomp (QL.t2_08 _) x) (qexR fun χ =>
      have xz := qmpIff (QL.t3_27 (QF.and H (QF.and I E)) (symHolds (Arg.app k χ) R y)) (qimpIffTransL
        (qiffSymm (qmemReferents R (Arg.app k χ) y)) (qimpIffTransR (qsyl (qsyl (QL.t3_26 _ _) e)
          (qextMemCls (Arg.app k χ) _ _)) (qmemReferents R (Arg.app k χ) z)))
      qimpMpH (qcomp (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) iy)) (qiffMpr (qsym35_101 R κ _ y)))
          (qsyl (qcomp xz (qsyl (QL.t3_26 _ _) iz)) (qiffMpr (qsym35_101 R κ _ z))))
        (qsyl (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qmanyAny (R ↾ₖ κ) _ y z)))) (QL.t3_3 _ _ _))
    (qput (QThm.mp (qrelReferents R).one (q71_55 R⃗ₖ κ)))

/-! ## ✱74·4 to ✱74·44 -/
section Products
variable (P : Sym V (.rel k l)) (Q : Sym V (.rel l m))
/-- ✱74·4 `⊢ : P | (Q ↾ λ) = P | Q . ≡ . Q̆''ᗡ'P ⊂ λ`. PM's Dem.; ✱35·66 is had for things of any kind (`qlimAllIff`).
    P has the premise that some φ! gives it, which PM does not print (`not_qthm_star74_4_without_given`). -/
theorem q74_4 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (lam : Sym V (.cls m)) :
    QThm S (iff (P ❘ₖ (Q ↾ₖ lam) =ₖ P ❘ₖ Q) (symDesc (ᗡₖ ʻₖ P) fun γ => Q̆ₖ ʻʻₖ γ ⊂ₖ lam)) :=
  qiffTrans (QThm.mp (qsym35_23 P Q lam) (Kind.ext_eqL (Arg.isKind _) (P ❘ₖ Q) _ _))
    (qiffTrans (qlimAllIff (qgivenRProd P Q) lam) (qiffTrans (QThm.mp (qsym37_32c P Q) (qextSubL lam _ _))
      (qiffSymm ((qrelCdom.is hP).at ((qmapImg Q̆ₖ).ext (qextSubL lam))))))
/-- ✱74·41 `⊢ : ᗡ'P ∩ D'Q ⊂ κ . ⊃ . P | κ ↿ Q = P | Q`. PM's lines at each x and z, under (∃y), with ✱33·14 for
    ✱33·13·131. Of PM's first line, an equivalence, only the implication that is needed is had. -/
theorem q74_41 [Reducibility S] (κ : Sym V (.cls l)) : QThm S (imp
    (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ∩ₖ δ ⊂ₖ κ) (P ❘ₖ (κ ↿ₖ Q) =ₖ P ❘ₖ Q)) :=
  let H := symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ∩ₖ δ ⊂ₖ κ
  have s := qmpIff (QL.t2_08 H) (qrelCdom.at2Under qrelDom (qsyl (Kind.descE _) (qfnGiven ᗡₖ P))
    (qsyl (qdescE2 _ _ _) (qfnGiven 𝐃ₖ Q)) (fun δ => (qmapInterL δ).ext (qextSubL κ))
    fun γ => (qmapInterR γ).ext (qextSubL κ))
  qsymEqRH (qgivenRProd _ _) (qgivenRProd _ _) fun φ θ => qimpIffTransL (qsym34_1 P (κ ↿ₖ Q) _ _)
    (qimpIffTransR (Kind.qimpEx fun η =>
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) l η
      let z := Arg.app (V := V) m θ
      have b : QThm S (imp (QF.and H (QF.and (symHolds x P y) (symHolds y Q z))) (y ∈ₖ κ)) :=
        qsyl (qcomp (qsyl (QL.t3_27 _ _) (qsyl (qandMono (qsyl (qsym33_14 P φ η) (QL.t3_27 _ _))
          (qsyl (qsym33_14 Q η θ) (QL.t3_26 _ _))) (qiffMpr (qsym22_33 _ _ y)))) (qsyl (QL.t3_26 _ _) s))
          (qsym22_46 _ κ y)
      qimpIffTransL (qandCongrR _ (qsym35_1 κ Q y z)) (qiffUnder (qput (qandR (QL.t3_27 _ _)))
        (QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qcomp b (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
          (QL.t3_3 _ _ _)))) (qiffSymm (qsym34_1 P Q _ _)))
/-- ✱74·42 `⊢ : ᗡ'P ⊂ Q''λ . ⊃ . D'(P | Q ↾ λ) = D'P` [✱37·321·401] The hint, for P and Q ↾ λ (`qdomOverAny`), with
    ✱35·23 for the brackets. -/
theorem q74_42 [Reducibility S] (lam : Sym V (.cls m)) : QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun γ => γ ⊂ₖ Q ʻʻₖ lam)
    (symDesc (𝐃ₖ ʻₖ ((P ❘ₖ Q) ↾ₖ lam)) fun γ => symDesc (𝐃ₖ ʻₖ P) fun δ => γ =ₖ δ)) :=
  qmprIff (qeqTransUnder (qput (QThm.mp (qsymEqSymm (qsym35_23 P Q lam)) (qkfunDom.2 _ _)))
      (qdomOverAny P (Q ↾ₖ lam) (qmpIff (qrelCdom.imp P (qextSubL (Q ʻʻₖ lam)))
        (qput (QThm.mp (qsymEqSymm (qsym37_401 Q lam)) (qextSubR _ _ _))))))
    (qrelDom.at2Under qrelDom (qput (qgivenLimCdom _ lam)) (qcdomGiven P _)
      (fun δ => Kind.ext_eqL (Arg.isKind _) δ) fun γ => Kind.ext_eqR (Arg.isKind _) γ)
/-- ✱74·43 `⊢ : Q''λ ⊂ ᗡ'P . ⊃ . ᗡ'(P | Q ↾ λ) = ᗡ'Q ∩ λ` [✱37·322·401 . ✱35·64] The hint, for P and Q ↾ λ
    (`qcdomOver`), with ✱35·23 for the brackets. Q has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star74_43_without_given`). -/
theorem q74_43 [Reducibility S] {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)) (lam : Sym V (.cls m)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun γ => Q ʻʻₖ lam ⊂ₖ γ)
      (symDesc (ᗡₖ ʻₖ ((P ❘ₖ Q) ↾ₖ lam)) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ =ₖ δ ∩ₖ lam)) :=
  qmprIff (qeqTransUnder (qput (QThm.mp (qsymEqSymm (qsym35_23 P Q lam)) (qkfunCdom.2 _ _)))
      (qeqTransUnder (qcdomOver P (Q ↾ₖ lam) (qmpIff (qrelCdom.imp P (qextSubR (Q ʻʻₖ lam)))
        (qput (QThm.mp (qsymEqSymm (qsym37_401 Q lam)) (qextSubL _ _ _)))))
        (qput (qsymEqTrans (qsym35_64 Q lam) (qsym22_51 _ _)))))
    (qrelCdom.at2Under qrelCdom (qput (qgivenLimCdom _ lam)) (qput hQ)
      (fun δ => Kind.ext_eqL (Arg.isKind _) (δ ∩ₖ lam)) fun γ => (qmapInterL lam).ext (Kind.ext_eqR (Arg.isKind _) γ))
/-- ✱74·44 `⊢ : ᗡ'P = Q''λ . ⊃ . D'(P | Q ↾ λ) = D'P . ᗡ'(P | Q ↾ λ) = ᗡ'Q ∩ λ` [✱74·42·43] The hint. Q has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star74_44_without_given`). -/
theorem q74_44 [Reducibility S] {Q : Sym V (.rel l m)} (hQ : QThm S (symGiven Q)) (lam : Sym V (.cls m)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun γ => γ =ₖ Q ʻʻₖ lam) (QF.and
      (symDesc (𝐃ₖ ʻₖ ((P ❘ₖ Q) ↾ₖ lam)) fun γ => symDesc (𝐃ₖ ʻₖ P) fun δ => γ =ₖ δ)
      (symDesc (ᗡₖ ʻₖ ((P ❘ₖ Q) ↾ₖ lam)) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ =ₖ δ ∩ₖ lam))) :=
  have g := qcdomGiven (S := S) P fun γ => γ =ₖ Q ʻʻₖ lam
  have e := qrelCdom.imp (S := S) P (Kind.ext_eqL (Arg.isKind _) (Q ʻʻₖ lam))
  qcomp (qsyl (qcdomPut g (qextSubL _) (qsubOfEq e)) (q74_42 P Q lam))
    (qsyl (qcdomPut g (qextSubR _) (qsubOfEq (qturnUnder e))) (q74_43 P hQ lam))
end Products

/-! ## ✱74·5 to ✱74·531 -/
section Values
variable (P T : Sym V (.rel k l))
/-- ✱74·5 `⊢ : E!(P ↾ β)'y . ≡ . y ∈ β . E!P'y . ≡ . (P ↾ β)'y = P'y`. PM's lines. E!(P ↾ β)'y is had at once
    (`qsym35_7E`), where PM has ✱35·7 and ✱14·204. -/
theorem q74_5 [Reducibility S] (β : Sym V (.cls l)) (y : Sym V l) : QThm S (QF.and
    (iff (symE ((P ↾ₖ β) ʻₖ y)) (QF.and (y ∈ₖ β) (symE (P ʻₖ y))))
    (iff (QF.and (y ∈ₖ β) (symE (P ʻₖ y)))
      (symDesc ((P ↾ₖ β) ʻₖ y) fun u => symDesc (P ʻₖ y) fun v => u =ₖ v))) :=
  qandI (qsym35_7E P β y) (qiffSymm (qiffTrans (qsym35_7 P β y _)
    (qandCongrR _ (qdescSameEq fun _ => QL.t4_2 _))))
/-- `R⃗'y ⊂ α`, for the class that R⃗'y is, implies `E!(α ↿ R)'y . ≡ . E!R'y . ≡ . R'y = (α ↿ R)'y`: PM's lines of
    ✱74·51. -/
theorem qsameValueIn [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) (y : Sym V l) : QThm S (imp
    (symRefCls R y ⊂ₖ α) (QF.and (iff (symE ((α ↿ₖ R) ʻₖ y)) (symE (R ʻₖ y)))
      (iff (symE (R ʻₖ y)) (symDesc (R ʻₖ y) fun u => symDesc ((α ↿ₖ R) ʻₖ y) fun v => u =ₖ v)))) :=
  have one : ∀ φ, QThm S (imp (symRefCls R y ⊂ₖ α)
      (iff (symHolds (Arg.app k φ) (α ↿ₖ R) y) (symHolds (Arg.app k φ) R y))) := fun φ =>
    qimpIffTransL (qsym35_1 α R _ y) (qiffUnder (qput (QL.t3_27 _ _)) (QThm.mp (qcomp (qimpMpH (QL.t3_27 _ _)
      (qsyl (QL.t3_26 _ _) (qsyl (q10_1 _ φ) (QThm.mp (qiffMpr (qmemReferents R (Arg.app k φ) y)) (QL.t2_06 _ _ _)))))
      (QL.t3_27 _ _)) (QL.t3_3 _ _ _)))
  qcomp (qexistsUnder one) (qimpIffTransL (qiffSymm (qdescSameEq fun _ => QL.t4_2 _)) (qdescIffUnder _ fun _ =>
    qimpIffSymm (qdescCongrUnder _ one)))
/-- ✱74·51 `⊢ :. P⃗'y ⊂ α . ⊃ : E!(α ↿ P)'y . ≡ . E!P'y . ≡ . P'y = (α ↿ P)'y`. PM's Dem. (`qsameValueIn`). -/
theorem q74_51 [Reducibility S] (α : Sym V (.cls k)) (y : Sym V l) : QThm S (imp
    (symDesc (P⃗ₖ ʻₖ y) fun γ => γ ⊂ₖ α) (QF.and
      (iff (symE ((α ↿ₖ P) ʻₖ y)) (symE (P ʻₖ y)))
      (iff (symE (P ʻₖ y)) (symDesc (P ʻₖ y) fun u => symDesc ((α ↿ₖ P) ʻₖ y) fun v => u =ₖ v)))) :=
  qsyl ((qrelReferents P).imp y (qextSubL α)) (qsameValueIn P α y)
/-- ✱74·511 `⊢ :. P⃖'x ⊂ β . ⊃ : E!(β ↿ P̆)'x . ≡ . E!P̆'x . ≡ . P̆'x = (β ↿ P̆)'x` [Proof as in ✱74·51] It is that of
    ✱74·51 here too, for P̆ (`qsameValueIn`). The print has P̆ ↾ β for β ↿ P̆ in both places, and the statement is
    corrected here. The printed form is false where P relates things of one kind
    (`check_star74_511_as_printed`), and has no meaning where it does not. The second edition has β ↿ P̆. -/
theorem q74_511 [Reducibility S] (β : Sym V (.cls l)) (x : Sym V k) : QThm S (imp
    (symDesc (P⃖ₖ ʻₖ x) fun γ => γ ⊂ₖ β) (QF.and
      (iff (symE ((β ↿ₖ P̆ₖ) ʻₖ x)) (symE (P̆ₖ ʻₖ x)))
      (iff (symE (P̆ₖ ʻₖ x)) (symDesc (P̆ₖ ʻₖ x) fun u => symDesc ((β ↿ₖ P̆ₖ) ʻₖ x) fun v => u =ₖ v)))) :=
  qsyl (qsyl ((qrelRelata P).imp x (qextSubL β)) (qiffMpr (QThm.mp (qrefConv P x) (qextSubL β _ _))))
    (qsameValueIn P̆ₖ β x)
/-- ✱74·52 `⊢ : (S''β) ↿ S ∈ 1 → Cls . β ⊂ ᗡ'S . y ∈ β . ⊃ . {(S''β) ↿ S}'y = S'y . E!S'y`. PM's lines, with the class
    that S⃗'y is (`qsameValueIn`). The identity of ✱74·51 is turned (✱14·131). -/
theorem q74_52 [Reducibility S] (β : Sym V (.cls l)) (y : Sym V l) : QThm S (imp
    (QF.and (QF.and ((T ʻʻₖ β) ↿ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => β ⊂ₖ γ)) (y ∈ₖ β))
    (QF.and (symDesc (((T ʻʻₖ β) ↿ₖ T) ʻₖ y) fun u => symDesc (T ʻₖ y) fun v => u =ₖ v) (symE (T ʻₖ y)))) :=
  let L := (T ʻʻₖ β) ↿ₖ T
  let H := QF.and (QF.and (L ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => β ⊂ₖ γ)) (y ∈ₖ β)
  have iy : QThm S (imp H (y ∈ₖ β)) := QL.t3_27 _ _
  have sub : QThm S (imp H (symRefCls T y ⊂ₖ T ʻʻₖ β)) := q10_11_21 fun φ =>
    QThm.mp (qsyl (qandMono iy (qiffMp (qmemReferents T (Arg.app k φ) y))) (qimgHas T _ y β)) (QL.t3_3 _ _ _)
  have ex := qsyl (qsyl (qcomp iy (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsubCdom T β))))
    (qsym22_46 β (symCdomCls T) y)) (qiffMp (qsym33_131 T y))
  have c : QThm S (imp H (y ∈ₖ symCdomCls L)) := qsyl (qcomp iy ex) (qexR fun φ =>
    qsyl (qsyl (qcomp (qimgHas T _ y β) (QL.t3_27 _ _)) (qiffMpr (qsym35_1 (T ʻʻₖ β) T (Arg.app k φ) y)))
      (qsyl (q10_24 (fun φ => symHolds (Arg.app k φ) L y) φ) (qiffMpr (qsym33_131 L y))))
  have v := qsyl sub (qsameValueIn T (T ʻʻₖ β) y)
  have e := qmpIff (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) c) (qoneE L y)) (qsyl v (QL.t3_26 _ _))
  qcomp (qsyl (qmpIff e (qsyl v (QL.t3_27 _ _))) (qdescTurn _ _)) e
/-- ✱74·521 `⊢ : S ↾ S̆''β ∈ Cls → 1 . β ⊂ D'S . y ∈ β . ⊃ . {(S̆''β) ↿ S̆}'y = S̆'y . E!S̆'y` [✱74·52 with S̆ for S]
    The hint, with ✱71·211 and ✱35·52 for the first factor of the hypothesis (`qlimHypConv`). -/
theorem q74_521 [Reducibility S] (β : Sym V (.cls k)) (y : Sym V k) : QThm S (imp
    (QF.and (QF.and (T ↾ₖ (T̆ₖ ʻʻₖ β) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ T) fun γ => β ⊂ₖ γ)) (y ∈ₖ β))
    (QF.and (symDesc (((T̆ₖ ʻʻₖ β) ↿ₖ T̆ₖ) ʻₖ y) fun u => symDesc (T̆ₖ ʻₖ y) fun v => u =ₖ v)
      (symE (T̆ₖ ʻₖ y)))) :=
  qsyl (qandMono (qlimHypConv T β) (QL.t2_08 _)) (q74_52 T̆ₖ β y)
/-- Under H, `B'S'y = y`, if H implies the hypothesis of ✱74·52 and (S''β) ↿ S ∈ Cls → 1, for any S, β and y and for a
    B with `zBx . ≡ . xSz`. -/
theorem qbackLim [Reducibility S] {H : QF V} {T : Sym V (.rel k l)} {B : Sym V (.rel l k)} {β : Sym V (.cls l)}
    {y : Sym V l}
    (hB : ∀ φ θ, QThm S (iff (symHolds (Arg.app l θ) B (Arg.app k φ)) (symHolds (Arg.app k φ) T (Arg.app l θ))))
    (h : QThm S (imp H (QF.and (QF.and ((T ʻʻₖ β) ↿ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => β ⊂ₖ γ)) (y ∈ₖ β))))
    (m : QThm S (imp H ((T ʻʻₖ β) ↿ₖ T ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) :
    QThm S (imp H (symDesc (symFnVia B (fun x => x) (T ʻₖ y)) fun u => u =ₖ y)) :=
  qbackValue hB (qsyl (qsyl h (q74_52 T β y)) (QL.t3_27 _ _)) fun φ θ => QThm.mp (
    let x := Arg.app (V := V) k φ
    let z := Arg.app (V := V) l θ
    let K := QF.and H (QF.and (symHolds x T y) (symHolds x T z))
    have xy : QThm S (imp K (symHolds x T y)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have ix := qsyl (qcomp (qsyl (QL.t3_26 _ _) (qsyl h (QL.t3_27 _ _))) xy) (qimgHas T x y β)
    qimpMpH (qcomp (qsyl (qcomp ix (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qiffMpr (qsym35_1 (T ʻʻₖ β) T x z)))
        (qsyl (qcomp ix xy) (qiffMpr (qsym35_1 (T ʻʻₖ β) T x y))))
      (qsyl (qsyl (QL.t3_26 _ _) m) (qmanyAny _ x z y))) (QL.t3_3 _ _ _)
/-- ✱74·53 `⊢ : (S''β) ↿ S ∈ 1 → 1 . β ⊂ ᗡ'S . y ∈ β . ⊃ . S̆'S'y = y`. Not by PM's lines after ✱74·52. E!S'y gives an
    x with xSy; if xSz too, then z = y, since x ∈ S''β and (S''β) ↿ S ∈ Cls → 1 (`qbackLim`). PM goes through ✱72·241
    for (S''β) ↿ S. -/
theorem q74_53 [Reducibility S] (β : Sym V (.cls l)) (y : Sym V l) : QThm S (imp
    (QF.and (QF.and ((T ʻʻₖ β) ↿ₖ T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ T) fun γ => β ⊂ₖ γ)) (y ∈ₖ β))
    (symDesc (symFnVia T̆ₖ (fun x => x) (T ʻₖ y)) fun u => u =ₖ y)) :=
  qbackLim (fun φ θ => qsym31_11 T (Arg.app k φ) (Arg.app l θ))
    (qandMono (qandMono (qoneL (QL.t2_08 _)) (QL.t2_08 _)) (QL.t2_08 _))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qoneR (QL.t2_08 _))))
/-- ✱74·531 `⊢ : S ↾ S̆''β ∈ 1 → 1 . β ⊂ D'S . y ∈ β . ⊃ . S'S̆'y = y` [✱74·53 with S̆ for S] By the lemma from which
    ✱74·53 is had (`qbackLim`), for S̆ and S. The hint would give S̆̆'S̆'y. -/
theorem q74_531 [Reducibility S] (β : Sym V (.cls k)) (y : Sym V k) : QThm S (imp
    (QF.and (QF.and (T ↾ₖ (T̆ₖ ʻʻₖ β) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ T) fun γ => β ⊂ₖ γ)) (y ∈ₖ β))
    (symDesc (symFnVia T (fun x => x) (T̆ₖ ʻₖ y)) fun u => u =ₖ y)) :=
  qbackLim (fun φ θ => qiffSymm (qsym31_11 T (Arg.app k θ) (Arg.app l φ)))
    (qandMono (qsyl (qandMono (qoneR (QL.t2_08 _)) (QL.t2_08 _)) (qlimHypConv T β)) (QL.t2_08 _))
    (qmpIff (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (qoneL (QL.t2_08 _))
      (qiffMp (q71_21 (qgivenLimCdom T (T̆ₖ ʻʻₖ β)))))))
      (qput (QThm.mp (qsym35_52 T (T̆ₖ ʻʻₖ β)) (qextMem _ _ _))))
end Values

/-! ## ✱74·6 to ✱74·632 -/
section Families
variable (T : Sym V (.rel k l)) {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) {lam : Sym V (.cls (.cls l))}
  (hlam : QThm S (symGiven lam))
include hκ hlam
/-- ✱74·6 `⊢ :. T ∈ 1 → 1 . λ ⊂ Cl'ᗡ'T . κ ⊂ Cl'D'T . ⊃ : κ = T_∈''λ . ≡ . λ = (T̆)_∈''κ`. Not by PM's lines. If T ∈ 1
    → 1, then T̆''T''ν = ν for each ν ∈ λ (✱72·503), so that κ = T_∈''λ gives (T̆)_∈''κ = λ; and the other way round
    by ✱72·502 (`qimgTurn`). PM goes through T_∈ ↾ Cl'ᗡ'T and ✱72·52·54. κ and λ (`lam` in Lean) have the premise that
    some φ! gives each, which PM does not print (`not_qthm_star74_6_without_given_κ`,
    `not_qthm_star74_6_without_given_lambda`). -/
theorem q74_6 [Reducibility S] : QThm S (imp (QF.and (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T)) fun μ => lam ⊂ₖ μ))
      (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ T)) fun μ => κ ⊂ₖ μ))
    (iff (κ =ₖ symEps T ʻʻₖ lam) (lam =ₖ symEps T̆ₖ ʻʻₖ κ))) :=
  let H := QF.and (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T)) fun μ => lam ⊂ₖ μ))
    (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ T)) fun μ => κ ⊂ₖ μ)
  have o : QThm S (imp H (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have g := qsyl o (qmemGiven T _)
  have sl := qmpIff (qsyl (QL.t3_26 (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T))
    fun μ => lam ⊂ₖ μ)) _) (QL.t3_27 _ _)) (qclCdomPut g (qextSubR lam))
  have sk := qmpIff (QL.t3_27 (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T))
    fun μ => lam ⊂ₖ μ)) _) (qclDomPut g (qextSubR κ))
  qiffUnder
    (qimgTurn (qrelEps T) (qrelEps T̆ₖ) hlam fun θ => QThm.mp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (qoneR o))
        (qcdomPut (qsyl (QL.t3_26 _ _) g) (qextSubR _) (qpartMemUnder
          (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) sl)) (qsym22_46 lam _ _)))))
      (q72_503 T ((Arg.isKind _).red_p θ))) (QL.t3_3 _ _ _))
    (qimgTurn (qrelEps T̆ₖ) (qrelEps T) hκ fun φ => QThm.mp (qsyl (qcomp (qsyl (QL.t3_26 _ _) (qoneL o))
        (qdomPut (qsyl (QL.t3_26 _ _) g) (qextSubR _) (qpartMemUnder
          (qsyl (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) sk)) (qsym22_46 κ _ _)))))
      (q72_502 T ((Arg.isKind _).red_p φ))) (QL.t3_3 _ _ _))
/-- ✱74·61 `⊢ :. T ∈ 1 → 1 . ⊃ : λ ⊂ Cl'ᗡ'T . κ = T'''λ . ≡ . κ ⊂ Cl'D'T . λ = T̆'''κ`. PM's lines, with ✱74·6 taken
    once for each implication. κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not
    print (`not_qthm_star74_61_without_given_κ`, `not_qthm_star74_61_without_given_lambda`). -/
theorem q74_61 [Reducibility S] : QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff
    (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T)) fun μ => lam ⊂ₖ μ) (κ =ₖ T ʻʻʻₖ lam))
    (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ T)) fun μ => κ ⊂ₖ μ) (lam =ₖ T̆ₖ ʻʻʻₖ κ)))) :=
  have g := qmemGiven (S := S) T (𝟏ₖ ⟶ₖ 𝟏ₖ)
  have m := fun θ => qsym37_15 (S := S) T (Arg.app (.cls l) θ)
  have m' := fun φ => qsym37_16 (S := S) T (Arg.app (.cls k) φ)
  qiffUnder
    (QThm.mp (
      have k := qmprIff (qmprIff (qput (qimgInParts (qrelEps T) lam m))
          (qsyl (qsyl (QL.t3_27 (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) _) (QL.t3_27 _ _)) (qextSubL _ _ _)))
        (qclDomPut (qsyl (QL.t3_26 _ _) g) (qextSubR κ))
      qcomp k (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qsyl (qcomp (qcomp (QL.t3_26 _ _)
        (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) k) (q74_6 T hκ hlam)) (QL.t3_26 _ _)))) (QL.t3_3 _ _ _))
    (QThm.mp (
      have k := qmprIff (qmprIff (qput (qimgInParts (qrelEps T̆ₖ) κ m'))
          (qsyl (qsyl (QL.t3_27 (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) _) (QL.t3_27 _ _)) (qextSubL _ _ _)))
        (qclCdomPut (qsyl (QL.t3_26 _ _) g) (qextSubR lam))
      qcomp k (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qsyl (qcomp (qcomp (QL.t3_26 _ _) k)
        (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (q74_6 T hκ hlam)) (QL.t3_27 _ _)))) (QL.t3_3 _ _ _))
end Families
/-- ✱74·62 `⊢ :. y, z ∈ β . y ≠ z . ⊃_{y,z} . S⃗'y ∩ S⃗'z = Λ : ≡ . S ↾ β ∈ Cls → 1`. PM's lines, with the classes
    that S⃗'y and S⃗'z are (`qapartPairs`). -/
theorem q74_62 [Reducibility S] (T : Sym V (.rel k l)) (β : Sym V (.cls l)) : QThm S (iff
    (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (y ≠ₖ z))
      (symDesc (T⃗ₖ ʻₖ y) fun γ => symDesc (T⃗ₖ ʻₖ z) fun δ => γ ∩ₖ δ =ₖ Λₖ))
    (T ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qiffTrans (q10_11_271 fun θ => q10_11_271 fun χ => qimpIffCongr (QL.t4_2 _)
    (((qrelReferents T).is ((Arg.isKind _).red_p θ)).at2 ((qrelReferents T).is ((Arg.isKind _).red_p χ))
      (fun δ => (qmapInterL δ).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun γ => (qmapInterR γ).ext (Kind.ext_eqL (Arg.isKind _) _))) (qapartPairs T β)
/-- ✱74·62 with a relation A of classes to things for S⃗, if A = S⃗, for any S and β. -/
theorem qapartSame [Reducibility S] {A : Sym V (.rel (.cls k) l)} {T : Sym V (.rel k l)} (e : QThm S (A =ₖ T⃗ₖ))
    (β : Sym V (.cls l)) : QThm S (iff
    (symAll fun y => symAll fun z => imp (QF.and (QF.and (y ∈ₖ β) (z ∈ₖ β)) (y ≠ₖ z))
      (symDesc (A ʻₖ y) fun γ => symDesc (A ʻₖ z) fun δ => γ ∩ₖ δ =ₖ Λₖ)) (T ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qiffTrans (q10_11_271 fun θ => q10_11_271 fun χ => qimpIffCongr (QL.t4_2 _) (qiffTrans
    (QThm.mp e (qextValueRel (Arg.app l θ) (fun γ => symDesc (A ʻₖ Arg.app l χ) fun δ => γ ∩ₖ δ =ₖ Λₖ) A T⃗ₖ))
    (qdescIff _ fun φ => QThm.mp e (qextValueRel (Arg.app l χ) (fun δ => Arg.app (.cls k) φ ∩ₖ δ =ₖ Λₖ) A T⃗ₖ))))
    (q74_62 T β)
/-- ✱74·63 `⊢ :. P, Q ∈ λ . P ≠ Q . ⊃_{P,Q} . D'P ∩ D'Q = Λ : ≡ . ∈ | D ↾ λ ∈ Cls → 1` [✱74·62 . ✱72·27] The hint
    (`qapartSame`). -/
theorem q74_63 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (iff
    (symAll fun P => symAll fun Q => imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam)) (P ≠ₖ Q))
      (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ))
    ((ϵₖ ❘ₖ 𝐃ₖ) ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qapartSame (QThm.mp q72_27 (QL.t3_26 _ _)) lam
/-- ✱74·631 `⊢ :. P, Q ∈ λ . P ≠ Q . ⊃_{P,Q} . ᗡ'P ∩ ᗡ'Q = Λ : ≡ . ∈ | ᗡ ↾ λ ∈ Cls → 1` [✱74·62 . ✱72·27] The hint
    (`qapartSame`). -/
theorem q74_631 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (iff
    (symAll fun P => symAll fun Q => imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam)) (P ≠ₖ Q))
      (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ))
    ((ϵₖ ❘ₖ ᗡₖ) ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qapartSame (QThm.mp q72_27 (QL.t3_27 _ _)) lam
/-- ✱74·632 `⊢ :. P, Q ∈ λ . P ≠ Q . ⊃_{P,Q} . C'P ∩ C'Q = Λ : ≡ . F ↾ λ ∈ Cls → 1` [✱74·62 . ✱33·5] The hint
    (`qapartSame`). -/
theorem q74_632 [Reducibility S] (lam : Sym V (.cls (.rel k k))) : QThm S (iff
    (symAll fun P => symAll fun Q => imp (QF.and (QF.and (P ∈ₖ lam) (Q ∈ₖ lam)) (P ≠ₖ Q))
      (symDesc (𝐂ₖ ʻₖ P) fun γ => symDesc (𝐂ₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ))
    (𝐅ₖ ↾ₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qapartSame qsym33_5 lam

/-! ## ✱74·7 to ✱74·751: |Q and Q| -/
section Cancel
/-- The lines of ✱74·7, for the class that D'Q is: `Q ∈ 1 → Cls . P | Q = P' | Q . ⊃ . P ↾ D'Q = P' ↾ D'Q`. -/
theorem qcancelR [Reducibility S] (Q : Sym V (.rel l m)) (P P' : Sym V (.rel k l)) : QThm S (imp
    (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (P ❘ₖ Q =ₖ P' ❘ₖ Q)) (P ↾ₖ symDomCls Q =ₖ P' ↾ₖ symDomCls Q)) :=
  have back := fun X : Sym V (.rel k l) => qsyl (QL.t3_26 (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (P ❘ₖ Q =ₖ P' ❘ₖ Q))
    (qprodReturn (S := S) (qprodDom Q) X)
  qeqTransUnder (qsyl (back P) ((Arg.isKind _).symm _ _)) (qeqTransUnder
    (qsyl (QL.t3_27 _ _) ((Double.symRProd (S := S)).2.1 _ _ Q̆ₖ)) (back P'))
/-- ✱74·7 `⊢ : Q ∈ 1 → Cls . P | Q = P' | Q . ⊃ . P ↾ D'Q = P' ↾ D'Q`. PM's Dem. (`qcancelR`). -/
theorem q74_7 [Reducibility S] (Q : Sym V (.rel l m)) (P P' : Sym V (.rel k l)) : QThm S (imp
    (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (P ❘ₖ Q =ₖ P' ❘ₖ Q))
    (symDesc (𝐃ₖ ʻₖ Q) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => P ↾ₖ γ =ₖ P' ↾ₖ δ)) :=
  let H := QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (P ❘ₖ Q =ₖ P' ❘ₖ Q)
  have g : QThm S (imp H (symGiven Q)) := qsyl (QL.t3_26 _ _) (qmemGiven Q _)
  qmprIff (qcancelR Q P P') (qrelDom.at2Under qrelDom g g
    (fun _ => (qkfunLimCdom P).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun _ => (qkfunLimCdom P').ext (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱74·701 `⊢ : Q ∈ Cls → 1 . Q | P = Q | P' . ⊃ . (ᗡ'Q) ↿ P = (ᗡ'Q) ↿ P'`. The lines of ✱74·7 with Q̆ before Q, and
    so with ✱34·28 for ✱34·27 (`qcancelL`). -/
theorem q74_701 [Reducibility S] (Q : Sym V (.rel k l)) (P P' : Sym V (.rel l m)) : QThm S (imp
    (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ❘ₖ P =ₖ Q ❘ₖ P'))
    (symDesc (ᗡₖ ʻₖ Q) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ↿ₖ P =ₖ δ ↿ₖ P')) :=
  let H := QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ❘ₖ P =ₖ Q ❘ₖ P')
  have g : QThm S (imp H (symGiven Q)) := qsyl (QL.t3_26 _ _) (qmemGiven Q _)
  qmprIff (qcancelL Q P P') (qrelCdom.at2Under qrelCdom g g
    (fun _ => KMap.ext (F := fun γ => γ ↿ₖ P) (fun a b => Double.symLimDom.2.1 a b P) (Kind.ext_eqL (Arg.isKind _) _))
    fun _ => KMap.ext (F := fun γ => γ ↿ₖ P') (fun a b => Double.symLimDom.2.1 a b P') (Kind.ext_eqR (Arg.isKind _) _))
/-- ✱74·71 `⊢ :. Q ∈ 1 → Cls . ᗡ'P ⊂ D'Q . ᗡ'P' ⊂ D'Q . ⊃ : P | Q = P' | Q . ≡ . P = P'` [✱74·7 . ✱35·66 . ✱34·28] The
    hint, for the classes that D'Q, ᗡ'P and ᗡ'P' are (`qcancelR`, `qlimAll`). But P | Q = P' | Q is had from P = P' by
    ✱34·27, which ✱74·7 has, and not by ✱34·28, which PM names and which is about Q | P and Q | P'. -/
theorem q74_71 [Reducibility S] (Q : Sym V (.rel l m)) (P P' : Sym V (.rel k l)) : QThm S (imp
    (QF.and (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
      (symDesc (ᗡₖ ʻₖ P') fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
    (iff (P ❘ₖ Q =ₖ P' ❘ₖ Q) (P =ₖ P'))) :=
  let H := QF.and (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
    (symDesc (ᗡₖ ʻₖ P') fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ)
  have p : QThm S (imp H (P ↾ₖ symDomCls Q =ₖ P)) :=
    qlimAll (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qcdomGiven P _))
    (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsubBoth qrelCdom qrelDom P Q))
  have p' : QThm S (imp H (P' ↾ₖ symDomCls Q =ₖ P')) := qlimAll (qsyl (QL.t3_27 _ _) (qcdomGiven P' _))
    (qsyl (QL.t3_27 _ _) (qsubBoth qrelCdom qrelDom P' Q))
  have hK := Arg.isKind (S := S) (V := V) (.rel k l)
  qiffUnder
    (QThm.mp (qeqTransUnder (qsyl (QL.t3_26 _ _) (qsyl p (hK.symm _ _))) (qeqTransUnder
      (qsyl (qandMono (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t2_08 _)) (qcancelR Q P P'))
      (qsyl (QL.t3_26 _ _) p'))) (QL.t3_3 _ _ _))
    (qput ((Double.symRProd (S := S)).2.1 P P' Q))
/-- ✱74·711 `⊢ :. Q ∈ Cls → 1 . D'P ⊂ ᗡ'Q . D'P' ⊂ ᗡ'Q . ⊃ : Q | P = Q | P' . ≡ . P = P'`. The lines of ✱74·71, from
    ✱74·701 (`qcancelL`) and ✱35·451 (`qlimAllDom`), with ✱34·28 for the other half. -/
theorem q74_711 [Reducibility S] (Q : Sym V (.rel k l)) (P P' : Sym V (.rel l m)) : QThm S (imp
    (QF.and (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
      (symDesc (𝐃ₖ ʻₖ P') fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
    (iff (Q ❘ₖ P =ₖ Q ❘ₖ P') (P =ₖ P'))) :=
  let H := QF.and (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
    (symDesc (𝐃ₖ ʻₖ P') fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ)
  have p : QThm S (imp H (symCdomCls Q ↿ₖ P =ₖ P)) :=
    qlimAllDom (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qdomGiven P _))
      (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsubBoth qrelDom qrelCdom P Q))
  have p' : QThm S (imp H (symCdomCls Q ↿ₖ P' =ₖ P')) := qlimAllDom (qsyl (QL.t3_27 _ _) (qdomGiven P' _))
    (qsyl (QL.t3_27 _ _) (qsubBoth qrelDom qrelCdom P' Q))
  qiffUnder
    (QThm.mp (qeqTransUnder (qsyl (QL.t3_26 _ _) (qturnUnder p)) (qeqTransUnder
      (qsyl (qandMono (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t2_08 _)) (qcancelL Q P P'))
      (qsyl (QL.t3_26 _ _) p'))) (QL.t3_3 _ _ _))
    (qput ((Double.symRProd (S := S)).2.2 Q P P'))
section OnRight
variable (Q : Sym V (.rel l m)) {lam : Sym V (.cls (.rel k l))} (hlam : QThm S (symGiven lam))
include hlam
/-- ✱74·72 `⊢ :. Q ∈ 1 → Cls : P ∈ λ . ⊃_P . ᗡ'P ⊂ D'Q : ⊃ . (|Q) ↾ λ ∈ (|Q''λ) s̄m̄ λ`. PM's Dem. (`qsameCorr`). λ,
    `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star74_72_without_given`). -/
theorem q74_72 [Reducibility S] : QThm S (imp (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symAll fun P => imp (P ∈ₖ lam) (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ)))
    (symProdR Q ↾ₖ lam ∈ₖ (symProdR Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  qsameCorr (qrelProdR Q) hlam fun φ θ => QThm.mp (qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ φ)))))
      (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ θ)))))
    (q74_71 Q _ _)) (QL.t3_3 _ _ _)
/-- ✱74·73 `⊢ : Q ∈ 1 → Cls . s'ᗡ''λ ⊂ D'Q . ⊃ . (|Q) ↾ λ ∈ (|Q''λ) s̄m̄ λ` [✱74·72 . ✱40·43] The hint. λ, `lam` in
    Lean, has the premise that some φ! gives it, which PM does not print (`not_qthm_star74_73_without_given`). -/
theorem q74_73 [Reducibility S] : QThm S (imp
    (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => sʻᗡₖ ʻʻₖ lam ⊂ₖ γ))
    (symProdR Q ↾ₖ lam ∈ₖ (symProdR Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  qsyl (qcomp (QL.t3_26 _ _) (q10_11_21 fun φ => QThm.mp (qsubBothPut qrelCdom qrelDom
      (qput ((Arg.isKind _).red_p φ)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGiven Q _)))
      (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (qrelDom.imp Q (qextSubR _))
        (qsideIn qrelCdom lam (symDomCls Q) φ)))))) (QL.t3_3 _ _ _))) (q74_72 Q hlam)
/-- ✱74·74 `⊢ : Q ∈ 1 → Cls . ᗡ'ṡ'λ ⊂ D'Q . ⊃ . (|Q) ↾ λ ∈ (|Q''λ) s̄m̄ λ` [✱74·73 . ✱41·44] The hint. λ, `lam` in
    Lean, has the premise that some φ! gives it, which PM does not print (`not_qthm_star74_74_without_given`). -/
theorem q74_74 [Reducibility S] : QThm S (imp
    (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ ṡʻlam) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
    (symProdR Q ↾ₖ lam ∈ₖ (symProdR Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  qsyl (qcomp (QL.t3_26 _ _) (qdomPut (qsyl (QL.t3_26 _ _) (qmemGiven Q _)) (qextSubR _)
    (qmpIff (qsyl (QL.t3_27 _ _) (qsubBoth qrelCdom qrelDom (ṡʻlam) Q))
      (qput (QThm.mp (qcdomRSum lam) (qextSubL (symDomCls Q) _ _)))))) (q74_73 Q hlam)
/-- ✱74·75 `⊢ : α ↿ Q ∈ 1 → Cls . α ⊂ D'Q . s'ᗡ''λ ⊂ α . ⊃ . (|Q) ↾ λ ∈ (|Q''λ) s̄m̄ λ`. From ✱40·43, P | Q = P | (α ↿
    Q) for each P ∈ λ (✱35·48), so that ✱74·71 for α ↿ Q gives `P | Q = P' | Q . ≡ . P = P'`; then ✱73·28. PM takes
    the whole of `(|Q) ↾ λ` and `|Q''λ` over to α ↿ Q, by ✱43·481·491, and uses ✱74·73. λ, `lam` in Lean, has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star74_75_without_given`). -/
theorem q74_75 [Reducibility S] (α : Sym V (.cls l)) : QThm S (imp
    (QF.and (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (sʻᗡₖ ʻʻₖ lam ⊂ₖ α))
    (symProdR Q ↾ₖ lam ∈ₖ (symProdR Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  let H := QF.and (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (sʻᗡₖ ʻʻₖ lam ⊂ₖ α)
  have o : QThm S (imp H (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a : QThm S (imp H (α ⊂ₖ symDomCls Q)) :=
    qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qrelDom.imp Q (qextSubR α))
  have s := fun φ => qsyl (QL.t3_27 (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) _)
    (qsideIn (S := S) qrelCdom lam α φ)
  qsameCorr (qrelProdR Q) hlam fun φ θ => QThm.mp (
    have p := qimpMpH (qsyl (QL.t3_27 H _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (s φ))
    have p' := qimpMpH (qsyl (QL.t3_27 H _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (s θ))
    have side := fun (χ : V (Arg.rel k l).ty) h => qsubBothPut (S := S) qrelCdom qrelDom
      (qput ((Arg.isKind _).red_p χ)) (qput (qgivenLimDom α Q)) (qsubMeet h (qsyl (QL.t3_26 _ _) a) (qsym35_61 α Q))
    qimpIffTrans (qeqBoth (qturnUnder (qsyl p (qsym35_48 _ α Q))) (qturnUnder (qsyl p' (qsym35_48 _ α Q))))
      (qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) o) (side φ p)) (side θ p')) (q74_71 (α ↿ₖ Q) _ _))) (QL.t3_3 _ _ _)
end OnRight
section OnLeft
variable (Q : Sym V (.rel k l)) {lam : Sym V (.cls (.rel l m))} (hlam : QThm S (symGiven lam))
include hlam
/-- ✱74·721 `⊢ :. Q ∈ Cls → 1 : P ∈ λ . ⊃_P . D'P ⊂ ᗡ'Q : ⊃ . (Q|) ↾ λ ∈ (Q|''λ) s̄m̄ λ`. The lines of ✱74·72, with
    ✱74·711. λ, `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star74_721_without_given`). -/
theorem q74_721 [Reducibility S] : QThm S (imp (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symAll fun P => imp (P ∈ₖ lam) (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ)))
    (symProdL Q ↾ₖ lam ∈ₖ (symProdL Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  qsameCorr (qrelProdL Q) hlam fun φ θ => QThm.mp (qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ φ)))))
      (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (q10_1 _ θ)))))
    (q74_711 Q _ _)) (QL.t3_3 _ _ _)
/-- ✱74·731 `⊢ : Q ∈ Cls → 1 . s'D''λ ⊂ ᗡ'Q . ⊃ . (Q|) ↾ λ ∈ (Q|''λ) s̄m̄ λ`. The lines of ✱74·73, with ✱74·721. λ,
    `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star74_731_without_given`). -/
theorem q74_731 [Reducibility S] : QThm S (imp
    (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ γ))
    (symProdL Q ↾ₖ lam ∈ₖ (symProdL Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  qsyl (qcomp (QL.t3_26 _ _) (q10_11_21 fun φ => QThm.mp (qsubBothPut qrelDom qrelCdom
      (qput ((Arg.isKind _).red_p φ)) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qmemGiven Q _)))
      (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (qrelCdom.imp Q (qextSubR _))
        (qsideIn qrelDom lam (symCdomCls Q) φ)))))) (QL.t3_3 _ _ _))) (q74_721 Q hlam)
/-- ✱74·741 `⊢ : Q ∈ Cls → 1 . D'ṡ'λ ⊂ ᗡ'Q . ⊃ . (Q|) ↾ λ ∈ (Q|''λ) s̄m̄ λ`. The lines of ✱74·74, with ✱74·731 and
    ✱41·43. λ, `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star74_741_without_given`). -/
theorem q74_741 [Reducibility S] : QThm S (imp
    (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ ṡʻlam) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
    (symProdL Q ↾ₖ lam ∈ₖ (symProdL Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  qsyl (qcomp (QL.t3_26 _ _) (qcdomPut (qsyl (QL.t3_26 _ _) (qmemGiven Q _)) (qextSubR _)
    (qmpIff (qsyl (QL.t3_27 _ _) (qsubBoth qrelDom qrelCdom (ṡʻlam) Q))
      (qput (QThm.mp (qdomRSum lam) (qextSubL (symCdomCls Q) _ _)))))) (q74_731 Q hlam)
/-- ✱74·751 `⊢ : Q ↾ α ∈ Cls → 1 . α ⊂ ᗡ'Q . s'D''λ ⊂ α . ⊃ . (Q|) ↾ λ ∈ (Q|''λ) s̄m̄ λ` [Proof as in ✱74·75, using
    ✱74·731, ✱43·48·49] The proof is that of ✱74·75 here, with ✱35·481, ✱74·711 and ✱35·64, and does not use the
    numbers that PM names. λ, `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star74_751_without_given`). -/
theorem q74_751 [Reducibility S] (α : Sym V (.cls l)) : QThm S (imp
    (QF.and (QF.and (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α))
    (symProdL Q ↾ₖ lam ∈ₖ (symProdL Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) :=
  let H := QF.and (QF.and (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α)
  have o : QThm S (imp H (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have a : QThm S (imp H (α ⊂ₖ symCdomCls Q)) := qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsubCdom Q α)
  have s := fun φ => qsyl (QL.t3_27 (QF.and (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) _)
    (qsideIn (S := S) qrelDom lam α φ)
  qsameCorr (qrelProdL Q) hlam fun φ θ => QThm.mp (
    have p := qimpMpH (qsyl (QL.t3_27 H _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (s φ))
    have p' := qimpMpH (qsyl (QL.t3_27 H _) (QL.t3_27 _ _)) (qsyl (QL.t3_26 _ _) (s θ))
    have side := fun (χ : V (Arg.rel l m).ty) h => qsubBothPut (S := S) qrelDom qrelCdom
      (qput ((Arg.isKind _).red_p χ)) (qput (qgivenLimCdom Q α)) (qsubMeet h (qsyl (QL.t3_26 _ _) a) (qsym35_64 Q α))
    qimpIffTrans (qeqBoth (qturnUnder (qsyl p (qsym35_481 Q α _))) (qturnUnder (qsyl p' (qsym35_481 Q α _))))
      (qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) o) (side φ p)) (side θ p')) (q74_711 (Q ↾ₖ α) _ _))) (QL.t3_3 _ _ _)
end OnLeft
end Cancel

/-! ## ✱74·76 to ✱74·775: Q ‖ R -/
section Both
variable (Q : Sym V (.rel j k)) (R : Sym V (.rel l m)) (P P' : Sym V (.rel k l))
/-- ✱74·76 `⊢ : Q ∈ Cls → 1 . R ∈ 1 → Cls . Q | P | R = Q | P' | R . ⊃ . (ᗡ'Q) ↿ P ↾ D'R = (ᗡ'Q) ↿ P' ↾ D'R`
    [✱74·7·701] The hint, for the classes that D'R and ᗡ'Q are (`qcancelR`, `qcancelL`), with ✱35·23 between and
    ✱35·21 for the brackets. -/
theorem q74_76 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (Q ❘ₖ P ❘ₖ R =ₖ Q ❘ₖ P' ❘ₖ R))
    (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ Q) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ =>
      symLimBoth α P β =ₖ symLimBoth γ P' δ)) :=
  let H := QF.and (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (Q ❘ₖ P ❘ₖ R =ₖ Q ❘ₖ P' ❘ₖ R)
  have q : QThm S (imp H (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have r : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have a := qsyl (qcomp r (QL.t3_27 _ _)) (qcancelR R (Q ❘ₖ P) (Q ❘ₖ P'))
  have b := qeqTransUnder (qput (qsym35_23 Q P (symDomCls R)))
    (qeqTransUnder a (qput (qsymEqSymm (qsym35_23 Q P' (symDomCls R)))))
  have c := qsyl (qcomp q b) (qcancelL Q (P ↾ₖ symDomCls R) (P' ↾ₖ symDomCls R))
  have e := qeqTransUnder (qput (qsym35_21 (symCdomCls Q) P (symDomCls R)))
    (qeqTransUnder c (qput (qsymEqSymm (qsym35_21 (symCdomCls Q) P' (symDomCls R)))))
  have gQ := qsyl q (qmemGiven Q _)
  have gR := qsyl r (qmemGiven R _)
  have kL := fun (X : Sym V (.rel k l)) (β : Sym V (.cls l)) => qLimBothPutL (S := S) X β
  have kR := fun (X : Sym V (.rel k l)) (α : Sym V (.cls k)) => qLimBothPut (S := S) X α
  qmprIff (qmprIff e (qrelCdom.at2Under qrelDom gQ gR
      (G := fun γ δ => symLimBoth (symCdomCls Q) P (symDomCls R) =ₖ symLimBoth γ P' δ)
      (fun δ => (kL P' δ).ext (Kind.ext_eqR (Arg.isKind _) _)) fun γ => (kR P' γ).ext (Kind.ext_eqR (Arg.isKind _) _)))
    (qrelCdom.at2Under qrelDom gQ gR
      (G := fun α β => symDesc (ᗡₖ ʻₖ Q) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => symLimBoth α P β =ₖ symLimBoth γ P' δ)
      (fun β => Kind.ext_desc (F := fun γ α => symDesc (𝐃ₖ ʻₖ R) fun δ => symLimBoth α P β =ₖ symLimBoth γ P' δ) _
        fun ξ => Kind.ext_desc (F := fun δ α => symLimBoth α P β =ₖ symLimBoth (Arg.app (.cls k) ξ) P' δ) _
          fun _ => (kL P β).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun α => Kind.ext_desc (F := fun γ β => symDesc (𝐃ₖ ʻₖ R) fun δ => symLimBoth α P β =ₖ symLimBoth γ P' δ) _
        fun ξ => Kind.ext_desc (F := fun δ β => symLimBoth α P β =ₖ symLimBoth (Arg.app (.cls k) ξ) P' δ) _
          fun _ => (kR P α).ext (Kind.ext_eqL (Arg.isKind _) _))
/-- ✱74·761 `⊢ :. Hp ✱74·76 . D'P ⊂ ᗡ'Q . ᗡ'P ⊂ D'R . D'P' ⊂ ᗡ'Q . ᗡ'P' ⊂ D'R . ⊃ : Q | P | R = Q | P' | R . ≡ . P =
    P'` [✱74·71·711] The hint, ✱74·71 for R with Q | P and Q | P', and then ✱74·711. For "Hp ✱74·76" Lean has Q ∈ Cls
    → 1 . R ∈ 1 → Cls alone. The third factor of the hypothesis of ✱74·76 is Q | P | R = Q | P' | R, the first member
    of the equivalence here, and the Dem. of ✱74·77 uses this proposition without it. The proposition with all three
    factors follows (`check_star74_761_whole_hp`). -/
theorem q74_761 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (QF.and (QF.and (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
      (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ))
      (symDesc (𝐃ₖ ʻₖ P') fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
      (symDesc (ᗡₖ ʻₖ P') fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ))
    (iff (Q ❘ₖ P ❘ₖ R =ₖ Q ❘ₖ P' ❘ₖ R) (P =ₖ P'))) :=
  let A := QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  let B := symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ
  let C := symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ
  let D := symDesc (𝐃ₖ ʻₖ P') fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ
  let E := symDesc (ᗡₖ ʻₖ P') fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ
  let H := QF.and (QF.and (QF.and (QF.and A B) C) D) E
  have a : QThm S (imp H A) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
  have b : QThm S (imp H B) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
  have c : QThm S (imp H C) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
  have d : QThm S (imp H D) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have e : QThm S (imp H E) := QL.t3_27 _ _
  have gR := qsyl (qsyl a (QL.t3_27 _ _)) (qmemGiven R _)
  have side := fun (X : Sym V (.rel k l)) (h : QThm S (imp H (symCdomCls X ⊂ₖ symDomCls R))) =>
    qsubBothPut qrelCdom qrelDom (qput (qgivenRProd Q X)) gR (qprodSubCdom Q h)
  qimpIffTrans (qsyl (qcomp (qcomp (qsyl a (QL.t3_27 _ _)) (side P (qsyl c (qsubBoth qrelCdom qrelDom P R))))
      (side P' (qsyl e (qsubBoth qrelCdom qrelDom P' R)))) (q74_71 R (Q ❘ₖ P) (Q ❘ₖ P')))
    (qsyl (qcomp (qcomp (qsyl a (QL.t3_26 _ _)) b) d) (q74_711 Q P P'))
end Both
/-- Under H, `(A ‖ B) ↾ λ ∈ 1 → 1 . (A ‖ B) ↾ λ ∈ {(A ‖ B)''λ} s̄m̄ λ`, if H implies A ∈ Cls → 1, B ∈ 1 → Cls,
    s'D''λ ⊂ ᗡ'A and s'ᗡ''λ ⊂ D'B, for the classes that ᗡ'A and D'B are, any A and B and a λ that some φ! gives. -/
theorem qparCorr [Reducibility S] {H : QF V} {A : Sym V (.rel k l)} {B : Sym V (.rel m n)}
    {lam : Sym V (.cls (.rel l m))} (hlam : QThm S (symGiven lam))
    (a : QThm S (imp H (A ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (b : QThm S (imp H (B ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (s : QThm S (imp H (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ symCdomCls A))) (t : QThm S (imp H (sʻᗡₖ ʻʻₖ lam ⊂ₖ symDomCls B))) :
    QThm S (imp H (QF.and ((A ‖ₖ B) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((A ‖ₖ B) ↾ₖ lam ∈ₖ ((A ‖ₖ B) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) :=
  have c := qsameCorr (H := H) (qrelPar A B) hlam fun φ θ => QThm.mp (
    have k0 := QL.t3_26 (S := S) H (QF.and (Arg.app (.rel l m) φ ∈ₖ lam) (Arg.app (.rel l m) θ ∈ₖ lam))
    have gA := qsyl k0 (qsyl a (qmemGiven A _))
    have gB := qsyl k0 (qsyl b (qmemGiven B _))
    have dom := fun χ i => qsubBothPut (S := S) qrelDom qrelCdom (qput ((Arg.isKind (.rel l m)).red_p χ)) gA
      (qimpMpH i (qsyl k0 (qsyl s (qsideIn qrelDom lam _ χ))))
    have cdom := fun χ i => qsubBothPut (S := S) qrelCdom qrelDom (qput ((Arg.isKind (.rel l m)).red_p χ)) gB
      (qimpMpH i (qsyl k0 (qsyl t (qsideIn qrelCdom lam _ χ))))
    have i := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have i' := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    qsyl (qcomp (qcomp (qcomp (qcomp (qcomp (qsyl k0 a) (qsyl k0 b)) (dom φ i)) (cdom φ i)) (dom θ i')) (cdom θ i'))
      (q74_761 A B _ _)) (QL.t3_3 _ _ _)
  qcomp (qcorrOne c) c
section Parallel
variable {lam : Sym V (.cls (.rel l m))} (hlam : QThm S (symGiven lam))
include hlam
/-- ✱74·77 `⊢ : Q, R ∈ 1 → Cls . s'D''λ ⊂ D'Q . s'ᗡ''λ ⊂ D'R . ⊃ . (Q̆ ‖ R) ↾ λ ∈ 1 → 1 . (Q̆ ‖ R) ↾ λ ∈ {(Q̆ ‖ R)''λ}
    s̄m̄ λ`. PM's Dem. (`qparCorr`); the first half of the conclusion is had from the second. λ, `lam` in Lean, has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star74_77_without_given`). -/
theorem q74_77 [Reducibility S] (Q : Sym V (.rel l k)) (R : Sym V (.rel m n)) : QThm S (imp
    (QF.and (QF.and (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ Q) fun γ => sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ γ)) (symDesc (𝐃ₖ ʻₖ R) fun γ => sʻᗡₖ ʻʻₖ lam ⊂ₖ γ))
    (QF.and ((Q̆ₖ ‖ₖ R) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((Q̆ₖ ‖ₖ R) ↾ₖ lam ∈ₖ ((Q̆ₖ ‖ₖ R) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) :=
  qparCorr hlam (qconvOne 𝟏ₖ 𝐂𝐥𝐬ₖ (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
    (qmpIff (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qrelDom.imp Q (qextSubR _)))
      (qput (QThm.mp (qsym33_21 Q) (qextSubR _ _ _))))
    (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextSubR _)))
/-- ✱74·771 `⊢ : Q, R ∈ Cls → 1 . s'D''λ ⊂ ᗡ'Q . s'ᗡ''λ ⊂ ᗡ'R . ⊃ . (Q ‖ R̆) ↾ λ ∈ 1 → 1 . (Q ‖ R̆) ↾ λ ∈ {(Q ‖
    R̆)''λ} s̄m̄ λ` [✱74·77 with Q̆, R̆ for Q, R] By the lemma from which ✱74·77 is had (`qparCorr`), for Q and R̆.
    The hint would give Q̆̆ for Q. λ, `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star74_771_without_given`). -/
theorem q74_771 [Reducibility S] (Q : Sym V (.rel k l)) (R : Sym V (.rel n m)) : QThm S (imp
    (QF.and (QF.and (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ Q) fun γ => sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => sʻᗡₖ ʻʻₖ lam ⊂ₖ γ))
    (QF.and ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ ((Q ‖ₖ R̆ₖ) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) :=
  qparCorr hlam (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
    (qsyl (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qconvMany R))
    (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsubCdom Q _))
    (qmprIff (qsyl (QL.t3_27 _ _) (qsubCdom R _)) (qput (QThm.mp (qsym33_2 R) (qextSubR _ _ _))))
/-- ✱74·773 `⊢ : Q ↾ α, R ↾ β ∈ Cls → 1 . α ⊂ ᗡ'Q . β ⊂ ᗡ'R . s'D''λ ⊂ α . s'ᗡ''λ ⊂ β . ⊃ . (Q ‖ R̆) ↾ λ ∈ 1 → 1 . (Q
    ‖ R̆) ↾ λ ∈ {(Q ‖ R̆)''λ} s̄m̄ λ`. For each P ∈ λ, Q | P | R̆ = (Q ↾ α) | P | (β ↿ R̆) (✱35·481·48), so that
    ✱74·761 for Q ↾ α and β ↿ R̆ and then ✱73·28 give the proposition. PM takes the whole of (Q ‖ R̆) ↾ λ over, by
    ✱43·51, and uses ✱74·771. λ, `lam` in Lean, has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star74_773_without_given`). -/
theorem q74_773 [Reducibility S] (Q : Sym V (.rel k l)) (R : Sym V (.rel n m)) (α : Sym V (.cls l))
    (β : Sym V (.cls m)) : QThm S (imp
    (QF.and (QF.and (QF.and (QF.and (QF.and (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
      (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α)) (sʻᗡₖ ʻʻₖ lam ⊂ₖ β))
    (QF.and ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ ((Q ‖ₖ R̆ₖ) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) :=
  let A := QF.and (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  let H := QF.and (QF.and (QF.and (QF.and A (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
    (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α)) (sʻᗡₖ ʻʻₖ lam ⊂ₖ β)
  have h2 : QThm S (imp H (QF.and (QF.and A (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ))
    (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have q : QThm S (imp H (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
    qsyl h2 (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
  have r : QThm S (imp H (β ↿ₖ R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
    qsyl h2 (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qiffMp (qmanyTurnCdom R β)))))
  have a : QThm S (imp H (α ⊂ₖ symCdomCls Q)) :=
    qsyl h2 (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsubCdom Q α)))
  have b : QThm S (imp H (β ⊂ₖ symDomCls R̆ₖ)) := qmprIff (qsyl h2 (qsyl (QL.t3_27 _ _) (qsubCdom R β)))
    (qput (QThm.mp (qsym33_2 R) (qextSubR β _ _)))
  have s := fun φ => qsyl (qsyl (QL.t3_26 _ (sʻᗡₖ ʻʻₖ lam ⊂ₖ β)) (QL.t3_27 (QF.and (QF.and A
    (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) _)) (qsideIn (S := S) qrelDom lam α φ)
  have t := fun φ => qsyl (QL.t3_27 (QF.and (QF.and (QF.and A (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ))
    (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α)) _) (qsideIn (S := S) qrelCdom lam β φ)
  have c := qsameCorr (H := H) (qrelPar Q R̆ₖ) hlam fun φ θ => QThm.mp (
    let P := Arg.app (V := V) (.rel l m) φ
    let P' := Arg.app (V := V) (.rel l m) θ
    let K := QF.and H (QF.and (P ∈ₖ lam) (P' ∈ₖ lam))
    have k0 : QThm S (imp K H) := QL.t3_26 _ _
    have i : QThm S (imp K (P ∈ₖ lam)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have i' : QThm S (imp K (P' ∈ₖ lam)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have cut := fun (X : Sym V (.rel l m)) (d : QThm S (imp K (symDomCls X ⊂ₖ α)))
        (e : QThm S (imp K (symCdomCls X ⊂ₖ β))) => qeqTransUnder
      (qsyl (qturnUnder (qsyl d (qsym35_481 Q α X))) (Double.symRProd.2.1 _ _ R̆ₖ))
      (qturnUnder (qsyl (qprodSubCdom (Q ↾ₖ α) e) (qsym35_48 ((Q ↾ₖ α) ❘ₖ X) β R̆ₖ)))
    have gQ := qput (H := K) (qgivenLimCdom Q α)
    have gR := qput (H := K) (qgivenLimDom β R̆ₖ)
    have dom := fun (χ : V (Arg.rel l m).ty) h => qsubBothPut (S := S) qrelDom qrelCdom
      (qput ((Arg.isKind _).red_p χ)) gQ (qsubMeet h (qsyl k0 a) (qsym35_64 Q α))
    have cdom := fun (χ : V (Arg.rel l m).ty) h => qsubBothPut (S := S) qrelCdom qrelDom
      (qput ((Arg.isKind _).red_p χ)) gR (qsubMeet h (qsyl k0 b) (qsym35_61 β R̆ₖ))
    have d := qimpMpH i (qsyl k0 (s φ))
    have d' := qimpMpH i' (qsyl k0 (s θ))
    have e := qimpMpH i (qsyl k0 (t φ))
    have e' := qimpMpH i' (qsyl k0 (t θ))
    qimpIffTrans (qeqBoth (cut P d e) (cut P' d' e')) (qsyl (qcomp (qcomp (qcomp (qcomp
      (qcomp (qsyl k0 q) (qsyl k0 r)) (dom φ d)) (cdom φ e)) (dom θ d')) (cdom θ e'))
      (q74_761 (Q ↾ₖ α) (β ↿ₖ R̆ₖ) P P'))) (QL.t3_3 _ _ _)
  qcomp (qcorrOne c) c
/-- ✱74·775 `⊢ : Q ↾ s'D''λ, R ↾ s'ᗡ''λ ∈ Cls → 1 . s'D''λ ⊂ ᗡ'Q . s'ᗡ''λ ⊂ ᗡ'R . ⊃ . (Q ‖ R̆) ↾ λ ∈ 1 → 1 . (Q ‖ R̆)
    ↾ λ ∈ {(Q ‖ R̆)''λ} s̄m̄ λ` [✱74·773] The hint, with s'D''λ for α and s'ᗡ''λ for β. λ, `lam` in Lean, has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star74_775_without_given`). -/
theorem q74_775 [Reducibility S] (Q : Sym V (.rel k l)) (R : Sym V (.rel n m)) : QThm S (imp
    (QF.and (QF.and (QF.and (Q ↾ₖ sʻ𝐃ₖ ʻʻₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ sʻᗡₖ ʻʻₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ Q) fun γ => sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => sʻᗡₖ ʻʻₖ lam ⊂ₖ γ))
    (QF.and ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ ((Q ‖ₖ R̆ₖ) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) :=
  qsyl (qcomp (qcomp (QL.t2_08 _) (qput (qsym22_42 _))) (qput (qsym22_42 _)))
    (q74_773 hlam Q R (sʻ𝐃ₖ ʻʻₖ lam) (sʻᗡₖ ʻʻₖ lam))
end Parallel
/-- ✱74·772 `⊢ :. (x) . E!Q'x : (y) . E!R'y : Q, R ∈ Cls → 1 : ⊃ . Q ‖ R̆ ∈ 1 → 1` [✱74·771 . ✱33·431] The hint, with
    V for λ; ✱35·66 takes ↾ V away. -/
theorem q74_772 [Reducibility S] (Q : Sym V (.rel k l)) (R : Sym V (.rel n m)) : QThm S (imp
    (QF.and (QF.and (symAll fun x => symE (Q ʻₖ x)) (symAll fun y => symE (R ʻₖ y)))
      (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (Q ‖ₖ R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have w := QThm.mp (qsym24_11 (S := S) _) (qiffMpr (qlimAllIff (qgivenRProd (symProdL Q) (symProdR R̆ₖ)) 𝐕ₖ))
  qmpIff (qsyl (qsyl (qcomp (qcomp (QL.t3_27 _ _)
      (qcdomPut (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qmemGiven Q _))) (qextSubR _)
        (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qsym33_431 Q _)))))
      (qcdomPut (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qmemGiven R _))) (qextSubR _)
        (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsym33_431 R _)))))
    (q74_771 qgivenUniv Q R)) (QL.t3_26 _ _)) (qput (QThm.mp w (qextMem _ _ _)))
/-- ✱74·774 `⊢ :. R ∈ Cls → 1 : (y) . E!R'y : ⊃ . |R̆ ∈ 1 → 1`. PM's lines (2) and (3). For line (3), which uses
    ✱74·71 for R̆, R̆ ∈ 1 → Cls is needed, and is had from R ∈ Cls → 1 by ✱71·211. Line (1) has R̆ ∈ Cls → 1, which is
    true (`check_star74_774_line_1`) and is not used here. -/
theorem q74_774 [Reducibility S] (R : Sym V (.rel l m)) : QThm S (imp
    (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symAll fun y => symE (R ʻₖ y)))
    ((symProdR R̆ₖ : Sym V (.rel (.rel k l) (.rel k m))) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  let H := QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symAll fun y => symE (R ʻₖ y))
  have o : QThm S (imp H (R̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsyl (QL.t3_26 _ _) (qconvMany R)
  have side := fun χ : V (Arg.rel k m).ty => qsubBothPut (S := S) (H := H) qrelCdom qrelDom
    (qput ((Arg.isKind _).red_p χ)) (qput (qkfunConv.1 R)) (qmprIff (qsyl (QL.t3_27 _ _) (qsym33_431 R _))
      (qput (QThm.mp (qsym33_2 R) (qextSubR _ _ _))))
  qsyl (qsyl (q10_11_21 fun φ => q10_11_21 fun θ => qimpIffTransL
      (((qrelProdR R̆ₖ).is ((Arg.isKind _).red_p φ)).at2 ((qrelProdR R̆ₖ).is ((Arg.isKind _).red_p θ))
        (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
      (qsyl (qcomp (qcomp o (side φ)) (side θ)) (q74_71 R̆ₖ _ _)))
    (qiffMp (q71_57 _))) (QL.t3_26 _ _)

/-! ## ✱74·8 to ✱74·833: a sum of two classes -/
section Two
variable (R : Sym V (.rel k l))
/-- ✱74·8 `⊢ : R ↾ (β ∪ γ) ∈ 1 → Cls . ≡ . R ↾ β, R ↾ γ ∈ 1 → Cls`. PM's lines. ✱71·572 is had as `qlimOne`, its two
    members the other way round, for the class that ᗡ'R is. For the second line PM names ✱10·41, which is about (x) .
    φx . ∨ . (x) . ψx; the step is ✱4·77 and ✱10·22. -/
theorem q74_8 [Reducibility S] (β γ : Sym V (.cls l)) : QThm S (iff (R ↾ₖ (β ∪ₖ γ) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) :=
  qiffTrans (qlimOne R _) (qiffTrans (qiffTrans (q10_11_271 fun θ => qiffTrans (QThm.mp
      (qiffTrans (qsym22_33 _ _ (Arg.app l θ)) (qiffTrans (qandCongrL _ (qsym22_34 β γ _)) (qiffTrans (QL.t4_3 _ _)
        (qiffTrans (QL.t4_4 _ _ _) (qorIffCongr (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym22_33 β _ _)))
          (qiffTrans (QL.t4_3 _ _) (qiffSymm (qsym22_33 γ _ _)))))))) (QL.t4_84 _ _ _)) (qiffSymm (QL.t4_77 _ _ _)))
      (q10_22 _ _)) (qiffSymm (qandIffCongr (qlimOne R β) (qlimOne R γ))))
/-- ✱74·801 `⊢ : (β ∪ γ) ↿ R ∈ Cls → 1 . ≡ . β ↿ R, γ ↿ R ∈ Cls → 1`. ✱74·8 for R̆ (`qmanyTurnDom`). -/
theorem q74_801 [Reducibility S] (β γ : Sym V (.cls k)) : QThm S (iff ((β ∪ₖ γ) ↿ₖ R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (β ↿ₖ R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (γ ↿ₖ R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) :=
  qiffTrans (qmanyTurnDom R _) (qiffTrans (q74_8 R̆ₖ β γ)
    (qiffSymm (qandIffCongr (qmanyTurnDom R β) (qmanyTurnDom R γ))))
/-- ✱74·81 `⊢ : R ↾ s'κ ∈ 1 → Cls . ≡ . R↾''κ ⊂ 1 → Cls`. PM's lines (`qsumAllOne`). ✱71·572 is had as `qlimOne`, its
    two members the other way round, for the class that ᗡ'R is. -/
theorem q74_81 [Reducibility S] (κ : Sym V (.cls (.cls l))) : QThm S (iff (R ↾ₖ sʻκ ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symLimCdomL R ʻʻₖ κ ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qiffTrans (qsumAllOne R κ) (qiffSymm ((Double.symLimCdom.left R).allImg κ (qextMem _)))
/-- ✱74·811 `⊢ : (s'κ) ↿ R ∈ Cls → 1 . ≡ . ↿R''κ ⊂ Cls → 1`. The lines of ✱74·81 for R̆ (`qmanyTurnDom`). -/
theorem q74_811 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (iff ((sʻκ) ↿ₖ R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symLimDomR R ʻʻₖ κ ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qiffTrans (qmanyTurnDom R _) (qiffTrans (qsumAllOne R̆ₖ κ) (qiffTrans
    (q10_11_271 fun _ => qimpIffCongr (QL.t4_2 _) (qiffSymm (qmanyTurnDom R _)))
    (qiffSymm ((Double.symLimDom.right R).allImg κ (qextMem _)))))
/-- ✱74·82 `⊢ : (β ∪ γ) ↿ R ∈ 1 → Cls . ≡ . β ↿ R, γ ↿ R ∈ 1 → Cls . R̆''(β − γ) ∩ R̆''γ = Λ`. From left to right PM's
    lines (1) and (2). From right to left by ✱71·17: let x, y ∈ β ∪ γ have R to z. If x ∈ β and y ∈ γ, then x ∈ γ too,
    for else z ∈ R̆''(β − γ) ∩ R̆''γ (`qtwoOne`). PM has lines (3) to (5) there, with ✱71·24 for (β − γ) ↿ R and γ ↿
    R. For the step to z ∈ R̆''(β − γ) in line (1) PM names ✱10·28, where it is ✱10·23. -/
theorem q74_82 [Reducibility S] (β γ : Sym V (.cls k)) : QThm S (iff ((β ∪ₖ γ) ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (QF.and (QF.and (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ))) :=
  qtwoOne R β γ
/-- ✱74·821 `⊢ : R ↾ (β ∪ γ) ∈ Cls → 1 . ≡ . R ↾ β, R ↾ γ ∈ Cls → 1 . R''(β − γ) ∩ R''γ = Λ`. ✱74·82 for R̆
    (`qmanyTurnCdom`). -/
theorem q74_821 [Reducibility S] (β γ : Sym V (.cls l)) : QThm S (iff (R ↾ₖ (β ∪ₖ γ) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (QF.and (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ γ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
      (R ʻʻₖ (β −ₖ γ) ∩ₖ R ʻʻₖ γ =ₖ Λₖ))) :=
  qiffTrans (qmanyTurnCdom R _) (qiffTrans (q74_82 R̆ₖ β γ) (qandIffCongr
    (qiffSymm (qandIffCongr (qmanyTurnCdom R β) (qmanyTurnCdom R γ))) (qapartTurn R β γ)))
/-- ✱74·822 `⊢ : (β ∪ γ) ↿ R ∈ 1 → 1 . ≡ . β ↿ R, γ ↿ R ∈ 1 → 1 . R̆''(β − γ) ∩ R̆''γ = Λ` [✱74·82·801] The hint, with
    ✱71·103. -/
theorem q74_822 [Reducibility S] (β γ : Sym V (.cls k)) : QThm S (iff ((β ∪ₖ γ) ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (QF.and (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ))) :=
  qiffTrans (q71_103 _) (qiffTrans (qandIffCongr (q74_82 R β γ) (q74_801 R β γ)) (qiffTrans (qandSwapR _ _ _)
    (qandCongrL _ (qiffTrans (qandMid _ _ _ _) (qiffSymm (qandIffCongr (q71_103 _) (q71_103 _)))))))
/-- ✱74·823 `⊢ : R ↾ (β ∪ γ) ∈ 1 → 1 . ≡ . R ↾ β, R ↾ γ ∈ 1 → 1 . R''(β − γ) ∩ R''γ = Λ` [✱74·8·821] The hint, with
    ✱71·103. -/
theorem q74_823 [Reducibility S] (β γ : Sym V (.cls l)) : QThm S (iff (R ↾ₖ (β ∪ₖ γ) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (R ʻʻₖ (β −ₖ γ) ∩ₖ R ʻʻₖ γ =ₖ Λₖ))) :=
  qiffTrans (q71_103 _) (qiffTrans (qandIffCongr (q74_8 R β γ) (q74_821 R β γ)) (qiffTrans (qiffSymm (QL.t4_32 _ _ _))
    (qandCongrL _ (qiffTrans (qandMid _ _ _ _) (qiffSymm (qandIffCongr (q71_103 _) (q71_103 _)))))))
/-- ✱74·83 `⊢ :. R̆''β ∩ R̆''γ = Λ . ⊃ : (β ∪ γ) ↿ R ∈ 1 → Cls . ≡ . β ↿ R, γ ↿ R ∈ 1 → Cls` [✱74·82] The hint: R̆''(β
    − γ) ⊂ R̆''β, by ✱37·2. -/
theorem q74_83 [Reducibility S] (β γ : Sym V (.cls k)) : QThm S (imp (R̆ₖ ʻʻₖ β ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)
    (iff ((β ∪ₖ γ) ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))) :=
  qimpIffTransL (q74_82 R β γ) (qimpIffSymm (qsyl
    (qapartLess (QThm.mp (qsym22_43 β (−ₖγ)) (qsym37_2 R̆ₖ (β −ₖ γ) β))) (QL.t4_73 _ _)))
/-- ✱74·831 `⊢ :. R''β ∩ R''γ = Λ . ⊃ : R ↾ (β ∪ γ) ∈ Cls → 1 . ≡ . R ↾ β, R ↾ γ ∈ Cls → 1`. The lines of ✱74·83, with
    ✱74·821. -/
theorem q74_831 [Reducibility S] (β γ : Sym V (.cls l)) : QThm S (imp (R ʻʻₖ β ∩ₖ R ʻʻₖ γ =ₖ Λₖ)
    (iff (R ↾ₖ (β ∪ₖ γ) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ γ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))) :=
  qimpIffTransL (q74_821 R β γ) (qimpIffSymm (qsyl
    (qapartLess (QThm.mp (qsym22_43 β (−ₖγ)) (qsym37_2 R (β −ₖ γ) β))) (QL.t4_73 _ _)))
/-- ✱74·832 `⊢ :. R̆''β ∩ R̆''γ = Λ . ⊃ : (β ∪ γ) ↿ R ∈ 1 → 1 . ≡ . β ↿ R, γ ↿ R ∈ 1 → 1` [✱74·83·801] The hint, with
    ✱71·103. -/
theorem q74_832 [Reducibility S] (β γ : Sym V (.cls k)) : QThm S (imp (R̆ₖ ʻʻₖ β ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)
    (iff ((β ∪ₖ γ) ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (β ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (γ ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))) :=
  qimpIffTransL (q71_103 _) (qimpIffTransR (Kind.qimpAndIffCongr (q74_83 R β γ) (qput (q74_801 R β γ)))
    (qiffTrans (qandMid _ _ _ _) (qiffSymm (qandIffCongr (q71_103 _) (q71_103 _)))))
/-- ✱74·833 `⊢ :. R''β ∩ R''γ = Λ . ⊃ : R ↾ (β ∪ γ) ∈ 1 → 1 . ≡ . R ↾ β, R ↾ γ ∈ 1 → 1` [✱74·8·831] The hint, with
    ✱71·103. -/
theorem q74_833 [Reducibility S] (β γ : Sym V (.cls l)) : QThm S (imp (R ʻʻₖ β ∩ₖ R ʻʻₖ γ =ₖ Λₖ)
    (iff (R ↾ₖ (β ∪ₖ γ) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ γ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))) :=
  qimpIffTransL (q71_103 _) (qimpIffTransR (Kind.qimpAndIffCongr (qput (q74_8 R β γ)) (q74_831 R β γ))
    (qiffTrans (qandMid _ _ _ _) (qiffSymm (qandIffCongr (q71_103 _) (q71_103 _)))))

/-! ## ✱74·84 to ✱74·843: the sum of a class of classes -/
/-- ✱74·84 `⊢ :. (s'κ) ↿ R ∈ 1 → Cls . ≡ : ↿R''κ ⊂ 1 → Cls : β, γ ∈ κ . ⊃_{β,γ} . R̆''(β − γ) ∩ R̆''γ = Λ`. PM's lines
    (1), (3) and (4) (`qsumApartOne`). Line (2) is had as line (1) of ✱74·82 is, β and γ both being contained in s'κ,
    where PM has ✱72·41 and ✱37·421. In the Dem., after line (3), the print has "↿R''κ ∈ 1 → Cls" for "↿R''κ ⊂ 1 →
    Cls", and line (4) names ✱37·1, which is about R''β, where it is ✱35·1. The equivalence from which line (3) starts
    does not hold from right to left for every x and z (`check_star74_84_line_3`), and is used from left to right. -/
theorem q74_84 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (iff ((sʻκ) ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (QF.and (symLimDomR R ʻʻₖ κ ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symAll fun β => symAll fun γ => imp (QF.and (β ∈ₖ κ) (γ ∈ₖ κ))
      (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)))) :=
  qiffTrans (qsumApartOne R κ) (qandCongrL _ (qiffSymm ((Double.symLimDom.right R).allImg κ (qextMem _))))
/-- ✱74·841 `⊢ :. R ↾ s'κ ∈ Cls → 1 . ≡ : R↾''κ ⊂ Cls → 1 : β, γ ∈ κ . ⊃_{β,γ} . R''(β − γ) ∩ R''γ = Λ`. The lines of
    ✱74·84 for R̆ (`qmanyTurnCdom`). -/
theorem q74_841 [Reducibility S] (κ : Sym V (.cls (.cls l))) : QThm S (iff (R ↾ₖ sʻκ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symLimCdomL R ʻʻₖ κ ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symAll fun β => symAll fun γ => imp (QF.and (β ∈ₖ κ) (γ ∈ₖ κ))
      (R ʻʻₖ (β −ₖ γ) ∩ₖ R ʻʻₖ γ =ₖ Λₖ)))) :=
  qiffTrans (qmanyTurnCdom R _) (qiffTrans (qsumApartOne R̆ₖ κ) (qandIffCongr (qiffTrans
      (q10_11_271 fun _ => qimpIffCongr (QL.t4_2 _) (qiffSymm (qmanyTurnCdom R _)))
      (qiffSymm ((Double.symLimCdom.left R).allImg κ (qextMem _))))
    (q10_11_271 fun _ => q10_11_271 fun _ => qimpIffCongr (QL.t4_2 _) (qapartTurn R _ _))))
/-- ✱74·842 `⊢ :. (s'κ) ↿ R ∈ 1 → 1 . ≡ : ↿R''κ ⊂ 1 → 1 : β, γ ∈ κ . ⊃_{β,γ} . R̆''(β − γ) ∩ R̆''γ = Λ` [✱74·84·811]
    The hint, with ✱71·103 for each member of ↿R''κ (`qsubOneIff`). -/
theorem q74_842 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (iff ((sʻκ) ↿ₖ R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symLimDomR R ʻʻₖ κ ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun β => symAll fun γ => imp (QF.and (β ∈ₖ κ) (γ ∈ₖ κ))
      (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ)))) :=
  qiffTrans (q71_103 _) (qiffTrans (qandIffCongr (q74_84 R κ) (q74_811 R κ)) (qiffTrans (qandSwapR _ _ _)
    (qandCongrL _ (qiffSymm (qsubOneIff _)))))
/-- ✱74·843 `⊢ :. R ↾ s'κ ∈ 1 → 1 . ≡ : R↾''κ ⊂ 1 → 1 : β, γ ∈ κ . ⊃_{β,γ} . R''(β − γ) ∩ R''γ = Λ` [✱74·81·841] The
    hint, with ✱71·103 for each member of R↾''κ (`qsubOneIff`). -/
theorem q74_843 [Reducibility S] (κ : Sym V (.cls (.cls l))) : QThm S (iff (R ↾ₖ sʻκ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
    (QF.and (symLimCdomL R ʻʻₖ κ ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symAll fun β => symAll fun γ => imp (QF.and (β ∈ₖ κ) (γ ∈ₖ κ))
      (R ʻʻₖ (β −ₖ γ) ∩ₖ R ʻʻₖ γ =ₖ Λₖ)))) :=
  qiffTrans (q71_103 _) (qiffTrans (qandIffCongr (q74_81 R κ) (q74_841 R κ)) (qiffTrans (qiffSymm (QL.t4_32 _ _ _))
    (qandCongrL _ (qiffSymm (qsubOneIff _)))))
end Two

/-! ## Checks -/
/-- ✱74·761 with the whole hypothesis of ✱74·76 for "Hp ✱74·76", Q | P | R = Q | P' | R among its factors: it follows
    from ✱74·761 as it is stated here. -/
theorem check_star74_761_whole_hp [Reducibility S] (Q : Sym V (.rel j k)) (R : Sym V (.rel l m))
    (P P' : Sym V (.rel k l)) : QThm S (imp
    (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (Q ❘ₖ P ❘ₖ R =ₖ Q ❘ₖ P' ❘ₖ R))
      (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
      (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ))
      (symDesc (𝐃ₖ ʻₖ P') fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
      (symDesc (ᗡₖ ʻₖ P') fun γ => symDesc (𝐃ₖ ʻₖ R) fun δ => γ ⊂ₖ δ))
    (iff (Q ❘ₖ P ❘ₖ R =ₖ Q ❘ₖ P' ❘ₖ R) (P =ₖ P'))) :=
  qsyl (qandMono (qandMono (qandMono (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (QL.t2_08 _)) (QL.t2_08 _)) (QL.t2_08 _))
    (q74_761 Q R P P')
/-- For relations between terms and classes of terms ✱74·26 and ✱74·4 hold as printed: each premise on a letter is a
    theorem there. -/
theorem check_star74_terms [Reducibility S] {a b c : Ty} (Q : Sym V (.rel (.ind a) (.ind b)))
    (T : Sym V (.rel (.ind b) (.ind c))) (α : Sym V (.cls (.ind a))) (β : Sym V (.cls (.ind b)))
    (lam : Sym V (.cls (.ind c))) :
    QThm S (iff
      (QF.and (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (β =ₖ Q̆ₖ ʻʻₖ α))
      (QF.and (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ)) (α =ₖ Q ʻʻₖ β))) ∧
    QThm S (iff (Q ❘ₖ (T ↾ₖ lam) =ₖ Q ❘ₖ T) (symDesc (ᗡₖ ʻₖ Q) fun γ => T̆ₖ ʻʻₖ γ ⊂ₖ lam)) :=
  ⟨q74_26 Q (Arg.given_cls α) (Arg.given_cls β), q74_4 T (Arg.given_rel Q) lam⟩
/-- Line (1) of PM's Dem. of ✱74·774 holds as printed: `R ∈ Cls → 1 : (y) . E!R'y : ⊃ . R̆ ∈ Cls → 1`, by ✱71·166 and
    ✱71·21. Line (3) uses ✱74·71 for R̆, which asks R̆ ∈ 1 → Cls; that is had from R ∈ Cls → 1 by ✱71·211. -/
theorem check_star74_774_line_1 [Reducibility S] (R : Sym V (.rel l m)) : QThm S (imp
    (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symAll fun y => symE (R ʻₖ y))) (R̆ₖ ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qconvOne 𝟏ₖ 𝐂𝐥𝐬ₖ (qsyl (QL.t3_27 _ _) (q71_166 R))
/-- The equivalence from which line (3) of PM's Dem. of ✱74·84 starts,
    `β, γ ∈ κ . ⊃_{β,γ} . R̆''(β − γ) ∩ R̆''γ = Λ : ≡ : β, γ ∈ κ . x ∈ β − γ . xRz . ⊃_{β,γ} . ∼(∃y) . y ∈ γ . yRz`,
    does not hold for every x and z. They are not among the subscripts of ⊃, so that the right member is about one x and
    one z. For classes, let κ be V, let R relate everything to Λ and to nothing else, and let z be V. Then nothing has R
    to z, and the right member holds; but β = V and γ = ι'Λ give Λ ∈ R̆''(β − γ) ∩ R̆''γ. The Dem. uses the equivalence
    from left to right only. w shows that there is something of the type whose classes Λ and V are. -/
theorem check_star74_84_line_3 [Reducibility S] (w : V k.ty) (x : Sym V (.cls k)) :
    let R : Sym V (.rel (.cls k) (.cls k)) := 𝐕ₖ ⇡ₖ symUnit Λₖ
    let κ : Sym V (.cls (.cls (.cls k))) := 𝐕ₖ
    let z : Sym V (.cls k) := 𝐕ₖ
    QThm S (.neg (iff
      (symAll fun β => symAll fun γ => imp (QF.and (β ∈ₖ κ) (γ ∈ₖ κ)) (R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ =ₖ Λₖ))
      (symAll fun β => symAll fun γ => imp (QF.and (QF.and (QF.and (β ∈ₖ κ) (γ ∈ₖ κ)) (x ∈ₖ β −ₖ γ))
        (symHolds x R z)) (.neg (symEx fun y => QF.and (y ∈ₖ γ) (symHolds y R z)))))) :=
  let R : Sym V (.rel (.cls k) (.cls k)) := 𝐕ₖ ⇡ₖ symUnit Λₖ
  let N : Sym V (.cls k) := Λₖ
  let U : Sym V (.cls (.cls k)) := symUnit Λₖ
  have hC := Arg.isKind (S := S) (V := V) (.cls k)
  have hK := Arg.isKind (S := S) (V := V) (.cls (.cls k))
  have ne := qsym24_1 (S := S) (k := k) w
  have gU : QThm S (symGiven U) := qkfunUnit.1 N
  have inU := fun Y : Sym V (.cls k) => qmemUnit (S := S) Y N
  -- nothing has R to V
  have off : QThm S (.neg (symHolds x R 𝐕ₖ)) := QThm.mp ne (QThm.mp (qsyl (qsyl (qiffMp (qsym35_103 _ _ x _))
    (QL.t3_27 _ _)) (qsyl (qiffMp (inU 𝐕ₖ)) (hC.symm _ _))) (QL.t2_16 _ _))
  have right := q10_11 fun ξ => q10_11 fun η =>
    let β := Arg.app (V := V) (.cls (.cls k)) ξ
    let γ := Arg.app (V := V) (.cls (.cls k)) η
    qsyl (QL.t3_27 (QF.and (QF.and (β ∈ₖ (𝐕ₖ : Sym V (.cls (.cls (.cls k)))))
      (γ ∈ₖ (𝐕ₖ : Sym V (.cls (.cls (.cls k)))))) (x ∈ₖ β −ₖ γ)) (symHolds x R 𝐕ₖ)) (QThm.mp off (QL.t2_21 _
        (.neg (symEx fun y => QF.and (y ∈ₖ γ) (symHolds y R (𝐕ₖ : Sym V (.cls k)))))))
  -- every class has R to Λ
  have toN := fun (Y : Sym V (.cls k)) (g : QThm S (symGiven Y)) => QThm.mp (QThm.mp (qandI (qsym24_104 g)
    (QThm.mp (hC.reflX qgivenNull) (qiffMpr (inU N)))) (qiffMpr (qsym35_103 𝐕ₖ U Y N))) (qiffMpr (qsym31_11 R Y N))
  have inB := QThm.mp (qandI (QThm.mp (hC.reflX qgivenNull) (qiffMpr (inU N))) (toN N qgivenNull)) (qimgHas R̆ₖ N N U)
  have inA := QThm.mp (qandI (QThm.mp (qandI (qsym24_104 qgivenUniv) (QThm.mp (QThm.mp ne (QThm.mp (qsyl (qiffMp
    (inU 𝐕ₖ)) (hC.symm _ _)) (QL.t2_16 _ _))) (QL.t2_08 _))) (qiffMpr (qsym22_32 𝐕ₖ U 𝐕ₖ))) (toN 𝐕ₖ qgivenUniv))
    (qimgHas R̆ₖ N 𝐕ₖ (𝐕ₖ −ₖ U))
  -- the left member at β = V and γ = ι'Λ
  let D := fun β γ : Sym V (.cls (.cls k)) => R̆ₖ ʻʻₖ (β −ₖ γ) ∩ₖ R̆ₖ ʻʻₖ γ
  have dR : ∀ β, KMap S fun γ : Sym V (.cls (.cls k)) => β −ₖ γ := fun β γ γ' =>
    qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun ζ => qimpIffTransL (qsym22_32 β γ _) (qimpIffTransR
      (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qnegUnder (qextMemCls (Arg.app (.cls k) ζ) γ γ')))
      (qiffSymm (qsym22_32 β γ' _)))
  have mL : ∀ γ, KMap S fun β => D β γ := fun γ β β' => qsyl (qsyl (qmapDiffL γ β β') (qmapImg R̆ₖ _ _))
    (qmapInterL (R̆ₖ ʻʻₖ γ) _ _)
  have mR : ∀ β, KMap S fun γ => D β γ := fun β γ γ' => qeqTransUnder
    (qsyl (qsyl (dR β γ γ') (qmapImg R̆ₖ _ _)) (qmapInterL (R̆ₖ ʻʻₖ γ) _ _))
    (qsyl (qmapImg R̆ₖ γ γ') (qmapInterR (R̆ₖ ʻʻₖ (β −ₖ γ')) _ _))
  have inst := qsyl (Kind.all_at (Kind.ext_all fun η => Kind.ext_imp (Kind.ext_and (qextMem (𝐕ₖ : Sym V (.cls (.cls
      (.cls k))))) (Kind.ext_const _)) ((mL (Arg.app (.cls (.cls k)) η)).ext (Kind.ext_eqL hK Λₖ))) qgivenUniv)
    (Kind.all_at (Kind.ext_imp (Kind.ext_and (Kind.ext_const _) (qextMem (𝐕ₖ : Sym V (.cls (.cls (.cls k))))))
      ((mR 𝐕ₖ).ext (Kind.ext_eqL hK Λₖ))) gU)
  have t := qsyl (qsyl (qimpMpH (qput (qandI (qsym24_104 qgivenUniv) (qsym24_104 gU))) inst)
    (qiffMp (qsym24_39 (R̆ₖ ʻʻₖ (𝐕ₖ −ₖ U)) (R̆ₖ ʻʻₖ U)))) (Kind.all_at (Kind.ext_imp (qextMem _)
      (qextNeg (qextMem (R̆ₖ ʻʻₖ U)))) qgivenNull)
  have no := QThm.mp (qsyl t (QThm.mp inA (QL.t2_27 _ (N ∼∈ₖ R̆ₖ ʻʻₖ U)))) (QL.t2_03 _ _)
  QThm.mp (QThm.mp inB no) (QThm.mp (qiffElimOf right) (QL.t2_16 _ _))

/-! ## What the premises are for -/
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱74·11 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at β
    = Λ the right member holds, and the left, which is about ᗡ'R, asserts that some φ! gives R. -/
theorem not_qthm_star74_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (E‼ₖ R ʻʻ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (q10_11 fun φ => QThm.mp (qsym24_105 (Arg.app cl φ)) (QL.t2_21 _ _))
      (qiffMpr (qthm_withRed (h taggedRel Λₖ)))) (qsyl (QL.t3_27 _ _) (qcdomGiven _ _)))
/-- ✱74·12 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at β
    = Λ the right member holds, and the left, which is about ᗡ'R, asserts that some φ! gives R. -/
theorem not_qthm_star74_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (R ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ))
          (symAll fun y => symAll fun z => imp (QF.and (y ∈ₖ β) (z ∈ₖ β))
          (iff (symDesc (R ʻₖ y) fun u => symDesc (R ʻₖ z) fun v => u =ₖ v) (y =ₖ z)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp
      (q10_11 fun φ => q10_11 fun _ => qsyl (QL.t3_26 _ _) (QThm.mp (qsym24_105 (Arg.app cl φ)) (QL.t2_21 _ _)))
      (qiffMpr (qthm_withRed (h taggedRel Λₖ)))) (qsyl (QL.t3_27 _ _) (qcdomGiven _ _)))
/-- ✱74·15 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: if
    no φ! gives Q, then Q ↾ λ holds between no two things, and the hypothesis holds at λ = Q̆''κ; the consequent,
    which is about D'Q, asserts that one does. -/
theorem not_qthm_star74_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (lam =ₖ Q̆ₖ ʻʻₖ κ))
          (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Q ʻʻₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ (taggedRel̆ₖ ʻʻₖ Λₖ))) (qdomGiven _ _)
      (qcomp (qoneL (qoneEmpty (qgivenLimCdom _ _) fun _ _ => QThm.mp
      (qsyl (qiffMp (qsym35_101 taggedRel _ _ _)) (qsyl (QL.t3_26 _ _) (qholdsGivenM _ _ _))) (QL.t2_16 _ _)))
      (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱74·151 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: if
    no φ! gives Q, then κ ↿ Q holds between no two things, and the hypothesis holds at κ = Q''λ; the consequent,
    which is about ᗡ'Q, asserts that one does. -/
theorem not_qthm_star74_151_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (κ ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (κ =ₖ Q ʻʻₖ lam))
          (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ∩ₖ γ =ₖ Q̆ₖ ʻʻₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel (taggedRel ʻʻₖ Λₖ) Λₖ)) (qcdomGiven _ _)
      (qcomp (qoneR (qoneEmpty (qgivenLimDom _ _) fun _ _ => QThm.mp
      (qsyl (qiffMp (qsym35_1 _ taggedRel _ _)) (qsyl (QL.t3_27 _ _) (qholdsGivenM _ _ _))) (QL.t2_16 _ _)))
      (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱74·16 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at Q = Λ̇
    and λ = Q̆''κ, if no φ! gives κ, then κ ⊂ D'Q and the hypothesis holds; the consequent asserts that one does. -/
theorem not_qthm_star74_16_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (Q ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ)) (lam =ₖ Q̆ₖ ʻʻₖ κ))
          (κ =ₖ Q ʻʻₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls (Λ̇ₖ̆ₖ ʻʻₖ taggedCls))) (qeqGivenL _ _)
      (qcomp (qcomp (qput (QThm.mp qnullOne.1 (q71_26 _ _))) (qoffSides _).1)
      (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱74·161 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at Q = Λ̇
    and κ = Q''λ, if no φ! gives λ, then λ ⊂ ᗡ'Q and the hypothesis holds; the consequent asserts that one does. -/
theorem not_qthm_star74_161_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (κ ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ)) (κ =ₖ Q ʻʻₖ lam))
          (lam =ₖ Q̆ₖ ʻʻₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ʻʻₖ taggedCls) taggedCls)) (qeqGivenL _ _)
      (qcomp (qcomp (qput (QThm.mp qnullOne.2.1 (q71_261 _ _))) (qoffSides _).2)
      (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱74·17 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at Q = Λ̇,
    if no φ! gives κ, then κ ⊂ D'Q and the hypothesis holds; the consequent asserts that one does. -/
theorem not_qthm_star74_17_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (Q ↾ₖ (Q̆ₖ ʻʻₖ κ) ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => κ ⊂ₖ γ))
          (κ =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qeqGivenL _ _)
      (qcomp (qput (QThm.mp qnullOne.1 (q71_26 _ _))) (qoffSides _).1))
/-- ✱74·171 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at Q = Λ̇,
    if no φ! gives λ, then λ ⊂ ᗡ'Q and the hypothesis holds; the consequent asserts that one does. -/
theorem not_qthm_star74_171_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and ((Q ʻʻₖ lam) ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
          (lam =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qeqGivenL _ _)
      (qcomp (qput (QThm.mp qnullOne.2.1 (q71_261 _ _))) (qoffSides _).2))
/-- ✱74·26, with its condition on β and without the one on α, is not a theorem for every Lean function α of the type
    of a class of classes, in any system with ✱12·1 and ✱12·11: at Q = Λ̇ and β = Q̆''α, if no φ! gives α, then the
    left member holds, and the right asserts that one does. -/
theorem not_qthm_star74_26_without_given_α (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (symGiven β) →
      QThm S (iff (QF.and (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (β =ₖ Q̆ₖ ʻʻₖ α))
          (QF.and (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ)) (α =ₖ Q ʻʻₖ β))) := fun h =>
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (h Λ̇ₖ taggedCls (Λ̇ₖ̆ₖ ʻʻₖ taggedCls) (qsymGivenImg _ _)))
      (qsyl (QL.t3_27 _ _) (qeqGivenL _ _)) (qcomp
      (qcomp (qput (QThm.mp qnullOne.2.2 (qlimBoth _ _))) (qoffSides _).1)
      (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱74·26, with its condition on α and without the one on β, is not a theorem for every Lean function β of the type
    of a class of classes, in any system with ✱12·1 and ✱12·11: at Q = Λ̇ and α = Q''β, if no φ! gives β, then the
    right member holds, and the left asserts that one does. -/
theorem not_qthm_star74_26_without_given_β (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (symGiven α) →
      QThm S (iff (QF.and (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (β =ₖ Q̆ₖ ʻʻₖ α))
          (QF.and (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ)) (α =ₖ Q ʻʻₖ β))) := fun h =>
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (h Λ̇ₖ (Λ̇ₖ ʻʻₖ taggedCls) taggedCls (qsymGivenImg _ _)))
      (qsyl (QL.t3_27 _ _) (qeqGivenL _ _)) (qcomp
      (qcomp (qput (QThm.mp qnullOne.2.2 (qlimBothDom _ _))) (qoffSides _).2)
      (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱74·27, with its condition on β and without the one on Q, is not a theorem for every Lean function Q of the type
    of a relation between classes, in any system with ✱12·1 and ✱12·11: at β = Λ the left member holds, and the
    right, which is about ᗡ'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star74_27_without_given_Q (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (symGiven β) →
      QThm S (iff (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (β =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ β))
          (QF.and ((Q ʻʻₖ β) ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ))) := fun h =>
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp
      (qandI (qlimNull taggedRel) (qsymEqSymm (qsymEqTrans (QThm.mp (qsym37_29 taggedRel) (qmapImg taggedRel̆ₖ _ _))
      (qsym37_29 taggedRel̆ₖ)))) (qiffMp (h taggedRel Λₖ qgivenNull))) (qsyl (QL.t3_27 _ _) (qcdomGiven _ _)))
/-- ✱74·27, with its condition on Q and without the one on β, is not a theorem for every Lean function β of the type
    of a class of classes, in any system with ✱12·1 and ✱12·11: at Q = Λ̇, if no φ! gives β, then the right member
    holds, and the left asserts that one does. -/
theorem not_qthm_star74_27_without_given_β (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (symGiven Q) →
      QThm S (iff (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (β =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ β))
          (QF.and ((Q ʻʻₖ β) ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ))) := fun h =>
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (h Λ̇ₖ taggedCls qgivenRNull)) (qsyl (QL.t3_27 _ _) (qeqGivenL _ _))
      (qcomp (qput (QThm.mp qnullOne.2.2 (qlimBothDom _ _))) (qoffSides _).2))
/-- ✱74·271, with its condition on α and without the one on Q, is not a theorem for every Lean function Q of the
    type of a relation between classes, in any system with ✱12·1 and ✱12·11: at α = Λ the left member holds, and the
    right, which is about D'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star74_271_without_given_Q (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symGiven α) →
      QThm S (iff (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (α =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ α))
          (QF.and (Q ↾ₖ (Q̆ₖ ʻʻₖ α) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ))) := fun h =>
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp
      (qandI (QThm.mp (qlimNull taggedRel̆ₖ) (qiffMpr (qlimTurn taggedRel Λₖ)))
      (qsymEqSymm (qsymEqTrans (QThm.mp (qsym37_29 taggedRel̆ₖ) (qmapImg taggedRel _ _)) (qsym37_29 taggedRel))))
      (qiffMp (h taggedRel Λₖ qgivenNull))) (qsyl (QL.t3_27 _ _) (qdomGiven _ _)))
/-- ✱74·271, with its condition on Q and without the one on α, is not a theorem for every Lean function α of the
    type of a class of classes, in any system with ✱12·1 and ✱12·11: at Q = Λ̇, if no φ! gives α, then the right
    member holds, and the left asserts that one does. -/
theorem not_qthm_star74_271_without_given_α (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (symGiven Q) →
      QThm S (iff (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (α =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ α))
          (QF.and (Q ↾ₖ (Q̆ₖ ʻʻₖ α) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ))) := fun h =>
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (h Λ̇ₖ taggedCls qgivenRNull)) (qsyl (QL.t3_27 _ _) (qeqGivenL _ _))
      (qcomp (qput (QThm.mp qnullOne.2.2 (qlimBoth _ _))) (qoffSides _).1))
/-- ✱74·31 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at β
    = Λ the hypothesis holds, and the consequent, which is about ᗡ'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star74_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (Q ↾ₖ β ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q̆ₖ) fun μ => β ∈ₖ μ))
          (QF.and (QF.and (QF.and (β =ₖ Q̆ₖ ʻʻₖ Q ʻʻₖ β) (symDesc (ᗡₖ ʻₖ Q) fun γ => β ⊂ₖ γ))
          (Q ↾ₖ β =ₖ (Q ʻʻₖ β) ↿ₖ Q)) ((Q ʻʻₖ β) ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp
      (qandI (QThm.mp (qlimNull taggedRel) (qoneL (QL.t2_08 _)))
      (QThm.mp (QThm.mp (qsymEqSymm (qsym37_29 taggedRel̆ₖ))
      (Kind.ex_at ((qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)) qgivenNull)) (qiffMpr (qinDomEps _ _))))
      (qthm_withRed (h taggedRel Λₖ))) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qcdomGiven _ _)))))
/-- ✱74·311 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at
    α = Λ the hypothesis holds, and the consequent, which is about D'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star74_311_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (α ↿ₖ Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ symEps Q) fun μ => α ∈ₖ μ))
          (QF.and (QF.and (QF.and (α =ₖ Q ʻʻₖ Q̆ₖ ʻʻₖ α) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ))
          (α ↿ₖ Q =ₖ Q ↾ₖ (Q̆ₖ ʻʻₖ α))) (Q ↾ₖ (Q̆ₖ ʻʻₖ α) ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp
      (qandI (QThm.mp (QThm.mp (qlimNull taggedRel̆ₖ) (qiffMpr (qlimTurn taggedRel Λₖ))) (qoneR (QL.t2_08 _)))
      (QThm.mp (QThm.mp (qsymEqSymm (qsym37_29 taggedRel))
      (Kind.ex_at ((qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)) qgivenNull)) (qiffMpr (qinDomEps _ _))))
      (qthm_withRed (h taggedRel Λₖ))) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qdomGiven _ _)))))
/-- ✱74·4 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q
    = Λ̇ and λ = Λ the left member holds, since Λ̇ ↾ Λ = Λ̇, and the right, which is about ᗡ'P, asserts that some φ!
    gives P. -/
theorem not_qthm_star74_4_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (iff (P ❘ₖ (Q ↾ₖ lam) =ₖ P ❘ₖ Q) (symDesc (ᗡₖ ʻₖ P) fun γ => Q̆ₖ ʻʻₖ γ ⊂ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp
      (QThm.mp (QThm.mp (QThm.mp (qsym22_42 Λₖ) (qiffMpr (QThm.mp qnullSides.1 (qextSubL _ _ _))))
      (qiffMpr (qlimAllIff qgivenRNull Λₖ))) (Double.symRProd.2.2 taggedRel _ _))
      (qiffMp (qthm_withRed (h taggedRel Λ̇ₖ Λₖ)))) (qcdomGiven _ _))
/-- ✱74·43 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at P
    = Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about ᗡ'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star74_43_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun γ => Q ʻʻₖ lam ⊂ₖ γ)
          (symDesc (ᗡₖ ʻₖ ((P ❘ₖ Q) ↾ₖ lam)) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ =ₖ δ ∩ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp
      (QThm.mp (QThm.mp (qsym24_12 _) (qiffMpr (QThm.mp (qsym37_29 taggedRel) (qextSubL _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubR _)))) (qthm_withRed (h Λ̇ₖ taggedRel Λₖ)))
      (qdescOut _ fun _ => qcdomGiven _ _))
/-- ✱74·44 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at P
    = Λ̇ and λ = Λ the hypothesis holds, and the consequent, which is about ᗡ'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star74_44_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (ᗡₖ ʻₖ P) fun γ => γ =ₖ Q ʻʻₖ lam)
          (QF.and (symDesc (𝐃ₖ ʻₖ ((P ❘ₖ Q) ↾ₖ lam)) fun γ => symDesc (𝐃ₖ ʻₖ P) fun δ => γ =ₖ δ)
          (symDesc (ᗡₖ ʻₖ ((P ❘ₖ Q) ↾ₖ lam)) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ =ₖ δ ∩ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp
      (QThm.mp (qsymEqTrans qnullSides.1 (qsymEqSymm (qsym37_29 taggedRel)))
      (qiffMpr ((qrelCdom.is qgivenRNull).at (Kind.ext_eqL (Arg.isKind _) _)))) (qthm_withRed (h Λ̇ₖ taggedRel Λₖ)))
      (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qcdomGiven _ _)))
/-- ✱74·6, with its condition on λ and without the one on κ, is not a theorem for every Lean function κ of the type
    of a class of classes, in any system with ✱12·1 and ✱12·11: at T = Λ̇ and λ = (T̆)_∈''κ, if no φ! gives κ, then
    the hypothesis and the right member of the equivalence hold, and the left asserts that one does. -/
theorem not_qthm_star74_6_without_given_κ (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (T : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (symGiven lam) →
      QThm S (imp (QF.and (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T)) fun μ => lam ⊂ₖ μ))
          (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ T)) fun μ => κ ⊂ₖ μ))
          (iff (κ =ₖ symEps T ʻʻₖ lam) (lam =ₖ symEps T̆ₖ ʻʻₖ κ))) := fun h =>
  not_qthm_tagExpr_given _ (qneedIff (h Λ̇ₖ taggedCls (symEps Λ̇ₖ̆ₖ ʻʻₖ taggedCls) (qsymGivenImg _ _))
      ((Arg.isKind _).reflX (qsymGivenImg _ _)) (qeqGivenL _ _)
      (qcomp (qcomp (qput qnullOne.2.2) (qput (QThm.mp (qimgInParts (qrelEps _) _ fun _ => qsym37_16 _ _)
      (qiffMpr (QThm.mp qgivenRNull (qclCdomPut (QL.t2_08 _) (qextSubR _)))))))
      (qsyl (qnoMembers _ _) (qiffMpr (QThm.mp qgivenRNull (qclDomPut (QL.t2_08 _) (qextSubR _)))))))
/-- ✱74·6, with its condition on κ and without the one on λ, is not a theorem for every Lean function λ of the type
    of a class of classes, in any system with ✱12·1 and ✱12·11: at T = Λ̇ and κ = T_∈''λ, if no φ! gives λ, then the
    hypothesis and the left member of the equivalence hold, and the right asserts that one does. -/
theorem not_qthm_star74_6_without_given_lambda (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (T : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (symGiven κ) →
      QThm S (imp (QF.and (QF.and (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T)) fun μ => lam ⊂ₖ μ))
          (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ T)) fun μ => κ ⊂ₖ μ))
          (iff (κ =ₖ symEps T ʻʻₖ lam) (lam =ₖ symEps T̆ₖ ʻʻₖ κ))) := fun h =>
  not_qthm_tagExpr_given _ (qneedIffR (h Λ̇ₖ (symEps Λ̇ₖ ʻʻₖ taggedCls) taggedCls (qsymGivenImg _ _))
      ((Arg.isKind _).reflX (qsymGivenImg _ _)) (qeqGivenL _ _)
      (qcomp (qcomp (qput qnullOne.2.2) (qsyl (qnoMembers _ _)
      (qiffMpr (QThm.mp qgivenRNull (qclCdomPut (QL.t2_08 _) (qextSubR _))))))
      (qput (QThm.mp (qimgInParts (qrelEps _) _ fun _ => qsym37_15 _ _)
      (qiffMpr (QThm.mp qgivenRNull (qclDomPut (QL.t2_08 _) (qextSubR _))))))))
/-- ✱74·61, with its condition on λ and without the one on κ, is not a theorem for every Lean function κ of the type
    of a class of classes, in any system with ✱12·1 and ✱12·11: at T = Λ̇ and λ = T̆'''κ, if no φ! gives κ, then the
    hypothesis and the right member of the equivalence hold, and the left asserts that one does. -/
theorem not_qthm_star74_61_without_given_κ (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (T : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (symGiven lam) →
      QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T)) fun μ => lam ⊂ₖ μ)
          (κ =ₖ T ʻʻʻₖ lam)) (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ T)) fun μ => κ ⊂ₖ μ)
          (lam =ₖ T̆ₖ ʻʻʻₖ κ)))) := fun h =>
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr
      (QThm.mp qnullOne.2.2 (h Λ̇ₖ taggedCls (symEps Λ̇ₖ̆ₖ ʻʻₖ taggedCls) (qsymGivenImg _ _))))
      (qsyl (QL.t3_27 _ _) (qeqGivenL _ _)) (qcomp
      (qsyl (qnoMembers _ _) (qiffMpr (QThm.mp qgivenRNull (qclDomPut (QL.t2_08 _) (qextSubR _)))))
      (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱74·61, with its condition on κ and without the one on λ, is not a theorem for every Lean function λ of the type
    of a class of classes, in any system with ✱12·1 and ✱12·11: at T = Λ̇ and κ = T'''λ, if no φ! gives λ, then the
    hypothesis and the left member of the equivalence hold, and the right asserts that one does. -/
theorem not_qthm_star74_61_without_given_lambda (S : Sys tagModel.den) [Reducibility S] :
    ¬ ∀ (T : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (symGiven κ) →
      QThm S (imp (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (iff (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (ᗡₖ ʻₖ T)) fun μ => lam ⊂ₖ μ)
          (κ =ₖ T ʻʻʻₖ lam)) (QF.and (symDesc (symFnVia 𝐂𝐥ₖ (fun γ => γ) (𝐃ₖ ʻₖ T)) fun μ => κ ⊂ₖ μ)
          (lam =ₖ T̆ₖ ʻʻʻₖ κ)))) := fun h =>
  not_qthm_tagExpr_given _ (qneedImp (qiffMp
      (QThm.mp qnullOne.2.2 (h Λ̇ₖ (symEps Λ̇ₖ ʻʻₖ taggedCls) taggedCls (qsymGivenImg _ _))))
      (qsyl (QL.t3_27 _ _) (qeqGivenL _ _)) (qcomp
      (qsyl (qnoMembers _ _) (qiffMpr (QThm.mp qgivenRNull (qclCdomPut (QL.t2_08 _) (qextSubR _)))))
      (qput ((Arg.isKind _).reflX (qsymGivenImg _ _)))))
/-- ✱74·72 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I, D'I being V, the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_72_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symAll fun P => imp (P ∈ₖ lam)
          (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ)))
          (symProdR Q ↾ₖ lam ∈ₖ (symProdR Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI qidentOne.1 (q10_11 fun φ => qput (QThm.mp
      (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.1 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is ((Arg.isKind _).red_p φ)).at2 (qrelDom.is qgivenIdent) (fun _ => qextSubL _) fun _ =>
      qextSubR _))))) (qthm_withRed (h 𝐈ₖ writtenRels))) (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱74·721 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I, ᗡ'I being V, the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_721_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symAll fun P => imp (P ∈ₖ lam)
          (symDesc (𝐃ₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ)))
          (symProdL Q ↾ₖ lam ∈ₖ (symProdL Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI qidentOne.2 (q10_11 fun φ => qput (QThm.mp
      (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelDom.is ((Arg.isKind _).red_p φ)).at2 (qrelCdom.is qgivenIdent) (fun _ => qextSubL _) fun _ =>
      qextSubR _))))) (qthm_withRed (h 𝐈ₖ writtenRels))) (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱74·73 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I, D'I being V, the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_73_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => sʻᗡₖ ʻʻₖ lam ⊂ₖ γ))
          (symProdR Q ↾ₖ lam ∈ₖ (symProdR Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI qidentOne.1 (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.1 (qextSubR _ _ _))))
      (qiffMpr ((qrelDom.is qgivenIdent).at (qextSubR _))))) (qthm_withRed (h 𝐈ₖ writtenRels)))
      (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱74·731 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I, ᗡ'I being V, the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_731_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ γ))
          (symProdL Q ↾ₖ lam ∈ₖ (symProdL Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI qidentOne.2 (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _))))) (qthm_withRed (h 𝐈ₖ writtenRels)))
      (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱74·74 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I, D'I being V, the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_74_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ ṡʻlam) fun γ => symDesc (𝐃ₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
          (symProdR Q ↾ₖ lam ∈ₖ (symProdR Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI qidentOne.1 (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.1 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is (qgivenRSum _)).at2 (qrelDom.is qgivenIdent) (fun _ => qextSubL _) fun _ => qextSubR
      _)))) (qthm_withRed (h 𝐈ₖ writtenRels))) (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱74·741 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I, ᗡ'I being V, the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_741_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ ṡʻlam) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ⊂ₖ δ))
          (symProdL Q ↾ₖ lam ∈ₖ (symProdL Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI qidentOne.2 (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelDom.is (qgivenRSum _)).at2 (qrelCdom.is qgivenIdent) (fun _ => qextSubL _) fun _ => qextSubR
      _)))) (qthm_withRed (h 𝐈ₖ writtenRels))) (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱74·75 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I and α = V the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_75_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))) (α : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (QF.and (QF.and (α ↿ₖ Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (sʻᗡₖ ʻʻₖ lam ⊂ₖ α))
          (symProdR Q ↾ₖ lam ∈ₖ (symProdR Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI (qandI (QThm.mp qidentOne.1 (q71_27 _ _))
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.1 (qextSubR _ _ _))))
      (qiffMpr ((qrelDom.is qgivenIdent).at (qextSubR _))))) (qsym24_11 _)) (qthm_withRed (h 𝐈ₖ writtenRels 𝐕ₖ)))
      (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱74·751 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I and α = V the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_751_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))) (α : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (QF.and (QF.and (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α))
          (symProdL Q ↾ₖ lam ∈ₖ (symProdL Q ʻʻₖ lam) 𝐬𝐦̄ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI (qandI (QThm.mp qidentOne.2 (q71_271 _ _))
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _))))) (qsym24_11 _)) (qthm_withRed (h 𝐈ₖ writtenRels 𝐕ₖ)))
      (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱74·77 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I and R = I the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_77_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (QF.and (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
          (symDesc (𝐃ₖ ʻₖ Q) fun γ => sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ γ)) (symDesc (𝐃ₖ ʻₖ R) fun γ => sʻᗡₖ ʻʻₖ lam ⊂ₖ γ))
          (QF.and ((Q̆ₖ ‖ₖ R) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((Q̆ₖ ‖ₖ R) ↾ₖ lam ∈ₖ ((Q̆ₖ ‖ₖ R) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI (qandI (qandI qidentOne.1 qidentOne.1)
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.1 (qextSubR _ _ _))))
      (qiffMpr ((qrelDom.is qgivenIdent).at (qextSubR _)))))
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.1 (qextSubR _ _ _))))
      (qiffMpr ((qrelDom.is qgivenIdent).at (qextSubR _))))) (qthm_withRed (h 𝐈ₖ 𝐈ₖ writtenRels)))
      (qsyl (QL.t3_27 _ _) (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _))))
/-- ✱74·771 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I and R = I the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_771_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (QF.and (QF.and (Q ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ Q) fun γ => sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => sʻᗡₖ ʻʻₖ lam ⊂ₖ γ))
          (QF.and ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ ((Q ‖ₖ R̆ₖ) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI (qandI (qandI qidentOne.2 qidentOne.2)
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _)))))
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _))))) (qthm_withRed (h 𝐈ₖ 𝐈ₖ writtenRels)))
      (qsyl (QL.t3_27 _ _) (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _))))
/-- ✱74·773 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I, R = I, α = V and β = V the hypothesis holds, and the consequent asserts that some φ! gives λ.
    -/
theorem not_qthm_star74_773_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))) (α : Sym tagModel.den (.cls (.ind .ind)))
        (β : Sym tagModel.den (.cls (.ind .ind))),
      QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (Q ↾ₖ α ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ Q) fun γ => α ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => β ⊂ₖ γ)) (sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ α))
          (sʻᗡₖ ʻʻₖ lam ⊂ₖ β)) (QF.and ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
          ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ ((Q ‖ₖ R̆ₖ) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI (qandI (qandI (qandI (qandI (QThm.mp qidentOne.2 (q71_271 _ _)) (QThm.mp qidentOne.2 (q71_271 _ _)))
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _)))))
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _))))) (qsym24_11 _)) (qsym24_11 _))
      (qthm_withRed (h 𝐈ₖ 𝐈ₖ writtenRels 𝐕ₖ 𝐕ₖ))) (qsyl (QL.t3_27 _ _) (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _))))
/-- ✱74·775 is not a theorem for every Lean function λ of the type of a class of relations between terms, in any
    system: at Q = I and R = I the hypothesis holds, and the consequent asserts that some φ! gives λ. -/
theorem not_qthm_star74_775_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (R : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))
        (lam : Sym tagModel.den (.cls (.rel (.ind .ind) (.ind .ind)))),
      QThm S (imp (QF.and (QF.and (QF.and (Q ↾ₖ sʻ𝐃ₖ ʻʻₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R ↾ₖ sʻᗡₖ ʻʻₖ lam ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
          (symDesc (ᗡₖ ʻₖ Q) fun γ => sʻ𝐃ₖ ʻʻₖ lam ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ R) fun γ => sʻᗡₖ ʻʻₖ lam ⊂ₖ γ))
          (QF.and ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((Q ‖ₖ R̆ₖ) ↾ₖ lam ∈ₖ ((Q ‖ₖ R̆ₖ) ʻʻₖ lam) 𝐬𝐦̄ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRels_given _ (QThm.mp (QThm.mp
      (qandI (qandI (qandI (QThm.mp qidentOne.2 (q71_271 _ _)) (QThm.mp qidentOne.2 (q71_271 _ _)))
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _)))))
      (QThm.mp (QThm.mp (qsym24_11 _) (qiffMpr (QThm.mp qdomIdent.2 (qextSubR _ _ _))))
      (qiffMpr ((qrelCdom.is qgivenIdent).at (qextSubR _))))) (qthm_withRed (h 𝐈ₖ 𝐈ₖ writtenRels)))
      (qsyl (QL.t3_27 _ _) (qsyl (qcorrGiven _ _ _) (QL.t3_27 _ _))))
end CounterModels
end PM

import PM.Star94
import PM.KindEqualFactors
/-!
  ✱95: on the equi-factor relation (1910 print, pp. 626–636; summary pp. 626–627, numbered items pp. 627–636). The print
  has 59 numbered items: the definition ✱95·01 (p. 627) and 58 propositions, ✱95·1 to ✱95·71. After ✱95·71 it asserts
  two more without a number (p. 636): `q95_71_a` and `q95_71_b`.

    ✱95·01   (P ✱ Q) = sg'{(P ‖ Q)_✱}   Dft [✱95]   (`QF.symEqui`, `P ∗ₖ Q`)

  What the number is for: the relations R, P | R | Q, P² | R | Q² and so on, which are the members of (P ✱ Q)'R,
  "without the use of numbers" (p. 626). ✱95·52 makes their sum one-one under conditions, and from it follow ✱95·63 and
  ✱95·71, which with ✱94·53 or ✱94·54 gives the Schröder-Bernstein theorem again.

  All 58 and the two without a number are proved here. PM's S and S' are `T` and `T'` in Lean, where S names the
  system, and PM's T and T' are `U` and `U'`.

  Types. P relates things of a kind k, Q things of a kind l, and R and the members M of (P ✱ Q)'R things of k to things
  of l. (P ‖ Q)_✱ is ✱90·01 for a relation between such relations. In ✱95·33, ·351 and ·352 the letters among S, S', T
  and T' that no hypothesis binds to P or Q have types of their own, m and n.

  Descriptions. (P ✱ Q)'R is Y⃗'R, with (P ‖ Q)_✱ for Y, and has the proposition for its scope. A proposition about it
  asserts that some φ! gives R (`qequiAt`).

  Conditions that PM does not print. 8 of the 60 have a premise, on 11 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱95·211.
  - On Q: ✱95·212.
  - On R: ✱95·1, ·13 and ·131.
  - On P and Q: ✱95·21.
  - On R and P: ✱95·221.
  - On R and Q: ✱95·222.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter; the other 52
  ask no such thing of their letters. Without the premises on any of its letters none of the 8 is a theorem for every
  Lean function in their place (the counter-models at the end, one for each of the 11 letters). For relations between
  terms and classes of terms each of the premises is a theorem; three such cases are in `check_star95_terms`.

  φ in ✱95·11, ·12 and ·14 stands for a function of a relation, and has the premise that identical relations have
  equivalent φ, as ψ has in ✱71·32.
  Without it none of the three is a theorem for every Lean function φ (`not_qthm_star95_11_without_ext`,
  `not_qthm_star95_12_without_ext`, `not_qthm_star95_14_without_ext`).

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In D'ṡ'(P ✱ Q)'R the inner description has the scope of ✱30·02 (`QF.symFnVia`). "Hp
  ✱95·304" and the like are written out in Lean.

  Brackets. S̆ | S | S' | N | T' | T | T̆ and the like are grouped from the left.

  The false propositions. Eight of the 58 are false in the print and are mended here as the second edition has them:
  ✱95·37 (`check_star95_37_as_printed`), ✱95·411 (`check_star95_411_as_printed`), ✱95·42, ·43, ·431, ·44 and ·45, which
  lean on ✱95·411, and ✱95·62. The last six can fail only where some type is infinite, which PM does not assert. Both
  checks ask for a relation P with D'P ⊂ ᗡ'P and a member of B⃗'P̆. In `check_star95_42_to_45_as_printed` P is many-one,
  a is a member of B⃗'P̆, b and c are two different things of the type of Q, and P, a, b and c are given. In
  `check_star95_62_as_printed` P is one-one. In ✱95·46 a sign is mended without which its hypothesis cannot be met; the
  same hypothesis stands in ✱95·47, ·471, ·51 and ·511. In a finite type D'P ⊂ ᗡ'P and P ∈ Cls → 1 give D'P = ᗡ'P, so
  that B⃗'P̆ is null and most of ✱95·36 to ✱95·62 says nothing.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The formulas are those of the print but for these. Lines (4) and (5) of the Dem.
  of ✱95·7 and line (1) of that of ✱95·302 have a wrong letter in the print.
  Every line of the Dem.s was also read, once, for a line that is false or needs a hypothesis that is not printed.
  Beside those lines and the Dem.s of the propositions that are false as printed none was found; the docstrings of
  ✱95·1, ✱95·3 and ✱95·6 name smaller wants of the Dem.s. No program tried the lines.

  The ledger `data/star95_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q95_1` is ✱95·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k l : Arg}
/-- ✱95·01 `(P ✱ Q) = sg'{(P ‖ Q)_✱}` Dft [✱95] (p. 627). P relates things of a kind k and Q things of a kind l, and P ‖
    Q relates relations of k to l. sg'T is T⃗ (✱32·23), and `check_star95_01` says so of this one: P ✱ Q is the relation
    that relates to R the class of the M to which R leads by P ‖ Q, itself among them. (P ✱ Q)'R is a description. -/
@[reducible] def symEqui (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) : Sym V (.rel (.cls (.rel k l)) (.rel k l)) :=
  symReferents (symAncestral (symPar P Q))
end QF
/-- `P ∗ₖ Q`, PM's (P ✱ Q) (✱95·01), a temporary definition (Dft) for ✱95 -/
scoped infix:72 " ∗ₖ " => QF.symEqui
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## ✱95·1 to ✱95·24: the class (P ✱ Q)'R -/
/-- P ✱ Q is sg'{(P ‖ Q)_✱}, as ✱95·01 has it. -/
theorem check_star95_01 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (symDesc (𝐬𝐠ₖ ʻₖ ((P ‖ₖ Q : Sym V (.rel (.rel k l) (.rel k l)))✱ₖ)) fun T => P ∗ₖ Q =ₖ T) :=
  (qrelSagitta.is (qgivenAncestral _)).eqR .id ((Arg.isKind _).reflX (qkfunSagitta.1 _))
/-- M ∈ (P ✱ Q)'R . ≡ . M(P ‖ Q)_✱R, for any P, Q, R and M: each member asserts that some φ! gives R. -/
theorem qequiAt [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (R M : Sym V (.rel k l)) :
    QThm S (iff (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symHolds M (P ‖ₖ Q)✱ₖ R)) :=
  qiffOfBoth (qsyl (Kind.descE _) (qfnGiven (P ∗ₖ Q) R)) (qholdsRight _ _ _)
    (qimpIffTransR ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder (QL.t2_08 _) (qextMemCls M)) (qmemReferents (P ‖ₖ Q)✱ₖ M R))
/-- Induction in (P ✱ Q)'R under H: φM under H from M ∈ (P ✱ Q)'R and φR under H, if φN implies φ(P | N | Q) under H at
    every value N. -/
theorem qequiInd [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    {φ : Sym V (.rel k l) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k l)) φ)
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (s : ∀ ν, QThm S (imp (QF.and H (φ (Arg.app (.rel k l) ν))) (φ (P ❘ₖ Arg.app (.rel k l) ν ❘ₖ Q))))
    (a : QThm S (imp H (φ R))) : QThm S (imp H (φ M)) :=
  qancIndBack hφ (qsyl h (qiffMp (qequiAt P Q R M))) (fun ν _ => qextPut hφ (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    ((qrelPar P Q).half _ _)) (qsyl (qandMono (QL.t2_08 _) (QL.t3_26 _ _)) (s ν))) a
/-- R ∈ (P ✱ Q)'R under H, if H implies that some φ! gives R. -/
theorem qequiSelf [Reducibility S] {H : QF V} (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) {R : Sym V (.rel k l)}
    (hR : QThm S (imp H (symGiven R))) : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => R ∈ₖ lam)) :=
  qsyl hR (qsyl (qancSelf (qfieldAll (qrelPar P Q) R)) (qiffMpr (qequiAt P Q R R)))
/-- ✱95·1 `⊢ :: M ∈ (P ✱ Q)'R . ≡ :. R ∈ μ : N ∈ μ . ⊃_N . P | N | Q ∈ μ : ⊃_μ . M ∈ μ`. PM's Dem. M ∈ (P ✱ Q)'R is M(P
    ‖ Q)_✱R (`qequiAt`), and then ✱90·11 and ✱43·302. The Dem. cites ✱90·111, where ✱90·11 is meant; the second edition
    has that (p. 597). R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star95_1_without_given`). -/
theorem q95_1 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (M : Sym V (.rel k l))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symAll fun μ => imp (QF.and (R ∈ₖ μ)
      (symAll fun N => imp (N ∈ₖ μ) (P ❘ₖ N ❘ₖ Q ∈ₖ μ))) (M ∈ₖ μ))) :=
  have c := fun μ => qherFun (qrelPar (S := S) P Q) μ
  have a := q90_11 (S := S) (P ‖ₖ Q) M hR
  have f := qrelPar (S := S) P Q
  qiffTrans (qequiAt P Q R M) (qiffTrans a (qiffTrans (qiffI (QL.t3_27 _ _) (qcomp (qsyl (qsyl (qancestralGiven (P ‖ₖ Q)
      R M (qput hR) (QL.t2_08 _)) (qfieldAll f M)) (qiffMpr (qinField _ M))) (QL.t2_08 _)))
    (q10_11_271 fun m => QThm.mp (qiffTrans (qandCongrL _ (c (Arg.app _ m))) (QL.t4_3 _ _)) (QL.t4_84 _ _ _))))
/-- ✱95·11 `⊢ :. φR : φN . ⊃_N . φ(P | N | Q) : ⊃ : M ∈ (P ✱ Q)'R . ⊃_M . φM`. By the lemma of induction for (P ✱ Q)'R
    (`qequiInd`), which is ✱95·1 at N̂(φN). φ has the premise that identical things have equivalent φ, which PM does not
    print (`not_qthm_star95_11_without_ext`). -/
theorem q95_11 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {φ : Sym V (.rel k l) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k l)) φ) :
    QThm S (imp (QF.and (φ R) (symAll fun N => imp (φ N) (φ (P ❘ₖ N ❘ₖ Q)))) (symAll fun M => imp
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (φ M))) :=
  have h := QL.t3_27 (S := S) (φ R) (symAll fun N => imp (φ N) (φ (P ❘ₖ N ❘ₖ Q)))
  q10_11_21 fun _ => qded (qequiInd hφ (QL.t3_27 _ _) (fun ν => qimpMpH (QL.t3_27 _ _) (qweak (qweak (qsyl h
    (q10_1 (fun ν => imp (φ (Arg.app (.rel k l) ν)) (φ (P ❘ₖ Arg.app (.rel k l) ν ❘ₖ Q))) ν)))))
    (qweak (QL.t3_26 _ _)))
/-- ✱95·12 `⊢ :. M ∈ (P ✱ Q)'R . ⊃_M . φ(P | M | Q) : ⊃ : N ∈ (P ✱ Q)'R − ι'R . ⊃_N . φN`. PM's Dem. N is R, or N = P |
    M | Q for a member M (`qancFirst`), for ✱90·311 and ✱37·63. φ has the premise that identical things have equivalent
    φ, which PM does not print (`not_qthm_star95_12_without_ext`). -/
theorem q95_12 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {φ : Sym V (.rel k l) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k l)) φ) :
    QThm S (imp (symAll fun M => imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (φ (P ❘ₖ M ❘ₖ Q)))
      (symAll fun N => imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => symDesc (ιₖ ʻₖ R) fun κ => N ∈ₖ lam −ₖ κ)
      (φ N))) :=
  let G := fun M : Sym V (.rel k l) => symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam
  let A := symAll fun M => imp (G M) (φ (P ❘ₖ M ❘ₖ Q))
  q10_11_21 fun ν =>
    let N := Arg.app (V := V) (.rel k l) ν
    let B := symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => symDesc (ιₖ ʻₖ R) fun κ => N ∈ₖ lam −ₖ κ
    have h := QL.t3_27 (S := S) A B
    have m := qsyl h (qdescMono (G' := fun lam => N ∈ₖ lam) _ fun _ =>
      qdescOut _ fun _ => qmeetL (QL.t2_08 _))
    have u := qsyl h (qdescOut (C := symDesc (ιₖ ʻₖ R) fun κ => N ∼∈ₖ κ) _ fun _ =>
      qdescMono _ fun _ => qlessNot (QL.t2_08 _))
    have n := qmpIff u (qiotaUnder (qsyl u (qiotaGiven _ _)) (qextNeg (qextMemCls N)))
    qded (qrJoinOut (qrEqTake (qput (qancFirst _)) (qsyl m (qiffMp (qequiAt P Q R N))))
      (qclash (qsyl (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (q50_1 N R))) (qiffMpr (qmemUnit N R))) (qweak n))
      (qprodOut (QL.t3_27 _ _) fun μ =>
        qextPut hφ (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) ((qrelPar P Q).half _ _))
          (qimpMpH (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMpr (qequiAt P Q R _)))
            (qweak (qweak (qweak (q10_1 (fun μ => imp (G (Arg.app _ μ)) (φ (P ❘ₖ Arg.app _ μ ❘ₖ Q))) μ)))))))
/-- ✱95·13 `⊢ . R ∈ (P ✱ Q)'R` [✱95·1] The hint. R is given, and so in C'(P ‖ Q) (`qequiSelf`). R has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star95_13_without_given`). -/
theorem q95_13 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => R ∈ₖ lam) :=
  QThm.mp hR (qequiSelf P Q (QL.t2_08 _))
/-- P | M | Q ∈ (P ✱ Q)'R under H, from M ∈ (P ✱ Q)'R under H (✱95·132). -/
theorem qequiStep [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ M ❘ₖ Q ∈ₖ lam)) :=
  have h' := qsyl h (qiffMp (qequiAt P Q R M))
  qsyl (qancStepBack (qsyl (qsyl h' (qholdsLeft _ _ _)) ((qrelPar P Q).here M)) h') (qiffMpr (qequiAt P Q R _))
/-- ✱95·131 `⊢ . P | R | Q ∈ (P ✱ Q)'R`. PM's Dem. By ✱95·13 and one step (`qequiStep`). R has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star95_131_without_given`). -/
theorem q95_131 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ R ❘ₖ Q ∈ₖ lam) :=
  QThm.mp hR (qequiStep (qequiSelf P Q (QL.t2_08 _)))
/-- ✱95·132 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . P | M | Q ∈ (P ✱ Q)'R` [✱90·172 P ‖ Q/R . ✱43·102] The hint (`qequiStep`). -/
theorem q95_132 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ M ❘ₖ
      Q ∈ₖ lam)) :=
  qequiStep (QL.t2_08 _)
/-- ✱95·14 `⊢ :. φR : N ∈ (P ✱ Q)'R . φN . ⊃_N . φ(P | N | Q) : ⊃ : M ∈ (P ✱ Q)'R . ⊃_M . φM`. By the lemma of ✱95·11
    for N ∈ (P ✱ Q)'R . φN (`qequiInd`). φ has the premise that identical things have equivalent φ, which PM does not
    print (`not_qthm_star95_14_without_ext`). -/
theorem q95_14 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {φ : Sym V (.rel k l) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k l)) φ) :
    QThm S (imp (QF.and (φ R) (symAll fun N => imp (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => N ∈ₖ lam)
      (φ N)) (φ (P ❘ₖ N ❘ₖ Q)))) (symAll fun M => imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (φ M))) :=
  let M := fun N : Sym V (.rel k l) => symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => N ∈ₖ lam
  q10_11_21 fun _ => qded (qsyl (qequiInd (φ := fun N => QF.and (M N) (φ N)) (Kind.ext_and (qextMemDesc _) hφ)
    (QL.t3_27 _ _)
      (fun ν => qcomp (qequiStep (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qimpMpH (QL.t3_27 _ _) (qweak (qweak
        (qsyl (QL.t3_27 _ _) (q10_1 (fun ν => imp (QF.and (M (Arg.app (.rel k l) ν)) (φ (Arg.app (.rel k l) ν)))
          (φ (P ❘ₖ Arg.app (.rel k l) ν ❘ₖ Q))) ν))))))
      (qcomp (qequiSelf P Q (qsyl (QL.t3_27 _ _) (qsyl (Kind.descE _) (qfnGiven (P ∗ₖ Q) R)))) (qweak (QL.t3_26 _
        _)))) (QL.t3_27 _ _))
/-- If H gives T and U with AT, BU, T | R = R and R | U = R and M ∈ (P ✱ Q)'R, and the extensional A and B are
    closed under P | and | Q respectively, then under H, M = X | R | Y for some AX and BY. -/
theorem qequiFactors [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q U : Sym V (.rel l l)}
    {R M : Sym V (.rel k l)} {A : Sym V (.rel k k) → QF V} {B : Sym V (.rel l l) → QF V}
    (hA : Kind.Ext S (Arg.el (.rel k k)) A) (hB : Kind.Ext S (Arg.el (.rel l l)) B)
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (a : ∀ X, QThm S (imp (A X) (A (P ❘ₖ X)))) (b : ∀ Y, QThm S (imp (B Y) (B (Y ❘ₖ Q))))
    (gT : QThm S (symGiven T)) (gU : QThm S (symGiven U))
    (t : QThm S (imp H (A T))) (u : QThm S (imp H (B U)))
    (e : QThm S (imp H (T ❘ₖ R =ₖ R))) (f : QThm S (imp H (R ❘ₖ U =ₖ R))) :
    QThm S (imp H (symEx fun X => symEx fun Y => QF.and (QF.and (A X) (B Y)) (M =ₖ X ❘ₖ R ❘ₖ Y))) :=
  let G := fun (N : Sym V (.rel k l)) X Y => QF.and (QF.and (A X) (B Y)) (N =ₖ X ❘ₖ R ❘ₖ Y)
  have make : ∀ {K N X Y}, QThm S (symGiven X) → QThm S (symGiven Y) → QThm S (imp K (A X)) →
      QThm S (imp K (B Y)) → QThm S (imp K (N =ₖ X ❘ₖ R ❘ₖ Y)) →
      QThm S (imp K (symEx fun X => symEx (G N X))) := fun {_ N X _} gx gy ax by' eq =>
    qexIn (G := fun X => symEx (G N X)) (Kind.ext_ex fun _ =>
      Kind.ext_and (Kind.ext_and hA (Kind.ext_const _))
        ((KMap.comp (qmapProdR _) (qmapProdR R)).ext (Kind.ext_eqR (Arg.isKind _) _))) (qput gx)
      (qexIn (G := G N X) (Kind.ext_and (Kind.ext_and (Kind.ext_const _) hB)
        ((qmapProdL _).ext (Kind.ext_eqR (Arg.isKind _) _))) (qput gy) (qcomp (qcomp ax by') eq))
  qequiInd (φ := fun N => symEx fun X => symEx (G N X))
    (Kind.ext_ex fun _ => Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_eqL (Arg.isKind _) _))
    h (fun _ => qexOut (QL.t3_27 _ _) fun _ => qexOut (QL.t3_27 _ _) fun _ =>
      make (qgivenRProd _ _) (qgivenRProd _ _)
        (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t3_26 _ _)) (a _))
        (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _)) (b _))
        (qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) ((qrelPar P Q).1.2 _ _))
          (qput (qfactorAssoc P _ R _ Q))))
    (make gT gU t u (qsyl (qeqTransUnder (qsyl e (qmapProdR U _ _)) f) ((Arg.isKind _).symm _ _)))
/-- For a given P, X ∈ Pot'P ∪ ι'I just when X ∈ Pot'P or X = I. -/
theorem qfactorCases [Reducibility S] {P : Sym V (.rel k k)} (g : QThm S (symGiven P)) (X : Sym V (.rel k k)) :
    QThm S (iff (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => X ∈ₖ lam ∪ₖ κ)
      (.or (symPot P fun lam => X ∈ₖ lam) (X =ₖ 𝐈ₖ))) :=
  qiffTrans ((qpotIs g).at2 (qrelIota.is qgivenIdent) (G := fun lam κ => X ∈ₖ lam ∪ₖ κ)
      (fun κ => (qmapUnionL κ).ext (qextMemCls X)) fun lam => (qmapUnionR lam).ext (qextMemCls X))
    (qiffTrans (qsym22_34 _ _ X) (qorCongr (qiffSymm ((qpotIs g).at (qextMemCls X))) (qmemUnit X 𝐈ₖ)))
/-- Membership in Pot'P ∪ ι'I is extensional in the member. -/
theorem qextFactor [Reducibility S] (P : Sym V (.rel k k)) :
    Kind.Ext S (Arg.el (.rel k k)) fun X => symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => X ∈ₖ lam ∪ₖ κ :=
  Kind.ext_desc (F := fun lam X => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => X ∈ₖ lam ∪ₖ κ) (P₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun _ =>
    Kind.ext_desc (F := fun κ X => X ∈ₖ _ ∪ₖ κ) _ fun _ => qextMem _
/-- I ∈ Pot'P ∪ ι'I for a given P. -/
theorem qfactorBase [Reducibility S] {P : Sym V (.rel k k)} (g : QThm S (symGiven P)) :
    QThm S (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => 𝐈ₖ ∈ₖ lam ∪ₖ κ) :=
  QThm.mp ((Arg.isKind _).reflX qgivenIdent) (qsyl (qorIn _ _) (qiffMpr (qfactorCases g _)))
/-- For given P, X ∈ Pot'P ∪ ι'I implies P | X and X | P both belong to Pot'P ∪ ι'I. -/
theorem qfactorStep [Reducibility S] {P : Sym V (.rel k k)} (g : QThm S (symGiven P)) (X : Sym V (.rel k k)) :
    QThm S (imp (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => X ∈ₖ lam ∪ₖ κ)
      (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => P ❘ₖ X ∈ₖ lam ∪ₖ κ)) ∧
    QThm S (imp (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => X ∈ₖ lam ∪ₖ κ)
      (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => X ❘ₖ P ∈ₖ lam ∪ₖ κ)) :=
  have h := qiffMp (qfactorCases g X)
  have p := q91_351 g
  have put := fun Y => qsyl (QL.t2_2 _ _) (qiffMpr (qfactorCases g Y))
  ⟨qsyl (qorOut h (qsyl (qsyl (QL.t3_27 _ _) (q91_36 P X)) (QL.t3_27 _ _))
    (qextPut (qextMemDesc _) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdL P _ _))
      (qput (qprodIdentREq g))) (qput p))) (put _),
   qsyl (qorOut h (qsyl (QL.t3_27 _ _) (q91_282 P X))
    (qextPut (qextMemDesc _) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdR P _ _))
      (qput (qprodIdentLEq g))) (qput p))) (put _)⟩
/-- ✱95·21 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Pot'P ∪ ι'I . T ∈ Pot'Q ∪ ι'I . M = S | R | T`. PM's Dem., in which
    the print has Q' for T' at the end of line (2) (p. 628; the authors' errata correct it, and `check_star95_21_line_2`
    in PM/AsPrinted90.lean refutes the line). The induction is `qequiInd`, for ✱95·11, with ✱91·351·36 for the step. P
    and Q have the premise that some φ! gives each, which PM does not print (`not_qthm_star95_21_without_given_P`,
    `not_qthm_star95_21_without_given_Q`). -/
theorem q95_21 [Reducibility S] (R : Sym V (.rel k l)) (M : Sym V (.rel k l))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) {Q : Sym V (.rel l l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symEx fun T => symEx fun U => QF.and
      (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => T ∈ₖ lam ∪ₖ κ) (symPot Q fun lam => symDesc
      (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) :=
  have h := QL.t2_08 (S := S) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  have i := qfactorIdent (qsyl h (qsyl (Kind.descE _) (qfnGiven (P ∗ₖ Q) R)))
  qequiFactors (qextFactor P) (qextFactor Q) h (fun X => (qfactorStep hP X).1) (fun Y => (qfactorStep hQ Y).2)
    qgivenIdent qgivenIdent (qput (qfactorBase hP)) (qput (qfactorBase hQ)) i.1 i.2
/-- ✱95·211 `⊢ : ᗡ'R ⊂ C'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Pot'P ∪ ι'I . T ∈ Potid'Q . M = S | R | T`. By the
    induction of ✱95·21 from the start, with I ↾ C'Q for the factor on the right, R | (I ↾ C'Q) being R by ✱50·62. PM
    takes it from ✱95·21 and exchanges I for I ↾ C'Q by ✱91·23. P has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star95_211_without_given`). -/
theorem q95_211 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (M : Sym V (.rel k l))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symEx fun T => symEx fun U => QF.and
      (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => T ∈ₖ lam ∪ₖ κ)
      (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T ❘ₖ R ❘ₖ U))) :=
  have h := QL.t3_26 (S := S) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  have g := qsyl h (qdescOut _ fun _ => qfieldGiven Q _)
  qequiFactors (A := fun X => symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => X ∈ₖ lam ∪ₖ κ)
    (B := fun Y => symPotid Q fun lam => Y ∈ₖ lam) (qextFactor P) (qextMemDesc _) (QL.t3_27 _ _)
    (fun X => (qfactorStep hP X).1) (fun Y => qpotToId (q91_28 Q Y)) qgivenIdent (qkfunLimIdent.1 _)
    (qput (qfactorBase hP)) (qgenZero g) (qfactorIdent (qsyl h (qcdomGiven R _))).1
    (qsyl (qsyl h (qdescMono _ fun _ => qsubFieldClass (QL.t2_08 _))) (q50_62 R _))
/-- ✱95·212 `⊢ : D'R ⊂ C'P . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Potid'P . T ∈ Pot'Q ∪ ι'I . M = S | R | T` [Proof as in
    ✱95·211] As ✱95·211, with ✱50·63 on the left. Q has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star95_212_without_given`). -/
theorem q95_212 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (M : Sym V (.rel k l))
    {Q : Sym V (.rel l l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symEx fun T => symEx fun U => QF.and
      (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPot Q fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ
      κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) :=
  have h := QL.t3_26 (S := S) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  have g := qsyl h (qdescOut _ fun _ => qfieldGiven P _)
  qequiFactors (A := fun X => symPotid P fun lam => X ∈ₖ lam)
    (B := fun Y => symPot Q fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => Y ∈ₖ lam ∪ₖ κ)
    (qextMemDesc _) (qextFactor Q) (QL.t3_27 _ _)
    (fun X => qextPut (qextMemDesc _) (q91_3 P X) (qpotToId (q91_28 P X))) (fun Y => (qfactorStep hQ Y).2)
    (qkfunLimIdent.1 _) qgivenIdent (qgenZero g) (qput (qfactorBase hQ))
    (qsyl (qsyl h (qdescMono _ fun _ => qsubFieldClass (QL.t2_08 _))) (q50_63 R _))
    (qfactorIdent (qsyl h (qdomGiven R _))).2
/-- ✱95·22 `⊢ : D'R ⊂ C'P . ᗡ'R ⊂ C'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Potid'P . T ∈ Potid'Q . M = S | R | T` [Proof
    as in ✱95·211] The induction of ✱95·21 with I ↾ C'P and I ↾ C'Q from the start, by ✱50·62·63. -/
theorem q95_22 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => M ∈ₖ lam)) (symEx fun T => symEx fun U => QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T ❘ₖ R ❘ₖ U))) :=
  have h := QL.t3_26 (S := S) (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  have d := qsyl h (QL.t3_26 _ _)
  have c := qsyl h (QL.t3_27 _ _)
  qequiFactors (A := fun X => symPotid P fun lam => X ∈ₖ lam) (B := fun Y => symPotid Q fun lam => Y ∈ₖ lam)
    (qextMemDesc _) (qextMemDesc _) (QL.t3_27 _ _)
    (fun X => qextPut (qextMemDesc _) (q91_3 P X) (qpotToId (q91_28 P X))) (fun Y => qpotToId (q91_28 Q Y))
    (qkfunLimIdent.1 _) (qkfunLimIdent.1 _)
    (qgenZero (qsyl d (qdescOut _ fun _ => qfieldGiven P _)))
    (qgenZero (qsyl c (qdescOut _ fun _ => qfieldGiven Q _)))
    (qsyl (qsyl d (qdescMono _ fun _ => qsubFieldClass (QL.t2_08 _))) (q50_63 R _))
    (qsyl (qsyl c (qdescMono _ fun _ => qsubFieldClass (QL.t2_08 _))) (q50_62 R _))
/-- ✱95·221 `⊢ : T ∈ Pot'Q . ⊃ . (∃S) . S ∈ Pot'P . S | R | T ∈ (P ✱ Q)'R`. PM's Dem. The induction is `qtsInd`, with
    ✱91·351·36. R and P have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star95_221_without_given_R`, `not_qthm_star95_221_without_given_P`). -/
theorem q95_221 [Reducibility S] (Q : Sym V (.rel l l)) (U : Sym V (.rel l l))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (imp (symPot Q fun lam => U ∈ₖ lam) (symEx fun T => QF.and (symPot P fun lam => T ∈ₖ lam)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) :=
  let G := fun (Y : Sym V (.rel l l)) (X : Sym V (.rel k k)) => QF.and (symPot P fun lam => X ∈ₖ lam)
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => X ❘ₖ R ❘ₖ Y ∈ₖ lam)
  have e : ∀ Y, Kind.Ext S (Arg.el (.rel k k)) (G Y) := fun Y =>
    Kind.ext_and (qextMemDesc _) ((KMap.comp (qmapProdR Y) (qmapProdR R)).ext (qextMemDesc _))
  qtsInd (φ := fun Y => symEx (G Y))
    (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) ((qmapProdL _).ext (qextMemDesc _)))
    (qpotOut (QL.t2_08 _))
    (fun υ => qexOut (QL.t3_27 _ _) fun τ =>
      let X := Arg.app (V := V) (.rel k k) τ
      let Y := Arg.app (V := V) (.rel l l) υ
      qexIn (G := G (Y ❘ₖ Q)) (e _) (qput (qgivenRProd P X))
        (qcomp (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_36 P X)) (QL.t3_27 _ _))
          (qextGet (qextMemDesc _) (qput (qfactorAssoc P X R Y Q))
            (qequiStep (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
    (qexIn (G := G Q) (e Q) (qput hP) (qcomp (qput (q91_351 hP))
      (qequiStep (qequiSelf P Q (qput hR)))))
/-- ✱95·222 `⊢ : S ∈ Pot'P . ⊃ . (∃T) . T ∈ Pot'Q . S | R | T ∈ (P ✱ Q)'R` [Proof as in ✱95·221] As ✱95·221, with
    ✱91·282. R and Q have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star95_222_without_given_R`, `not_qthm_star95_222_without_given_Q`). -/
theorem q95_222 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {Q : Sym V (.rel l l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (symPot P fun lam => T ∈ₖ lam) (symEx fun U => QF.and (symPot Q fun lam => U ∈ₖ lam)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) :=
  let G := fun (X : Sym V (.rel k k)) (Y : Sym V (.rel l l)) => QF.and (symPot Q fun lam => Y ∈ₖ lam)
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => X ❘ₖ R ❘ₖ Y ∈ₖ lam)
  have e : ∀ X, Kind.Ext S (Arg.el (.rel l l)) (G X) := fun _ =>
    Kind.ext_and (qextMemDesc _) ((qmapProdL _).ext (qextMemDesc _))
  have h := QL.t2_08 (S := S) (symPot P fun lam => T ∈ₖ lam)
  have r := (Arg.isKind _).reflX (qgivenRProd (S := S) P P)
  have s := qtsInd (φ := fun X => symHolds X P₍ₛₜ₎ₖ P) (qextHoldsL _ _) (qpotOut h)
    (fun _ => qextGet (G := fun X => symHolds X P₍ₛₜ₎ₖ P) (qextHoldsL _ _)
      (qstCommute (QL.t3_27 _ _) (qput r) (qput r)) (qsyl (QL.t3_27 _ _) (q91_201 P P _)))
    (qancSelf (qsyl (qsyl h (qpotGiven P _)) (qfieldAll (qrelProdL P) _)))
  qstInd (φ := fun X => symEx (G X)) (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _)
    ((KMap.comp (qmapProdR _) (qmapProdR R)).ext (qextMemDesc _))) s
    (fun τ => qexOut (QL.t3_27 _ _) fun υ =>
      let X := Arg.app (V := V) (.rel k k) τ
      let Y := Arg.app (V := V) (.rel l l) υ
      qexIn (G := G (P ❘ₖ X)) (e _) (qput (qgivenRProd Y Q))
        (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_282 Q Y))
          (qextGet (qextMemDesc _) (qput (qfactorAssoc P X R Y Q))
            (qequiStep (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
    (qexIn (G := G P) (e P) (qput hQ) (qcomp (qput (q91_351 hQ))
      (qequiStep (qequiSelf P Q (qput hR)))))
/-- ✱95·23 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . M(P_st | Q_ts)R`. PM's Dem. By ✱43·202 and ✱94·64. -/
theorem q95_23 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symHolds M (P₍ₛₜ₎ₖ ❘ₖ Q₍ₜₛ₎ₖ) R)) :=
  have e := QThm.mp (q43_202 (S := S) Q P) (QL.t3_26 _ _)
  qrSubTake (qput (QThm.mp (qsymEqSymm e) (q94_64 _ _))) (qiffMp (qequiAt P Q R M))
/-- ✱95·24 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . M(Q_ts | P_st)R` [Proof as in ✱95·23] As ✱95·23, with ✱90·18 for the converse order
    of the factors. -/
theorem q95_24 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symHolds M (Q₍ₜₛ₎ₖ ❘ₖ P₍ₛₜ₎ₖ) R)) :=
  have e := QThm.mp (q43_202 (S := S) Q P) (QL.t3_26 _ _)
  have s := QThm.mp (qsymEqSymm e) (qrSubOf fun _ _ => qrEqTake (QL.t3_26 _ _) (QL.t3_27 _ _))
  qrSubTake (qput (QThm.mp e (q94_64 _ _)))
    (qrSubTake (qput (QThm.mp s (q90_18 _ _))) (qiffMp (qequiAt P Q R M)))

/-! ## ✱95·3 to ✱95·383: domains of the members -/
/-- ✱95·3 `⊢ :. ∃̇!R . ᗡ'Q ⊂ D'Q . ᗡ'R ⊂ D'Q . ⊃ : T ∈ Potid'Q . ⊃ . ∃̇!R | T`. D'T is D'Q by ✱92·142, so that ᗡ'R is in
    D'T and D'(R | T) is D'R (`qdomOverAny`). PM has two cases, T = I ↾ C'Q and T ∈ Pot'Q. Line (2) of the Dem. speaks
    of T where R | T is asked for. -/
theorem q95_3 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (∃̇!ₖ R) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (symPotid Q fun lam => U ∈ₖ lam)
      (∃̇!ₖ (R ❘ₖ U)))) :=
  let A := symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let B := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  have h := QL.t3_27 (S := S) (QF.and (QF.and (∃̇!ₖ R) A) B) (symPotid Q fun lam => U ∈ₖ lam)
  have r := qsyl (QL.t3_26 (S := S) (QF.and (QF.and (∃̇!ₖ R) A) B) (symPotid Q fun lam => U ∈ₖ lam))
    (QL.t3_26 _ _)
  have d := qmpIff (qsyl (qcomp (qsyl r (QL.t3_27 _ _)) h) (q92_142 Q U))
    (qrelDom.at2Under qrelDom (qsyl (qpotidOut h) (qholdsLeft _ _ _)) (qsyl h (qpotidGiven Q _))
      (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  have s := qsubTrans (qfactorCdomSub (qweak (QL.t3_27 (QF.and (∃̇!ₖ R) A) B))) (qsubOfEq (qturnUnder d))
  qded (qsyl (qextPut qextNonempty (qdomOverAny R U s)
    (qsyl (qsyl r (QL.t3_26 _ _)) (qiffMpr (qexDom R)))) (qiffMp (qexDom _)))
/-- ✱95·301 `⊢ :. ∃̇!R . D'P ⊂ ᗡ'P . D'R ⊂ ᗡ'P . ⊃ : S ∈ Potid'P . ⊃ . ∃̇!S | R` [Proof as in ✱95·3] As ✱95·3, by
    ✱92·143 on the other side. -/
theorem q95_301 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (∃̇!ₖ R) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (imp (symPotid P fun lam => T ∈ₖ lam)
      (∃̇!ₖ (T ❘ₖ R)))) :=
  let A := symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let B := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  have h := QL.t3_27 (S := S) (QF.and (QF.and (∃̇!ₖ R) A) B) (symPotid P fun lam => T ∈ₖ lam)
  have r := qsyl (QL.t3_26 (S := S) (QF.and (QF.and (∃̇!ₖ R) A) B) (symPotid P fun lam => T ∈ₖ lam))
    (QL.t3_26 _ _)
  have d := qmpIff (qsyl (qcomp (qsyl r (QL.t3_27 _ _)) h) (q92_143 P T))
    (qrelCdom.at2Under qrelCdom (qsyl (qpotidOut h) (qholdsLeft _ _ _)) (qsyl h (qpotidGiven P _))
      (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  have s := qsubTrans (qfactorDomSub (qweak (QL.t3_27 (QF.and (∃̇!ₖ R) A) B))) (qsubOfEq (qturnUnder d))
  qded (qsyl (qextPut qextNonempty (qcdomOver T R s)
    (qsyl (qsyl r (QL.t3_26 _ _)) (qiffMpr (qexCdom R)))) (qiffMp (qexCdom _)))
/-- Under H, if ᗡ'Q ⊂ D'Q and U ∈ Potid'Q, then ᗡ'U ⊂ D'Q for the classes. -/
theorem qfactorRight [Reducibility S] {H : QF V} {Q U : Sym V (.rel l l)}
    (h : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam))) :
    QThm S (imp H (symCdomCls U ⊂ₖ symDomCls Q)) :=
  qsubTrans (qput (QThm.mp (qsym33_161 U) (QL.t3_27 _ _)))
    (qsubTrans (qpotidField u) (qsubOfEq (qfieldDomEq h)))
/-- ✱95·302 `⊢ :. ᗡ'Q ⊂ D'Q . ᗡ'R ⊂ D'Q . ⊃ : T ∈ Potid'Q . ⊃ . ᗡ'(R | T) ⊂ D'Q`. C'Q is D'Q, and ᗡ'T is in C'Q for
    every T of Potid'Q (`qpotidField`). So the line (1) of the Dem., which has ᗡ'Q for D'Q, is not needed. Line (1) of
    the Dem. (p. 629) has ᗡ'Q at the end in both editions, and is false: for Q = x ↓ y ⊍ y ↓ y, R = x ↓ x and T = I ↾
    C'Q the converse domain of R | T is ι'x (`check_star95_302_line_1`, PM/AsPrinted90.lean). It cites ✱91·271, which is
    about Pot'Q. Under Hp the line holds with D'Q.
    -/
theorem q95_302 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β) (symDesc (ᗡₖ ʻₖ R)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (symPotid Q fun lam => U ∈ₖ lam)
      (symDesc (ᗡₖ ʻₖ (R ❘ₖ U)) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))) :=
  let A := symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let B := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  have h := QL.t3_27 (S := S) (QF.and A B) (symPotid Q fun lam => U ∈ₖ lam)
  have s := qfactorRight (qweak (QL.t3_26 A B)) h
  qded (qmprIff (qsubTrans (qput (qfactorCdom R U)) s)
    (qrelCdom.at2Under qrelDom (qput (qgivenRProd R U)) (qsyl h (qpotidGiven Q _))
      (G := symSub) qextSubL qextSubR))
/-- Under H, if D'P ⊂ ᗡ'P and T ∈ Potid'P, then D'T ⊂ ᗡ'P for the classes. -/
theorem qfactorLeft [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)}
    (h : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symDomCls T ⊂ₖ symCdomCls P)) :=
  qsubTrans (qput (QThm.mp (qsym33_161 T) (QL.t3_26 _ _)))
    (qsubTrans (qpotidField t) (qsubOfEq (qfieldCdomEq h)))
/-- ✱95·303 `⊢ :. D'R ⊂ ᗡ'P . D'P ⊂ ᗡ'P . ⊃ : S ∈ Potid'P . ⊃ . D'(S | R) ⊂ ᗡ'P` [Proof as in ✱95·302] As ✱95·302, on
    the other side. What is said of the Dem. of ✱95·302 holds of this one too. -/
theorem q95_303 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (imp (symPotid P fun lam => T ∈ₖ lam)
      (symDesc (𝐃ₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))) :=
  let A := symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let B := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  have h := QL.t3_27 (S := S) (QF.and B A) (symPotid P fun lam => T ∈ₖ lam)
  have s := qfactorLeft (qweak (QL.t3_27 B A)) h
  qded (qmprIff (qsubTrans (qput (qprodDomIn T R)) s)
    (qrelDom.at2Under qrelCdom (qput (qgivenRProd T R)) (qsyl h (qpotidGiven P _))
      (G := symSub) qextSubL qextSubR))
/-- ✱95·304 `⊢ :. ᗡ'Q ⊂ D'Q . ᗡ'R ⊂ D'Q . D'P ⊂ ᗡ'P . D'R ⊂ ᗡ'P . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . ⊃ . D'(S | R | T) ⊂
    ᗡ'P . ᗡ'(S | R | T) ⊂ D'Q` [✱95·302·303 . ✱34·36] The hint. By the lemmas of ✱95·302 and ✱95·303 (`qfactorRight`,
    `qfactorLeft`) and ✱34·36. -/
theorem q95_304 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (imp (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam))
      (QF.and (symDesc (𝐃ₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))) :=
  let A := symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let B := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let C := symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let D := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let H := QF.and (QF.and (QF.and A B) C) D
  let E := QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam)
  have a := qsyl (QL.t3_26 (S := S) H E) (QL.t3_26 _ _)
  have b := QL.t3_27 (S := S) H E
  have t := qsyl b (QL.t3_26 _ _)
  have u := qsyl b (QL.t3_27 _ _)
  have d := qfactorLeft (qsyl a (QL.t3_27 _ _)) t
  have c := qfactorRight (qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_26 _ _)) u
  qded (qcomp (qmprIff (qsubTrans (qput (qprodDomIn _ U)) (qsubTrans (qput (qprodDomIn T R)) d))
    (qrelDom.at2Under qrelCdom (qput (qgivenRProd _ _)) (qsyl t (qpotidGiven P _)) (G := symSub) qextSubL qextSubR))
    (qmprIff (qsubTrans (qput (qfactorCdom _ U)) c)
      (qrelCdom.at2Under qrelDom (qput (qgivenRProd _ _)) (qsyl u (qpotidGiven Q _))
        (G := symSub) qextSubL qextSubR)))
/-- Under H, if D'R ⊂ ᗡ'P, ᗡ'R ⊂ D'Q and M ∈ (P ✱ Q)'R, then φM for extensional φ that holds under H of every
    T | R | U with T ∈ Potid'P and U ∈ Potid'Q. -/
theorem qequiApply [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)}
    {R M : Sym V (.rel k l)} {φ : Sym V (.rel k l) → QF V} (e : Kind.Ext S (Arg.el (.rel k l)) φ)
    (d : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (c : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (a : ∀ T U, QThm S (imp H (imp (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid Q fun lam => U ∈ₖ lam)) (φ (T ❘ₖ R ❘ₖ U))))) : QThm S (imp H (φ M)) :=
  have p := qsyl d (qdescOut _ fun _ => qcdomGiven P _)
  have q := qsyl c (qdescOut _ fun _ => qdomGiven Q _)
  have l := qmprIff (qsubTrans (qfactorDomSub d) (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _))))
    (qrelDom.at2Under qrelField (qsyl d (qdomGiven R _)) p (G := symSub) qextSubL qextSubR)
  have r := qmprIff (qsubTrans (qfactorCdomSub c) (qput (QThm.mp (qsym33_161 Q) (QL.t3_26 _ _))))
    (qrelCdom.at2Under qrelField (qsyl c (qcdomGiven R _)) q (G := symSub) qextSubL qextSubR)
  qexOut (qsyl (qcomp (qcomp l r) m) (q95_22 R P Q M)) fun τ => qexOut (QL.t3_27 _ _) fun υ =>
    qextPut e (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qimpMpH (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qweak (qweak (a (Arg.app _ τ) (Arg.app _ υ)))))
/-- ✱95·305 `⊢ :. Hp ✱95·304 . ⊃ : M ∈ (P ✱ Q)'R . ⊃ . D'M ⊂ ᗡ'P . ᗡ'M ⊂ D'Q` [✱95·304·22] The hint. ✱95·304·22. -/
theorem q95_305 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (QF.and (symDesc (𝐃ₖ ʻₖ M) fun α => symDesc (ᗡₖ ʻₖ P)
      fun β => α ⊂ₖ β) (symDesc (ᗡₖ ʻₖ M) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))) :=
  let A := symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let B := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let C := symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let D := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let H := QF.and (QF.and (QF.and A B) C) D
  have h := QL.t3_26 (S := S) H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  qded (qequiApply (φ := fun X => QF.and (symDesc (𝐃ₖ ʻₖ X) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)
    (symDesc (ᗡₖ ʻₖ X) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (Kind.ext_and (qextValue 𝐃ₖ _) (qextValue ᗡₖ _)) (qsyl h (QL.t3_27 _ _))
    (qsyl (qsyl (qsyl h (QL.t3_26 _ _)) (QL.t3_26 _ _)) (QL.t3_27 _ _)) (QL.t3_27 _ _)
    (fun X Y => qsyl h (q95_304 R P Q X Y)))
/-- ✱95·31 `⊢ :. Hp ✱95·304 . ∃̇!R . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . ⊃ . ∃̇!S | R | T`. By ✱95·301 and ✱95·3 in turn. PM
    has ✱92·142·143 and ✱34·361. -/
theorem q95_31 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (∃̇!ₖ R))
      (imp (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam)) (∃̇!ₖ (T ❘ₖ R ❘ₖ U)))) :=
  let A := symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let B := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let C := symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let D := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let H := QF.and (QF.and (QF.and A B) C) D
  let E := QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam)
  have h := QL.t3_26 (S := S) (QF.and H (∃̇!ₖ R)) E
  have z := QL.t3_27 (S := S) (QF.and H (∃̇!ₖ R)) E
  have n := qsyl h (QL.t3_27 _ _)
  have r := qsyl h (QL.t3_26 _ _)
  have s := qsyl r (QL.t3_26 _ _)
  have b := qsyl s (QL.t3_26 _ _)
  have u := qimpMpH (qsyl z (QL.t3_26 _ _))
    (qsyl (qcomp (qcomp n (qsyl s (QL.t3_27 _ _))) (qsyl r (QL.t3_27 _ _))) (q95_301 R P T))
  have c := qmprIff (qsubTrans (qput (qfactorCdom T R)) (qfactorCdomSub (qsyl b (QL.t3_27 _ _))))
    (qrelCdom.at2Under qrelDom (qput (qgivenRProd T R)) (qsyl (qsyl z (QL.t3_27 _ _)) (qpotidGiven Q _))
      (G := symSub) qextSubL qextSubR)
  qded (qimpMpH (qsyl z (QL.t3_27 _ _)) (qsyl (qcomp (qcomp u (qsyl b (QL.t3_26 _ _))) c)
    (q95_3 (T ❘ₖ R) Q U)))
/-- ✱95·32 `⊢ :. Hp ✱95·31 . ⊃ : M ∈ (P ✱ Q)'R . ⊃ . ∃̇!M` [✱95·31·22] The hint. ✱95·31·22. -/
theorem q95_32 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (∃̇!ₖ R))
      (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (∃̇!ₖ M))) :=
  let A := symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let B := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β
  let C := symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let D := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let H := QF.and (QF.and (QF.and A B) C) D
  have h := QL.t3_26 (S := S) (QF.and H (∃̇!ₖ R)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  have a := qsyl h (QL.t3_26 _ _)
  qded (qequiApply qextRNonempty (qsyl a (QL.t3_27 _ _))
    (qsyl (qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_26 _ _)) (QL.t3_27 _ _)) (QL.t3_27 _ _)
    (fun X Y => qsyl h (q95_31 R P Q X Y)))
/-- ✱95·33 `⊢ : ᗡ'R ⊂ B⃗'Q . ⊃ . ᗡ'(S | R | T) ⊂ T̆''B⃗'Q`. PM's Dem. ᗡ'(S | R) is in ᗡ'R for any S (`qfactorCdom`), and
    then ✱37·32·2. S may relate things of any type to those of R, and T those of R to things of any type. -/
theorem q95_33 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (T : Sym V (.rel m k))
    (U : Sym V (.rel l n)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ Ŭₖ ʻʻₖ β)) :=
  have h := QL.t2_08 (S := S) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)
  have g := qsyl h (qdescOut _ fun _ => qsyl (Kind.descE _) (qfnGiven 𝐁ₖ⃗ₖ Q))
  have a := qmpIff h (qrelCdom.at2Under qrelBeg (qsyl h (qcdomGiven R _)) g (G := symSub) qextSubL qextSubR)
  have s := qsubTrans (qsubOfEq (qput (qsym37_32c (T ❘ₖ R) U)))
    (qimgMono Ŭₖ (qsubTrans (qput (qfactorCdom T R)) a))
  qmprIff s (qrelCdom.at2Under qrelBeg (qput (qgivenRProd _ _)) g
    (G := fun α β => α ⊂ₖ Ŭₖ ʻʻₖ β) (fun _ => qextSubL _) fun _ => (qmapImg _).ext (qextSubR _))
/-- Under H, if ᗡ'R ⊂ B⃗'Q, then ᗡ'R ⊂ D'Q. -/
theorem qfactorBegRight [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {Q : Sym V (.rel l l)}
    (h : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) :=
  have g := qsyl h (qdescOut _ fun _ => qsyl (Kind.descE _) (qfnGiven 𝐁ₖ⃗ₖ Q))
  have r := qsyl h (qcdomGiven R _)
  have a := qmpIff h (qrelCdom.at2Under qrelBeg r g (G := symSub) qextSubL qextSubR)
  qmprIff (qsubTrans a (qput (q10_11 fun _ => qmeetL (QL.t2_08 _))))
    (qrelCdom.at2Under qrelDom r g (G := symSub) qextSubL qextSubR)
/-- ✱95·34 `⊢ : ᗡ'R ⊂ B⃗'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃T) . T ∈ Potid'Q . ᗡ'M ⊂ T̆''B⃗'Q` [✱95·33·211] By ✱95·33, and by the
    induction of ✱95·21 with I ↾ C'Q on the right only (`qequiFactors`), since no φ! need give P. PM has ✱95·211. -/
theorem q95_34 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symEx fun U => QF.and (symPotid Q fun lam => U ∈ₖ lam)
      (symDesc (ᗡₖ ʻₖ M) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ Ŭₖ ʻʻₖ β))) :=
  have h := QL.t3_26 (S := S) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  have c := qfactorBegRight h
  have g := qsyl c (qdescOut _ fun _ => qdomGiven Q _)
  have r := qsyl c (qcdomGiven R _)
  have s := qsubTrans (qfactorCdomSub c) (qput (QThm.mp (qsym33_161 Q) (QL.t3_26 _ _)))
  have a := qequiFactors (P := P) (M := M) (A := symGiven) (B := fun Y => symPotid Q fun lam => Y ∈ₖ lam)
    qextGiven (qextMemDesc _) (QL.t3_27 _ _) (fun X => qput (qgivenRProd P X)) (fun Y => qpotToId (q91_28 Q Y))
    qgivenIdent (qkfunLimIdent.1 _) (qput qgivenIdent) (qgenZero g) (qfactorIdent r).1
    (qsyl (qcdomPut r (qextSubL _) s) (q50_62 R _))
  let G := fun (X : Sym V (.rel k l)) (Y : Sym V (.rel l l)) =>
    symDesc (ᗡₖ ʻₖ X) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ Y̆ₖ ʻʻₖ β
  qexOut a fun τ => qexOut (QL.t3_27 _ _) fun υ =>
    let Y := Arg.app (V := V) (.rel l l) υ
    qsyl (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
      (qextPut (G := fun X => G X Y) (qextValue ᗡₖ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qweak (qweak (qsyl h (q95_33 R Q (Arg.app _ τ) Y))))))
      (q10_24 (fun σ => QF.and (symPotid Q fun lam => Arg.app _ σ ∈ₖ lam) (G M (Arg.app _ σ))) υ)
/-- ✱95·35 `⊢ : Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃α) . α ∈ gen'Q . ᗡ'M ⊂ α` [✱95·34 . ✱93·32] The hint.
    ✱95·34 and ✱93·32. -/
theorem q95_35 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symEx fun α => QF.and (α ∈ₖ 𝐠𝐞𝐧ʻQ)
      (symDesc (ᗡₖ ʻₖ M) fun β => β ⊂ₖ α))) :=
  have h := QL.t3_26 (S := S) (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  have a := qsyl (qcomp (qsyl h (QL.t3_27 _ _)) (QL.t3_27 _ _)) (q95_34 R P Q M)
  have m := qsyl (qiffMp (qequiAt P Q R M) (S := S)) (qholdsLeft _ _ _)
  qexOut a fun υ =>
    let Y := Arg.app (V := V) (.rel l l) υ
    let α := Y̆ₖ ʻʻₖ symBegCls Q
    let G := fun U : Sym V (.rel l l) => QF.and (symPotid Q fun lam => U ∈ₖ lam)
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ Ŭₖ ʻʻₖ β)
    have t := QL.t3_26 (S := S) (symPotid Q fun lam => Y ∈ₖ lam)
      (symDesc (ᗡₖ ʻₖ M) fun γ => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => γ ⊂ₖ Y̆ₖ ʻʻₖ β)
    have g := qsyl t (qpotidGiven Q _)
    have b := qmprIff (qeqSelf (qput (qsymGivenImg Y̆ₖ (symBegCls Q))))
      (qrelBeg.atUnder g ((qmapImg Y̆ₖ).ext (Kind.ext_eqR (Arg.isKind _) α)))
    have w := qsyl (qcomp t b) (q10_24 (fun σ => G (Arg.app _ σ)) υ)
    have c := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qrelCdom.at2Under qrelBeg (qweak (qsyl (QL.t3_27 _ _) m)) (qsyl (QL.t3_27 _ _) g)
        (G := fun γ β => γ ⊂ₖ Y̆ₖ ʻʻₖ β) (fun _ => qextSubL _) fun _ => (qmapImg _).ext (qextSubR _))
    qexIn (G := fun α => QF.and (α ∈ₖ 𝐠𝐞𝐧ʻQ) (symDesc (ᗡₖ ʻₖ M) fun β => β ⊂ₖ α))
      (Kind.ext_and (qextMem _) (Kind.ext_desc (F := fun β α => β ⊂ₖ α) _ fun _ => qextSubR _))
      (qput (qsymGivenImg Y̆ₖ (symBegCls Q)))
      (qcomp (qmprIff (qsyl (QL.t3_27 _ _) w) (qweak (qsyl (qsyl h (QL.t3_26 _ _)) (q93_32 Q α))))
        (qcdomPut (qweak (qsyl (QL.t3_27 _ _) m)) (qextSubL _) c))
/-- If U ∈ Potid'Q under H, then under H any extensional G of min⃗_Q'ᗡ'U is equivalent to G of its class. -/
theorem qfactorMin [Reducibility S] {H : QF V} {Q U : Sym V (.rel l l)}
    (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam))) {G : Sym V (.cls l) → QF V}
    (e : Kind.Ext S (Arg.el (.cls l)) G) :
    QThm S (imp H (iff (symDesc (symFnVia ((𝐦𝐢𝐧ₖ Q)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ U)) G)
      (G (symMinCls Q (symCdomCls U))))) :=
  qviaUnder (qrelMin Q) (qcdomPut (qsyl (qpotidOut u) (qholdsLeft _ _ _))
    (Kind.ext_eqL (Arg.isKind _) _) (qeqSelf (qput (qkfunCdom.1 U)))) e
/-- Under H, if Q ∈ 1 → Cls, ᗡ'R ⊂ B⃗'Q and U ∈ Potid'Q, then ᗡ'(T | R | U) ⊂ min⃗_Q'ᗡ'U for the classes. -/
theorem qfactorGeneration [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {Q U : Sym V (.rel l l)}
    (T : Sym V (.rel m k)) (h : QThm S (imp H (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))))
    (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam))) :
    QThm S (imp H (symCdomCls (T ❘ₖ R ❘ₖ U) ⊂ₖ symMinCls Q (symCdomCls U))) :=
  have g := qsyl u (qpotidGiven Q _)
  have a := qmpIff (qsyl (qsyl h (QL.t3_27 _ _)) (q95_33 R Q T U))
    (qrelCdom.at2Under qrelBeg (qput (qgivenRProd _ _)) g
      (G := fun α β => α ⊂ₖ Ŭₖ ʻʻₖ β) (fun _ => qextSubL _) fun _ => (qmapImg _).ext (qextSubR _))
  have b := qmpIff (qsyl (qcomp (qsyl h (QL.t3_26 _ _)) u) (q93_3 Q U))
    (qfactorMin u (G := fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ Ŭₖ ʻʻₖ β)
      (Kind.ext_desc (F := fun β α => α =ₖ Ŭₖ ʻʻₖ β) _ fun _ => Kind.ext_eqL (Arg.isKind _) _))
  have c := qmpIff b (qrelBeg.atUnder g ((qmapImg _).ext (Kind.ext_eqR (Arg.isKind _) _)))
  qsubTrans a (qsubOfEq (qturnUnder c))
/-- ✱95·351 `⊢ :. Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . ⊃ : T, T' ∈ Potid'Q . ∃!ᗡ'(S | R | T) ∩ ᗡ'(S' | R | T') . ⊃ . T = T'`. PM's
    Dem. By ✱95·33, ✱93·3 and ✱93·24. S and S' may relate things of any two types to those of R. -/
theorem q95_351 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (T : Sym V (.rel m k))
    (T' : Sym V (.rel n k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (symPotid Q fun lam => U ∈ₖ lam) (symPotid Q fun lam => U' ∈ₖ lam))
      (symDesc (ᗡₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (ᗡₖ ʻₖ (T' ❘ₖ R ❘ₖ U')) fun β => ∃!ₖ (α ∩ₖ β)))
      (U =ₖ U'))) :=
  let A := QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)
  let B := QF.and (symPotid Q fun lam => U ∈ₖ lam) (symPotid Q fun lam => U' ∈ₖ lam)
  let C := symDesc (ᗡₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (ᗡₖ ʻₖ (T' ❘ₖ R ❘ₖ U')) fun β => ∃!ₖ (α ∩ₖ β)
  have h := QL.t3_26 (S := S) A (QF.and B C)
  have w := QL.t3_27 (S := S) A (QF.and B C)
  have p := qsyl w (QL.t3_26 _ _)
  have u := qsyl p (QL.t3_26 _ _)
  have v := qsyl p (QL.t3_27 _ _)
  have a := qfactorGeneration T h u
  have b := qfactorGeneration T' h v
  have m := qmpIff (qsyl w (QL.t3_27 _ _))
    (qrelCdom.at2Under qrelCdom (qput (qgivenRProd _ _)) (qput (qgivenRProd _ _))
      (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have d := qsyl (qcomp (qweak p) (QL.t3_27 _ _)) (q93_24 Q U U')
  have e := qmpIff d (qfactorMin (qweak u) (G := fun α =>
    symDesc (symFnVia ((𝐦𝐢𝐧ₖ Q)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ U')) fun β => α ∩ₖ β =ₖ Λₖ)
    (Kind.ext_desc (F := fun β α => α ∩ₖ β =ₖ Λₖ) _ fun _ => (qmapInterL _).ext (Kind.ext_eqL (Arg.isKind _) _)))
  have f := qmpIff e (qfactorMin (qweak v) (qextInterEq _ Λₖ))
  qded (qsyl (qabsurd (qexOut (qweak m) fun _ => qapart (qweak f)
    (qsubTake (qweak (qweak a)) (qmeetL (QL.t3_27 _ _)))
    (qsubTake (qweak (qweak b)) (qmeetR (QL.t3_27 _ _))))) (QL.t2_14 _))
/-- If T ∈ Potid'P under H, then T̆ ∈ Potid'P̆ under H. -/
theorem qfactorTurn [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)}
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symPotid P̆ₖ fun lam => T̆ₖ ∈ₖ lam)) :=
  have g := (qkfunConv (S := S)).1 P
  qsyl (qpotidOut t) (qsyl (qtsConv ((Arg.isKind _).reflX g) ((Arg.isKind _).reflX (qkfunConv.1 T))
    (qconvIdField P)) (qiffMpr (qpotidSt g _)))
/-- ✱95·352 `⊢ :. P ∈ Cls → 1 . D'R ⊂ B⃗'P̆ . ⊃ : S, S' ∈ Potid'P . ∃!D'(S | R | T) ∩ D'(S' | R | T') . ⊃ . S = S'`
    [Proof as in ✱95·351] ✱95·351 for the converses, S̆ being a member of Potid'P̆ (`qfactorTurn`). PM asks for the
    proof of ✱95·351 again. T and T' may relate those of R to things of any two types. -/
theorem q95_352 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T T' : Sym V (.rel k k))
    (U : Sym V (.rel l m)) (U' : Sym V (.rel l n)) :
    QThm S (imp (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
      (symDesc (𝐃ₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (𝐃ₖ ʻₖ (T' ❘ₖ R ❘ₖ U')) fun β => ∃!ₖ (α ∩ₖ β)))
      (T =ₖ T'))) :=
  let A := QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)
  let B := QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam)
  let C := symDesc (𝐃ₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (𝐃ₖ ʻₖ (T' ❘ₖ R ❘ₖ U')) fun β => ∃!ₖ (α ∩ₖ β)
  have h := QL.t3_26 (S := S) A (QF.and B C)
  have w := QL.t3_27 (S := S) A (QF.and B C)
  have p := qsyl w (QL.t3_26 _ _)
  have t := qsyl p (QL.t3_26 _ _)
  have v := qsyl p (QL.t3_27 _ _)
  have d := qsyl h (QL.t3_27 _ _)
  have g := (qkfunConv (S := S)).1 P
  have a := qmpIff d (qrelDom.at2Under qrelBeg (qsyl d (qdomGiven R _)) (qput g) (G := symSub) qextSubL qextSubR)
  have b := qmprIff (qextGet (qextSubL _) (qput (qsym33_21 R)) a)
    (qrelCdom.at2Under qrelBeg (qput (qkfunConv.1 R)) (qput g) (G := symSub) qextSubL qextSubR)
  have m := qmpIff (qsyl w (QL.t3_27 _ _))
    (qrelDom.at2Under qrelDom (qput (qgivenRProd _ _)) (qput (qgivenRProd _ _))
      (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have n := qextGet qextNonempty (qput (qsymEqTrans ((qmapInterL _).put (qfactorReverse T R U))
    ((qmapInterR _).put (qfactorReverse T' R U')))) m
  have c := qmprIff n (qrelCdom.at2Under qrelCdom (qput (qgivenRProd _ _)) (qput (qgivenRProd _ _))
      (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have e := qimpMpH (qcomp (qcomp (qfactorTurn t) (qfactorTurn v)) c)
    (qsyl (qcomp (qsyl (qsyl h (QL.t3_26 _ _)) (qconvMany P)) b) (q95_351 R̆ₖ P̆ₖ Ŭₖ U'̆ₖ T̆ₖ T'̆ₖ))
  qded (qeqTransUnder (qturnUnder (qfactorTwice (qsyl (qpotidOut t) (qholdsLeft _ _ _))))
    (qeqTransUnder (qsyl e (qkfunConv.2 _ _)) (qfactorTwice (qsyl (qpotidOut v) (qholdsLeft _ _ _)))))
/-- ✱95·36 `⊢ :. Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . ∃̇!R . D'R ⊂ ᗡ'P . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈ Potid'P . T, T' ∈
    Potid'Q . S | R | T = S' | R | T' . ⊃ . T = T'`. PM's Dem. By ✱95·31 and ✱95·351, B⃗'Q being in D'Q
    (`qfactorBegRight`). -/
theorem q95_36 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid P fun lam => T' ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam))
      (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U')) (U =ₖ U'))) :=
  let A := QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)
  let H := QF.and (QF.and (QF.and (QF.and A (∃̇!ₖ R))
    (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
    (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
    (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
  let K := QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
    (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam)) (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U')
  have h := QL.t3_26 (S := S) H K
  have w := QL.t3_27 (S := S) H K
  have j := qsyl h (QL.t3_26 _ _)
  have i := qsyl j (QL.t3_26 _ _)
  have f := qsyl i (QL.t3_26 _ _)
  have a := qsyl f (QL.t3_26 _ _)
  have y := qsyl w (QL.t3_26 _ _)
  have x := qsyl y (QL.t3_26 _ _)
  have t := qsyl x (QL.t3_26 _ _)
  have u := qsyl x (QL.t3_27 _ _)
  have c := qfactorBegRight (qsyl a (QL.t3_27 _ _))
  have b := qcomp (qcomp (qcomp (qsyl h (QL.t3_27 _ _)) c) (qsyl j (QL.t3_27 _ _))) (qsyl i (QL.t3_27 _ _))
  have n := qimpMpH (qcomp (qsyl t (QL.t3_26 _ _)) u)
    (qsyl (qcomp b (qsyl f (QL.t3_27 _ _))) (q95_31 R P Q T U))
  have m := qfactorMeet (qsyl n (qiffMpr (qexCdom _))) (qput (qsym22_42 _))
    (qsubOfEq (qsyl (qsyl w (QL.t3_27 _ _)) (qkfunCdom.2 _ _)))
  have r := qmprIff m (qrelCdom.at2Under qrelCdom (qput (qgivenRProd _ _)) (qput (qgivenRProd _ _))
      (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  qded (qimpMpH (qcomp (qcomp u (qsyl y (QL.t3_27 _ _))) r) (qsyl a (q95_351 R Q T T' U U')))
/-- Under H, if some φ! gives P and D'R ⊂ B⃗'P̆, then D'R ⊂ ᗡ'P. -/
theorem qfactorBegLeft [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {P : Sym V (.rel k k)}
    (g : QThm S (imp H (symGiven P)))
    (h : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) :=
  have r := qsyl h (qdomGiven R _)
  have a := qmpIff h (qrelDom.at2Under qrelBeg r (qput (qkfunConv.1 P)) (G := symSub) qextSubL qextSubR)
  qmprIff (qsubTrans a (qsubTrans (qput (q10_11 fun _ => qmeetL (QL.t2_08 _))) (qsubOfEq (qput (qsym33_2 P)))))
    (qrelDom.at2Under qrelCdom r g (G := symSub) qextSubL qextSubR)
/-- ✱95·361 `⊢ :. P ∈ Cls → 1 . D'R ⊂ B⃗'P̆ . ∃̇!R . D'P ⊂ ᗡ'P . ᗡ'R ⊂ D'Q . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈ Potid'P . T, T' ∈
    Potid'Q . S | R | T = S' | R | T' . ⊃ . S = S'` [Proof as in ✱95·36] As ✱95·36, by ✱95·352. -/
theorem q95_361 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
      (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam)) (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U'))
      (T =ₖ T'))) :=
  let A := QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)
  let H := QF.and (QF.and (QF.and (QF.and A (∃̇!ₖ R))
    (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
  let K := QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
    (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam)) (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U')
  have h := QL.t3_26 (S := S) H K
  have w := QL.t3_27 (S := S) H K
  have j := qsyl h (QL.t3_26 _ _)
  have i := qsyl j (QL.t3_26 _ _)
  have f := qsyl i (QL.t3_26 _ _)
  have a := qsyl f (QL.t3_26 _ _)
  have y := qsyl w (QL.t3_26 _ _)
  have x := qsyl y (QL.t3_26 _ _)
  have t := qsyl x (QL.t3_26 _ _)
  have u := qsyl x (QL.t3_27 _ _)
  have d := qfactorBegLeft (qsyl (qsyl a (QL.t3_26 _ _)) (qmemGiven P _)) (qsyl a (QL.t3_27 _ _))
  have b := qcomp (qcomp (qcomp (qsyl h (QL.t3_27 _ _)) (qsyl j (QL.t3_27 _ _))) (qsyl i (QL.t3_27 _ _))) d
  have n := qimpMpH (qcomp (qsyl t (QL.t3_26 _ _)) u)
    (qsyl (qcomp b (qsyl f (QL.t3_27 _ _))) (q95_31 R P Q T U))
  have m := qfactorMeet (qsyl n (qiffMpr (qexDom _))) (qput (qsym22_42 _))
    (qsubOfEq (qsyl (qsyl w (QL.t3_27 _ _)) (qkfunDom.2 _ _)))
  have r := qmprIff m (qrelDom.at2Under qrelDom (qput (qgivenRProd _ _)) (qput (qgivenRProd _ _))
      (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  qded (qimpMpH (qcomp t r) (qsyl a (q95_352 R P T T' U U')))
/-- ✱95·37 `⊢ :. P ∈ Cls → 1 . Q ∈ 1 → Cls . D'R ⊂ B⃗'P̆ . ᗡ'R ⊂ B⃗'Q . ∃̇!R . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈
    Potid'P . T, T' ∈ Potid'Q . S | R | T = S' | R | T' . ⊃ . S = S' . T = T'` [✱95·36·361] The hint. ✱95·36·361. ∃̇!R
    is asked by both. The print (p. 631) lacks ∃̇!R, which both propositions of its hint have. It is false for R = Λ̇:
    `check_star95_37_as_printed`. The second edition has the condition (p. 600). -/
theorem q95_37 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
      (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam)) (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U'))
      (QF.and (T =ₖ T') (U =ₖ U')))) :=
  let A := QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
    (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)
  let H := QF.and (QF.and (QF.and (QF.and A
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R))
    (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
    (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
  have h := QL.t2_08 (S := S) H
  have j := qsyl h (QL.t3_26 _ _)
  have i := qsyl j (QL.t3_26 _ _)
  have f := qsyl i (QL.t3_26 _ _)
  have a := qsyl f (QL.t3_26 _ _)
  have p := qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have q := qsyl (qsyl a (QL.t3_26 _ _)) (QL.t3_27 _ _)
  have d := qsyl a (QL.t3_27 _ _)
  have c := qsyl f (QL.t3_27 _ _)
  have n := qsyl i (QL.t3_27 _ _)
  have l := qcomp (qcomp (qcomp (qcomp (qcomp p d) n) (qsyl j (QL.t3_27 _ _))) (qfactorBegRight c))
    (qsyl h (QL.t3_27 _ _))
  have r := qcomp (qcomp (qcomp (qcomp (qcomp q c) n) (qfactorBegLeft (qsyl p (qmemGiven P _)) d))
    (qsyl j (QL.t3_27 _ _))) (qsyl h (QL.t3_27 _ _))
  qded (qcomp (qimpMpH (QL.t3_27 _ _) (qweak (qsyl l (q95_361 R P Q T T' U U'))))
    (qimpMpH (QL.t3_27 _ _) (qweak (qsyl r (q95_36 R P Q T T' U U')))))
/-- Under H, if B⃗'Q meets ᗡ'R, U ∈ Pot'Q and ᗡ'X ⊂ ᗡ'U for the classes, then X ≠ R. -/
theorem qfactorMissRight [Reducibility S] {H : QF V} {R X : Sym V (.rel k l)} {Q U : Sym V (.rel l l)}
    (h : QThm S (imp H (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))))
    (u : QThm S (imp H (symPot Q fun lam => U ∈ₖ lam))) (s : QThm S (symCdomCls X ⊂ₖ symCdomCls U)) :
    QThm S (imp H (X ≠ₖ R)) :=
  have g := qsyl u (qpotGiven Q _)
  have r := qsyl h (qdescOut _ fun _ => qcdomGiven R _)
  have m := qmpIff h (qrelBeg.at2Under qrelCdom g r (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have b := qmpIff (qsyl (qsyl u (q91_271 Q U)) (QL.t3_27 _ _))
    (qrelCdom.at2Under qrelCdom (qsyl (qpotOut u) (qholdsLeft _ _ _)) g (G := symSub) qextSubL qextSubR)
  qexOut m fun _ => qrefute
    (qsubTake (qweak (qweak (qsubTrans (qput s) b)))
      (qeqTakeR (qsyl (QL.t3_27 _ _) (qkfunCdom.2 X R)) (qweak (qmeetR (QL.t3_27 _ _)))))
    (qweak (qlessNot (qmeetL (QL.t3_27 _ _))))
/-- ✱95·38 `⊢ :. ∃!B⃗'Q ∩ ᗡ'R . ⊃ : T ∈ Pot'Q . ⊃ . R | T ≠ R`. PM's Dem. ᗡ'(R | T) is in ᗡ'Q, which has no member of
    B⃗'Q (`qfactorMissRight`). -/
theorem q95_38 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (U : Sym V (.rel l l)) :
    QThm S (imp (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (imp (symPot Q fun lam => U ∈ₖ lam) (R ❘ₖ U ≠ₖ R))) :=
  qded (qfactorMissRight (QL.t3_26 _ _) (QL.t3_27 _ _) (qfactorCdom R U))
/-- Under H, if B⃗'P̆ meets D'R, T ∈ Pot'P and D'X ⊂ D'T for the classes, then X ≠ R. -/
theorem qfactorMissLeft [Reducibility S] {H : QF V} {R X : Sym V (.rel k l)} {P T : Sym V (.rel k k)}
    (h : QThm S (imp H (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))))
    (t : QThm S (imp H (symPot P fun lam => T ∈ₖ lam))) (s : QThm S (symDomCls X ⊂ₖ symDomCls T)) :
    QThm S (imp H (X ≠ₖ R)) :=
  have g := qsyl t (qpotGiven P _)
  have r := qsyl h (qdescOut _ fun _ => qdomGiven R _)
  have m := qmpIff h (qrelBeg.at2Under qrelDom (qput (qkfunConv.1 P)) r
      (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have b := qmpIff (qsyl (qsyl t (q91_271 P T)) (QL.t3_26 _ _))
    (qrelDom.at2Under qrelDom (qsyl (qpotOut t) (qholdsLeft _ _ _)) g (G := symSub) qextSubL qextSubR)
  have c := qsubTrans (qsubTrans (qput s) b) (qsubOfEq (qput (qsym33_21 P)))
  qexOut m fun _ => qrefute
    (qsubTake (qweak (qweak c))
      (qeqTakeR (qsyl (QL.t3_27 _ _) (qkfunDom.2 X R)) (qweak (qmeetR (QL.t3_27 _ _)))))
    (qweak (qlessNot (qmeetL (QL.t3_27 _ _))))
/-- ✱95·381 `⊢ :. ∃!B⃗'P̆ ∩ D'R . ⊃ : S ∈ Pot'P . ⊃ . S | R ≠ R` [Proof as in ✱95·38] As ✱95·38, for the domains and P̆
    (`qfactorMissLeft`). -/
theorem q95_381 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (imp (symPot P fun lam => T ∈ₖ lam) (T ❘ₖ R ≠ₖ R))) :=
  qded (qfactorMissLeft (QL.t3_26 _ _) (QL.t3_27 _ _) (qprodDomIn T R))
/-- ✱95·382 `⊢ :. ∃!B⃗'P̆ ∩ D'R . ∨ . ∃!B⃗'Q ∩ ᗡ'R : ⊃ : S ∈ Pot'P . T ∈ Pot'Q . ⊃ . S | R | T ≠ R`. By the lemma of
    ✱95·38 or that of ✱95·381, for S | R | T (`qfactorMissRight`, `qfactorMissLeft`), with ✱34·36 for the third factor.
    -/
theorem q95_382 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))
      (imp (QF.and (symPot P fun lam => T ∈ₖ lam) (symPot Q fun lam => U ∈ₖ lam)) (T ❘ₖ R ❘ₖ U ≠ₖ R))) :=
  let H := QF.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
    (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
  have h := QL.t3_27 (S := S) H (QF.and (symPot P fun lam => T ∈ₖ lam) (symPot Q fun lam => U ∈ₖ lam))
  have d := QThm.mp (qandI (qprodDomIn (S := S) (T ❘ₖ R) U) (qprodDomIn T R)) (qsym22_44 _ _ _)
  qded (qorOut (QL.t3_26 _ _)
    (qfactorMissLeft (QL.t3_27 _ _) (qweak (qsyl h (QL.t3_26 _ _))) d)
    (qfactorMissRight (QL.t3_27 _ _) (qweak (qsyl h (QL.t3_27 _ _))) (qfactorCdom (T ❘ₖ R) U)))
/-- ✱95·383 `⊢ :. ∃̇!R : D'R ⊂ B⃗'P̆ . ∨ . ᗡ'R ⊂ B⃗'Q : ⊃ : S ∈ Pot'P . T ∈ Pot'Q . ⊃ . S | R | T ≠ R` [✱95·382 . ✱33·24
    . ✱22·621] The hint. ✱95·382, D'R or ᗡ'R being not null (`qexDom`, `qexCdom`). -/
theorem q95_383 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (∃̇!ₖ R) (.or (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
      (imp (QF.and (symPot P fun lam => T ∈ₖ lam) (symPot Q fun lam => U ∈ₖ lam)) (T ❘ₖ R ❘ₖ U ≠ₖ R))) :=
  let A := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β
  let B := symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β
  have n := QL.t3_26 (S := S) (∃̇!ₖ R) (.or A B)
  have r := qsyl n (qnonemptyRGiven R)
  have p := qput (H := QF.and (∃̇!ₖ R) (.or A B)) ((qkfunConv (S := S)).1 P)
  have a := QL.t3_27 (S := S) (QF.and (∃̇!ₖ R) (.or A B)) A
  have b := QL.t3_27 (S := S) (QF.and (∃̇!ₖ R) (.or A B)) B
  have q := qsyl b (qdescOut _ fun _ => qsyl (Kind.descE _) (qfnGiven 𝐁ₖ⃗ₖ Q))
  have d := qmpIff a (qrelDom.at2Under qrelBeg (qweak r) (qweak p) (G := symSub) qextSubL qextSubR)
  have c := qmpIff b (qrelCdom.at2Under qrelBeg (qweak r) q (G := symSub) qextSubL qextSubR)
  have l := qmprIff (qfactorMeet (qweak (qsyl n (qiffMpr (qexDom R)))) d (qput (qsym22_42 _)))
    (qrelBeg.at2Under qrelDom (qweak p) (qweak r) (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have u := qmprIff (qfactorMeet (qweak (qsyl n (qiffMpr (qexCdom R)))) c (qput (qsym22_42 _)))
    (qrelBeg.at2Under qrelCdom q (qweak r) (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapInterL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  qsyl (qorOut (QL.t3_27 _ _) (qsyl l (QL.t2_2 _ _)) (qsyl u (qorIn _ _))) (q95_382 R P Q T U)

/-! ## ✱95·4 to ✱95·471: equal factors -/
/-- P | (T | N | U) | Q = T | (P | N | Q) | U under H, for T of Potid'P and U of Potid'Q under H. -/
theorem qequiSwap [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q U : Sym V (.rel l l)}
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam)))
    (N : Sym V (.rel k l)) : QThm S (imp H (P ❘ₖ (T ❘ₖ N ❘ₖ U) ❘ₖ Q =ₖ T ❘ₖ (P ❘ₖ N ❘ₖ Q) ❘ₖ U)) :=
  qeqTransUnder (qput (qfactorAssoc P T N U Q)) (qeqTransUnder (qprodSides N (qsyl t (q91_3 P T))
    (qturnUnder (qsyl u (q91_3 Q U)))) (qturnUnder (qput (qfactorAssoc T P N Q U))))
/-- M' ∈ (P ✱ Q)'R under H, from M ∈ (P ✱ Q)'R and M = M' under H. -/
theorem qequiMove [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M M' : Sym V (.rel k l)}
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam))) (e : QThm S (imp H (M =ₖ M'))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M' ∈ₖ lam)) :=
  qextGet (qextMemDesc _) e h
/-- Some φ! gives R under H, if M ∈ (P ✱ Q)'R under H. -/
theorem qequiGiven [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam))) : QThm S (imp H (symGiven R)) :=
  qsyl h (qsyl (Kind.descE _) (qfnGiven (P ∗ₖ Q) R))
/-- ✱95·4 `⊢ : M ∈ (P ✱ Q)'R . S ∈ Pot'P . T ∈ Pot'Q . S | R | T ∈ (P ✱ Q)'R . ⊃ . S | M | T ∈ (P ✱ Q)'R`. PM's Dem. The
    induction is `qequiInd`; S and P are exchanged by ✱91·3, and so T and Q. -/
theorem q95_4 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
      (symPot P fun lam => T ∈ₖ lam)) (symPot Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ
      R ❘ₖ U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ U ∈ₖ lam)) :=
  have t := qpotLift (qsyl (QL.t3_26 (S := S) (QF.and (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
    (symPot P fun lam => T ∈ₖ lam)) (symPot Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ
      R ❘ₖ U ∈ₖ lam)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
  have u := qpotLift (qsyl (QL.t3_26 (S := S) (QF.and (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
    (symPot P fun lam => T ∈ₖ lam)) (symPot Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ
      R ❘ₖ U ∈ₖ lam)) (QL.t3_27 _ _))
  qequiInd (φ := fun N => symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ N ❘ₖ U ∈ₖ lam)
    (KMap.ext (KMap.comp (qmapProdR U) (qmapProdL T)) (qextMemDesc _))
    (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
    (fun ν => qequiMove (qequiStep (QL.t3_27 _ _)) (qequiSwap (qweak t) (qweak u) (Arg.app _ ν))) (QL.t3_27 _ _)
/-- T̆ | T | T' = T' under H, if under H P ∈ Cls → 1, D'P ⊂ ᗡ'P and T and T' are members of Potid'P (✱92·151). -/
theorem qfactorL [Reducibility S] {H : QF V} {P T T' : Sym V (.rel k k)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) (t' : QThm S (imp H (symPotid P fun lam => T' ∈ₖ lam))) :
    QThm S (imp H (T̆ₖ ❘ₖ T ❘ₖ T' =ₖ T')) :=
  qsyl (qcomp (qcomp (qcomp p a) t) t') (q92_151 P T T')
/-- U' | U | Ŭ = U' under H, if under H Q ∈ 1 → Cls, ᗡ'Q ⊂ D'Q and U and U' are members of Potid'Q (✱92·15). -/
theorem qfactorR [Reducibility S] {H : QF V} {Q U U' : Sym V (.rel l l)}
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam))) (u' : QThm S (imp H (symPotid Q fun lam => U' ∈ₖ lam))) :
    QThm S (imp H (U' ❘ₖ U ❘ₖ Ŭₖ =ₖ U')) :=
  qsyl (qcomp (qcomp (qcomp q b) u) u') (q92_15 Q U U')
/-- M = T̆ | T | M | U | Ŭ under H, if under H P ∈ Cls → 1, Q ∈ 1 → Cls, D'P ⊂ ᗡ'P, ᗡ'Q ⊂ D'Q, D'R ⊂ C'P, ᗡ'R ⊂ C'Q, T
    is
    a member of Potid'P, U one of Potid'Q and M one of (P ✱ Q)'R (✱95·411). -/
theorem qequiTwice [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q U : Sym V (.rel l l)} {R M : Sym V (.rel k
  l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam)))
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam))) :
    QThm S (imp H (M =ₖ T̆ₖ ❘ₖ T ❘ₖ M ❘ₖ U ❘ₖ Ŭₖ)) :=
  qexOut (qsyl (qcomp (qcomp c d) h) (q95_22 R P Q M)) fun τ => qexOut (QL.t3_27 _ _) fun υ =>
    let T' := Arg.app (V := V) (.rel k k) τ
    let U' := Arg.app (V := V) (.rel l l) υ
    have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := QF.and (QF.and (symPotid P fun lam => T' ∈ₖ lam)
      (symPotid Q fun lam => U' ∈ₖ lam)) (M =ₖ T' ❘ₖ R ❘ₖ U')) (qweak (A := symEx fun U => QF.and (QF.and (symPotid P
        fun lam => T' ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T' ❘ₖ R ❘ₖ U)) h)
    have z := QL.t3_27 (S := S) (QF.and H (symEx fun U => QF.and (QF.and (symPotid P fun lam => T' ∈ₖ lam)
      (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T' ❘ₖ R ❘ₖ U))) (QF.and (QF.and (symPotid P fun lam => T' ∈ₖ lam)
      (symPotid Q fun lam => U' ∈ₖ lam)) (M =ₖ T' ❘ₖ R ❘ₖ U'))
    have e := qsyl z (QL.t3_27 _ _)
    have t' := qsyl z (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    have u' := qsyl z (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    qeqTransUnder e (qturnUnder (qeqTransUnder (qput (qsym34_21 (T̆ₖ ❘ₖ T ❘ₖ M) U Ŭₖ))
      (qeqTransUnder (qsyl e (KMap.comp (qmapProdR (U ❘ₖ Ŭₖ)) (qmapProdL (T̆ₖ ❘ₖ T)) _ _))
        (qeqTransUnder (qput (qfactorAssoc (T̆ₖ ❘ₖ T) T' R U' (U ❘ₖ Ŭₖ))) (qprodSides R (qfactorL (w p) (w a) (w t) t')
          (qeqTransUnder (qturnUnder (qput (qsym34_21 U' U Ŭₖ))) (qfactorR (w q) (w b) (w u) u')))))))
/-- M ∈ (P ✱ Q)'R − ι'R under H, from M ∈ (P ✱ Q)'R and M ≠ R under H. -/
theorem qequiOther [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (n : QThm S (imp H (M ≠ₖ R))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => symDesc (ιₖ ʻₖ R) fun κ => M ∈ₖ lam −ₖ κ)) :=
  have g := qequiGiven m
  qmprIff (qmprIff (qcomp (qmpIff m ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder g (qextMemCls M)))
    (qmprIff n (qnegUnder (qput (qmemUnit M R))))) (qput (qsym22_32 _ _ M)))
      ((qrelReferents (P ‖ₖ Q)✱ₖ).at2Under qrelIota g g (G := fun α β => M ∈ₖ α −ₖ β)
        (fun _ => (qmapDiffL _).ext (qextMemCls M)) fun _ => (qmapDiffR _).ext (qextMemCls M))
/-- P̆ | M | Q̆ ∈ (P ✱ Q)'R under H, if under H M is a member of (P ✱ Q)'R other than R, P ∈ Cls → 1, Q ∈ 1 → Cls,
    D'P ⊂ ᗡ'P, ᗡ'Q ⊂ D'Q, D'R ⊂ C'P and ᗡ'R ⊂ C'Q (✱95·42). -/
theorem qequiBack [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => symDesc (ιₖ ʻₖ R) fun κ => M ∈ₖ lam −ₖ κ))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P̆ₖ ❘ₖ M ❘ₖ Q̆ₖ ∈ₖ lam)) :=
  have g : QThm S (imp H (symGiven P)) := qsyl p (qmemGiven _ _)
  have g' : QThm S (imp H (symGiven Q)) := qsyl q (qmemGiven _ _)
  have hφ : Kind.Ext S (Arg.el (.rel k l)) fun N => symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P̆ₖ ❘ₖ N ❘ₖ Q̆ₖ ∈ₖ lam :=
    KMap.ext (KMap.comp (qmapProdR Q̆ₖ) (qmapProdL P̆ₖ)) (qextMemDesc _)
  have m : QThm S (imp H (symGiven M)) := qsyl h (qdescOut _ fun _ => qdescOut _ fun _ => qmemGiven _ _)
  qimpMpH h (qimpMpH (qsyl (q10_11_21 fun ν => qded (qequiMove (QL.t3_27 _ _) (qeqTransUnder (qequiTwice (qweak p)
    (qweak q) (qweak a) (qweak b) (qweak c) (qweak d) (qweak (qpotLift (qpotSelfUnder g)))
      (qweak (qpotLift (qpotSelfUnder g'))) (QL.t3_27 _ _)) (qeqTransUnder (qput (qsym34_21 (P̆ₖ ❘ₖ P ❘ₖ _) Q Q̆ₖ))
        (qturnUnder (qput (qfactorAssoc P̆ₖ P (Arg.app _ ν) Q Q̆ₖ))))))) (q95_12 R P Q hφ))
          (qallUnder (Kind.ext_imp (qextDesc2 fun _ _ => qextMem _) hφ) m))
/-- P | T ∈ Pot'P under H, for T of Potid'P under H (✱91·28·3). -/
theorem qpotidStepL [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)}
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symPot P fun lam => P ❘ₖ T ∈ₖ lam)) :=
  qextPut (G := fun X => symPot P fun lam => X ∈ₖ lam) (qextMemDesc _) (qsyl t (q91_3 P T)) (qsyl t (q91_28 P T))
/-- T | R | U ∈ (P ✱ Q)'R under H, if under H P | (T | R | U) | Q is a member, T is one of Potid'P, U one of Potid'Q,
    P ∈ Cls → 1, Q ∈ 1 → Cls, D'P ⊂ ᗡ'P, ᗡ'Q ⊂ D'Q, D'R ⊂ C'P, ᗡ'R ⊂ C'Q, and one of B⃗'P̆ ∩ D'R and B⃗'Q ∩ ᗡ'R is not
    null (✱95·43). -/
theorem qequiLess [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q U : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (o : QThm S (imp H (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam)))
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ (T ❘ₖ R ❘ₖ U) ❘ₖ Q ∈ₖ lam))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)) :=
  have m := qequiMove h (qput (qfactorAssoc P T R U Q))
  have n := qimpMpH (qcomp (qpotidStepL t) (qsyl u (q91_28 Q U))) (qsyl o (q95_382 R P Q (P ❘ₖ T) (U ❘ₖ Q)))
  qequiMove (qequiBack p q a b c d (qequiOther m n)) (qeqTransUnder (qput (qfactorAssoc P̆ₖ (P ❘ₖ T) R (U ❘ₖ Q) Q̆ₖ))
    (qprodSides R (qeqTransUnder (qturnUnder (qput (qsym34_21 P̆ₖ P T))) (qfactorL p a (qpotLift (qpotSelfUnder
      (qsyl p (qmemGiven _ _)))) t)) (qfactorR q b (qpotLift (qpotSelfUnder (qsyl q (qmemGiven _ _)))) u)))
/-- T | M | U ∈ (P ✱ Q)'R under H, from P | (T | M | U) | Q and M in (P ✱ Q)'R and the hypotheses of `qequiLess`
    (✱95·431). -/
theorem qequiLessAt [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q U : Sym V (.rel l l)} {R M : Sym V (.rel k
  l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (o : QThm S (imp H (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ (T ❘ₖ M ❘ₖ U) ❘ₖ Q ∈ₖ lam))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ U ∈ₖ lam)) :=
  qexOut (qsyl (qcomp (qcomp c d) m) (q95_22 R P Q M)) fun τ => qexOut (QL.t3_27 _ _) fun υ =>
    let T' := Arg.app (V := V) (.rel k k) τ
    let U' := Arg.app (V := V) (.rel l l) υ
    have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := QF.and (QF.and (symPotid P fun lam => T' ∈ₖ lam)
      (symPotid Q fun lam => U' ∈ₖ lam)) (M =ₖ T' ❘ₖ R ❘ₖ U')) (qweak (A := symEx fun U => QF.and (QF.and (symPotid P
        fun lam => T' ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T' ❘ₖ R ❘ₖ U)) h)
    have z := QL.t3_27 (S := S) (QF.and H (symEx fun U => QF.and (QF.and (symPotid P fun lam => T' ∈ₖ lam)
      (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T' ❘ₖ R ❘ₖ U))) (QF.and (QF.and (symPotid P fun lam => T' ∈ₖ lam)
      (symPotid Q fun lam => U' ∈ₖ lam)) (M =ₖ T' ❘ₖ R ❘ₖ U'))
    have t' := qsyl z (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    have u' := qsyl z (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    have f := qeqTransUnder (qsyl (qsyl z (QL.t3_27 _ _)) (KMap.comp (qmapProdR U) (qmapProdL T) _ _))
      (qput (qfactorAssoc T T' R U' U))
    qequiMove (qequiLess (w p) (w q) (w a) (w b) (w c) (w d) (w o) (qsyl (qcomp (w t) t') (q91_341 P T T'))
      (qsyl (qcomp u' (w u)) (q91_341 Q U' U)) (qequiMove (w h) (qsyl f (KMap.comp (qmapProdR Q) (qmapProdL P) _ _))))
        (qturnUnder f)
/-- T | R | U ∈ (P ✱ Q)'R under H, from M and T | M | U in (P ✱ Q)'R and the hypotheses of `qequiLess` (✱95·44). -/
theorem qequiFactor [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q U : Sym V (.rel l l)} {R M : Sym V (.rel k
  l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (o : QThm S (imp H (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ U ∈ₖ lam))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)) :=
  let E := fun N : Sym V (.rel k l) => symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => N ∈ₖ lam
  have hφ : Kind.Ext S (Arg.el (.rel k l)) fun N => imp (E (T ❘ₖ N ❘ₖ U)) (E (T ❘ₖ R ❘ₖ U)) := Kind.ext_imp
    (KMap.ext (KMap.comp (qmapProdR U) (qmapProdL T)) (qextMemDesc _)) (Kind.ext_const _)
  have s : QThm S (imp H (symAll fun N => imp (QF.and (E N) (imp (E (T ❘ₖ N ❘ₖ U)) (E (T ❘ₖ R ❘ₖ U))))
      (imp (E (T ❘ₖ (P ❘ₖ N ❘ₖ Q) ❘ₖ U)) (E (T ❘ₖ R ❘ₖ U))))) := q10_11_21 fun ν => qded (qded (
    let N := Arg.app (V := V) (.rel k l) ν
    have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := E (T ❘ₖ (P ❘ₖ N ❘ₖ Q) ❘ₖ U)) (qweak (A := QF.and (E
      N)
      (imp (E (T ❘ₖ N ❘ₖ U)) (E (T ❘ₖ R ❘ₖ U)))) h)
    qimpMpH (qequiLessAt (w p) (w q) (w a) (w b) (w c) (w d) (w o) (w t) (w u) (qweak (qsyl (QL.t3_27 _ _)
      (QL.t3_26 _ _))) (qequiMove (QL.t3_27 _ _) (qturnUnder (qequiSwap (w t) (w u) N))))
        (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
  qimpMpH h (qimpMpH m (qimpMpH (qsyl (qcomp (qput (QL.t2_08 _)) s) (q95_14 R P Q hφ))
    (qallUnder (Kind.ext_imp (qextMemDesc _) hφ) (qsyl m (qdescOut _ fun _ => qmemGiven _ _)))))
/-- ✱95·41 `⊢ :. P ∈ Cls → 1 . Q ∈ 1 → Cls . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈ Potid'P . T, T' ∈ Potid'Q . ⊃ . S̆ | S
    | S' | N | T' | T | T̆ = S' | N | T'` [✱92·15·151] The hint. ✱92·15 and ✱92·151, one on each side. -/
theorem q95_41 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (N : Sym V (.rel k l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (imp (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid P fun lam => T' ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam))
      (T̆ₖ ❘ₖ T ❘ₖ T' ❘ₖ N ❘ₖ U' ❘ₖ U ❘ₖ Ŭₖ =ₖ T' ❘ₖ N ❘ₖ U'))) :=
  qded (
    let K := QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid P fun lam => T' ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam))
    have w : QThm S (imp K _) := QL.t3_26 _ _
    have z : QThm S (imp K _) := QL.t3_27 _ _
    have w' := qsyl w (QL.t3_26 _ _)
    have z' := qsyl z (QL.t3_26 _ _)
    have z'' := qsyl z' (QL.t3_26 _ _)
    qeqTransUnder (qput (qprodTail (T̆ₖ ❘ₖ T ❘ₖ T' ❘ₖ N) U' U Ŭₖ)) (qprodSides N
      (qfactorL (qsyl w' (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qsyl w' (QL.t3_27 _ _)) (qsyl z'' (QL.t3_26 _ _))
        (qsyl z'' (QL.t3_27 _ _)))
      (qfactorR (qsyl w' (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl w (QL.t3_27 _ _)) (qsyl z' (QL.t3_27 _ _))
        (qsyl z (QL.t3_27 _ _)))))
/-- ✱95·411 `⊢ :. Hp ✱95·41 . D'R ⊂ C'P . ᗡ'R ⊂ C'Q . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . M ∈ (P ✱ Q)'R . ⊃ . M = S̆ | S | M
    | T | T̆` [✱95·41·22] The hint. The factors that ✱95·22 gives, and then the lines of ✱95·41 for them. The print (p.
    632) lacks the two conditions on R, which ✱95·22 needs. It is false without them, as for P = Q = Λ̇:
    `check_star95_411_as_printed`. The second edition has them (p. 601). -/
theorem q95_411 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (M =ₖ T̆ₖ ❘ₖ T ❘ₖ M ❘ₖ U ❘ₖ Ŭₖ))) :=
  qded (
    have h6 := QL.t3_26 (S := S) _ _
    have h5 := qsyl h6 (QL.t3_26 _ _)
    have h4 := qsyl h5 (QL.t3_26 _ _)
    have h3 := qsyl h4 (QL.t3_26 _ _)
    have h2 := qsyl h3 (QL.t3_26 _ _)
    have z := QL.t3_27 (S := S) _ _
    have z' := qsyl z (QL.t3_26 _ _)
    qequiTwice (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
      (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (qsyl z' (QL.t3_26 _ _)) (qsyl z' (QL.t3_27 _ _))
      (qsyl z (QL.t3_27 _ _)))
/-- ✱95·42 `⊢ :. Hp ✱95·411 . ⊃ : M ∈ (P ✱ Q)'R − ι'R . ⊃ . P̆ | M | Q̆ ∈ (P ✱ Q)'R`. PM's Dem. By the lemma
    `qequiBack`: N is P | M | Q for a member M by ✱95·12, and P̆ | (P | M | Q) | Q̆ is M, as in ✱95·411. The print (p.
    632) has Hp ✱95·41 and is false so; the second edition has Hp ✱95·411 (p. 601). The 1910 form can fail only where
    some type is infinite; it fails for a relation P as `check_star95_42_to_45_as_printed` supposes it. -/
theorem q95_42 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => symDesc (ιₖ ʻₖ R) fun κ => M ∈ₖ lam −ₖ κ) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P̆ₖ ❘ₖ M ❘ₖ
      Q̆ₖ ∈ₖ lam))) :=
  qded (
    have h6 := QL.t3_26 (S := S) _ _
    have h5 := qsyl h6 (QL.t3_26 _ _)
    have h4 := qsyl h5 (QL.t3_26 _ _)
    have h3 := qsyl h4 (QL.t3_26 _ _)
    have h2 := qsyl h3 (QL.t3_26 _ _)
    qequiBack (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
      (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (QL.t3_27 _ _))
/-- ✱95·43 `⊢ :. Hp ✱95·411 . Hp ✱95·382 . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . P | S | R | T | Q ∈ (P ✱ Q)'R . ⊃ . S | R | T
    ∈ (P ✱ Q)'R`. PM's Dem. By the lemma of ✱95·42 and by ✱95·382 (`qequiLess`). P̆ | P and Q | Q̆ are left out by
    ✱92·15·151 directly. The print (p. 632) has Hp ✱95·41 for Hp ✱95·411 and is false so; the second edition has ✱95·411
    (p. 602). The 1910 form can fail only where some type is infinite; it fails for a relation P as
    `check_star95_42_to_45_as_printed` supposes it. -/
theorem q95_43 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => ∃!ₖ (α ∩ₖ β)))) (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ T ❘ₖ R ❘ₖ U ❘ₖ Q ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) :=
  qded (
    have h7 := QL.t3_26 (S := S) _ _
    have h6 := qsyl h7 (QL.t3_26 _ _)
    have h5 := qsyl h6 (QL.t3_26 _ _)
    have h4 := qsyl h5 (QL.t3_26 _ _)
    have h3 := qsyl h4 (QL.t3_26 _ _)
    have h2 := qsyl h3 (QL.t3_26 _ _)
    have z := QL.t3_27 (S := S) _ _
    have z' := qsyl z (QL.t3_26 _ _)
    qequiLess (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
      (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (qsyl h7 (QL.t3_27 _ _)) (qsyl z' (QL.t3_26 _ _))
      (qsyl z' (QL.t3_27 _ _)) (qequiMove (qsyl z (QL.t3_27 _ _)) (qput (qprodFive P T R U Q))))
/-- ✱95·431 `⊢ : Hp ✱95·43 . S ∈ Potid'P . T ∈ Potid'Q . M ∈ (P ✱ Q)'R . P | S | M | T | Q ∈ (P ✱ Q)'R . ⊃ . S | M | T ∈
    (P ✱ Q)'R`. PM's Dem. By ✱95·22 and the lemma of ✱95·43 (`qequiLessAt`), with ✱91·341. Hp ✱95·43 is taken in its
    mended form. The 1910 form can fail only where some type is infinite; it fails for a relation P as
    `check_star95_42_to_45_as_printed` supposes it. -/
theorem q95_431 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R)
      fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => ∃!ₖ (α ∩ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))))
      (symPotid P fun lam => T ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => M ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ T ❘ₖ M ❘ₖ U ❘ₖ Q ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ U ∈ₖ lam)) :=
  have z1 := QL.t3_26 (S := S) _ _
  have z2 := qsyl z1 (QL.t3_26 _ _)
  have z3 := qsyl z2 (QL.t3_26 _ _)
  have h7 := qsyl z3 (QL.t3_26 _ _)
  have h6 := qsyl h7 (QL.t3_26 _ _)
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qequiLessAt (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
    (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (qsyl h7 (QL.t3_27 _ _)) (qsyl z3 (QL.t3_27 _ _))
    (qsyl z2 (QL.t3_27 _ _)) (qsyl z1 (QL.t3_27 _ _)) (qequiMove (QL.t3_27 _ _) (qput (qprodFive P T M U Q)))
/-- ✱95·44 `⊢ :. Hp ✱95·43 . S ∈ Potid'P . T ∈ Potid'Q . ⊃ : M ∈ (P ✱ Q)'R . S | M | T ∈ (P ✱ Q)'R . ⊃ . S | R | T ∈ (P
    ✱ Q)'R`. PM's Dem. By ✱95·14 and the lemma of ✱95·431 (`qequiFactor`). Hp ✱95·43 is taken in its mended form. The
    1910 form can fail only where some type is infinite; it fails for a relation P as `check_star95_42_to_45_as_printed`
    supposes it. -/
theorem q95_44 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => ∃!ₖ (α ∩ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))))
      (symPotid P fun lam => T ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam))
      (imp (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ
      U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) :=
  qded (
    have z2 := QL.t3_26 (S := S) _ _
    have z3 := qsyl z2 (QL.t3_26 _ _)
    have h7 := qsyl z3 (QL.t3_26 _ _)
    have h6 := qsyl h7 (QL.t3_26 _ _)
    have h5 := qsyl h6 (QL.t3_26 _ _)
    have h4 := qsyl h5 (QL.t3_26 _ _)
    have h3 := qsyl h4 (QL.t3_26 _ _)
    have h2 := qsyl h3 (QL.t3_26 _ _)
    qequiFactor (M := M) (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _))
      (qsyl h4 (QL.t3_27 _ _)) (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (qsyl h7 (QL.t3_27 _ _))
      (qsyl z3 (QL.t3_27 _ _)) (qsyl z2 (QL.t3_27 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- T' | R | U' ∈ (P ✱ Q)'R under H, from T | R | U and T | T' | R | (U' | U) in (P ✱ Q)'R, T and T' of Potid'P, U and
    U'
    of Potid'Q and the hypotheses of `qequiLess` (one half of ✱95·45). -/
theorem qequiPart [Reducibility S] {H : QF V} {P T T' : Sym V (.rel k k)} {Q U U' : Sym V (.rel l l)}
    {R : Sym V (.rel k l)} (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (o : QThm S (imp H (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) (t' : QThm S (imp H (symPotid P fun lam => T' ∈ₖ lam)))
    (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam))) (u' : QThm S (imp H (symPotid Q fun lam => U' ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)))
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ T' ❘ₖ R ❘ₖ (U' ❘ₖ U) ∈ₖ lam))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T' ❘ₖ R ❘ₖ U' ∈ₖ lam)) :=
  qequiFactor p q a b c d o t' u' m (qequiMove h (qeqTransUnder (qprodSides R (qsyl (qcomp t t') (q91_34 P T T'))
    (qsyl (qcomp u' u) (q91_34 Q U' U))) (qturnUnder (qput (qfactorAssoc T' T R U U')))))
/-- ✱95·45 `⊢ :. Hp ✱95·43 . S, S' ∈ Potid'P . T, T' ∈ Potid'Q . S | S' | R | T' | T ∈ (P ✱ Q)'R . ⊃ : S | R | T ∈ (P ✱
    Q)'R . ≡ . S' | R | T' ∈ (P ✱ Q)'R`. PM's Dem. By the lemma of ✱95·44 both ways, the factors being exchanged by
    ✱91·34 for the second (`qequiPart`). Hp ✱95·43 is taken in its mended form. The 1910 form can fail only where some
    type is infinite; it fails for a relation P as `check_star95_42_to_45_as_printed` supposes it. -/
theorem q95_45 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => ∃!ₖ (α ∩ₖ β)))) (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid P fun lam => T' ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ T' ❘ₖ R ❘ₖ U' ❘ₖ U ∈ₖ lam))) (iff (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T' ❘ₖ R ❘ₖ U' ∈ₖ lam))) :=
  have h7 := QL.t3_26 (S := S) _ _
  have h6 := qsyl h7 (QL.t3_26 _ _)
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  have z := QL.t3_27 (S := S) _ _
  have z1 := qsyl z (QL.t3_26 _ _)
  have z2 := qsyl z1 (QL.t3_26 _ _)
  have z3 := qsyl z2 (QL.t3_26 _ _)
  have x := qequiMove (qsyl z (QL.t3_27 _ _)) (qput (qsym34_21 (T ❘ₖ T' ❘ₖ R) U' U))
  qiffIn (qequiPart (qweak (qsyl h2 (QL.t3_26 _ _))) (qweak (qsyl h2 (QL.t3_27 _ _))) (qweak (qsyl h3 (QL.t3_27 _ _)))
      (qweak (qsyl h4 (QL.t3_27 _ _))) (qweak (qsyl h5 (QL.t3_27 _ _))) (qweak (qsyl h6 (QL.t3_27 _ _)))
      (qweak (qsyl h7 (QL.t3_27 _ _))) (qweak (qsyl z3 (QL.t3_26 _ _))) (qweak (qsyl z3 (QL.t3_27 _ _)))
      (qweak (qsyl z2 (QL.t3_27 _ _))) (qweak (qsyl z1 (QL.t3_27 _ _))) (QL.t3_27 _ _) (qweak x))
    (qequiFactor (qweak (qsyl h2 (QL.t3_26 _ _))) (qweak (qsyl h2 (QL.t3_27 _ _))) (qweak (qsyl h3 (QL.t3_27 _ _)))
      (qweak (qsyl h4 (QL.t3_27 _ _))) (qweak (qsyl h5 (QL.t3_27 _ _))) (qweak (qsyl h6 (QL.t3_27 _ _)))
      (qweak (qsyl h7 (QL.t3_27 _ _))) (qweak (qsyl z3 (QL.t3_26 _ _))) (qweak (qsyl z2 (QL.t3_27 _ _))) (QL.t3_27 _ _)
      (qweak (qequiMove x (qturnUnder (qput (qfactorAssoc T T' R U' U))))))
/-- W = I ↾ C'R or W ∈ Pot'R under H, for W of Potid'R under H (✱91·23). -/
theorem qpotidCases [Reducibility S] {H : QF V} {R W : Sym V (.rel k k)}
    (h : QThm S (imp H (symPotid R fun lam => W ∈ₖ lam))) :
    QThm S (imp H (.or (W =ₖ 𝐈ₖ ↾ₖ symFldCls R) (symPot R fun lam => W ∈ₖ lam))) :=
  have g : QThm S (imp H (symGiven R)) := qsyl h (qpotidGiven R _)
  qtsInd (φ := fun X => .or (X =ₖ 𝐈ₖ ↾ₖ symFldCls R) (symPot R fun lam => X ∈ₖ lam))
    (qextOr (Kind.ext_eqL (Arg.isKind _) _) (qextMemDesc _)) (qpotidOut h)
    (fun τ => qsyl (qorOut (QL.t3_27 _ _)
      (qextPut (G := fun X => symPot R fun lam => X ∈ₖ lam) (qextMemDesc _) (qeqTransUnder
        (qsyl (QL.t3_27 _ _) (qmapProdR R _ _)) (qlimAtField (qweak (qweak g)) (qput (qsym22_42 _))).2)
          (qpotSelfUnder (qweak (qweak g))))
      (qsyl (QL.t3_27 _ _) (q91_282 R (Arg.app _ τ)))) (qorIn _ _))
    (qsyl (qeqSelf (qput (qkfunLimIdent.1 _))) (QL.t2_2 _ _))
/-- D'R ⊂ ᗡ'P for the classes under H, from D'R ⊂ B⃗'P̆ under H; -/
theorem qbegConvIn [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {R : Sym V (.rel k l)}
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDomCls R ⊂ₖ symCdomCls P)) :=
  q10_11_21 fun _ => qded (qsubTake (qput (QThm.mp (qsym33_2 P) (qsubOfEq (QL.t2_08 _)))) (qsyl (qsubTake
    (qweak (qsubNamed qrelDom qrelBeg e)) (QL.t3_27 _ _)) (qsyl (qiffMp (qsym22_32 _ _ _)) (QL.t3_26 _ _))))
/-- and ᗡ'R ⊂ D'Q for the classes under H, from ᗡ'R ⊂ B⃗'Q under H. -/
theorem qbegIn [Reducibility S] {H : QF V} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symCdomCls R ⊂ₖ symDomCls Q)) :=
  q10_11_21 fun _ => qded (qsyl (qsubTake (qweak (qsubNamed qrelCdom qrelBeg f)) (QL.t3_27 _ _))
    (qsyl (qiffMp (qsym22_32 _ _ _)) (QL.t3_26 _ _)))
/-- ∃!B⃗'Q ∩ ᗡ'R under H, from ᗡ'R ⊂ B⃗'Q and ∃̇!R under H, and that some φ! gives Q. -/
theorem qbegMeets [Reducibility S] {H : QF V} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (g : QThm S (imp H (symGiven Q))) (n : QThm S (imp H (∃̇!ₖ R)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))) :=
  qmprIff (qexOut n fun _ => qexOut (QL.t3_27 _ _) fun _ => have y := qcdomHas (QL.t3_27 (S := S) _ _)
    qexIn (G := fun X => X ∈ₖ symBegCls Q ∩ₖ symCdomCls R) (qextMem _) (qsyl y (qmemGiven _ _)) (qmeetIn (qsubTake
      (qweak (qweak (qsubNamed qrelCdom qrelBeg f))) y) y))
    (qrelBeg.at2Under qrelCdom g (qsyl n (qnonemptyRGiven R)) (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun β => (qmapInterL β).ext qextNonempty) fun α => qextNonemptyInter α)
/-- D'R ⊂ C'P under H, from D'R ⊂ B⃗'P̆ under H, P and R being given; -/
theorem qbegConvField [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {R : Sym V (.rel k l)}
    (g : QThm S (imp H (symGiven P))) (r : QThm S (imp H (symGiven R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)) :=
  qsubNaming qrelDom qrelField r g (qsubTrans (qbegConvIn e) (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _))))
/-- and ᗡ'R ⊂ C'Q under H, from ᗡ'R ⊂ B⃗'Q under H. -/
theorem qbegField [Reducibility S] {H : QF V} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (g : QThm S (imp H (symGiven Q))) (r : QThm S (imp H (symGiven R)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) :=
  qsubNaming qrelCdom qrelField r g (qsubTrans (qbegIn f) (qput (QThm.mp (qsym33_161 Q) (QL.t3_26 _ _))))
/-- ∃̇!P̆ | M | Q̆ under H, from M ∈ (P ✱ Q)'R, M ≠ R and Hp ✱95·46 under H (✱95·42·32). -/
theorem qequiBackSome [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (o : QThm S (imp H (M ≠ₖ R))) : QThm S (imp H (∃̇!ₖ (P̆ₖ ❘ₖ M ❘ₖ Q̆ₖ))) :=
  have g : QThm S (imp H (symGiven P)) := qsyl p (qmemGiven _ _)
  have g' : QThm S (imp H (symGiven Q)) := qsyl q (qmemGiven _ _)
  have r := qsyl n (qnonemptyRGiven R)
  qimpMpH (qequiBack p q a b (qbegConvField g r e) (qbegField g' r f) (qequiOther m o))
    (qsyl (qcomp (qcomp (qcomp (qcomp b (qsubNaming qrelCdom qrelDom r g' (qbegIn f))) a)
      (qsubNaming qrelDom qrelCdom r g (qbegConvIn e))) n) (q95_32 R P Q (P̆ₖ ❘ₖ M ❘ₖ Q̆ₖ)))
/-- R | U is no member of (P ✱ Q)'R for U of Pot'Q, under Hp ✱95·46 (✱95·46): from both under H follows any C under H.
    -/
theorem qequiNotR [Reducibility S] {H C : QF V} {P : Sym V (.rel k k)} {Q U : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (u : QThm S (imp H (symPot Q fun lam => U ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => R ❘ₖ U ∈ₖ lam))) : QThm S (imp H C) :=
  have s := qequiBackSome p q a b n e f m (qimpMpH u (qsyl (qbegMeets (qsyl q (qmemGiven _ _)) n f) (q95_38 R Q U)))
  qexOut s fun _ => qexOut (QL.t3_27 _ _) fun _ => qprodOut (QL.t3_27 _ _) fun _ =>
    qprodOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun _ => qprodOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) fun _ =>
      qimpMpH (qcdomHas (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qsyl (qsyl (qsubTake
        (qweak (qweak (qweak (qweak (qweak (qsubNamed qrelDom qrelBeg e)))))) (qdomHas (qsyl (QL.t3_27 _ _)
          (QL.t3_26 _ _)))) (qsyl (qiffMp (qsym22_32 _ _ _)) (QL.t3_27 _ _))) (QL.t2_21 _ _))
/-- T | R is no member of (P ✱ Q)'R for T of Pot'P, under Hp ✱95·46: from both under H follows any C under H. -/
theorem qequiNotL [Reducibility S] {H C : QF V} {P T : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (t : QThm S (imp H (symPot P fun lam => T ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ∈ₖ lam))) : QThm S (imp H C) :=
  have d := qmprIff (qexOut n fun _ => qexOut (QL.t3_27 _ _) fun _ => have x := qdomHas (QL.t3_27 (S := S) _ _)
    qexIn (G := fun X => X ∈ₖ symBegCls P̆ₖ ∩ₖ symDomCls R) (qextMem _) (qsyl x (qmemGiven _ _))
      (qmeetIn (qsubTake (qweak (qweak (qsubNamed qrelDom qrelBeg e))) x) x))
    (qrelBeg.at2Under qrelDom (qput (qkfunConv.1 P)) (qsyl n (qnonemptyRGiven R)) (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun β => (qmapInterL β).ext qextNonempty) fun α => qextNonemptyInter α)
  have s := qequiBackSome p q a b n e f m (qimpMpH t (qsyl d (q95_381 R P T)))
  qexOut s fun _ => qexOut (QL.t3_27 _ _) fun _ => qprodOut (QL.t3_27 _ _) fun _ =>
    qprodOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun _ => qprodOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) fun _ =>
      qimpMpH (qcdomHas (qconvOut (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))) (qsyl (qsyl (qsubTake
        (qweak (qweak (qweak (qweak (qweak (qsubNamed qrelCdom qrelBeg f)))))) (qcdomHas (qsyl (QL.t3_27 _ _)
          (QL.t3_27 _ _)))) (qsyl (qiffMp (qsym22_32 _ _ _)) (QL.t3_27 _ _))) (QL.t2_21 _ _))
/-- X | W = X under H, for T of Potid'P, X and W of Potid'Q, and T | R | X and T | R | (X | W) members of (P ✱ Q)'R,
    from Hp ✱95·46 under H. -/
theorem qequiStillR [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    {X W : Sym V (.rel l l)} (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam)))
    (x : QThm S (imp H (symPotid Q fun lam => X ∈ₖ lam))) (w : QThm S (imp H (symPotid Q fun lam => W ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ X ∈ₖ lam)))
    (m' : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ (X ❘ₖ W) ∈ₖ lam))) :
    QThm S (imp H (X ❘ₖ W =ₖ X)) :=
  have g : QThm S (imp H (symGiven P)) := qsyl p (qmemGiven _ _)
  have g' : QThm S (imp H (symGiven Q)) := qsyl q (qmemGiven _ _)
  have r := qsyl n (qnonemptyRGiven R)
  have s := qequiPart p q a b (qbegConvField g r e) (qbegField g' r f) (qsyl (qbegMeets g' n f) (qorIn _ _)) t
    (qgenZero g) x w m (qequiMove m' (qprodSides R (qturnUnder (qpotidRightId t)) (qsyl (qcomp x w)
      (q91_34 Q X W))))
  qorOut (qpotidCases w) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdL X _ _)) (qweak (qpotidRightId x)))
    (qequiNotR (qweak p) (qweak q) (qweak a) (qweak b) (qweak n) (qweak e) (qweak f) (QL.t3_27 _ _) (qweak
      (qequiMove s (qsyl (qlimDomUnder r (qsubNamed qrelDom qrelField (qbegConvField g r e))) (qmapProdR W _ _)))))
/-- W | X = X under H, for U of Potid'Q, X and W of Potid'P, and X | R | U and W | X | R | U members of (P ✱ Q)'R, from
    Hp ✱95·46 under H. -/
theorem qequiStillL [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q U : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    {X W : Sym V (.rel k k)} (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam)))
    (x : QThm S (imp H (symPotid P fun lam => X ∈ₖ lam))) (w : QThm S (imp H (symPotid P fun lam => W ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => X ❘ₖ R ❘ₖ U ∈ₖ lam)))
    (m' : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => W ❘ₖ X ❘ₖ R ❘ₖ U ∈ₖ lam))) :
    QThm S (imp H (W ❘ₖ X =ₖ X)) :=
  have g : QThm S (imp H (symGiven P)) := qsyl p (qmemGiven _ _)
  have g' : QThm S (imp H (symGiven Q)) := qsyl q (qmemGiven _ _)
  have r := qsyl n (qnonemptyRGiven R)
  have y := qsyl (qcomp w x) (q91_34 P W X)
  have s := qequiPart p q a b (qbegConvField g r e) (qbegField g' r f) (qsyl (qbegMeets g' n f) (qorIn _ _)) x w u
    (qgenZero g') m (qequiMove m' (qprodSides R y (qturnUnder (qlimAtField (qsyl (qpotidOut u) (qholdsLeft _ _ _))
      (qpotidField u)).2)))
  qorOut (qpotidCases w) (qeqTransUnder (qweak y) (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdL X _ _))
      (qweak (qpotidRightId x))))
    (qequiNotL (qweak p) (qweak q) (qweak a) (qweak b) (qweak n) (qweak e) (qweak f) (QL.t3_27 _ _) (qweak
      (qequiMove s (qeqTransUnder (qput (qsym34_21 W R _)) (qsyl (qlimCdomUnder r (qsubNamed qrelCdom qrelField
        (qbegField g' r f))) (qmapProdL W _ _))))))
/-- U = U' under H, for T of Potid'P, U and U' of Potid'Q, T | R | U and T | R | U' in (P ✱ Q)'R, and Hp ✱95·46
    (✱95·47). -/
theorem qequiSameR [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q U U' : Sym V (.rel l l)} {R : Sym V (.rel k
  l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam)))
    (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam))) (u' : QThm S (imp H (symPotid Q fun lam => U' ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)))
    (m' : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U' ∈ₖ lam))) : QThm S (imp H (U =ₖ U')) :=
  qexOut (qsyl (qcomp u u') (q91_45 Q U U')) fun ω => qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    (have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := U' =ₖ U ❘ₖ Arg.app (.rel l l) ω) (qweak (A := QF.and
        (symPotid Q fun lam => Arg.app (.rel l l) ω ∈ₖ lam) (.or (U' =ₖ U ❘ₖ Arg.app (.rel l l) ω)
          (U =ₖ U' ❘ₖ Arg.app (.rel l l) ω))) h)
     qturnUnder (qeqTransUnder (QL.t3_27 _ _) (qequiStillR (w p) (w q) (w a) (w b) (w n) (w e) (w f) (w t) (w u)
       (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (w m) (qequiMove (w m') (qsyl (QL.t3_27 _ _)
         (qmapProdL (T ❘ₖ R) _ _))))))
    (have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := U =ₖ U' ❘ₖ Arg.app (.rel l l) ω) (qweak (A := QF.and
        (symPotid Q fun lam => Arg.app (.rel l l) ω ∈ₖ lam) (.or (U' =ₖ U ❘ₖ Arg.app (.rel l l) ω)
          (U =ₖ U' ❘ₖ Arg.app (.rel l l) ω))) h)
     qeqTransUnder (QL.t3_27 _ _) (qequiStillR (w p) (w q) (w a) (w b) (w n) (w e) (w f) (w t) (w u')
       (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (w m') (qequiMove (w m) (qsyl (QL.t3_27 _ _)
         (qmapProdL (T ❘ₖ R) _ _)))))
/-- T = T' under H, for T and T' of Potid'P, U of Potid'Q, T | R | U and T' | R | U in (P ✱ Q)'R, and Hp ✱95·46
    (✱95·471). -/
theorem qequiSameL [Reducibility S] {H : QF V} {P T T' : Sym V (.rel k k)} {Q U : Sym V (.rel l l)} {R : Sym V (.rel k
  l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam)))
    (t' : QThm S (imp H (symPotid P fun lam => T' ∈ₖ lam))) (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)))
    (m' : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T' ❘ₖ R ❘ₖ U ∈ₖ lam))) : QThm S (imp H (T =ₖ T')) :=
  have i := fun X : Sym V (.rel k k) => KMap.comp (qmapProdR (j := k) U) (qmapProdR (j := k) R) X
  qexOut (qsyl (qcomp t t') (q91_46 P T T')) fun ω => qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
    (have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := T' =ₖ Arg.app (.rel k k) ω ❘ₖ T) (qweak (A := QF.and
        (symPotid P fun lam => Arg.app (.rel k k) ω ∈ₖ lam) (.or (T' =ₖ Arg.app (.rel k k) ω ❘ₖ T)
          (T =ₖ Arg.app (.rel k k) ω ❘ₖ T'))) h)
     qturnUnder (qeqTransUnder (QL.t3_27 _ _) (qequiStillL (w p) (w q) (w a) (w b) (w n) (w e) (w f) (w u) (w t)
       (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (w m) (qequiMove (w m') (qsyl (QL.t3_27 _ _) (i _ _))))))
    (have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := T =ₖ Arg.app (.rel k k) ω ❘ₖ T') (qweak (A := QF.and
        (symPotid P fun lam => Arg.app (.rel k k) ω ∈ₖ lam) (.or (T' =ₖ Arg.app (.rel k k) ω ❘ₖ T)
          (T =ₖ Arg.app (.rel k k) ω ❘ₖ T'))) h)
     qeqTransUnder (QL.t3_27 _ _) (qequiStillL (w p) (w q) (w a) (w b) (w n) (w e) (w f) (w u) (w t')
       (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (w m') (qequiMove (w m) (qsyl (QL.t3_27 _ _) (i _ _)))))
/-- ✱95·46 `⊢ :. Hp ✱95·41 . ∃̇!R . D'R ⊂ B⃗'P̆ . ᗡ'R ⊂ B⃗'Q . ⊃ : T ∈ Pot'Q . ⊃ . R | T ∼∈ (P ✱ Q)'R`. PM's Dem. By
    ✱95·38 and ✱95·32, with the lemma of ✱95·42 (`qequiNotR`). If R | T were a member, P̆ | R | T | Q̆ would relate two
    things, and one of them would be in D'P and in D'R, against D'R ⊂ B⃗'P̆. The print (p. 633) has B⃗'Q̆ for B⃗'Q. The
    hypothesis cannot be met then, ᗡ'Q being contained in D'Q, and ✱95·46 to ✱95·511 say nothing. The second edition has
    B⃗'Q (p. 603). -/
theorem q95_46 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (symPot Q fun lam => U ∈ₖ lam) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => R ❘ₖ U ∼∈ₖ lam))) :=
  qded (
    have h7 := QL.t3_26 (S := S) _ _
    have h6 := qsyl h7 (QL.t3_26 _ _)
    have h5 := qsyl h6 (QL.t3_26 _ _)
    have h4 := qsyl h5 (QL.t3_26 _ _)
    have h3 := qsyl h4 (QL.t3_26 _ _)
    have h2 := qsyl h3 (QL.t3_26 _ _)
    have r := qsyl h5 (qsyl (QL.t3_27 _ _) (qnonemptyRGiven R))
    qmprIff (qabsurd (qequiNotR (qweak (qsyl h2 (QL.t3_26 _ _))) (qweak (qsyl h2 (QL.t3_27 _ _))) (qweak (qsyl h3
      (QL.t3_27 _ _))) (qweak (qsyl h4 (QL.t3_27 _ _))) (qweak (qsyl h5 (QL.t3_27 _ _))) (qweak (qsyl h6
        (QL.t3_27 _ _))) (qweak (qsyl h7 (QL.t3_27 _ _))) (qweak (QL.t3_27 _ _)) (qmprIff (QL.t3_27 _ _)
          (qweak ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder r (qextMemCls (R ❘ₖ U)))))))
      ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder r (G := fun lam => R ❘ₖ U ∼∈ₖ lam) (qextNeg (qextMemCls (R ❘ₖ U)))))
/-- ✱95·47 `⊢ : Hp ✱95·46 . S ∈ Potid'P . T, T' ∈ Potid'Q . S | R | T, S | R | T' ∈ (P ✱ Q)'R . ⊃ . T = T'`. PM's Dem.
    By ✱91·45, with a U of Potid'Q on the right. Line (1) of the Dem. (p. 633) cites ✱91·45 and has U on the left, which
    is ✱91·46; the second edition has that number (p. 603). U is I ↾ C'Q or a power, and by the lemmas of ✱95·45 and
    ✱95·46 it is no power (`qequiSameR`). -/
theorem q95_47 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symPotid P fun lam => T ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ
      U' ∈ₖ lam)) (U =ₖ U')) :=
  have z1 := QL.t3_26 (S := S) _ _
  have z2 := qsyl z1 (QL.t3_26 _ _)
  have z3 := qsyl z2 (QL.t3_26 _ _)
  have z4 := qsyl z3 (QL.t3_26 _ _)
  have h7 := qsyl z4 (QL.t3_26 _ _)
  have h6 := qsyl h7 (QL.t3_26 _ _)
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qequiSameR (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
    (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (qsyl h7 (QL.t3_27 _ _)) (qsyl z4 (QL.t3_27 _ _))
    (qsyl z3 (QL.t3_27 _ _)) (qsyl z2 (QL.t3_27 _ _)) (qsyl z1 (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱95·471 `⊢ : Hp ✱95·46 . S, S' ∈ Potid'P . T ∈ Potid'Q . S | R | T, S' | R | T ∈ (P ✱ Q)'R . ⊃ . S = S'` [Proof as
    in ✱95·47] As ✱95·47, by ✱91·46 and ✱95·381 on the left (`qequiSameL`). -/
theorem q95_471 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symPotid P fun lam => T ∈ₖ lam)) (symPotid P fun lam => T' ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T' ❘ₖ R ❘ₖ
      U ∈ₖ lam)) (T =ₖ T')) :=
  have z1 := QL.t3_26 (S := S) _ _
  have z2 := qsyl z1 (QL.t3_26 _ _)
  have z3 := qsyl z2 (QL.t3_26 _ _)
  have z4 := qsyl z3 (QL.t3_26 _ _)
  have h7 := qsyl z4 (QL.t3_26 _ _)
  have h6 := qsyl h7 (QL.t3_26 _ _)
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qequiSameL (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
    (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (qsyl h7 (QL.t3_27 _ _)) (qsyl z4 (QL.t3_27 _ _))
    (qsyl z3 (QL.t3_27 _ _)) (qsyl z2 (QL.t3_27 _ _)) (qsyl z1 (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- C under H from M ∈ (P ✱ Q)'R under H, if C follows from H with M = T | R | U for values T of Potid'P and U of
    Potid'Q; D'R ⊂ C'P and ᗡ'R ⊂ C'Q under H (✱95·22). -/
theorem qequiOut [Reducibility S] {H C : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (m : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (h : ∀ τ υ, QThm S (imp (QF.and H (QF.and (QF.and (symPotid P fun lam => Arg.app (.rel k k) τ ∈ₖ lam)
      (symPotid Q fun lam => Arg.app (.rel l l) υ ∈ₖ lam)) (M =ₖ Arg.app (.rel k k) τ ❘ₖ R ❘ₖ Arg.app (.rel l l) υ)))
        C)) : QThm S (imp H C) :=
  qexOut (qsyl (qcomp (qcomp c d) m) (q95_22 R P Q M)) fun τ => qexOut (QL.t3_27 _ _) fun υ =>
    qsyl (qcomp (qweak (QL.t3_26 _ _)) (QL.t3_27 _ _)) (h τ υ)

/-! ## ✱95·51 to ✱95·71: ṡ'(P ✱ Q)'R, and generations that are similar -/
/-- M = M' under H, for members M and M' of (P ✱ Q)'R with ∃!ᗡ'M ∩ ᗡ'M' and Hp ✱95·46 under H (✱95·51); -/
theorem qequiSameCdom [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M M' : Sym V (.rel k
  l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (x : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (x' : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M' ∈ₖ lam)))
    (s : QThm S (imp H (symDesc (ᗡₖ ʻₖ M) fun α => symDesc (ᗡₖ ʻₖ M') fun β => ∃!ₖ (α ∩ₖ β)))) :
    QThm S (imp H (M =ₖ M')) :=
  have r := qsyl n (qnonemptyRGiven R)
  have c := qbegConvField (qsyl p (qmemGiven _ _)) r e
  have d := qbegField (qsyl q (qmemGiven _ _)) r f
  qequiOut c d x fun τ υ => qequiOut (qweak c) (qweak d) (qweak x') fun τ' υ' =>
    let T := Arg.app (V := V) (.rel k k) τ
    let U := Arg.app (V := V) (.rel l l) υ
    let T' := Arg.app (V := V) (.rel k k) τ'
    let U' := Arg.app (V := V) (.rel l l) υ'
    let A := QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T ❘ₖ R ❘ₖ U)
    let B := QF.and (QF.and (symPotid P fun lam => T' ∈ₖ lam) (symPotid Q fun lam => U' ∈ₖ lam))
      (M' =ₖ T' ❘ₖ R ❘ₖ U')
    have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := B) (qweak (A := A) h)
    have y : QThm S (imp (QF.and (QF.and H A) B) A) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
    have y' : QThm S (imp (QF.and (QF.and H A) B) B) := QL.t3_27 _ _
    have i := qsyl y (QL.t3_27 _ _)
    have i' := qsyl y' (QL.t3_27 _ _)
    have u := qsyl y (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    have o := qimpMpH (qcomp (qcomp u (qsyl y' (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
      (qextGet (G := fun X => symDesc (ᗡₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (ᗡₖ ʻₖ X)
        fun β => ∃!ₖ (α ∩ₖ β)) (Kind.ext_desc _ fun _ => qextValue ᗡₖ _) i' (qextGet (G := fun X => symDesc (ᗡₖ ʻₖ X)
          fun α => symDesc
        (ᗡₖ ʻₖ M') fun β => ∃!ₖ (α ∩ₖ β)) (qextValue ᗡₖ _) i (w s)))) (qsyl (qcomp (w q) (w f))
          (q95_351 R Q T T' U U'))
    have j := qeqTransUnder i' (qturnUnder (qsyl o (qmapProdL (T' ❘ₖ R) _ _)))
    have v := qequiSameL (w p) (w q) (w a) (w b) (w n) (w e) (w f) (qsyl y (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (qsyl y' (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) u (qequiMove (w x) i) (qequiMove (w x') j)
    qeqTransUnder i (qeqTransUnder (qsyl v (KMap.comp (qmapProdR U) (qmapProdR R) _ _)) (qturnUnder j))
/-- and with ∃!D'M ∩ D'M' (✱95·511). -/
theorem qequiSameDom [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M M' : Sym V (.rel k
  l)}
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (∃̇!ₖ R)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (x : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)))
    (x' : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M' ∈ₖ lam)))
    (s : QThm S (imp H (symDesc (𝐃ₖ ʻₖ M) fun α => symDesc (𝐃ₖ ʻₖ M') fun β => ∃!ₖ (α ∩ₖ β)))) :
    QThm S (imp H (M =ₖ M')) :=
  have r := qsyl n (qnonemptyRGiven R)
  have c := qbegConvField (qsyl p (qmemGiven _ _)) r e
  have d := qbegField (qsyl q (qmemGiven _ _)) r f
  qequiOut c d x fun τ υ => qequiOut (qweak c) (qweak d) (qweak x') fun τ' υ' =>
    let T := Arg.app (V := V) (.rel k k) τ
    let U := Arg.app (V := V) (.rel l l) υ
    let T' := Arg.app (V := V) (.rel k k) τ'
    let U' := Arg.app (V := V) (.rel l l) υ'
    let A := QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T ❘ₖ R ❘ₖ U)
    let B := QF.and (QF.and (symPotid P fun lam => T' ∈ₖ lam) (symPotid Q fun lam => U' ∈ₖ lam))
      (M' =ₖ T' ❘ₖ R ❘ₖ U')
    have w := fun {C : QF V} (h : QThm S (imp H C)) => qweak (A := B) (qweak (A := A) h)
    have y : QThm S (imp (QF.and (QF.and H A) B) A) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
    have y' : QThm S (imp (QF.and (QF.and H A) B) B) := QL.t3_27 _ _
    have i := qsyl y (QL.t3_27 _ _)
    have i' := qsyl y' (QL.t3_27 _ _)
    have t := qsyl y (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    have o := qimpMpH (qcomp (qcomp t (qsyl y' (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
      (qextGet (G := fun X => symDesc (𝐃ₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (𝐃ₖ ʻₖ X)
        fun β => ∃!ₖ (α ∩ₖ β)) (Kind.ext_desc _ fun _ => qextValue 𝐃ₖ _) i' (qextGet (G := fun X => symDesc (𝐃ₖ ʻₖ X)
          fun α => symDesc
        (𝐃ₖ ʻₖ M') fun β => ∃!ₖ (α ∩ₖ β)) (qextValue 𝐃ₖ _) i (w s)))) (qsyl (qcomp (w p) (w e))
          (q95_352 R P T T' U U'))
    have j := qeqTransUnder i' (qturnUnder (qsyl o (KMap.comp (qmapProdR U') (qmapProdR R) _ _)))
    have v := qequiSameR (w p) (w q) (w a) (w b) (w n) (w e) (w f) t (qsyl y (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
      (qsyl y' (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qequiMove (w x) i) (qequiMove (w x') j)
    qeqTransUnder i (qeqTransUnder (qsyl v (qmapProdL (T ❘ₖ R) _ _)) (qturnUnder j))
/-- ✱95·51 `⊢ : Hp ✱95·46 . M, M' ∈ (P ✱ Q)'R . ∃!ᗡ'M ∩ ᗡ'M' . ⊃ . M = M'`. PM's Dem. By ✱95·22 and ✱95·351, and the
    lemma of ✱95·471 (`qequiSameCdom`). -/
theorem q95_51 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M M' : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => M ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M' ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ M)
      fun α => symDesc (ᗡₖ ʻₖ M') fun β => ∃!ₖ (α ∩ₖ β))) (M =ₖ M')) :=
  have z2 := QL.t3_26 (S := S) _ _
  have z3 := qsyl z2 (QL.t3_26 _ _)
  have h7 := qsyl z3 (QL.t3_26 _ _)
  have h6 := qsyl h7 (QL.t3_26 _ _)
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qequiSameCdom (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
    (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (qsyl h7 (QL.t3_27 _ _)) (qsyl z3 (QL.t3_27 _ _))
    (qsyl z2 (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱95·511 `⊢ : Hp ✱95·46 . M, M' ∈ (P ✱ Q)'R . ∃!D'M ∩ D'M' . ⊃ . M = M'` [Proof as in ✱95·51] As ✱95·51, by ✱95·352
    and the lemma of ✱95·47 (`qequiSameDom`). -/
theorem q95_511 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M M' : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => M ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M' ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ M)
      fun α => symDesc (𝐃ₖ ʻₖ M') fun β => ∃!ₖ (α ∩ₖ β))) (M =ₖ M')) :=
  have z2 := QL.t3_26 (S := S) _ _
  have z3 := qsyl z2 (QL.t3_26 _ _)
  have h7 := qsyl z3 (QL.t3_26 _ _)
  have h6 := qsyl h7 (QL.t3_26 _ _)
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qequiSameDom (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
    (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (qsyl h7 (QL.t3_27 _ _)) (qsyl z3 (QL.t3_27 _ _))
    (qsyl z2 (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ∃̇!R under H, from M ∈ (P ✱ Q)'R, xMy, D'R ⊂ C'P and ᗡ'R ⊂ C'Q under H. -/
theorem qequiSomeR [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    {x : Sym V k} {y : Sym V l} (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam))) (z : QThm S (imp H (symHolds x M y))) :
    QThm S (imp H (∃̇!ₖ R)) :=
  qequiOut c d h fun _ _ => qprodOut (qrEqTake (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak z)) fun _ =>
    qprodOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun _ => have r := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_27 _ _)
      qexIn (G := fun X => symEx fun Y => symHolds X R Y) (Kind.ext_ex fun _ => qextHoldsL R _)
        (qsyl r (qholdsLeft _ _ _)) (qexIn (qextHoldsR R _) (qsyl r (qholdsRight _ _ _)) r)
/-- M ∈ 1 → 1 under H for a member M of (P ✱ Q)'R, if under H P, Q and R are one-one, D'R ⊂ C'P and ᗡ'R ⊂ C'Q
    (✱92·102, ✱71·252). -/
theorem qequiOne [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (r : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam))) : QThm S (imp H (M ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qequiOut c d h fun _ _ => qextPut (G := fun X => X ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (qextMem _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl
    (qcomp (qsyl (qcomp
    (qdescSubTake (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qweak (qsyl p (q92_102 P)))) (qweak r))
      (q71_252 _ R)) (qdescSubTake (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qweak (qsyl q (q92_102
        Q)))))
        (q71_252 _ _))
/-- ṡ'(P ✱ Q)'R ∈ 1 → 1 under H, if under H P, Q and R are one-one, D'P ⊂ ᗡ'P, ᗡ'Q ⊂ D'Q, D'R ⊂ B⃗'P̆ and ᗡ'R ⊂ B⃗'Q
    (✱95·52). -/
theorem qequiSumOne [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (r : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  let E := symRefCls (P ‖ₖ Q)✱ₖ R
  have g := qsyl r (qmemGiven _ _)
  have c := qbegConvField (qsyl p (qmemGiven _ _)) g e
  have d := qbegField (qsyl q (qmemGiven _ _)) g f
  have i := fun M => (qrelReferents (P ‖ₖ Q)✱ₖ).atUnder g (qextMemCls M)
  have s := fun x y => qiffMp (q41_11 (S := S) E x y)
  have two : ∀ {K C : QF V} {x x' : Sym V k} {y y' : Sym V l}, QThm S (imp K H) → QThm S (imp K (symHolds x (ṡʻE) y)) →
      QThm S (imp K (symHolds x' (ṡʻE) y')) → (∀ M M' : Sym V (.rel k l), QThm S (imp (QF.and (QF.and K (QF.and (M ∈ₖ E)
        (symHolds x M y))) (QF.and (M' ∈ₖ E) (symHolds x' M' y'))) C)) → QThm S (imp K C) := fun _ h h' t =>
    qexOut (qsyl h (s _ _)) fun _ => qexOut (qweak (qsyl h' (s _ _))) fun _ => t _ _
  have l' : ∀ {K : QF V} {M : Sym V (.rel k l)}, QThm S (imp K H) → QThm S (imp K (M ∈ₖ E)) → QThm S (imp K
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) := fun w m => qmprIff m (qsyl w (i _))
  qmprIff (qoneBoth
    (qoneMake (qgivenRSum E) fun _ _ _ => two (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _)
      (QL.t3_27 _ _)) fun _ _ =>
      have w := qsyl (QL.t3_26 (S := S) _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      have m := l' w (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      have m' := l' w (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      have x := qsyl (QL.t3_26 (S := S) _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      have x' := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_27 _ _)
      qoneOut (qoneL (qequiOne (qsyl w p) (qsyl w q) (qsyl w r) (qsyl w c) (qsyl w d) m)) x (qrEqTake (qturnUnder
        (qequiSameCdom (qoneR (qsyl w p)) (qoneL (qsyl w q)) (qsyl w a) (qsyl w b) (qequiSomeR (qsyl w c) (qsyl w d) m
          x)
          (qsyl w e) (qsyl w f) m m' (qcdomsShare x x'))) x'))
    (qmanyMake (qgivenRSum E) fun _ _ _ => two (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _)
      (QL.t3_27 _ _)) fun _ _ =>
      have w := qsyl (QL.t3_26 (S := S) _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      have m := l' w (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      have m' := l' w (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      have x := qsyl (QL.t3_26 (S := S) _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      have x' := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_27 _ _)
      qmanyOut (qoneR (qequiOne (qsyl w p) (qsyl w q) (qsyl w r) (qsyl w c) (qsyl w d) m)) x (qrEqTake (qturnUnder
        (qequiSameDom (qoneR (qsyl w p)) (qoneL (qsyl w q)) (qsyl w a) (qsyl w b) (qequiSomeR (qsyl w c) (qsyl w d) m x)
          (qsyl w e) (qsyl w f) m m' (qdomsShare x x'))) x')))
    ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder g (G := fun lam => ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (KMap.ext (qkfunRSum (S := S)).2
      (qextMem _)))
/-- ✱95·52 `⊢ : P, Q, R ∈ 1 → 1 . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . D'R ⊂ B⃗'P̆ . ᗡ'R ⊂ B⃗'Q . ⊃ . ṡ'(P ✱ Q)'R ∈ 1 → 1`. PM's Dem.
    By the lemmas of ✱95·51 and ✱95·511, and ✱92·102 (`qequiSumOne`). The case R = Λ̇ is not set apart: a member that
    relates two things shows that R does. -/
theorem q95_52 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  have h6 := QL.t3_26 (S := S) _ _
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qequiSumOne (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
    (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ᗡ'(T | R | U) = Ŭ''ᗡ'R under H, if D'R ⊂ ᗡ'P, D'P ⊂ ᗡ'P and T ∈ Potid'P under H (✱37·32·322, ✱92·143). -/
theorem qequiCdom [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {R : Sym V (.rel k l)} (U : Sym V (.rel l l))
    (c : QThm S (imp H (symDomCls R ⊂ₖ symCdomCls P)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (t : QThm S (imp H (symPotid P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symCdomCls (T ❘ₖ R ❘ₖ U) =ₖ Ŭₖ ʻʻₖ symCdomCls R)) :=
  have e : QThm S (imp H (symCdomCls T =ₖ symCdomCls P)) := qmpIff (qsyl (qcomp a t) (q92_143 P T))
    (qrelCdom.at2Under qrelCdom (qsyl (qpotidOut t) (qholdsLeft _ _ _)) (qsyl t (qpotidGiven P _))
      (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  have s : QThm S (imp H (symCdomCls R̆ₖ ⊂ₖ symCdomCls T)) := qsubTrans (qput (QThm.mp (qsymEqSymm (qsym33_21 R))
    (qsubOfEq (QL.t2_08 _)))) (qsubTrans c (qsubOfEq (qturnUnder e)))
  qeqTransUnder (qput (qsym37_32c (T ❘ₖ R) U)) (qsyl (qeqTransUnder (qput (qsym37_32c T R))
    (qeqTransUnder (qsym37_27 R̆ₖ s) (qput (qsym33_2 R)))) (qmapImg Ŭₖ _ _))
/-- D'(T | R | U) = T''D'R under H, if ᗡ'R ⊂ D'Q, ᗡ'Q ⊂ D'Q and U ∈ Potid'Q under H (✱37·32·321, ✱92·142). -/
theorem qequiDom [Reducibility S] {H : QF V} (T : Sym V (.rel k k)) {R : Sym V (.rel k l)} {Q U : Sym V (.rel l l)}
    (d : QThm S (imp H (symCdomCls R ⊂ₖ symDomCls Q)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (u : QThm S (imp H (symPotid Q fun lam => U ∈ₖ lam))) :
    QThm S (imp H (symDomCls (T ❘ₖ R ❘ₖ U) =ₖ T ʻʻₖ symDomCls R)) :=
  have e : QThm S (imp H (symDomCls U =ₖ symDomCls Q)) := qmpIff (qsyl (qcomp b u) (q92_142 Q U))
    (qrelDom.at2Under qrelDom (qsyl (qpotidOut u) (qholdsLeft _ _ _)) (qsyl u (qpotidGiven Q _))
      (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  qeqTransUnder (qput (KMap.put qkfunDom.2 (qsym34_21 T R U))) (qeqTransUnder (qput (qsym37_32 T (R ❘ₖ U)))
    (qsyl (qeqTransUnder (qput (qsym37_32 R U)) (qsym37_27 R (qsubTrans d (qsubOfEq (qturnUnder e)))))
      (qmapImg T _ _)))
/-- (∃T) . T ∈ Pot'P . T | R | U ∈ (P ✱ Q)'R under H, for U of Pot'Q, if under H some φ! gives P and R (✱95·221); -/
theorem qequiPartnerR [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q U : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (g : QThm S (imp H (symGiven P))) (r : QThm S (imp H (symGiven R)))
    (u : QThm S (imp H (symPot Q fun lam => U ∈ₖ lam))) :
    QThm S (imp H (symEx fun T => QF.and (symPot P fun lam => T ∈ₖ lam)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) :=
  have x := fun X : Sym V (.rel l l) => Kind.ext_and (S := S) (qextMemDesc (symFn (symReferents (symRts P)) P))
    (KMap.ext (KMap.comp (qmapProdR X) (qmapProdR R)) (qextMemDesc ((P ∗ₖ Q) ʻₖ R)))
  qtsInd (φ := fun X => symEx fun T => QF.and (symPot P fun lam => T ∈ₖ lam)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ X ∈ₖ lam))
    (Kind.ext_ex fun τ => Kind.ext_and (Kind.ext_const _) (KMap.ext (qmapProdL (Arg.app (.rel k k) τ ❘ₖ R))
      (qextMemDesc _))) (qpotOut u)
    (fun υ => qexOut (QL.t3_27 _ _) fun _ => have t := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _)
      qexIn (x _) (qput (qgivenRProd P _)) (qcomp (qpotidStepL (qpotLift t)) (qequiMove (qequiStep (qsyl (QL.t3_27 _ _)
        (QL.t3_27 _ _))) (qput (qfactorAssoc P _ R (Arg.app _ υ) Q)))))
    (qexIn (x Q) g (qcomp (qpotSelfUnder g) (qequiStep (qequiSelf P Q r))))
/-- and (∃U) . U ∈ Pot'Q . T | R | U ∈ (P ✱ Q)'R under H, for T of Pot'P, if under H some φ! gives Q and R (✱95·222). -/
theorem qequiPartnerL [Reducibility S] {H : QF V} {P T : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (g : QThm S (imp H (symGiven Q))) (r : QThm S (imp H (symGiven R)))
    (t : QThm S (imp H (symPot P fun lam => T ∈ₖ lam))) :
    QThm S (imp H (symEx fun U => QF.and (symPot Q fun lam => U ∈ₖ lam)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) :=
  have x := fun X : Sym V (.rel k k) => Kind.ext_and (S := S) (qextMemDesc (symFn (symReferents (symRts Q)) Q))
    (KMap.ext (qmapProdL (X ❘ₖ R)) (qextMemDesc ((P ∗ₖ Q) ʻₖ R)))
  let φ := fun X : Sym V (.rel k k) => symEx fun U => QF.and (symPot Q fun lam => U ∈ₖ lam)
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => X ❘ₖ R ❘ₖ U ∈ₖ lam)
  have gP := qsyl t (qpotGiven P _)
  qsyl (qtsInd (φ := fun X => QF.and (symPot P fun lam => X ∈ₖ lam) (φ X))
    (Kind.ext_and (qextMemDesc _) (Kind.ext_ex fun υ => Kind.ext_and (Kind.ext_const _) (KMap.ext (KMap.comp (qmapProdR
      (Arg.app (.rel l l) υ)) (qmapProdR R)) (qextMemDesc _)))) (qpotOut t)
    (fun τ => have p := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _)
      qcomp (qsyl p (q91_282 P _)) (qexOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) fun _ =>
        have u := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _)
        qexIn (x _) (qput (qgivenRProd _ Q)) (qcomp (qsyl (qpotLift u) (q91_28 Q _)) (qequiMove (qequiStep (qsyl
          (QL.t3_27 _ _) (QL.t3_27 _ _))) (qeqTransUnder (qput (qfactorAssoc P (Arg.app _ τ) R _ Q)) (qprodSides R
            (qweak (qsyl (qpotLift p) (q91_3 P _))) (qeqSelf (qput (qgivenRProd _ Q)))))))))
    (qcomp (qpotSelfUnder gP) (qexIn (x P) g (qcomp (qpotSelfUnder g) (qequiStep (qequiSelf P Q r))))))
      (QL.t3_27 _ _)
/-- ᗡ''(P ✱ Q)'R = gen'Q under H, if under H D'R ⊂ ᗡ'P, D'P ⊂ ᗡ'P, ᗡ'R = B⃗'Q and Q ∈ 1 → Cls (✱95·6). -/
theorem qequiCdoms [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (c : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => ᗡₖ ʻʻₖ lam =ₖ 𝐠𝐞𝐧ʻQ)) :=
  have r := qnamedGiven c
  have g := qnamedGiven a
  have g' : QThm S (imp H (symGiven Q)) := qsyl q (qmemGiven _ _)
  have c0 := qsubNamed qrelDom qrelCdom c
  have f0 : QThm S (imp H (symCdomCls R =ₖ symBegCls Q)) := qmpIff f (qrelCdom.at2Under qrelBeg r g'
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  have c1 := qsubNaming qrelDom qrelField r g (qsubTrans c0 (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _))))
  have d1 := qsubNaming qrelCdom qrelField r g' (qsubTrans (qsubOfEq f0) (qsubTrans (qput (q10_11 fun φ => qsyl
    (qiffMp (qsym22_32 (symDomCls Q) (symCdomCls Q) (Arg.app l φ))) (QL.t3_26 _ _)))
      (qput (QThm.mp (qsym33_161 Q) (QL.t3_26 _ _)))))
  have E := fun M => (qrelReferents (P ‖ₖ Q)✱ₖ).atUnder r (qextMemCls M)
  qmprIff (qclsEqUnder (qput ((qkfunImg ᗡₖ).1 _)) (qput (qgivenGen Q)) fun ω =>
    let α := Arg.app (V := V) (.cls l) ω
    have G := qsyl q (q93_32 Q α)
    have x : Kind.Ext S (Arg.el (.rel l l)) fun U => QF.and (symPotid Q fun lam => U ∈ₖ lam)
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ Ŭₖ ʻʻₖ β) := Kind.ext_and (qextMemDesc _) (Kind.ext_desc _ fun _ =>
        KMap.ext (KMap.comp (qmapImgRel _) qkfunConv.2) (Kind.ext_eqR (Arg.isKind _) α))
    have at' := fun U : Sym V (.rel l l) => qrelBeg.atUnder g' ((qmapImg Ŭₖ).ext (Kind.ext_eqR (Arg.isKind _) α))
    qiffIn
      (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qrelCdom.mem α (symRefCls (P ‖ₖ Q)✱ₖ R)))) fun _ =>
        qequiOut (qweak (qweak c1)) (qweak (qweak d1)) (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (qweak (qweak (E _)))) fun _ υ =>
          have z := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _)
          qmprIff (qexIn x (qput ((Arg.isKind _).red_p υ)) (qcomp (qsyl z (QL.t3_27 _ _)) (qmprIff
            (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _)
              (QL.t3_27 _ _)) (qkfunCdom.2 _ _)) (qeqTransUnder (qequiCdom _ (qweak (qweak (qweak c0)))
                (qweak (qweak (qweak a))) (qsyl z (QL.t3_26 _ _))) (qsyl (qweak (qweak (qweak f0))) (qmapImg _ _ _)))))
                  (qweak (qweak (qweak (at' _))))))) (qweak (qweak (qweak G))))
      (qexOut (qmpIff (QL.t3_27 _ _) (qweak G)) fun υ =>
        have u := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _)
        have i := qeqTransUnder (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qweak (at' (Arg.app _ υ)))))
          (qturnUnder (qsyl (qweak (qweak f0)) (qmapImg _ _ _)))
        qorOut (qpotidCases u)
          (qvalueIn qrelCdom (qmpIff (qweak (qweak (qweak (qsyl r (qequiSelf P Q (QL.t2_08 _))))))
            (qweak (qweak (qweak (E R))))) (qeqTransUnder (qweak i) (qeqTransUnder (qturnUnder (qput
              (qsym37_32c R _))) (qsyl (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdL R _ _)) (qweak (qweak (qweak
                (qlimCdomUnder r (qsubNamed qrelCdom qrelField d1)))))) (qkfunCdom.2 _ _)))))
          (qexOut (qequiPartnerR (qweak (qweak (qweak g))) (qweak (qweak (qweak r))) (QL.t3_27 _ _)) fun _ =>
            qvalueIn qrelCdom (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qweak (qweak (qweak (E _))))))
              (qeqTransUnder (qweak (qweak i)) (qturnUnder (qequiCdom _ (qweak (qweak (qweak (qweak c0)))) (qweak
                (qweak (qweak (qweak a)))) (qpotLift (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))))))
    ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder r (G := fun lam => ᗡₖ ʻʻₖ lam =ₖ 𝐠𝐞𝐧ʻQ) ((qmapImg ᗡₖ).ext
      (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱95·6 `⊢ : D'R ⊂ ᗡ'P . D'P ⊂ ᗡ'P . ᗡ'R = B⃗'Q . Q ∈ 1 → Cls . ⊃ . ᗡ''(P ✱ Q)'R = gen'Q`. PM's Dem. The way back has
    two cases by ✱91·23, T = I ↾ C'Q with M = R, and T a power with the lines of ✱95·221. These are had under the
    hypothesis, since ✱95·221 has premises on R and P. The Dem. does not name the case T = I ↾ C'Q. -/
theorem q95_6 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β)) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => ᗡₖ ʻʻₖ lam =ₖ 𝐠𝐞𝐧ʻQ)) :=
  qequiCdoms (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
    (QL.t3_27 _ _))) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- W̆ ∈ Potid'P under H, from W ∈ Potid'P̆ under H, if some φ! gives W and, under H, P. -/
theorem qpotidUnconv [Reducibility S] {H : QF V} {P W : Sym V (.rel k k)} (g : QThm S (symGiven W))
    (p : QThm S (imp H (symGiven P))) (t : QThm S (imp H (symPotid P̆ₖ fun lam => W ∈ₖ lam))) :
    QThm S (imp H (symPotid P fun lam => W̆ₖ ∈ₖ lam)) :=
  qmprIff (qmprIff (qextPut (G := fun X => X ∈ₖ symPotidCls P̆ₖ) (qextMem _) (qput (qconvTwice g)) (qmpIff t
    (qpotidUnder (qput (qkfunConv.1 P)) (qextMemCls W)))) (qpotidTurnUnder p (qkfunConv.1 W)))
      (qpotidUnder p (qextMemCls W̆ₖ))
/-- D''(P ✱ Q)'R = gen'P̆ under H, if under H ᗡ'R ⊂ D'Q, ᗡ'Q ⊂ D'Q, D'R = B⃗'P̆ and P ∈ Cls → 1 (✱95·601). -/
theorem qequiDoms [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (d : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ β)))
    (p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => 𝐃ₖ ʻʻₖ lam =ₖ 𝐠𝐞𝐧ʻP̆ₖ)) :=
  have r := qnamedGiven d
  have g' := qnamedGiven b
  have g : QThm S (imp H (symGiven P)) := qsyl p (qmemGiven _ _)
  have gc : QThm S (imp H (symGiven P̆ₖ)) := qput (qkfunConv.1 P)
  have d0 := qsubNamed qrelCdom qrelDom d
  have e0 : QThm S (imp H (symDomCls R =ₖ symBegCls P̆ₖ)) := qmpIff e (qrelDom.at2Under qrelBeg r gc
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  have d1 := qsubNaming qrelCdom qrelField r g' (qsubTrans d0 (qput (QThm.mp (qsym33_161 Q) (QL.t3_26 _ _))))
  have c1 := qsubNaming qrelDom qrelField r g (qsubTrans (qsubOfEq e0) (qsubTrans (qput (q10_11 fun φ => qsyl
    (qiffMp (qsym22_32 (symDomCls P̆ₖ) (symCdomCls P̆ₖ) (Arg.app k φ))) (QL.t3_26 _ _)))
      (qsubTrans (qput (QThm.mp (qsym33_2 P) (qsubOfEq (QL.t2_08 _)))) (qput (QThm.mp (qsym33_161 P)
        (QL.t3_27 _ _))))))
  have E := fun M => (qrelReferents (P ‖ₖ Q)✱ₖ).atUnder r (qextMemCls M)
  qmprIff (qclsEqUnder (qput ((qkfunImg 𝐃ₖ).1 _)) (qput (qgivenGen P̆ₖ)) fun ω =>
    let α := Arg.app (V := V) (.cls k) ω
    have G := qsyl (qsyl p (qconvMany P)) (q93_32 P̆ₖ α)
    have x : Kind.Ext S (Arg.el (.rel k k)) fun W => QF.and (symPotid P̆ₖ fun lam => W ∈ₖ lam)
      (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ W̆ₖ ʻʻₖ β) := Kind.ext_and (qextMemDesc _) (Kind.ext_desc _ fun _ =>
        KMap.ext (KMap.comp (qmapImgRel _) qkfunConv.2) (Kind.ext_eqR (Arg.isKind _) α))
    have at' := fun W : Sym V (.rel k k) => qrelBeg.atUnder gc ((qmapImg W̆ₖ).ext (Kind.ext_eqR (Arg.isKind _) α))
    qiffIn
      (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qrelDom.mem α (symRefCls (P ‖ₖ Q)✱ₖ R)))) fun _ =>
        qequiOut (qweak (qweak c1)) (qweak (qweak d1)) (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
          (qweak (qweak (E _)))) fun _ _ =>
          have z := qsyl (QL.t3_27 (S := S) _ _) (QL.t3_26 _ _)
          qmprIff (qexIn x (qput (qkfunConv.1 _)) (qcomp (qfactorTurn (qsyl z
            (QL.t3_26 _ _))) (qmprIff (qeqTransUnder (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qeqTransUnder
              (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qkfunDom.2 _ _)) (qeqTransUnder (qequiDom _ (qweak (qweak
                (qweak d0))) (qweak (qweak (qweak b))) (qsyl z (QL.t3_27 _ _))) (qeqTransUnder (qsyl (qweak (qweak
                  (qweak e0))) (qmapImg _ _ _)) (qturnUnder (qput (qimgConvTwice _ _)))))))
                    (qweak (qweak (qweak (at' _))))))) (qweak (qweak (qweak G))))
      (qexOut (qmpIff (QL.t3_27 _ _) (qweak G)) fun ω' =>
        have t := qpotidUnconv ((Arg.isKind _).red_p ω') (qweak (qweak g)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        have i := qeqTransUnder (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qweak (at' (Arg.app _ ω')))))
          (qturnUnder (qsyl (qweak (qweak e0)) (qmapImg _ _ _)))
        qorOut (qpotidCases t)
          (qvalueIn qrelDom (qmpIff (qweak (qweak (qweak (qsyl r (qequiSelf P Q (QL.t2_08 _))))))
            (qweak (qweak (qweak (E R))))) (qeqTransUnder (qweak i) (qeqTransUnder (qturnUnder (qput
              (qsym37_32 _ R))) (qsyl (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapProdR R _ _)) (qweak (qweak (qweak
                (qlimDomUnder r (qsubNamed qrelDom qrelField c1)))))) (qkfunDom.2 _ _)))))
          (qexOut (qequiPartnerL (qweak (qweak (qweak g'))) (qweak (qweak (qweak r))) (QL.t3_27 _ _)) fun _ =>
            qvalueIn qrelDom (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qweak (qweak (qweak (E _))))))
              (qeqTransUnder (qweak (qweak i)) (qturnUnder (qequiDom _ (qweak (qweak (qweak (qweak d0)))) (qweak
                (qweak (qweak (qweak b)))) (qpotLift (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))))))))
    ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder r (G := fun lam => 𝐃ₖ ʻʻₖ lam =ₖ 𝐠𝐞𝐧ʻP̆ₖ) ((qmapImg 𝐃ₖ).ext
      (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱95·601 `⊢ : ᗡ'R ⊂ D'Q . ᗡ'Q ⊂ D'Q . D'R = B⃗'P̆ . P ∈ Cls → 1 . ⊃ . D''(P ✱ Q)'R = gen'P̆` [Proof as in ✱95·6] The
    lines of ✱95·6 on the other side, by ✱92·142 and ✱91·521. -/
theorem q95_601 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ β)) (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => 𝐃ₖ ʻʻₖ lam =ₖ 𝐠𝐞𝐧ʻP̆ₖ)) :=
  qequiDoms (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
    (QL.t3_27 _ _))) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ṡ'λ is one-one under H, for the class λ that (P ✱ Q)'R is, if under H P, Q and R are one-one, D'P ⊂ ᗡ'P, ᗡ'Q ⊂ D'Q,
    D'R = B⃗'P̆ and ᗡ'R = B⃗'Q; -/
theorem qequiCorr [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (r : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β))) : QThm S (imp H (ṡʻ(symRefCls
      (P ‖ₖ Q)✱ₖ R) ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qmpIff (qequiSumOne p q r a b (qsubFromEq e) (qsubFromEq f)) ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder (qnamedGiven e)
    (G := fun lam => ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (KMap.ext (qkfunRSum (S := S)).2 (qextMem _)))
/-- D'ṡ'λ = s'gen'P̆ under H for this λ, if under H P and Q are one-one, ᗡ'Q ⊂ D'Q, D'R = B⃗'P̆ and ᗡ'R = B⃗'Q; -/
theorem qequiCorrDom [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β))) :
    QThm S (imp H (symDomCls (ṡʻ(symRefCls (P ‖ₖ Q)✱ₖ R)) =ₖ sʻ𝐠𝐞𝐧ʻP̆ₖ)) :=
  have x := qequiDoms (qsubNaming qrelCdom qrelDom (qnamedGiven e) (qsyl q (qmemGiven _ _)) (qbegIn (qsubFromEq f))) b e
    (qoneR p)
  qeqTransUnder (qput (qdomRSum _)) (qsyl (qsyl x ((qrelReferents (P ‖ₖ Q)✱ₖ).imp R ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL
    (Arg.isKind _) _)))) (qmapSum _ _))
/-- and ᗡ'ṡ'λ = s'gen'Q under H, if under H P and Q are one-one, D'P ⊂ ᗡ'P, D'R = B⃗'P̆ and ᗡ'R = B⃗'Q. -/
theorem qequiCorrCdom [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β))) :
    QThm S (imp H (symCdomCls (ṡʻ(symRefCls (P ‖ₖ Q)✱ₖ R)) =ₖ sʻ𝐠𝐞𝐧ʻQ)) :=
  have x := qequiCdoms (qsubNaming qrelDom qrelCdom (qnamedGiven e) (qsyl p (qmemGiven _ _)) (qbegConvIn (qsubFromEq
    e)))
    a f (qoneL q)
  qeqTransUnder (qput (qcdomRSum _)) (qsyl (qsyl x ((qrelReferents (P ‖ₖ Q)✱ₖ).imp R ((qmapImg ᗡₖ).ext (Kind.ext_eqL
    (Arg.isKind _) _)))) (qmapSum _ _))
/-- s'gen'P̆ sm s'gen'Q under H, if under H P, Q and R are one-one, D'P ⊂ ᗡ'P, ᗡ'Q ⊂ D'Q, D'R = B⃗'P̆ and ᗡ'R = B⃗'Q
    (✱95·62). -/
theorem qequiSim [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R : Sym V (.rel k l)}
    (p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (r : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (e : QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ β)))
    (f : QThm S (imp H (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β))) : QThm S (imp H (symHolds
      (sʻ𝐠𝐞𝐧ʻP̆ₖ) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ))) :=
  have s := qsyl (qsyl (qequiCorr p q r a b e f) (q73_2 _)) (QL.t3_26 _ _)
  have s' := qsyl s (qsyl (qrelDom.imp _ (G := fun γ => symDesc (ᗡₖ ʻₖ _)
    fun δ => symHolds γ 𝐬𝐦ₖ δ) (Kind.ext_desc _ fun _ => qextHoldsL 𝐬𝐦ₖ _)) (qrelCdom.imp _ (G := fun δ => symHolds _
      𝐬𝐦ₖ δ)
      (qextHoldsR 𝐬𝐦ₖ _)))
  qextGet (G := fun δ => symHolds _ 𝐬𝐦ₖ δ) (qextHoldsR 𝐬𝐦ₖ _) (qequiCorrCdom p q a e f) (qextGet
    (G := fun γ => symHolds γ 𝐬𝐦ₖ _) (qextHoldsL 𝐬𝐦ₖ _) (qequiCorrDom p q b e f) s')
/-- ✱95·61 `⊢ : P, Q, R ∈ 1 → 1 . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . D'R = B⃗'P̆ . ᗡ'R = B⃗'Q . ⊃ . ṡ'(P ✱ Q)'R ∈ 1 → 1 . D'ṡ'(P ✱
    Q)'R = s'gen'P̆ . ᗡ'ṡ'(P ✱ Q)'R = s'gen'Q` [✱95·52·6·601 . ✱41·43·44] The hint. By the lemmas of ✱95·52, ✱95·6 and
    ✱95·601, and those of ✱41·43·44 (`qequiSumOne`, `qequiCorrDom`, `qequiCorrCdom`). -/
theorem q95_61 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α =ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β))
      (QF.and (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (symFnVia 𝐃ₖ (fun lam => ṡʻlam) ((P ∗ₖ Q) ʻₖ R)) fun α => α =ₖ sʻ𝐠𝐞𝐧ʻP̆ₖ))
      (symDesc (symFnVia ᗡₖ (fun lam => ṡʻlam) ((P ∗ₖ Q) ʻₖ R)) fun α => α =ₖ sʻ𝐠𝐞𝐧ʻQ))) :=
  let H := QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
    (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
    fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
    fun β => α =ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β)
  have h6 : QThm S (imp H _) := QL.t3_26 _ _
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  have p := qsyl h2 (QL.t3_26 _ _)
  have q := qsyl h2 (QL.t3_27 _ _)
  have r := qsyl h3 (QL.t3_27 _ _)
  have a := qsyl h4 (QL.t3_27 _ _)
  have b := qsyl h5 (QL.t3_27 _ _)
  have e := qsyl h6 (QL.t3_27 _ _)
  have f : QThm S (imp H _) := QL.t3_27 _ _
  have X : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => lam =ₖ symRefCls (P ‖ₖ Q)✱ₖ R)) := qmprIff (qeqSelf (qput
    ((qrelReferents (P ‖ₖ Q)✱ₖ).1.1 R))) ((qrelReferents (P ‖ₖ Q)✱ₖ).atUnder (qnamedGiven e)
      (Kind.ext_eqL (Arg.isKind _) _))
  qcomp (qcomp (qequiSumOne p q r a b (qsubFromEq e) (qsubFromEq f))
    (qmprIff (qequiCorrDom p q b e f) (qviaPut qrelDom qkfunRSum X (Kind.ext_eqL (Arg.isKind _) _))))
    (qmprIff (qequiCorrCdom p q a e f) (qviaPut qrelCdom qkfunRSum X (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱95·62 `⊢ : Hp ✱95·61 . ⊃ . s'gen'P̆ sm s'gen'Q` [✱95·61 . ✱73·2] The hint. By the lemmas of ✱95·61, and ✱73·2
    (`qequiSim`). The print (p. 635) has gen'P for gen'P̆. Under the hypothesis s'gen'P is Λ, so that it is false
    whenever R is not null. The second edition has P̆ (p. 605). The 1910 form can fail only where some type is infinite;
    it fails for a relation P as `check_star95_62_as_printed` supposes it. -/
theorem q95_62 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α =ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β))
      (symHolds (sʻ𝐠𝐞𝐧ʻP̆ₖ) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ))) :=
  have h6 := QL.t3_26 (S := S) _ _
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qequiSim (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
    (qsyl h5 (QL.t3_27 _ _)) (qsyl h6 (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- min⃗_P'β as a class is the same for identical P. -/
theorem qmapMinRel [Reducibility S] (β : Sym V (.cls k)) : KMap S fun P : Sym V (.rel k k) => symMinCls P β :=
  (qkfunDiff (KMap.comp (qmapInterR β) (qkfunField (S := S)).2) (KMap.comp (qmapImgRel β) qkfunConv.2)).2
/-- α ∈ gen'P' under H, from α ∈ gen'P and P = P' under H. -/
theorem qgenAlike [Reducibility S] {H : QF V} {P P' : Sym V (.rel k k)} {α : Sym V (.cls k)}
    (e : QThm S (imp H (P =ₖ P'))) (h : QThm S (imp H (α ∈ₖ 𝐠𝐞𝐧ʻP))) : QThm S (imp H (α ∈ₖ 𝐠𝐞𝐧ʻP')) :=
  qexOut (qsyl h (qiffMp (qgenAt P α))) fun τ =>
    let T := Arg.app (V := V) (.rel k k) τ
    have t := qsyl (QL.t3_27 (S := S) H (QF.and (symPotid P fun lam => T ∈ₖ lam) (α =ₖ symMinCls P (symCdomCls T))))
      (QL.t3_26 _ _)
    have t' := qmprIff (qsubTake (qsubOfEq (qsyl (qweak e) (qmapPotidCls (S := S) P P'))) (qmpIff t (qpotidUnder (qsyl t
      (qpotidGiven P _)) (qextMemCls T)))) (qpotidUnder (qweak (qsyl e (qeqGivenR P P'))) (qextMemCls T))
    qsyl (qexIn (G := fun T => QF.and (symPotid P' fun lam => T ∈ₖ lam) (α =ₖ symMinCls P' (symCdomCls T)))
      (Kind.ext_and (qextMemDesc _) (qkfunCdom.ext ((qkfunMin P').ext (Kind.ext_eqR (Arg.isKind _) α))))
      (qput ((Arg.isKind _).red_p τ)) (qcomp t' (qeqTransUnder (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qsyl (qweak e)
        (qmapMinRel _ P P'))))) (qiffMpr (qgenAt P' α))
/-- s'gen'P̆̆ = s'gen'P under H, if under H some φ! gives P. -/
theorem qgenTwice [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (g : QThm S (imp H (symGiven P))) :
    QThm S (imp H (sʻ𝐠𝐞𝐧ʻP̆ₖ̆ₖ =ₖ sʻ𝐠𝐞𝐧ʻP)) :=
  have e := qfactorTwice g
  qsyl (qclsEqUnder (qput (qgivenGen _)) (qput (qgivenGen P)) fun _ => qiffIn (qgenAlike (qweak e) (QL.t3_27 _ _))
    (qgenAlike (qweak (qturnUnder e)) (QL.t3_27 _ _))) (qmapSum _ _)
/-- s'gen'P sm s'gen'Q under H, if under H P and Q are one-one, ᗡ'P ⊂ D'P, ᗡ'Q ⊂ D'Q and B⃗'P sm B⃗'Q (✱95·63). -/
theorem qequiGenSim [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)}
    (p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (a : QThm S (imp H (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (b : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
    (s : QThm S (imp H (symHolds (symBegCls P) 𝐬𝐦ₖ (symBegCls Q)))) :
    QThm S (imp H (symHolds (sʻ𝐠𝐞𝐧ʻP) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ))) :=
  have g := qsyl p (qmemGiven _ _)
  qexOut (qsyl s (qiffMp (q73_1 _ _))) fun ρ =>
    let R := Arg.app (V := V) (.rel k l) ρ
    have z := QL.t3_27 (S := S) H (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun γ => symBegCls P =ₖ γ))
      (symDesc (ᗡₖ ʻₖ R) fun γ => symBegCls Q =ₖ γ))
    have u := qsyl z (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qrelDom.imp R (Kind.ext_eqR (Arg.isKind _) _)))
    have v := qsyl z (qsyl (QL.t3_27 _ _) (qrelCdom.imp R (Kind.ext_eqR (Arg.isKind _) _)))
    have r := qsyl z (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    have gR := qsyl r (qmemGiven _ _)
    qextGet (G := fun γ => symHolds γ 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ)) (qextHoldsL 𝐬𝐦ₖ _) (qweak (qgenTwice g)) (qequiSim
      (qweak (qoneBoth (qsyl p (qoneConvL P)) (qoneTurn (qoneL p)))) (qweak q) r (qsubNaming qrelDom qrelCdom (qput
        (qkfunConv.1 P))
        (qput (qkfunConv.1 P)) (qsubTrans (qsubOfEq (qput (qsym33_2 P))) (qsubTrans (qweak (qsubNamed qrelCdom qrelDom
          a))
          (qsubOfEq (qput (qsym33_21 P)))))) (qweak b)
      (qeqNaming qrelDom qrelBeg gR (qput (qkfunConv.1 _)) (qeqTransUnder (qturnUnder u) (qturnUnder (qsyl (qweak
        (qfactorTwice g)) (qkfunBeg.2 _ _)))))
      (qeqNaming qrelCdom qrelBeg gR (qweak (qsyl q (qmemGiven _ _))) (qturnUnder v)))
/-- B⃗'P sm B⃗'Q under H for the classes, from the proposition with the descriptions under H. -/
theorem qbegSim [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)}
    (s : QThm S (imp H (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ β))) :
    QThm S (imp H (symHolds (symBegCls P) 𝐬𝐦ₖ (symBegCls Q))) :=
  qsyl s (qsyl (qrelBeg.imp P (G := fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ β) (Kind.ext_desc _ fun _ =>
    qextHoldsL 𝐬𝐦ₖ _)) (qrelBeg.imp Q (G := fun β => symHolds _ 𝐬𝐦ₖ β) (qextHoldsR 𝐬𝐦ₖ _)))
/-- ✱95·63 `⊢ : P, Q ∈ 1 → 1 . ᗡ'P ⊂ D'P . ᗡ'Q ⊂ D'Q . B⃗'P sm B⃗'Q . ⊃ . s'gen'P sm s'gen'Q`. PM's Dem. By ✱73·1 and
    the lemma of ✱95·62 at P̆, gen'P̆̆ being gen'P (`qequiGenSim`, `qgenTwice`). -/
theorem q95_63 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ P)
      fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ β))
      (symHolds (sʻ𝐠𝐞𝐧ʻP) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ))) :=
  have h4 := QL.t3_26 (S := S) _ _
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qequiGenSim (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsyl h3 (QL.t3_27 _ _)) (qsyl h4 (QL.t3_27 _ _))
    (qbegSim (QL.t3_27 _ _))
/-- s'gen'P = D'P under H, if under H ᗡ'P ⊂ D'P and p'ᗡ''Pot'P = Λ (✱93·274). -/
theorem qgenIsDom [Reducibility S] {H : QF V} {P : Sym V (.rel k k)}
    (a : QThm S (imp H (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)))
    (n : QThm S (imp H (symPot P fun lam => pʻᗡₖ ʻʻₖ lam =ₖ Λₖ))) : QThm S (imp H (sʻ𝐠𝐞𝐧ʻP =ₖ symDomCls P)) :=
  have g := qnamedGiven a
  have m := qmpIff n (qpotUnder g (G := fun lam => pʻᗡₖ ʻʻₖ lam =ₖ Λₖ) ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext
    (Kind.ext_eqL (Arg.isKind _) _)))
  qturnUnder (qeqTransUnder (qdomIsField (qsubNamed qrelCdom qrelDom a)) (qeqTransUnder (qgenSplit g)
    (qeqTransUnder (qsyl m (qmapUnionR _ _ _)) (qput (qsym24_24 (qgivenSum _))))))
/-- ✱95·64 `⊢ : P, Q ∈ 1 → 1 . ᗡ'P ⊂ D'P . ᗡ'Q ⊂ D'Q . B⃗'P sm B⃗'Q . p'ᗡ''Pot'P = Λ . p'ᗡ''Pot'Q = Λ . ⊃ . D'P sm D'Q`
    [✱95·63 . ✱93·274 . ✱33·181] The hint. By the lemmas of ✱95·63 and ✱93·274 (`qequiGenSim`, `qgenIsDom`). -/
theorem q95_64 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ
      β)) (symPot P fun lam => pʻᗡₖ ʻʻₖ lam =ₖ Λₖ)) (symPot Q fun lam => pʻᗡₖ ʻʻₖ lam =ₖ Λₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ β)) :=
  have h6 := QL.t3_26 (S := S) _ _
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  have p := qsyl h2 (QL.t3_26 _ _)
  have q := qsyl h2 (QL.t3_27 _ _)
  have a := qsyl h3 (QL.t3_27 _ _)
  have b := qsyl h4 (QL.t3_27 _ _)
  qmprIff (qextGet (G := fun β => symHolds (symDomCls P) 𝐬𝐦ₖ β) (qextHoldsR 𝐬𝐦ₖ _) (qgenIsDom b (QL.t3_27 _ _))
    (qextGet (G := fun α => symHolds α 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ)) (qextHoldsL 𝐬𝐦ₖ _) (qgenIsDom a (qsyl h6 (QL.t3_27 _ _)))
      (qequiGenSim p q a b (qbegSim (qsyl h5 (QL.t3_27 _ _))))))
    (qrelDom.at2Under qrelDom (qnamedGiven a) (qnamedGiven b) (G := fun α β => symHolds α 𝐬𝐦ₖ β)
      (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => qextHoldsR 𝐬𝐦ₖ _)
/-- s'gen'P = C'P under H, if under H P ∈ 1 → Cls and C'P = P̆_✱''B⃗'P (✱93·36). -/
theorem qgenIsField [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)))
    (c : QThm S (imp H (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ P✱ₖ̆ₖ ʻʻₖ β))) :
    QThm S (imp H (sʻ𝐠𝐞𝐧ʻP =ₖ symFldCls P)) :=
  qeqTransUnder (qgenAnc p) (qturnUnder (qsyl c (qsyl (qrelField.imp P (Kind.ext_desc _ fun _ =>
    Kind.ext_eqL (Arg.isKind _) _)) (qrelBeg.imp P ((qmapImg P✱ₖ̆ₖ).ext (Kind.ext_eqR (Arg.isKind _) _))))))
/-- ✱95·65 `⊢ : P, Q ∈ 1 → 1 . ᗡ'P ⊂ D'P . ᗡ'Q ⊂ D'Q . B⃗'P sm B⃗'Q . C'P = P̆_✱''B⃗'P . C'Q = Q̆_✱''B⃗'Q . ⊃ . C'P sm
    C'Q` [✱95·63 . ✱93·36] The hint. By the lemmas of ✱95·63 and ✱93·36 (`qequiGenSim`, `qgenIsField`). -/
theorem q95_65 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ
      β)) (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ P✱ₖ̆ₖ ʻʻₖ β)) (symDesc (𝐂ₖ ʻₖ Q)
      fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ Q✱ₖ̆ₖ ʻʻₖ β)) (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ Q)
      fun β => symHolds α 𝐬𝐦ₖ β)) :=
  have h6 := QL.t3_26 (S := S) _ _
  have h5 := qsyl h6 (QL.t3_26 _ _)
  have h4 := qsyl h5 (QL.t3_26 _ _)
  have h3 := qsyl h4 (QL.t3_26 _ _)
  have h2 := qsyl h3 (QL.t3_26 _ _)
  have p := qsyl h2 (QL.t3_26 _ _)
  have q := qsyl h2 (QL.t3_27 _ _)
  have a := qsyl h3 (QL.t3_27 _ _)
  have b := qsyl h4 (QL.t3_27 _ _)
  qmprIff (qextGet (G := fun β => symHolds (symFldCls P) 𝐬𝐦ₖ β) (qextHoldsR 𝐬𝐦ₖ _) (qgenIsField (qoneL q) (QL.t3_27 _
    _))
    (qextGet (G := fun α => symHolds α 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ)) (qextHoldsL 𝐬𝐦ₖ _) (qgenIsField (qoneL p) (qsyl h6 (QL.t3_27 _
      _)))
      (qequiGenSim p q a b (qbegSim (qsyl h5 (QL.t3_27 _ _))))))
    (qrelField.at2Under qrelField (qnamedGiven a) (qnamedGiven b) (G := fun α β => symHolds α 𝐬𝐦ₖ β)
      (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => qextHoldsR 𝐬𝐦ₖ _)
/-- B⃗'(R | T) = (D'R − ᗡ'T) ∪ T̆''(D'T − ᗡ'R) for the classes under H, if under H T ∈ 1 → Cls, ᗡ'R ⊂ D'T and
    ᗡ'T ⊂ D'R (✱95·7, Dem.). -/
theorem qbegOfProd [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {T : Sym V (.rel l k)}
    (o : QThm S (imp H (T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (r : QThm S (imp H (symCdomCls R ⊂ₖ symDomCls T)))
    (s : QThm S (imp H (symCdomCls T ⊂ₖ symDomCls R))) :
    QThm S (imp H (symBegCls (R ❘ₖ T) =ₖ symDiff (symDomCls R) (symCdomCls T) ∪ₖ T̆ₖ ʻʻₖ symDiff (symDomCls T)
      (symCdomCls R))) :=
  have dom : ∀ {K : QF V} {x : Sym V k}, QThm S (imp K H) → QThm S (imp K (x ∈ₖ symDomCls R)) →
      QThm S (imp K (x ∈ₖ symDomCls (R ❘ₖ T))) := fun w h => qdomOut h fun _ => qdomOut (qsubTake (qweak (qsyl w r))
    (qcdomHas (QL.t3_27 _ _))) fun _ => qdomHas (qprodIn (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))
  have img := fun x : Sym V k => qsym37_105 (S := S) T (symDiff (symDomCls T) (symCdomCls R)) x
  qclsEqUnder (qput (qkfunBeg.1 _)) (qput (qgivenUnion _ _)) fun φ =>
    let x := Arg.app (V := V) k φ
    qiffIn
      (have b := qsyl (QL.t3_27 (S := S) H (x ∈ₖ symBegCls (R ❘ₖ T))) (qiffMp (qsym22_32 _ _ x))
       have b1 := qsyl b (QL.t3_26 _ _)
       have b2 := qsyl b (QL.t3_27 _ _)
       qorOut (qput (QL.t2_11 (x ∈ₖ symCdomCls T)))
        (qcdomOut (QL.t3_27 _ _) fun ψ =>
          have z := QL.t3_27 (S := S) (QF.and (QF.and H (x ∈ₖ symBegCls (R ❘ₖ T))) (x ∈ₖ symCdomCls T))
            (symHolds (Arg.app l ψ) T x)
          qjoinR (qsyl (qexIn (G := fun Y => QF.and (Y ∈ₖ symDiff (symDomCls T) (symCdomCls R)) (symHolds Y T x))
            (Kind.ext_and (qextMem _) (qextHoldsL T x)) (qsyl z (qholdsLeft _ _ _)) (qcomp (qsyl (qcomp (qdomHas z)
              (qabsurd (qcdomOut (QL.t3_27 _ _) fun _ => qimpMpH (qcdomHas (qprodIn (QL.t3_27 _ _) (qweak (qweak z))))
                (qsyl (qweak (qweak (qweak (qweak b2)))) (QL.t2_21 _ _))))) (qiffMpr (qsym22_32 _ _ _))) z))
                  (qiffMpr (img x))))
        (qjoinL (qsyl (qcomp (qdomOut (qweak b1) fun _ => qprodOut (QL.t3_27 _ _) fun _ => qdomHas (qsyl (QL.t3_27 _ _)
          (QL.t3_26 _ _))) (QL.t3_27 _ _)) (qiffMpr (qsym22_32 _ _ x)))))
      (qjoinOut (QL.t3_27 _ _)
        (have b := qsyl (QL.t3_27 (S := S) (QF.and H (x ∈ₖ symDiff (symDomCls R) (symCdomCls T) ∪ₖ T̆ₖ ʻʻₖ symDiff
            (symDomCls T) (symCdomCls R))) (x ∈ₖ symDiff (symDomCls R) (symCdomCls T))) (qiffMp (qsym22_32 _ _ x))
         qsyl (qcomp (dom (qweak (QL.t3_26 _ _)) (qsyl b (QL.t3_26 _ _))) (qabsurd (qcdomOut (QL.t3_27 _ _) fun _ =>
          qprodOut (QL.t3_27 _ _) fun _ => qimpMpH (qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
            (qsyl (qweak (qweak (qweak (qsyl b (QL.t3_27 _ _))))) (QL.t2_21 _ _))))) (qiffMpr (qsym22_32 _ _ x)))
        (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (img x))) fun ψ =>
          let z := Arg.app (V := V) l ψ
          have y := QL.t3_27 (S := S) (QF.and (QF.and H (x ∈ₖ symDiff (symDomCls R) (symCdomCls T) ∪ₖ T̆ₖ ʻʻₖ symDiff
            (symDomCls T) (symCdomCls R))) (x ∈ₖ T̆ₖ ʻʻₖ symDiff (symDomCls T) (symCdomCls R)))
              (QF.and (z ∈ₖ symDiff (symDomCls T) (symCdomCls R)) (symHolds z T x))
          have t := qsyl y (QL.t3_27 _ _)
          have b := qsyl y (qsyl (QL.t3_26 _ _) (qiffMp (qsym22_32 _ _ z)))
          have w := qweak (A := QF.and (z ∈ₖ symDiff (symDomCls T) (symCdomCls R)) (symHolds z T x)) (qweak (A := x ∈ₖ
            T̆ₖ ʻʻₖ symDiff (symDomCls T) (symCdomCls R)) (QL.t3_26 (S := S) H (x ∈ₖ symDiff (symDomCls R) (symCdomCls
              T)
              ∪ₖ T̆ₖ ʻʻₖ symDiff (symDomCls T) (symCdomCls R))))
          qsyl (qcomp (dom w (qsubTake (qsyl w s) (qcdomHas t))) (qabsurd (qcdomOut (QL.t3_27 _ _) fun _ =>
            qprodOut (QL.t3_27 _ _) fun _ => qimpMpH (qextGet (G := fun Y => Y ∈ₖ symCdomCls R) (qextMem _)
              (qoneOut (qweak (qweak (qweak (qsyl w o)))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qweak (qweak
                t))))
                (qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qsyl (qweak (qweak (qweak (qsyl b (QL.t3_27 _ _)))))
                  (QL.t2_21 _ _))))) (qiffMpr (qsym22_32 _ _ x))))
/-- B⃗'(R | T) sm B⃗'(T | R) for the classes under H, if under H R and T are one-one, ᗡ'R ⊂ D'T and ᗡ'T ⊂ D'R (✱95·7).
    -/
theorem qturnedBeg [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {T : Sym V (.rel l k)}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (t : QThm S (imp H (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (r : QThm S (imp H (symCdomCls R ⊂ₖ symDomCls T)))
    (s : QThm S (imp H (symCdomCls T ⊂ₖ symDomCls R))) : QThm S (imp H (symHolds (symBegCls (R ❘ₖ T)) 𝐬𝐦ₖ (symBegCls (T
      ❘ₖ R)))) :=
  let α := symDiff (symDomCls R) (symCdomCls T)
  let β := symDiff (symDomCls T) (symCdomCls R)
  have gα : QThm S (symGiven α) := qgivenInter _ _
  have gβ : QThm S (symGiven β) := qgivenInter _ _
  have sub : ∀ {i j : Arg} (A : Sym V (.rel i j)) (γ : Sym V (.cls i)), QThm S (symDiff (symDomCls A) γ ⊂ₖ symDomCls A)
    :=
    fun _ _ => q10_11 fun _ => qsyl (qiffMp (qsym22_32 _ _ _)) (QL.t3_26 _ _)
  have a := qsyl (qsyl (qcomp o (qdomPut (qsyl o (qmemGiven _ _)) (qextSubR _) (qput (sub R _)))) (q73_21 R gα))
    (QL.t3_26 _ _)
  have b := qsyl (qsyl (qsyl (qcomp t (qdomPut (qsyl t (qmemGiven _ _)) (qextSubR _) (qput (sub T _)))) (q73_21 T gβ))
    (QL.t3_26 _ _)) (qsimTurn _ _)
  have x := qsyl (qcomp (qcomp (qcomp a b) (qput (qapartImg T (symDomCls R) β))) (qput (qsymEqTrans (qsym22_51 _ _)
    (qapartImg R (symDomCls T) α)))) (q73_71 α (T̆ₖ ʻʻₖ β) (R̆ₖ ʻʻₖ α) β)
  qextPut (G := fun γ => symHolds γ 𝐬𝐦ₖ (symBegCls (T ❘ₖ R))) (qextHoldsL 𝐬𝐦ₖ _) (qbegOfProd (qoneL t) r s)
    (qextPut (G := fun δ => symHolds _ 𝐬𝐦ₖ δ) (qextHoldsR 𝐬𝐦ₖ _) (qeqTransUnder (qbegOfProd (qoneL o) s r)
      (qput (qsym22_57 _ _))) x)
/-- D'(R | T) = D'R, and ᗡ'(R | T) ⊂ D'(R | T), for the classes under H, if under H ᗡ'R ⊂ D'T and ᗡ'T ⊂ D'R. -/
theorem qturnedSides [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {T : Sym V (.rel l k)}
    (r : QThm S (imp H (symCdomCls R ⊂ₖ symDomCls T))) (s : QThm S (imp H (symCdomCls T ⊂ₖ symDomCls R))) :
    QThm S (imp H (symDomCls (R ❘ₖ T) =ₖ symDomCls R)) ∧
      QThm S (imp H (symCdomCls (R ❘ₖ T) ⊂ₖ symDomCls (R ❘ₖ T))) :=
  have d := qdomOverAny R T r
  ⟨d, qsubTrans (q10_11_21 fun _ => qded (qcdomOut (QL.t3_27 _ _) fun _ => qprodOut (QL.t3_27 _ _) fun _ =>
    qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qsubTrans s (qsubOfEq (qturnUnder d)))⟩
/-- s'gen'(R | T) sm s'gen'(T | R) under H, if under H R and T are one-one, ᗡ'R ⊂ D'T and ᗡ'T ⊂ D'R (✱95·71). -/
theorem qturnedGen [Reducibility S] {H : QF V} {R : Sym V (.rel k l)} {T : Sym V (.rel l k)}
    (o : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (t : QThm S (imp H (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)))
    (r : QThm S (imp H (symCdomCls R ⊂ₖ symDomCls T))) (s : QThm S (imp H (symCdomCls T ⊂ₖ symDomCls R))) :
    QThm S (imp H (symHolds (sʻ𝐠𝐞𝐧ʻ(R ❘ₖ T)) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻ(T ❘ₖ R)))) :=
  have g := qput (H := H) (qgivenRProd (S := S) R T)
  have g' := qput (H := H) (qgivenRProd (S := S) T R)
  qequiGenSim (qsyl (qcomp o t) (q71_252 R T)) (qsyl (qcomp t o) (q71_252 T R))
    (qsubNaming qrelCdom qrelDom g g (qturnedSides r s).2) (qsubNaming qrelCdom qrelDom g' g' (qturnedSides s r).2)
    (qturnedBeg o t r s)
/-- ✱95·7 `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . B⃗'(R | S) sm B⃗'(S | R)`. PM's division of the two classes
    into two parts each, shown at values. The second part of B⃗'(R | S) is S̆''(D'S − ᗡ'R), so that ✱73·21·71 give the
    similarity; PM turns both parts about by ✱71·38·381. In both the lines (4) and (5) of the Dem. ᗡ'S − ᗡ'R stands for
    D'S − ᗡ'R in the print (p. 636). So (4) is false: for R = x ↓ y and S = y ↓ x it makes Λ similar to ι'x
    (`check_star95_7_line_4`, PM/AsPrinted90.lean). Line (5) is true with the wrong term, if the two differences are of
    one type, and does not give what ✱73·71 asks. The second edition corrects both (p. 606). -/
theorem q95_7 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ (T ❘ₖ R)) fun β => symHolds α 𝐬𝐦ₖ β)) :=
  have h3 := QL.t3_26 (S := S) _ _
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qmprIff (qturnedBeg (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsubNamed qrelCdom qrelDom (qsyl h3
    (QL.t3_27 _ _))) (qsubNamed qrelCdom qrelDom (QL.t3_27 _ _))) (qrelBeg.at2Under qrelBeg (qput (qgivenRProd R T))
      (qput (qgivenRProd T R)) (G := fun α β => symHolds α 𝐬𝐦ₖ β) (fun _ => qextHoldsL 𝐬𝐦ₖ _) fun _ => qextHoldsR 𝐬𝐦ₖ _)
/-- ✱95·71 `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . s'gen'(R | S) sm s'gen'(S | R)`. PM's Dem. By the lemmas of
    ✱95·7 and ✱95·63 (`qturnedBeg`, `qequiGenSim`), with ✱71·252; for ✱37·321. -/
theorem q95_71 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symHolds (sʻ𝐠𝐞𝐧ʻ(R ❘ₖ T)) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻ(T ❘ₖ R)))) :=
  have h3 := QL.t3_26 (S := S) _ _
  have h2 := qsyl h3 (QL.t3_26 _ _)
  qturnedGen (qsyl h2 (QL.t3_26 _ _)) (qsyl h2 (QL.t3_27 _ _)) (qsubNamed qrelCdom qrelDom (qsyl h3 (QL.t3_27 _ _)))
    (qsubNamed qrelCdom qrelDom (QL.t3_27 _ _))
/-- Without a number, after ✱95·71: `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . C'(R | S) sm C'(S | R)`. (Printed
    without the sign of assertion.) As PM says, from ✱95·71 and ✱94·53 or ✱94·54, by ✱93·274·275 and ✱73·71: they
    "together reconstitute the Schröder-Bernstein theorem". Here ✱94·53 is taken. -/
theorem q95_71_a [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symDesc (𝐂ₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐂ₖ ʻₖ (T ❘ₖ R)) fun β => symHolds α 𝐬𝐦ₖ β)) :=
  let H := QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
    (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β)
  have h3 : QThm S (imp H _) := QL.t3_26 _ _
  have h2 := qsyl h3 (QL.t3_26 _ _)
  have o := qsyl h2 (QL.t3_26 _ _)
  have t := qsyl h2 (QL.t3_27 _ _)
  have r := qsubNamed qrelCdom qrelDom (qsyl h3 (QL.t3_27 _ _))
  have s := qsubNamed qrelCdom qrelDom (QL.t3_27 (S := S) (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
    (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => α ⊂ₖ β))
  have g := qgivenRProd (S := S) R T
  have g' := qgivenRProd (S := S) T R
  have p := qsyl (qcomp o (qsubNaming qrelCdom qrelDom (qput g) (qsyl o (qmemGiven _ _)) (qsubTrans (qturnedSides r s).2
    (qsubOfEq (qturnedSides r s).1)))) (q94_53 R T)
  have p' := qmpIff p (qput ((qpotIs g).at2 (qpotIs g') (G := fun lam ρ => symHolds (pʻᗡₖ ʻʻₖ lam) 𝐬𝐦ₖ (pʻᗡₖ ʻʻₖ ρ))
    (fun _ => (KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextHoldsL 𝐬𝐦ₖ _)) fun _ => (KMap.comp qproductCongr (qmapImg
      ᗡₖ)).ext (qextHoldsR 𝐬𝐦ₖ _)))
  have n := QThm.mp (q93_275 g) (qiffMp ((qpotIs g).at ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextInterEq _ _))))
  have n' := QThm.mp (q93_275 g') (qiffMp ((qpotIs g').at ((KMap.comp qproductCongr (qmapImg ᗡₖ)).ext (qextInterEq _
    _))))
  have x := qsyl (qcomp (qcomp (qcomp (qturnedGen o t r s) p') (qput n)) (qput n')) (q73_71 _ _ _ _)
  qmprIff (qextPut (G := fun γ => symHolds γ 𝐬𝐦ₖ (symFldCls (T ❘ₖ R))) (qextHoldsL 𝐬𝐦ₖ _) (qgenSplit (qput g))
    (qextPut (G := fun δ => symHolds _ 𝐬𝐦ₖ δ) (qextHoldsR 𝐬𝐦ₖ _) (qgenSplit (qput g')) x))
    (qrelField.at2Under qrelField (qput g) (qput g') (G := fun α β => symHolds α 𝐬𝐦ₖ β) (fun _ => qextHoldsL 𝐬𝐦ₖ _)
      fun _ => qextHoldsR 𝐬𝐦ₖ _)
/-- Without a number, after ✱95·71: `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . C'(R | S) = D'R . C'(S | R) = D'S`.
    (Printed without the sign of assertion, and with the words "with this hypothesis" for the hypothesis of the formula
    before it.) PM gives no proof. ✱37·321 and ✱33·181. -/
theorem q95_71_b [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (QF.and (symDesc (𝐂ₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ β) (symDesc (𝐂ₖ ʻₖ (T ❘ₖ R))
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α =ₖ β))) :=
  let H := QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
    (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β)
  have h3 : QThm S (imp H _) := QL.t3_26 _ _
  have r' := qsyl h3 (QL.t3_27 _ _)
  have s' : QThm S (imp H (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β)) := QL.t3_27 _ _
  have r := qsubNamed qrelCdom qrelDom r'
  have s := qsubNamed qrelCdom qrelDom s'
  have x := qturnedSides r s
  have y := qturnedSides s r
  qcomp (qeqNaming qrelField qrelDom (qput (qgivenRProd R T)) (qnamedGiven r') (qeqTransUnder (qturnUnder
    (qdomIsField x.2)) x.1)) (qeqNaming qrelField qrelDom (qput (qgivenRProd T R)) (qnamedGiven s') (qeqTransUnder
      (qturnUnder (qdomIsField y.2)) y.1))

/-! ## The printed forms of ✱95·37, ✱95·411 to ✱95·45 and ✱95·62 -/
/-- ✱95·37 as the print of 1910 has it (p. 631), without ∃̇!R. -/
@[reducible] def QF.printed95_37 (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (T' : Sym V (.rel k k)) (U : Sym V (.rel l l)) (U' : Sym V (.rel l l)) : QF V :=
  imp (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ R)
    fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q)
    fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
    fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (imp (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
    (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam)) (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U'))
    (QF.and (T =ₖ T') (U =ₖ U')))
/-- ✱95·411 as the print of 1910 has it (p. 632): Hp ✱95·41 is its only hypothesis. -/
@[reducible] def QF.printed95_411 (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) : QF V :=
  imp (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
    fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam))
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (M =ₖ T̆ₖ ❘ₖ T ❘ₖ M ❘ₖ U ❘ₖ Ŭₖ))
/-- I ↾ C'R ∈ Potid'R, for a given R and the class that C'R is, -/
theorem qpotidSelf [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun lam => 𝐈ₖ ↾ₖ symFldCls R ∈ₖ lam) :=
  QThm.mp hR (qpotidIn (QL.t2_08 _) (qput (QThm.mp (qkfunLimIdent.1 _) (qancSelf (qfieldAll (qrelProdR R) _)))))
/-- and (I ↾ C'R) | R ∈ Potid'R. -/
theorem qpotidNext [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun lam => (𝐈ₖ ↾ₖ symFldCls R) ❘ₖ R ∈ₖ lam) :=
  have g := (qkfunLimIdent (S := S)).1 (symFldCls R)
  QThm.mp hR (qpotidIn (QL.t2_08 _) (qput (QThm.mp g (qancStepBack ((qrelProdR R).here _)
    (qancSelf (qfieldAll (qrelProdR R) _))))))
/-- D'P ⊂ ᗡ'P for the descriptions from the classes, -/
theorem qdomInCdom [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    (h : QThm S (symDomCls P ⊂ₖ symCdomCls P)) :
    QThm S (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β) :=
  QThm.mp h (qiffMpr ((qrelDom.is hP).at2 (qrelCdom.is hP) (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _)
    fun _ => qextSubR _))
/-- and ᗡ'P ⊂ D'P. -/
theorem qcdomInDom [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    (h : QThm S (symCdomCls P ⊂ₖ symDomCls P)) :
    QThm S (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β) :=
  QThm.mp h (qiffMpr ((qrelCdom.is hP).at2 (qrelDom.is hP) (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _)
    fun _ => qextSubR _))
/-- ✱95·37 as printed is refuted by R = Λ̇, Q = Λ̇ and any P of Cls → 1 with D'P ⊂ ᗡ'P for which I ↾ C'P and (I ↾ C'P) |
    P are two. -/
theorem refute95_37 [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) (m : QThm S (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ))
    (d : QThm S (symDomCls P ⊂ₖ symCdomCls P)) (hne : QThm S (𝐈ₖ ↾ₖ symFldCls P ≠ₖ (𝐈ₖ ↾ₖ symFldCls P) ❘ₖ P)) :
    QThm S (.neg (QF.printed95_37 (Λ̇ₖ : Sym V (.rel k l)) P Λ̇ₖ (𝐈ₖ ↾ₖ symFldCls P) ((𝐈ₖ ↾ₖ symFldCls P) ❘ₖ P)
      (𝐈ₖ ↾ₖ symFldCls Λ̇ₖ) (𝐈ₖ ↾ₖ symFldCls Λ̇ₖ))) :=
  have g := fun {i j : Arg} => qgivenRNull (S := S) (V := V) (k := i) (l := j)
  have none := fun {i j : Arg} (α : Sym V (.cls i)) (β : Sym V (.cls j)) => qnullRelSides (S := S) α β
  have q := QThm.mp (q72_1 (S := S) (V := V) (k := l) (l := l)) (qoneL (QL.t2_08 _))
  have b1 := QThm.mp (none (symBegCls P̆ₖ) (Λₖ : Sym V (.cls l))).1 (qiffMpr ((qrelDom.is g).at2
    (qrelBeg.is (qkfunConv.1 P)) (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _) fun _ => qextSubR _))
  have b2 := QThm.mp (none (Λₖ : Sym V (.cls k)) (symBegCls (Λ̇ₖ : Sym V (.rel l l)))).2 (qiffMpr ((qrelCdom.is g).at2
    (qrelBeg.is g) (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _) fun _ => qextSubR _))
  have z : ∀ (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) φ θ, QThm S (.neg (symHolds (Arg.app k φ)
      (T ❘ₖ (Λ̇ₖ : Sym V (.rel k l)) ❘ₖ U) (Arg.app l θ))) := fun _ _ _ _ =>
    QThm.mp (qprodOut (QL.t2_08 _) fun _ => qprodOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun _ =>
      qclash (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qput (qrnone _ _))) (QL.t2_01 _)
  qrefuteImp (qandI (qandI (qandI (qandI (qandI m q) b1) b2) (qdomInCdom hP d)) (qcdomInDom g (none (Λₖ : Sym V (.cls
    l)) _).2))
    (qsyl (qimpMpH (qput (qandI (qandI (qandI (qandI (qpotidSelf hP) (qpotidNext hP)) (qpotidSelf g)) (qpotidSelf g))
      (qsymEqRI (qgivenRProd _ _) (qgivenRProd _ _) fun φ θ => qiffI (qclash (QL.t2_08 _) (qput (z _ _ φ θ)))
        (qclash (QL.t2_08 _) (qput (z _ _ φ θ)))))) (QL.t2_08 _)) (QL.t3_26 _ _)) hne
/-- ✱95·37 is false as printed: with R = Λ̇, Q = Λ̇ and P = x ↓ y ⊍ y ↓ x for two things the products S | R | T and S' |
    R | T' are null, and S and S' are two. The things are here classes of classes, x being Λ and y being V. -/
theorem check_star95_37_as_printed [Reducibility S] :
    let P : Sym V (.rel (.cls (.cls k)) (.cls (.cls k))) := symSwap Λₖ 𝐕ₖ
    QThm S (.neg (QF.printed95_37 (Λ̇ₖ : Sym V (.rel (.cls (.cls k)) l)) P Λ̇ₖ (𝐈ₖ ↾ₖ symFldCls P)
      ((𝐈ₖ ↾ₖ symFldCls P) ❘ₖ P) (𝐈ₖ ↾ₖ symFldCls Λ̇ₖ) (𝐈ₖ ↾ₖ symFldCls Λ̇ₖ))) :=
  let x : Sym V (.cls (.cls k)) := Λₖ
  let P := symSwap x 𝐕ₖ
  have hx : QThm S (symGiven x) := qgivenNull
  have w := qswapHolds hx (qgivenUniv (S := S) (V := V) (k := .cls k))
  refute95_37 (qgivenRUnion _ _) (QThm.mp hx (qswapMany qunivNotNull)) (qswapDom _ _)
    (QThm.mp hx (qrefute (H := symGiven x) (B := symHolds x P x)
      (qprodOut (qrEqTake (QL.t3_27 _ _) (qput (QThm.mp (qandI (QThm.mp ((Arg.isKind _).reflX hx) (qiffMpr (q50_1 x x)))
        (QThm.mp w.1 (qfieldLeft (QL.t2_08 _)))) (qiffMpr (qsym35_101 𝐈ₖ _ x x))))) fun _ =>
          qextPut (G := fun a => symHolds a P x) (qextHoldsL P x) (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
            (qsyl (qiffMp (qsym35_101 𝐈ₖ _ x _)) (QL.t3_26 _ _))) (qiffMp (q50_1 x _))) (qsyl (QL.t3_27 _ _) (QL.t3_27
              _ _)))
      (qput (qswapNot qunivNotNull))))
/-- ✱95·411 as printed is refuted by P = Q = Λ̇ and M = R = x ↓ x, for any given x. -/
theorem refute95_411 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (.neg (QF.printed95_411 (symPair x x) Λ̇ₖ Λ̇ₖ (symPair x x) (𝐈ₖ ↾ₖ symFldCls Λ̇ₖ) (𝐈ₖ ↾ₖ symFldCls Λ̇ₖ))) :=
  have g := qgivenRNull (S := S) (V := V) (k := k) (l := k)
  have o := q72_1 (S := S) (V := V) (k := k) (l := k)
  have s := qnullRelSides (S := S) (k := k) (l := k)
  qrefuteImp (qandI (qandI (qandI (QThm.mp o (qoneR (QL.t2_08 _))) (QThm.mp o (qoneL (QL.t2_08 _))))
      (qdomInCdom g (s _ Λₖ).1)) (qcdomInDom g (s Λₖ _).2))
    (qsyl (qimpMpH (qput (qandI (qandI (qpotidSelf g) (qpotidSelf g)) (q95_13 _ _ (qgivenPair x x)))) (QL.t2_08 _))
      (qprodOut (C := symHolds x (Λ̇ₖ : Sym V (.rel k k)) x) (qrEqTake (QL.t2_08 _) (qput (qpairSelf hx))) fun _ =>
        qclash (qsyl (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsyl (qiffMp (qsym35_101 𝐈ₖ _ _ _)) (QL.t3_27 _
          _)))
          (qput (qfieldNone _)))) (qrnone x x)
/-- ✱95·411 is false as printed: with P = Q = Λ̇ and M = R = x ↓ x the right side of M = S̆ | S | M | T | T̆ is null. x
    is here a class, Λ. -/
theorem check_star95_411_as_printed [Reducibility S] : let R : Sym V (.rel (.cls k) (.cls k)) := symPair Λₖ Λₖ
    QThm S (.neg (QF.printed95_411 R Λ̇ₖ Λ̇ₖ R (𝐈ₖ ↾ₖ symFldCls Λ̇ₖ) (𝐈ₖ ↾ₖ symFldCls Λ̇ₖ))) := refute95_411 qgivenNull
namespace QF
/-- ✱95·42 as the print of 1910 has it (p. 632), with Hp ✱95·41 and no condition on R. -/
@[reducible] def printed95_42 (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (M : Sym V
    (.rel k l)) : QF V :=
  imp (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
    fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (symDesc ((P ∗ₖ Q) ʻₖ R)
    fun lam => symDesc (ιₖ ʻₖ R) fun κ => M ∈ₖ lam −ₖ κ) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P̆ₖ ❘ₖ M ❘ₖ
    Q̆ₖ ∈ₖ lam))
/-- ✱95·43 as the print of 1910 has it (p. 632), with Hp ✱95·382, and with Hp ✱95·41 for Hp ✱95·411: without D'R ⊂ C'P
    and ᗡ'R ⊂ C'Q. -/
@[reducible] def printed95_43 (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (T : Sym V
    (.rel k k)) (U : Sym V (.rel l l)) : QF V :=
  imp (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
    (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ Q)
    fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))) (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
    (symPotid Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ T ❘ₖ R ❘ₖ U ❘ₖ Q ∈ₖ lam))
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))
/-- ✱95·431 as the print of 1910 has it (p. 632), with Hp ✱95·43 as printed: Hp ✱95·382, and not D'R ⊂ C'P or ᗡ'R ⊂ C'Q.
    -/
@[reducible] def printed95_431 (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (M : Sym V
    (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) : QF V :=
  imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
    (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
    fun β => α ⊂ₖ β)) (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
    (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))) (symPotid P fun lam => T ∈ₖ lam))
    (symPotid Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R)
    fun lam => P ❘ₖ T ❘ₖ M ❘ₖ U ❘ₖ Q ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ U ∈ₖ lam)
/-- ✱95·44 as the print of 1910 has it (p. 632), with Hp ✱95·43 as printed: Hp ✱95·382, and not D'R ⊂ C'P or ᗡ'R ⊂ C'Q.
    -/
@[reducible] def printed95_44 (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (M : Sym V
    (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) : QF V :=
  imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
    fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ Q)
    fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))) (symPotid P fun lam => T ∈ₖ lam))
    (symPotid Q fun lam => U ∈ₖ lam)) (imp (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ
    U ∈ₖ lam))
/-- ✱95·45 as the print of 1910 has it (p. 633), with Hp ✱95·43 as printed: Hp ✱95·382, and not D'R ⊂ C'P or ᗡ'R ⊂ C'Q.
    -/
@[reducible] def printed95_45 (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (T : Sym V
    (.rel k k)) (T' : Sym V (.rel k k)) (U : Sym V (.rel l l)) (U' : Sym V (.rel l l)) : QF V :=
  imp (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
    fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
    (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ Q)
    fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))))
    (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
    (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ
    T' ❘ₖ R ❘ₖ U' ❘ₖ U ∈ₖ lam))) (iff (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)
    (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T' ❘ₖ R ❘ₖ U' ∈ₖ lam))
/-- ✱95·62 as the print of 1910 has it (p. 635), with gen'P. -/
@[reducible] def printed95_62 (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) : QF V :=
  imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
    (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
    fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ β)) (symDesc (ᗡₖ ʻₖ R)
    fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β)) (symHolds (sʻ𝐠𝐞𝐧ʻP) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ))
end QF
/-- ∼(A ⊃ (B ⊃ C)) under H, from A, B and ∼C under H. -/
theorem qdenyTwo {H A B C : QF V} (a : QThm S (imp H A)) (b : QThm S (imp H B)) (c : QThm S (imp H (.neg C))) :
    QThm S (imp H (.neg (imp A (imp B C)))) :=
  qabsurd (qclash (qimpMpH (qweak b) (qimpMpH (qweak a) (QL.t3_27 _ _))) (qweak c))
/-- a has no P to anything, if a ∈ B⃗'P̆. -/
theorem qendClash [Reducibility S] {H C : QF V} {P : Sym V (.rel k k)} {a y : Sym V k}
    (o : QThm S (imp H (a ∈ₖ symBegCls P̆ₖ))) (h : QThm S (imp H (symHolds a P y))) : QThm S (imp H C) :=
  qclash (qcdomHas (qconvIn h)) (qsyl o (qsyl (qiffMp (qsym22_32 _ _ _)) (QL.t3_27 _ _)))
/-- c is not in C'(b ↓ b), if b ≠ c. -/
theorem qofPairClash [Reducibility S] {H C : QF V} {b c : Sym V l} (e : QThm S (imp H (b ≠ₖ c)))
    (h : QThm S (imp H (c ∈ₖ symFldCls (symPair b b)))) : QThm S (imp H C) :=
  qexOut (qsyl h (qiffMp (qsym33_132 _ c))) fun _ => qorOut (QL.t3_27 _ _)
    (qclash (qturnUnder (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_26 _ _))) (qweak (qweak e)))
    (qclash (qturnUnder (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_27 _ _))) (qweak (qweak e)))
/-- With R = a ↓ b ⊍ a ↓ c, Q = b ↓ b and a ∈ B⃗'P̆ every member of (P ✱ Q)'R that relates a to b relates a to c: R
    does, and P | N | Q does not relate a to anything. -/
theorem qforkMember [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {a : Sym V k} {b c : Sym V l}
    {N : Sym V (.rel k l)} (o : QThm S (imp H (a ∈ₖ symBegCls P̆ₖ))) (hc : QThm S (symGiven c))
    (m : QThm S (imp H (symDesc ((P ∗ₖ symPair b b) ʻₖ (symPair a b ⊍ₖ symPair a c)) fun lam => N ∈ₖ lam))) :
    QThm S (imp H (imp (symHolds a N b) (symHolds a N c))) :=
  qequiInd (φ := fun N => imp (symHolds a N b) (symHolds a N c))
    (Kind.ext_imp (qextHoldsAny _ _) (qextHoldsAny _ _)) m
    (fun _ => qded (qprodOut (QL.t3_27 _ _) fun _ => qprodOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) fun _ =>
      qendClash (qweak (qweak (qweak (qweak o)))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
    (qded (qsyl (qsyl (qpairHas (qsyl (QL.t3_27 _ _) (qholdsLeft _ _ _)) (qput hc)) (qorIn _ _))
      (qiffMpr (qsym23_34 _ _ _ _))))
/-- So a relation that relates a to b and not to c is no member. -/
theorem qforkNo [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {a : Sym V k} {b c : Sym V l} {N : Sym V (.rel k l)}
    (o : QThm S (imp H (a ∈ₖ symBegCls P̆ₖ))) (hc : QThm S (symGiven c)) (h : QThm S (imp H (symHolds a N b)))
    (n : ∀ C, QThm S (imp (QF.and H (symHolds a N c)) C)) :
    QThm S (imp H (.neg (symDesc ((P ∗ₖ symPair b b) ʻₖ (symPair a b ⊍ₖ symPair a c)) fun lam => N ∈ₖ lam))) :=
  qabsurd (qclash (qimpMpH (qweak h) (qforkMember (qweak o) hc (QL.t3_27 _ _))) (qweak (qabsurd (n _))))
/-- ✱95·42, ✱95·43, ✱95·431, ✱95·44 and ✱95·45 are false as printed, wherever there is a P in Cls → 1 with D'P ⊂ ᗡ'P and
    a member a of B⃗'P̆, and two different things b and c of the kind of Q, P, a, b and c all being given. PM's system
    proves it, with no axiom of infinity; that there is such a P it does not prove. Q is b ↓ b and R is a ↓ b ⊍ a ↓ c. P
    | R | Q is in (P ✱ Q)'R, and P̆ | (P | R | Q) | Q̆ relates a to b and not to c, and so does (I ↾ C'P) | R | (I ↾
    C'Q), so that neither is a member. For P one may think of the relation of n + 1 to n among the numbers, and of a as
    0. -/
theorem check_star95_42_to_45_as_printed [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P))
    {a : Sym V k} (ha : QThm S (symGiven a)) {b c : Sym V l} (hb : QThm S (symGiven b)) (hc : QThm S (symGiven c)) :
    let Q := symPair b b; let R := symPair a b ⊍ₖ symPair a c; let M := P ❘ₖ R ❘ₖ Q
    let I := (𝐈ₖ : Sym V (.rel k k)) ↾ₖ symFldCls P; let J := (𝐈ₖ : Sym V (.rel l l)) ↾ₖ symFldCls Q
    QThm S (imp (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
        fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => a ∈ₖ α)) (b ≠ₖ c))
      (QF.and (QF.and (QF.and (QF.and (.neg (QF.printed95_42 R P Q M)) (.neg (QF.printed95_43 R P Q I J)))
        (.neg (QF.printed95_431 R P Q R I J))) (.neg (QF.printed95_44 R P Q M I J)))
        (.neg (QF.printed95_45 R P Q I P J Q)))) :=
  let Q := symPair b b; let R := symPair a b ⊍ₖ symPair a c; let M := P ❘ₖ R ❘ₖ Q
  let I := (𝐈ₖ : Sym V (.rel k k)) ↾ₖ symFldCls P; let J := (𝐈ₖ : Sym V (.rel l l)) ↾ₖ symFldCls Q
  let D := symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let O := symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => a ∈ₖ α
  let H := QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) D) O) (b ≠ₖ c)
  let G := fun N : Sym V (.rel k l) => symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => N ∈ₖ lam
  have gQ : QThm S (symGiven Q) := qgivenPair b b
  have gR : QThm S (symGiven R) := qgivenRUnion _ _
  have h2 : QThm S (imp H (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) D)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have p : QThm S (imp H (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := qsyl h2 (QL.t3_26 _ _)
  have d : QThm S (imp H D) := qsyl h2 (QL.t3_27 _ _)
  have e : QThm S (imp H (b ≠ₖ c)) := QL.t3_27 _ _
  have o : QThm S (imp H (a ∈ₖ symBegCls P̆ₖ)) := qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    (qiffMp ((qrelBeg.is (qkfunConv.1 P)).at (qextMemCls a)))
  have bb : ∀ {K : QF V}, QThm S (imp K (symHolds b Q b)) := qpairHas (qput hb) (qput hb)
  have ab : ∀ {K : QF V}, QThm S (imp K (symHolds a R b)) :=
    qsyl (qsyl (qpairHas (qput ha) (qput hb)) (QL.t2_2 _ _)) (qiffMpr (qsym23_34 _ _ _ _))
  have aP : QThm S (imp H (a ∈ₖ symDomCls P̆ₖ)) := qsyl o (qsyl (qiffMp (qsym22_32 _ _ _)) (QL.t3_26 _ _))
  have fa : QThm S (imp H (a ∈ₖ symFldCls P)) := qdomOut aP fun _ => qfieldRight (qconvOut (QL.t3_27 _ _))
  have ii : ∀ {j : Arg} {x : Sym V j} {K : QF V}, QThm S (symGiven x) → QThm S (imp K (symHolds x 𝐈ₖ x)) := fun g =>
    qput (QThm.mp ((Arg.isKind _).reflX g) (qiffMpr (q50_1 _ _)))
  have xb : QThm S (imp H (symHolds a (I ❘ₖ R ❘ₖ J) b)) :=
    qprodIn (qprodIn (qlimIn (ii ha) fa) ab) (qlimIn (ii hb) (qfieldLeft bb))
  have xn : QThm S (imp H (.neg (G (I ❘ₖ R ❘ₖ J)))) := qforkNo o hc xb fun _ =>
    qprodOut (QL.t3_27 _ _) fun _ => qofPairClash (qweak (qweak e)) (qlimR (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
  have yb : QThm S (imp H (symHolds a (P̆ₖ ❘ₖ M ❘ₖ Q̆ₖ) b)) := qdomOut aP fun _ =>
    qprodIn (qprodIn (QL.t3_27 _ _) (qprodIn (qprodIn (qconvOut (QL.t3_27 _ _)) ab) bb)) (qconvIn bb)
  have yn : QThm S (imp H (.neg (G (P̆ₖ ❘ₖ M ❘ₖ Q̆ₖ)))) := qforkNo o hc yb fun _ =>
    qprodOut (QL.t3_27 _ _) fun _ => qofPairClash (qweak (qweak e)) (qfieldLeft (qconvOut
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
  have m0 : QThm S (imp H (G R)) := qequiSelf P Q (qput gR)
  have m : QThm S (imp H (G M)) := qequiStep m0
  have mne : QThm S (imp H (M ≠ₖ R)) := qabsurd (qprodOut (P := P ❘ₖ R) (Q := Q)
    (qextPut (G := fun N => symHolds a N b) (qextHoldsAny a b) (QL.t3_27 _ _) ab) fun _ => qprodOut (qsyl (QL.t3_27 _
      _) (QL.t3_26 _ _)) fun _ =>
      qendClash (qweak (qweak (qweak o))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
  have q : QThm S (imp H (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qoneL (qput (qpairOne b b))
  have dq : QThm S (imp H (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) :=
    qsubNaming qrelCdom qrelDom (qput gQ) (qput gQ) (qput (q10_11 fun _ => qcdomOut (QL.t2_08 _) fun _ =>
      qdomHas (qsyl (qcomp (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qpairAt _ _ _ _))) (QL.t3_27 _ _))
        (qput ((Arg.isKind _).reflX hb))) (qiffMpr (qpairAt _ _ _ _)))))
  have h41 := qcomp (qcomp (qcomp p q) d) dq
  have h382 : QThm S (imp H (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))) :=
    qsyl (qmprIff (qexIn (G := fun X => X ∈ₖ symBegCls P̆ₖ ∩ₖ symDomCls R) (qextMem _) (qput ha) (qmeetIn o (qdomHas
      ab)))
      (qrelBeg.at2Under qrelDom (qput (qkfunConv.1 P)) (qput gR) (G := fun α β => ∃!ₖ (α ∩ₖ β))
        (fun β => (qmapInterL β).ext qextNonempty) fun α => qextNonemptyInter α)) (QL.t2_2 _ _)
  have h43 := qcomp h41 h382
  have iP : QThm S (imp H (symPotid P fun lam => I ∈ₖ lam)) := qput (qpotidSelf hP)
  have jQ : QThm S (imp H (symPotid Q fun lam => J ∈ₖ lam)) := qput (qpotidSelf gQ)
  have pP : QThm S (imp H (symPotid P fun lam => P ∈ₖ lam)) := qpotToId (qput (q91_351 hP))
  have qQ : QThm S (imp H (symPotid Q fun lam => Q ∈ₖ lam)) := qpotToId (qput (q91_351 gQ))
  have cd : ∀ {j : Arg} (X : Sym V (.rel j j)), QThm S (symCdomCls X ⊂ₖ symFldCls X) := fun _ =>
    q10_11 fun _ => qcdomOut (QL.t2_08 _) fun _ => qfieldRight (QL.t3_27 _ _)
  have dm : ∀ {j : Arg} (X : Sym V (.rel j j)), QThm S (symDomCls X ⊂ₖ symFldCls X) := fun _ =>
    q10_11 fun _ => qdomOut (QL.t2_08 _) fun _ => qfieldLeft (QL.t3_27 _ _)
  have e1 : QThm S (imp H (P ❘ₖ I ❘ₖ R ❘ₖ J ❘ₖ Q =ₖ M)) := qeqTransUnder (qput (qsym34_21 (P ❘ₖ I ❘ₖ R) J Q))
    (qprodSides R (qlimCdomUnder (qput hP) (qput (cd P))) (qlimDomUnder (qput gQ) (qput (dm Q))))
  have e3 : QThm S (imp H (I ❘ₖ P ❘ₖ R ❘ₖ (Q ❘ₖ J) =ₖ M)) :=
    qprodSides R (qlimDomUnder (qput hP) (qput (dm P))) (qlimCdomUnder (qput gQ) (qput (cd Q)))
  have g : ∀ {X : Sym V (.rel k l)}, QThm S (imp H (X =ₖ M)) → QThm S (imp H (G X)) := fun u => qequiMove m
    (qturnUnder u)
  qcomp (qcomp (qcomp (qcomp (qdenyTwo h41 (qequiOther m mne) yn)
      (qdenyTwo h43 (qcomp (qcomp iP jQ) (g e1)) xn))
      (qabsurd (qclash (qimpMpH (qweak (qcomp (qcomp (qcomp (qcomp h43 iP) jQ) m0) (g e1))) (QL.t3_27 _ _)) (qweak
        xn))))
      (qdenyTwo (qcomp (qcomp h43 iP) jQ) (qcomp m (g (qeqTransUnder (qput (qfactorAssoc I P R Q J)) e3))) xn))
    (qabsurd (qclash (qimpMpH (qweak m) (qsyl (qimpMpH (qweak (qcomp h43 (qcomp (qcomp (qcomp (qcomp iP pP) jQ) qQ)
      (g (qeqTransUnder (qput (qsym34_21 (I ❘ₖ P ❘ₖ R) Q J)) e3))))) (QL.t3_27 _ _)) (QL.t3_27 _ _))) (qweak xn)))
/-- ✱95·62 is false as printed, wherever there is a P in 1 → 1 with D'P ⊂ ᗡ'P and a member of B⃗'P̆. Q is P̆ and R is I
    ↾ B⃗'P̆, so that the hypothesis holds. s'gen'P is Λ, since B⃗'P is, and s'gen'Q has the member of B⃗'P̆. -/
theorem check_star95_62_as_printed [Reducibility S] (P : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => ∃!ₖ α)) (.neg (QF.printed95_62 (𝐈ₖ ↾ₖ symBegCls P̆ₖ) P P̆ₖ))) :=
  let β := symBegCls P̆ₖ
  let R := (𝐈ₖ : Sym V (.rel k k)) ↾ₖ β
  let D := symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β
  let H := QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) D) (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => ∃!ₖ α)
  have gC : QThm S (symGiven P̆ₖ) := qkfunConv.1 P
  have gR : QThm S (symGiven R) := qgivenLimCdom _ _
  have gβ : QThm S (symGiven β) := qgivenInter _ _
  have p : QThm S (imp H (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have d : QThm S (imp H D) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have s : QThm S (imp H (symDomCls P ⊂ₖ symCdomCls P)) := qsubNamed qrelDom qrelCdom d
  have n : QThm S (imp H (∃!ₖ β)) := qsyl (QL.t3_27 _ _) (qiffMp ((qrelBeg.is gC).at qextNonempty))
  have q : QThm S (imp H (P̆ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qconvOne _ _ p
  have dq : QThm S (imp H (symDesc (ᗡₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)) :=
    qsubNaming qrelCdom qrelDom (qput gC) (qput gC) (q10_11_21 fun _ => qded (qcdomOut (QL.t3_27 _ _) fun _ =>
      qcdomOut (qsubTake (qweak (qweak s)) (qdomHas (qconvOut (QL.t3_27 _ _)))) fun _ => qdomHas (qconvIn (QL.t3_27 _
        _))))
  have dR : QThm S (symDomCls R =ₖ β) := qsymEqI (qkfunDom.1 R) gβ fun _ => qiffI
    (qdomOut (QL.t2_08 _) fun y => qextPut (G := fun X => X ∈ₖ β) (Y := Arg.app k y) (qextMem _) (qsyl (qlimL
      (QL.t3_27 _ _)) (qiffMp (q50_1 _ _))) (qlimR (QL.t3_27 _ _)))
    (qdomHas (qlimIn (qput (QThm.mp ((Arg.isKind _).refl _) (qiffMpr (q50_1 _ _)))) (QL.t2_08 _)))
  have cR : QThm S (symCdomCls R =ₖ β) := qsymEqI (qkfunCdom.1 R) gβ fun _ => qiffI
    (qcdomOut (QL.t2_08 _) fun _ => qlimR (QL.t3_27 _ _))
    (qcdomHas (qlimIn (qput (QThm.mp ((Arg.isKind _).refl _) (qiffMpr (q50_1 _ _)))) (QL.t2_08 _)))
  have hp := qcomp (qcomp (qcomp (qcomp (qcomp (qcomp p q) (qlimIdentOne (H := H) β)) d) dq)
    (qeqNaming qrelDom qrelBeg (qput gR) (qput gC) (qput dR))) (qeqNaming qrelCdom qrelBeg (qput gR) (qput gC) (qput
      cR))
  have z : QThm S (imp H (sʻ𝐠𝐞𝐧ʻP =ₖ Λₖ)) := qeqTransUnder (qgenAnc (qoneL p)) (qclsEqUnder (qput ((qkfunImg _).1 _))
    (qput qgivenNull) fun _ => qiffIn (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_1 _ _ _))) fun _ =>
      (have b := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qsym22_32 _ _ _))
       qclash (qsubTake (qweak (qweak s)) (qsyl b (QL.t3_26 _ _))) (qsyl b (QL.t3_27 _ _))))
      (qclash (QL.t3_27 _ _) (qput (qsym24_105 _))))
  have w : QThm S (imp H (∃!ₖ sʻ𝐠𝐞𝐧ʻP̆ₖ)) := qexOut n fun _ => qexIn (qextMem _) (qput ((Arg.isKind _).red_p _))
    (qsyl (qexIn (G := fun α => QF.and (α ∈ₖ 𝐠𝐞𝐧ʻP̆ₖ) (_ ∈ₖ α)) (Kind.ext_and (qextMem _) (qextMemCls _)) (qput gβ)
      (qcomp (qgenBeg (qput gC)) (QL.t3_27 _ _))) (qiffMpr (q40_11 _ _)))
  qabsurd (qclash (qweak w) (qsyl (qsyl (qextGet (G := fun α => symHolds α 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻP̆ₖ)) (qextHoldsL 𝐬𝐦ₖ _) (qweak z)
    (qimpMpH (qweak hp) (QL.t3_27 _ _))) (qsyl (qsimTurn _ _) (qiffMp (q73_47 _)))) (qsym24_51 _)))
/-- For relations between terms ✱95·1, ✱95·21 and ✱95·221 hold as printed: each premise on a letter is a theorem there.
    -/
theorem check_star95_terms [Reducibility S] {a b : Ty} (P : Sym V (.rel (.ind a) (.ind a)))
    (Q U : Sym V (.rel (.ind b) (.ind b))) (R M : Sym V (.rel (.ind a) (.ind b))) :
    QThm S (iff (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symAll fun μ => imp (QF.and (R ∈ₖ μ)
      (symAll fun N => imp (N ∈ₖ μ) (P ❘ₖ N ❘ₖ Q ∈ₖ μ))) (M ∈ₖ μ))) ∧
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symEx fun T => symEx fun U => QF.and
      (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => T ∈ₖ lam ∪ₖ κ) (symPot Q fun lam => symDesc
      (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) ∧
    QThm S (imp (symPot Q fun lam => U ∈ₖ lam) (symEx fun T => QF.and (symPot P fun lam => T ∈ₖ lam)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) :=
  ⟨q95_1 P Q M (Arg.given_rel R),
    q95_21 R M (Arg.given_rel P) (Arg.given_rel Q),
    q95_221 Q U (Arg.given_rel R) (Arg.given_rel P)⟩
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱95·1 is not a theorem for every Lean function R of the type of a relation between classes, in any system: if no φ!
    gives R, then R ∈ μ is false for every μ, so that the right side holds, and the left, which is about (P ✱ Q)'R,
    asserts that some φ! gives R. -/
theorem not_qthm_star95_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symAll fun μ => imp (QF.and (R ∈ₖ μ)
        (symAll fun N => imp (N ∈ₖ μ) (P ❘ₖ N ❘ₖ Q ∈ₖ μ))) (M ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedRel))) (qassertsFn _ _ _)
      (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_26 _ _) (qmemGiven _ _))))
/-- ✱95·13 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about (P ✱ Q)'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star95_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => R ∈ₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel)) (qassertsFn _ _ _))
/-- ✱95·131 is not a theorem for every Lean function R of the type of a relation between classes, in any system: it is
    about (P ✱ Q)'R, and so asserts that some φ! gives R. -/
theorem not_qthm_star95_131_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ R ❘ₖ Q ∈ₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel)) (qassertsFn _ _ _))
/-- ✱95·21 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at M = R
    = Λ̇ the hypothesis holds, and the consequent, which is about Pot'P, asserts that some φ! gives P. -/
theorem not_qthm_star95_21_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl))
        (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symEx fun T => symEx fun U => QF.and
        (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => T ∈ₖ lam ∪ₖ κ) (symPot Q fun lam => symDesc
        (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp qgivenRNull (qequiSelf _ _ (QL.t2_08 _))) (qthm_withRed
      (h Λ̇ₖ Λ̇ₖ taggedRel Λ̇ₖ))) (qassertsEx fun _ => qassertsEx fun _ => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qpotGiven _ _))))
/-- ✱95·21 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at M = R
    = Λ̇ the hypothesis holds, and the consequent, which is about Pot'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star95_21_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl))
        (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symEx fun T => symEx fun U => QF.and
        (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => T ∈ₖ lam ∪ₖ κ) (symPot Q fun lam => symDesc
        (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp qgivenRNull (qequiSelf _ _ (QL.t2_08 _))) (qthm_withRed
      (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedRel))) (qassertsEx fun _ => qassertsEx fun _ => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _)
      (qpotGiven _ _))))
/-- ✱95·211 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at M =
    R = Q = Λ̇ the hypothesis holds, and the consequent, which is about Pot'P, asserts that some φ! gives P. -/
theorem not_qthm_star95_211_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β) (symDesc ((P ∗ₖ Q) ʻₖ R)
        fun lam => M ∈ₖ lam)) (symEx fun T => symEx fun U => QF.and (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ)
        fun κ => T ∈ₖ lam ∪ₖ κ) (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T ❘ₖ R ❘ₖ U))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (QThm.mp (qnullRelSides Λₖ (symFldCls _)).2
      (qiffMpr ((qrelCdom.is qgivenRNull).at2 (qrelField.is qgivenRNull) (G := fun α β => α ⊂ₖ β)
      (fun _ => qextSubL _) fun _ => qextSubR _))) (QThm.mp qgivenRNull (qequiSelf _ _ (QL.t2_08 _)))) (qthm_withRed
      (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedRel))) (qassertsEx fun _ => qassertsEx fun _ => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qpotGiven _ _))))
/-- ✱95·212 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at M =
    R = P = Λ̇ the hypothesis holds, and the consequent, which is about Pot'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star95_212_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β) (symDesc ((P ∗ₖ Q) ʻₖ R)
        fun lam => M ∈ₖ lam)) (symEx fun T => symEx fun U => QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
        (symPot Q fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (QThm.mp (qnullRelSides (symFldCls _) Λₖ).1
      (qiffMpr ((qrelDom.is qgivenRNull).at2 (qrelField.is qgivenRNull) (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _)
      fun _ => qextSubR _))) (QThm.mp qgivenRNull (qequiSelf _ _ (QL.t2_08 _)))) (qthm_withRed
      (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedRel))) (qassertsEx fun _ => qassertsEx fun _ => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _)
      (qpotGiven _ _))))
/-- ✱95·221 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at T =
    Q = Λ̇ the hypothesis holds, and the consequent, which is about (P ✱ Q)'R, asserts that some φ! gives R. -/
theorem not_qthm_star95_221_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (U : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symPot Q fun lam => U ∈ₖ lam) (symEx fun T => QF.and (symPot P fun lam => T ∈ₖ lam)
        (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (q91_351 qgivenRNull) (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel Λ̇ₖ)))
      (qassertsEx fun _ => qsyl (QL.t3_27 _ _) (qassertsFn _ _ _)))
/-- ✱95·221 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at T =
    Q = Λ̇ the hypothesis holds, and the consequent, which is about Pot'P, asserts that some φ! gives P. -/
theorem not_qthm_star95_221_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (U : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symPot Q fun lam => U ∈ₖ lam) (symEx fun T => QF.and (symPot P fun lam => T ∈ₖ lam)
        (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (q91_351 qgivenRNull) (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedRel)))
      (qassertsEx fun _ => qsyl (QL.t3_26 _ _) (qpotGiven _ _)))
/-- ✱95·222 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at S =
    P = Λ̇ the hypothesis holds, and the consequent, which is about (P ✱ Q)'R, asserts that some φ! gives R. -/
theorem not_qthm_star95_222_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symPot P fun lam => T ∈ₖ lam) (symEx fun U => QF.and (symPot Q fun lam => U ∈ₖ lam)
        (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (q91_351 qgivenRNull) (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel Λ̇ₖ)))
      (qassertsEx fun _ => qsyl (QL.t3_27 _ _) (qassertsFn _ _ _)))
/-- ✱95·222 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at S =
    P = Λ̇ the hypothesis holds, and the consequent, which is about Pot'Q, asserts that some φ! gives Q. -/
theorem not_qthm_star95_222_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symPot P fun lam => T ∈ₖ lam) (symEx fun U => QF.and (symPot Q fun lam => U ∈ₖ lam)
        (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (q91_351 qgivenRNull) (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedRel)))
      (qassertsEx fun _ => qsyl (QL.t3_26 _ _) (qpotGiven _ _)))
/-- the kind of the relations between individuals -/
local notation "rl" => Arg.rel (Arg.ind Ty.ind) (Arg.ind Ty.ind)
/-- A Lean function that looks at how a relation N between individuals is written, as `retag` does: where N is φ!(x̂, ŷ)
    it says that φ has the tag `false`, and else p ⊃ p, so that it holds of every relative product. -/
def markWritten (N : Sym tagModel.den rl) : QF tagModel.den := match N () () with
  | .app2 (a := a) (b := b) (k := j) f _ _ => .app1 (a := Ty.fn2 a b j) (k := 0) (tagModel.lam1 fun f => !f.2) f
  | .atom .. | .app1 .. | .neg _ | .or .. | .all _ => imp (.atom "φ" []) (.atom "φ" [])
/-- That what is had of φ! by this mark is had of every identical θ! is not a theorem of any system. -/
theorem not_qthm_markWritten (S : Sys tagModel.den) :
    ¬ QThm S (.all fun φ : tagModel.den (Arg.ty rl) => .all fun θ : tagModel.den (Arg.ty rl) =>
      imp (markWritten (Arg.app rl φ)) (imp (Arg.app rl θ =ₖ Arg.app rl φ) (markWritten (Arg.app rl θ)))) :=
  not_qthm_of_countermodel tagModel rfl
/-- ✱95·11 is not a theorem for every Lean function φ of a relation, in any system: with P = Q = Λ̇ and the φ that looks
    at how a relation is written φ(P | N | Q) holds for every N, and (P ✱ Q)'R has every relation identical with R
    among its members. -/
theorem not_qthm_star95_11_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den rl) (P : Sym tagModel.den rl) (Q : Sym tagModel.den rl)
        (φ : Sym tagModel.den rl → QF tagModel.den),
      QThm S (imp (QF.and (φ R) (symAll fun N => imp (φ N) (φ (P ❘ₖ N ❘ₖ Q)))) (symAll fun M => imp
        (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (φ M))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_markWritten ⟨S.compr, true, S.style⟩ (q10_11 fun φ => q10_11 fun θ => qded (qimpMpH
    (qextPut (qextMemDesc _) (QL.t3_27 _ _) (qequiSelf Λ̇ₖ Λ̇ₖ (qput ((Arg.isKind rl).red_p φ))))
    (qweak (qsyl (qcomp (QL.t2_08 _) (qput (q10_11 fun _ => qput (QL.t2_08 _))))
      (qsyl (qthm_withRed (h (Arg.app rl φ) Λ̇ₖ Λ̇ₖ markWritten)) (q10_1 _ θ))))))
/-- ✱95·14 is not one either, for the same φ. -/
theorem not_qthm_star95_14_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den rl) (P : Sym tagModel.den rl) (Q : Sym tagModel.den rl)
        (φ : Sym tagModel.den rl → QF tagModel.den),
      QThm S (imp (QF.and (φ R) (symAll fun N => imp (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => N ∈ₖ lam) (φ N))
        (φ (P ❘ₖ N ❘ₖ Q)))) (symAll fun M => imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (φ M))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_markWritten ⟨S.compr, true, S.style⟩ (q10_11 fun φ => q10_11 fun θ => qded (qimpMpH
    (qextPut (qextMemDesc _) (QL.t3_27 _ _) (qequiSelf Λ̇ₖ Λ̇ₖ (qput ((Arg.isKind rl).red_p φ))))
    (qweak (qsyl (qcomp (QL.t2_08 _) (qput (q10_11 fun _ => qput (QL.t2_08 _))))
      (qsyl (qthm_withRed (h (Arg.app rl φ) Λ̇ₖ Λ̇ₖ markWritten)) (q10_1 _ θ))))))
/-- Nor is ✱95·12, for the same φ: with P = Q = Λ̇ and R = V̇ every relation identical with Λ̇ is a member of (P ✱ Q)'R
    other than R. -/
theorem not_qthm_star95_12_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den rl) (P : Sym tagModel.den rl) (Q : Sym tagModel.den rl)
        (φ : Sym tagModel.den rl → QF tagModel.den),
      QThm S (imp (symAll fun M => imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (φ (P ❘ₖ M ❘ₖ Q)))
        (symAll fun N => imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => symDesc (ιₖ ʻₖ R) fun κ => N ∈ₖ lam −ₖ κ)
        (φ N))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have e : ∀ θ, QThm ⟨S.compr, true, S.style⟩ (imp (Arg.app rl θ =ₖ (Λ̇ₖ : Sym tagModel.den rl))
      (Arg.app rl θ =ₖ (Λ̇ₖ : Sym tagModel.den rl) ❘ₖ 𝐕̇ₖ ❘ₖ (Λ̇ₖ : Sym tagModel.den rl))) := fun _ =>
    qeqTransUnder (QL.t2_08 _) (qput (qsymEqRI qgivenRNull (qgivenRProd _ _) fun _ _ => qiffI
      (qclash (QL.t2_08 _) (qput (qrnone _ _))) (qprodOut (QL.t2_08 _) fun _ => qclash (qsyl (QL.t3_27 _ _)
        (QL.t3_27 _ _)) (qput (qrnone _ _)))))
  not_qthm_of_countermodel tagModel rfl (S := ⟨S.compr, true, S.style⟩)
    (p := .all fun θ : tagModel.den (Arg.ty rl) =>
      imp (Arg.app rl θ =ₖ (Λ̇ₖ : Sym tagModel.den rl)) (markWritten (Arg.app rl θ))) (q10_11 fun _ => qimpMpH
    (qequiOther (qextPut (qextMemDesc _) (e _) (qequiStep (qequiSelf Λ̇ₖ Λ̇ₖ (qput qgivenRUniv))))
      (qextPut (G := fun X => X ≠ₖ 𝐕̇ₖ) (qextNeg (Kind.ext_eqL (Arg.isKind _) _)) (QL.t2_08 _)
        (qput (qsym25_1 () ()))))
    (qput (QThm.mp (QThm.mp (q10_11 fun _ => qput (QL.t2_08 _)) (qthm_withRed (h 𝐕̇ₖ Λ̇ₖ Λ̇ₖ markWritten)))
      (q10_1 _ _))))
end CounterModels
end PM

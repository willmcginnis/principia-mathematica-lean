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

  State of the file: a draft. All 58 and the two without a number are stated; a proof that is still to be written is
  `sorry`. PM's S and S' are `T` and `T'` in Lean, where S names the system, and PM's T and T' are `U` and `U'`.

  Types. P relates things of a kind k, Q things of a kind l, and R and the members M of (P ✱ Q)'R things of k to things
  of l. (P ‖ Q)_✱ is ✱90·01 for a relation between such relations. In ✱95·33, ·351 and ·352 the letters among S, S', T
  and T' that no hypothesis binds to P or Q have types of their own, m and n.

  Descriptions. (P ✱ Q)'R is R⃗'Y for the relation (P ‖ Q)_✱, and has the proposition for its scope. A proposition about
  it asserts that some φ! gives R (`qequiAt`).

  Conditions that PM does not print. 8 of the 60 have a premise, on 11 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱95·211.
  - On Q: ✱95·212.
  - On R: ✱95·1, ·13 and ·131.
  - On P and Q: ✱95·21.
  - On R and P: ✱95·221.
  - On R and Q: ✱95·222.

  φ in ✱95·11, ·12 and ·14 stands for a function of a relation, and has the premise that identical relations have
  equivalent φ, as ψ has in ✱71·32.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In D'ṡ'(P ✱ Q)'R the inner description has the scope of ✱30·02 (`QF.symFnVia`). "Hp
  ✱95·304" and the like are written out in Lean.

  Brackets. S̆ | S | S' | N | T' | T | T̆ and the like are grouped from the left.

  The false propositions. Eight of the 58 are false in the print and are mended here as the second edition has them:
  ✱95·37 (`check_star95_37_as_printed`), ✱95·411 (`check_star95_411_as_printed`), ✱95·42, ·43, ·431, ·44 and ·45, which
  lean on ✱95·411, and ✱95·62. The last six can fail only where some type is infinite, and are not refuted here. In
  ✱95·46 a sign is mended without which its hypothesis cannot be met. In a finite type D'P ⊂ ᗡ'P and P ∈ Cls → 1 give
  D'P = ᗡ'P, so that B⃗'P̆ is null and most of ✱95·36 to ✱95·62 says nothing.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. The formulas are those of the print but for these. Lines (4) and (5) of the Dem.
  of ✱95·7 and line (1) of that of ✱95·302 have a wrong letter in the print.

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
/-- ✱95·1 `⊢ :: M ∈ (P ✱ Q)'R . ≡ :. R ∈ μ : N ∈ μ . ⊃_N . P | N | Q ∈ μ : ⊃_μ . M ∈ μ`. R has the premise that some φ!
    gives it, which PM does not print. -/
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
/-- ✱95·11 `⊢ :. φR : φN . ⊃_N . φ(P | N | Q) : ⊃ : M ∈ (P ✱ Q)'R . ⊃_M . φM`. φ has the premise that identical things
    have equivalent φ, which PM does not print. -/
theorem q95_11 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {φ : Sym V (.rel k l) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k l)) φ) :
    QThm S (imp (QF.and (φ R) (symAll fun N => imp (φ N) (φ (P ❘ₖ N ❘ₖ Q)))) (symAll fun M => imp
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (φ M))) :=
  have h := QL.t3_27 (S := S) (φ R) (symAll fun N => imp (φ N) (φ (P ❘ₖ N ❘ₖ Q)))
  q10_11_21 fun _ => qded (qequiInd hφ (QL.t3_27 _ _) (fun ν => qimpMpH (QL.t3_27 _ _) (qweak (qweak (qsyl h
    (q10_1 (fun ν => imp (φ (Arg.app (.rel k l) ν)) (φ (P ❘ₖ Arg.app (.rel k l) ν ❘ₖ Q))) ν)))))
    (qweak (QL.t3_26 _ _)))
/-- ✱95·12 `⊢ :. M ∈ (P ✱ Q)'R . ⊃_M . φ(P | M | Q) : ⊃ : N ∈ (P ✱ Q)'R − ι'R . ⊃_N . φN`. φ has the premise that
    identical things have equivalent φ, which PM does not print. -/
theorem q95_12 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {φ : Sym V (.rel k l) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k l)) φ) :
    QThm S (imp (symAll fun M => imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (φ (P ❘ₖ M ❘ₖ Q)))
      (symAll fun N => imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => symDesc (ιₖ ʻₖ R) fun κ => N ∈ₖ lam −ₖ κ)
      (φ N))) := sorry
/-- ✱95·13 `⊢ . R ∈ (P ✱ Q)'R` [✱95·1] R has the premise that some φ! gives it, which PM does not print. -/
theorem q95_13 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => R ∈ₖ lam) :=
  QThm.mp hR (qequiSelf P Q (QL.t2_08 _))
/-- P | M | Q ∈ (P ✱ Q)'R under H, from M ∈ (P ✱ Q)'R under H (✱95·132). -/
theorem qequiStep [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} {Q : Sym V (.rel l l)} {R M : Sym V (.rel k l)}
    (h : QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam))) :
    QThm S (imp H (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ M ❘ₖ Q ∈ₖ lam)) :=
  have h' := qsyl h (qiffMp (qequiAt P Q R M))
  qsyl (qancStepBack (qsyl (qsyl h' (qholdsLeft _ _ _)) ((qrelPar P Q).here M)) h') (qiffMpr (qequiAt P Q R _))
/-- ✱95·131 `⊢ . P | R | Q ∈ (P ✱ Q)'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q95_131 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ R ❘ₖ Q ∈ₖ lam) :=
  QThm.mp hR (qequiStep (qequiSelf P Q (QL.t2_08 _)))
/-- ✱95·132 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . P | M | Q ∈ (P ✱ Q)'R` [✱90·172 P ‖ Q/R . ✱43·102] -/
theorem q95_132 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ M ❘ₖ
      Q ∈ₖ lam)) :=
  qequiStep (QL.t2_08 _)
/-- ✱95·14 `⊢ :. φR : N ∈ (P ✱ Q)'R . φN . ⊃_N . φ(P | N | Q) : ⊃ : M ∈ (P ✱ Q)'R . ⊃_M . φM`. φ has the premise that
    identical things have equivalent φ, which PM does not print. -/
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
/-- ✱95·21 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Pot'P ∪ ι'I . T ∈ Pot'Q ∪ ι'I . M = S | R | T`. P and Q have the
    premise that some φ! gives each, which PM does not print. -/
theorem q95_21 [Reducibility S] (R : Sym V (.rel k l)) (M : Sym V (.rel k l))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) {Q : Sym V (.rel l l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symEx fun T => symEx fun U => QF.and
      (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => T ∈ₖ lam ∪ₖ κ) (symPot Q fun lam => symDesc
      (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) := sorry
/-- ✱95·211 `⊢ : ᗡ'R ⊂ C'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Pot'P ∪ ι'I . T ∈ Potid'Q . M = S | R | T`. P has the
    premise that some φ! gives it, which PM does not print. -/
theorem q95_211 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (M : Sym V (.rel k l))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symEx fun T => symEx fun U => QF.and
      (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => T ∈ₖ lam ∪ₖ κ)
      (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T ❘ₖ R ❘ₖ U))) := sorry
/-- ✱95·212 `⊢ : D'R ⊂ C'P . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Potid'P . T ∈ Pot'Q ∪ ι'I . M = S | R | T` [Proof as in
    ✱95·211] Q has the premise that some φ! gives it, which PM does not print. -/
theorem q95_212 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (M : Sym V (.rel k l))
    {Q : Sym V (.rel l l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symEx fun T => symEx fun U => QF.and
      (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPot Q fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ
      κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) := sorry
/-- ✱95·22 `⊢ : D'R ⊂ C'P . ᗡ'R ⊂ C'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Potid'P . T ∈ Potid'Q . M = S | R | T` [Proof
    as in ✱95·211] -/
theorem q95_22 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => M ∈ₖ lam)) (symEx fun T => symEx fun U => QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid Q fun lam => U ∈ₖ lam)) (M =ₖ T ❘ₖ R ❘ₖ U))) := sorry
/-- ✱95·221 `⊢ : T ∈ Pot'Q . ⊃ . (∃S) . S ∈ Pot'P . S | R | T ∈ (P ✱ Q)'R`. R and P have the premise that some φ! gives
    each, which PM does not print. -/
theorem q95_221 [Reducibility S] (Q : Sym V (.rel l l)) (U : Sym V (.rel l l))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (imp (symPot Q fun lam => U ∈ₖ lam) (symEx fun T => QF.and (symPot P fun lam => T ∈ₖ lam)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) := sorry
/-- ✱95·222 `⊢ : S ∈ Pot'P . ⊃ . (∃T) . T ∈ Pot'Q . S | R | T ∈ (P ✱ Q)'R` [Proof as in ✱95·221] R and Q have the
    premise that some φ! gives each, which PM does not print. -/
theorem q95_222 [Reducibility S] (P : Sym V (.rel k k)) (T : Sym V (.rel k k))
    {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {Q : Sym V (.rel l l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (symPot P fun lam => T ∈ₖ lam) (symEx fun U => QF.and (symPot Q fun lam => U ∈ₖ lam)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) := sorry
/-- ✱95·23 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . M(P_st | Q_ts)R` -/
theorem q95_23 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symHolds M (P₍ₛₜ₎ₖ ❘ₖ Q₍ₜₛ₎ₖ) R)) := sorry
/-- ✱95·24 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . M(Q_ts | P_st)R` [Proof as in ✱95·23] -/
theorem q95_24 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symHolds M (Q₍ₜₛ₎ₖ ❘ₖ P₍ₛₜ₎ₖ) R)) := sorry

/-! ## ✱95·3 to ✱95·383: domains of the members -/
/-- ✱95·3 `⊢ :. ∃̇!R . ᗡ'Q ⊂ D'Q . ᗡ'R ⊂ D'Q . ⊃ : T ∈ Potid'Q . ⊃ . ∃̇!R | T` -/
theorem q95_3 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (∃̇!ₖ R) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (symPotid Q fun lam => U ∈ₖ lam)
      (∃̇!ₖ (R ❘ₖ U)))) := sorry
/-- ✱95·301 `⊢ :. ∃̇!R . D'P ⊂ ᗡ'P . D'R ⊂ ᗡ'P . ⊃ : S ∈ Potid'P . ⊃ . ∃̇!S | R` [Proof as in ✱95·3] -/
theorem q95_301 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (∃̇!ₖ R) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (imp (symPotid P fun lam => T ∈ₖ lam)
      (∃̇!ₖ (T ❘ₖ R)))) := sorry
/-- ✱95·302 `⊢ :. ᗡ'Q ⊂ D'Q . ᗡ'R ⊂ D'Q . ⊃ : T ∈ Potid'Q . ⊃ . ᗡ'(R | T) ⊂ D'Q`. Line (1) of the Dem. has ᗡ'Q for D'Q
    at the end, in both editions, and is false for T = I ↾ C'Q. -/
theorem q95_302 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β) (symDesc (ᗡₖ ʻₖ R)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (symPotid Q fun lam => U ∈ₖ lam)
      (symDesc (ᗡₖ ʻₖ (R ❘ₖ U)) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))) := sorry
/-- ✱95·303 `⊢ :. D'R ⊂ ᗡ'P . D'P ⊂ ᗡ'P . ⊃ : S ∈ Potid'P . ⊃ . D'(S | R) ⊂ ᗡ'P` [Proof as in ✱95·302] -/
theorem q95_303 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (imp (symPotid P fun lam => T ∈ₖ lam)
      (symDesc (𝐃ₖ ʻₖ (T ❘ₖ R)) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))) := sorry
/-- ✱95·304 `⊢ :. ᗡ'Q ⊂ D'Q . ᗡ'R ⊂ D'Q . D'P ⊂ ᗡ'P . D'R ⊂ ᗡ'P . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . ⊃ . D'(S | R | T) ⊂
    ᗡ'P . ᗡ'(S | R | T) ⊂ D'Q` [✱95·302·303 . ✱34·36] -/
theorem q95_304 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (imp (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam))
      (QF.and (symDesc (𝐃ₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))) := sorry
/-- ✱95·305 `⊢ :. Hp ✱95·304 . ⊃ : M ∈ (P ✱ Q)'R . ⊃ . D'M ⊂ ᗡ'P . ᗡ'M ⊂ D'Q` [✱95·304·22] -/
theorem q95_305 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (QF.and (symDesc (𝐃ₖ ʻₖ M) fun α => symDesc (ᗡₖ ʻₖ P)
      fun β => α ⊂ₖ β) (symDesc (ᗡₖ ʻₖ M) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)))) := sorry
/-- ✱95·31 `⊢ :. Hp ✱95·304 . ∃̇!R . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . ⊃ . ∃̇!S | R | T` -/
theorem q95_31 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (∃̇!ₖ R))
      (imp (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam)) (∃̇!ₖ (T ❘ₖ R ❘ₖ U)))) := sorry
/-- ✱95·32 `⊢ :. Hp ✱95·31 . ⊃ : M ∈ (P ✱ Q)'R . ⊃ . ∃̇!M` [✱95·31·22] -/
theorem q95_32 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc
      (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (∃̇!ₖ R))
      (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (∃̇!ₖ M))) := sorry
/-- ✱95·33 `⊢ : ᗡ'R ⊂ B⃗'Q . ⊃ . ᗡ'(S | R | T) ⊂ T̆''B⃗'Q`. S may relate things of any type to those of R, and T those
    of R to things of any type. -/
theorem q95_33 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (T : Sym V (.rel m k))
    (U : Sym V (.rel l n)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ Ŭₖ ʻʻₖ β)) := sorry
/-- ✱95·34 `⊢ : ᗡ'R ⊂ B⃗'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃T) . T ∈ Potid'Q . ᗡ'M ⊂ T̆''B⃗'Q` [✱95·33·211] -/
theorem q95_34 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symEx fun U => QF.and (symPotid Q fun lam => U ∈ₖ lam)
      (symDesc (ᗡₖ ʻₖ M) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ Ŭₖ ʻʻₖ β))) := sorry
/-- ✱95·35 `⊢ : Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃α) . α ∈ gen'Q . ᗡ'M ⊂ α` [✱95·34 . ✱93·32] -/
theorem q95_35 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (symEx fun α => QF.and (α ∈ₖ 𝐠𝐞𝐧ʻQ)
      (symDesc (ᗡₖ ʻₖ M) fun β => β ⊂ₖ α))) := sorry
/-- ✱95·351 `⊢ :. Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . ⊃ : T, T' ∈ Potid'Q . ∃!ᗡ'(S | R | T) ∩ ᗡ'(S' | R | T') . ⊃ . T = T'`. S
    and S' may relate things of any two types to those of R. -/
theorem q95_351 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (T : Sym V (.rel m k))
    (T' : Sym V (.rel n k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (symPotid Q fun lam => U ∈ₖ lam) (symPotid Q fun lam => U' ∈ₖ lam))
      (symDesc (ᗡₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (ᗡₖ ʻₖ (T' ❘ₖ R ❘ₖ U')) fun β => ∃!ₖ (α ∩ₖ β)))
      (U =ₖ U'))) := sorry
/-- ✱95·352 `⊢ :. P ∈ Cls → 1 . D'R ⊂ B⃗'P̆ . ⊃ : S, S' ∈ Potid'P . ∃!D'(S | R | T) ∩ D'(S' | R | T') . ⊃ . S = S'`
    [Proof as in ✱95·351] T and T' may relate those of R to things of any two types. -/
theorem q95_352 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T T' : Sym V (.rel k k))
    (U : Sym V (.rel l m)) (U' : Sym V (.rel l n)) :
    QThm S (imp (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
      (symDesc (𝐃ₖ ʻₖ (T ❘ₖ R ❘ₖ U)) fun α => symDesc (𝐃ₖ ʻₖ (T' ❘ₖ R ❘ₖ U')) fun β => ∃!ₖ (α ∩ₖ β)))
      (T =ₖ T'))) := sorry
/-- ✱95·36 `⊢ :. Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . ∃̇!R . D'R ⊂ ᗡ'P . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈ Potid'P . T, T' ∈
    Potid'Q . S | R | T = S' | R | T' . ⊃ . T = T'` -/
theorem q95_36 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid P fun lam => T' ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam))
      (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U')) (U =ₖ U'))) := sorry
/-- ✱95·361 `⊢ :. P ∈ Cls → 1 . D'R ⊂ B⃗'P̆ . ∃̇!R . D'P ⊂ ᗡ'P . ᗡ'R ⊂ D'Q . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈ Potid'P . T, T' ∈
    Potid'Q . S | R | T = S' | R | T' . ⊃ . S = S'` [Proof as in ✱95·36] -/
theorem q95_361 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
      (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam)) (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U'))
      (T =ₖ T'))) := sorry
/-- ✱95·37 `⊢ :. P ∈ Cls → 1 . Q ∈ 1 → Cls . D'R ⊂ B⃗'P̆ . ᗡ'R ⊂ B⃗'Q . ∃̇!R . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈
    Potid'P . T, T' ∈ Potid'Q . S | R | T = S' | R | T' . ⊃ . S = S' . T = T'` [✱95·36·361] The print (p. 631) lacks
    ∃̇!R, which both propositions of its hint have. It is false for R = Λ̇: `check_star95_37_as_printed`. The second
    edition has the condition (p. 600). -/
theorem q95_37 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid P fun lam => T' ∈ₖ lam))
      (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam)) (T ❘ₖ R ❘ₖ U =ₖ T' ❘ₖ R ❘ₖ U'))
      (QF.and (T =ₖ T') (U =ₖ U')))) := sorry
/-- ✱95·38 `⊢ :. ∃!B⃗'Q ∩ ᗡ'R . ⊃ : T ∈ Pot'Q . ⊃ . R | T ≠ R` -/
theorem q95_38 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (U : Sym V (.rel l l)) :
    QThm S (imp (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (imp (symPot Q fun lam => U ∈ₖ lam) (R ❘ₖ U ≠ₖ R))) := sorry
/-- ✱95·381 `⊢ :. ∃!B⃗'P̆ ∩ D'R . ⊃ : S ∈ Pot'P . ⊃ . S | R ≠ R` [Proof as in ✱95·38] -/
theorem q95_381 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (imp (symPot P fun lam => T ∈ₖ lam) (T ❘ₖ R ≠ₖ R))) := sorry
/-- ✱95·382 `⊢ :. ∃!B⃗'P̆ ∩ D'R . ∨ . ∃!B⃗'Q ∩ ᗡ'R : ⊃ : S ∈ Pot'P . T ∈ Pot'Q . ⊃ . S | R | T ≠ R` -/
theorem q95_382 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)))
      (imp (QF.and (symPot P fun lam => T ∈ₖ lam) (symPot Q fun lam => U ∈ₖ lam)) (T ❘ₖ R ❘ₖ U ≠ₖ R))) := sorry
/-- ✱95·383 `⊢ :. ∃̇!R : D'R ⊂ B⃗'P̆ . ∨ . ᗡ'R ⊂ B⃗'Q : ⊃ : S ∈ Pot'P . T ∈ Pot'Q . ⊃ . S | R | T ≠ R` [✱95·382 . ✱33·24
    . ✱22·621] -/
theorem q95_383 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (∃̇!ₖ R) (.or (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)))
      (imp (QF.and (symPot P fun lam => T ∈ₖ lam) (symPot Q fun lam => U ∈ₖ lam)) (T ❘ₖ R ❘ₖ U ≠ₖ R))) := sorry

/-! ## ✱95·4 to ✱95·471: equal factors -/
/-- ✱95·4 `⊢ : M ∈ (P ✱ Q)'R . S ∈ Pot'P . T ∈ Pot'Q . S | R | T ∈ (P ✱ Q)'R . ⊃ . S | M | T ∈ (P ✱ Q)'R` -/
theorem q95_4 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
      (symPot P fun lam => T ∈ₖ lam)) (symPot Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ
      R ❘ₖ U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ U ∈ₖ lam)) := sorry
/-- ✱95·41 `⊢ :. P ∈ Cls → 1 . Q ∈ 1 → Cls . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈ Potid'P . T, T' ∈ Potid'Q . ⊃ . S̆ | S
    | S' | N | T' | T | T̆ = S' | N | T'` [✱92·15·151] -/
theorem q95_41 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) (N : Sym V (.rel k l))
    (T T' : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (imp (QF.and (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid P fun lam => T' ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam))
      (T̆ₖ ❘ₖ T ❘ₖ T' ❘ₖ N ❘ₖ U' ❘ₖ U ❘ₖ Ŭₖ =ₖ T' ❘ₖ N ❘ₖ U'))) := sorry
/-- ✱95·411 `⊢ :. Hp ✱95·41 . D'R ⊂ C'P . ᗡ'R ⊂ C'Q . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . M ∈ (P ✱ Q)'R . ⊃ . M = S̆ | S | M
    | T | T̆` [✱95·41·22] The print (p. 632) lacks the two conditions on R, which ✱95·22 needs. It is false without
    them, as for P = Q = Λ̇: `check_star95_411_as_printed`. The second edition has them (p. 601). -/
theorem q95_411 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam) (symPotid Q fun lam => U ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)) (M =ₖ T̆ₖ ❘ₖ T ❘ₖ M ❘ₖ U ❘ₖ Ŭₖ))) := sorry
/-- ✱95·42 `⊢ :. Hp ✱95·411 . ⊃ : M ∈ (P ✱ Q)'R − ι'R . ⊃ . P̆ | M | Q̆ ∈ (P ✱ Q)'R`. The print (p. 632) has Hp ✱95·41
    and is false so; the second edition has Hp ✱95·411 (p. 601). The 1910 form can fail only where some type is
    infinite, so that no instance of it is refuted here. -/
theorem q95_42 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (imp (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => symDesc (ιₖ ʻₖ R) fun κ => M ∈ₖ lam −ₖ κ) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P̆ₖ ❘ₖ M ❘ₖ
      Q̆ₖ ∈ₖ lam))) := sorry
/-- ✱95·43 `⊢ :. Hp ✱95·411 . Hp ✱95·382 . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . P | S | R | T | Q ∈ (P ✱ Q)'R . ⊃ . S | R | T
    ∈ (P ✱ Q)'R`. The print (p. 632) has Hp ✱95·41 for Hp ✱95·411 and is false so; the second edition has ✱95·411 (p.
    602). The 1910 form can fail only where some type is infinite, so that no instance of it is refuted here. -/
theorem q95_43 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (.or (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => ∃!ₖ (α ∩ₖ β)))) (imp (QF.and (QF.and (symPotid P fun lam => T ∈ₖ lam)
      (symPotid Q fun lam => U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => P ❘ₖ T ❘ₖ R ❘ₖ U ❘ₖ Q ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) := sorry
/-- ✱95·431 `⊢ : Hp ✱95·43 . S ∈ Potid'P . T ∈ Potid'Q . M ∈ (P ✱ Q)'R . P | S | M | T | Q ∈ (P ✱ Q)'R . ⊃ . S | M | T ∈
    (P ✱ Q)'R`. Hp ✱95·43 is taken in its mended form. The 1910 form can fail only where some type is infinite, so that
    no instance of it is refuted here. -/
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
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ M ❘ₖ U ∈ₖ lam)) := sorry
/-- ✱95·44 `⊢ :. Hp ✱95·43 . S ∈ Potid'P . T ∈ Potid'Q . ⊃ : M ∈ (P ✱ Q)'R . S | M | T ∈ (P ✱ Q)'R . ⊃ . S | R | T ∈ (P
    ✱ Q)'R`. Hp ✱95·43 is taken in its mended form. The 1910 form can fail only where some type is infinite, so that no
    instance of it is refuted here. -/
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
      U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam))) := sorry
/-- ✱95·45 `⊢ :. Hp ✱95·43 . S, S' ∈ Potid'P . T, T' ∈ Potid'Q . S | S' | R | T' | T ∈ (P ✱ Q)'R . ⊃ : S | R | T ∈ (P ✱
    Q)'R . ≡ . S' | R | T' ∈ (P ✱ Q)'R`. Hp ✱95·43 is taken in its mended form. The 1910 form can fail only where some
    type is infinite, so that no instance of it is refuted here. -/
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
      fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T' ❘ₖ R ❘ₖ U' ∈ₖ lam))) := sorry
/-- ✱95·46 `⊢ :. Hp ✱95·41 . ∃̇!R . D'R ⊂ B⃗'P̆ . ᗡ'R ⊂ B⃗'Q . ⊃ : T ∈ Pot'Q . ⊃ . R | T ∼∈ (P ✱ Q)'R`. The print (p.
    633) has B⃗'Q̆ for B⃗'Q. The hypothesis cannot be met then, ᗡ'Q being contained in D'Q, and ✱95·46 to ✱95·511 say
    nothing. The second edition has B⃗'Q (p. 603). -/
theorem q95_46 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (imp (symPot Q fun lam => U ∈ₖ lam) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => R ❘ₖ U ∼∈ₖ lam))) := sorry
/-- ✱95·47 `⊢ : Hp ✱95·46 . S ∈ Potid'P . T, T' ∈ Potid'Q . S | R | T, S | R | T' ∈ (P ✱ Q)'R . ⊃ . T = T'` -/
theorem q95_47 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T : Sym V (.rel k k)) (U U' : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symPotid P fun lam => T ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam)) (symPotid Q fun lam => U' ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ
      U' ∈ₖ lam)) (U =ₖ U')) := sorry
/-- ✱95·471 `⊢ : Hp ✱95·46 . S, S' ∈ Potid'P . T ∈ Potid'Q . S | R | T, S' | R | T ∈ (P ✱ Q)'R . ⊃ . S = S'` [Proof as
    in ✱95·47] -/
theorem q95_471 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (T T' : Sym V (.rel k k)) (U : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symPotid P fun lam => T ∈ₖ lam)) (symPotid P fun lam => T' ∈ₖ lam)) (symPotid Q fun lam => U ∈ₖ lam))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T ❘ₖ R ❘ₖ U ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => T' ❘ₖ R ❘ₖ
      U ∈ₖ lam)) (T =ₖ T')) := sorry

/-! ## ✱95·51 to ✱95·71: ṡ'(P ✱ Q)'R, and generations that are similar -/
/-- ✱95·51 `⊢ : Hp ✱95·46 . M, M' ∈ (P ✱ Q)'R . ∃!ᗡ'M ∩ ᗡ'M' . ⊃ . M = M'` -/
theorem q95_51 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M M' : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => M ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M' ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ M)
      fun α => symDesc (ᗡₖ ʻₖ M') fun β => ∃!ₖ (α ∩ₖ β))) (M =ₖ M')) := sorry
/-- ✱95·511 `⊢ : Hp ✱95·46 . M, M' ∈ (P ✱ Q)'R . ∃!D'M ∩ D'M' . ⊃ . M = M'` [Proof as in ✱95·51] -/
theorem q95_511 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M M' : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and
      (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc (𝐃ₖ ʻₖ P)
      fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (∃̇!ₖ R)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α ⊂ₖ β))
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => M ∈ₖ lam)) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M' ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ M)
      fun α => symDesc (𝐃ₖ ʻₖ M') fun β => ∃!ₖ (α ∩ₖ β))) (M =ₖ M')) := sorry
/-- ✱95·52 `⊢ : P, Q, R ∈ 1 → 1 . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . D'R ⊂ B⃗'P̆ . ᗡ'R ⊂ B⃗'Q . ⊃ . ṡ'(P ✱ Q)'R ∈ 1 → 1` -/
theorem q95_52 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ β))
      (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := sorry
/-- ✱95·6 `⊢ : D'R ⊂ ᗡ'P . D'P ⊂ ᗡ'P . ᗡ'R = B⃗'Q . Q ∈ 1 → Cls . ⊃ . ᗡ''(P ✱ Q)'R = gen'Q` -/
theorem q95_6 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β)) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => ᗡₖ ʻʻₖ lam =ₖ 𝐠𝐞𝐧ʻQ)) := sorry
/-- ✱95·601 `⊢ : ᗡ'R ⊂ D'Q . ᗡ'Q ⊂ D'Q . D'R = B⃗'P̆ . P ∈ Cls → 1 . ⊃ . D''(P ✱ Q)'R = gen'P̆` [Proof as in ✱95·6] -/
theorem q95_601 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)
      (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc
      (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun β => α =ₖ β)) (P ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) (symDesc ((P ∗ₖ Q) ʻₖ R)
      fun lam => 𝐃ₖ ʻʻₖ lam =ₖ 𝐠𝐞𝐧ʻP̆ₖ)) := sorry
/-- ✱95·61 `⊢ : P, Q, R ∈ 1 → 1 . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . D'R = B⃗'P̆ . ᗡ'R = B⃗'Q . ⊃ . ṡ'(P ✱ Q)'R ∈ 1 → 1 . D'ṡ'(P ✱
    Q)'R = s'gen'P̆ . ᗡ'ṡ'(P ✱ Q)'R = s'gen'Q` [✱95·52·6·601 . ✱41·43·44] -/
theorem q95_61 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α =ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β))
      (QF.and (QF.and (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => ṡʻlam ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      (symDesc (symFnVia 𝐃ₖ (fun lam => ṡʻlam) ((P ∗ₖ Q) ʻₖ R)) fun α => α =ₖ sʻ𝐠𝐞𝐧ʻP̆ₖ))
      (symDesc (symFnVia ᗡₖ (fun lam => ṡʻlam) ((P ∗ₖ Q) ʻₖ R)) fun α => α =ₖ sʻ𝐠𝐞𝐧ʻQ))) := sorry
/-- ✱95·62 `⊢ : Hp ✱95·61 . ⊃ . s'gen'P̆ sm s'gen'Q` [✱95·61 . ✱73·2] The print (p. 635) has gen'P for gen'P̆. Under the
    hypothesis s'gen'P is Λ, so that it is false whenever R is not null. The second edition has P̆ (p. 605). The 1910
    form can fail only where some type is infinite, so that no instance of it is refuted here. -/
theorem q95_62 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q)
      fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ)
      fun β => α =ₖ β)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ β))
      (symHolds (sʻ𝐠𝐞𝐧ʻP̆ₖ) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ))) := sorry
/-- ✱95·63 `⊢ : P, Q ∈ 1 → 1 . ᗡ'P ⊂ D'P . ᗡ'Q ⊂ D'Q . B⃗'P sm B⃗'Q . ⊃ . s'gen'P sm s'gen'Q` -/
theorem q95_63 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ P)
      fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ Q)
      fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ β))
      (symHolds (sʻ𝐠𝐞𝐧ʻP) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻQ))) := sorry
/-- ✱95·64 `⊢ : P, Q ∈ 1 → 1 . ᗡ'P ⊂ D'P . ᗡ'Q ⊂ D'Q . B⃗'P sm B⃗'Q . p'ᗡ''Pot'P = Λ . p'ᗡ''Pot'Q = Λ . ⊃ . D'P sm D'Q`
    [✱95·63 . ✱93·274 . ✱33·181] -/
theorem q95_64 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ
      β)) (symPot P fun lam => pʻᗡₖ ʻʻₖ lam =ₖ Λₖ)) (symPot Q fun lam => pʻᗡₖ ʻʻₖ lam =ₖ Λₖ))
      (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ β)) := sorry
/-- ✱95·65 `⊢ : P, Q ∈ 1 → 1 . ᗡ'P ⊂ D'P . ᗡ'Q ⊂ D'Q . B⃗'P sm B⃗'Q . C'P = P̆_✱''B⃗'P . C'Q = Q̆_✱''B⃗'Q . ⊃ . C'P sm
    C'Q` [✱95·63 . ✱93·36] -/
theorem q95_65 [Reducibility S] (P : Sym V (.rel k k)) (Q : Sym V (.rel l l)) :
    QThm S (imp (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and (P ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))
      (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ P) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc
      (𝐃ₖ ʻₖ Q) fun β => α ⊂ₖ β)) (symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => symHolds α 𝐬𝐦ₖ
      β)) (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ P) fun β => α =ₖ P✱ₖ̆ₖ ʻʻₖ β)) (symDesc (𝐂ₖ ʻₖ Q)
      fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ Q✱ₖ̆ₖ ʻʻₖ β)) (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ Q)
      fun β => symHolds α 𝐬𝐦ₖ β)) := sorry
/-- ✱95·7 `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . B⃗'(R | S) sm B⃗'(S | R)`. Lines (4) and (5) of the Dem. have
    ᗡ'S − ᗡ'R for D'S − ᗡ'R in the print (p. 636); the second edition corrects them (p. 606). -/
theorem q95_7 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symDesc (𝐁ₖ⃗ₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ (T ❘ₖ R)) fun β => symHolds α 𝐬𝐦ₖ β)) := sorry
/-- ✱95·71 `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . s'gen'(R | S) sm s'gen'(S | R)` -/
theorem q95_71 [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symHolds (sʻ𝐠𝐞𝐧ʻ(R ❘ₖ T)) 𝐬𝐦ₖ (sʻ𝐠𝐞𝐧ʻ(T ❘ₖ R)))) := sorry
/-- Without a number, after ✱95·71: `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . C'(R | S) sm C'(S | R)`. PM says
    that ✱95·71 and ✱94·53 or ✱94·54 give this, by ✱93·274·275 and ✱73·71: they "together reconstitute the
    Schröder-Bernstein theorem". -/
theorem q95_71_a [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (symDesc (𝐂ₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐂ₖ ʻₖ (T ❘ₖ R)) fun β => symHolds α 𝐬𝐦ₖ β)) := sorry
/-- Without a number, after ✱95·71: `⊢ : R, S ∈ 1 → 1 . ᗡ'R ⊂ D'S . ᗡ'S ⊂ D'R . ⊃ . C'(R | S) = D'R . C'(S | R) = D'S`.
    The print has "with this hypothesis" for the formula before it. -/
theorem q95_71_b [Reducibility S] (R : Sym V (.rel k l)) (T : Sym V (.rel l k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (T ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) (symDesc (ᗡₖ ʻₖ R) fun α => symDesc
      (𝐃ₖ ʻₖ T) fun β => α ⊂ₖ β)) (symDesc (ᗡₖ ʻₖ T) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α ⊂ₖ β))
      (QF.and (symDesc (𝐂ₖ ʻₖ (R ❘ₖ T)) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ β) (symDesc (𝐂ₖ ʻₖ (T ❘ₖ R))
      fun α => symDesc (𝐃ₖ ʻₖ T) fun β => α =ₖ β))) := sorry

/-! ## The printed forms of ✱95·37 and ✱95·411 -/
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
  have none := fun {i j : Arg} (α : Sym V (.cls i)) (β : Sym V (.cls j)) => qnoneSub (S := S) α β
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
  have s := qnoneSub (S := S) (k := k) (l := k)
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
end PM

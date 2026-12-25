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
  of l. (P ‖ Q)_✱ is ✱90·01 for a relation between such relations.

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
variable {V : Ty → Type} {S : Sys V} {k l : Arg}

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
/-- ✱95·21 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Pot'P ∪ ι'I . T ∈ Pot'Q ∪ ι'I . M = S | R | T`. P and Q have the
    premise that some φ! gives each, which PM does not print. -/
theorem q95_21 [Reducibility S] (R : Sym V (.rel k l)) (M : Sym V (.rel k l))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) {Q : Sym V (.rel l l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symEx fun T => symEx fun U => QF.and
      (QF.and (symPot P fun lam => symDesc (ιₖ ʻₖ 𝐈ₖ) fun κ => T ∈ₖ lam ∪ₖ κ) (symPot Q fun lam => symDesc
      (ιₖ ʻₖ 𝐈ₖ) fun κ => U ∈ₖ lam ∪ₖ κ)) (M =ₖ T ❘ₖ R ❘ₖ U))) :=
  have h := QL.t2_08 (S := S) (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam)
  have i := qfactorIdent (qsyl h (qsyl (Kind.descE _) (qfnGiven (P ∗ₖ Q) R)))
  qequiFactors (qextFactor P) (qextFactor Q) h (fun X => (qfactorStep hP X).1) (fun Y => (qfactorStep hQ Y).2)
    qgivenIdent qgivenIdent (qput (qfactorBase hP)) (qput (qfactorBase hQ)) i.1 i.2
/-- If H gives P, then I ↾ C'P belongs to Potid'P under H, with the class in place of C'P. -/
theorem qfactorZero [Reducibility S] {H : QF V} {P : Sym V (.rel k k)} (g : QThm S (imp H (symGiven P))) :
    QThm S (imp H (symPotid P fun lam => 𝐈ₖ ↾ₖ symFldCls P ∈ₖ lam)) :=
  qpotidIn g (qancSelf (qsyl (qput (qkfunLimIdent.1 _)) (qfieldAll (qrelProdR P) _)))
/-- ✱95·211 `⊢ : ᗡ'R ⊂ C'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Pot'P ∪ ι'I . T ∈ Potid'Q . M = S | R | T`. P has the
    premise that some φ! gives it, which PM does not print. -/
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
    (qput (qfactorBase hP)) (qfactorZero g) (qfactorIdent (qsyl h (qcdomGiven R _))).1
    (qsyl (qsyl h (qdescMono _ fun _ => qsubFieldClass (QL.t2_08 _))) (q50_62 R _))
/-- ✱95·212 `⊢ : D'R ⊂ C'P . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Potid'P . T ∈ Pot'Q ∪ ι'I . M = S | R | T` [Proof as in
    ✱95·211] Q has the premise that some φ! gives it, which PM does not print. -/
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
    (qkfunLimIdent.1 _) qgivenIdent (qfactorZero g) (qput (qfactorBase hQ))
    (qsyl (qsyl h (qdescMono _ fun _ => qsubFieldClass (QL.t2_08 _))) (q50_63 R _))
    (qfactorIdent (qsyl h (qdomGiven R _))).2
/-- ✱95·22 `⊢ : D'R ⊂ C'P . ᗡ'R ⊂ C'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃S, T) . S ∈ Potid'P . T ∈ Potid'Q . M = S | R | T` [Proof
    as in ✱95·211] -/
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
    (qfactorZero (qsyl d (qdescOut _ fun _ => qfieldGiven P _)))
    (qfactorZero (qsyl c (qdescOut _ fun _ => qfieldGiven Q _)))
    (qsyl (qsyl d (qdescMono _ fun _ => qsubFieldClass (QL.t2_08 _))) (q50_63 R _))
    (qsyl (qsyl c (qdescMono _ fun _ => qsubFieldClass (QL.t2_08 _))) (q50_62 R _))
/-- ✱95·221 `⊢ : T ∈ Pot'Q . ⊃ . (∃S) . S ∈ Pot'P . S | R | T ∈ (P ✱ Q)'R`. R and P have the premise that some φ! gives
    each, which PM does not print. -/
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
/-- ✱95·222 `⊢ : S ∈ Pot'P . ⊃ . (∃T) . T ∈ Pot'Q . S | R | T ∈ (P ✱ Q)'R` [Proof as in ✱95·221] R and Q have the
    premise that some φ! gives each, which PM does not print. -/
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
/-- ✱95·23 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . M(P_st | Q_ts)R` -/
theorem q95_23 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symHolds M (P₍ₛₜ₎ₖ ❘ₖ Q₍ₜₛ₎ₖ) R)) :=
  have e := QThm.mp (q43_202 (S := S) Q P) (QL.t3_26 _ _)
  qrSubTake (qput (QThm.mp (qsymEqSymm e) (q94_64 _ _))) (qiffMp (qequiAt P Q R M))
/-- ✱95·24 `⊢ : M ∈ (P ✱ Q)'R . ⊃ . M(Q_ts | P_st)R` [Proof as in ✱95·23] -/
theorem q95_24 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (Q : Sym V (.rel l l))
    (M : Sym V (.rel k l)) :
    QThm S (imp (symDesc ((P ∗ₖ Q) ʻₖ R) fun lam => M ∈ₖ lam) (symHolds M (Q₍ₜₛ₎ₖ ❘ₖ P₍ₛₜ₎ₖ) R)) :=
  have e := QThm.mp (q43_202 (S := S) Q P) (QL.t3_26 _ _)
  have s := QThm.mp (qsymEqSymm e) (qrSubOf fun _ _ => qrEqTake (QL.t3_26 _ _) (QL.t3_27 _ _))
  qrSubTake (qput (QThm.mp e (q94_64 _ _)))
    (qrSubTake (qput (QThm.mp s (q90_18 _ _))) (qiffMp (qequiAt P Q R M)))

/-! ## ✱95·3 to ✱95·383: domains of the members -/
/-- ✱95·3 `⊢ :. ∃̇!R . ᗡ'Q ⊂ D'Q . ᗡ'R ⊂ D'Q . ⊃ : T ∈ Potid'Q . ⊃ . ∃̇!R | T` -/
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
/-- ✱95·301 `⊢ :. ∃̇!R . D'P ⊂ ᗡ'P . D'R ⊂ ᗡ'P . ⊃ : S ∈ Potid'P . ⊃ . ∃̇!S | R` [Proof as in ✱95·3] -/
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
/-- ✱95·302 `⊢ :. ᗡ'Q ⊂ D'Q . ᗡ'R ⊂ D'Q . ⊃ : T ∈ Potid'Q . ⊃ . ᗡ'(R | T) ⊂ D'Q`. Line (1) of the Dem. has ᗡ'Q for D'Q
    at the end, in both editions, and is false for T = I ↾ C'Q. -/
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
/-- ✱95·303 `⊢ :. D'R ⊂ ᗡ'P . D'P ⊂ ᗡ'P . ⊃ : S ∈ Potid'P . ⊃ . D'(S | R) ⊂ ᗡ'P` [Proof as in ✱95·302] -/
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
    ᗡ'P . ᗡ'(S | R | T) ⊂ D'Q` [✱95·302·303 . ✱34·36] -/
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
/-- ✱95·305 `⊢ :. Hp ✱95·304 . ⊃ : M ∈ (P ✱ Q)'R . ⊃ . D'M ⊂ ᗡ'P . ᗡ'M ⊂ D'Q` [✱95·304·22] -/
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
/-- ✱95·31 `⊢ :. Hp ✱95·304 . ∃̇!R . ⊃ : S ∈ Potid'P . T ∈ Potid'Q . ⊃ . ∃̇!S | R | T` -/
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
/-- ✱95·32 `⊢ :. Hp ✱95·31 . ⊃ : M ∈ (P ✱ Q)'R . ⊃ . ∃̇!M` [✱95·31·22] -/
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
/-- ✱95·33 `⊢ : ᗡ'R ⊂ B⃗'Q . ⊃ . ᗡ'(S | R | T) ⊂ T̆''B⃗'Q` -/
theorem q95_33 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (T : Sym V (.rel k k))
    (U : Sym V (.rel l l)) :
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
/-- ✱95·34 `⊢ : ᗡ'R ⊂ B⃗'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃T) . T ∈ Potid'Q . ᗡ'M ⊂ T̆''B⃗'Q` [✱95·33·211] -/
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
    qgivenIdent (qkfunLimIdent.1 _) (qput qgivenIdent) (qfactorZero g) (qfactorIdent r).1
    (qsyl (qcdomPut r (qextSubL _) s) (q50_62 R _))
  let G := fun (X : Sym V (.rel k l)) (Y : Sym V (.rel l l)) =>
    symDesc (ᗡₖ ʻₖ X) fun α => symDesc (𝐁ₖ⃗ₖ ʻₖ Q) fun β => α ⊂ₖ Y̆ₖ ʻʻₖ β
  qexOut a fun τ => qexOut (QL.t3_27 _ _) fun υ =>
    let Y := Arg.app (V := V) (.rel l l) υ
    qsyl (qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
      (qextPut (G := fun X => G X Y) (qextValue ᗡₖ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qweak (qweak (qsyl h (q95_33 R Q (Arg.app _ τ) Y))))))
      (q10_24 (fun σ => QF.and (symPotid Q fun lam => Arg.app _ σ ∈ₖ lam) (G M (Arg.app _ σ))) υ)
/-- ✱95·35 `⊢ : Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . M ∈ (P ✱ Q)'R . ⊃ . (∃α) . α ∈ gen'Q . ᗡ'M ⊂ α` [✱95·34 . ✱93·32] -/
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
    (T : Sym V (.rel k k)) (h : QThm S (imp H (QF.and (Q ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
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
/-- ✱95·351 `⊢ :. Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . ⊃ : T, T' ∈ Potid'Q . ∃!ᗡ'(S | R | T) ∩ ᗡ'(S' | R | T') . ⊃ . T = T'` -/
theorem q95_351 [Reducibility S] (R : Sym V (.rel k l)) (Q : Sym V (.rel l l)) (T T' : Sym V (.rel k k))
    (U U' : Sym V (.rel l l)) :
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
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have d := qsyl (qcomp (qweak p) (QL.t3_27 _ _)) (q93_24 Q U U')
  have e := qmpIff d (qfactorMin (qweak u) (G := fun α =>
    symDesc (symFnVia ((𝐦𝐢𝐧ₖ Q)⃗ₖ) (fun γ => γ) (ᗡₖ ʻₖ U')) fun β => α ∩ₖ β =ₖ Λₖ)
    (Kind.ext_desc (F := fun β α => α ∩ₖ β =ₖ Λₖ) _ fun _ => (qmapMeetL _).ext (Kind.ext_eqL (Arg.isKind _) _)))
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
    [Proof as in ✱95·351] -/
theorem q95_352 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T T' : Sym V (.rel k k))
    (U U' : Sym V (.rel l l)) :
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
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have n := qextGet qextNonempty (qput (qsymEqTrans ((qmapMeetL _).put (qfactorReverse T R U))
    ((qmapInterR _).put (qfactorReverse T' R U')))) m
  have c := qmprIff n (qrelCdom.at2Under qrelCdom (qput (qgivenRProd _ _)) (qput (qgivenRProd _ _))
      (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have e := qimpMpH (qcomp (qcomp (qfactorTurn t) (qfactorTurn v)) c)
    (qsyl (qcomp (qsyl (qsyl h (QL.t3_26 _ _)) (qconvMany P)) b) (q95_351 R̆ₖ P̆ₖ Ŭₖ U'̆ₖ T̆ₖ T'̆ₖ))
  qded (qeqTransUnder (qturnUnder (qfactorTwice (qsyl (qpotidOut t) (qholdsLeft _ _ _))))
    (qeqTransUnder (qsyl e (qkfunConv.2 _ _)) (qfactorTwice (qsyl (qpotidOut v) (qholdsLeft _ _ _)))))
/-- ✱95·36 `⊢ :. Q ∈ 1 → Cls . ᗡ'R ⊂ B⃗'Q . ∃̇!R . D'R ⊂ ᗡ'P . D'P ⊂ ᗡ'P . ᗡ'Q ⊂ D'Q . ⊃ : S, S' ∈ Potid'P . T, T' ∈
    Potid'Q . S | R | T = S' | R | T' . ⊃ . T = T'` -/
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
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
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
    Potid'Q . S | R | T = S' | R | T' . ⊃ . S = S'` [Proof as in ✱95·36] -/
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
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  qded (qimpMpH (qcomp t r) (qsyl a (q95_352 R P T T' U U')))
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
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have b := qmpIff (qsyl (qsyl u (q91_271 Q U)) (QL.t3_27 _ _))
    (qrelCdom.at2Under qrelCdom (qsyl (qpotOut u) (qholdsLeft _ _ _)) g (G := symSub) qextSubL qextSubR)
  qexOut m fun _ => qrefute
    (qsubTake (qweak (qweak (qsubTrans (qput s) b)))
      (qeqTakeR (qsyl (QL.t3_27 _ _) (qkfunCdom.2 X R)) (qweak (qmeetR (QL.t3_27 _ _)))))
    (qweak (qlessNot (qmeetL (QL.t3_27 _ _))))
/-- ✱95·38 `⊢ :. ∃!B⃗'Q ∩ ᗡ'R . ⊃ : T ∈ Pot'Q . ⊃ . R | T ≠ R` -/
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
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have b := qmpIff (qsyl (qsyl t (q91_271 P T)) (QL.t3_26 _ _))
    (qrelDom.at2Under qrelDom (qsyl (qpotOut t) (qholdsLeft _ _ _)) g (G := symSub) qextSubL qextSubR)
  have c := qsubTrans (qsubTrans (qput s) b) (qsubOfEq (qput (qsym33_21 P)))
  qexOut m fun _ => qrefute
    (qsubTake (qweak (qweak c))
      (qeqTakeR (qsyl (QL.t3_27 _ _) (qkfunDom.2 X R)) (qweak (qmeetR (QL.t3_27 _ _)))))
    (qweak (qlessNot (qmeetL (QL.t3_27 _ _))))
/-- ✱95·381 `⊢ :. ∃!B⃗'P̆ ∩ D'R . ⊃ : S ∈ Pot'P . ⊃ . S | R ≠ R` [Proof as in ✱95·38] -/
theorem q95_381 [Reducibility S] (R : Sym V (.rel k l)) (P : Sym V (.rel k k)) (T : Sym V (.rel k k)) :
    QThm S (imp (symDesc (𝐁ₖ⃗ₖ ʻₖ P̆ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ (α ∩ₖ β))
      (imp (symPot P fun lam => T ∈ₖ lam) (T ❘ₖ R ≠ₖ R))) :=
  qded (qfactorMissLeft (QL.t3_26 _ _) (QL.t3_27 _ _) (qprodDomIn T R))
/-- ✱95·382 `⊢ :. ∃!B⃗'P̆ ∩ D'R . ∨ . ∃!B⃗'Q ∩ ᗡ'R : ⊃ : S ∈ Pot'P . T ∈ Pot'Q . ⊃ . S | R | T ≠ R` -/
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
    . ✱22·621] -/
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
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  have u := qmprIff (qfactorMeet (qweak (qsyl n (qiffMpr (qexCdom R)))) c (qput (qsym22_42 _)))
    (qrelBeg.at2Under qrelCdom q (qweak r) (G := fun α β => ∃!ₖ (α ∩ₖ β))
      (fun _ => (qmapMeetL _).ext qextNonempty) fun _ => (qmapInterR _).ext qextNonempty)
  qsyl (qorOut (QL.t3_27 _ _) (qsyl l (QL.t2_2 _ _)) (qsyl u (qorIn _ _))) (q95_382 R P Q T U)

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

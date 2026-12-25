import PM.Star90
import PM.KindPowerSteps
import PM.KindPowerSums
/-!
  ✱91: on powers of a relation (1910 print, pp. 585–600; summary pp. 585–587, numbered items pp. 587–600). The print has
  118 numbered items: the definitions ✱91·01 to ✱91·05 (p. 587) and 113 propositions, ✱91·1 to ✱91·75.

    ✱91·01   R_st = (R |)_✱                  Df   (`QF.symRst`, `R₍ₛₜ₎ₖ`)
    ✱91·02   R_ts = (| R)_✱                  Df   (`QF.symRts`, `R₍ₜₛ₎ₖ`)
    ✱91·03   Pot'R = R⃗_ts'R                  Df   (`QF.symPot`)
    ✱91·04   Potid'R = R⃗_ts'(I ↾ C'R)        Df   (`QF.symPotid`)
    ✱91·05   R_po = ṡ'Pot'R                  Df   (`QF.symRpo`, `R₍ₚₒ₎ₖ`)

  What the number is for: the relations R, R², R³ and so on, without the idea of "and so on", as those to which R leads
  by repeated multiplication with R. R_po is the sum of them. PM's S is `T` in Lean, where S names the system, and in
  ✱91·561 PM's T is `U`.

  State of the file: all 113 are stated and proved.

  Types. R relates things of one kind. (| R)_✱ is ✱90·01 for a relation between relations, one type up, and not a new
  definition. In R_ts R relates things of a kind l and the relations P and Q things of any kind k to things of the kind
  l; in R_st R relates things of the kind k. Pot'R and Potid'R are classes of relations of the type of R. In ✱91·21 and
  ✱91·211 I is the identity of relations.

  Descriptions. Pot'R and Potid'R are defined as R⃗_ts'R and R⃗_ts'(I ↾ C'R), so that they are descriptions, and the
  signs are macros that take the proposition around them, as Cl excl'γ is in ✱84. A proposition about one of them
  asserts that some φ! gives R (`qpotGiven`, `qpotidGiven`). R_po is a relation, with x(ṡ'Pot'R)y for the scope of
  Pot'R, and some φ! gives it whatever R is (`qgivenRpo`).

  Conditions that PM does not print. 50 of the 113 have a premise, on 54 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱91·242 and ·25.
  - On Q: ✱91·1, ·11, ·204, ·205, ·212, ·213, ·22, ·221, ·251, ·26 and ·261.
  - On R: ✱91·13, ·15, ·16, ·23, ·231, ·24, ·263, ·264, ·281, ·283, ·302, ·303, ·304, ·31, ·33, ·331, ·35, ·351, ·352,
    ·371, ·373, ·41, ·411, ·504, ·513, ·54, ·543, ·544, ·55, ·7 and ·75.
  - On x: ✱91·62 and ·74.
  - On R and P: ✱91·42, ·421, ·521 and ·522. In each the proposition implies, for some values of the other letters, that
    some φ! gives the letter; the other 61 propositions ask nothing of theirs, ✱91·17 and ✱91·171 having the premise on
    φ only. Without its premises none of the 52 is a theorem for every Lean function in the place of the letter (the
    counter-models at the end, one for each of the 54 letters and four for φ; those for φ in ✱91·371 and ✱91·373 keep
    the premise on R). For relations between terms, and terms, the premises on the letters are theorems; four such cases
    are in `check_star91_terms`.

  φ in ✱91·17, ·171, ·371 and ·373 stands for a function of a relation, and has the premise that identical relations
  have equivalent φ, as ψ has in ✱71·32.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In R⃗_st'(I ↾ C'R) and ι'(I ↾ C'R) C'R has the scope of ✱30·02 (`QF.symFnVia`). R⃗_ts'(Q
  | P) is no such case, Q | P being a relation that ✱34·01 defines.

  Brackets. R̆_po is the converse of R_po (p. 578), R² | R_✱ is (R | R) | R_✱, and P | S | R is (P | S) | R.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. No difference in a statement was found. The hint of ✱91·31 cites ✱91·301
  for ✱91·302, and in the Dem. of ✱91·242 one R_ts'P lacks its arrow; both are so in the transcription. Other slips of
  the print in the Dem.s: Potid'P for Potid'R in line (1) of ✱91·33, which PM's errata correct; the references ✱43·101
  for ✱43·1 in ✱91·43 and ✱91·504 for ✱91·27 in ✱91·73; and in line (5) of ✱91·521 S | R ∈ μ, where line (4) gives R |
  S ∈ μ.
  Every line of the Dem.s was also read for a line that is false, or that needs a hypothesis that is not printed. None
  was found beside line (1) of ✱91·33. That is a reading, and not a proof of the lines.

  The ledger `data/star91_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q91_1` is ✱91·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k l : Arg}
/-- ✱91·01 `R_st = (R |)_✱` Df (p. 587). R relates things of one kind k, and R_st relates relations of such things to
    things of any second kind l. It is ✱90·01 for the relation R | between relations. -/
@[reducible] def symRst (R : Sym V (.rel k k)) : Sym V (.rel (.rel k l) (.rel k l)) := symAncestral (symProdL R)
/-- ✱91·02 `R_ts = (| R)_✱` Df (p. 587). R relates things of one kind l, and R_ts relates relations of things of any
    kind k to things of the kind l. -/
@[reducible] def symRts (R : Sym V (.rel l l)) : Sym V (.rel (.rel k l) (.rel k l)) := symAncestral (symProdR R)
/-- ✱91·03 `Pot'R = R⃗_ts'R` Df (p. 587), the class of the powers of R. Pot'R is a description, so that this is a macro
    that takes the proposition around it, as Cl excl'γ is (✱84·02): `symPot R G` is G(Pot'R). -/
@[reducible] def symPot (R : Sym V (.rel k k)) (G : Sym V (.cls (.rel k k)) → QF V) : QF V :=
  symDesc (symFn (symReferents (symRts R)) R) G
/-- ✱91·04 `Potid'R = R⃗_ts'(I ↾ C'R)` Df (p. 587), the powers of R and I ↾ C'R; `symPotid R G` is G(Potid'R). C'R has
    the scope of ✱30·02. By the letter of ✱50·01 I is x̂ŷ(x = y), and xIy is x = y by ✱21·3, which PM has for relations
    that a predicative function gives. With the axioms of reducibility one gives I, and nothing hangs on this; without
    them it is a point to mind. -/
@[reducible] def symPotid (R : Sym V (.rel k k)) (G : Sym V (.cls (.rel k k)) → QF V) : QF V :=
  symDesc (symFnVia (symReferents (symRts R)) (fun γ => symLimCdom symIdent γ) (symFn symField R)) G
/-- ✱91·05 `R_po = ṡ'Pot'R` Df (p. 587). The scope of the description Pot'R is x(ṡ'Pot'R)y, for an x and a y, so that
    R_po is a relation. Where some φ! gives R, another scope would give an equivalent proposition. -/
@[reducible] def symRpo (R : Sym V (.rel k k)) : Sym V (.rel k k) := fun x y =>
  symPot R fun lam => symHolds x (symRSum lam) y
end QF
/-- `R₍ₛₜ₎ₖ`, PM's R_st (✱91·01) -/
scoped postfix:max "₍ₛₜ₎ₖ" => QF.symRst
/-- `R₍ₜₛ₎ₖ`, PM's R_ts (✱91·02) -/
scoped postfix:max "₍ₜₛ₎ₖ" => QF.symRts
/-- `R₍ₚₒ₎ₖ`, PM's R_po (✱91·05) -/
scoped postfix:max "₍ₚₒ₎ₖ" => QF.symRpo
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## ✱91·1 to ✱91·171: R_st, R_ts, Pot'R and Potid'R -/
namespace QF
/-- The class Ŝ(SR_tsR), which Pot'R is (✱91·12), for the proofs. -/
@[reducible] def symPotCls (R : Sym V (.rel k k)) : Sym V (.cls (.rel k k)) := symRefCls (symRts R) R
/-- The class Ŝ{SR_ts(I ↾ C'R)}, which Potid'R is (✱91·14), C'R being written as the class that it is. -/
@[reducible] def symPotidCls (R : Sym V (.rel k k)) : Sym V (.cls (.rel k k)) :=
  symRefCls (symRts R) (symLimCdom symIdent (symFldCls R))
end QF
/-- A proposition about Pot'R asserts that some φ! gives R, -/
theorem qpotGiven [Reducibility S] (R : Sym V (.rel k k)) (G : Sym V (.cls (.rel k k)) → QF V) :
    QThm S (imp (symPot R G) (symGiven R)) := qsyl (Kind.descE _) (qfnGiven R₍ₜₛ₎ₖ⃗ₖ R)
/-- and so does one about Potid'R. -/
theorem qpotidGiven [Reducibility S] (R : Sym V (.rel k k)) (G : Sym V (.cls (.rel k k)) → QF V) :
    QThm S (imp (symPotid R G) (symGiven R)) :=
  qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun _ => qfieldGiven R _) (qiffMp (q10_23 _ _)))
/-- G(Pot'R) is G of the class under H, if H implies that some φ! gives R, for an extensional G; -/
theorem qpotUnder [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (hR : QThm S (imp H (symGiven R)))
    {G : Sym V (.cls (.rel k k)) → QF V} (hG : Kind.Ext S (Arg.el (.cls (.rel k k))) G) :
    QThm S (imp H (iff (symPot R G) (G (symPotCls R)))) := (qrelReferents R₍ₜₛ₎ₖ).atUnder hR hG
/-- and G(Potid'R) is G of its class. -/
theorem qpotidUnder [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (hR : QThm S (imp H (symGiven R)))
    {G : Sym V (.cls (.rel k k)) → QF V} (hG : Kind.Ext S (Arg.el (.cls (.rel k k))) G) :
    QThm S (imp H (iff (symPotid R G) (G (symPotidCls R)))) :=
  qdescPutUnder hG (qput ((qkfunReferents _).1 _)) fun χ => qimpIffTransR
    (qrelField.atUnder hR (qkfunLimIdent.ext (qextHoldsR R₍ₜₛ₎ₖ⃗ₖ (Arg.app _ χ))))
    ((qrelReferents R₍ₜₛ₎ₖ).val _ (qkfunLimIdent.1 _))
/-- For a given R, Pot'R is its class, -/
theorem qpotIs [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    KIs S (R₍ₜₛ₎ₖ⃗ₖ ʻₖ R) (symPotCls R) := (qrelReferents R₍ₜₛ₎ₖ).is hR
/-- and Potid'R its class: with `KIs.at` and the like for the propositions in which R has the premise. -/
theorem qpotidIs [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    KIs S (symFnVia R₍ₜₛ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) (symPotidCls R) :=
  (qrelReferents R₍ₜₛ₎ₖ).via qkfunLimIdent (qrelField.is hR)
/-- ✱91·1 `⊢ :: PR_stQ . ≡ :. S ∈ μ . ⊃_S . R | S ∈ μ : Q ∈ μ : ⊃_μ . P ∈ μ`. PM's Dem. Q has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star91_1_without_given`). -/
theorem q91_1 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P R₍ₛₜ₎ₖ Q) (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ)
      (R ❘ₖ T ∈ₖ μ)) (Q ∈ₖ μ)) (P ∈ₖ μ))) :=
  have a := q90_11 (S := S) (symProdL R) P hQ
  have c := fun μ => qherFun (qrelProdL (S := S) (m := l) R) μ
  have e : QThm S (iff (symAll fun μ => imp (QF.and (symProdL R ʻʻₖ μ ⊂ₖ μ) (Q ∈ₖ μ)) (P ∈ₖ μ)) (symAll fun μ =>
      imp (QF.and (symAll fun T => imp (T ∈ₖ μ) (R ❘ₖ T ∈ₖ μ)) (Q ∈ₖ μ)) (P ∈ₖ μ))) :=
    q10_11_271 fun m => QThm.mp (qandCongrL _ (c (Arg.app _ m))) (QL.t4_84 _ _ _)
  qiffTrans a (qiffTrans (qiffI (QL.t3_27 _ _) (qcomp (qsyl (qsyl (qancestralGiven (symProdL R) Q P (qput hQ)
    (QL.t2_08 _))
    (qfieldAll (qrelProdL R) P)) (qiffMpr (qinField _ P))) (QL.t2_08 _))) e)
/-- ✱91·11 `⊢ :: PR_tsQ . ≡ :. S ∈ μ . ⊃_S . S | R ∈ μ : Q ∈ μ : ⊃_μ . P ∈ μ`. PM prints no proof. The lines of ✱91·1,
    with | R for R |. Q has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_11_without_given`). -/
theorem q91_11 [Reducibility S] (R : Sym V (.rel l l)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P R₍ₜₛ₎ₖ Q) (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ)
      (T ❘ₖ R ∈ₖ μ)) (Q ∈ₖ μ)) (P ∈ₖ μ))) :=
  have a := q90_11 (S := S) (symProdR R) P hQ
  have c := fun μ => qherFun (qrelProdR (S := S) (k := k) R) μ
  have e : QThm S (iff (symAll fun μ => imp (QF.and (symProdR R ʻʻₖ μ ⊂ₖ μ) (Q ∈ₖ μ)) (P ∈ₖ μ)) (symAll fun μ =>
      imp (QF.and (symAll fun T => imp (T ∈ₖ μ) (T ❘ₖ R ∈ₖ μ)) (Q ∈ₖ μ)) (P ∈ₖ μ))) :=
    q10_11_271 fun m => QThm.mp (qandCongrL _ (c (Arg.app _ m))) (QL.t4_84 _ _ _)
  qiffTrans a (qiffTrans (qiffI (QL.t3_27 _ _) (qcomp (qsyl (qsyl (qancestralGiven (symProdR R) Q P (qput hQ)
    (QL.t2_08 _))
    (qfieldAll (qrelProdR R) P)) (qiffMpr (qinField _ P))) (QL.t2_08 _))) e)
/-- ✱91·12 `⊢ : P ∈ Pot'R . ≡ . PR_tsR` [✱32·18 . (✱91·03)] The hint. -/
theorem q91_12 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symHolds P R₍ₜₛ₎ₖ R)) :=
  qiffOfBoth (qpotGiven R _) (qholdsRight _ _ _) (qimpIffTransR (qpotUnder (QL.t2_08 _) (qextMemCls P))
    (qmemReferents R₍ₜₛ₎ₖ P R))
/-- ✱91·13 `⊢ :: P ∈ Pot'R . ≡ :. S ∈ μ . ⊃_S . S | R ∈ μ : R ∈ μ : ⊃_μ . P ∈ μ` [✱91·11·12] The hint. R has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star91_13_without_given`). -/
theorem q91_13 [Reducibility S] (P : Sym V (.rel k k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ)
      (T ❘ₖ R ∈ₖ μ)) (R ∈ₖ μ)) (P ∈ₖ μ))) :=
  qiffTrans (q91_12 R P) (q91_11 R P hR)
/-- ✱91·14 `⊢ : P ∈ Potid'R . ≡ . PR_ts(I ↾ C'R)` [✱32·18 . (✱91·04)] The hint. -/
theorem q91_14 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symDesc (𝐂ₖ ʻₖ R) fun γ => symHolds P R₍ₜₛ₎ₖ (𝐈ₖ ↾ₖ γ))) :=
  qiffOfBoth (qpotidGiven R _) (qfieldGiven R _) (qimpIffTrans (qimpIffTransR (qpotidUnder (QL.t2_08 _) (qextMemCls P))
    (qmemReferents R₍ₜₛ₎ₖ P _)) (qimpIffSymm (qrelField.atUnder (QL.t2_08 _)
      (qkfunLimIdent.ext (qextHoldsR R₍ₜₛ₎ₖ P)))))
/-- ✱91·15 `⊢ :: P ∈ Potid'R . ≡ :. S ∈ μ . ⊃_S . S | R ∈ μ : I ↾ C'R ∈ μ : ⊃_μ . P ∈ μ` [✱91·11·14] The hint. R has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star91_15_without_given`). -/
theorem q91_15 [Reducibility S] (P : Sym V (.rel k k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ)
      (T ❘ₖ R ∈ₖ μ)) (symDesc (𝐂ₖ ʻₖ R) fun γ => 𝐈ₖ ↾ₖ γ ∈ₖ μ)) (P ∈ₖ μ))) :=
  have c := qrelField.is hR
  qiffTrans (q91_14 R P) (qiffTrans (c.at (qkfunLimIdent.ext (qextHoldsR R₍ₜₛ₎ₖ P)))
    (qiffTrans (q91_11 R P (qkfunLimIdent.1 (symFldCls R))) (q10_11_271 fun m =>
      QThm.mp (qandCongrR _ (qiffSymm (c.at (qkfunLimIdent.ext (qextMem (Arg.app _ m)))))) (QL.t4_84 _ _ _))))
/-- x(ṡ'Pot'R)y is extensional in x and in y, -/
theorem qextRpo [Reducibility S] (R : Sym V (.rel k k)) : (∀ y, Kind.Ext S (Arg.el k) fun x => R₍ₚₒ₎ₖ x y) ∧
    ∀ x, Kind.Ext S (Arg.el k) (R₍ₚₒ₎ₖ x) :=
  ⟨fun y => Kind.ext_desc (F := fun lam x => symHolds x (ṡʻlam) y) _ fun _ => qextHoldsL _ y,
    fun x => Kind.ext_desc (F := fun lam y => symHolds x (ṡʻlam) y) _ fun _ => qextHoldsR _ x⟩
/-- so that some φ! gives R_po, whatever R is. -/
theorem qgivenRpo [Reducibility S] (R : Sym V (.rel k k)) : QThm S (symGiven R₍ₚₒ₎ₖ) :=
  qgivenRel (qextRpo R).1 (qextRpo R).2
/-- `xR_poy . ≡ . (∃P) . P ∈ Pot'R . xPy`, for any R, x and y. -/
theorem qrpoAt [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) : QThm S (iff (symHolds x R₍ₚₒ₎ₖ y)
    (symEx fun P => QF.and (symPot R fun lam => P ∈ₖ lam) (symHolds x P y))) :=
  qiffTrans (qsymHoldsAny (ψ := R₍ₚₒ₎ₖ) (qextRpo R).1 (qextRpo R).2 (qdescOut (G := fun lam => symHolds x (ṡʻlam) y)
      (R₍ₜₛ₎ₖ⃗ₖ ʻₖ R) fun _ => qholdsGiven x _ y)) (qiffOfBoth (qpotGiven R _) (QThm.mp (q10_11 fun _ => qsyl
        (QL.t3_26 _ _) (qpotGiven R _)) (qiffMp (q10_23 _ _)))
      (qimpIffTrans (qimpIffTransR (qpotUnder (QL.t2_08 _) (qmapRSum.ext (qextHoldsAny x y))) (q41_11 _ x y))
        (Kind.qimpEx fun φ => qsyl (qimpIffSymm (qpotUnder (QL.t2_08 _) (qextMemCls (Arg.app (.rel k k) φ))))
          (QL.t4_36 _ _ _))))
/-- ✱91·16 `⊢ :: xR_poy . ≡ :. (∃P) :. S ∈ μ . ⊃_S . S | R ∈ μ : R ∈ μ : ⊃_μ . P ∈ μ :. xPy` [✱41·11 . (✱91·05) .
    ✱91·13] The hint. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_16_without_given`). -/
theorem q91_16 [Reducibility S] (x y : Sym V k) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symHolds x R₍ₚₒ₎ₖ y) (symEx fun P => QF.and (symAll fun μ => imp (QF.and (symAll fun T => imp
      (T ∈ₖ μ) (T ❘ₖ R ∈ₖ μ)) (R ∈ₖ μ)) (P ∈ₖ μ)) (symHolds x P y))) :=
  qiffTrans (qrpoAt R x y) (q10_11_281 fun φ => qandCongrL _ (q91_13 (Arg.app (.rel k k) φ) hR))
/-! ### Steps under a hypothesis H, for the rest of the section -/
section Under
variable {H : QF V} {R P Q : Sym V (.rel k k)}
/-- From P ∈ Pot'R under H, PR_tsR under H, -/
theorem qpotOut [Reducibility S] (h : QThm S (imp H (symPot R fun lam => P ∈ₖ lam))) :
    QThm S (imp H (symHolds P R₍ₜₛ₎ₖ R)) := qsyl h (qiffMp (q91_12 R P))
/-- and back. -/
theorem qpotIn [Reducibility S] (h : QThm S (imp H (symHolds P R₍ₜₛ₎ₖ R))) :
    QThm S (imp H (symPot R fun lam => P ∈ₖ lam)) := qsyl h (qiffMpr (q91_12 R P))
/-- From P ∈ Potid'R under H, PR_ts(I ↾ C'R) under H, for the class that C'R is, -/
theorem qpotidOut [Reducibility S] (h : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam))) :
    QThm S (imp H (symHolds P R₍ₜₛ₎ₖ (𝐈ₖ ↾ₖ symFldCls R))) :=
  qsyl (qmpIff h (qpotidUnder (qsyl h (qpotidGiven R _)) (qextMemCls P))) (qiffMp (qmemReferents R₍ₜₛ₎ₖ P _))
/-- and back, if H implies that some φ! gives R. -/
theorem qpotidIn [Reducibility S] (g : QThm S (imp H (symGiven R)))
    (h : QThm S (imp H (symHolds P R₍ₜₛ₎ₖ (𝐈ₖ ↾ₖ symFldCls R)))) : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam)) :=
  qmprIff (qsyl h (qiffMpr (qmemReferents R₍ₜₛ₎ₖ P _))) (qpotidUnder g (qextMemCls P))
/-- Induction (✱91·17·171): φP under H, from PR_tsQ and φQ under H, if φT implies φ(T | R) under H at every value T, for
    an extensional φ. P and Q relate things of any kind to those that R relates. -/
theorem qtsInd [Reducibility S] {R : Sym V (.rel l l)} {P Q : Sym V (.rel k l)} {φ : Sym V (.rel k l) → QF V}
    (hφ : Kind.Ext S (Arg.el (.rel k l)) φ) (h : QThm S (imp H (symHolds P R₍ₜₛ₎ₖ Q)))
    (s : ∀ τ, QThm S (imp (QF.and H (φ (Arg.app (.rel k l) τ))) (φ (Arg.app (.rel k l) τ ❘ₖ R))))
    (a : QThm S (imp H (φ Q))) : QThm S (imp H (φ P)) :=
  qancIndBack hφ h (fun τ _ => qextPut hφ (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) ((qrelProdR R).half _ _))
    (qsyl (qandMono (QL.t2_08 _) (QL.t3_26 _ _)) (s τ))) a
/-- Pot'R ⊂ κ under H, if some φ! gives R, R ∈ κ, and T ∈ κ implies T | R ∈ κ under H at every value T (✱91·372), -/
theorem qpotSub [Reducibility S] {κ : Sym V (.cls (.rel k k))} (g : QThm S (imp H (symGiven R)))
    (a : QThm S (imp H (R ∈ₖ κ))) (s : ∀ τ, QThm S (imp (QF.and H (Arg.app (.rel k k) τ ∈ₖ κ))
      (Arg.app (.rel k k) τ ❘ₖ R ∈ₖ κ))) : QThm S (imp H (symPot R fun lam => lam ⊂ₖ κ)) :=
  qmprIff (q10_11_21 fun _ => qded (qtsInd (qextMem κ) (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents R₍ₜₛ₎ₖ _ _)))
    (fun τ => qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (s τ)) (qweak a))) (qpotUnder g (qextSubL κ))
/-- and Potid'R ⊂ κ with I ↾ C'R ∈ κ, for the class that C'R is (✱91·37). -/
theorem qpotidSub [Reducibility S] {κ : Sym V (.cls (.rel k k))} (g : QThm S (imp H (symGiven R)))
    (a : QThm S (imp H (𝐈ₖ ↾ₖ symFldCls R ∈ₖ κ))) (s : ∀ τ, QThm S (imp (QF.and H (Arg.app (.rel k k) τ ∈ₖ κ))
      (Arg.app (.rel k k) τ ❘ₖ R ∈ₖ κ))) : QThm S (imp H (symPotid R fun lam => lam ⊂ₖ κ)) :=
  qmprIff (q10_11_21 fun _ => qded (qtsInd (qextMem κ) (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents R₍ₜₛ₎ₖ _ _)))
    (fun τ => qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (s τ)) (qweak a))) (qpotidUnder g (qextSubL κ))
end Under
/-- ✱91·17 `⊢ :. P ∈ Potid'R : φS . ⊃_S . φ(S | R) : φ(I ↾ C'R) : ⊃ . φP` [✱91·15 Ŝ(φS)/μ] With ✱91·171 it is "of
    great importance" (p. 588): induction over the powers of R. The hint. φ has the premise that identical things have
    equivalent φ, which PM does not print (`not_qthm_star91_17_without_ext`). -/
theorem q91_17 [Reducibility S] (R P : Sym V (.rel k k))
    {φ : Sym V (.rel k k) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k k)) φ) :
    QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
      (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ))) (φ P)) :=
  have h := qsyl (QL.t3_26 (S := S) (QF.and (symPotid R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
    (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ))) (QL.t3_26 _ _)
  qtsInd hφ (qpotidOut h) (fun τ => qimpMpH (QL.t3_27 _ _) (qweak (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    (q10_1 (fun τ => imp (φ (Arg.app (.rel k k) τ)) (φ (Arg.app (.rel k k) τ ❘ₖ R))) τ))))
    (qmpIff (QL.t3_27 _ _) (qrelField.atUnder (qsyl h (qpotidGiven R _)) (qkfunLimIdent.ext hφ)))
/-- ✱91·171 `⊢ :. P ∈ Pot'R : φS . ⊃_S . φ(S | R) : φR : ⊃ . φP` [✱91·13 Ŝ(φS)/μ] The hint. φ has the premise that
    identical things have equivalent φ, which PM does not print (`not_qthm_star91_171_without_ext`). -/
theorem q91_171 [Reducibility S] (R P : Sym V (.rel k k))
    {φ : Sym V (.rel k k) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k k)) φ) :
    QThm S (imp (QF.and (QF.and (symPot R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
      (φ R)) (φ P)) :=
  have h := qsyl (QL.t3_26 (S := S) (QF.and (symPot R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
    (φ R)) (QL.t3_26 _ _)
  qtsInd hφ (qpotOut h) (fun τ => qimpMpH (QL.t3_27 _ _) (qweak (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    (q10_1 (fun τ => imp (φ (Arg.app (.rel k k) τ)) (φ (Arg.app (.rel k k) τ ❘ₖ R))) τ)))) (QL.t3_27 _ _)

/-! ## ✱91·2 to ✱91·264: R_ts and R_st -/
/-- ✱91·2 `⊢ : QR_tsP . ⊃ . (Q | R)R_tsP`. PM's Dem. -/
theorem q91_2 [Reducibility S] (R : Sym V (.rel l l)) (P Q : Sym V (.rel k l)) :
    QThm S (imp (symHolds Q R₍ₜₛ₎ₖ P) (symHolds (Q ❘ₖ R) R₍ₜₛ₎ₖ P)) :=
  qancStepBack (qsyl (qholdsLeft _ _ _) ((qrelProdR R).here Q)) (QL.t2_08 _)
/-- ✱91·201 `⊢ : QR_stP . ⊃ . (R | Q)R_stP` [Proof as in ✱91·2] The hint. -/
theorem q91_201 [Reducibility S] (R : Sym V (.rel k k)) (P Q : Sym V (.rel k l)) :
    QThm S (imp (symHolds Q R₍ₛₜ₎ₖ P) (symHolds (R ❘ₖ Q) R₍ₛₜ₎ₖ P)) :=
  qancStepBack (qsyl (qholdsLeft _ _ _) ((qrelProdL R).here Q)) (QL.t2_08 _)
/-- ✱91·204 `⊢ : P{R_ts | (| R)}Q . ≡ . PR_ts(Q | R)`. PM's Dem. Q has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star91_204_without_given`). -/
theorem q91_204 [Reducibility S] (R : Sym V (.rel l l)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P (R₍ₜₛ₎ₖ ❘ₖ symProdR R) Q) (symHolds P R₍ₜₛ₎ₖ (Q ❘ₖ R))) :=
  qiffTrans (qsym34_1 _ _ _ _) (qiffTrans (q10_11_281 fun _ =>
    qiffTrans (qandCongrR _ ((qrelProdR R).val _ hQ)) (QL.t4_3 _ _))
    (qexAt (qextHoldsR R₍ₜₛ₎ₖ P) (qgivenRProd Q R)))
/-- ✱91·205 `⊢ : P{R_st | (R |)}Q . ≡ . PR_st(R | Q)`. PM prints no proof. The lines of ✱91·204, with R | for | R. Q
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star91_205_without_given`). -/
theorem q91_205 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P (R₍ₛₜ₎ₖ ❘ₖ symProdL R) Q) (symHolds P R₍ₛₜ₎ₖ (R ❘ₖ Q))) :=
  qiffTrans (qsym34_1 _ _ _ _) (qiffTrans (q10_11_281 fun _ =>
    qiffTrans (qandCongrR _ ((qrelProdL R).val _ hQ)) (QL.t4_3 _ _))
    (qexAt (qextHoldsR R₍ₛₜ₎ₖ P) (qgivenRProd R Q)))
/-- If A belongs to a function F, its ancestral is the sum of I and A_✱ | A. -/
theorem qancFunLast [Reducibility S] {A : Sym V (.rel k k)} {F : Sym V k → Sym V k} (h : KRel S A F) :
    QThm S (A✱ₖ =ₖ 𝐈ₖ ⊍ₖ A✱ₖ ❘ₖ A) :=
  qsymEqTrans (qancLast A) ((qmapRUnionL _).put (qsymEqRI (qgivenLimCdom _ _) qgivenIdent fun _ _ =>
    qiffI (qlimL (QL.t2_08 _)) (qlimIn (QL.t2_08 _) (qsyl (qholdsRight _ _ _) (qfieldAll h _)))))
/-- ✱91·21 `⊢ . R_ts = I ⊍ R_ts | (| R)`. PM's Dem. -/
theorem q91_21 [Reducibility S] (R : Sym V (.rel l l)) :
    QThm S ((R₍ₜₛ₎ₖ : Sym V (.rel (.rel k l) (.rel k l))) =ₖ 𝐈ₖ ⊍ₖ R₍ₜₛ₎ₖ ❘ₖ symProdR R) :=
  qancFunLast (qrelProdR R)
/-- ✱91·211 `⊢ . R_st = I ⊍ R_st | (R |)`. PM prints no proof. The lines of ✱91·21, with R | for | R. -/
theorem q91_211 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S ((R₍ₛₜ₎ₖ : Sym V (.rel (.rel k l) (.rel k l))) =ₖ 𝐈ₖ ⊍ₖ R₍ₛₜ₎ₖ ❘ₖ symProdL R) :=
  qancFunLast (qrelProdL R)
/-- ✱91·212 `⊢ :. PR_tsQ . ≡ : P = Q . ∨ . PR_ts(Q | R)`. PM's Dem. Q has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star91_212_without_given`). -/
theorem q91_212 [Reducibility S] (R : Sym V (.rel l l)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P R₍ₜₛ₎ₖ Q) (.or (P =ₖ Q) (symHolds P R₍ₜₛ₎ₖ (Q ❘ₖ R)))) :=
  qiffTrans (QThm.mp (q91_21 R) (qextHoldsAny P Q _ _))
    (qiffTrans (qsym23_34 _ _ _ _) (qorIffCongr (q50_1 P Q) (q91_204 R P hQ)))
/-- ✱91·213 `⊢ :. PR_stQ . ≡ : P = Q . ∨ . PR_st(R | Q)`. PM prints no proof. From ✱91·211 and ✱91·205, as ✱91·212. Q
    has the premise that some φ! gives it, which PM does not print (`not_qthm_star91_213_without_given`). -/
theorem q91_213 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P R₍ₛₜ₎ₖ Q) (.or (P =ₖ Q) (symHolds P R₍ₛₜ₎ₖ (R ❘ₖ Q)))) :=
  qiffTrans (QThm.mp (q91_211 R) (qextHoldsAny P Q _ _))
    (qiffTrans (qsym23_34 _ _ _ _) (qorIffCongr (q50_1 P Q) (q91_205 R P hQ)))
/-- ✱91·22 `⊢ . R⃗_ts'Q = ι'Q ∪ R⃗_ts'(Q | R)` [✱91·212 . ✱32·18 . ✱51·15] The hint. Q has the premise that some φ!
    gives it, which PM does not print (`not_qthm_star91_22_without_given`). -/
theorem q91_22 [Reducibility S] (R : Sym V (.rel l l)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ιₖ ʻₖ Q) fun β => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ R))
      fun γ => α =ₖ β ∪ₖ γ) :=
  QThm.mp (qrefSplit fun P => q91_212 R P hQ)
    (qiffMpr (qdescUnionAt ((qrelReferents R₍ₜₛ₎ₖ).is hQ) (qrelIota.is hQ)
      ((qrelReferents R₍ₜₛ₎ₖ).is (qgivenRProd Q R)) KMap.id))
/-- ✱91·221 `⊢ . R⃗_st'Q = ι'Q ∪ R⃗_st'(R | Q)`. PM prints no proof. From ✱91·213, as ✱91·22. Q has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star91_221_without_given`). -/
theorem q91_221 [Reducibility S] (R : Sym V (.rel k k)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ιₖ ʻₖ Q) fun β => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (R ❘ₖ Q))
      fun γ => α =ₖ β ∪ₖ γ) :=
  QThm.mp (qrefSplit fun P => q91_213 R P hQ)
    (qiffMpr (qdescUnionAt ((qrelReferents R₍ₛₜ₎ₖ).is hQ) (qrelIota.is hQ)
      ((qrelReferents R₍ₛₜ₎ₖ).is (qgivenRProd R Q)) KMap.id))
/-- ✱91·23 `⊢ . Potid'R = ι'(I ↾ C'R) ∪ Pot'R`. PM's Dem. R has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star91_23_without_given`). -/
theorem q91_23 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun α => symDesc (symFnVia ιₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => symPot R
      fun γ => α =ₖ β ∪ₖ γ) :=
  let I := 𝐈ₖ ↾ₖ symFldCls R
  have g : QThm S (symGiven I) := qkfunLimIdent.1 _
  have e := qsymEqTrans (qrefSplit fun P => q91_212 R P g)
    ((qmapUnionR _).put (KMap.put (qkfunReferents R₍ₜₛ₎ₖ).2 (qlimField hR).2))
  QThm.mp e (qiffMpr (qdescUnionAt (qpotidIs hR) (qrelIota.via qkfunLimIdent (qrelField.is hR))
    (qpotIs hR) KMap.id))
/-- ✱91·231 `⊢ . R⃗_ts'I = ι'I ∪ Pot'R` [✱91·22 . (✱91·03) . ✱50·4] I is the identity of things of the kind that R
    relates. The hint. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_231_without_given`). -/
theorem q91_231 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym V (.rel k k))) fun α => symDesc (ιₖ ʻₖ 𝐈ₖ) fun β => symPot R
      fun γ => α =ₖ β ∪ₖ γ) :=
  have g : QThm S (symGiven (𝐈ₖ : Sym V (.rel k k))) := qgivenIdent
  have e := qsymEqTrans (qrefSplit fun P => q91_212 R P g)
    ((qmapUnionR _).put (KMap.put (qkfunReferents R₍ₜₛ₎ₖ).2 (QThm.mp (q50_4 hR) (QL.t3_27 _ _))))
  QThm.mp e (qiffMpr (qdescUnionAt ((qrelReferents R₍ₜₛ₎ₖ).is g) (qrelIota.is g) (qpotIs hR) KMap.id))
/-- ✱91·24 `⊢ . Pot'R = | R''Potid'R`. PM's Dem. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_24_without_given`). -/
theorem q91_24 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symPotid R fun β => α =ₖ symProdR R ʻʻₖ β) :=
  let I := 𝐈ₖ ↾ₖ symFldCls R
  let A := symProdR (k := k) R
  have g : QThm S (symGiven I) := qkfunLimIdent.1 _
  have d := q90_32 (S := S) A
  have e := qsymEqTrans (QThm.mp d (QL.t3_26 _ _)) (QThm.mp d (QL.t3_27 _ _))
  (qpotIs hR).eq (qpotidIs hR) KMap.id (qmapImg A)
    (qsymEqTrans (qsymEqI (qpotIs hR).given ((qkfunReferents (A ❘ₖ A✱ₖ)).1 I) fun φ =>
      let P := Arg.app (.rel k k) φ
      qiffTrans (qmemReferents R₍ₜₛ₎ₖ P R) (qiffSymm (qiffTrans (qmemReferents _ P I)
        (qiffTrans (QThm.mp e (qextHoldsAny P I _ _))
          (qiffTrans (q91_204 R P g) (QThm.mp (qlimField hR).2 (qextHoldsR R₍ₜₛ₎ₖ P _ _)))))))
      (qreferentsProd A A✱ₖ I))
/-- ✱91·241 `⊢ : TR_tsP . ⊃ . (Q | T)R_ts(Q | P)`. PM's Dem. -/
theorem q91_241 [Reducibility S] (R : Sym V (.rel m m)) (P T : Sym V (.rel l m)) (Q : Sym V (.rel k l)) :
    QThm S (imp (symHolds T R₍ₜₛ₎ₖ P) (symHolds (Q ❘ₖ T) R₍ₜₛ₎ₖ (Q ❘ₖ P))) :=
  qtsInd (φ := fun X => symHolds (Q ❘ₖ X) R₍ₜₛ₎ₖ (Q ❘ₖ P))
    ((qrelProdL Q).1.ext (qextHoldsL R₍ₜₛ₎ₖ (Q ❘ₖ P))) (QL.t2_08 _)
    (fun _ => qextGet (G := fun X => symHolds X R₍ₜₛ₎ₖ (Q ❘ₖ P)) (qextHoldsL _ _)
      (qput (qsym34_21 Q _ R)) (qsyl (QL.t3_27 _ _) (q91_2 R _ _)))
    (qancSelf (qsyl (qput (qgivenRProd _ _)) (qfieldAll (qrelProdR R) _)))
/-- ✱91·242 `⊢ : SR_ts(Q | P) . ⊃ . S ∈ Q |''R⃗_ts'P`. PM's Dem. In line (2) the print has Q |''R_ts'P for Q
    |''R⃗_ts'P, the first time (p. 590). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_242_without_given`). -/
theorem q91_242 [Reducibility S] (R : Sym V (.rel m m)) (Q : Sym V (.rel k l)) (T : Sym V (.rel k m))
    {P : Sym V (.rel l m)} (hP : QThm S (symGiven P)) :
    QThm S (imp (symHolds T R₍ₜₛ₎ₖ (Q ❘ₖ P)) (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun α => T ∈ₖ symProdL Q ʻʻₖ α)) :=
  let α := symRefCls R₍ₜₛ₎ₖ P
  have f := qrelProdL (S := S) (m := m) Q
  have s : ∀ X, QThm S (imp (X ∈ₖ α) (X ❘ₖ R ∈ₖ α)) := fun X =>
    qsyl (qiffMp (qmemReferents _ X P)) (qsyl (q91_2 R P X) (qiffMpr (qmemReferents _ _ P)))
  qsyl (qtsInd (qextMem (symProdL Q ʻʻₖ α)) (QL.t2_08 _)
    (fun _ => qfunImgStep f (qrelProdR R).1.2 s (fun X => qsym34_21 Q X R) (QL.t3_27 _ _))
    (qfunImgIn f (qsyl (qancSelf (qsyl (qput hP) (qfieldAll (qrelProdR R) P))) (qiffMpr (qmemReferents _ _ _)))))
    (qiffMpr (((qrelReferents R₍ₜₛ₎ₖ).is hP).at ((qmapImg _).ext (qextMemCls T))))
/-- ✱91·25 `⊢ . R⃗_ts'(Q | P) = Q |''R⃗_ts'P`. PM's Dem. P has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star91_25_without_given`). -/
theorem q91_25 [Reducibility S] (R : Sym V (.rel m m)) (Q : Sym V (.rel k l))
    {P : Sym V (.rel l m)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ P)) fun α => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun β => α =ₖ symProdL Q ʻʻₖ β) :=
  have b := (qrelReferents R₍ₜₛ₎ₖ).is hP
  ((qrelReferents R₍ₜₛ₎ₖ).is (qgivenRProd Q P)).eq b KMap.id (qmapImg _)
    (qrefMapEq (qrelProdL Q) (fun X => q91_241 R P X Q) fun Y =>
      qsyl (q91_242 R Q Y hP) (qiffMp (b.at ((qmapImg _).ext (qextMemCls Y)))))
/-- For extensional φ, PR_stQ and φQ under H give φP under H if φT implies φ(R | T) under H at every value T. -/
theorem qstInd [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {P Q : Sym V (.rel k l)}
    {φ : Sym V (.rel k l) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k l)) φ) (h : QThm S (imp H (symHolds P R₍ₛₜ₎ₖ Q)))
    (s : ∀ τ, QThm S (imp (QF.and H (φ (Arg.app (.rel k l) τ))) (φ (R ❘ₖ Arg.app (.rel k l) τ))))
    (a : QThm S (imp H (φ Q))) : QThm S (imp H (φ P)) :=
  qancIndBack hφ h (fun τ _ => qextPut hφ (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) ((qrelProdL R).half _ _))
    (qsyl (qandMono (QL.t2_08 _) (QL.t3_26 _ _)) (s τ))) a
/-- ✱91·251 `⊢ . R⃗_st'(Q | P) = | P''R⃗_st'Q` [Proof as in ✱91·25] The hint. Q has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star91_251_without_given`). -/
theorem q91_251 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel l m))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ P)) fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ symProdR P ʻʻₖ β) :=
  let α := symRefCls R₍ₛₜ₎ₖ Q
  have f := qrelProdR (S := S) (k := k) P
  have s : ∀ X, QThm S (imp (X ∈ₖ α) (R ❘ₖ X ∈ₖ α)) := fun X =>
    qsyl (qiffMp (qmemReferents _ X Q)) (qsyl (q91_201 R Q X) (qiffMpr (qmemReferents _ _ Q)))
  ((qrelReferents R₍ₛₜ₎ₖ).is (qgivenRProd Q P)).eq ((qrelReferents R₍ₛₜ₎ₖ).is hQ) KMap.id (qmapImg _)
    (qrefMapEq f (fun _ =>
      qstInd (φ := fun X => symHolds (X ❘ₖ P) R₍ₛₜ₎ₖ (Q ❘ₖ P))
        (f.1.ext (qextHoldsL _ _)) (QL.t2_08 _)
        (fun _ => qextPut (G := fun X => symHolds X R₍ₛₜ₎ₖ (Q ❘ₖ P)) (qextHoldsL _ _)
          (qput (qsym34_21 R _ P)) (qsyl (QL.t3_27 _ _) (q91_201 R _ _)))
        (qancSelf (qsyl (qput (qgivenRProd _ _)) (qfieldAll (qrelProdL R) _)))) fun _ =>
      qstInd (qextMem (symProdR P ʻʻₖ α)) (QL.t2_08 _)
        (fun _ => qfunImgStep f (qrelProdL R).1.2 s (fun X => qsymEqSymm (qsym34_21 R X P)) (QL.t3_27 _ _))
        (qfunImgIn f (qsyl (qancSelf (qsyl (qput hQ) (qfieldAll (qrelProdL R) Q))) (qiffMpr (qmemReferents _ _ _)))))
/-- ✱91·26 `⊢ . R⃗_ts'Q = Q |''R⃗_ts'I` [✱91·25 I/P] I is the identity of things of the kind that R relates. The hint,
    with ✱50·4. Q has the premise that some φ! gives it, which PM does not print (`not_qthm_star91_26_without_given`).
    -/
theorem q91_26 [Reducibility S] (R : Sym V (.rel l l)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym V (.rel l l)))
      fun β => α =ₖ symProdL Q ʻʻₖ β) :=
  have g : QThm S (symGiven (𝐈ₖ : Sym V (.rel l l))) := qgivenIdent
  have b := (qrelReferents R₍ₜₛ₎ₖ).is g
  have a := (qrelReferents R₍ₜₛ₎ₖ).is (qgivenRProd Q (𝐈ₖ : Sym V (.rel l l)))
  ((qrelReferents R₍ₜₛ₎ₖ).is hQ).eq b KMap.id (qmapImg _)
    (qsymEqTrans (KMap.put (qkfunReferents R₍ₜₛ₎ₖ).2 (qsymEqSymm (qprodIdentREq hQ)))
      (a.out b KMap.id (qmapImg _) (q91_25 R Q g)))
/-- ✱91·261 `⊢ . R⃗_st'Q = | Q''R⃗_st'I` [✱91·251 I, Q/Q, P] I is as in ✱91·26. The hint, with ✱50·4. Q has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star91_261_without_given`). -/
theorem q91_261 [Reducibility S] (R : Sym V (.rel k k)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym V (.rel k k)))
      fun β => α =ₖ symProdR Q ʻʻₖ β) :=
  have g : QThm S (symGiven (𝐈ₖ : Sym V (.rel k k))) := qgivenIdent
  have b := (qrelReferents R₍ₛₜ₎ₖ).is g
  have a := (qrelReferents R₍ₛₜ₎ₖ).is (qgivenRProd (𝐈ₖ : Sym V (.rel k k)) Q)
  ((qrelReferents R₍ₛₜ₎ₖ).is hQ).eq b KMap.id (qmapImg _)
    (qsymEqTrans (KMap.put (qkfunReferents R₍ₛₜ₎ₖ).2 (qsymEqSymm (qprodIdentLEq hQ)))
      (a.out b KMap.id (qmapImg _) (q91_251 R Q g)))
/-- If H gives Q and puts its converse domain in the field of R, then under H the referents of Q for R_ts
    are the image of the class of powers with identity under Q |. -/
theorem qtsImageId [Reducibility S] {H : QF V} (R : Sym V (.rel l l)) {Q : Sym V (.rel k l)}
    (g : QThm S (imp H (symGiven Q))) (a : QThm S (imp H (symCdomCls Q ⊂ₖ symFldCls R))) :
    QThm S (imp H (symRefCls R₍ₜₛ₎ₖ Q =ₖ symProdL Q ʻʻₖ symPotidCls R)) :=
  let I := 𝐈ₖ ↾ₖ symFldCls R
  have b : QThm S (symGiven I) := qkfunLimIdent.1 _
  have e := qsyl (qmprIff a (qrelCdom.atUnder g (qextSubL _))) (q50_62 Q _)
  have d := (qrelReferents R₍ₜₛ₎ₖ).is (qgivenRProd Q I)
  qeqTransUnder (qsyl (qsyl e ((Arg.isKind _).symm _ _)) ((qkfunReferents R₍ₜₛ₎ₖ).2 _ _))
    (qput (d.out ((qrelReferents R₍ₜₛ₎ₖ).is b) KMap.id (qmapImg _) (q91_25 R Q b)))
/-- ✱91·262 `⊢ : ᗡ'Q ⊂ C'R . ⊃ . R⃗_ts'Q = Q |''Potid'R` [✱91·25 I ↾ C'R/P . ✱50·62 . (✱91·04)] The hint. -/
theorem q91_262 [Reducibility S] (R : Sym V (.rel l l)) (Q : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ Q)
      fun α => symPotid R fun β => α =ₖ symProdL Q ʻʻₖ β)) :=
  let H := symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ
  have g : QThm S (imp H (symGiven Q)) := qcdomGiven Q _
  have r : QThm S (imp H (symGiven R)) := qdescOut _ fun _ => qfieldGiven R _
  have a := qmpIff (QL.t2_08 H) (qrelCdom.at2Under qrelField g r (G := symSub) qextSubL qextSubR)
  have e := qtsImageId R g a
  have u := qmapImg (S := S) (symProdL Q)
  qmprIff (qmprIff e (qpotidUnder r (u.ext (Kind.ext_eqR (Arg.isKind _) _))))
    ((qrelReferents R₍ₜₛ₎ₖ).atUnder g
      (Kind.ext_desc (F := fun β α => α =ₖ symProdL Q ʻʻₖ β)
        (symFnVia R₍ₜₛ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun _ => Kind.ext_eqL (Arg.isKind _) _))
/-- ✱91·263 `⊢ . R⃗_ts'(Q | R) = Q |''Pot'R` [✱91·25 R/P . (✱91·03)] The hint. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star91_263_without_given`). -/
theorem q91_263 [Reducibility S] (Q : Sym V (.rel k l)) {R : Sym V (.rel l l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ R)) fun α => symPot R fun β => α =ₖ symProdL Q ʻʻₖ β) :=
  q91_25 R Q hR
/-- ✱91·264 `⊢ . Pot'R = ι'R ∪ R |''Pot'R` [✱91·22·263 R/Q] The hint. R has the premise that some φ! gives it, which
    PM does not print (`not_qthm_star91_264_without_given`). -/
theorem q91_264 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symDesc (ιₖ ʻₖ R) fun β => symPot R fun γ => α =ₖ β ∪ₖ symProdL R ʻʻₖ γ) :=
  have a := (qrelReferents R₍ₜₛ₎ₖ).is (qgivenRProd R R)
  have b := qpotIs hR
  have e := a.out b KMap.id (qmapImg _) (q91_263 R hR)
  QThm.mp (qsymEqTrans (qrefSplit fun P => q91_212 R P hR) ((qmapUnionR _).put e))
    (qiffMpr (qdescUnionAt b (qrelIota.is hR) b (qmapImg _)))

/-! ## ✱91·27 to ✱91·36: fields and products of powers -/
/-- ✱91·27 `⊢ : P ∈ Potid'R . ⊃ . C'P ⊂ C'R`. PM's Dem. -/
theorem q91_27 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPotid R fun lam => P ∈ₖ lam) (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ R)
      fun β => α ⊂ₖ β)) :=
  let F := symFldCls R
  have h := QL.t2_08 (S := S) (symPotid R fun lam => P ∈ₖ lam)
  have g := (qkfunField (S := S)).1 R
  have a := (qrelField.is (qgivenLimDom F 𝐈ₖ)).outL KMap.id (QThm.mp (q50_52 g) (QL.t3_27 _ _))
  have b := qsymEqTrans (KMap.put qkfunField.2 (qsymEqSymm (qlimIdent F))) a
  have r := qtsInd (φ := fun X => symFldCls X ⊂ₖ F) (qkfunField.ext (qextSubL F)) (qpotidOut h)
    (fun τ =>
      let X := Arg.app (.rel k k) τ
      qsubTrans (qsubOfEq (qput (qsym33_16 (X ❘ₖ R)))) (qsyl (qcomp
        (qsubTrans (qput (qprodDomIn X R)) (qsubTrans (qput (QThm.mp (qsym33_161 X) (QL.t3_26 _ _))) (QL.t3_27 _ _)))
        (qsubTrans (qput (qprodCdomIn X R)) (qput (QThm.mp (qsym33_161 R) (QL.t3_27 _ _)))))
        (qiffMp (qsym22_59 _ _ _))))
    (qsubOfEq (qput b))
  qmprIff r (qrelField.at2Under qrelField (qsyl (qpotidOut h) (qholdsLeft _ _ _)) (qsyl h (qpotidGiven R _))
    (G := symSub) qextSubL qextSubR)
/-- ✱91·271 `⊢ : P ∈ Pot'R . ⊃ . D'P ⊂ D'R . ᗡ'P ⊂ ᗡ'R`. PM's Dem. -/
theorem q91_271 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => P ∈ₖ lam) (QF.and (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => α ⊂ₖ β) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β))) :=
  have h := QL.t2_08 (S := S) (symPot R fun lam => P ∈ₖ lam)
  have p := qsyl (qpotOut h) (qholdsLeft _ _ _)
  have g := qsyl h (qpotGiven R _)
  let φ := fun X : Sym V (.rel k k) => QF.and (symDomCls X ⊂ₖ symDomCls R) (symCdomCls X ⊂ₖ symCdomCls R)
  have a := qtsInd (φ := φ) (Kind.ext_and (qkfunDom.ext (qextSubL _)) (qkfunCdom.ext (qextSubL _)))
    (qpotOut h) (fun _ => qcomp (qsubTrans (qput (qprodDomIn _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (qput (qprodCdomIn _ _))) (qcomp (qput (qsym22_42 _)) (qput (qsym22_42 _)))
  qcomp (qmprIff (qsyl a (QL.t3_26 _ _)) (qrelDom.at2Under qrelDom p g (G := symSub) qextSubL qextSubR))
    (qmprIff (qsyl a (QL.t3_27 _ _)) (qrelCdom.at2Under qrelCdom p g (G := symSub) qextSubL qextSubR))
/-- ✱91·28 `⊢ : P ∈ Potid'R . ⊃ . P | R ∈ Pot'R` [✱91·24] By induction on P from I ↾ C'R, each step being ✱91·2, and
    not from ✱91·24. So nothing is asked of R, although ✱91·24 has a premise on it. -/
theorem q91_28 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPotid R fun lam => P ∈ₖ lam) (symPot R fun lam => P ❘ₖ R ∈ₖ lam)) :=
  have h := QL.t2_08 (S := S) (symPotid R fun lam => P ∈ₖ lam)
  have g := qsyl h (qpotidGiven R _)
  qpotIn (qtsInd (φ := fun X => symHolds (X ❘ₖ R) R₍ₜₛ₎ₖ R) ((qrelProdR R).1.ext (qextHoldsL _ _))
    (qpotidOut h) (fun _ => qsyl (QL.t3_27 _ _) (q91_2 R R _))
    (qextPut (G := fun X => symHolds X R₍ₜₛ₎ₖ R) (qextHoldsL _ _) (qlimAtField g (qput (qsym22_42 _))).2
      (qancSelf (qsyl g (qfieldAll (qrelProdR R) R)))))
/-- ✱91·281 `⊢ : Pot'R ⊂ Potid'R . | R''Potid'R ⊂ Potid'R` [✱91·23·24] The hint. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star91_281_without_given`). -/
theorem q91_281 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symPot R fun α => symPotid R fun β => α ⊂ₖ β) (symPotid R fun α => symPotid R
      fun β => symProdR R ʻʻₖ α ⊂ₖ β)) :=
  have a := qpotIs hR
  have b := qpotidIs hR
  have u := QThm.mp (q91_23 hR)
    (qiffMp (qdescUnionAt b (qrelIota.via qkfunLimIdent (qrelField.is hR)) a KMap.id))
  have d := a.out b KMap.id (qmapImg _) (q91_24 hR)
  have s := QThm.mp (QThm.mp (qsym22_58 _ (symPotCls R)) (QL.t3_27 _ _))
    (qiffMpr (QThm.mp u (qextSubR (symPotCls R) _ _)))
  qandI (QThm.mp s (qiffMpr (a.at2 b (G := symSub) qextSubL qextSubR)))
    (QThm.mp (QThm.mp s (qiffMp (QThm.mp d (qextSubL _ _ _))))
      (qiffMpr (b.at2 b (G := fun α β => symProdR R ʻʻₖ α ⊂ₖ β)
        (fun _ => (qmapImg _).ext (qextSubL _)) fun _ => qextSubR _)))
/-- ✱91·282 `⊢ : P ∈ Pot'R . ⊃ . P | R ∈ Pot'R` [✱91·28·281] It says that Pot'R is a hereditary class with respect to
    | R. By ✱91·2, P ∈ Pot'R being PR_tsR. So nothing is asked of R, although ✱91·281 has a premise on it. -/
theorem q91_282 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => P ∈ₖ lam) (symPot R fun lam => P ❘ₖ R ∈ₖ lam)) :=
  qpotIn (qsyl (qpotOut (QL.t2_08 _)) (q91_2 R R P))
/-- ✱91·283 `⊢ : | R''Pot'R ⊂ Pot'R` [✱91·282] The hint. R has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star91_283_without_given`). -/
theorem q91_283 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symPot R fun β => symProdR R ʻʻₖ α ⊂ₖ β) :=
  have a := qpotIs hR
  have s := QThm.mp (q10_11 fun τ =>
    let X := Arg.app (.rel k k) τ
    qsyl (qiffMpr (a.at (qextMemCls X))) (qsyl (q91_282 R X) (qiffMp (a.at (qextMemCls (X ❘ₖ R))))))
    (qiffMpr (qherFun (qrelProdR R) (symPotCls R)))
  QThm.mp s (qiffMpr (a.at2 a (G := fun α β => symProdR R ʻʻₖ α ⊂ₖ β)
    (fun _ => (qmapImg _).ext (qextSubL _)) fun _ => qextSubR _))
/-- If under H one has PR_tsQ and X commutes with both Q and R, then X commutes with P under H. -/
theorem qtsCommute [Reducibility S] {H : QF V} {P Q R X : Sym V (.rel k k)}
    (h : QThm S (imp H (symHolds P R₍ₜₛ₎ₖ Q))) (a : QThm S (imp H (X ❘ₖ Q =ₖ Q ❘ₖ X)))
    (b : QThm S (imp H (X ❘ₖ R =ₖ R ❘ₖ X))) : QThm S (imp H (X ❘ₖ P =ₖ P ❘ₖ X)) :=
  qtsInd (φ := fun T => X ❘ₖ T =ₖ T ❘ₖ X) (KMap.extEq (qrelProdL X).1.2 (qrelProdR X).1.2)
    h (fun _ => qcommuteProd (QL.t3_27 _ _) (qweak b)) a
/-- ✱91·3 `⊢ : P ∈ Potid'R . ⊃ . R | P = P | R`. PM's Dem. -/
theorem q91_3 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPotid R fun lam => P ∈ₖ lam) (R ❘ₖ P =ₖ P ❘ₖ R)) :=
  have h := QL.t2_08 (S := S) (symPotid R fun lam => P ∈ₖ lam)
  qtsCommute (qpotidOut h) (qcommuteLimit (qsyl h (qpotidGiven R _)) (qput (qsym22_42 _)))
    (qeqSelf (qput (qgivenRProd _ _)))
/-- If under H one has PR_stQ and X commutes with both Q and R, then X commutes with P under H. -/
theorem qstCommute [Reducibility S] {H : QF V} {P Q R X : Sym V (.rel k k)}
    (h : QThm S (imp H (symHolds P R₍ₛₜ₎ₖ Q))) (a : QThm S (imp H (X ❘ₖ Q =ₖ Q ❘ₖ X)))
    (b : QThm S (imp H (X ❘ₖ R =ₖ R ❘ₖ X))) : QThm S (imp H (X ❘ₖ P =ₖ P ❘ₖ X)) :=
  qstInd (φ := fun T => X ❘ₖ T =ₖ T ❘ₖ X) (KMap.extEq (qrelProdL X).1.2 (qrelProdR X).1.2)
    h (fun _ => qcommuteProd (qweak b) (QL.t3_27 _ _)) a
/-- ✱91·301 `⊢ : P ∈ R⃗_st'(I ↾ C'R) . ⊃ . R | P = P | R` [Proof as in ✱91·3] The hint. -/
theorem q91_301 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun α => P ∈ₖ α) (R ❘ₖ P =ₖ P ❘ₖ R)) :=
  let Φ := symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)
  let H := symDesc Φ fun α => P ∈ₖ α
  have g : QThm S (imp H (symGiven R)) :=
    qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun _ => qfieldGiven R _) (qiffMp (q10_23 _ _)))
  have d : QThm S (imp H (iff H (P ∈ₖ symRefCls R₍ₛₜ₎ₖ (𝐈ₖ ↾ₖ symFldCls R)))) :=
    qdescPutUnder (qextMemCls P) (qput ((qkfunReferents _).1 _)) fun χ => qimpIffTransR
      (qrelField.atUnder g (qkfunLimIdent.ext (qextHoldsR R₍ₛₜ₎ₖ⃗ₖ (Arg.app _ χ))))
      ((qrelReferents R₍ₛₜ₎ₖ).val _ (qkfunLimIdent.1 _))
  qstCommute (qsyl (qmpIff (QL.t2_08 H) d) (qiffMp (qmemReferents _ _ _)))
    (qcommuteLimit g (qput (qsym22_42 _))) (qeqSelf (qput (qgivenRProd _ _)))
/-- ✱91·302 `⊢ . | R''Potid'R = R |''Potid'R`. PM's Dem. R has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star91_302_without_given`). -/
theorem q91_302 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun α => symPotid R fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) :=
  qcommuteImages (qpotidIs hR) (q91_3 R)
/-- ✱91·303 `⊢ . | R''R⃗_st'(I ↾ C'R) = R |''R⃗_st'(I ↾ C'R)` [Proof as in ✱91·302] The hint. R has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star91_303_without_given`). -/
theorem q91_303 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun α => symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ
      (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) :=
  qcommuteImages ((qrelReferents R₍ₛₜ₎ₖ).via qkfunLimIdent (qrelField.is hR)) (q91_301 R)
/-- ✱91·304 `⊢ . | R''Pot'R = R |''Pot'R` [Proof as in ✱91·302] The hint. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star91_304_without_given`). -/
theorem q91_304 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symPot R fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) :=
  qcommuteImages (qpotIs hR) fun _ =>
    qtsCommute (qpotOut (QL.t2_08 _)) (qeqSelf (qput (qgivenRProd _ _))) (qeqSelf (qput (qgivenRProd _ _)))
/-- ✱91·31 `⊢ . Pot'R = R |''Potid'R` [✱91·24·301] The step is ✱91·302, not ✱91·301. Otherwise the hint. R has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star91_31_without_given`). -/
theorem q91_31 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symPotid R fun β => α =ₖ symProdL R ʻʻₖ β) :=
  have a := qpotIs hR
  have b := qpotidIs hR
  a.eq b KMap.id (qmapImg _) (qsymEqTrans (a.out b KMap.id (qmapImg _) (q91_24 hR))
    (b.out b (qmapImg _) (qmapImg _) (q91_302 hR)))
/-- If Q is given and R commutes with Q, the classes of referents of Q for R_ts and R_st coincide. -/
theorem qrefCommute [Reducibility S] {R Q : Sym V (.rel k k)} (g : QThm S (symGiven Q))
    (e : QThm S (R ❘ₖ Q =ₖ Q ❘ₖ R)) : QThm S (symRefCls R₍ₜₛ₎ₖ Q =ₖ symRefCls R₍ₛₜ₎ₖ Q) :=
  have r := (Arg.isKind (S := S) (.rel k k)).reflX (qgivenRProd R R)
  qsymEqI ((qkfunReferents _).1 _) ((qkfunReferents _).1 _) fun _ =>
    qiffTrans (qmemReferents _ _ _) (qiffTrans (qiffI
      (qtsInd (φ := fun X => symHolds X R₍ₛₜ₎ₖ Q) (qextHoldsL _ _) (QL.t2_08 _)
        (fun _ => qextGet (G := fun X => symHolds X R₍ₛₜ₎ₖ Q) (qextHoldsL _ _)
          (qstCommute (QL.t3_27 _ _) (qput e) (qput r)) (qsyl (QL.t3_27 _ _) (q91_201 R Q _)))
        (qancSelf (qsyl (qput g) (qfieldAll (qrelProdL R) _))))
      (qstInd (φ := fun X => symHolds X R₍ₜₛ₎ₖ Q) (qextHoldsL _ _) (QL.t2_08 _)
        (fun _ => qextPut (G := fun X => symHolds X R₍ₜₛ₎ₖ Q) (qextHoldsL _ _)
          (qtsCommute (QL.t3_27 _ _) (qput e) (qput r)) (qsyl (QL.t3_27 _ _) (q91_2 R Q _)))
        (qancSelf (qsyl (qput g) (qfieldAll (qrelProdR R) _)))))
      (qiffSymm (qmemReferents _ _ _)))
/-- ✱91·33 `⊢ . Potid'R = R⃗_st'(I ↾ C'R)`. By induction on P both ways, as P commutes with R throughout
    (`qrefCommute`). PM takes Potid'R for μ in ✱91·1 for one of the two halves; in line (1) of the Dem. the print has
    Potid'P for Potid'R (p. 592), which is false (`check_star91_33_line_1`, PM/AsPrinted90.lean), and PM corrects it in
    the errata. R has the premise that some φ! gives it, which PM does not print (`not_qthm_star91_33_without_given`).
    -/
theorem q91_33 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun α => symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => α =ₖ β) :=
  (qpotidIs hR).eq ((qrelReferents R₍ₛₜ₎ₖ).via qkfunLimIdent (qrelField.is hR)) KMap.id KMap.id
    (qrefCommute (qkfunLimIdent.1 _) (qsymEqTrans (qlimField hR).1 (qsymEqSymm (qlimField hR).2)))
/-- ✱91·331 `⊢ . Pot'R = R⃗_st'R`. By the lemma of ✱91·33 (`qrefCommute`), with R for I ↾ C'R. PM has it from
    ✱91·24·33·251. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_331_without_given`). -/
theorem q91_331 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ R) fun β => α =ₖ β) :=
  (qpotIs hR).eq ((qrelReferents R₍ₛₜ₎ₖ).is hR) KMap.id KMap.id
    (qrefCommute hR ((Arg.isKind _).reflX (qgivenRProd R R)))
/-- If P belongs to Potid'R under H, its field is included in the field of R under H, for the classes. -/
theorem qpotidField [Reducibility S] {H : QF V} {P R : Sym V (.rel k k)}
    (h : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam))) : QThm S (imp H (symFldCls P ⊂ₖ symFldCls R)) :=
  qmpIff (qsyl h (q91_27 R P)) (qrelField.at2Under qrelField (qsyl (qpotidOut h) (qholdsLeft _ _ _))
    (qsyl h (qpotidGiven R _)) (G := symSub) qextSubL qextSubR)
/-- ✱91·34 `⊢ : P, Q ∈ Potid'R . ⊃ . P | Q = Q | P`. "This is the commutative law for the relative product of two
    powers of R" (p. 592). PM's Dem. -/
theorem q91_34 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)) (P ❘ₖ Q =ₖ Q ❘ₖ P)) :=
  have p := QL.t3_26 (S := S) (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)
  qtsCommute (qpotidOut (QL.t3_27 _ _))
    (qcommuteLimit (qsyl (qpotidOut p) (qholdsLeft _ _ _)) (qpotidField p))
    (qsyl (qsyl p (q91_3 R P)) ((Arg.isKind _).symm _ _))
/-- ✱91·341 `⊢ : P, Q ∈ Potid'R . ⊃ . P | Q ∈ Potid'R`. P | Q has R_ts to P by ✱91·241, and P has it to I ↾ C'R; R_ts
    is transitive. PM goes by induction on Q, with ✱91·281. -/
theorem q91_341 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => P ❘ₖ Q ∈ₖ lam)) :=
  have p := QL.t3_26 (S := S) (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)
  have a := qpotidOut p
  have e := (qlimAtField (qsyl a (qholdsLeft _ _ _)) (qpotidField p)).1
  qpotidIn (qsyl p (qpotidGiven R _)) (qancTrans (qsyl (qpotidOut (QL.t3_27 _ _)) (q91_241 R _ Q P))
    (qextPut (G := fun X => symHolds X R₍ₜₛ₎ₖ (𝐈ₖ ↾ₖ symFldCls R)) (qextHoldsL _ _) e a))
/-- ✱91·342 `⊢ : P ∈ Potid'R . Q ∈ Pot'R . ⊃ . P | Q ∈ Pot'R`. P | Q has R_ts to P | R by ✱91·241, and P | R is in
    Pot'R by ✱91·28. PM goes by induction on Q, with ✱91·282. -/
theorem q91_342 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPot R fun lam => Q ∈ₖ lam))
      (symPot R fun lam => P ❘ₖ Q ∈ₖ lam)) :=
  qpotIn (qancTrans (qsyl (qpotOut (QL.t3_27 _ _)) (q91_241 R R Q P))
    (qpotOut (qsyl (QL.t3_26 _ _) (q91_28 R P))))
/-- Under H, membership in Pot'R entails membership in Potid'R. -/
theorem qpotLift [Reducibility S] {H : QF V} {P R : Sym V (.rel k k)}
    (h : QThm S (imp H (symPot R fun lam => P ∈ₖ lam))) : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam)) :=
  let I := 𝐈ₖ ↾ₖ symFldCls R
  have g := qsyl h (qpotGiven R _)
  have e := (qlimAtField g (qput (qsym22_42 _))).2
  qpotidIn g (qancTrans (qpotOut h)
    (qextGet (G := fun X => symHolds X R₍ₜₛ₎ₖ I) (qextHoldsL _ _) e
      (qsyl (qancSelf (qsyl (qput (qkfunLimIdent.1 _)) (qfieldAll (qrelProdR R) I))) (q91_2 R I I))))
/-- ✱91·343 `⊢ : P, Q ∈ Pot'R . ⊃ . P | Q ∈ Pot'R` [✱91·342·23] The hint, with P ∈ Pot'R . ⊃ . P ∈ Potid'R for any R
    (`qpotLift`). -/
theorem q91_343 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPot R fun lam => P ∈ₖ lam) (symPot R fun lam => Q ∈ₖ lam))
      (symPot R fun lam => P ❘ₖ Q ∈ₖ lam)) :=
  qsyl (qcomp (qpotLift (QL.t3_26 _ _)) (QL.t3_27 _ _)) (q91_342 R P Q)
/-- ✱91·35 `⊢ . I ↾ C'R ∈ Potid'R` [✱91·23] From (I ↾ C'R)R_ts(I ↾ C'R), and not from ✱91·23. R has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star91_35_without_given`). -/
theorem q91_35 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => symPotid R fun α => 𝐈ₖ ↾ₖ γ ∈ₖ α) :=
  have a := qrelField.is hR
  have b := qpotidIs hR
  have g := (qkfunLimIdent (S := S)).1 (symFldCls R)
  QThm.mp (QThm.mp g (qsyl (qancSelf (qfieldAll (qrelProdR R) _)) (qiffMpr (qmemReferents R₍ₜₛ₎ₖ _ _))))
    (qiffMpr (a.at2 b (G := fun γ α => 𝐈ₖ ↾ₖ γ ∈ₖ α) (fun α => qkfunLimIdent.ext (qextMem α))
      fun γ => qextMemCls (𝐈ₖ ↾ₖ γ)))
/-- ✱91·351 `⊢ . R ∈ Pot'R` [✱91·264] From RR_tsR, and not from ✱91·264. R has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star91_351_without_given`). -/
theorem q91_351 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun lam => R ∈ₖ lam) :=
  QThm.mp hR (qpotIn (qancSelf (qfieldAll (qrelProdR R) R)))
/-- ✱91·352 `⊢ . R² ∈ Pot'R` [✱91·282·351] The hint. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_352_without_given`). -/
theorem q91_352 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun lam => R ❘ₖ R ∈ₖ lam) :=
  QThm.mp (q91_351 hR) (q91_282 R R)
/-- ✱91·36 `⊢ : P ∈ Pot'R . ⊃ . P | R, R | P ∈ Pot'R` [✱91·343·351] The hint, with ✱91·282 for P | R. -/
theorem q91_36 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => P ∈ₖ lam) (QF.and (symPot R fun lam => P ❘ₖ R ∈ₖ lam)
      (symPot R fun lam => R ❘ₖ P ∈ₖ lam))) :=
  have a := qpotIn (qancSelf (qsyl (qpotGiven R (fun lam => P ∈ₖ lam) (S := S)) (qfieldAll (qrelProdR R) R)))
  qcomp (q91_282 R P) (qsyl (qcomp a (QL.t2_08 _)) (q91_343 R R P))

/-! ## ✱91·37 to ✱91·46: induction, and the order of the powers -/
/-- For extensional φ, if H gives Q, makes AX equivalent to XR_tsQ for every X and makes C equivalent to φQ,
    then under H all A have φ just when C holds and AX with φX implies φ(X | R) at every value X. -/
theorem qtsCriterion [Reducibility S] {H C : QF V} {R Q : Sym V (.rel k k)} {A φ : Sym V (.rel k k) → QF V}
    (hφ : Kind.Ext S (Arg.el (.rel k k)) φ) (g : QThm S (imp H (symGiven Q)))
    (e : ∀ X, QThm S (imp H (iff (A X) (symHolds X R₍ₜₛ₎ₖ Q)))) (c : QThm S (imp H (iff C (φ Q)))) :
    QThm S (imp H (iff (symAll fun X => imp (A X) (φ X))
      (QF.and C (symAll fun X => imp (QF.and (A X) (φ X)) (φ (X ❘ₖ R)))))) :=
  let B := fun X => symHolds X R₍ₜₛ₎ₖ Q
  let L := symAll fun X => imp (B X) (φ X)
  let D := fun X => QF.and (B X) (φ X)
  let T := fun X => imp (D X) (φ (X ❘ₖ R))
  let M := QF.and (φ Q) (symAll T)
  have b : QThm S (imp H (B Q)) := qancSelf (qsyl g (qfieldAll (qrelProdR R) _))
  have f : ∀ X, QThm S (imp H (symGiven X)) → QThm S (imp (QF.and H L) (imp (B X) (φ X))) :=
    fun _ u => qimpMpH (QL.t3_27 _ _) (qweak (qallUnder (G := fun X => imp (B X) (φ X))
      (Kind.ext_imp (qextHoldsL _ _) hφ) u))
  have a : QThm S (imp (QF.and H L) M) :=
    qcomp (qimpMpH (qweak b) (f Q g)) (q10_11_21 fun τ => qded
      (qimpMpH (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_2 R Q (Arg.app (.rel k k) τ)))
        (qweak (f _ (qput (qgivenRProd _ _))))))
  have d : QThm S (imp (QF.and H M) L) :=
    q10_11_21 fun _ => qded (qsyl (qtsInd (φ := D) (Kind.ext_and (qextHoldsL _ _) hφ) (QL.t3_27 _ _)
      (fun τ => qcomp (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_2 R Q _))
        (qimpMpH (QL.t3_27 _ _) (qweak (qweak (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
          (q10_1 (fun σ => T (Arg.app (.rel k k) σ)) τ))))))
      (qweak (qcomp (qweak b) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))) (QL.t3_27 _ _))
  qimpIffTrans (Kind.qimpAll fun _ => qimpImpIffCongr (e _) (qput (QL.t4_2 _)))
    (qimpIffTrans (qiffUnder (qded a) (qded d)) (qimpIffSymm (Kind.qimpAndIffCongr c
      (Kind.qimpAll fun _ => qimpImpIffCongr (Kind.qimpAndIffCongr (e _) (qput (QL.t4_2 _))) (qput (QL.t4_2 _))))))
/-- ✱91·37 `⊢ :. Potid'R ⊂ μ . ≡ : I ↾ C'R ∈ μ : S ∈ Potid'R . S ∈ μ . ⊃_S . S | R ∈ μ`. PM's Dem., as a lemma that
    serves for the next three too (`qtsCriterion`). -/
theorem q91_37 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls (.rel k k))) :
    QThm S (iff (symPotid R fun lam => lam ⊂ₖ μ) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => 𝐈ₖ ↾ₖ γ ∈ₖ μ)
      (symAll fun T => imp (QF.and (symPotid R fun lam => T ∈ₖ lam) (T ∈ₖ μ)) (T ❘ₖ R ∈ₖ μ)))) :=
  have g := QL.t2_08 (S := S) (symGiven R)
  have a := qpotidUnder g (qextSubL μ)
  have b := qtsCriterion (R := R) (A := fun X => symPotid R fun α => X ∈ₖ α)
    (φ := fun X => X ∈ₖ μ) (qextMem μ) (qput (qkfunLimIdent.1 (symFldCls R)))
    (fun X => qimpIffTransR (qpotidUnder g (qextMemCls X)) (qmemReferents _ _ _))
    (qrelField.atUnder g (qkfunLimIdent.ext (qextMem μ)))
  qiffOfBoth (qpotidGiven R _) (qsyl (QL.t3_26 _ _) (qfieldGiven R _))
    (qimpIffTrans a (qimpIffTrans (Kind.qimpAll fun _ =>
      qimpImpIffCongr (qimpIffSymm (qpotidUnder g (qextMemCls _))) (qput (QL.t4_2 _))) b))
/-- ✱91·371 `⊢ :. P ∈ Potid'R . ⊃_P . φP : ≡ : φ(I ↾ C'R) : S ∈ Potid'R . φS . ⊃_S . φ(S | R)` [✱91·37] The lemma of
    ✱91·37, with φ itself for membership of μ. φ has the premise that identical things have equivalent φ, which PM
    does not print (`not_qthm_star91_371_without_ext`). R has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star91_371_without_given_R`). -/
theorem q91_371 [Reducibility S] {φ : Sym V (.rel k k) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k k)) φ)
    {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symAll fun P => imp (symPotid R fun lam => P ∈ₖ lam) (φ P))
      (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ)) (symAll fun T => imp
      (QF.and (symPotid R fun lam => T ∈ₖ lam) (φ T)) (φ (T ❘ₖ R))))) :=
  have g := QL.t2_08 (S := S) (symGiven R)
  QThm.mp hR (qtsCriterion (R := R) (A := fun X => symPotid R fun α => X ∈ₖ α)
    hφ (qput (qkfunLimIdent.1 (symFldCls R)))
    (fun X => qimpIffTransR (qpotidUnder g (qextMemCls X)) (qmemReferents _ _ _))
    (qrelField.atUnder g (qkfunLimIdent.ext hφ)))
/-- ✱91·372 `⊢ :. Pot'R ⊂ μ . ≡ : R ∈ μ : S ∈ Pot'R . S ∈ μ . ⊃_S . S | R ∈ μ` [Proof as in ✱91·37] The hint. -/
theorem q91_372 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls (.rel k k))) :
    QThm S (iff (symPot R fun lam => lam ⊂ₖ μ) (QF.and (R ∈ₖ μ) (symAll fun T => imp
      (QF.and (symPot R fun lam => T ∈ₖ lam) (T ∈ₖ μ)) (T ❘ₖ R ∈ₖ μ)))) :=
  have g := QL.t2_08 (S := S) (symGiven R)
  have a := qpotUnder g (qextSubL μ)
  have b := qtsCriterion (R := R) (A := fun X => symPot R fun α => X ∈ₖ α)
    (φ := fun X => X ∈ₖ μ) (qextMem μ) g (fun X => qput (q91_12 R X)) (qput (QL.t4_2 _))
  qiffOfBoth (qpotGiven R _) (qsyl (QL.t3_26 _ _) (qmemGiven R μ))
    (qimpIffTrans a (qimpIffTrans (Kind.qimpAll fun _ =>
      qimpImpIffCongr (qimpIffSymm (qpotUnder g (qextMemCls _))) (qput (QL.t4_2 _))) b))
/-- ✱91·373 `⊢ :. P ∈ Pot'R . ⊃_P . φP : ≡ : φR : S ∈ Pot'R . φS . ⊃_S . φ(S | R)` [✱91·372] "a form of induction
    which is sometimes more powerful than" ✱91·171 (p. 586). The lemma of ✱91·37, with φ itself for membership of μ. φ
    has the premise that identical things have equivalent φ, which PM does not print
    (`not_qthm_star91_373_without_ext`). R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_373_without_given_R`). -/
theorem q91_373 [Reducibility S] {φ : Sym V (.rel k k) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k k)) φ)
    {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symAll fun P => imp (symPot R fun lam => P ∈ₖ lam) (φ P)) (QF.and (φ R) (symAll fun T => imp
      (QF.and (symPot R fun lam => T ∈ₖ lam) (φ T)) (φ (T ❘ₖ R))))) :=
  QThm.mp hR (qtsCriterion (R := R) (A := fun X => symPot R fun α => X ∈ₖ α)
    hφ (QL.t2_08 _) (fun X => qput (q91_12 R X)) (qput (QL.t4_2 _)))
/-- ✱91·41 `⊢ . R⃗_ts'(P | R) = P |''Pot'R` [✱91·25 P, R/Q, P . (✱91·03)] It is ✱91·263 with P for Q. The hint. R has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star91_41_without_given`). -/
theorem q91_41 [Reducibility S] (P : Sym V (.rel k l)) {R : Sym V (.rel l l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (P ❘ₖ R)) fun α => symPot R fun β => α =ₖ symProdL P ʻʻₖ β) :=
  q91_263 P hR
/-- ✱91·411 `⊢ . R⃗_st'(R | P) = | P''Pot'R` [✱91·251 R/Q . ✱91·331] The hint. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star91_411_without_given`). -/
theorem q91_411 [Reducibility S] (P : Sym V (.rel k l)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (R ❘ₖ P)) fun α => symPot R fun β => α =ₖ symProdR P ʻʻₖ β) :=
  have a := (qrelReferents R₍ₛₜ₎ₖ).is (qgivenRProd R P)
  have b := (qrelReferents R₍ₛₜ₎ₖ).is hR
  have c := qpotIs hR
  have e := c.out b KMap.id KMap.id (q91_331 hR)
  a.eq c KMap.id (qmapImg _) (qsymEqTrans (a.out b KMap.id (qmapImg _) (q91_251 R P hR))
    ((qmapImg _).put (qsymEqSymm e)))
/-- ✱91·42 `⊢ . R⃗_ts'P = ι'P ∪ P |''Pot'R` [✱91·22·41] The hint. R and P have the premise that some φ! gives each,
    which PM does not print (`not_qthm_star91_42_without_given_R`, `not_qthm_star91_42_without_given_P`). -/
theorem q91_42 [Reducibility S] {R : Sym V (.rel l l)} (hR : QThm S (symGiven R))
    {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ => α =ₖ β ∪ₖ symProdL
      P ʻʻₖ γ) :=
  have a := (qrelReferents R₍ₜₛ₎ₖ).is (qgivenRProd P R)
  have b := qpotIs hR
  have e := a.out b KMap.id (qmapImg _) (q91_41 P hR)
  QThm.mp (qsymEqTrans (qrefSplit fun X => q91_212 R X hP) ((qmapUnionR _).put e))
    (qiffMpr (qdescUnionAt ((qrelReferents R₍ₜₛ₎ₖ).is hP) (qrelIota.is hP) b (qmapImg _)))
/-- ✱91·421 `⊢ . R⃗_st'P = ι'P ∪ | P''Pot'R` [✱91·221·411] The hint. R and P have the premise that some φ! gives each,
    which PM does not print (`not_qthm_star91_421_without_given_R`, `not_qthm_star91_421_without_given_P`). -/
theorem q91_421 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ => α =ₖ β ∪ₖ symProdR
      P ʻʻₖ γ) :=
  have a := (qrelReferents R₍ₛₜ₎ₖ).is (qgivenRProd R P)
  have b := qpotIs hR
  have e := a.out b KMap.id (qmapImg _) (q91_411 P hR)
  QThm.mp (qsymEqTrans (qrefSplit fun X => q91_213 R X hP) ((qmapUnionR _).put e))
    (qiffMpr (qdescUnionAt ((qrelReferents R₍ₛₜ₎ₖ).is hP) (qrelIota.is hP) b (qmapImg _)))
/-- ✱91·43 `⊢ : P ∈ Pot'R . QR_tsP . ⊃ . Q ∈ Pot'R`. From QR_tsP and PR_tsR, R_ts being transitive. PM goes by ✱91·42
    and ✱91·343; its reference ✱43·101 (p. 593) should be ✱43·1. -/
theorem q91_43 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPot R fun lam => P ∈ₖ lam) (symHolds Q R₍ₜₛ₎ₖ P)) (symPot R fun lam => Q ∈ₖ lam)) :=
  qpotIn (qancTrans (QL.t3_27 _ _) (qpotOut (QL.t3_26 _ _)))
/-- ✱91·431 `⊢ : P ∈ Potid'R . QR_tsP . ⊃ . Q ∈ Potid'R` [Proof as in ✱91·43] The hint. -/
theorem q91_431 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symHolds Q R₍ₜₛ₎ₖ P))
      (symPotid R fun lam => Q ∈ₖ lam)) :=
  qpotidIn (qsyl (QL.t3_26 _ _) (qpotidGiven R _))
    (qancTrans (QL.t3_27 _ _) (qpotidOut (QL.t3_26 _ _)))
/-- ✱91·44 `⊢ :. P, Q ∈ Potid'R . ⊃ : QR_tsP . ∨ . PR_tsQ`. PM's Dem. -/
theorem q91_44 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam))
      (.or (symHolds Q R₍ₜₛ₎ₖ P) (symHolds P R₍ₜₛ₎ₖ Q))) :=
  let φ := fun X => QF.or (symHolds X R₍ₜₛ₎ₖ P) (symHolds P R₍ₜₛ₎ₖ X)
  qtsInd (φ := φ) (qextOr (qextHoldsL _ _) (qextHoldsR _ _)) (qpotidOut (QL.t3_27 _ _))
    (fun τ =>
      let X := Arg.app (.rel k k) τ
      have g := (Arg.isKind (S := S) (.rel k k)).red_p τ
      have a := QThm.mp g (qancSelf (qfieldAll (qrelProdR R) X))
      qorOut (QL.t3_27 _ _) (qsyl (qsyl (QL.t3_27 _ _) (q91_2 R P X)) (QL.t2_2 _ _))
        (qorOut (qsyl (QL.t3_27 _ _) (qiffMp (q91_212 R P g)))
          (qsyl (qsyl (qextPut (G := fun Z => symHolds X R₍ₜₛ₎ₖ Z) (qextHoldsR _ _) (QL.t3_27 _ _) (qput a))
            (q91_2 R P X)) (QL.t2_2 _ _))
          (qsyl (QL.t3_27 _ _) (qorIn _ _))))
    (qsyl (qpotidOut (QL.t3_26 _ _)) (qorIn _ _))
/-- If P is in Potid'R and QR_tsP under H, then Q = P | T for some T in Potid'R under H. -/
theorem qtsFactor [Reducibility S] {H : QF V} {R P Q : Sym V (.rel k k)}
    (p : QThm S (imp H (symPotid R fun α => P ∈ₖ α))) (q : QThm S (imp H (symHolds Q R₍ₜₛ₎ₖ P))) :
    QThm S (imp H (symEx fun T => QF.and (symPotid R fun α => T ∈ₖ α) (Q =ₖ P ❘ₖ T))) :=
  have g := qsyl p (qpotidGiven R _)
  have c := qsubTrans (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _))) (qpotidField p)
  have e := qtsImageId R (qsyl q (qholdsRight _ _ _)) c
  have a := qmpIff (qsyl q (qiffMpr (qmemReferents _ _ _))) (qsyl e (qextMemCls Q _ _))
  qmprIff (qsyl a (qiffMp ((qrelProdL P).mem _ _))) (Kind.qimpEx fun _ =>
    Kind.qimpAndIffCongr (qpotidUnder g (qextMemCls _)) (qput (QL.t4_2 _)))
/-- ✱91·45 `⊢ :. P, Q ∈ Potid'R . ⊃ : (∃T) : T ∈ Potid'R : Q = P | T . ∨ . P = Q | T`. PM's Dem. -/
theorem q91_45 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam))
      (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ P ❘ₖ T) (P =ₖ Q ❘ₖ T)))) :=
  qsyl (qorOut (q91_44 R P Q)
    (qsyl (qtsFactor (qweak (QL.t3_26 _ _)) (QL.t3_27 _ _)) (QL.t2_2 _ _))
    (qsyl (qtsFactor (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)) (qorIn _ _)))
    (qsyl (qiffMp (q10_42 _ _)) (qiffMpr (q10_11_281 fun _ => QL.t4_4 _ _ _)))
/-- ✱91·46 `⊢ :. P, Q ∈ Potid'R . ⊃ : (∃T) : T ∈ Potid'R : Q = T | P . ∨ . P = T | Q` [✱91·45·34] The hint. -/
theorem q91_46 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam))
      (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ T ❘ₖ P) (P =ₖ T ❘ₖ Q)))) :=
  let G := fun T => QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ T ❘ₖ P) (P =ₖ T ❘ₖ Q))
  qexOut (q91_45 R P Q) fun τ =>
    let T := Arg.app (.rel k k) τ
    qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
        (qsyl (qeqTransUnder (QL.t3_27 _ _) (qweak (qsyl
          (qcomp (qweak (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (q91_34 R P T)))) (QL.t2_2 _ _))
        (qsyl (qeqTransUnder (QL.t3_27 _ _) (qweak (qsyl
          (qcomp (qweak (QL.t3_27 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (q91_34 R Q T)))) (qorIn _ _))))
      (q10_24 (fun σ => G (Arg.app (.rel k k) σ)) τ)

/-! ## ✱91·502 to ✱91·55: R_po and R_✱ -/
/-- From P ∈ Pot'R and xPy under H, xR_poy under H. -/
theorem qrpoIn [Reducibility S] {H : QF V} {R P : Sym V (.rel k k)} {x y : Sym V k}
    (p : QThm S (imp H (symPot R fun lam => P ∈ₖ lam))) (r : QThm S (imp H (symHolds x P y))) :
    QThm S (imp H (symHolds x R₍ₚₒ₎ₖ y)) :=
  qsyl (qexIn (G := fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (symHolds x T y))
    (Kind.ext_and (qextMemDesc _) (qextHoldsAny x y)) (qsyl r (qholdsGivenM _ _ _)) (qcomp p r))
    (qiffMpr (qrpoAt R x y))
/-- R ∈ Pot'R under H if H implies that some φ! gives R. -/
theorem qpotSelfUnder [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (g : QThm S (imp H (symGiven R))) :
    QThm S (imp H (symPot R fun lam => R ∈ₖ lam)) :=
  qpotIn (qancSelf (qsyl g (qfieldAll (qrelProdR R) R)))
/-- ✱91·502 `⊢ . R ⪽ R_po` [✱91·351 . (✱91·05) . ✱41·13] The hint. Nothing is asked of R, although ✱91·351 has a
    premise on it: xRy implies that some φ! gives R. -/
theorem q91_502 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ⪽ₖ R₍ₚₒ₎ₖ) :=
  q10_11 fun _ => q10_11 fun _ => qrpoIn (qpotSelfUnder (qholdsGivenM _ _ _)) (QL.t2_08 _)
/-- ✱91·503 `⊢ . R² ⪽ R_po` [✱91·352 . (✱91·05) . ✱41·13] The hint. Nothing is asked of R here either. -/
theorem q91_503 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ❘ₖ R ⪽ₖ R₍ₚₒ₎ₖ) :=
  q10_11 fun _ => q10_11 fun _ => qprodOut (QL.t2_08 _) fun _ =>
    have h := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    qrpoIn (qsyl (qpotSelfUnder (qsyl h (qholdsGivenM _ _ _))) (q91_282 R R))
      (qprodIn h (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- ✱91·504 `⊢ . D'R_po = D'R . ᗡ'R_po = ᗡ'R . C'R_po = C'R`. PM's Dem., with line (2) had for each power by ✱91·271.
    R has the premise that some φ! gives it, which PM does not print (`not_qthm_star91_504_without_given`). -/
theorem q91_504 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R₍ₚₒ₎ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ β)
      (symDesc (ᗡₖ ʻₖ R₍ₚₒ₎ₖ) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α =ₖ β)) (symDesc (𝐂ₖ ʻₖ R₍ₚₒ₎ₖ)
      fun α => symDesc (𝐂ₖ ʻₖ R) fun β => α =ₖ β)) :=
  have g := qgivenRpo (S := S) R
  have d : QThm S (symDomCls R₍ₚₒ₎ₖ =ₖ symDomCls R) :=
    qsymEqI (qkfunDom.1 _) (qkfunDom.1 _) fun _ => qiffI
      (qdomOut (QL.t2_08 _) fun _ => qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qrpoAt R _ _))) fun τ =>
        have e := (qrelDom.is ((Arg.isKind (.rel k k)).red_p (S := S) τ)).at2 (qrelDom.is hR)
          (G := symSub) qextSubL qextSubR
        qsubTake (qsyl (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_271 R _))
          (QL.t3_26 _ _)) (qiffMp e)) (qdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
      (qdomOut (QL.t2_08 _) fun _ => qdomHas (qrSubTake (qput (q91_502 R)) (QL.t3_27 _ _)))
  have c : QThm S (symCdomCls R₍ₚₒ₎ₖ =ₖ symCdomCls R) :=
    qsymEqI (qkfunCdom.1 _) (qkfunCdom.1 _) fun _ => qiffI
      (qcdomOut (QL.t2_08 _) fun _ => qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qrpoAt R _ _))) fun τ =>
        have e := (qrelCdom.is ((Arg.isKind (.rel k k)).red_p (S := S) τ)).at2 (qrelCdom.is hR)
          (G := symSub) qextSubL qextSubR
        qsubTake (qsyl (qsyl (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_271 R _))
          (QL.t3_27 _ _)) (qiffMp e)) (qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
      (qcdomOut (QL.t2_08 _) fun _ => qcdomHas (qrSubTake (qput (q91_502 R)) (QL.t3_27 _ _)))
  qandI (qandI ((qrelDom.is g).eq (qrelDom.is hR) .id .id d) ((qrelCdom.is g).eq (qrelCdom.is hR) .id .id c))
    ((qrelField.is g).eq (qrelField.is hR) .id .id (qsymEqTrans (qsym33_16 _)
      (qsymEqTrans ((qmapUnionL _).put d) (qsymEqTrans ((qmapUnionR _).put c) (qsymEqSymm (qsym33_16 R))))))
/-- From P ∈ Pot'R under H, P ∈ Potid'R under H. -/
theorem qpotToId [Reducibility S] {H : QF V} {R P : Sym V (.rel k k)}
    (p : QThm S (imp H (symPot R fun lam => P ∈ₖ lam))) :
    QThm S (imp H (symPotid R fun lam => P ∈ₖ lam)) :=
  let I := 𝐈ₖ ↾ₖ symFldCls R
  have g := qsyl p (qpotGiven R _)
  have e := qsyl (qmprIff (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _)))
    (qrelDom.atUnder g (qextSubL (symFldCls R)))) (q50_63 R _)
  have a := QThm.mp (qgivenLimCdom _ _) (qfieldAll (S := S) (qrelProdR R) I)
  qpotidIn g (qancTrans (qpotOut p) (qextGet (G := fun T => symHolds T R₍ₜₛ₎ₖ I) (qextHoldsL _ _) e
    (qsyl (qancSelf (qput a)) (q91_2 R I I))))
/-- ✱91·51 `⊢ . R_po | R = R | R_po`. At each couple, for each power, by ✱91·3. PM has it for the classes, by
    ✱43·42·421 and ✱91·304. -/
theorem q91_51 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ❘ₖ R =ₖ R ❘ₖ R₍ₚₒ₎ₖ) :=
  qsymEqRI (qgivenRProd _ _) (qgivenRProd _ _) fun φ θ => qiffI
    (qprodOut (QL.t2_08 _) fun _ =>
      qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qrpoAt R _ _))) fun _ =>
        have p := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        qprodOut (qextPut (G := fun T => symHolds (Arg.app k φ) T (Arg.app k θ)) (qextHoldsAny _ _)
           (qsyl (qpotToId p) (q91_3 R _))
          (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))) fun _ =>
            qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qrpoIn (qweak p) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
    (qprodOut (QL.t2_08 _) fun _ =>
      qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qiffMp (qrpoAt R _ _))) fun _ =>
        have p := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
        qprodOut (qextGet (G := fun T => symHolds (Arg.app k φ) T (Arg.app k θ)) (qextHoldsAny _ _)
           (qsyl (qpotToId p) (q91_3 R _))
          (qprodIn (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) fun _ =>
            qprodIn (qrpoIn (qweak p) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- ✱91·511 `⊢ . R_po | R ⪽ R_po` [✱43·421 . ✱91·283 . ✱41·161] At each couple, for each power, by ✱91·282, and not by
    ✱43·421 and ✱41·161. So nothing is asked of R, although ✱91·283 has a premise on it. -/
theorem q91_511 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ❘ₖ R ⪽ₖ R₍ₚₒ₎ₖ) :=
  q10_11 fun _ => q10_11 fun _ => qprodOut (QL.t2_08 _) fun _ =>
    qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qrpoAt R _ _))) fun _ =>
      qrpoIn (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_282 R _))
        (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
/-- ✱91·512 `⊢ . R_po ⪽ R_✱ | R`. PM's Dem. -/
theorem q91_512 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ⪽ₖ R✱ₖ ❘ₖ R) :=
  have b : QThm S (R ⪽ₖ R✱ₖ ❘ₖ R) := q10_11 fun _ => q10_11 fun _ =>
    qprodIn (qancSelf (qfieldLeft (QL.t2_08 _))) (QL.t2_08 _)
  q10_11 fun _ => q10_11 fun _ => qexOut (qiffMp (qrpoAt R _ _)) fun _ =>
    qrSubTake (qtsInd (φ := fun T => T ⪽ₖ R✱ₖ ❘ₖ R)
      (qextRSubL (R✱ₖ ❘ₖ R)) (qpotOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (fun _ => qprodMono (qrSubTrans (QL.t3_27 _ _) (qput (q90_16 R))) (qput (qsym23_42 R))) (qput b))
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
/-- For any R, R_✱ is contained in the sum of the class that Potid'R is. -/
theorem qancPotidSum [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (R✱ₖ ⪽ₖ ṡʻ(symPotidCls R)) :=
  let I := 𝐈ₖ ↾ₖ symFldCls R
  let A := symPotidCls R
  have i := QThm.mp (qgivenLimCdom _ _) (qfieldAll (S := S) (qrelProdR R) I)
  have b : QThm S (I ⪽ₖ ṡʻA) := QThm.mp (QThm.mp i (qsyl (qancSelf (QL.t2_08 _))
    (qiffMpr (qmemReferents R₍ₜₛ₎ₖ I I)))) (q41_13 A I)
  q10_11 fun φ => q10_11 fun _ =>
    have h := QL.t2_08 (S := S) (symHolds (Arg.app k φ) R✱ₖ _)
    qancInd (qextHoldsR (ṡʻA) (Arg.app k φ)) h
      (fun _ _ => qexOut (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (q41_11 A _ _))) fun _ =>
        have p := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qmemReferents R₍ₜₛ₎ₖ _ I))
        qrSubTake (qsyl (qsyl (qsyl p (q91_2 R I _)) (qiffMpr (qmemReferents R₍ₜₛ₎ₖ _ I))) (q41_13 A _))
          (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
      (qrSubTake (qput b) (qlimIn (qsyl (qeqSelf (qsyl h (qholdsLeft _ _ _))) (qiffMpr (q50_1 _ _))) (qancLeft h)))
/-- ✱91·513 `⊢ . R_✱ ⪽ ṡ'Potid'R`. PM's Dem., with line (2) had for each power by ✱91·2. R has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star91_513_without_given`). -/
theorem q91_513 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun lam => R✱ₖ ⪽ₖ ṡʻlam) :=
  QThm.mp (qancPotidSum R) (qiffMpr ((qpotidIs hR).at (qmapRSum.ext (qextRSubR R✱ₖ))))
/-- ✱91·514 `⊢ . R_✱ | R ⪽ R_po`. At each couple, for each power, by the lines of ✱91·513 and by ✱91·28. PM has it for
    the classes, by ✱43·421 and ✱91·24, and nothing is asked of R here. -/
theorem q91_514 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ❘ₖ R ⪽ₖ R₍ₚₒ₎ₖ) :=
  q10_11 fun _ => q10_11 fun _ => qprodOut (QL.t2_08 _) fun _ =>
    have r := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have a := qrSubTake (qput (qancPotidSum R)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
    qexOut (qsyl a (qiffMp (q41_11 _ _ _))) fun _ =>
      qrpoIn (qsyl (qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qpotidUnder (qweak (qsyl r (qholdsGivenM _ _ _))) (qextMemCls _))) (q91_28 R _))
        (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak r))
/-- ✱91·52 `⊢ . R_po = R_✱ | R = R | R_✱` [✱91·512·514 . ✱90·32] With ✱91·54 it is "fundamental in the theory of
    inductive relations" (p. 587). The hint. -/
theorem q91_52 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (R₍ₚₒ₎ₖ =ₖ R✱ₖ ❘ₖ R) (R✱ₖ ❘ₖ R =ₖ R ❘ₖ R✱ₖ)) :=
  have e := q90_32 (S := S) R
  qandI (qsymEqRI (qgivenRpo R) (qgivenRProd _ _) fun _ _ =>
    qiffI (qrSubTake (qput (q91_512 R)) (QL.t2_08 _)) (qrSubTake (qput (q91_514 R)) (QL.t2_08 _)))
    (qsymEqSymm (qsymEqTrans (QThm.mp e (QL.t3_26 _ _)) (QThm.mp e (QL.t3_27 _ _))))
/-- If the converses of R, P and Q are T, U and W, respectively, then PR_tsQ implies UT_stW. -/
theorem qtsConv [Reducibility S] {R P Q T U W : Sym V (.rel k k)}
    (r : QThm S (R̆ₖ =ₖ T)) (p : QThm S (P̆ₖ =ₖ U)) (q : QThm S (Q̆ₖ =ₖ W)) :
    QThm S (imp (symHolds P R₍ₜₛ₎ₖ Q) (symHolds U T₍ₛₜ₎ₖ W)) :=
  have i := QThm.mp (qkfunConv.1 _) (qfieldAll (S := S) (qrelProdL T) Q̆ₖ)
  have a := qextGet (G := fun X => symHolds Q̆ₖ T₍ₛₜ₎ₖ X) (qextHoldsR _ _) (qput q)
    (qancSelf (qput i))
  qextGet (G := fun X => symHolds X T₍ₛₜ₎ₖ W) (qextHoldsL _ _) (qput p)
    (qtsInd (φ := fun X => symHolds X̆ₖ T₍ₛₜ₎ₖ W) (qkfunConv.ext (qextHoldsL _ _)) (QL.t2_08 _)
      (fun τ => qextPut (G := fun X => symHolds X T₍ₛₜ₎ₖ W) (qextHoldsL _ _)
        (qput (qsymEqTrans (qsym34_2 (Arg.app (.rel k k) τ) R) (qprodPutL r _)))
        (qsyl (QL.t3_27 _ _) (q91_201 T W _))) a)
/-- For a given R, P ∈ Potid'R is equivalent to PR_st(I ↾ C'R), with the field written as a class. -/
theorem qpotidSt [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (P : Sym V (.rel k k)) :
    QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symHolds P R₍ₛₜ₎ₖ (𝐈ₖ ↾ₖ symFldCls R))) :=
  have d := (qrelReferents (symRst (l := k) R)).via qkfunLimIdent (qrelField.is hR)
  have e := (qpotidIs hR).out d .id .id (q91_33 hR)
  qiffTrans ((qpotidIs hR).at (qextMemCls P))
    (qiffTrans (QThm.mp e (qextMemCls P _ _)) (qmemReferents R₍ₛₜ₎ₖ P _))
/-- ✱91·521 `⊢ : P ∈ Potid'R . ≡ . P̆ ∈ Potid'R̆`. By induction on P: if P comes from I ↾ C'R by | R, then P̆ comes
    from it by R̆ | (`qtsConv`), and ✱91·33 turns this into P̆ ∈ Potid'R̆. PM takes Cnv''μ for μ in ✱91·15. In line
    (5) of the Dem. the print has S | R ∈ μ for the R | S ∈ μ of line (4), and then ✱91·15 for ✱91·1·33 (p. 596). R
    and P have the premise that some φ! gives each, which PM does not print (`not_qthm_star91_521_without_given_R`,
    `not_qthm_star91_521_without_given_P`). -/
theorem q91_521 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symPotid R̆ₖ fun lam => P̆ₖ ∈ₖ lam)) :=
  have g := (qkfunConv (S := S)).1 R
  have e := qconvIdField (S := S) R
  have b := qsymEqTrans (KMap.put qkfunConv.2 (qsymEqSymm e)) (qconvTwice (qgivenLimCdom _ _))
  qiffI (qsyl (qpotidOut (QL.t2_08 _)) (qsyl (qtsConv ((Arg.isKind _).reflX g)
      ((Arg.isKind _).reflX (qkfunConv.1 P)) e) (qiffMpr (qpotidSt g _))))
    (qsyl (qpotidOut (QL.t2_08 _)) (qsyl (qtsConv (qconvTwice hR) (qconvTwice hP) b)
      (qiffMpr (qpotidSt hR P))))
/-- For a given R, P ∈ Pot'R is equivalent to PR_stR. -/
theorem qpotSt [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) (P : Sym V (.rel k k)) :
    QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symHolds P R₍ₛₜ₎ₖ R)) :=
  have d := (qrelReferents (symRst (l := k) R)).is hR
  have e := (qpotIs hR).out d .id .id (q91_331 hR)
  qiffTrans ((qpotIs hR).at (qextMemCls P))
    (qiffTrans (QThm.mp e (qextMemCls P _ _)) (qmemReferents R₍ₛₜ₎ₖ P R))
/-- ✱91·522 `⊢ : P ∈ Pot'R . ≡ . P̆ ∈ Pot'R̆` [Proof as in ✱91·521] The lines of ✱91·521, with ✱91·331 for ✱91·33. R
    and P have the premise that some φ! gives each, which PM does not print (`not_qthm_star91_522_without_given_R`,
    `not_qthm_star91_522_without_given_P`). -/
theorem q91_522 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symPot R̆ₖ fun lam => P̆ₖ ∈ₖ lam)) :=
  have g := (qkfunConv (S := S)).1 R
  have e := (Arg.isKind _).reflX g
  qiffI (qsyl (qpotOut (QL.t2_08 _)) (qsyl (qtsConv e ((Arg.isKind _).reflX (qkfunConv.1 P)) e)
      (qiffMpr (qpotSt g _))))
    (qsyl (qpotOut (QL.t2_08 _)) (qsyl (qtsConv (qconvTwice hR) (qconvTwice hP) (qconvTwice hR))
      (qiffMpr (qpotSt hR P))))
/-- R_po is R_✱ | R. -/
theorem qrpoLast [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ =ₖ R✱ₖ ❘ₖ R) :=
  QThm.mp (q91_52 R) (QL.t3_26 _ _)
/-- R_po is R | R_✱. -/
theorem qrpoFirst [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ =ₖ R ❘ₖ R✱ₖ) :=
  qsymEqTrans (qrpoLast R) (QThm.mp (q91_52 R) (QL.t3_27 _ _))
/-- ✱91·53 `⊢ . R̆_po = (R̆)_po`. R̆_po is Cnv'R_po, by the convention on suffixes (p. 578). PM's Dem. -/
theorem q91_53 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ̆ₖ =ₖ (R̆ₖ)₍ₚₒ₎ₖ) :=
  qsymEqTrans (KMap.put qkfunConv.2 (qrpoLast R)) (qsymEqTrans (qsym34_2 _ _)
    (qsymEqTrans (qprodPutR _ (qsymEqSymm (q90_132 R))) (qsymEqSymm (qrpoFirst R̆ₖ))))
/-- For any R, R_✱ is the sum of the identity on its field and R_po. -/
theorem qancRpo [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (R✱ₖ =ₖ 𝐈ₖ ↾ₖ symFldCls R ⊍ₖ R₍ₚₒ₎ₖ) :=
  qsymEqTrans (qancLast R) ((qmapRUnionR _).put (qsymEqSymm (qrpoLast R)))
/-- ✱91·54 `⊢ . R_✱ = I ↾ C'R ⊍ R_po` [✱90·31 . ✱91·52] The hint. R has the premise that some φ! gives it, which PM
    does not print (`not_qthm_star91_54_without_given`). -/
theorem q91_54 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R₍ₚₒ₎ₖ) :=
  (qrelField.is hR).eqR ((qmapRUnionL _).comp (qmapLim 𝐈ₖ)) (qancRpo R)
/-- For every R, R_po is contained in R_✱. -/
theorem qrpoAnc [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ⪽ₖ R✱ₖ) :=
  QThm.mp (q91_512 R) (qrSubTrans (QL.t2_08 _) (qput (q90_16 R)))
/-- From xR_✱y and x ≠ y under H, xR_poy under H. -/
theorem qancDistinct [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (h : QThm S (imp H (symHolds x R✱ₖ y))) (n : QThm S (imp H (x ≠ₖ y))) :
    QThm S (imp H (symHolds x R₍ₚₒ₎ₖ y)) :=
  qrJoinOut (qextGet (G := fun T => symHolds x T y) (qextHoldsAny _ _) (qput (qancRpo R)) h)
    (qclash (qsyl (qlimL (QL.t3_27 _ _)) (qiffMp (q50_1 x y))) (qweak n)) (QL.t3_27 _ _)
/-- ✱91·541 `⊢ . R_✱ ∩̇ J = R_po ∩̇ J` [✱25·401 . (✱50·02) . ✱35·441 . ✱91·54] At each couple: by ✱91·54, if xR_✱y and
    x ≠ y, then xR_poy (`qancDistinct`). PM goes by ✱25·401 and ✱35·441. -/
theorem q91_541 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ∩̇ₖ 𝐉ₖ =ₖ R₍ₚₒ₎ₖ ∩̇ₖ 𝐉ₖ) :=
  qsymEqRI (qgivenRInter _ _) (qgivenRInter _ _) fun φ θ =>
    have e := q50_11 (S := S) ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ)
    qiffI (qrMeetIn (qancDistinct (qrMeetL (QL.t2_08 _)) (qsyl (qrMeetR (QL.t2_08 _)) (qiffMp e)))
        (qrMeetR (QL.t2_08 _)))
      (qrMeetIn (qrSubTake (qput (qrpoAnc R)) (qrMeetL (QL.t2_08 _))) (qrMeetR (QL.t2_08 _)))
/-- ✱91·542 `⊢ : xR_✱y . x ≠ y . ≡ . xR_poy . x ≠ y` [✱91·541 . ✱50·11] By the lemma of ✱91·541 (`qancDistinct`), and
    so without ✱50·11. -/
theorem q91_542 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (QF.and (symHolds x R✱ₖ y) (x ≠ₖ y)) (QF.and (symHolds x R₍ₚₒ₎ₖ y) (x ≠ₖ y))) :=
  qiffI (qcomp (qancDistinct (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _))
    (qcomp (qrSubTake (qput (qrpoAnc R)) (QL.t3_26 _ _)) (QL.t3_27 _ _))
/-- ✱91·543 `⊢ . R_✱''β = (β ∩ C'R) ∪ R_po''β`. PM's Dem. R has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star91_543_without_given`). -/
theorem q91_543 [Reducibility S] (β : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ ʻʻₖ β =ₖ β ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ ʻʻₖ β) :=
  (qrelField.is hR).eqR ((qmapUnionL _).comp (qmapInterR β)) (qimgIdSum β (qancRpo R))
/-- For any R, the converse of R_✱ is the sum of the identity on its field and the converse of R_po. -/
theorem qancRpoConv [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (R✱ₖ̆ₖ =ₖ 𝐈ₖ ↾ₖ symFldCls R ⊍ₖ R₍ₚₒ₎ₖ̆ₖ) :=
  qsymEqTrans (qconvSplit (qancLast R)) ((qmapRUnionR _).put
    (qsymEqSymm (qsymEqTrans (KMap.put qkfunConv.2 (qrpoLast R)) (qsym34_2 _ _))))
/-- ✱91·544 `⊢ . R̆_✱''β = (β ∩ C'R) ∪ R̆_po''β`. PM prints no proof. From the converse of ✱91·54, as ✱91·543. R has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star91_544_without_given`). -/
theorem q91_544 [Reducibility S] (β : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ̆ₖ ʻʻₖ β =ₖ β ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β) :=
  (qrelField.is hR).eqR ((qmapUnionL _).comp (qmapInterR β)) (qimgIdSum β (qancRpoConv R))
/-- ✱91·545 `⊢ : β ⊂ C'R . ⊃ . R_✱''β = β ∪ R_po''β` [✱91·543 . ✱22·621] The hint, by the lines of ✱91·543. Nothing is
    asked of R, although ✱91·543 has a premise on it: by the hypothesis some φ! gives C'R. -/
theorem q91_545 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => β ⊂ₖ γ) (R✱ₖ ʻʻₖ β =ₖ β ∪ₖ R₍ₚₒ₎ₖ ʻʻₖ β)) :=
  have a := qimgIdSum (S := S) β (qancRpo R)
  qsyl (qsyl (qsubFieldClass (QL.t2_08 _)) (qsplitSub a a)) (QL.t3_26 _ _)
/-- ✱91·546 `⊢ : β ⊂ C'R . ⊃ . R̆_✱''β = β ∪ R̆_po''β`. PM prints no proof. From the converse of ✱91·54, as ✱91·545. -/
theorem q91_546 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => β ⊂ₖ γ) (R✱ₖ̆ₖ ʻʻₖ β =ₖ β ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β)) :=
  have a := qimgIdSum (S := S) β (qancRpoConv R)
  qsyl (qsyl (qsubFieldClass (QL.t2_08 _)) (qsplitSub a a)) (QL.t3_26 _ _)
/-- If PR_ts(I ↾ C'R) under H, with the field written as a class, then P ⪽ R_✱ under H. -/
theorem qtsIdSubAnc [Reducibility S] {H : QF V} {R P : Sym V (.rel k k)}
    (h : QThm S (imp H (symHolds P R₍ₜₛ₎ₖ (𝐈ₖ ↾ₖ symFldCls R)))) : QThm S (imp H (P ⪽ₖ R✱ₖ)) :=
  qtsInd (φ := fun T => T ⪽ₖ R✱ₖ) (qextRSubL _) h
    (fun _ => qsyl (QL.t3_27 _ _) (q90_161 R _)) (qput (qancId R))
/-- ✱91·55 `⊢ . R_✱ = ṡ'Potid'R`. The two inclusions apart: ✱91·513, and P ⪽ R_✱ for each P of Potid'R, by induction.
    PM has it from ✱91·23·54 and ✱53·17. R has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_55_without_given`). -/
theorem q91_55 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun lam => R✱ₖ =ₖ ṡʻlam) :=
  (qpotidIs hR).eqR qmapRSum (qsymEqRI (qgivenAncestral _) (qgivenRSum _) fun _ _ =>
    qiffI (qrSubTake (qput (qancPotidSum R)) (QL.t2_08 _))
      (qexOut (qiffMp (q41_11 _ _ _)) fun _ =>
        qrSubTake (qtsIdSubAnc (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qiffMp (qmemReferents _ _ _))))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))

/-! ## ✱91·56 to ✱91·62: R_po is transitive -/
/-- ✱91·56 `⊢ . R_po² ⪽ R_po`. "Thus R_po is always transitive" (p. 587). PM's Dem. -/
theorem q91_56 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ❘ₖ R₍ₚₒ₎ₖ ⪽ₖ R₍ₚₒ₎ₖ) :=
  q10_11 fun _ => q10_11 fun _ => qprodOut (QL.t2_08 _) fun _ =>
    have a := qrSubTake (qput (qrpoAnc R)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
    qprodOut (qrSubTake (qput (q91_512 R)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) fun _ =>
      qrSubTake (qput (q91_514 R)) (qprodIn (qancTrans (qweak a) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- ✱91·561 `⊢ : S ⪽ R_po . T ⪽ R_po . ⊃ . S | T ⪽ R_po` [✱34·34 . ✱91·56] PM's S and T are `T` and `U`. The hint. -/
theorem q91_561 [Reducibility S] (R T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (T ⪽ₖ R₍ₚₒ₎ₖ) (U ⪽ₖ R₍ₚₒ₎ₖ)) (T ❘ₖ U ⪽ₖ R₍ₚₒ₎ₖ)) :=
  qrSubTrans (qprodMono (QL.t3_26 _ _) (QL.t3_27 _ _)) (qput (q91_56 R))
/-- ✱91·562 `⊢ : S ⪽ R_po . ⊃ . S | R ⪽ R_po . R | S ⪽ R_po` [✱91·561·502] The hint. -/
theorem q91_562 [Reducibility S] (R T : Sym V (.rel k k)) :
    QThm S (imp (T ⪽ₖ R₍ₚₒ₎ₖ) (QF.and (T ❘ₖ R ⪽ₖ R₍ₚₒ₎ₖ) (R ❘ₖ T ⪽ₖ R₍ₚₒ₎ₖ))) :=
  qcomp (qsyl (qcomp (QL.t2_08 _) (qput (q91_502 R))) (q91_561 R T R))
    (qsyl (qcomp (qput (q91_502 R)) (QL.t2_08 _)) (q91_561 R R T))
/-- ✱91·57 `⊢ . R_po = R ⊍ R_po | R = R ⊍ R | R_po` [✱90·32 . ✱91·52] The hint, with ✱91·51. -/
theorem q91_57 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (R₍ₚₒ₎ₖ =ₖ R ⊍ₖ R₍ₚₒ₎ₖ ❘ₖ R) (R ⊍ₖ R₍ₚₒ₎ₖ ❘ₖ R =ₖ R ⊍ₖ R ❘ₖ R₍ₚₒ₎ₖ)) :=
  have e := qrpoFirst (S := S) R
  qandI (qsymEqTrans e (qsymEqTrans (QThm.mp (q90_32 R) (QL.t3_26 _ _))
      ((qmapRUnionR R).put (qprodPutL (qsymEqSymm e) R))))
    ((qmapRUnionR R).put (q91_51 R))
/-- ✱91·571 `⊢ . R_po | R = R | R_po` [✱91·52] It is ✱91·51. -/
theorem q91_571 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ❘ₖ R =ₖ R ❘ₖ R₍ₚₒ₎ₖ) :=
  q91_51 R
/-- ✱91·572 `⊢ . R_po ∸ (R_po | R) ⪽ R` [✱91·57 . ✱22·9·43] The hint, at each couple. -/
theorem q91_572 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ∩̇ₖ ∸ₖ(R₍ₚₒ₎ₖ ❘ₖ R) ⪽ₖ R) :=
  have e := QThm.mp (q91_57 (S := S) R) (QL.t3_26 _ _)
  q10_11 fun _ => q10_11 fun _ =>
    qrJoinOut (qrEqTake (qput e) (qrMeetL (QL.t2_08 _))) (QL.t3_27 _ _)
      (qclash (QL.t3_27 _ _) (qweak (qrLessNot (QL.t2_08 _))))
/-- ✱91·573 `⊢ . R_po ∸ (R | R_po) ⪽ R` [✱91·571·572] As ✱91·572, from the two equalities of ✱91·57. -/
theorem q91_573 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ∩̇ₖ ∸ₖ(R ❘ₖ R₍ₚₒ₎ₖ) ⪽ₖ R) :=
  have a := q91_57 (S := S) R
  have e := qsymEqTrans (QThm.mp a (QL.t3_26 _ _)) (QThm.mp a (QL.t3_27 _ _))
  q10_11 fun _ => q10_11 fun _ =>
    qrJoinOut (qrEqTake (qput e) (qrMeetL (QL.t2_08 _))) (QL.t3_27 _ _)
      (qclash (QL.t3_27 _ _) (qweak (qrLessNot (QL.t2_08 _))))
/-- ✱91·574 `⊢ . R_✱ | R_po = R_po | R_✱ = R_po = R | R_✱ = R_✱ | R`. PM's Dem. -/
theorem q91_574 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (QF.and (QF.and (R✱ₖ ❘ₖ R₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ❘ₖ R✱ₖ) (R₍ₚₒ₎ₖ ❘ₖ R✱ₖ =ₖ R₍ₚₒ₎ₖ))
      (R₍ₚₒ₎ₖ =ₖ R ❘ₖ R✱ₖ)) (R ❘ₖ R✱ₖ =ₖ R✱ₖ ❘ₖ R)) :=
  have l := qrpoLast (S := S) R
  have f := qrpoFirst (S := S) R
  have a := qsymEqTrans (qprodPutR R✱ₖ l) (qsymEqTrans (qsymEqSymm (qsym34_21 _ _ _))
    (qsymEqTrans (qprodPutL (q90_17 R) R) (qsymEqSymm l)))
  have b := qsymEqTrans (qprodPutL f R✱ₖ) (qsymEqTrans (qsym34_21 _ _ _)
    (qsymEqTrans (qprodPutR R (q90_17 R)) (qsymEqSymm f)))
  qandI (qandI (qandI (qsymEqTrans a (qsymEqSymm b)) b) f) (qsymEqTrans (qsymEqSymm f) l)
/-- ✱91·575 `⊢ . R_po² = R | R_po = R_po | R = R² | R_✱ = R_✱ | R² = R | R_✱ | R`. PM's Dem. -/
theorem q91_575 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (QF.and (QF.and (QF.and (R₍ₚₒ₎ₖ ❘ₖ R₍ₚₒ₎ₖ =ₖ R ❘ₖ R₍ₚₒ₎ₖ) (R ❘ₖ R₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ❘ₖ R))
      (R₍ₚₒ₎ₖ ❘ₖ R =ₖ (R ❘ₖ R) ❘ₖ R✱ₖ)) ((R ❘ₖ R) ❘ₖ R✱ₖ =ₖ R✱ₖ ❘ₖ (R ❘ₖ R))) (R✱ₖ ❘ₖ (R ❘ₖ R) =ₖ R ❘ₖ R✱ₖ ❘ₖ
      R)) :=
  have h := QThm.mp (QThm.mp (q91_574 (S := S) R) (QL.t3_26 _ _)) (QL.t3_26 _ _)
  have a := qsymEqTrans (QThm.mp h (QL.t3_26 _ _)) (QThm.mp h (QL.t3_27 _ _))
  have f := qrpoFirst (S := S) R
  have b := qsymEqTrans (qprodPutL f R₍ₚₒ₎ₖ) (qsymEqTrans (qsym34_21 _ _ _) (qprodPutR R a))
  have c := q91_571 (S := S) R
  have d := qsymEqTrans c (qsymEqTrans (qprodPutR R f) (qsymEqSymm (qsym34_21 _ _ _)))
  have e := qsymEqTrans (qprodPutL (qrpoLast (S := S) R) R) (qsym34_21 _ _ _)
  qandI (qandI (qandI (qandI b (qsymEqSymm c)) d) (qsymEqTrans (qsymEqSymm d) e))
    (qsymEqTrans (qsymEqSymm e) (qprodPutL f R))
/-- ✱91·58 `⊢ : P ∈ Potid'R . ⊃ . P ⪽ R_✱` [✱91·55 . ✱41·13] By induction on P, and not from ✱91·55. So nothing is
    asked of R, although ✱91·55 has a premise on it. -/
theorem q91_58 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPotid R fun lam => P ∈ₖ lam) (P ⪽ₖ R✱ₖ)) :=
  qtsIdSubAnc (qpotidOut (QL.t2_08 _))
/-- ✱91·581 `⊢ : P ∈ Pot'R . ⊃ . P ⪽ R_po` [✱41·13 . (✱91·05)] The hint. -/
theorem q91_581 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => P ∈ₖ lam) (P ⪽ₖ R₍ₚₒ₎ₖ)) :=
  qrSubOf fun _ _ => qrpoIn (QL.t3_26 _ _) (QL.t3_27 _ _)
/-- ✱91·59 `⊢ : R ⪽ S . ⊃ . R_po ⪽ S_po`. PM's Dem. -/
theorem q91_59 [Reducibility S] (R T : Sym V (.rel k k)) : QThm S (imp (R ⪽ₖ T) (R₍ₚₒ₎ₖ ⪽ₖ T₍ₚₒ₎ₖ)) :=
  qrSubTrans (qput (q91_512 R)) (qrSubTrans (qprodMono (q90_18 R T) (QL.t2_08 _)) (qput (q91_514 T)))
/-- ✱91·6 `⊢ : Q ∈ Pot'R . ⊃ . Pot'Q ⊂ Pot'R . Q_po ⪽ R_po`. PM's Dem. -/
theorem q91_6 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => Q ∈ₖ lam) (QF.and (symPot Q fun α => symPot R fun β => α ⊂ₖ β)
      (Q₍ₚₒ₎ₖ ⪽ₖ R₍ₚₒ₎ₖ))) :=
  have h := QL.t2_08 (S := S) (symPot R fun lam => Q ∈ₖ lam)
  have g := qsyl (qpotOut h) (qholdsLeft _ _ _)
  have r := qsyl h (qpotGiven R _)
  have a : QThm S (imp (symPot R fun lam => Q ∈ₖ lam) (symPotCls Q ⊂ₖ symPotCls R)) :=
    q10_11_21 fun _ => qded (qmpIff
      (qtsInd (φ := fun T => symPot R fun lam => T ∈ₖ lam) (qextMemDesc _)
        (qsyl (QL.t3_27 _ _) (qiffMp (qmemReferents Q₍ₜₛ₎ₖ _ Q)))
        (fun _ => qsyl (qcomp (QL.t3_27 _ _) (qweak (qweak h))) (q91_343 R _ Q)) (qweak h))
      (qpotUnder (qweak r) (qextMemCls _)))
  qcomp (qmprIff a ((qrelReferents Q₍ₜₛ₎ₖ).at2Under (qrelReferents R₍ₜₛ₎ₖ) g r
      (G := symSub) qextSubL qextSubR))
    (qrSubOf fun _ _ => qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qrpoAt Q _ _))) fun _ =>
      qrpoIn (qmprIff (qsubTake (qweak (qweak a)) (qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qpotUnder (qweak (qweak g)) (qextMemCls _)))) (qpotUnder (qweak (qweak r)) (qextMemCls _)))
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
/-- ✱91·601 `⊢ . (R_po)_po = R_po`. PM's Dem. -/
theorem q91_601 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ) :=
  have b := qsym23_42 (S := S) R₍ₚₒ₎ₖ
  qsymEqRI (qgivenRpo _) (qgivenRpo _) fun _ _ =>
    qiffI (qexOut (qiffMp (qrpoAt R₍ₚₒ₎ₖ _ _)) fun _ =>
        qrSubTake (qtsInd (φ := fun T => T ⪽ₖ R₍ₚₒ₎ₖ) (qextRSubL _)
          (qpotOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          (fun _ => qsyl (qcomp (QL.t3_27 _ _) (qput b)) (q91_561 R _ _)) (qput b))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qrSubTake (qput (q91_502 _)) (QL.t2_08 _))
/-- ✱91·602 `⊢ . (R_po)_✱ = R_✱`. From R ⪽ R_po ⪽ R_✱, by ✱90·18 and ✱90·4. PM goes by ✱91·54·504·601, of which the
    first two have a premise on R. -/
theorem q91_602 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ✱ₖ =ₖ R✱ₖ) :=
  have a := QThm.mp (qrpoAnc (S := S) R) (q90_18 _ _)
  have b := QThm.mp (q91_502 (S := S) R) (q90_18 _ _)
  qsymEqRI (qgivenAncestral _) (qgivenAncestral _) fun _ _ =>
    qiffI (qrEqTake (qput (q90_4 R)) (qrSubTake (qput a) (QL.t2_08 _)))
      (qrSubTake (qput b) (QL.t2_08 _))
/-- ✱91·603 `⊢ . (R_✱)_po = R_✱`. PM's Dem. -/
theorem q91_603 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ₍ₚₒ₎ₖ =ₖ R✱ₖ) :=
  qsymEqTrans (qrpoLast R✱ₖ) (qsymEqTrans (qprodPutL (q90_4 R) R✱ₖ) (q90_17 R))
/-- ✱91·62 `⊢ :. xR_poy . ≡ : R̆''μ ⊂ μ . R⃖'x ⊂ μ . ⊃_μ . y ∈ μ` [✱91·52 . ✱90·36] "This formula should be compared
    with ✱90·11" (p. 598). The hint. x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star91_62_without_given`). -/
theorem q91_62 [Reducibility S] (R : Sym V (.rel k k)) (y : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (symHolds x R₍ₚₒ₎ₖ y) (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x)
      fun α => α ⊂ₖ μ)) (y ∈ₖ μ))) :=
  qiffTrans (QThm.mp (qrpoFirst R) (qextHoldsAny x y _ _)) (q90_36 R y hx)

/-! ## ✱91·7 to ✱91·75 -/
/-- ✱91·7 `⊢ . R_po''ᗡ'R = D'R . R̆_po''D'R = ᗡ'R` [✱91·504 . ✱37·25] The hint. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star91_7_without_given`). -/
theorem q91_7 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => R₍ₚₒ₎ₖ ʻʻₖ β =ₖ α)
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α =ₖ β)) :=
  have h := QThm.mp (q91_504 hR) (QL.t3_26 _ _)
  have d := (qrelDom.is (qgivenRpo R)).out (qrelDom.is hR) .id .id (QThm.mp h (QL.t3_26 _ _))
  have c := (qrelCdom.is (qgivenRpo R)).out (qrelCdom.is hR) .id .id (QThm.mp h (QL.t3_27 _ _))
  qandI ((qrelCdom.is hR).eq (qrelDom.is hR) (qmapImg R₍ₚₒ₎ₖ) .id
      (qsymEqTrans ((qmapImg _).put (qsymEqSymm c)) (qsymEqTrans (qsym37_25 _) d)))
    ((qrelDom.is hR).eq (qrelCdom.is hR) (qmapImg R₍ₚₒ₎ₖ̆ₖ) .id
      (qsymEqTrans ((qmapImg _).put (qsymEqSymm d)) (qsymEqTrans (qsym37_25c _) c)))
/-- ✱91·71 `⊢ : R''μ ⊂ μ . ≡ . R_po''μ ⊂ μ . ≡ . R_✱''μ ⊂ μ`. From R ⪽ R_po ⪽ R_✱, and R_✱''μ ⊂ μ from R''μ ⊂ μ by the
    lines of ✱90·11. PM goes by ✱90·22·132 and ✱91·602. -/
theorem q91_71 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls k)) :
    QThm S (QF.and (iff (R ʻʻₖ μ ⊂ₖ μ) (R₍ₚₒ₎ₖ ʻʻₖ μ ⊂ₖ μ)) (iff (R₍ₚₒ₎ₖ ʻʻₖ μ ⊂ₖ μ) (R✱ₖ ʻʻₖ μ ⊂ₖ μ))) :=
  have a : QThm S (imp (R ʻʻₖ μ ⊂ₖ μ) (R✱ₖ ʻʻₖ μ ⊂ₖ μ)) :=
    qbackMake fun _ _ => qancTakeBack (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (QL.t3_26 _ _)
      (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
  have b : QThm S (imp (R✱ₖ ʻʻₖ μ ⊂ₖ μ) (R₍ₚₒ₎ₖ ʻʻₖ μ ⊂ₖ μ)) :=
    qbackMake fun _ _ => qbackTake (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qrSubTake (qput (qrpoAnc R)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
  have c : QThm S (imp (R₍ₚₒ₎ₖ ʻʻₖ μ ⊂ₖ μ) (R ʻʻₖ μ ⊂ₖ μ)) :=
    qbackMake fun _ _ => qbackTake (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qrSubTake (qput (q91_502 R)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
  qandI (qiffI (qsyl a b) c) (qiffI (qsyl c a) b)
/-- ✱91·711 `⊢ : R''μ ⊂ μ . ⊃ . R_po''μ = R''μ`. It "is used in the theory of minimum points in a series (✱205·68)"
    (p. 599). PM's Dem. -/
theorem q91_711 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls k)) :
    QThm S (imp (R ʻʻₖ μ ⊂ₖ μ) (R₍ₚₒ₎ₖ ʻʻₖ μ =ₖ R ʻʻₖ μ)) :=
  have h := q91_71 (S := S) R μ
  have a := qiffMp (qiffTrans (QThm.mp h (QL.t3_26 _ _)) (QThm.mp h (QL.t3_27 _ _)))
  have e := qsymEqTrans ((qmapImgRel μ).put (qrpoFirst (S := S) R)) (qsym37_33 _ _ _)
  qsymEqH (qsymGivenImg _ _) (qsymGivenImg _ _) fun _ => qiffIn
    (qsubTake (qweak (qsyl a (qsym37_2 R _ _))) (qeqTake (qput e) (QL.t3_27 _ _)))
    (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (qsym37_1 _ _ _))) fun _ =>
      qsyl (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qrSubTake (qput (q91_502 R)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (qimgHas _ _ _ _))
/-- ✱91·72 `⊢ . R''(α ∪ R_po''α) = R_po''α`. PM's Dem. -/
theorem q91_72 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (R ʻʻₖ (α ∪ₖ R₍ₚₒ₎ₖ ʻʻₖ α) =ₖ R₍ₚₒ₎ₖ ʻʻₖ α) :=
  have h := q91_57 (S := S) R
  have e := qsymEqTrans (QThm.mp h (QL.t3_26 _ _)) (QThm.mp h (QL.t3_27 _ _))
  qsymEqTrans (qsym37_22 _ _ _) (qsymEqTrans ((qmapUnionR _).put (qsymEqSymm (qsym37_33 _ _ _)))
    (qsymEqTrans (qsymEqSymm (qimgSum _ _ _)) ((qmapImgRel α).put (qsymEqSymm e))))
/-- ✱91·721 `⊢ . R̆''(α ∪ R̆_po''α) = R̆_po''α` [✱91·72 R̆/R . ✱91·53] The hint. -/
theorem q91_721 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (R̆ₖ ʻʻₖ (α ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α) =ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α) :=
  have e := (qmapImgRel α).put (q91_53 (S := S) R)
  qsymEqTrans ((qmapImg R̆ₖ).put ((qmapUnionR α).put e)) (qsymEqTrans (q91_72 R̆ₖ α) (qsymEqSymm e))
/-- If P ∈ Potid'R under H, then P | (I ↾ C'R) = P under H, with the field written as a class. -/
theorem qpotidRightId [Reducibility S] {H : QF V} {R P : Sym V (.rel k k)}
    (h : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam))) :
    QThm S (imp H (P ❘ₖ (𝐈ₖ ↾ₖ symFldCls R) =ₖ P)) :=
  have g := qsyl (qpotidOut h) (qholdsLeft _ _ _)
  have c := qmpIff (qsyl h (q91_27 R P))
    (qrelField.at2Under qrelField g (qsyl h (qpotidGiven R _)) (G := symSub) qextSubL qextSubR)
  qsyl (qcdomPut g (qextSubL _) (qsubTrans (qput (QThm.mp (qsym33_161 P) (QL.t3_27 _ _))) c)) (q50_62 P _)
/-- ✱91·73 `⊢ :. P, Q ∈ Potid'R . P ≠ Q . ⊃ : (∃T) : T ∈ Pot'R : Q = P | T . ∨ . P = Q | T`. PM's Dem., with ✱91·212
    for ✱91·23 in line (4). In line (2) the reference ✱91·504 (p. 599) should be ✱91·27. -/
theorem q91_73 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)) (P ≠ₖ Q))
      (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (.or (Q =ₖ P ❘ₖ T) (P =ₖ Q ❘ₖ T)))) :=
  qexOut (qsyl (QL.t3_26 _ _) (q91_45 R P Q)) fun τ =>
    let T := Arg.app (.rel k k) τ
    let I := 𝐈ₖ ↾ₖ symFldCls R
    have t := qsyl (QL.t3_27 _ _) (QL.t3_26 (symPotid R fun lam => T ∈ₖ lam) _)
    have g := qsyl t (qpotidGiven R _)
    have e := qsyl (qmprIff (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _)))
      (qrelDom.atUnder g (qextSubL (symFldCls R)))) (q50_63 R _)
    have d := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
    have a := qsyl (qpotidOut t) (qiffMp (q91_212 R T (qgivenLimCdom _ _)))
    have b := qorOut a
      (have p := qpotidRightId (R := R) (P := P) (qweak (qweak (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
       have q := qpotidRightId (R := R) (P := Q) (qweak (qweak (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
       have u := qeqTransUnder (qsyl (QL.t3_27 _ _) (Double.symRProd.2.2 P T I)) p
       have v := qeqTransUnder (qsyl (QL.t3_27 _ _) (Double.symRProd.2.2 Q T I)) q
       qclash (qorOut (qweak d)
         (qsyl (qeqTransUnder (QL.t3_27 _ _) (qweak u)) (qiffMp (qsym13_16 Q P)))
         (qeqTransUnder (QL.t3_27 _ _) (qweak v))) (qweak (qweak (QL.t3_27 _ _))))
      (qpotIn (qextGet (G := fun X => symHolds T R₍ₜₛ₎ₖ X) (qextHoldsR _ _) (qweak e) (QL.t3_27 _ _)))
    qsyl (qcomp b d) (q10_24 (fun σ =>
      let U := Arg.app (.rel k k) σ
      QF.and (symPot R fun lam => U ∈ₖ lam) (.or (Q =ₖ P ❘ₖ U) (P =ₖ Q ❘ₖ U))) τ)
/-- ✱91·731 `⊢ :. P, Q ∈ Potid'R . P ≠ Q . ⊃ : (∃T) : T ∈ Pot'R : Q = T | P . ∨ . P = T | Q` [✱91·73·34] The hint. -/
theorem q91_731 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)) (P ≠ₖ Q))
      (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (.or (Q =ₖ T ❘ₖ P) (P =ₖ T ❘ₖ Q)))) :=
  qexOut (q91_73 R P Q) fun τ =>
    let T := Arg.app (.rel k k) τ
    have t := qsyl (QL.t3_27 _ _) (QL.t3_26 (symPot R fun lam => T ∈ₖ lam) _)
    have a := qsyl (qcomp (qweak (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (qpotToId t)) (q91_34 R P T)
    have b := qsyl (qcomp (qweak (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qpotToId t)) (q91_34 R Q T)
    have d := qmpIff (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qorUnder
      (qsyl a (Kind.ext_eqR (Arg.isKind _) Q _ _)) (qsyl b (Kind.ext_eqR (Arg.isKind _) P _ _)))
    qsyl (qcomp t d) (q10_24 (fun σ =>
      let U := Arg.app (.rel k k) σ
      QF.and (symPot R fun lam => U ∈ₖ lam) (.or (Q =ₖ U ❘ₖ P) (P =ₖ U ❘ₖ Q))) τ)
/-- From T ∈ Pot'R under H, T belongs under H to the image of the class of Potid'R by left multiplication by R. -/
theorem qpotLeftImage [Reducibility S] {H : QF V} {R T : Sym V (.rel k k)}
    (t : QThm S (imp H (symPot R fun lam => T ∈ₖ lam))) :
    QThm S (imp H (T ∈ₖ symProdL R ʻʻₖ symPotidCls R)) :=
  have g := qsyl t (qpotGiven R _)
  have c := qmprIff (qput (QThm.mp (qsym33_161 R) (QL.t3_27 _ _)))
    (qrelCdom.at2Under qrelField g g (G := symSub) qextSubL qextSubR)
  have e := qmpIff (qsyl c (q91_262 R R))
    (qpotUnder g (G := fun α => symPotid R fun β => α =ₖ symProdL R ʻʻₖ β)
      (Kind.ext_desc (F := fun β α => α =ₖ symProdL R ʻʻₖ β)
        (symFnVia R₍ₜₛ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun _ => Kind.ext_eqL (Arg.isKind _) _))
  qeqTake (qmpIff e (qpotidUnder g ((qmapImg (symProdL R)).ext (Kind.ext_eqR (Arg.isKind _) _))))
    (qmpIff t (qpotUnder g (qextMemCls T)))
/-- ✱91·732 `⊢ :. P, Q ∈ Potid'R . P ≠ Q . ⊃ : (∃S) : S ∈ Potid'R : Q = S | R | P . ∨ . P = S | R | Q`. PM's Dem.,
    with R | S for the S | R of ✱91·24 and ✱91·3 to turn it. -/
theorem q91_732 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)) (P ≠ₖ Q))
      (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ T ❘ₖ R ❘ₖ P) (P =ₖ T ❘ₖ R ❘ₖ Q)))) :=
  qexOut (q91_731 R P Q) fun τ =>
    let T := Arg.app (.rel k k) τ
    have t := qsyl (QL.t3_27 _ _) (QL.t3_26 (symPot R fun lam => T ∈ₖ lam) _)
    qexOut (qsyl (qpotLeftImage t) (qiffMp (qsym37_1 _ _ _))) fun σ =>
      let U := Arg.app (.rel k k) σ
      have u := qmprIff (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qpotidUnder (qweak (qsyl t (qpotGiven R _))) (qextMemCls U))
      have e := qeqTransUnder (qsyl (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) ((qrelProdL R).half T U))
        (qsyl u (q91_3 R U))
      have d := qmpIff (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qorUnder
        (qsyl (qsyl e (Double.symRProd.2.1 _ _ P)) (Kind.ext_eqR (Arg.isKind _) Q _ _))
        (qsyl (qsyl e (Double.symRProd.2.1 _ _ Q)) (Kind.ext_eqR (Arg.isKind _) P _ _)))
      qsyl (qcomp u d) (q10_24 (fun ρ =>
        let W := Arg.app (.rel k k) ρ
        QF.and (symPotid R fun lam => W ∈ₖ lam) (.or (Q =ₖ W ❘ₖ R ❘ₖ P) (P =ₖ W ❘ₖ R ❘ₖ Q))) σ)
/-- ✱91·74 `⊢ . R̆''R⃖_✱'x = R⃖_po'x . R''R⃗_✱'x = R⃗_po'x` [✱91·52 . ✱37·302] The hint. x has the premise that some
    φ! gives it, which PM does not print (`not_qthm_star91_74_without_given`). -/
theorem q91_74 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => R̆ₖ ʻʻₖ α =ₖ β)
      (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun β => R ʻʻₖ α =ₖ β)) :=
  have a : QThm S (symRelCls R₍ₚₒ₎ₖ x =ₖ symRelCls (R✱ₖ ❘ₖ R) x) :=
    qsymEqI ((qkfunRelata _).1 x) ((qkfunRelata _).1 x) fun _ => qiffTrans (qmemRelata _ _ _)
      (qiffTrans (QThm.mp (qrpoLast R) (qextHoldsAny _ _ _ _)) (qiffSymm (qmemRelata _ _ _)))
  have b : QThm S (symRefCls R₍ₚₒ₎ₖ x =ₖ symRefCls (R ❘ₖ R✱ₖ) x) :=
    qsymEqI ((qkfunReferents _).1 x) ((qkfunReferents _).1 x) fun _ => qiffTrans (qmemReferents _ _ _)
      (qiffTrans (QThm.mp (qrpoFirst R) (qextHoldsAny _ _ _ _)) (qiffSymm (qmemReferents _ _ _)))
  qandI (((qrelRelata _).is hx).eq ((qrelRelata _).is hx) (qmapImg R̆ₖ) .id
      (qsymEqSymm (qsymEqTrans a (qsym37_301 _ _ _))))
    (((qrelReferents _).is hx).eq ((qrelReferents _).is hx) (qmapImg R) .id
      (qsymEqSymm (qsymEqTrans b (qreferentsProd _ _ _))))
/-- ✱91·75 `⊢ . R_✱ ⊍ R̆_✱ = R_✱ ⊍ R̆_po = R_po ⊍ R̆_✱ = R_po ⊍ I ↾ C'R ⊍ R̆_po`. PM's Dem., with I ↾ C'R ⪽ R_✱ for
    ✱23·56. R has the premise that some φ! gives it, which PM does not print (`not_qthm_star91_75_without_given`). -/
theorem q91_75 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (QF.and (R✱ₖ ⊍ₖ R✱ₖ̆ₖ =ₖ R✱ₖ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ) (R✱ₖ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ =ₖ R₍ₚₒ₎ₖ ⊍ₖ R✱ₖ̆ₖ))
      (symDesc (𝐂ₖ ʻₖ R) fun γ => R₍ₚₒ₎ₖ ⊍ₖ R✱ₖ̆ₖ =ₖ R₍ₚₒ₎ₖ ⊍ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ)) :=
  let I := 𝐈ₖ ↾ₖ symFldCls R
  have i : QThm S (R✱ₖ ⊍ₖ I =ₖ R✱ₖ) := qsymEqRI (qgivenRUnion _ _) (qgivenAncestral _) fun _ _ =>
    qiffI (qrJoinOut (QL.t2_08 _) (QL.t3_27 _ _) (qrSubTake (qput (qancId R)) (QL.t3_27 _ _)))
      (qrJoinL (QL.t2_08 _))
  have c := qancRpoConv (S := S) R
  have a := qsymEqTrans ((qmapRUnionR R✱ₖ).put c) (qsymEqTrans (qsymEqSymm (qsym23_7 _ _ _))
    ((qmapRUnionL _).put i))
  have b := qsymEqTrans ((qmapRUnionR R₍ₚₒ₎ₖ).put c) (qsymEqSymm (qsym23_7 _ _ _))
  have d := qsymEqTrans (qancRpo (S := S) R) (qsym23_57 _ _)
  qandI (qandI a (qsymEqTrans ((qmapRUnionL _).put d) (qsymEqSymm b)))
    ((qrelField.is hR).eqR ((qmapRUnionL _).comp ((qmapRUnionR _).comp (qmapLim 𝐈ₖ))) b)
/-- For relations between terms, and terms, ✱91·25, ✱91·42, ✱91·54 and ✱91·62 hold as printed: each premise on a letter
    is a theorem there. -/
theorem check_star91_terms [Reducibility S] {a b c : Ty} (R : Sym V (.rel (.ind a) (.ind a)))
    (P : Sym V (.rel (.ind b) (.ind a))) (Q : Sym V (.rel (.ind c) (.ind b))) (x y : Sym V (.ind a)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ P)) fun α => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun β => α =ₖ symProdL Q ʻʻₖ β) ∧
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ =>
      α =ₖ β ∪ₖ symProdL P ʻʻₖ γ) ∧
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R₍ₚₒ₎ₖ) ∧
    QThm S (iff (symHolds x R₍ₚₒ₎ₖ y) (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ)
      (symDesc (R⃖ₖ ʻₖ x) fun α => α ⊂ₖ μ)) (y ∈ₖ μ))) :=
  ⟨q91_25 R Q (Arg.given_rel P), q91_42 (Arg.given_rel R) (Arg.given_rel P), q91_54 (Arg.given_rel R),
    q91_62 R y (Arg.given_ind x)⟩
/-! ## The premises that PM does not print, 58 letters in 52 propositions

  Without them none is a theorem for every Lean function in the place of the letter.

  | the proposition itself is about Pot'R | R in ✱91·231, ·24, ·263, ·264, ·281, ·283, ·304, ·31, ·331, ·351, ·352,
                                            ·41, ·411, ·42, ·421 |
  | about Potid'R | R in ✱91·23, ·302, ·33, ·513, ·55 |
  | about C'R or ᗡ'R | R in ✱91·303, ·35, ·504, ·54, ·543, ·544, ·7, ·75 |
  | about another description with the letter for its argument | Q in ✱91·22, ·221, ·251, ·26, ·261; P in ·25, ·42,
                                                                ·421; x in ·74 |
  | one member asserts that φ! gives the letter, the other holds without | Q in ✱91·1, ·11, ·204, ·205, ·212, ·213;
                                                                           R in ·13, ·15, ·16, ·371, ·373; P in ·242;
                                                                           R and P in ·521 and ·522; x in ·62 |
  | φ is not extensional | φ in ✱91·17, ·171, ·371, ·373 |
  Where predicative functions give the letters, as in PM they give every class and every relation (✱20·151, ✱21·151),
  the propositions are PM's. -/
/-! ### What the counter-models of ✱91 use -/
section Turned
variable (R P : Sym V (.rel k k))
/-- Cnv'Cnv'(I ↾ C'R̆) ∈ Potid'R̆ -/
theorem qpotidTurned [Reducibility S] :
    QThm S (symPotid R̆ₖ fun lam => (𝐈ₖ ↾ₖ symFldCls R̆ₖ)̆ₖ̆ₖ ∈ₖ lam) :=
  have g := (qkfunLimIdent (S := S)).1 (symFldCls R̆ₖ)
  QThm.mp (qkfunConv.1 R) (qextPut (qextMemDesc _) (qput (qconvTwice g))
    (qpotidIn (qput (qkfunConv.1 R)) (qput (QThm.mp g
    (qancSelf (qfieldAll (qrelProdR R̆ₖ) _))))))
/-- and Cnv'Cnv'R̆ ∈ Pot'R̆, for any R. -/
theorem qpotTurned [Reducibility S] : QThm S (symPot R̆ₖ fun lam => R̆ₖ̆ₖ̆ₖ ∈ₖ lam) :=
  have g := (qkfunConv (S := S)).1 R
  QThm.mp g (qextPut (qextMemDesc _) (qput (qconvTwice g)) (qput (q91_351 g)))
/-- P̆ ∈ Pot'Cnv'Λ̇, if no φ! gives P, since P̆ then holds between nothing; -/
theorem qpotNone [Reducibility S] : QThm S (imp (.neg (symGiven P)) (symPot Λ̇ₖ̆ₖ fun lam => P̆ₖ ∈ₖ lam)) :=
  have g := (qkfunConv (S := S)).1 (Λ̇ₖ : Sym V (.rel k k))
  have none : ∀ {H : QF V} (Q : Sym V (.rel k k)),
    (∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) Q (Arg.app k θ))))) →
      ∀ θ φ, QThm S (imp H (.neg (symHolds (Arg.app k θ) Q̆ₖ (Arg.app k φ)))) := fun _ q θ φ =>
    qabsurd (qclash (qconvOut (QL.t3_27 _ _)) (qweak (q φ θ)))
  qextPut (qextMemDesc _) (qnoneREq (qkfunConv.1 P) g (none P fun _ _ => QThm.mp (qholdsGivenM _ P _) (QL.t2_16 _ _))
    (none Λ̇ₖ qnoneRNull)) (qput (q91_351 g))
/-- and so P̆ ∈ Potid'Cnv'Λ̇. -/
theorem qpotidNone [Reducibility S] : QThm S (imp (.neg (symGiven P)) (symPotid Λ̇ₖ̆ₖ fun lam => P̆ₖ ∈ₖ lam)) :=
  qpotLift (qpotNone P)
/-- Λ̇ ⊍ Λ̇ = Λ̇. -/
theorem qnullTwice [Reducibility S] : QThm S ((Λ̇ₖ ⊍ₖ Λ̇ₖ : Sym V (.rel k l)) =ₖ Λ̇ₖ) :=
  qsymEqRI (qgivenRUnion _ _) qgivenRNull fun _ _ => qiffI (qrJoinOut (QL.t2_08 _) (QL.t3_27 _ _) (QL.t3_27 _ _))
    (qrJoinL (QL.t2_08 _))
end Turned
/-- A function of a relation that is false of R ⊍ T as it is written, and true of the relation that a variable φ!
    determines, of a relative product and of I ↾ γ: it is not extensional. -/
def joinlessR (R : Sym V (.rel (.ind .ind) (.ind .ind))) (x y : V .ind) : QF V :=
  QF.casesOn (motive := fun _ => QF V) (R x y) (fun _ _ => imp (.atom "p" []) (.atom "p" []))
    (fun _ _ => imp (.atom "p" []) (.atom "p" []))
    (fun _ _ _ => imp (.atom "p" []) (.atom "p" [])) (fun _ => imp (.atom "p" []) (.atom "p" []))
    (fun _ _ => .neg (imp (.atom "p" []) (.atom "p" []))) (@fun _ _ => imp (.atom "p" []) (.atom "p" []))
/-- A function that is true of the relation that a variable φ! determines, and false of others as they are written. -/
def variableR (R : Sym V (.rel (.ind .ind) (.ind .ind))) (x y : V .ind) : QF V :=
  QF.casesOn (motive := fun _ => QF V) (R x y) (fun _ _ => .neg (imp (.atom "p" []) (.atom "p" [])))
    (fun _ _ => .neg (imp (.atom "p" []) (.atom "p" [])))
    (fun _ _ _ => imp (.atom "p" []) (.atom "p" [])) (fun _ => .neg (imp (.atom "p" []) (.atom "p" [])))
    (fun _ _ => .neg (imp (.atom "p" []) (.atom "p" []))) (@fun _ _ => .neg (imp (.atom "p" []) (.atom "p" [])))
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- the kind of the relations of individuals -/
local notation "re" => Arg.rel (Arg.ind Ty.ind) (Arg.ind Ty.ind)
/-- In no system is ∼(p ⊃ p) a theorem. -/
theorem not_qthm_notSame (S : Sys tagModel.den) : ¬ QThm S (.neg (imp (.atom "p" []) (.atom "p" []))) :=
  not_qthm_of_countermodel tagModel rfl
/-- ✱91·17 is not a theorem for every Lean function φ of a relation, in any system: at R = Λ̇ and P = Λ̇ ⊍ Λ̇, which
    is identical with it, the hypothesis is a theorem with `joinlessR` for φ, and φP is not. -/
theorem not_qthm_star91_17_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R P : Sym tagModel.den re) (φ : Sym tagModel.den re → QF tagModel.den),
      QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
        (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ))) (φ P)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have t := QL.t2_08 (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (.atom "p" [])
  not_qthm_notSame _ (QThm.mp (qandI (qandI (QThm.mp t (qpotLift (qextPut (qextMemDesc _) (qput qnullTwice)
    (qput (q91_351 qgivenRNull))))) (q10_11 fun _ => QThm.mp t (QL.t2_02 _ _))) (QThm.mp t (qiffMpr ((qrelField.is
      qgivenRNull).at (Kind.ext_const (imp (.atom "p" []) (.atom "p" [])))))))
        (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ⊍ₖ Λ̇ₖ) (joinlessR · () ()))))
/-- The same for ✱91·171, with φR for φ(I ↾ C'R). -/
theorem not_qthm_star91_171_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (R P : Sym tagModel.den re) (φ : Sym tagModel.den re → QF tagModel.den),
      QThm S (imp (QF.and (QF.and (symPot R fun lam => P ∈ₖ lam)
        (symAll fun T => imp (φ T) (φ (T ❘ₖ R)))) (φ R)) (φ P)) :=
      fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have t := QL.t2_08 (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (.atom "p" [])
  not_qthm_notSame _ (QThm.mp (qandI (qandI (QThm.mp t (qextPut (qextMemDesc _) (qput qnullTwice)
    (qput (q91_351 qgivenRNull)))) (q10_11 fun _ => QThm.mp t (QL.t2_02 _ _))) t)
      (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ⊍ₖ Λ̇ₖ) (joinlessR · () ()))))
/-- ✱91·371 is not a theorem for every Lean function φ of a relation, in any system: at R = Λ̇ and with `variableR`
    for φ, the left member is a theorem, since it is about the values of an apparent variable, and φ(I ↾ C'R) is not.
    -/
theorem not_qthm_star91_371_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (φ : Sym tagModel.den re → QF tagModel.den) (R : Sym tagModel.den re), QThm (⟨S.compr, true, S.style⟩ :
      Sys tagModel.den) (symGiven R) → QThm S (iff (symAll fun P => imp (symPotid R fun lam => P ∈ₖ lam) (φ P)) (QF.and
        (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ)) (symAll fun T => imp (QF.and (symPotid R fun lam => T ∈ₖ lam) (φ T))
          (φ (T ❘ₖ R))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have t := QL.t2_08 (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (.atom "p" [])
  not_qthm_notSame _ (QThm.mp (QThm.mp (q10_11 fun _ => QThm.mp t (QL.t2_02 _ _)) (qiffMp (qthm_withRed
    (h (variableR · () ()) Λ̇ₖ qgivenRNull)))) (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => QL.t2_08 _)))
/-- The same for ✱91·373, with φR for φ(I ↾ C'R). -/
theorem not_qthm_star91_373_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (φ : Sym tagModel.den re → QF tagModel.den) (R : Sym tagModel.den re), QThm (⟨S.compr, true, S.style⟩ :
      Sys tagModel.den) (symGiven R) → QThm S
        (iff (symAll fun P => imp (symPot R fun lam => P ∈ₖ lam) (φ P)) (QF.and (φ R)
        (symAll fun T => imp (QF.and (symPot R fun lam => T ∈ₖ lam) (φ T)) (φ (T ❘ₖ R))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have t := QL.t2_08 (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (.atom "p" [])
  not_qthm_notSame _ (QThm.mp (QThm.mp (q10_11 fun _ => QThm.mp t (QL.t2_02 _ _)) (qiffMp (qthm_withRed
    (h (variableR · () ()) Λ̇ₖ qgivenRNull)))) (QL.t3_26 _ _))
/-- ✱91·1 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: the
    left member asserts that some φ! gives Q, and the right one, if no φ! gives Q, holds. -/
theorem not_qthm_star91_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symHolds P R₍ₛₜ₎ₖ Q)
        (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ) (R ❘ₖ T ∈ₖ μ)) (Q ∈ₖ μ)) (P ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel))) (qholdsRight _ _ _)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qmemGiven _ _))))
/-- ✱91·11 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: the
    left member asserts that some φ! gives Q, and the right one, if no φ! gives Q, holds. -/
theorem not_qthm_star91_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symHolds P R₍ₜₛ₎ₖ Q)
        (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ) (T ❘ₖ R ∈ₖ μ)) (Q ∈ₖ μ)) (P ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel))) (qholdsRight _ _ _)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qmemGiven _ _))))
/-- ✱91·13 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    left member asserts that Pot'R exists, and so that some φ! gives R, and the right one, if no φ! gives R, holds. -/
theorem not_qthm_star91_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symPot R fun lam => P ∈ₖ lam)
        (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ) (T ❘ₖ R ∈ₖ μ)) (R ∈ₖ μ)) (P ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ taggedRel))) (qpotGiven _ _)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qmemGiven _ _))))
/-- ✱91·15 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    left member asserts that Potid'R exists, and so that some φ! gives R, and the right one, if no φ! gives R, holds,
    since C'R does not exist. -/
theorem not_qthm_star91_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symPotid R fun lam => P ∈ₖ lam)
        (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ) (T ❘ₖ R ∈ₖ μ))
        (symDesc (𝐂ₖ ʻₖ R) fun γ => 𝐈ₖ ↾ₖ γ ∈ₖ μ)) (P ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ taggedRel))) (qpotidGiven _ _)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qfieldGiven _ _))))
/-- ✱91·16 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at x =
    y = Λ the left member asserts that Pot'R exists, and so that some φ! gives R, and the right one, if no φ! gives R,
    holds with V̇ for P. -/
theorem not_qthm_star91_16_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den cl) (y : Sym tagModel.den cl) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symHolds x R₍ₚₒ₎ₖ y)
        (symEx fun P => QF.and (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ) (T ❘ₖ R ∈ₖ μ)) (R ∈ₖ μ))
        (P ∈ₖ μ)) (symHolds x P y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λₖ Λₖ taggedRel)))
    (qsyl (qiffMp (qrpoAt _ _ _)) (qexOut (QL.t2_08 _) fun _ => qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qpotGiven _ _))) (qexIn (G := fun P => QF.and
        (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ) (T ❘ₖ taggedRel ∈ₖ μ)) (taggedRel ∈ₖ μ))
          (P ∈ₖ μ)) (symHolds Λₖ P Λₖ)) (Kind.ext_and
          (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) (qextMem _)) (qextHoldsAny _ _))
          (qput qgivenRUniv) (qcomp (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qmemGiven _ _)))
          (qput (qsym25_104 qgivenNull qgivenNull)))))
/-- ✱91·204 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at R
    = Λ̇ and for P the product on the right side, which some φ! always gives, the right member holds, and the left one
    asserts that some φ! gives Q. -/
theorem not_qthm_star91_204_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symHolds P (R₍ₜₛ₎ₖ ❘ₖ symProdR R) Q) (symHolds P R₍ₜₛ₎ₖ (Q ❘ₖ R))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ (taggedRel ❘ₖ Λ̇ₖ) taggedRel))) (qholdsRight _ _ _)
    (qput (QThm.mp (qgivenRProd _ _) (qancSelf (qfieldAll (qrelProdR _) _)))))
/-- ✱91·205 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at R
    = Λ̇ and for P the product on the right side, which some φ! always gives, the right member holds, and the left one
    asserts that some φ! gives Q. -/
theorem not_qthm_star91_205_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symHolds P (R₍ₛₜ₎ₖ ❘ₖ symProdL R) Q) (symHolds P R₍ₛₜ₎ₖ (R ❘ₖ Q))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ❘ₖ taggedRel) taggedRel))) (qholdsRight _ _ _)
    (qput (QThm.mp (qgivenRProd _ _) (qancSelf (qfieldAll (qrelProdL _) _)))))
/-- ✱91·212 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at R
    = Λ̇ and for P the product on the right side, which some φ! always gives, the right member holds, and the left one
    asserts that some φ! gives Q. -/
theorem not_qthm_star91_212_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symHolds P R₍ₜₛ₎ₖ Q) (.or (P =ₖ Q) (symHolds P R₍ₜₛ₎ₖ (Q ❘ₖ R)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ (taggedRel ❘ₖ Λ̇ₖ) taggedRel))) (qholdsRight _ _ _)
    (qput (QThm.mp (QThm.mp (qgivenRProd _ _) (qancSelf (qfieldAll (qrelProdR _) _))) (qorIn _ _))))
/-- ✱91·213 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at R
    = Λ̇ and for P the product on the right side, which some φ! always gives, the right member holds, and the left one
    asserts that some φ! gives Q. -/
theorem not_qthm_star91_213_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symHolds P R₍ₛₜ₎ₖ Q) (.or (P =ₖ Q) (symHolds P R₍ₛₜ₎ₖ (R ❘ₖ Q)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ❘ₖ taggedRel) taggedRel))) (qholdsRight _ _ _)
    (qput (QThm.mp (QThm.mp (qgivenRProd _ _) (qancSelf (qfieldAll (qrelProdL _) _))) (qorIn _ _))))
/-- ✱91·22 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: the
    proposition itself is about a description with Q for its argument, and so asserts that some φ! gives Q. -/
theorem not_qthm_star91_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ιₖ ʻₖ Q) fun β => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ R)) fun
        γ => α =ₖ β ∪ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱91·221 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: the
    proposition itself is about a description with Q for its argument, and so asserts that some φ! gives Q. -/
theorem not_qthm_star91_221_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ιₖ ʻₖ Q) fun β => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (R ❘ₖ Q)) fun
        γ => α =ₖ β ∪ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱91·23 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Potid'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_23_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPotid R fun α => symDesc (symFnVia ιₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => symPot R fun
        γ => α =ₖ β ∪ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotidGiven _ _))
/-- ✱91·231 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_231_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym tagModel.den (.rel cl cl))) fun α => symDesc (ιₖ ʻₖ 𝐈ₖ) fun β => symPot
        R fun γ => α =ₖ β ∪ₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel))
    (qdescOut _ fun _ => (qdescOut _ fun _ => (qpotGiven _ _))))
/-- ✱91·24 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot R fun α => symPotid R fun β => α =ₖ symProdR R ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱91·242 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q
    = R = Λ̇ and T = Q | P the hypothesis holds, and the consequent is about a description with P for its argument,
    and so asserts that some φ! gives P. -/
theorem not_qthm_star91_242_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl))
      (P : Sym tagModel.den (.rel cl cl)),
      QThm S (imp (symHolds T R₍ₜₛ₎ₖ (Q ❘ₖ P)) (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun α => T ∈ₖ symProdL Q ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ (Λ̇ₖ ❘ₖ taggedRel) taggedRel))
    (qsyl (Kind.descE _) (qfnGiven _ _)) (qput (QThm.mp (qgivenRProd _ _) (qancSelf (qfieldAll (qrelProdR _) _)))))
/-- ✱91·25 is not a theorem for every Lean function P of the type of a relation between classes, in any system: the
    proposition itself is about a description with P for its argument, and so asserts that some φ! gives P. -/
theorem not_qthm_star91_25_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ P)) fun α => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun β => α =ₖ
        symProdL Q ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel))
    (qdescOut _ fun _ => (qsyl (Kind.descE _) (qfnGiven _ _))))
/-- ✱91·251 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: the
    proposition itself is about a description with Q for its argument, and so asserts that some φ! gives Q. -/
theorem not_qthm_star91_251_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ P)) fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ
        symProdR P ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel))
    (qdescOut _ fun _ => (qsyl (Kind.descE _) (qfnGiven _ _))))
/-- ✱91·26 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: the
    proposition itself is about a description with Q for its argument, and so asserts that some φ! gives Q. -/
theorem not_qthm_star91_26_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym tagModel.den (.rel cl cl))) fun β => α =ₖ
        symProdL Q ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱91·261 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: the
    proposition itself is about a description with Q for its argument, and so asserts that some φ! gives Q. -/
theorem not_qthm_star91_261_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym tagModel.den (.rel cl cl))) fun β => α =ₖ
        symProdR Q ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱91·263 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_263_without_given (S : Sys tagModel.den) :
    ¬ ∀ (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ R)) fun α => symPot R fun β => α =ₖ symProdL Q ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qdescOut _ fun _ => (qpotGiven _ _)))
/-- ✱91·264 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_264_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot R fun α => symDesc (ιₖ ʻₖ R) fun β => symPot R fun γ => α =ₖ β ∪ₖ symProdL R ʻʻₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱91·281 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_281_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symPot R fun α => symPotid R fun β => α ⊂ₖ β)
        (symPotid R fun α => symPotid R fun β => symProdR R ʻʻₖ α ⊂ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_26 _ _) (qpotGiven _ _)))
/-- ✱91·283 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_283_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot R fun α => symPot R fun β => symProdR R ʻʻₖ α ⊂ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱91·302 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Potid'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_302_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPotid R fun α => symPotid R fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotidGiven _ _))
/-- ✱91·303 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_303_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun α => symDesc
        (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (qviaExistsArg _) (qfnGiven _ _)))
/-- ✱91·304 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_304_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot R fun α => symPot R fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱91·31 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot R fun α => symPotid R fun β => α =ₖ symProdL R ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱91·33 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Potid'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_33_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPotid R fun α => symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => α =ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotidGiven _ _))
/-- ✱91·331 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_331_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot R fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ R) fun β => α =ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱91·35 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_35_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => symPotid R fun α => 𝐈ₖ ↾ₖ γ ∈ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱91·351 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_351_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot R fun lam => R ∈ₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱91·352 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_352_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPot R fun lam => R ❘ₖ R ∈ₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotGiven _ _))
/-- ✱91·371 is not a theorem for every Lean function R of the type of a relation between classes, in any system: with
    a φ that is always true, if no φ! gives R, the left member holds, since Potid'R does not exist, and the right one
    asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_371_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (φ : Sym tagModel.den (.rel cl cl) → QF tagModel.den) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symAll fun P => imp (symPotid R fun lam => P ∈ₖ lam) (φ P))
        (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ))
        (symAll fun T => imp (QF.and (symPotid R fun lam => T ∈ₖ lam) (φ T)) (φ (T ❘ₖ R))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp
    (qiffMp (qthm_withRed (h (fun _ => imp (.atom "p" []) (.atom "p" [])) taggedRel)))
      (qsyl (QL.t3_26 _ _) (qfieldGiven _ _)) (q10_11_21 fun _ => qnotGiven (qpotidGiven _ _)))
/-- ✱91·373 is not a theorem for every Lean function R of the type of a relation between classes, in any system: with
    “some φ! gives X” for φX, if no φ! gives R, the left member holds, since Pot'R does not exist, and the right one
    asserts that some φ! gives R. -/
theorem not_qthm_star91_373_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (φ : Sym tagModel.den (.rel cl cl) → QF tagModel.den) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symAll fun P => imp (symPot R fun lam => P ∈ₖ lam) (φ P))
        (QF.and (φ R) (symAll fun T => imp (QF.and (symPot R fun lam => T ∈ₖ lam) (φ T)) (φ (T ❘ₖ R))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (qthm_withRed (h symGiven taggedRel))) (QL.t3_26 _ _)
    (q10_11_21 fun _ => qnotGiven (qpotGiven _ _)))
/-- ✱91·41 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_41_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (P ❘ₖ R)) fun α => symPot R fun β => α =ₖ symProdL P ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qdescOut _ fun _ => (qpotGiven _ _)))
/-- ✱91·411 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_411_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (R ❘ₖ P)) fun α => symPot R fun β => α =ₖ symProdR P ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qdescOut _ fun _ => (qpotGiven _ _)))
/-- ✱91·42 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_42_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ => α =ₖ β ∪ₖ
        symProdL P ʻʻₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λ̇ₖ))
    (qdescOut _ fun _ => (qdescOut _ fun _ => (qpotGiven _ _))))
/-- ✱91·42 is not a theorem for every Lean function P of the type of a relation between classes, in any system: the
    proposition itself is about a description with P for its argument, and so asserts that some φ! gives P. -/
theorem not_qthm_star91_42_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ => α =ₖ β ∪ₖ
        symProdL P ʻʻₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱91·421 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_421_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ => α =ₖ β ∪ₖ
        symProdR P ʻʻₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λ̇ₖ))
    (qdescOut _ fun _ => (qdescOut _ fun _ => (qpotGiven _ _))))
/-- ✱91·421 is not a theorem for every Lean function P of the type of a relation between classes, in any system: the
    proposition itself is about a description with P for its argument, and so asserts that some φ! gives P. -/
theorem not_qthm_star91_421_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ => α =ₖ β ∪ₖ
        symProdR P ʻʻₖ γ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedRel)) (qsyl (Kind.descE _) (qfnGiven _ _)))
/-- ✱91·504 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_504_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R₍ₚₒ₎ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ β)
        (symDesc (ᗡₖ ʻₖ R₍ₚₒ₎ₖ) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α =ₖ β))
        (symDesc (𝐂ₖ ʻₖ R₍ₚₒ₎ₖ) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel))
    (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => (qfieldGiven _ _))))
/-- ✱91·513 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Potid'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_513_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPotid R fun lam => R✱ₖ ⪽ₖ ṡʻlam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotidGiven _ _))
/-- ✱91·521 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at P
    = Cnv'(I ↾ C'R̆), so that P̆ ∈ Potid'R̆, the right member holds, and the left one asserts that Potid'R exists, and
    so that some φ! gives R. -/
theorem not_qthm_star91_521_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symPotid R̆ₖ fun lam => P̆ₖ ∈ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel ((𝐈ₖ ↾ₖ symFldCls taggedRel̆ₖ)̆ₖ))))
    (qpotidGiven _ _) (qput (qpotidTurned _)))
/-- ✱91·521 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at R
    = Λ̇, if no φ! gives P, then P̆ is Λ̇, which is in Potid'Λ̇, so that the right member holds, and the left one
    asserts that some φ! gives P. -/
theorem not_qthm_star91_521_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symPotid R̆ₖ fun lam => P̆ₖ ∈ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ taggedRel)))
    (qdescOut _ fun _ => (qmemGiven _ _)) (qpotidNone _))
/-- ✱91·522 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at P
    = Cnv'R̆ the right member holds, and the left one asserts that Pot'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_522_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symPot R̆ₖ fun lam => P̆ₖ ∈ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel (taggedRel̆ₖ̆ₖ))))
    (qpotGiven _ _) (qput (qpotTurned _)))
/-- ✱91·522 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at R
    = Λ̇, if no φ! gives P, then P̆ is Λ̇, which is in Pot'Λ̇, so that the right member holds, and the left one
    asserts that some φ! gives P. -/
theorem not_qthm_star91_522_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (P : Sym tagModel.den (.rel cl cl)),
      QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symPot R̆ₖ fun lam => P̆ₖ ∈ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ taggedRel)))
    (qdescOut _ fun _ => (qmemGiven _ _)) (qpotNone _))
/-- ✱91·54 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_54_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R₍ₚₒ₎ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfieldGiven _ _))
/-- ✱91·543 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_543_without_given (S : Sys tagModel.den) :
    ¬ ∀ (β : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ ʻʻₖ β =ₖ β ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λₖ taggedRel)) (qfieldGiven _ _))
/-- ✱91·544 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_544_without_given (S : Sys tagModel.den) :
    ¬ ∀ (β : Sym tagModel.den (.cls cl)) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ̆ₖ ʻʻₖ β =ₖ β ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h Λₖ taggedRel)) (qfieldGiven _ _))
/-- ✱91·55 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that Potid'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_55_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symPotid R fun lam => R✱ₖ =ₖ ṡʻlam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qpotidGiven _ _))
/-- ✱91·62 is not a theorem for every Lean function x of the type of a class of classes, in any system: the left
    member asserts that some φ! gives x, and the right one, if no φ! gives x, holds, since R⃖'x does not exist. -/
theorem not_qthm_star91_62_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (y : Sym tagModel.den (.cls cl))
      (x : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds x R₍ₚₒ₎ₖ y)
        (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x) fun α => α ⊂ₖ μ)) (y ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ Λₖ taggedCls))) (qholdsLeft _ _ _)
    (q10_11_21 fun _ => qnotGiven (qsyl (QL.t3_27 _ _) (qsyl (Kind.descE _) (qfnGiven _ _)))))
/-- ✱91·7 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that ᗡ'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_7_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => R₍ₚₒ₎ₖ ʻʻₖ β =ₖ α)
        (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_26 _ _) (qcdomGiven _ _)))
/-- ✱91·74 is not a theorem for every Lean function x of the type of a class of classes, in any system: the
    proposition itself asserts that R⃖_✱'x exists, and so that some φ! gives x. -/
theorem not_qthm_star91_74_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel (.cls cl) (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => R̆ₖ ʻʻₖ α =ₖ β)
        (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun β => R ʻʻₖ α =ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls))
    (qsyl (QL.t3_26 _ _) (qsyl (Kind.descE _) (qfnGiven _ _))))
/-- ✱91·75 is not a theorem for every Lean function R of the type of a relation between classes, in any system: the
    proposition itself asserts that C'R exists, and so that some φ! gives R. -/
theorem not_qthm_star91_75_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)),
      QThm S (QF.and (QF.and (R✱ₖ ⊍ₖ R✱ₖ̆ₖ =ₖ R✱ₖ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ) (R✱ₖ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ =ₖ R₍ₚₒ₎ₖ ⊍ₖ R✱ₖ̆ₖ))
        (symDesc (𝐂ₖ ʻₖ R) fun γ => R₍ₚₒ₎ₖ ⊍ₖ R✱ₖ̆ₖ =ₖ R₍ₚₒ₎ₖ ⊍ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_27 _ _) (qfieldGiven _ _)))
end CounterModels
end PM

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

  State of the file: a draft. All 113 are stated; a proof that is still to be written is `sorry`.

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
  - On R and P: ✱91·42, ·421, ·521 and ·522.

  φ in ✱91·17, ·171, ·371 and ·373 stands for a function of a relation, and has the premise that identical relations
  have equivalent φ, as ψ has in ✱71·32.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In R⃗_st'(I ↾ C'R) and ι'(I ↾ C'R) C'R has the scope of ✱30·02 (`QF.symFnVia`). R⃗_ts'(Q
  | P) is no such case, Q | P being a relation that ✱34·01 defines.

  Brackets. R̆_po is the converse of R_po (p. 578), R² | R_✱ is (R | R) | R_✱, and P | S | R is (P | S) | R.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. No difference in a statement was found. The hint of ✱91·31 cites ✱91·301 for
  ✱91·302, and in the Dem. of ✱91·242 one R_ts'P lacks its arrow; both are so in the transcription.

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
/-- ✱91·1 `⊢ :: PR_stQ . ≡ :. S ∈ μ . ⊃_S . R | S ∈ μ : Q ∈ μ : ⊃_μ . P ∈ μ`. Q has the premise that some φ! gives it,
    which PM does not print. -/
theorem q91_1 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P R₍ₛₜ₎ₖ Q) (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ)
      (R ❘ₖ T ∈ₖ μ)) (Q ∈ₖ μ)) (P ∈ₖ μ))) := sorry
/-- ✱91·11 `⊢ :: PR_tsQ . ≡ :. S ∈ μ . ⊃_S . S | R ∈ μ : Q ∈ μ : ⊃_μ . P ∈ μ`. Q has the premise that some φ! gives it,
    which PM does not print. -/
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
/-- ✱91·12 `⊢ : P ∈ Pot'R . ≡ . PR_tsR` [✱32·18 . (✱91·03)] -/
theorem q91_12 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symHolds P R₍ₜₛ₎ₖ R)) :=
  qiffOfBoth (qpotGiven R _) (qholdsRight _ _ _) (qimpIffTransR (qpotUnder (QL.t2_08 _) (qextMemCls P))
    (qmemReferents R₍ₜₛ₎ₖ P R))
/-- ✱91·13 `⊢ :: P ∈ Pot'R . ≡ :. S ∈ μ . ⊃_S . S | R ∈ μ : R ∈ μ : ⊃_μ . P ∈ μ` [✱91·11·12] R has the premise that some
    φ! gives it, which PM does not print. -/
theorem q91_13 [Reducibility S] (P : Sym V (.rel k k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ)
      (T ❘ₖ R ∈ₖ μ)) (R ∈ₖ μ)) (P ∈ₖ μ))) :=
  qiffTrans (q91_12 R P) (q91_11 R P hR)
/-- ✱91·14 `⊢ : P ∈ Potid'R . ≡ . PR_ts(I ↾ C'R)` [✱32·18 . (✱91·04)] -/
theorem q91_14 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symDesc (𝐂ₖ ʻₖ R) fun γ => symHolds P R₍ₜₛ₎ₖ (𝐈ₖ ↾ₖ γ))) :=
  qiffOfBoth (qpotidGiven R _) (qfieldGiven R _) (qimpIffTrans (qimpIffTransR (qpotidUnder (QL.t2_08 _) (qextMemCls P))
    (qmemReferents R₍ₜₛ₎ₖ P _)) (qimpIffSymm (qrelField.atUnder (QL.t2_08 _)
      (qkfunLimIdent.ext (qextHoldsR R₍ₜₛ₎ₖ P)))))
/-- ✱91·15 `⊢ :: P ∈ Potid'R . ≡ :. S ∈ μ . ⊃_S . S | R ∈ μ : I ↾ C'R ∈ μ : ⊃_μ . P ∈ μ` [✱91·11·14] R has the premise
    that some φ! gives it, which PM does not print. -/
theorem q91_15 [Reducibility S] (P : Sym V (.rel k k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symAll fun μ => imp (QF.and (symAll fun T => imp (T ∈ₖ μ)
      (T ❘ₖ R ∈ₖ μ)) (symDesc (𝐂ₖ ʻₖ R) fun γ => 𝐈ₖ ↾ₖ γ ∈ₖ μ)) (P ∈ₖ μ))) := sorry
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
    ✱91·13] R has the premise that some φ! gives it, which PM does not print. -/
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
/-- ✱91·17 `⊢ :. P ∈ Potid'R : φS . ⊃_S . φ(S | R) : φ(I ↾ C'R) : ⊃ . φP` [✱91·15 Ŝ(φS)/μ] With ✱91·171 it is "of great
    importance" (p. 588): induction over the powers of R. φ has the premise that identical things have equivalent φ,
    which PM does not print. -/
theorem q91_17 [Reducibility S] (R P : Sym V (.rel k k))
    {φ : Sym V (.rel k k) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k k)) φ) :
    QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
      (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ))) (φ P)) :=
  have h := qsyl (QL.t3_26 (S := S) (QF.and (symPotid R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
    (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ))) (QL.t3_26 _ _)
  qtsInd hφ (qpotidOut h) (fun τ => qimpMpH (QL.t3_27 _ _) (qweak (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    (q10_1 (fun τ => imp (φ (Arg.app (.rel k k) τ)) (φ (Arg.app (.rel k k) τ ❘ₖ R))) τ))))
    (qmpIff (QL.t3_27 _ _) (qrelField.atUnder (qsyl h (qpotidGiven R _)) (qkfunLimIdent.ext hφ)))
/-- ✱91·171 `⊢ :. P ∈ Pot'R : φS . ⊃_S . φ(S | R) : φR : ⊃ . φP` [✱91·13 Ŝ(φS)/μ] φ has the premise that identical
    things have equivalent φ, which PM does not print. -/
theorem q91_171 [Reducibility S] (R P : Sym V (.rel k k))
    {φ : Sym V (.rel k k) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k k)) φ) :
    QThm S (imp (QF.and (QF.and (symPot R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
      (φ R)) (φ P)) :=
  have h := qsyl (QL.t3_26 (S := S) (QF.and (symPot R fun lam => P ∈ₖ lam) (symAll fun T => imp (φ T) (φ (T ❘ₖ R))))
    (φ R)) (QL.t3_26 _ _)
  qtsInd hφ (qpotOut h) (fun τ => qimpMpH (QL.t3_27 _ _) (qweak (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
    (q10_1 (fun τ => imp (φ (Arg.app (.rel k k) τ)) (φ (Arg.app (.rel k k) τ ❘ₖ R))) τ)))) (QL.t3_27 _ _)

/-! ## ✱91·2 to ✱91·264: R_ts and R_st -/
/-- ✱91·2 `⊢ : QR_tsP . ⊃ . (Q | R)R_tsP` -/
theorem q91_2 [Reducibility S] (R : Sym V (.rel l l)) (P Q : Sym V (.rel k l)) :
    QThm S (imp (symHolds Q R₍ₜₛ₎ₖ P) (symHolds (Q ❘ₖ R) R₍ₜₛ₎ₖ P)) :=
  qancStepBack (qsyl (qholdsLeft _ _ _) ((qrelProdR R).here Q)) (QL.t2_08 _)
/-- ✱91·201 `⊢ : QR_stP . ⊃ . (R | Q)R_stP` [Proof as in ✱91·2] -/
theorem q91_201 [Reducibility S] (R : Sym V (.rel k k)) (P Q : Sym V (.rel k l)) :
    QThm S (imp (symHolds Q R₍ₛₜ₎ₖ P) (symHolds (R ❘ₖ Q) R₍ₛₜ₎ₖ P)) := sorry
/-- ✱91·204 `⊢ : P{R_ts | (| R)}Q . ≡ . PR_ts(Q | R)`. Q has the premise that some φ! gives it, which PM does not print.
    -/
theorem q91_204 [Reducibility S] (R : Sym V (.rel l l)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P (R₍ₜₛ₎ₖ ❘ₖ symProdR R) Q) (symHolds P R₍ₜₛ₎ₖ (Q ❘ₖ R))) := sorry
/-- ✱91·205 `⊢ : P{R_st | (R |)}Q . ≡ . PR_st(R | Q)`. Q has the premise that some φ! gives it, which PM does not print.
    -/
theorem q91_205 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P (R₍ₛₜ₎ₖ ❘ₖ symProdL R) Q) (symHolds P R₍ₛₜ₎ₖ (R ❘ₖ Q))) := sorry
/-- ✱91·21 `⊢ . R_ts = I ⊍ R_ts | (| R)` -/
theorem q91_21 [Reducibility S] (R : Sym V (.rel l l)) :
    QThm S ((R₍ₜₛ₎ₖ : Sym V (.rel (.rel k l) (.rel k l))) =ₖ 𝐈ₖ ⊍ₖ R₍ₜₛ₎ₖ ❘ₖ symProdR R) := sorry
/-- ✱91·211 `⊢ . R_st = I ⊍ R_st | (R |)` -/
theorem q91_211 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S ((R₍ₛₜ₎ₖ : Sym V (.rel (.rel k l) (.rel k l))) =ₖ 𝐈ₖ ⊍ₖ R₍ₛₜ₎ₖ ❘ₖ symProdL R) := sorry
/-- ✱91·212 `⊢ :. PR_tsQ . ≡ : P = Q . ∨ . PR_ts(Q | R)`. Q has the premise that some φ! gives it, which PM does not
    print. -/
theorem q91_212 [Reducibility S] (R : Sym V (.rel l l)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P R₍ₜₛ₎ₖ Q) (.or (P =ₖ Q) (symHolds P R₍ₜₛ₎ₖ (Q ❘ₖ R)))) := sorry
/-- ✱91·213 `⊢ :. PR_stQ . ≡ : P = Q . ∨ . PR_st(R | Q)`. Q has the premise that some φ! gives it, which PM does not
    print. -/
theorem q91_213 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel k l))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (symHolds P R₍ₛₜ₎ₖ Q) (.or (P =ₖ Q) (symHolds P R₍ₛₜ₎ₖ (R ❘ₖ Q)))) := sorry
/-- ✱91·22 `⊢ . R⃗_ts'Q = ι'Q ∪ R⃗_ts'(Q | R)` [✱91·212 . ✱32·18 . ✱51·15] Q has the premise that some φ! gives it,
    which PM does not print. -/
theorem q91_22 [Reducibility S] (R : Sym V (.rel l l)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ιₖ ʻₖ Q) fun β => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ R))
      fun γ => α =ₖ β ∪ₖ γ) := sorry
/-- ✱91·221 `⊢ . R⃗_st'Q = ι'Q ∪ R⃗_st'(R | Q)`. Q has the premise that some φ! gives it, which PM does not print. -/
theorem q91_221 [Reducibility S] (R : Sym V (.rel k k)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (ιₖ ʻₖ Q) fun β => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (R ❘ₖ Q))
      fun γ => α =ₖ β ∪ₖ γ) := sorry
/-- ✱91·23 `⊢ . Potid'R = ι'(I ↾ C'R) ∪ Pot'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_23 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun α => symDesc (symFnVia ιₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => symPot R
      fun γ => α =ₖ β ∪ₖ γ) := sorry
/-- ✱91·231 `⊢ . R⃗_ts'I = ι'I ∪ Pot'R` [✱91·22 . (✱91·03) . ✱50·4] I is the identity of things of the kind that R
    relates. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_231 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym V (.rel k k))) fun α => symDesc (ιₖ ʻₖ 𝐈ₖ) fun β => symPot R
      fun γ => α =ₖ β ∪ₖ γ) := sorry
/-- ✱91·24 `⊢ . Pot'R = | R''Potid'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_24 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symPotid R fun β => α =ₖ symProdR R ʻʻₖ β) := sorry
/-- ✱91·241 `⊢ : TR_tsP . ⊃ . (Q | T)R_ts(Q | P)` -/
theorem q91_241 [Reducibility S] (R : Sym V (.rel m m)) (P T : Sym V (.rel l m)) (Q : Sym V (.rel k l)) :
    QThm S (imp (symHolds T R₍ₜₛ₎ₖ P) (symHolds (Q ❘ₖ T) R₍ₜₛ₎ₖ (Q ❘ₖ P))) := sorry
/-- ✱91·242 `⊢ : SR_ts(Q | P) . ⊃ . S ∈ Q |''R⃗_ts'P`. P has the premise that some φ! gives it, which PM does not print.
    -/
theorem q91_242 [Reducibility S] (R : Sym V (.rel m m)) (Q : Sym V (.rel k l)) (T : Sym V (.rel k m))
    {P : Sym V (.rel l m)} (hP : QThm S (symGiven P)) :
    QThm S (imp (symHolds T R₍ₜₛ₎ₖ (Q ❘ₖ P)) (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun α => T ∈ₖ symProdL Q ʻʻₖ α)) := sorry
/-- ✱91·25 `⊢ . R⃗_ts'(Q | P) = Q |''R⃗_ts'P`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q91_25 [Reducibility S] (R : Sym V (.rel m m)) (Q : Sym V (.rel k l))
    {P : Sym V (.rel l m)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ P)) fun α => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun β => α =ₖ symProdL Q ʻʻₖ β) := sorry
/-- ✱91·251 `⊢ . R⃗_st'(Q | P) = | P''R⃗_st'Q` [Proof as in ✱91·25] Q has the premise that some φ! gives it, which PM
    does not print. -/
theorem q91_251 [Reducibility S] (R : Sym V (.rel k k)) (P : Sym V (.rel l m))
    {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ P)) fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun β => α =ₖ symProdR P ʻʻₖ β) := sorry
/-- ✱91·26 `⊢ . R⃗_ts'Q = Q |''R⃗_ts'I` [✱91·25 I/P] I is the identity of things of the kind that R relates. Q has the
    premise that some φ! gives it, which PM does not print. -/
theorem q91_26 [Reducibility S] (R : Sym V (.rel l l)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym V (.rel l l)))
      fun β => α =ₖ symProdL Q ʻʻₖ β) := sorry
/-- ✱91·261 `⊢ . R⃗_st'Q = | Q''R⃗_st'I` [✱91·251 I, Q/Q, P] I is as in ✱91·26. Q has the premise that some φ! gives it,
    which PM does not print. -/
theorem q91_261 [Reducibility S] (R : Sym V (.rel k k)) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ Q) fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (𝐈ₖ : Sym V (.rel k k)))
      fun β => α =ₖ symProdR Q ʻʻₖ β) := sorry
/-- ✱91·262 `⊢ : ᗡ'Q ⊂ C'R . ⊃ . R⃗_ts'Q = Q |''Potid'R` [✱91·25 I ↾ C'R/P . ✱50·62 . (✱91·04)] -/
theorem q91_262 [Reducibility S] (R : Sym V (.rel l l)) (Q : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (𝐂ₖ ʻₖ R) fun γ => α ⊂ₖ γ) (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ Q)
      fun α => symPotid R fun β => α =ₖ symProdL Q ʻʻₖ β)) := sorry
/-- ✱91·263 `⊢ . R⃗_ts'(Q | R) = Q |''Pot'R` [✱91·25 R/P . (✱91·03)] R has the premise that some φ! gives it, which PM
    does not print. -/
theorem q91_263 [Reducibility S] (Q : Sym V (.rel k l)) {R : Sym V (.rel l l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (Q ❘ₖ R)) fun α => symPot R fun β => α =ₖ symProdL Q ʻʻₖ β) := sorry
/-- ✱91·264 `⊢ . Pot'R = ι'R ∪ R |''Pot'R` [✱91·22·263 R/Q] R has the premise that some φ! gives it, which PM does not
    print. -/
theorem q91_264 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symDesc (ιₖ ʻₖ R) fun β => symPot R fun γ => α =ₖ β ∪ₖ symProdL R ʻʻₖ γ) := sorry

/-! ## ✱91·27 to ✱91·36: fields and products of powers -/
/-- ✱91·27 `⊢ : P ∈ Potid'R . ⊃ . C'P ⊂ C'R` -/
theorem q91_27 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPotid R fun lam => P ∈ₖ lam) (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ R)
      fun β => α ⊂ₖ β)) := sorry
/-- ✱91·271 `⊢ : P ∈ Pot'R . ⊃ . D'P ⊂ D'R . ᗡ'P ⊂ ᗡ'R` -/
theorem q91_271 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => P ∈ₖ lam) (QF.and (symDesc (𝐃ₖ ʻₖ P) fun α => symDesc (𝐃ₖ ʻₖ R)
      fun β => α ⊂ₖ β) (symDesc (ᗡₖ ʻₖ P) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β))) := sorry
/-- ✱91·28 `⊢ : P ∈ Potid'R . ⊃ . P | R ∈ Pot'R` [✱91·24] -/
theorem q91_28 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPotid R fun lam => P ∈ₖ lam) (symPot R fun lam => P ❘ₖ R ∈ₖ lam)) := sorry
/-- ✱91·281 `⊢ : Pot'R ⊂ Potid'R . | R''Potid'R ⊂ Potid'R` [✱91·23·24] R has the premise that some φ! gives it, which PM
    does not print. -/
theorem q91_281 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symPot R fun α => symPotid R fun β => α ⊂ₖ β) (symPotid R fun α => symPotid R
      fun β => symProdR R ʻʻₖ α ⊂ₖ β)) := sorry
/-- ✱91·282 `⊢ : P ∈ Pot'R . ⊃ . P | R ∈ Pot'R` [✱91·28·281] It says that Pot'R is a hereditary class with respect to |
    R. -/
theorem q91_282 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => P ∈ₖ lam) (symPot R fun lam => P ❘ₖ R ∈ₖ lam)) :=
  qpotIn (qsyl (qpotOut (QL.t2_08 _)) (q91_2 R R P))
/-- ✱91·283 `⊢ : | R''Pot'R ⊂ Pot'R` [✱91·282] R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_283 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symPot R fun β => symProdR R ʻʻₖ α ⊂ₖ β) := sorry
/-- ✱91·3 `⊢ : P ∈ Potid'R . ⊃ . R | P = P | R` -/
theorem q91_3 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPotid R fun lam => P ∈ₖ lam) (R ❘ₖ P =ₖ P ❘ₖ R)) := sorry
/-- ✱91·301 `⊢ : P ∈ R⃗_st'(I ↾ C'R) . ⊃ . R | P = P | R` [Proof as in ✱91·3] -/
theorem q91_301 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun α => P ∈ₖ α) (R ❘ₖ P =ₖ P ❘ₖ R)) := sorry
/-- ✱91·302 `⊢ . | R''Potid'R = R |''Potid'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_302 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun α => symPotid R fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) := sorry
/-- ✱91·303 `⊢ . | R''R⃗_st'(I ↾ C'R) = R |''R⃗_st'(I ↾ C'R)` [Proof as in ✱91·302] R has the premise that some φ! gives
    it, which PM does not print. -/
theorem q91_303 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun α => symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ
      (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) := sorry
/-- ✱91·304 `⊢ . | R''Pot'R = R |''Pot'R` [Proof as in ✱91·302] R has the premise that some φ! gives it, which PM does
    not print. -/
theorem q91_304 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symPot R fun β => symProdR R ʻʻₖ α =ₖ symProdL R ʻʻₖ β) := sorry
/-- ✱91·31 `⊢ . Pot'R = R |''Potid'R` [✱91·24·301] The step is ✱91·302, not ✱91·301. R has the premise that some φ!
    gives it, which PM does not print. -/
theorem q91_31 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symPotid R fun β => α =ₖ symProdL R ʻʻₖ β) := sorry
/-- ✱91·33 `⊢ . Potid'R = R⃗_st'(I ↾ C'R)`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_33 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun α => symDesc (symFnVia R₍ₛₜ₎ₖ⃗ₖ (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun β => α =ₖ β) := sorry
/-- ✱91·331 `⊢ . Pot'R = R⃗_st'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_331 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun α => symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ R) fun β => α =ₖ β) := sorry
/-- ✱91·34 `⊢ : P, Q ∈ Potid'R . ⊃ . P | Q = Q | P`. "This is the commutative law for the relative product of two powers
    of R" (p. 592). -/
theorem q91_34 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)) (P ❘ₖ Q =ₖ Q ❘ₖ P)) := sorry
/-- ✱91·341 `⊢ : P, Q ∈ Potid'R . ⊃ . P | Q ∈ Potid'R` -/
theorem q91_341 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => P ❘ₖ Q ∈ₖ lam)) := sorry
/-- ✱91·342 `⊢ : P ∈ Potid'R . Q ∈ Pot'R . ⊃ . P | Q ∈ Pot'R` -/
theorem q91_342 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPot R fun lam => Q ∈ₖ lam))
      (symPot R fun lam => P ❘ₖ Q ∈ₖ lam)) := sorry
/-- ✱91·343 `⊢ : P, Q ∈ Pot'R . ⊃ . P | Q ∈ Pot'R` [✱91·342·23] -/
theorem q91_343 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPot R fun lam => P ∈ₖ lam) (symPot R fun lam => Q ∈ₖ lam))
      (symPot R fun lam => P ❘ₖ Q ∈ₖ lam)) := sorry
/-- ✱91·35 `⊢ . I ↾ C'R ∈ Potid'R` [✱91·23] R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_35 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => symPotid R fun α => 𝐈ₖ ↾ₖ γ ∈ₖ α) := sorry
/-- ✱91·351 `⊢ . R ∈ Pot'R` [✱91·264] R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_351 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun lam => R ∈ₖ lam) :=
  QThm.mp hR (qpotIn (qancSelf (qfieldAll (qrelProdR R) R)))
/-- ✱91·352 `⊢ . R² ∈ Pot'R` [✱91·282·351] R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_352 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPot R fun lam => R ❘ₖ R ∈ₖ lam) := sorry
/-- ✱91·36 `⊢ : P ∈ Pot'R . ⊃ . P | R, R | P ∈ Pot'R` [✱91·343·351] -/
theorem q91_36 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => P ∈ₖ lam) (QF.and (symPot R fun lam => P ❘ₖ R ∈ₖ lam)
      (symPot R fun lam => R ❘ₖ P ∈ₖ lam))) := sorry

/-! ## ✱91·37 to ✱91·46: induction, and the order of the powers -/
/-- ✱91·37 `⊢ :. Potid'R ⊂ μ . ≡ : I ↾ C'R ∈ μ : S ∈ Potid'R . S ∈ μ . ⊃_S . S | R ∈ μ` -/
theorem q91_37 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls (.rel k k))) :
    QThm S (iff (symPotid R fun lam => lam ⊂ₖ μ) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => 𝐈ₖ ↾ₖ γ ∈ₖ μ)
      (symAll fun T => imp (QF.and (symPotid R fun lam => T ∈ₖ lam) (T ∈ₖ μ)) (T ❘ₖ R ∈ₖ μ)))) := sorry
/-- ✱91·371 `⊢ :. P ∈ Potid'R . ⊃_P . φP : ≡ : φ(I ↾ C'R) : S ∈ Potid'R . φS . ⊃_S . φ(S | R)` [✱91·37] φ has the
    premise that identical things have equivalent φ, which PM does not print. R has the premise that some φ! gives it,
    which PM does not print. -/
theorem q91_371 [Reducibility S] {φ : Sym V (.rel k k) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k k)) φ)
    {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symAll fun P => imp (symPotid R fun lam => P ∈ₖ lam) (φ P))
      (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => φ (𝐈ₖ ↾ₖ γ)) (symAll fun T => imp
      (QF.and (symPotid R fun lam => T ∈ₖ lam) (φ T)) (φ (T ❘ₖ R))))) := sorry
/-- ✱91·372 `⊢ :. Pot'R ⊂ μ . ≡ : R ∈ μ : S ∈ Pot'R . S ∈ μ . ⊃_S . S | R ∈ μ` [Proof as in ✱91·37] -/
theorem q91_372 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls (.rel k k))) :
    QThm S (iff (symPot R fun lam => lam ⊂ₖ μ) (QF.and (R ∈ₖ μ) (symAll fun T => imp
      (QF.and (symPot R fun lam => T ∈ₖ lam) (T ∈ₖ μ)) (T ❘ₖ R ∈ₖ μ)))) := sorry
/-- ✱91·373 `⊢ :. P ∈ Pot'R . ⊃_P . φP : ≡ : φR : S ∈ Pot'R . φS . ⊃_S . φ(S | R)` [✱91·372] "a form of induction which
    is sometimes more powerful than" ✱91·171 (p. 586). φ has the premise that identical things have equivalent φ, which
    PM does not print. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_373 [Reducibility S] {φ : Sym V (.rel k k) → QF V} (hφ : Kind.Ext S (Arg.el (.rel k k)) φ)
    {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symAll fun P => imp (symPot R fun lam => P ∈ₖ lam) (φ P)) (QF.and (φ R) (symAll fun T => imp
      (QF.and (symPot R fun lam => T ∈ₖ lam) (φ T)) (φ (T ❘ₖ R))))) := sorry
/-- ✱91·41 `⊢ . R⃗_ts'(P | R) = P |''Pot'R` [✱91·25 P, R/Q, P . (✱91·03)] It is ✱91·263 with P for Q. R has the premise
    that some φ! gives it, which PM does not print. -/
theorem q91_41 [Reducibility S] (P : Sym V (.rel k l)) {R : Sym V (.rel l l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ (P ❘ₖ R)) fun α => symPot R fun β => α =ₖ symProdL P ʻʻₖ β) := sorry
/-- ✱91·411 `⊢ . R⃗_st'(R | P) = | P''Pot'R` [✱91·251 R/Q . ✱91·331] R has the premise that some φ! gives it, which PM
    does not print. -/
theorem q91_411 [Reducibility S] (P : Sym V (.rel k l)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ (R ❘ₖ P)) fun α => symPot R fun β => α =ₖ symProdR P ʻʻₖ β) := sorry
/-- ✱91·42 `⊢ . R⃗_ts'P = ι'P ∪ P |''Pot'R` [✱91·22·41] R and P have the premise that some φ! gives each, which PM does
    not print. -/
theorem q91_42 [Reducibility S] {R : Sym V (.rel l l)} (hR : QThm S (symGiven R))
    {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (R₍ₜₛ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ => α =ₖ β ∪ₖ symProdL
      P ʻʻₖ γ) := sorry
/-- ✱91·421 `⊢ . R⃗_st'P = ι'P ∪ | P''Pot'R` [✱91·221·411] R and P have the premise that some φ! gives each, which PM
    does not print. -/
theorem q91_421 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (R₍ₛₜ₎ₖ⃗ₖ ʻₖ P) fun α => symDesc (ιₖ ʻₖ P) fun β => symPot R fun γ => α =ₖ β ∪ₖ symProdR
      P ʻʻₖ γ) := sorry
/-- ✱91·43 `⊢ : P ∈ Pot'R . QR_tsP . ⊃ . Q ∈ Pot'R` -/
theorem q91_43 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPot R fun lam => P ∈ₖ lam) (symHolds Q R₍ₜₛ₎ₖ P)) (symPot R fun lam => Q ∈ₖ lam)) := sorry
/-- ✱91·431 `⊢ : P ∈ Potid'R . QR_tsP . ⊃ . Q ∈ Potid'R` [Proof as in ✱91·43] -/
theorem q91_431 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symHolds Q R₍ₜₛ₎ₖ P))
      (symPotid R fun lam => Q ∈ₖ lam)) := sorry
/-- ✱91·44 `⊢ :. P, Q ∈ Potid'R . ⊃ : QR_tsP . ∨ . PR_tsQ` -/
theorem q91_44 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam))
      (.or (symHolds Q R₍ₜₛ₎ₖ P) (symHolds P R₍ₜₛ₎ₖ Q))) := sorry
/-- ✱91·45 `⊢ :. P, Q ∈ Potid'R . ⊃ : (∃T) : T ∈ Potid'R : Q = P | T . ∨ . P = Q | T` -/
theorem q91_45 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam))
      (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ P ❘ₖ T) (P =ₖ Q ❘ₖ T)))) := sorry
/-- ✱91·46 `⊢ :. P, Q ∈ Potid'R . ⊃ : (∃T) : T ∈ Potid'R : Q = T | P . ∨ . P = T | Q` [✱91·45·34] -/
theorem q91_46 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam))
      (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ T ❘ₖ P) (P =ₖ T ❘ₖ Q)))) := sorry

/-! ## ✱91·502 to ✱91·55: R_po and R_✱ -/
/-- ✱91·502 `⊢ . R ⪽ R_po` [✱91·351 . (✱91·05) . ✱41·13] -/
theorem q91_502 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ⪽ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·503 `⊢ . R² ⪽ R_po` [✱91·352 . (✱91·05) . ✱41·13] -/
theorem q91_503 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R ❘ₖ R ⪽ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·504 `⊢ . D'R_po = D'R . ᗡ'R_po = ᗡ'R . C'R_po = C'R`. R has the premise that some φ! gives it, which PM does not
    print. -/
theorem q91_504 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R₍ₚₒ₎ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ β)
      (symDesc (ᗡₖ ʻₖ R₍ₚₒ₎ₖ) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α =ₖ β)) (symDesc (𝐂ₖ ʻₖ R₍ₚₒ₎ₖ)
      fun α => symDesc (𝐂ₖ ʻₖ R) fun β => α =ₖ β)) := sorry
/-- ✱91·51 `⊢ . R_po | R = R | R_po` -/
theorem q91_51 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ❘ₖ R =ₖ R ❘ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·511 `⊢ . R_po | R ⪽ R_po` [✱43·421 . ✱91·283 . ✱41·161] -/
theorem q91_511 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ❘ₖ R ⪽ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·512 `⊢ . R_po ⪽ R_✱ | R` -/
theorem q91_512 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ⪽ₖ R✱ₖ ❘ₖ R) := sorry
/-- ✱91·513 `⊢ . R_✱ ⪽ ṡ'Potid'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_513 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun lam => R✱ₖ ⪽ₖ ṡʻlam) := sorry
/-- ✱91·514 `⊢ . R_✱ | R ⪽ R_po` -/
theorem q91_514 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ❘ₖ R ⪽ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·52 `⊢ . R_po = R_✱ | R = R | R_✱` [✱91·512·514 . ✱90·32] With ✱91·54 it is "fundamental in the theory of
    inductive relations" (p. 587). -/
theorem q91_52 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (R₍ₚₒ₎ₖ =ₖ R✱ₖ ❘ₖ R) (R✱ₖ ❘ₖ R =ₖ R ❘ₖ R✱ₖ)) := sorry
/-- ✱91·521 `⊢ : P ∈ Potid'R . ≡ . P̆ ∈ Potid'R̆`. R and P have the premise that some φ! gives each, which PM does not
    print. -/
theorem q91_521 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (iff (symPotid R fun lam => P ∈ₖ lam) (symPotid R̆ₖ fun lam => P̆ₖ ∈ₖ lam)) := sorry
/-- ✱91·522 `⊢ : P ∈ Pot'R . ≡ . P̆ ∈ Pot'R̆` [Proof as in ✱91·521] R and P have the premise that some φ! gives each,
    which PM does not print. -/
theorem q91_522 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R))
    {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (iff (symPot R fun lam => P ∈ₖ lam) (symPot R̆ₖ fun lam => P̆ₖ ∈ₖ lam)) := sorry
/-- ✱91·53 `⊢ . R̆_po = (R̆)_po`. R̆_po is Cnv'R_po, by the convention on suffixes (p. 578). -/
theorem q91_53 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ̆ₖ =ₖ (R̆ₖ)₍ₚₒ₎ₖ) := sorry
/-- ✱91·54 `⊢ . R_✱ = I ↾ C'R ⊍ R_po` [✱90·31 . ✱91·52] R has the premise that some φ! gives it, which PM does not
    print. -/
theorem q91_54 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ =ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·541 `⊢ . R_✱ ∩̇ J = R_po ∩̇ J` [✱25·401 . (✱50·02) . ✱35·441 . ✱91·54] -/
theorem q91_541 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ ∩̇ₖ 𝐉ₖ =ₖ R₍ₚₒ₎ₖ ∩̇ₖ 𝐉ₖ) := sorry
/-- ✱91·542 `⊢ : xR_✱y . x ≠ y . ≡ . xR_poy . x ≠ y` [✱91·541 . ✱50·11] -/
theorem q91_542 [Reducibility S] (R : Sym V (.rel k k)) (x y : Sym V k) :
    QThm S (iff (QF.and (symHolds x R✱ₖ y) (x ≠ₖ y)) (QF.and (symHolds x R₍ₚₒ₎ₖ y) (x ≠ₖ y))) := sorry
/-- ✱91·543 `⊢ . R_✱''β = (β ∩ C'R) ∪ R_po''β`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_543 [Reducibility S] (β : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ ʻʻₖ β =ₖ β ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ ʻʻₖ β) := sorry
/-- ✱91·544 `⊢ . R̆_✱''β = (β ∩ C'R) ∪ R̆_po''β`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_544 [Reducibility S] (β : Sym V (.cls k)) {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐂ₖ ʻₖ R) fun γ => R✱ₖ̆ₖ ʻʻₖ β =ₖ β ∩ₖ γ ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β) := sorry
/-- ✱91·545 `⊢ : β ⊂ C'R . ⊃ . R_✱''β = β ∪ R_po''β` [✱91·543 . ✱22·621] -/
theorem q91_545 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => β ⊂ₖ γ) (R✱ₖ ʻʻₖ β =ₖ β ∪ₖ R₍ₚₒ₎ₖ ʻʻₖ β)) := sorry
/-- ✱91·546 `⊢ : β ⊂ C'R . ⊃ . R̆_✱''β = β ∪ R̆_po''β` -/
theorem q91_546 [Reducibility S] (R : Sym V (.rel k k)) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ R) fun γ => β ⊂ₖ γ) (R✱ₖ̆ₖ ʻʻₖ β =ₖ β ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ β)) := sorry
/-- ✱91·55 `⊢ . R_✱ = ṡ'Potid'R`. R has the premise that some φ! gives it, which PM does not print. -/
theorem q91_55 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (symPotid R fun lam => R✱ₖ =ₖ ṡʻlam) := sorry

/-! ## ✱91·56 to ✱91·62: R_po is transitive -/
/-- ✱91·56 `⊢ . R_po² ⪽ R_po`. "Thus R_po is always transitive" (p. 587). -/
theorem q91_56 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ❘ₖ R₍ₚₒ₎ₖ ⪽ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·561 `⊢ : S ⪽ R_po . T ⪽ R_po . ⊃ . S | T ⪽ R_po` [✱34·34 . ✱91·56] PM's S and T are `T` and `U`. -/
theorem q91_561 [Reducibility S] (R T U : Sym V (.rel k k)) :
    QThm S (imp (QF.and (T ⪽ₖ R₍ₚₒ₎ₖ) (U ⪽ₖ R₍ₚₒ₎ₖ)) (T ❘ₖ U ⪽ₖ R₍ₚₒ₎ₖ)) := sorry
/-- ✱91·562 `⊢ : S ⪽ R_po . ⊃ . S | R ⪽ R_po . R | S ⪽ R_po` [✱91·561·502] -/
theorem q91_562 [Reducibility S] (R T : Sym V (.rel k k)) :
    QThm S (imp (T ⪽ₖ R₍ₚₒ₎ₖ) (QF.and (T ❘ₖ R ⪽ₖ R₍ₚₒ₎ₖ) (R ❘ₖ T ⪽ₖ R₍ₚₒ₎ₖ))) := sorry
/-- ✱91·57 `⊢ . R_po = R ⊍ R_po | R = R ⊍ R | R_po` [✱90·32 . ✱91·52] -/
theorem q91_57 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (R₍ₚₒ₎ₖ =ₖ R ⊍ₖ R₍ₚₒ₎ₖ ❘ₖ R) (R ⊍ₖ R₍ₚₒ₎ₖ ❘ₖ R =ₖ R ⊍ₖ R ❘ₖ R₍ₚₒ₎ₖ)) := sorry
/-- ✱91·571 `⊢ . R_po | R = R | R_po` [✱91·52] It is ✱91·51. -/
theorem q91_571 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ❘ₖ R =ₖ R ❘ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·572 `⊢ . R_po ∸ (R_po | R) ⪽ R` [✱91·57 . ✱22·9·43] -/
theorem q91_572 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ∩̇ₖ ∸ₖ(R₍ₚₒ₎ₖ ❘ₖ R) ⪽ₖ R) := sorry
/-- ✱91·573 `⊢ . R_po ∸ (R | R_po) ⪽ R` [✱91·571·572] -/
theorem q91_573 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ ∩̇ₖ ∸ₖ(R ❘ₖ R₍ₚₒ₎ₖ) ⪽ₖ R) := sorry
/-- ✱91·574 `⊢ . R_✱ | R_po = R_po | R_✱ = R_po = R | R_✱ = R_✱ | R` -/
theorem q91_574 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (QF.and (QF.and (R✱ₖ ❘ₖ R₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ❘ₖ R✱ₖ) (R₍ₚₒ₎ₖ ❘ₖ R✱ₖ =ₖ R₍ₚₒ₎ₖ))
      (R₍ₚₒ₎ₖ =ₖ R ❘ₖ R✱ₖ)) (R ❘ₖ R✱ₖ =ₖ R✱ₖ ❘ₖ R)) := sorry
/-- ✱91·575 `⊢ . R_po² = R | R_po = R_po | R = R² | R_✱ = R_✱ | R² = R | R_✱ | R` -/
theorem q91_575 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (QF.and (QF.and (QF.and (QF.and (R₍ₚₒ₎ₖ ❘ₖ R₍ₚₒ₎ₖ =ₖ R ❘ₖ R₍ₚₒ₎ₖ) (R ❘ₖ R₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ❘ₖ R))
      (R₍ₚₒ₎ₖ ❘ₖ R =ₖ (R ❘ₖ R) ❘ₖ R✱ₖ)) ((R ❘ₖ R) ❘ₖ R✱ₖ =ₖ R✱ₖ ❘ₖ (R ❘ₖ R))) (R✱ₖ ❘ₖ (R ❘ₖ R) =ₖ R ❘ₖ R✱ₖ ❘ₖ
      R)) := sorry
/-- ✱91·58 `⊢ : P ∈ Potid'R . ⊃ . P ⪽ R_✱` [✱91·55 . ✱41·13] -/
theorem q91_58 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPotid R fun lam => P ∈ₖ lam) (P ⪽ₖ R✱ₖ)) := sorry
/-- ✱91·581 `⊢ : P ∈ Pot'R . ⊃ . P ⪽ R_po` [✱41·13 . (✱91·05)] -/
theorem q91_581 [Reducibility S] (R P : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => P ∈ₖ lam) (P ⪽ₖ R₍ₚₒ₎ₖ)) := sorry
/-- ✱91·59 `⊢ : R ⪽ S . ⊃ . R_po ⪽ S_po` -/
theorem q91_59 [Reducibility S] (R T : Sym V (.rel k k)) : QThm S (imp (R ⪽ₖ T) (R₍ₚₒ₎ₖ ⪽ₖ T₍ₚₒ₎ₖ)) := sorry
/-- ✱91·6 `⊢ : Q ∈ Pot'R . ⊃ . Pot'Q ⊂ Pot'R . Q_po ⪽ R_po` -/
theorem q91_6 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (symPot R fun lam => Q ∈ₖ lam) (QF.and (symPot Q fun α => symPot R fun β => α ⊂ₖ β)
      (Q₍ₚₒ₎ₖ ⪽ₖ R₍ₚₒ₎ₖ))) := sorry
/-- ✱91·601 `⊢ . (R_po)_po = R_po` -/
theorem q91_601 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ) := sorry
/-- ✱91·602 `⊢ . (R_po)_✱ = R_✱` -/
theorem q91_602 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R₍ₚₒ₎ₖ✱ₖ =ₖ R✱ₖ) := sorry
/-- ✱91·603 `⊢ . (R_✱)_po = R_✱` -/
theorem q91_603 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (R✱ₖ₍ₚₒ₎ₖ =ₖ R✱ₖ) := sorry
/-- ✱91·62 `⊢ :. xR_poy . ≡ : R̆''μ ⊂ μ . R⃖'x ⊂ μ . ⊃_μ . y ∈ μ` [✱91·52 . ✱90·36] "This formula should be compared
    with ✱90·11" (p. 598). x has the premise that some φ! gives it, which PM does not print. -/
theorem q91_62 [Reducibility S] (R : Sym V (.rel k k)) (y : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (symHolds x R₍ₚₒ₎ₖ y) (symAll fun μ => imp (QF.and (R̆ₖ ʻʻₖ μ ⊂ₖ μ) (symDesc (R⃖ₖ ʻₖ x)
      fun α => α ⊂ₖ μ)) (y ∈ₖ μ))) := sorry

/-! ## ✱91·7 to ✱91·75 -/
/-- ✱91·7 `⊢ . R_po''ᗡ'R = D'R . R̆_po''D'R = ᗡ'R` [✱91·504 . ✱37·25] R has the premise that some φ! gives it, which PM
    does not print. -/
theorem q91_7 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => R₍ₚₒ₎ₖ ʻʻₖ β =ₖ α)
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α =ₖ β)) := sorry
/-- ✱91·71 `⊢ : R''μ ⊂ μ . ≡ . R_po''μ ⊂ μ . ≡ . R_✱''μ ⊂ μ` -/
theorem q91_71 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls k)) :
    QThm S (QF.and (iff (R ʻʻₖ μ ⊂ₖ μ) (R₍ₚₒ₎ₖ ʻʻₖ μ ⊂ₖ μ)) (iff (R₍ₚₒ₎ₖ ʻʻₖ μ ⊂ₖ μ) (R✱ₖ ʻʻₖ μ ⊂ₖ μ))) := sorry
/-- ✱91·711 `⊢ : R''μ ⊂ μ . ⊃ . R_po''μ = R''μ`. It "is used in the theory of minimum points in a series (✱205·68)" (p.
    599). -/
theorem q91_711 [Reducibility S] (R : Sym V (.rel k k)) (μ : Sym V (.cls k)) :
    QThm S (imp (R ʻʻₖ μ ⊂ₖ μ) (R₍ₚₒ₎ₖ ʻʻₖ μ =ₖ R ʻʻₖ μ)) := sorry
/-- ✱91·72 `⊢ . R''(α ∪ R_po''α) = R_po''α` -/
theorem q91_72 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (R ʻʻₖ (α ∪ₖ R₍ₚₒ₎ₖ ʻʻₖ α) =ₖ R₍ₚₒ₎ₖ ʻʻₖ α) := sorry
/-- ✱91·721 `⊢ . R̆''(α ∪ R̆_po''α) = R̆_po''α` [✱91·72 R̆/R . ✱91·53] -/
theorem q91_721 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (R̆ₖ ʻʻₖ (α ∪ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α) =ₖ R₍ₚₒ₎ₖ̆ₖ ʻʻₖ α) := sorry
/-- ✱91·73 `⊢ :. P, Q ∈ Potid'R . P ≠ Q . ⊃ : (∃T) : T ∈ Pot'R : Q = P | T . ∨ . P = Q | T` -/
theorem q91_73 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)) (P ≠ₖ Q))
      (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (.or (Q =ₖ P ❘ₖ T) (P =ₖ Q ❘ₖ T)))) := sorry
/-- ✱91·731 `⊢ :. P, Q ∈ Potid'R . P ≠ Q . ⊃ : (∃T) : T ∈ Pot'R : Q = T | P . ∨ . P = T | Q` [✱91·73·34] -/
theorem q91_731 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)) (P ≠ₖ Q))
      (symEx fun T => QF.and (symPot R fun lam => T ∈ₖ lam) (.or (Q =ₖ T ❘ₖ P) (P =ₖ T ❘ₖ Q)))) := sorry
/-- ✱91·732 `⊢ :. P, Q ∈ Potid'R . P ≠ Q . ⊃ : (∃S) : S ∈ Potid'R : Q = S | R | P . ∨ . P = S | R | Q` -/
theorem q91_732 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symPotid R fun lam => P ∈ₖ lam) (symPotid R fun lam => Q ∈ₖ lam)) (P ≠ₖ Q))
      (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ T ❘ₖ R ❘ₖ P) (P =ₖ T ❘ₖ R ❘ₖ Q)))) := sorry
/-- ✱91·74 `⊢ . R̆''R⃖_✱'x = R⃖_po'x . R''R⃗_✱'x = R⃗_po'x` [✱91·52 . ✱37·302] x has the premise that some φ! gives it,
    which PM does not print. -/
theorem q91_74 [Reducibility S] (R : Sym V (.rel k k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (QF.and (symDesc (R✱ₖ⃖ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃖ₖ ʻₖ x) fun β => R̆ₖ ʻʻₖ α =ₖ β)
      (symDesc (R✱ₖ⃗ₖ ʻₖ x) fun α => symDesc (R₍ₚₒ₎ₖ⃗ₖ ʻₖ x) fun β => R ʻʻₖ α =ₖ β)) := sorry
/-- ✱91·75 `⊢ . R_✱ ⊍ R̆_✱ = R_✱ ⊍ R̆_po = R_po ⊍ R̆_✱ = R_po ⊍ I ↾ C'R ⊍ R̆_po`. R has the premise that some φ! gives
    it, which PM does not print. -/
theorem q91_75 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (QF.and (R✱ₖ ⊍ₖ R✱ₖ̆ₖ =ₖ R✱ₖ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ) (R✱ₖ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ =ₖ R₍ₚₒ₎ₖ ⊍ₖ R✱ₖ̆ₖ))
      (symDesc (𝐂ₖ ʻₖ R) fun γ => R₍ₚₒ₎ₖ ⊍ₖ R✱ₖ̆ₖ =ₖ R₍ₚₒ₎ₖ ⊍ₖ 𝐈ₖ ↾ₖ γ ⊍ₖ R₍ₚₒ₎ₖ̆ₖ)) := sorry
end PM

import PM.KindPairClasses
/-!
  ✱56: the ordinal number 2ᵣ (1910 print, pp. 395–403; summary p. 395, numbered items pp. 396–403). The print has 50
  numbered items: the definitions ✱56·01, ✱56·02 and ✱56·03 (p. 396) and 47 propositions, ✱56·1 to ✱56·4. All 47 are
  proved here.

    ✱56·01   2̇ = R̂{(∃x, y) . R = x ↓ y}             Df   (`QF.symDotTwo`, `𝟐̇ₖ`)
    ✱56·02   2ᵣ = R̂{(∃x, y) . x ≠ y . R = x ↓ y}    Df   (`QF.symTwoR`, `𝟐ᵣₖ`)
    ✱56·03   0ᵣ = ι'Λ̇                               Df   (`QF.symZeroR`, `𝟎ᵣₖ`)
  2̇ is the class of all relations x ↓ y, that is of those that hold between one x and one y only (✱56·2), and 2ᵣ the
  class of those with x ≠ y. PM: 2̇ "is not an ordinal number"; that 2ᵣ is one "will be shown later" (p. 395), and is
  not proved in ✱56. ✱56·37 and ✱56·38 connect 2ᵣ with the cardinal number 2: R ∈ 2ᵣ if and only if C'R ∈ 2 and R ∩̇ R̆ =
  Λ̇.

  Kinds of argument. x and y are things of any two kinds (`Arg`, PM/Star38.lean), of one kind where the print has 2ᵣ, C
  or J; 2̇ and 2ᵣ are classes of relations between such things, and 0ᵣ the class whose only member is the Λ̇ of that
  type. The kinds are parameters of each proposition. The letter S is taken by the system, so that PM's S is `T`.

  0ᵣ is a description. By ✱56·03 it stands for ι'Λ̇, so `𝟎ᵣₖ` is the condition of that description, as `𝟎ₖ` is in
  PM/Star54.lean. By ✱51·11 it is the class R̂(R = Λ̇) (`qzeroRIs`). It occurs in ✱56·104 only.

  Conditions that PM does not print. Nine of the 47 have one.
  - In all nine it is, of one or two letters, that some φ! gives the letter (`symGiven`), of a class α that (∃φ) . α =
    ẑ(φ!z): x in ✱56·14, ·141, ·15 and ·151; x and y in ✱56·16 and ·17; R in ✱56·26 and ·33; S in ✱56·261. PM proves
    this of every class (✱20·151) and of every relation (✱21·151), and its letters for a class or a relation stand for
    nothing else. A Lean letter may be any Lean function of its type, and of some of these it is not a theorem
    (`taggedCls`, PM/Star50.lean, and `taggedRel`, PM/Star40.lean).
  - Where x and y are terms and R and S relations between terms it is a theorem of each (`Arg.given_ind`,
    `Arg.given_rel`; `check_star56_terms`). PM/Star50.lean and PM/Star51.lean say for which other letters it is.
  - Without its condition none of the nine is a theorem for every Lean function (the counter-models at the end, one for
    each letter). The other 38, ✱56·111, ·112, ·37, ·38 and ·381 among them, ask nothing of their letters, since each
    member of an equivalence, or a hypothesis, asserts what is wanted, or since, as in ✱56·18, the proposition holds if
    no φ! gives the letter.
  - In two of the nine less would be enough for given letters: in ✱56·261, that R ∈ 2̇ implies that some φ! gives S, and
    in ✱56·33, that P, Q ∈ 2̇ implies that some φ! gives R (`check_star56_261_less`, `check_star56_33_less`).

  Variables that the formula does not show. The proofs of ✱56·24 and ✱56·25 take two, one of type `V k.ty` and one of
  type `V l.ty`, which give an x and a y by `Arg.app`: ∃!2̇ needs a couple, and Lean allows a type with nothing in it.
  For relations between classes or relations `check_star56_24_classes` proves ∃!2̇ without them.

  Scope, as in PM/Star51.lean and PM/Star55.lean: each printed ι'x and each x ↓ y has the smallest printed proposition
  around it as its scope, and so have D'R, ᗡ'R and C'R; the description written first has the larger scope. "D'R, ᗡ'R ∈
  1" is D'R ∈ 1 . ᗡ'R ∈ 1, and "P, Q ∈ 2̇" is P ∈ 2̇ . Q ∈ 2̇ (✱20·04). In D⃖'ι'x, ᗡ⃖'ι'x and ι'(x ↓ x) the inner
  descriptions have the scope of ✱30·02. A chain is the product of its links, and products and sums of several terms are
  grouped from the left (✱4·34, ✱2·33, ✱22·52).

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed, but for two slips in its statements. ✱56·121 is printed
  "2ᵣ ⪽ 2̇", with the sign for relations, where 2ᵣ and 2̇ are classes; so it stands in the second edition too (1925, p.
  379). ✱56·261 has Λ for Λ̇, which its own Dem. has and the second edition corrects (p. 381). Three slips are in the
  dots of Dem.s, and the second edition keeps them (pp. 379 and 381): line (1) of ✱56·13 begins "⊢ :" where "⊢ :." is
  wanted; line (1) of ✱56·26 has ". ∨ ." where ": ∨ :" is wanted, since the first term of the sum is an implication;
  and line (1) of ✱56·261 has no dot before its first ⊃. The authors' published lists have nothing on these pages. The
  second edition changes no statement but ✱56·261 (pp. 377–385). In statements the transcription agrees with the
  print, except that its summary has ✱56·13 in the place of ✱56·113.

  The ledger `data/star56_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q56_1` is ✱56·1,
  and so on.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l : Arg}
/-- ✱56·01 `2̇ = R̂{(∃x, y) . R = x ↓ y}` Df (p. 396). -/
@[reducible] def symDotTwo : Sym V (.cls (.rel k l)) := fun R =>
  symEx fun x => symEx fun y => symCouple x y fun P => symEq R P
/-- ✱56·02 `2ᵣ = R̂{(∃x, y) . x ≠ y . R = x ↓ y}` Df (p. 396). -/
@[reducible] def symTwoR : Sym V (.cls (.rel k k)) := fun R =>
  symEx fun x => symEx fun y => QF.and (symNe x y) (symCouple x y fun P => symEq R P)
/-- ✱56·03 `0ᵣ = ι'Λ̇` Df (p. 396). -/
@[reducible] def symZeroR : Sym V (.cls (.rel k l)) → QF V := symFn symIota symRNull
end QF

/-- 2̇ (✱56·01) -/
scoped notation "𝟐̇ₖ" => QF.symDotTwo
/-- 2ᵣ (✱56·02) -/
scoped notation "𝟐ᵣₖ" => QF.symTwoR
/-- 0ᵣ (✱56·03) -/
scoped notation "𝟎ᵣₖ" => QF.symZeroR

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## Steps used throughout; the ledger lists in each row the propositions that they bring -/

/-- (∃x, y) . R = x ↓ y is extensional in R, -/
theorem qextDotTwo [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) (𝟐̇ₖ : Sym V (.cls (.rel k l))) :=
  Kind.ext_ex fun _ => Kind.ext_ex fun _ => qextCouple fun _ => Kind.ext_eqL (Arg.isKind (.rel k l)) _
/-- and (∃x, y) . x ≠ y . R = x ↓ y. -/
theorem qextTwoR [Reducibility S] : Kind.Ext S (Arg.el (.rel k k)) (𝟐ᵣₖ : Sym V (.cls (.rel k k))) :=
  Kind.ext_ex fun _ => Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _)
    (qextCouple fun _ => Kind.ext_eqL (Arg.isKind (.rel k k)) _)
/-- So a predicative function gives 2̇. -/
theorem qgivenDotTwo [Reducibility S] : QThm S (symGiven (𝟐̇ₖ : Sym V (.cls (.rel k l)))) := Arg.given_of_ext qextDotTwo

/-! ## ✱56·1 to ✱56·122 -/

/-- ✱56·1 `⊢ : R ∈ 2̇ . ≡ . (∃x, y) . R = x ↓ y` [✱20·3 . (✱56·01)] ✱20·3 is there for things of any kind (`qsymMem`). R
    is any Lean function: each member asserts that some φ! gives it. -/
theorem q56_1 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (R ∈ₖ 𝟐̇ₖ) (symEx fun x => symEx fun y => symCouple x y fun P => R =ₖ P)) :=
  qsymMem qextDotTwo (QThm.mp (q11_11 fun φ θ => qsyl (qeqCoupleGiven R (Arg.app k φ) (Arg.app l θ)) (QL.t3_26 _ _))
    (qiffMp (q11_35 _ _)))
/-- What holds of the relation of x ↓ y for all values of the apparent variables x and y holds of every R ∈ 2̇, for an
    extensional proposition: PM's "✱11·11·35 . ✱56·1". -/
theorem qdotElim [Reducibility S] {C : Sym V (.rel k l) → QF V} (hC : Kind.Ext S (Arg.el (.rel k l)) C)
    (h : ∀ φ θ, QThm S (C (symPair (Arg.app k φ) (Arg.app l θ)))) (R : Sym V (.rel k l)) :
    QThm S (imp (R ∈ₖ 𝟐̇ₖ) (C R)) := qsyl (qiffMp (q56_1 R)) (qexCouple hC h R)
/-- What holds of the relations of x ↓ y and z ↓ w for all values of the apparent variables x, y, z and w holds of every
    P and Q with P, Q ∈ 2̇, for a proposition extensional in each of the two: the steps of ✱56·29 from (2) to (4), and
    Imp. PM goes to every P first and then to every Q; here it is Q first. -/
theorem qdotElim2 [Reducibility S] {C : Sym V (.rel k l) → Sym V (.rel m n) → QF V}
    (h1 : ∀ Q, Kind.Ext S (Arg.el (.rel k l)) fun P => C P Q) (h2 : ∀ P, Kind.Ext S (Arg.el (.rel m n)) (C P))
    (h : ∀ φ θ ζ ω, QThm S (C (symPair (Arg.app k φ) (Arg.app l θ)) (symPair (Arg.app m ζ) (Arg.app n ω))))
    (P : Sym V (.rel k l)) (Q : Sym V (.rel m n)) : QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)) (C P Q)) :=
  QThm.mp (qdotElim (C := fun P => imp (Q ∈ₖ 𝟐̇ₖ) (C P Q)) (Kind.ext_imp (Kind.ext_const _) (h1 Q))
    (fun φ θ => qdotElim (h2 _) (h φ θ) Q) P) (QL.t3_31 _ _ _)

/-- ✱56·101 `⊢ : R ∈ 2̇ . ≡ . D'R, ᗡ'R ∈ 1`. PM's Dem., line by line; "D'R, ᗡ'R ∈ 1" is D'R ∈ 1 . ᗡ'R ∈ 1 (✱20·04).
    Nothing is asked of R: each member asserts that some φ! gives it. -/
theorem q56_101 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (R ∈ₖ 𝟐̇ₖ) (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => α ∈ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ))) :=
  calc (R ∈ₖ 𝟐̇ₖ)
      ≡ symEx (fun x => symEx fun y => symCouple x y fun P => R =ₖ P) := q56_1 R   -- ✱56·1
    _ ≡ symEx (fun x => symEx fun y => QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
          (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β)) :=
        q10_11_281 fun _ => q10_11_281 fun _ => qiffSymm (q55_16 R _ _)           -- ✱55·16.✱11·11·341
    _ ≡ QF.and (symEx fun x => symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)
          (symEx fun y => symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β) := q11_54 _ _  -- [✱11·54]
    _ ≡ QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => α ∈ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ) :=
        qandIffCongr (qexSide 𝐃ₖ R) (qexSide ᗡₖ R)                                 -- [✱52·1]

/-- ✱56·102 `⊢ . 2̇ = D̆''1 ∩ ᗡ̆''1`. PM's Dem., line by line, for the members, with ✱37·106 for D and for ᗡ
    (`KRel.convMem`). -/
theorem q56_102 [Reducibility S] :
    QThm S ((𝟐̇ₖ : Sym V (.cls (.rel k l))) =ₖ (𝐃ₖ̆ₖ ʻʻₖ 𝟏ₖ) ∩ₖ (ᗡₖ̆ₖ ʻʻₖ 𝟏ₖ)) :=
  qsymEqMem qextDotTwo fun φ => qiffTrans (q56_101 (Arg.app (.rel k l) φ))        -- ✱56·101.✱37·106 [✱22·33]
    (qiffSymm (qandIffCongr (qrelDom.convMem 𝟏ₖ _) (qrelCdom.convMem 𝟏ₖ _)))

/-- ✱56·103 `⊢ : R ∈ 2̇ . ⊃ . ∃̇!R`. PM's Dem., line by line; ✱33·24 is used for the class that D'R is (`qexDom`). -/
theorem q56_103 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (imp (R ∈ₖ 𝟐̇ₖ) (∃̇!ₖ R)) :=
  qsyl (qsyl (qiffMp (q56_101 R)) (QL.t3_26 _ _))                                  -- ✱56·101
    (qsyl (qdescMono _ fun _ => qsyl (qiffMp (q52_16 _)) (QL.t3_26 _ _))           -- [✱52·16]
      (qsyl (qrelDom.imp R (G := fun α => ∃!ₖ α) qextNonempty) (qiffMp (qexDom R))))  -- [✱33·24]

/-- 0ᵣ = ι'Λ̇ is the class R̂(R = Λ̇). -/
theorem qzeroRIs [Reducibility S] : KIs S (𝟎ᵣₖ : Sym V (.cls (.rel k l)) → QF V) (symUnit Λ̇ₖ) :=
  qrelIota.is qgivenRNull
/-- ✱56·104 `⊢ : R ∈ 0ᵣ . ≡ . R = Λ̇` [(✱56·03)] With ✱51·15 for the class that ι'Λ̇ is, which the hint leaves out. -/
theorem q56_104 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (symDesc 𝟎ᵣₖ fun κ => R ∈ₖ κ) (R =ₖ Λ̇ₖ)) :=
  qiffTrans (qzeroRIs.at (qextMemCls R)) (qmemUnit R Λ̇ₖ)

/-- ✱56·11 `⊢ : R ∈ 2ᵣ . ≡ . (∃x, y) . x ≠ y . R = x ↓ y` [✱20·3 . (✱56·02)] As ✱56·1. -/
theorem q56_11 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (iff (R ∈ₖ 𝟐ᵣₖ) (symEx fun x => symEx fun y => QF.and (x ≠ₖ y) (symCouple x y fun P => R =ₖ P))) :=
  qsymMem qextTwoR (QThm.mp (q11_11 fun φ θ => qsyl (QL.t3_27 _ _) (qsyl
    (qeqCoupleGiven R (Arg.app k φ) (Arg.app k θ)) (QL.t3_26 _ _))) (qiffMp (q11_35 _ _)))

section Sides
variable (R : Sym V (.rel k k))
/-- D'R ∩ ᗡ'R = Λ is the same of the classes, if a predicative function gives R. -/
theorem qsidesMeet [Reducibility S] : QThm S (imp (symGiven R)
    (iff (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ) (symDomCls R ∩ₖ symCdomCls R =ₖ Λₖ))) :=
  qimpIffTrans (qrelDom.atUnder (QL.t2_08 _) (G := fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ)
      (Kind.ext_desc _ fun _ => qextInterEqL _ Λₖ))
    (qrelCdom.atUnder (QL.t2_08 _) (qextInterEq _ Λₖ))
/-- D'R ∈ 1 . ᗡ'R ∈ 1 asserts that a predicative function gives R, and is the same of the classes. -/
theorem qsidesOne [Reducibility S] : QThm S (imp
    (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => α ∈ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ))
    (QF.and (symGiven R) (QF.and (symDomCls R ∈ₖ 𝟏ₖ) (symCdomCls R ∈ₖ 𝟏ₖ)))) :=
  qcomp (qsyl (QL.t3_26 _ _) (qdomGiven R _))
    (qandMono (qrelDom.imp R (qextMem 𝟏ₖ)) (qrelCdom.imp R (qextMem 𝟏ₖ)))
end Sides
/-- ✱56·111 `⊢ : R ∈ 2ᵣ . ≡ . D'R, ᗡ'R ∈ 1 . D'R ∩ ᗡ'R = Λ`. PM's Dem., line by line; the factors of the last lines
    are then put in the printed order (✱4·3). Nothing is asked of R: each member asserts that some φ! gives it. -/
theorem q56_111 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (iff (R ∈ₖ 𝟐ᵣₖ) (QF.and
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => α ∈ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ))
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ))) :=
  let D : Sym V k → QF V := fun x => symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β
  let B : Sym V k → QF V := fun y => symDesc (ᗡₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β
  let M : QF V := symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ
  have h1 : ∀ φ θ, QThm S (iff (QF.and (Arg.app k φ ≠ₖ Arg.app k θ) (symCouple (Arg.app k φ) (Arg.app k θ) fun P =>
      R =ₖ P)) (QF.and M (QF.and (D (Arg.app k φ)) (B (Arg.app k θ))))) := fun φ θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) k θ
    have gx := (Arg.isKind (S := S) k).red_p φ
    have gy := (Arg.isKind (S := S) k).red_p θ
    have n : QThm S (iff (x ≠ₖ y) (symUnit x ∩ₖ symUnit y =ₖ Λₖ)) := qiffTrans (qiffSymm (q51_231 gx gy))
      ((qrelIota.is gx).at2 (qrelIota.is gy) (G := fun α β => α ∩ₖ β =ₖ Λₖ) (fun β => qextInterEqL β Λₖ)
        fun α => qextInterEq α Λₖ)                                                 -- ✱51·231
    have gR : QThm S (imp (QF.and (D x) (B y)) (symGiven R)) := qsyl (QL.t3_26 _ _) (qdomGiven R _)
    have e : QThm S (imp (QF.and (D x) (B y)) (QF.and (symDomCls R =ₖ symUnit x) (symCdomCls R =ₖ symUnit y))) :=
      qcomp (qmpIff (QL.t3_26 _ _) (qsideUnder qrelDom gR (qput gx)))
        (qmpIff (QL.t3_27 _ _) (qsideUnder qrelCdom gR (qput gy)))
    have s : QThm S (imp (QF.and (D x) (B y)) (iff M (symUnit x ∩ₖ symUnit y =ₖ Λₖ))) :=
      qimpIffTrans (qsyl gR (qsidesMeet R)) (qimpIffTrans (qsyl (qsyl e (QL.t3_26 _ _)) (qextInterEqL _ Λₖ _ _))
        (qsyl (qsyl e (QL.t3_27 _ _)) (qextInterEq _ Λₖ _ _)))
    qiffTrans (qandIffCongr n (qiffSymm (q55_16 R x y))) (qiffTrans (QL.t4_3 _ _) (qiffTrans  -- ✱51·231.✱55·16
      (QThm.mp (qimpIffSymm s) (qiffMp (QL.t5_32 _ _ _))) (QL.t4_3 _ _)))          -- [✱13·193] (1)
  calc (R ∈ₖ 𝟐ᵣₖ)
      ≡ symEx (fun x => symEx fun y => QF.and M (QF.and (D x) (B y))) :=
        qiffTrans (q56_11 R) (q10_11_281 fun φ => q10_11_281 fun θ => h1 φ θ)       -- (1).✱56·11.✱11·11·341
    _ ≡ QF.and M (symEx fun x => symEx fun y => QF.and (D x) (B y)) := q11_45 _ _   -- [✱11·45]
    _ ≡ QF.and M (QF.and (symEx D) (symEx B)) := qandCongrR _ (q11_54 _ _)          -- [✱11·54]
    _ ≡ QF.and M (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => α ∈ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ)) :=
        qandCongrR _ (qandIffCongr (qexSide 𝐃ₖ R) (qexSide ᗡₖ R))                  -- [✱52·1]
    _ ≡ QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => α ∈ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ)) M := QL.t4_3 _ _

/-- ✱56·112 `⊢ : R ∈ 2ᵣ . ≡ . D'R, ᗡ'R ∈ 1 . C'R ∈ 2`. PM's Dem., line by line, for the classes. Nothing is asked
    of R. -/
theorem q56_112 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (iff (R ∈ₖ 𝟐ᵣₖ) (QF.and
      (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => α ∈ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => β ∈ₖ 𝟏ₖ))
      (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ 𝟐ₖ))) :=
  have o := qsidesOne (S := S) R
  have gR := qsyl o (QL.t3_26 _ _)
  qiffTrans (q56_111 R) (QThm.mp (qimpIffTrans (qsyl gR (qsidesMeet R)) (qimpIffTrans
    (qsyl (qsyl o (QL.t3_27 _ _)) (q54_43 (symDomCls R) (symCdomCls R)))           -- ✱56·111.✱54·43
    (qimpIffTransL (qiffSymm (QThm.mp (qsym33_16 R) (qextMem 𝟐ₖ _ _)))              -- [✱33·16]
      (qimpIffSymm (qrelField.atUnder gR (qextMem 𝟐ₖ)))))) (qiffMp (QL.t5_32 _ _ _)))

/-- R ∈ 2ᵣ . ≡ . R ∈ 2̇ . C'R ∈ 2, the first line of ✱56·113. -/
theorem qtwoRField [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (iff (R ∈ₖ 𝟐ᵣₖ) (QF.and (R ∈ₖ 𝟐̇ₖ) (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ 𝟐ₖ))) :=
  qiffTrans (q56_112 R) (qandCongrL _ (qiffSymm (q56_101 R)))                      -- ✱56·112·101
/-- ✱56·113 `⊢ . 2ᵣ = 2̇ ∩ C̆''2`. PM's Dem., line by line, for the members. ✱33·122, that C'R exists, is not needed
    beside ✱37·106: in `KRel.convMem` each member of the equivalence asserts E!C'R. -/
theorem q56_113 [Reducibility S] : QThm S ((𝟐ᵣₖ : Sym V (.cls (.rel k k))) =ₖ 𝟐̇ₖ ∩ₖ (𝐂ₖ̆ₖ ʻʻₖ 𝟐ₖ)) :=
  qsymEqMem qextTwoR fun φ => qiffTrans (qtwoRField (Arg.app (.rel k k) φ))        -- ✱56·112·101
    (qandCongrR _ (qiffSymm (qrelField.convMem 𝟐ₖ _)))                             -- [✱37·106.✱33·122] [✱22·33]
/-- ✱56·114 `⊢ . 2ᵣ = D̆''1 ∩ ᗡ̆''1 ∩ C̆''2` [✱56·113·102] The product of three is grouped from the left (✱22·52). -/
theorem q56_114 [Reducibility S] :
    QThm S ((𝟐ᵣₖ : Sym V (.cls (.rel k k))) =ₖ (𝐃ₖ̆ₖ ʻʻₖ 𝟏ₖ) ∩ₖ (ᗡₖ̆ₖ ʻʻₖ 𝟏ₖ) ∩ₖ (𝐂ₖ̆ₖ ʻʻₖ 𝟐ₖ)) :=
  qsymEqTrans q56_113 ((qmapInterL _).put q56_102)                                -- ✱56·113·102

/-- ✱56·12 `⊢ : R ∈ 2ᵣ . ≡ . R ∈ 2̇ . R ⪽ J`. PM's Dem., line by line; its first line, from ✱55·3 and ✱50·11, is
    ✱55·521. Nothing is asked of R. -/
theorem q56_12 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (iff (R ∈ₖ 𝟐ᵣₖ) (QF.and (R ∈ₖ 𝟐̇ₖ) (R ⪽ₖ 𝐉ₖ))) :=
  let J : Sym V (.rel k k) → QF V := fun P => P ⪽ₖ 𝐉ₖ
  have hJ : Kind.Ext S (Arg.el (.rel k k)) J := qextRSubL 𝐉ₖ
  have h1 : ∀ φ θ, QThm S (iff (QF.and (Arg.app k φ ≠ₖ Arg.app k θ) (symCouple (Arg.app k φ) (Arg.app k θ) fun P =>
      R =ₖ P)) (QF.and (symCouple (Arg.app k φ) (Arg.app k θ) fun P => R =ₖ P) (J R))) := fun φ θ =>
    have gx := (Arg.isKind (S := S) k).red_p φ
    have gy := (Arg.isKind (S := S) k).red_p θ
    qiffTrans (QL.t4_3 _ _) (QThm.mp (qimpIffTransL (qiffTrans (q55_521 gx gy) (qcouple gx gy hJ))  -- ✱55·3.✱50·11
      (qimpIffSymm (qputCouple gx gy hJ R))) (qiffMp (QL.t5_32 _ _ _)))            -- [Fact] [✱13·193] (1)
  calc (R ∈ₖ 𝟐ᵣₖ)
      ≡ symEx (fun x => symEx fun y => QF.and (symCouple x y fun P => R =ₖ P) (J R)) :=
        qiffTrans (q56_11 R) (q10_11_281 fun φ => q10_11_281 fun θ => h1 φ θ)       -- (1).✱11·11·341.✱56·11
    _ ≡ QF.and (symEx fun x => symEx fun y => symCouple x y fun P => R =ₖ P) (J R) :=
        qiffTrans (q10_11_281 fun _ => qex_and_perm _ _) (qex_and_perm _ _)        -- [✱11·45]
    _ ≡ QF.and (R ∈ₖ 𝟐̇ₖ) (J R) := qandCongrL _ (qiffSymm (q56_1 R))                -- [✱56·1] (2)

/-- ✱56·121 `⊢ . 2ᵣ ⊂ 2̇` [✱56·113] With ✱22·33 for the members. The print has the sign for relations, "2ᵣ ⪽ 2̇";
    2ᵣ and 2̇ are classes. -/
theorem q56_121 [Reducibility S] : QThm S ((𝟐ᵣₖ : Sym V (.cls (.rel k k))) ⊂ₖ 𝟐̇ₖ) :=
  q10_11 fun φ => qsyl (qiffMp (QThm.mp q56_113 (qextMemCls (Arg.app (.rel k k) φ) _ _)))  -- ✱56·113
    (qsyl (qiffMp (qsym22_33 _ _ _)) (QL.t3_26 _ _))
/-- R ∈ 2ᵣ . ⊃ . R ∈ 2̇, for any R. -/
theorem qtwoRDot [Reducibility S] (R : Sym V (.rel k k)) : QThm S (imp (R ∈ₖ 𝟐ᵣₖ) (R ∈ₖ 𝟐̇ₖ)) :=
  qsyl (qcomp (QL.t2_08 _) (qput q56_121)) (qsym22_46 𝟐ᵣₖ 𝟐̇ₖ R)
/-- ✱56·122 `⊢ : R ∈ 2ᵣ . ⊃ . ∃̇!R` [✱56·121·103] -/
theorem q56_122 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (imp (R ∈ₖ 𝟐ᵣₖ) (∃̇!ₖ R)) :=
  qsyl (qtwoRDot R) (q56_103 R)                                                   -- ✱56·121·103

/-! ## ✱56·13 to ✱56·191 -/

/-- R ∼∈ 2ᵣ . ≡ : R = x ↓ y . ⊃_{x,y} . x = y: line (1) of the Dem. of ✱56·13. -/
theorem qnotTwoR [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (iff (R ∼∈ₖ 𝟐ᵣₖ) (symAll fun x => symAll fun y => imp (symCouple x y fun P => R =ₖ P) (x =ₖ y))) :=
  qiffTrans (qiffNeg (qiffTrans (q56_11 R) (qiffTrans (q10_11_281 fun _ => q10_11_281 fun _ => QL.t4_3 _ _)
      (q11_52 _ _)))) (qiffTrans (qiffSymm (QL.t4_13 _))                           -- ✱56·11.✱11·52.Transp
    (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp (qiffSymm (QL.t4_13 _)) (QL.t4_85 _ _ _)))
/-- ✱56·13 `⊢ . 2̇ − 2ᵣ = R̂{(∃a) . R = a ↓ a}`. PM's Dem., line by line, for the members. -/
theorem q56_13 [Reducibility S] : QThm S ((𝟐̇ₖ : Sym V (.cls (.rel k k))) −ₖ 𝟐ᵣₖ =ₖ
    fun R => symEx fun a => symCouple a a fun P => R =ₖ P) :=
  have hK := Arg.isKind (S := S) k
  have hR := Arg.isKind (S := S) (.rel k k)
  let U : Sym V (.rel k k) → QF V := fun R =>
    symAll fun x => symAll fun y => imp (symCouple x y fun P => R =ₖ P) (x =ₖ y)
  have hU : Kind.Ext S (Arg.el (.rel k k)) U := Kind.ext_all fun _ => Kind.ext_all fun _ =>
    Kind.ext_imp (qextCouple fun _ => Kind.ext_eqL hR _) (Kind.ext_const _)
  -- a ↓ b = x ↓ y . ⊃_{x,y} . x = y : ≡ . a = b
  have u : ∀ α β, QThm S (iff (U (symPair (Arg.app k α) (Arg.app k β))) (Arg.app k α =ₖ Arg.app k β)) := fun α β =>
    let a := Arg.app (V := V) k α
    let b := Arg.app (V := V) k β
    have ga := hK.red_p α
    have gb := hK.red_p β
    qiffTrans (q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (qiffTrans
        (qcouple (hK.red_p φ) (hK.red_p θ) (Kind.ext_eqR hR (symPair a b)))
        (qiffTrans (QThm.mp ga (qpairEq (QL.t2_08 _) (qput gb) (qput (hK.red_p θ))))  -- [✱55·202]
          (qandIffCongr (qsym13_16 _ _) (qsym13_16 _ _)))) (QL.t4_84 _ _ _))
      (QThm.mp ga (qsym13_21Under (ψ := fun x y => x =ₖ y) (.ofExt (Kind.ext_eqL hK b) fun x => Kind.ext_eqR hK x)
        (QL.t2_08 _) (qput gb)))                                                  -- [✱13·21]
  qsymEqMem (qextInter _ _) fun φ =>
    let R := Arg.app (V := V) (.rel k k) φ
    calc (R ∈ₖ 𝟐̇ₖ −ₖ 𝟐ᵣₖ)
        ≡ QF.and (symEx fun a => symEx fun b => symCouple a b fun P => R =ₖ P) (U R) :=
          qiffTrans (qsym22_32 𝟐̇ₖ 𝟐ᵣₖ R) (qandIffCongr (q56_1 R) (qnotTwoR R))     -- (1).✱56·1
      _ ≡ symEx (fun a => symEx fun b => QF.and (symCouple a b fun P => R =ₖ P) (U R)) :=
          qiffSymm (qiffTrans (q10_11_281 fun _ => qex_and_perm _ _) (qex_and_perm _ _))  -- [✱11·45]
      _ ≡ symEx (fun a => symEx fun b => QF.and (symCouple a b fun P => R =ₖ P) (a =ₖ b)) :=
          q10_11_281 fun α => q10_11_281 fun β => QThm.mp (qimpIffTransR
            (qputCouple (hK.red_p α) (hK.red_p β) hU R) (u α β)) (qiffMp (QL.t5_32 _ _ _))  -- [✱13·193]
      _ ≡ symEx (fun a => symCouple a a fun P => R =ₖ P) := q10_11_281 fun α =>
          qiffTrans (q10_11_281 fun _ => qiffTrans (QL.t4_3 _ _) (qandCongrL _ (qsym13_16 _ _)))
            (QThm.mp (hK.red_p α) (qsym13_195Under (qextCoupleR (Arg.app k α) fun P => R =ₖ P) (QL.t2_08 _)))
                                                                                  -- [✱13·195]

section First
variable {R : Sym V (.rel k l)}
/-- R ∈ D⃖'α . ≡ . D'R = α for the classes, for an R that a predicative function gives (✱33·6). -/
theorem qmemDomIs [Reducibility S] (hR : QThm S (symGiven R)) (α : Sym V (.cls k)) :
    QThm S (iff (R ∈ₖ symRelCls 𝐃ₖ α) (symDomCls R =ₖ α)) :=
  qiffTrans (qmemRelata 𝐃ₖ α R) (qiffTrans (qrelDom.val α hR) (qsym13_16 _ _))
/-- R ∈ ᗡ⃖'α . ≡ . ᗡ'R = α for the classes, for an R that a predicative function gives (✱33·61). -/
theorem qmemCdomIs [Reducibility S] (hR : QThm S (symGiven R)) (α : Sym V (.cls l)) :
    QThm S (iff (R ∈ₖ symRelCls ᗡₖ α) (symCdomCls R =ₖ α)) :=
  qiffTrans (qmemRelata ᗡₖ α R) (qiffTrans (qrelCdom.val α hR) (qsym13_16 _ _))
/-- R = z ↓ y implies that D'R = ι'x . ≡ . z = x, for the classes, for values of the apparent variables z and y (✱55·15,
    ✱51·23). -/
theorem qdomOf [Reducibility S] (φ : V k.ty) (θ : V l.ty) (x : Sym V k) :
    QThm S (imp (symCouple (Arg.app k φ) (Arg.app l θ) fun P => R =ₖ P)
      (iff (symDomCls R =ₖ symUnit x) (Arg.app k φ =ₖ x))) :=
  have gz := (Arg.isKind (S := S) k).red_p φ
  have gy := (Arg.isKind (S := S) l).red_p θ
  qimpIffTransR (qputCouple gz gy (C := fun P => symDomCls P =ₖ symUnit x)
    (qkfunDom.ext (Kind.ext_eqL (Arg.isKind (.cls k)) _)) R) (qiffTrans
      (QThm.mp (QThm.mp gy (qpairDom (Arg.app k φ) (QL.t2_08 _))) ((Arg.isKind (.cls k)).congrL _ _ _))
      (QThm.mp gz (qunitEq (QL.t2_08 _))))
/-- R = z ↓ y implies that ᗡ'R = ι'x . ≡ . y = x, for the classes, for values of the apparent variables z and y. -/
theorem qcdomOf [Reducibility S] (φ : V k.ty) (θ : V l.ty) (x : Sym V l) :
    QThm S (imp (symCouple (Arg.app k φ) (Arg.app l θ) fun P => R =ₖ P)
      (iff (symCdomCls R =ₖ symUnit x) (Arg.app l θ =ₖ x))) :=
  have gz := (Arg.isKind (S := S) k).red_p φ
  have gy := (Arg.isKind (S := S) l).red_p θ
  qimpIffTransR (qputCouple gz gy (C := fun P => symCdomCls P =ₖ symUnit x)
    (qkfunCdom.ext (Kind.ext_eqL (Arg.isKind (.cls l)) _)) R) (qiffTrans
      (QThm.mp (QThm.mp gz (qpairCdom (QL.t2_08 _) (Arg.app l θ))) ((Arg.isKind (.cls l)).congrL _ _ _))
      (QThm.mp gy (qunitEq (QL.t2_08 _))))
end First

/-- ✱56·14 `⊢ . D'(x↓) = 2̇ ∩ D⃖'ι'x`. PM's Dem. for the members, but R = z ↓ y is kept where PM puts D'R = ι'z . ᗡ'R =
    ι'y for it by ✱55·16 and goes back at the end: that D'R is ι'z is had from ✱55·15 (`qdomOf`). x has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star56_14_without_given`). -/
theorem q56_14 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (𝐃ₖ ʻₖ ((x ↓ₖ) : Sym V (.rel (.rel k l) l))) fun κ =>
      symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ =ₖ 𝟐̇ₖ ∩ₖ μ) :=
  (qrelDom.is (qgivenDownL x)).eq ((qrelRelata 𝐃ₖ).via1 (qrelIota.is hx)) .id (qmapInterR 𝟐̇ₖ)
    (qsymEqI (qkfunDom.1 _) (qgivenInter _ _) fun φ =>
      let R := Arg.app (V := V) (.rel k l) φ
      have gR := (Arg.isKind (S := S) (.rel k l)).red_p φ
      qiffSymm
       (calc (R ∈ₖ 𝟐̇ₖ ∩ₖ symRelCls 𝐃ₖ (symUnit x))
          ≡ QF.and (symEx fun z => symEx fun y => symCouple z y fun P => R =ₖ P) (symDomCls R =ₖ symUnit x) :=
            qiffTrans (qsym22_33 _ _ R) (qandIffCongr (q56_1 R) (qmemDomIs gR _))  -- ✱33·6.✱56·1
        _ ≡ symEx (fun y => symCouple x y fun P => R =ₖ P) :=
            qpickFirst (fun y => qextCoupleL y _) hx fun φ θ => qdomOf φ θ x       -- [✱11·45] [✱51·23] [✱13·195]
        _ ≡ (R ∈ₖ symDomCls (x ↓ₖ)) := qiffSymm (qiffTrans (qsym33_13 _ R) (q10_11_281 fun _ => q55_122 R x _))))
                                                                                  -- [✱55·22]
/-- ✱56·141 `⊢ . D'↓x = 2̇ ∩ ᗡ⃖'ι'x` [Proof as in ✱56·14] With `qcdomOf`. x has the premise of ✱56·14
    (`not_qthm_star56_141_without_given`). -/
theorem q56_141 [Reducibility S] {x : Sym V l} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (𝐃ₖ ʻₖ ((↓ₖ x) : Sym V (.rel (.rel k l) k))) fun κ =>
      symDesc (symFnVia ᗡₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ =ₖ 𝟐̇ₖ ∩ₖ μ) :=
  (qrelDom.is (qgivenDownR x)).eq ((qrelRelata ᗡₖ).via1 (qrelIota.is hx)) .id (qmapInterR 𝟐̇ₖ)
    (qsymEqI (qkfunDom.1 _) (qgivenInter _ _) fun φ =>
      let R := Arg.app (V := V) (.rel k l) φ
      have gR := (Arg.isKind (S := S) (.rel k l)).red_p φ
      qiffSymm
       (calc (R ∈ₖ 𝟐̇ₖ ∩ₖ symRelCls ᗡₖ (symUnit x))
          ≡ QF.and (symEx fun z => symEx fun y => symCouple z y fun P => R =ₖ P) (symCdomCls R =ₖ symUnit x) :=
            qiffTrans (qsym22_33 _ _ R) (qandIffCongr (q56_1 R) (qmemCdomIs gR _))  -- ✱33·61.✱56·1
        _ ≡ symEx (fun z => symCouple z x fun P => R =ₖ P) :=
            qpickSecond (fun z => qextCoupleR z _) hx fun φ θ => qcdomOf φ θ x
        _ ≡ (R ∈ₖ symDomCls (↓ₖ x)) := qiffSymm (qiffTrans (qsym33_13 _ R) (q10_11_281 fun _ => q55_123 R _ x))))
                                                                                  -- [✱55·221]

section Second
variable (R : Sym V (.rel k k))
/-- (∃y) . R = x ↓ y : ∼(R = x ↓ x) : ≡ . (∃y) . x ≠ y . R = x ↓ y, at an x that a predicative function gives: what the
    first four lines of ✱56·15 come to, by ✱55·202. -/
theorem qnotDiagFirst [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (QF.and (symEx fun y => symCouple x y fun P => R =ₖ P) (R ≠ₖ symPair x x))
      (symEx fun y => QF.and (x ≠ₖ y) (symCouple x y fun P => R =ₖ P))) :=
  qiffTrans (qiffSymm (qex_and_perm _ _)) (q10_11_281 fun θ =>                     -- [✱10·35]
    have gy := (Arg.isKind (S := S) k).red_p θ
    qiffTrans (QThm.mp (qimpIffTransR (qputCouple hx gy (qextNe (symPair x x)) R)
        (qiffNeg (qiffTrans (QThm.mp hx (qpairEq (QL.t2_08 _) (qput gy) (qput hx)))
          (qiffTrans (qand_true_left ((Arg.isKind k).reflX hx)) (qsym13_16 _ _)))))  -- ✱55·202
      (qiffMp (QL.t5_32 _ _ _))) (QL.t4_3 _ _))
/-- (∃y) . R = y ↓ x : ∼(R = x ↓ x) : ≡ . (∃y) . y ≠ x . R = y ↓ x, at an x that a predicative function gives. -/
theorem qnotDiagSecond [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (QF.and (symEx fun y => symCouple y x fun P => R =ₖ P) (R ≠ₖ symPair x x))
      (symEx fun y => QF.and (y ≠ₖ x) (symCouple y x fun P => R =ₖ P))) :=
  qiffTrans (qiffSymm (qex_and_perm _ _)) (q10_11_281 fun θ =>
    have gy := (Arg.isKind (S := S) k).red_p θ
    qiffTrans (QThm.mp (qimpIffTransR (qputCouple gy hx (qextNe (symPair x x)) R)
        (qiffNeg (qiffTrans (QThm.mp gy (qpairEq (QL.t2_08 _) (qput hx) (qput hx)))
          (qiffTrans (QL.t4_3 _ _) (qand_true_left ((Arg.isKind k).reflX hx))))))
      (qiffMp (QL.t5_32 _ _ _))) (QL.t4_3 _ _))
end Second

/-- ✱56·15 `⊢ . D'(x↓) − ι'(x ↓ x) = 2ᵣ ∩ D⃖'ι'x`. PM's Dem. for the members, but as in ✱56·14 R = x ↓ y and R = x ↓ x
    are kept where PM puts D'R = ι'x . ᗡ'R = ι'y and D'R = ι'x . ᗡ'R = ι'x for them. So ∼(R = x ↓ x) is x ≠ y by ✱55·202
    (`qnotDiagFirst`), where PM has ✱4·51, ✱5·61, ✱13·193 and ✱51·23. x has the premise of ✱56·14
    (`not_qthm_star56_15_without_given`). -/
theorem q56_15 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (𝐃ₖ ʻₖ ((x ↓ₖ) : Sym V (.rel (.rel k k) k))) fun κ => symDesc (symFnCouple ιₖ x x) fun ν =>
      symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ −ₖ ν =ₖ 𝟐ᵣₖ ∩ₖ μ) :=
  have hC := Arg.isKind (S := S) (.cls (.rel k k))
  have c := (qrelRelata (S := S) (𝐃ₖ : Sym V (.rel (.cls k) (.rel k k)))).via1 (qrelIota.is hx)
  have e : QThm S ((symDomCls (x ↓ₖ)) −ₖ (symUnit (symPair x x)) =ₖ 𝟐ᵣₖ ∩ₖ symRelCls 𝐃ₖ (symUnit x)) :=
    qsymEqI (qgivenInter _ _) (qgivenInter _ _) fun φ =>
    let R := Arg.app (V := V) (.rel k k) φ
    have gR := (Arg.isKind (S := S) (.rel k k)).red_p φ
    calc (R ∈ₖ (symDomCls (x ↓ₖ)) −ₖ (symUnit (symPair x x)))
        ≡ QF.and (symEx fun y => symCouple x y fun P => R =ₖ P) (R ≠ₖ symPair x x) :=
          qiffTrans (qsym22_32 _ _ R) (qandIffCongr (qiffTrans (qsym33_13 _ R) (q10_11_281 fun _ => q55_122 R x _))
            (qiffNeg (qmemUnit R _)))                                             -- ✱55·22
      _ ≡ symEx (fun y => QF.and (x ≠ₖ y) (symCouple x y fun P => R =ₖ P)) := qnotDiagFirst R hx  -- [✱10·35] ✱55·202
      _ ≡ QF.and (symEx fun z => symEx fun y => QF.and (z ≠ₖ y) (symCouple z y fun P => R =ₖ P))
            (symDomCls R =ₖ symUnit x) := qiffSymm (qpickFirst (G := fun z y => QF.and (z ≠ₖ y)
              (symCouple z y fun P => R =ₖ P)) (fun y => Kind.ext_and (qextNe y) (qextCoupleL y _)) hx
              fun φ θ => qsyl (QL.t3_27 _ _) (qdomOf φ θ x))                -- [✱13·195.✱51·23] [✱11·45]
      _ ≡ (R ∈ₖ 𝟐ᵣₖ ∩ₖ symRelCls 𝐃ₖ (symUnit x)) :=
          qiffSymm (qiffTrans (qsym22_33 _ _ R) (qandIffCongr (q56_11 R) (qmemDomIs gR _)))
                                                                                  -- [✱33·6] [✱56·11.✱22·33]
  QThm.mp (c.eqR (qmapInterR 𝟐ᵣₖ) e) (qiffMpr ((qrelDom.is (qgivenDownL x)).at2 (qrelIota.atCouple hx hx)
    (G := fun κ ν => symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ −ₖ ν =ₖ 𝟐ᵣₖ ∩ₖ μ)
    (fun ν => Kind.ext_desc _ fun _ => (qmapInterL (−ₖν)).ext (Kind.ext_eqL hC _))
    fun κ => Kind.ext_desc _ fun _ => (qmapDiffR κ).ext (Kind.ext_eqL hC _)))
/-- ✱56·151 `⊢ . D'(↓x) − ι'(x ↓ x) = 2ᵣ ∩ ᗡ⃖'ι'x` [Proof as in ✱56·15] With `qnotDiagSecond`. x has the premise of
    ✱56·14 (`not_qthm_star56_151_without_given`). -/
theorem q56_151 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (𝐃ₖ ʻₖ ((↓ₖ x) : Sym V (.rel (.rel k k) k))) fun κ => symDesc (symFnCouple ιₖ x x) fun ν =>
      symDesc (symFnVia ᗡₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ −ₖ ν =ₖ 𝟐ᵣₖ ∩ₖ μ) :=
  have hC := Arg.isKind (S := S) (.cls (.rel k k))
  have c := (qrelRelata (S := S) (ᗡₖ : Sym V (.rel (.cls k) (.rel k k)))).via1 (qrelIota.is hx)
  have e : QThm S ((symDomCls (↓ₖ x)) −ₖ (symUnit (symPair x x)) =ₖ 𝟐ᵣₖ ∩ₖ symRelCls ᗡₖ (symUnit x)) :=
    qsymEqI (qgivenInter _ _) (qgivenInter _ _) fun φ =>
    let R := Arg.app (V := V) (.rel k k) φ
    have gR := (Arg.isKind (S := S) (.rel k k)).red_p φ
    calc (R ∈ₖ (symDomCls (↓ₖ x)) −ₖ (symUnit (symPair x x)))
        ≡ QF.and (symEx fun y => symCouple y x fun P => R =ₖ P) (R ≠ₖ symPair x x) :=
          qiffTrans (qsym22_32 _ _ R) (qandIffCongr (qiffTrans (qsym33_13 _ R) (q10_11_281 fun _ => q55_123 R _ x))
            (qiffNeg (qmemUnit R _)))
      _ ≡ symEx (fun y => QF.and (y ≠ₖ x) (symCouple y x fun P => R =ₖ P)) := qnotDiagSecond R hx
      _ ≡ QF.and (symEx fun z => symEx fun y => QF.and (z ≠ₖ y) (symCouple z y fun P => R =ₖ P))
            (symCdomCls R =ₖ symUnit x) := qiffSymm (qpickSecond (G := fun z y => QF.and (z ≠ₖ y)
              (symCouple z y fun P => R =ₖ P)) (fun z => Kind.ext_and (qextNeR z) (qextCoupleR z _)) hx
              fun φ θ => qsyl (QL.t3_27 _ _) (qcdomOf φ θ x))
      _ ≡ (R ∈ₖ 𝟐ᵣₖ ∩ₖ symRelCls ᗡₖ (symUnit x)) :=
          qiffSymm (qiffTrans (qsym22_33 _ _ R) (qandIffCongr (q56_11 R) (qmemCdomIs gR _)))
  QThm.mp (c.eqR (qmapInterR 𝟐ᵣₖ) e) (qiffMpr ((qrelDom.is (qgivenDownR x)).at2 (qrelIota.atCouple hx hx)
    (G := fun κ ν => symDesc (symFnVia ᗡₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ −ₖ ν =ₖ 𝟐ᵣₖ ∩ₖ μ)
    (fun ν => Kind.ext_desc _ fun _ => (qmapInterL (−ₖν)).ext (Kind.ext_eqL hC _))
    fun κ => Kind.ext_desc _ fun _ => (qmapDiffR κ).ext (Kind.ext_eqL hC _)))

/-- The relation of x ↓ y is a member of 2̇, for x and y that predicative functions give. -/
theorem qpairDot [Reducibility S] {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symPair x y ∈ₖ 𝟐̇ₖ) :=
  have r := (Arg.isKind (S := S) (.rel k l)).reflX (qgivenPair x y)
  have e := QThm.mp r (qiffMpr (qcouple hx hy (Kind.ext_eqR (Arg.isKind (.rel k l)) (symPair x y))))  -- ✱21·2
  QThm.mp (qexOf (G := fun z => symEx fun w => symCouple z w fun P => symPair x y =ₖ P)
      (Kind.ext_ex fun _ => qextCoupleL _ _) hx
      (qexOf (G := fun w => symCouple x w fun P => symPair x y =ₖ P) (qextCoupleR x _) hy e))  -- [✱11·36]
    (qiffMpr (q56_1 _))                                                           -- [✱56·1]
/-- ✱56·16 `⊢ . x ↓ y ∈ 2̇`. PM's Dem., line by line, for the relation (`qpairDot`). x and y have the premise that some
    φ! gives them, which PM does not print (`not_qthm_star56_16_without_given_x`,
    `not_qthm_star56_16_without_given_y`). -/
theorem q56_16 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {y : Sym V l} (hy : QThm S (symGiven y)) :
    QThm S (symCouple x y fun P => P ∈ₖ 𝟐̇ₖ) := QThm.mp (qpairDot hx hy) (qiffMpr (qcouple hx hy (qextMem 𝟐̇ₖ)))

/-- ✱56·17, line (1), for the relation, for x and y that predicative functions give. PM's Dem., line by line. -/
theorem qpairTwoR [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (symPair x y ∈ₖ 𝟐ᵣₖ) (x ≠ₖ y)) :=
  have hK := Arg.isKind (S := S) k
  calc (symPair x y ∈ₖ 𝟐ᵣₖ)
      ≡ symEx (fun z => symEx fun w => QF.and (z ≠ₖ w) (symCouple z w fun P => symPair x y =ₖ P)) := q56_11 _  -- ✱56·11
    _ ≡ symEx (fun z => symEx fun w => QF.and (QF.and (z =ₖ x) (w =ₖ y)) (z ≠ₖ w)) :=
        q10_11_281 fun φ => q10_11_281 fun θ => qiffTrans (QL.t4_3 _ _) (qandCongrL _ (qiffTrans
          (qcouple (hK.red_p φ) (hK.red_p θ) (Kind.ext_eqR (Arg.isKind (.rel k k)) (symPair x y)))
          (qiffTrans (QThm.mp hx (qpairEq (QL.t2_08 _) (qput hy) (qput (hK.red_p θ))))  -- [✱55·202]
            (qandIffCongr (qsym13_16 _ _) (qsym13_16 _ _)))))
    _ ≡ (x ≠ₖ y) := QThm.mp hx (qsym13_22Under (ψ := fun z w => z ≠ₖ w) (.ofExt (qextNe y) fun z => qextNeR z)
          (QL.t2_08 _) (qput hy))                                                 -- [✱13·22] (1)
/-- ✱56·17 `⊢ : x ↓ y ∈ 2ᵣ . ≡ . y ↓ x ∈ 2ᵣ . ≡ . x ≠ y`. PM's Dem., line by line, for the relations (`qpairTwoR`).
    The chain is the product of its two links. x and y have the premise that some φ! gives them, for the implication
    from right to left in the second link (`not_qthm_star56_17_without_given_x`,
    `not_qthm_star56_17_without_given_y`). -/
theorem q56_17 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (QF.and (iff (symCouple x y fun P => P ∈ₖ 𝟐ᵣₖ) (symCouple y x fun P => P ∈ₖ 𝟐ᵣₖ))
      (iff (symCouple y x fun P => P ∈ₖ 𝟐ᵣₖ) (x ≠ₖ y))) :=
  have h1 := qiffTrans (qcouple hx hy (qextMem 𝟐ᵣₖ)) (qpairTwoR hx hy)             -- (1)
  have h2 := qiffTrans (qiffTrans (qcouple hy hx (qextMem 𝟐ᵣₖ)) (qpairTwoR hy hx)) (qiffNeg (qsym13_16 _ _))
                                                                                  -- Similarly (2)
  qandI (qiffTrans h1 (qiffSymm h2)) h2                                           -- (1).(2)

/-- `x ∼∈ α . ≡ . (Bx)''α ⊂ 2ᵣ`, for a relation Bx of couples to things. B preserves identity (`KMap`). If a predicative
    function gives x, Bx belongs to Fx. Membership in (Bx)''α implies that one gives x. For values of the apparent
    variables x and y, Fx y ∈ 2ᵣ . ≡ . y ≠ x. x↓ and ↓x are such, as Bx. If no predicative function gives x, then
    x ∼∈ α, and (Bx)''α has no members. -/
theorem qallTwoR [Reducibility S] {B : Sym V k → Sym V (.rel (.rel k k) k)} {F : Sym V k → Sym V k → Sym V (.rel k k)}
    (hB : ∀ {x}, QThm S (symGiven x) → KRel S (B x) (F x))
    (g : ∀ x (α : Sym V (.cls k)) R, QThm S (imp (R ∈ₖ B x ʻʻₖ α) (symGiven x)))
    (hm : KMap S B)
    (e : ∀ φ θ, QThm S (iff (F (Arg.app k φ) (Arg.app k θ) ∈ₖ 𝟐ᵣₖ) (Arg.app k θ ≠ₖ Arg.app k φ)))
    (x : Sym V k) (α : Sym V (.cls k)) : QThm S (iff (x ∼∈ₖ α) (B x ʻʻₖ α ⊂ₖ 𝟐ᵣₖ)) :=
  have h1 : QThm S (imp (symGiven x) (iff (x ∼∈ₖ α) (B x ʻʻₖ α ⊂ₖ 𝟐ᵣₖ))) :=
    qgivenImp (G := fun x => iff (x ∼∈ₖ α) (B x ʻʻₖ α ⊂ₖ 𝟐ᵣₖ)) (Kind.ext_iff (qextNeg (qextMem α))
      (KMap.ext (KMap.comp (qmapImgL α) hm) (qextSubL 𝟐ᵣₖ)))
    (fun φ => have gx := (Arg.isKind (S := S) k).red_p φ
      calc (Arg.app k φ ∼∈ₖ α)
          ≡ symAll (fun y => imp (y ∈ₖ α) (y ≠ₖ Arg.app k φ)) := qsym13_196 (qextMem α) gx  -- ✱13·196
        _ ≡ symAll (fun y => imp (y ∈ₖ α) (F (Arg.app k φ) y ∈ₖ 𝟐ᵣₖ)) :=
            q10_11_271 fun θ => QThm.mp (qiffSymm (e φ θ)) (QL.t4_85 _ _ _)        -- [✱56·17]
        _ ≡ (B (Arg.app k φ) ʻʻₖ α ⊂ₖ 𝟐ᵣₖ) := qiffSymm ((hB gx).allImg α (qextMem 𝟐ᵣₖ))) x  -- [✱37·61.✱38·12·11]
  have h2 : QThm S (imp (.neg (symGiven x)) (iff (x ∼∈ₖ α) (B x ʻʻₖ α ⊂ₖ 𝟐ᵣₖ))) :=
    qiffUnder (qsyl (q10_11_21 fun _ => qsyl (QThm.mp (g x α _) (QL.t2_16 _ _)) (QL.t2_21 _ _)) (QL.t2_02 _ _))
      (qsyl (QThm.mp (qmemGiven x α) (QL.t2_16 _ _)) (QL.t2_02 _ _))
  QThm.mp (qandI h1 h2) (qiffMp (QL.t4_83 _ _))
/-- ✱56·18 `⊢ : x ∼∈ α . ≡ . x↓''α ⊂ 2ᵣ . ≡ . ↓x''α ⊂ 2ᵣ`. PM's Dem., line by line, if a predicative function gives x;
    if none does, each member of the chain is true (`qallTwoR`). The chain is the product of its two links. Nothing is
    asked of x and α. -/
theorem q56_18 [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (QF.and (iff (x ∼∈ₖ α) ((x ↓ₖ) ʻʻₖ α ⊂ₖ 𝟐ᵣₖ)) (iff ((x ↓ₖ) ʻʻₖ α ⊂ₖ 𝟐ᵣₖ) ((↓ₖ x) ʻʻₖ α ⊂ₖ 𝟐ᵣₖ))) :=
  have g := fun φ => (Arg.isKind (S := S) k).red_p φ
  have h1 : QThm S (iff (x ∼∈ₖ α) ((x ↓ₖ) ʻʻₖ α ⊂ₖ 𝟐ᵣₖ)) := qallTwoR (B := fun x => (x ↓ₖ))
    (F := fun x y => symPair x y) qrelDownL qmemDownLGiven qmapDownL
    (fun φ θ => qiffTrans (qpairTwoR (g φ) (g θ)) (qiffNeg (qsym13_16 _ _))) x α   -- (1)
  have h2 : QThm S (iff (x ∼∈ₖ α) ((↓ₖ x) ʻʻₖ α ⊂ₖ 𝟐ᵣₖ)) := qallTwoR (B := fun x => (↓ₖ x))
    (F := fun x y => symPair y x) qrelDownR qmemDownRGiven qmapDownR (fun φ θ => qpairTwoR (g θ) (g φ)) x α
                                                                                  -- Similarly (2)
  qandI h1 (qiffTrans (qiffSymm h1) h2)                                           -- (1).(2)

section Side
variable (R : Sym V (.rel k k)) (x : Sym V k)
/-- R ∈ x↓''−ι'x . ≡ . (∃y) . x ≠ y . R = x ↓ y: line (2) of the Dem. of ✱56·19, for any R and x. -/
theorem qdownOffL [Reducibility S] : QThm S (iff (symEx fun y => QF.and (x ≠ₖ y) (symCouple x y fun P => R =ₖ P))
    (symDesc (ιₖ ʻₖ x) fun β => R ∈ₖ (x ↓ₖ) ʻʻₖ −ₖβ)) :=
  qiotaIff ((KMap.comp (qmapImg (x ↓ₖ)) qmapCompl).ext (qextMemCls R))
    (QThm.mp (q10_11 fun θ => qsyl (QL.t3_27 _ _) (qsyl (qcoupleGiven x (Arg.app k θ) _) (QL.t3_26 _ _)))
      (qiffMp (q10_23 _ _)))
    (qput (qiffSymm (qiffTrans (qsym37_1 _ _ R) (q10_11_281 fun θ => qandIffCongr  -- [✱38·13]
      (qiffTrans (qsym22_35 _ ((Arg.isKind k).red_p θ)) (qiffNeg (qiffTrans (qmemUnit _ x) (qsym13_16 _ _))))
                                                                                  -- [✱51·15]
      (q55_122 R x _)))))
/-- R ∈ ↓x''−ι'x . ≡ . (∃y) . x ≠ y . R = y ↓ x likewise. -/
theorem qdownOffR [Reducibility S] : QThm S (iff (symEx fun y => QF.and (x ≠ₖ y) (symCouple y x fun P => R =ₖ P))
    (symDesc (ιₖ ʻₖ x) fun β => R ∈ₖ (↓ₖ x) ʻʻₖ −ₖβ)) :=
  qiotaIff ((KMap.comp (qmapImg (↓ₖ x)) qmapCompl).ext (qextMemCls R))
    (QThm.mp (q10_11 fun θ => qsyl (QL.t3_27 _ _) (qsyl (qcoupleGiven (Arg.app k θ) x _) (QL.t3_27 _ _)))
      (qiffMp (q10_23 _ _)))
    (qput (qiffSymm (qiffTrans (qsym37_1 _ _ R) (q10_11_281 fun θ => qandIffCongr
      (qiffTrans (qsym22_35 _ ((Arg.isKind k).red_p θ)) (qiffNeg (qiffTrans (qmemUnit _ x) (qsym13_16 _ _))))
      (q55_123 R _ x)))))
/-- If z ≠ y . R = z ↓ y, for values of the apparent variables z and y, then x ∈ D'R . ≡ . z = x (✱55·15, ✱51·15). -/
theorem qinDomOf [Reducibility S] (φ θ : V k.ty) : QThm S (imp
    (QF.and (Arg.app k φ ≠ₖ Arg.app k θ) (symCouple (Arg.app k φ) (Arg.app k θ) fun P => R =ₖ P))
    (iff (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α) (Arg.app k φ =ₖ x))) :=
  have gz := (Arg.isKind (S := S) k).red_p φ
  have gy := (Arg.isKind (S := S) k).red_p θ
  qsyl (QL.t3_27 _ _) (qimpIffTrans
    (qrelDom.atUnder (qsyl (qeqCoupleGiven R _ _) (QL.t3_26 _ _)) (qextMemCls x))
    (qimpIffTransR (qputCouple gz gy (C := fun P => x ∈ₖ symDomCls P) (qkfunDom.ext (qextMemCls x)) R)
      (qiffTrans (QThm.mp (QThm.mp gy (qpairDom (Arg.app k φ) (QL.t2_08 _))) (qextMemCls x _ _))  -- [✱55·15]
        (qiffTrans (qmemUnit x _) (qsym13_16 _ _)))))                             -- [✱51·15]
/-- If z ≠ y . R = z ↓ y, for values of the apparent variables z and y, then x ∈ ᗡ'R . ≡ . y = x (✱55·15, ✱51·15). -/
theorem qinCdomOf [Reducibility S] (φ θ : V k.ty) : QThm S (imp
    (QF.and (Arg.app k φ ≠ₖ Arg.app k θ) (symCouple (Arg.app k φ) (Arg.app k θ) fun P => R =ₖ P))
    (iff (symDesc (ᗡₖ ʻₖ R) fun α => x ∈ₖ α) (Arg.app k θ =ₖ x))) :=
  have gz := (Arg.isKind (S := S) k).red_p φ
  have gy := (Arg.isKind (S := S) k).red_p θ
  qsyl (QL.t3_27 _ _) (qimpIffTrans
    (qrelCdom.atUnder (qsyl (qeqCoupleGiven R _ _) (QL.t3_26 _ _)) (qextMemCls x))
    (qimpIffTransR (qputCouple gz gy (C := fun P => x ∈ₖ symCdomCls P) (qkfunCdom.ext (qextMemCls x)) R)
      (qiffTrans (QThm.mp (QThm.mp gz (qpairCdom (QL.t2_08 _) (Arg.app k θ))) (qextMemCls x _ _))
        (qiffTrans (qmemUnit x _) (qsym13_16 _ _)))))
/-- ✱56·19 `⊢ : R ∈ 2ᵣ . x ∈ D'R . ≡ . (∃y) . x ≠ y . R = x ↓ y . ≡ . R ∈ x↓''−ι'x`. PM's Dem., line by line, for the
    relations and the classes. The step x ∈ ι'y . ≡ . x = y, for which it cites ✱51·23, is ✱51·15 for the class.
    The chain is the product of its two links; in the last member ι'x has the scope R ∈ x↓''−ι'x. Nothing is asked of
    the letters: each member asserts that some φ! gives them. -/
theorem q56_19 [Reducibility S] :
    QThm S (QF.and
      (iff (QF.and (R ∈ₖ 𝟐ᵣₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α))
        (symEx fun y => QF.and (x ≠ₖ y) (symCouple x y fun P => R =ₖ P)))
      (iff (symEx fun y => QF.and (x ≠ₖ y) (symCouple x y fun P => R =ₖ P))
        (symDesc (ιₖ ʻₖ x) fun β => R ∈ₖ (x ↓ₖ) ʻʻₖ −ₖβ))) :=
  let G : Sym V k → Sym V k → QF V := fun z y => QF.and (z ≠ₖ y) (symCouple z y fun P => R =ₖ P)
  have hG : ∀ y, Kind.Ext S (Arg.el k) fun z => G z y := fun y => Kind.ext_and (qextNe y) (qextCoupleL y _)
  let I : Sym V k → QF V := fun x => iff (QF.and (R ∈ₖ 𝟐ᵣₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => x ∈ₖ α)) (symEx fun y => G x y)
  have h1 : QThm S (imp (symGiven x) (I x)) := qgivenImp (G := I)
    (Kind.ext_iff (Kind.ext_and (Kind.ext_const _) (Kind.ext_desc _ fun _ => qextMem _)) (Kind.ext_ex fun _ => hG _))
    (fun φ => qiffTrans (qandCongrL _ (q56_11 R)) (qpickFirst hG ((Arg.isKind k).red_p φ)  -- ✱56·11.✱11·45
      fun ζ ω => qinDomOf R (Arg.app k φ) ζ ω)) x                                 -- [✱55·15] [✱51·15] [✱13·195] (1)
  qandI (qiffOfBoth (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qmemGiven x _))
    (QThm.mp (q10_11 fun θ => qsyl (QL.t3_27 _ _) (qsyl (qcoupleGiven x (Arg.app k θ) _) (QL.t3_26 _ _)))
      (qiffMp (q10_23 _ _))) h1) (qdownOffL R x)                                  -- (1).(2)
/-- ✱56·191 `⊢ : R ∈ 2ᵣ . x ∈ ᗡ'R . ≡ . (∃y) . x ≠ y . R = y ↓ x . ≡ . R ∈ ↓x''−ι'x` [Proof as in ✱56·19] Nothing is
    asked of the letters. -/
theorem q56_191 [Reducibility S] :
    QThm S (QF.and
      (iff (QF.and (R ∈ₖ 𝟐ᵣₖ) (symDesc (ᗡₖ ʻₖ R) fun α => x ∈ₖ α))
        (symEx fun y => QF.and (x ≠ₖ y) (symCouple y x fun P => R =ₖ P)))
      (iff (symEx fun y => QF.and (x ≠ₖ y) (symCouple y x fun P => R =ₖ P))
        (symDesc (ιₖ ʻₖ x) fun β => R ∈ₖ (↓ₖ x) ʻʻₖ −ₖβ))) :=
  let G : Sym V k → Sym V k → QF V := fun z y => QF.and (z ≠ₖ y) (symCouple z y fun P => R =ₖ P)
  have hG : ∀ z, Kind.Ext S (Arg.el k) (G z) := fun z => Kind.ext_and (qextNeR z) (qextCoupleR z _)
  let I : Sym V k → QF V := fun x => iff (QF.and (R ∈ₖ 𝟐ᵣₖ) (symDesc (ᗡₖ ʻₖ R) fun α => x ∈ₖ α))
    (symEx fun y => QF.and (x ≠ₖ y) (symCouple y x fun P => R =ₖ P))
  have h1 : QThm S (imp (symGiven x) (I x)) := qgivenImp (G := I)
    (Kind.ext_iff (Kind.ext_and (Kind.ext_const _) (Kind.ext_desc _ fun _ => qextMem _))
      (Kind.ext_ex fun _ => Kind.ext_and (qextNe _) (qextCoupleR _ _)))
    (fun φ => qiffTrans (qandCongrL _ (q56_11 R)) (qiffTrans (qpickSecond hG ((Arg.isKind k).red_p φ)
      fun ζ ω => qinCdomOf R (Arg.app k φ) ζ ω) (q10_11_281 fun _ => qandCongrL _ (qiffNeg (qsym13_16 _ _))))) x
  qandI (qiffOfBoth (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qmemGiven x _))
    (QThm.mp (q10_11 fun θ => qsyl (QL.t3_27 _ _) (qsyl (qcoupleGiven (Arg.app k θ) x _) (QL.t3_27 _ _)))
      (qiffMp (q10_23 _ _))) h1) (qdownOffR R x)
end Side

/-! ## ✱56·2 to ✱56·281 -/

/-- ✱56·2 `⊢ :. R ∈ 2̇ . ≡ : (∃x, y) : zRw . ≡_{z,w} . z = x . w = y` [✱55·13 . ✱56·1] With ✱21·43, which the hint
    leaves out. Nothing is asked of R: that zRw . ≡_{z,w} . z = x . w = y asserts ∃̇!R (✱14·123), and so that some φ!
    gives R. -/
theorem q56_2 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (R ∈ₖ 𝟐̇ₖ) (symEx fun x => symEx fun y => symAll fun z => symAll fun w =>
      iff (symHolds z R w) (QF.and (z =ₖ x) (w =ₖ y)))) :=
  qiffTrans (q56_1 R) (q10_11_281 fun φ => q10_11_281 fun θ =>                     -- ✱56·1
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) l θ
    have gx := (Arg.isKind (S := S) k).red_p φ
    have gy := (Arg.isKind (S := S) l).red_p θ
    qiffOfBoth (r := symGiven R) (qsyl (qeqCoupleGiven R x y) (QL.t3_26 _ _))
      (qsyl (qsyl (qiffMp (QThm.mp gx (qsym14_123Under R (QL.t2_08 _) (qput gy)))) (QL.t3_26 _ _)) (qnonemptyRGiven R))
      (qimpIffTrans (qeqCoupleUnder R (qput gx) (qput gy)) (qimpIffTransR
        (qmembersRUnder (QL.t2_08 _) (qput (qgivenPair x y)))
        (q10_11_271 fun _ => q10_11_271 fun _ => qiffIffCongr (QL.t4_2 _) (qpairAt _ x _ y)))))  -- ✱55·13
/-- ✱56·21 `⊢ :. R ∈ 2̇ . ≡ : ∃̇!R : xRy . zRw . ⊃_{x,y,z,w} . x = z . y = w` [✱56·2 . ✱14·124] ✱14·124 is there for zRw
    (`qsym14_124`). Nothing is asked of R. -/
theorem q56_21 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (R ∈ₖ 𝟐̇ₖ) (QF.and (∃̇!ₖ R) (symAll fun x => symAll fun y => symAll fun z => symAll fun w =>
      imp (QF.and (symHolds x R y) (symHolds z R w)) (QF.and (x =ₖ z) (y =ₖ w))))) :=
  qiffTrans (q56_2 R) (qsym14_124 R)                                              -- ✱56·2.✱14·124

/-- ✱56·22 `⊢ . Λ̇ ∼∈ 2̇` [✱56·103 . ✱25·53] ✱25·53 is there as ✱25·51 at Λ̇. -/
theorem q56_22 [Reducibility S] : QThm S ((Λ̇ₖ : Sym V (.rel k l)) ∼∈ₖ 𝟐̇ₖ) :=
  QThm.mp (QThm.mp ((Arg.isKind (.rel k l)).reflX qgivenRNull) (qiffMpr (qsym25_51 qgivenRNull)))  -- ✱25·53
    (QThm.mp (q56_103 Λ̇ₖ) (QL.t2_16 _ _))                                         -- ✱56·103
/-- ✱56·24 `⊢ . ∃!2̇ . ∃!−2̇` [✱56·22·16 . ✱10·24] The proof takes two variables, of types `V k.ty` and `V l.ty`, which the
    formula does not show, for ✱56·16: Lean allows a type with nothing in it. For relations between individuals, no system
    on `emptyModel.den` proves ∃!2̇ (`not_qthm_star56_24_no_individuals`). The proof of ∃!−2̇ does not use the variables,
    and for relations between classes or relations `check_star56_24_classes` proves ∃!2̇ without them. -/
theorem q56_24 [Reducibility S] (x : V k.ty) (y : V l.ty) :
    QThm S (QF.and (∃!ₖ (𝟐̇ₖ : Sym V (.cls (.rel k l)))) (∃!ₖ −ₖ(𝟐̇ₖ : Sym V (.cls (.rel k l))))) :=
  qandI (qexOf (qextMem 𝟐̇ₖ) (qgivenPair _ _) (qpairDot ((Arg.isKind k).red_p x) ((Arg.isKind l).red_p y)))  -- ✱56·16
    (qexOf (qextMem (−ₖ𝟐̇ₖ)) qgivenRNull (QThm.mp q56_22 (qiffMpr (qsym22_35 𝟐̇ₖ qgivenRNull))))  -- ✱56·22.✱10·24
/-- ✱56·25 `⊢ . 2̇ ≠ Λ ∩ Rel . 2̇ ≠ V ∩ Rel` [✱56·24 . ✱24·54·17] Λ ∩ Rel and V ∩ Rel are Λ and V, since every R in
    question is a relation. The proof takes the variables of ✱56·24. -/
theorem q56_25 [Reducibility S] (x : V k.ty) (y : V l.ty) :
    QThm S (QF.and ((𝟐̇ₖ : Sym V (.cls (.rel k l))) ≠ₖ Λₖ ∩ₖ 𝐑𝐞𝐥ₖ) ((𝟐̇ₖ : Sym V (.cls (.rel k l))) ≠ₖ 𝐕ₖ ∩ₖ 𝐑𝐞𝐥ₖ)) :=
  have hK := Arg.isKind (S := S) (.cls (.rel k l))
  have t : ∀ {κ : Sym V (.cls (.rel k l))}, QThm S (symGiven κ) → QThm S (𝟐̇ₖ ≠ₖ κ) → QThm S (𝟐̇ₖ ≠ₖ κ ∩ₖ 𝐑𝐞𝐥ₖ) :=
    fun {κ} hκ h => QThm.mp h (qiffMpr (qiffNeg (QThm.mp (qsymEqI (qgivenInter _ _) hκ fun φ =>
      qiffTrans (qsym22_33 κ 𝐑𝐞𝐥ₖ _) (qiffSymm (QThm.mp (QThm.mp ((Arg.isKind (.rel k l)).red_p φ)
        (qiffMpr (qsym21_4 _))) (QL.t4_73 _ _)))) (hK.congrR _ _ 𝟐̇ₖ))))
  have h := q56_24 (S := S) x y                                                   -- ✱56·24
  qandI (t qgivenNull (QThm.mp (QThm.mp h (QL.t3_26 _ _))
      (qiffMp (QThm.mp qgivenDotTwo (qsym24_54Under (QL.t2_08 _))))))
    (t qgivenUniv (QThm.mp (QThm.mp (QThm.mp h (QL.t3_27 _ _)) (qiffMp (QThm.mp (Arg.given_of_ext (qextCompl 𝟐̇ₖ))
      (qsym24_54Under (QL.t2_08 _))))) (qiffMpr (qiffNeg (qsym24_17 qgivenDotTwo)))))  -- ✱24·54·17

/-- R ∈ 2̇ ∪ ι'Λ̇ . ≡ : R ∈ 2̇ . ∨ . R = Λ̇ (✱51·236), for any R. -/
theorem qmemDotNull [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun κ => R ∈ₖ 𝟐̇ₖ ∪ₖ κ) (.or (R ∈ₖ 𝟐̇ₖ) (R =ₖ Λ̇ₖ))) :=
  qiffTrans ((qrelIota.is qgivenRNull).at ((qmapUnionR 𝟐̇ₖ).ext (qextMemCls R)))
    (qiffTrans (qsym22_34 𝟐̇ₖ _ R) (qorIffCongr (QL.t4_2 _) (qmemUnit R Λ̇ₖ)))
/-- ✱56·26 `⊢ :. R ∈ 2̇ ∪ ι'Λ̇ . ≡ : xRy . zRw . ⊃_{x,y,z,w} . x = z . y = w`, "the analogue of ✱52·4" (p. 399). PM's
    Dem., line by line; ι'Λ̇ has the scope R ∈ 2̇ ∪ ι'Λ̇. R has the premise that some φ! gives it, which PM does not
    print; it is for the implication from right to left (`not_qthm_star56_26_without_given`). -/
theorem q56_26 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun κ => R ∈ₖ 𝟐̇ₖ ∪ₖ κ)
      (symAll fun x => symAll fun y => symAll fun z => symAll fun w =>
        imp (QF.and (symHolds x R y) (symHolds z R w)) (QF.and (x =ₖ z) (y =ₖ w)))) :=
  let U : QF V := symAll fun x => symAll fun y => symAll fun z => symAll fun w =>
    imp (QF.and (symHolds x R y) (symHolds z R w)) (QF.and (x =ₖ z) (y =ₖ w))
  have h3 : QThm S (imp (.neg (∃̇!ₖ R)) U) := q10_11_21 fun φ => q10_11_21 fun θ => q10_11_21 fun ζ => q10_11_21 fun ω =>
    qsyl (qcomp (qsyl (QThm.mp (qexHolds R (Arg.app k φ) (Arg.app l θ)) (QL.t2_16 _ _)) (QL.t2_21 _ _))
        (qsyl (QThm.mp (qexHolds R (Arg.app k ζ) (Arg.app l ω)) (QL.t2_16 _ _)) (QL.t2_21 _ _)))
      (QL.t3_47 _ _ _ _)                                             -- ✱11·36.Transp [✱2·21] [✱3·47] (2).✱11·11·3 (3)
  calc symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) (fun κ => R ∈ₖ 𝟐̇ₖ ∪ₖ κ)
      ≡ .or (R ∈ₖ 𝟐̇ₖ) (R =ₖ Λ̇ₖ) := qmemDotNull R                                   -- ✱51·236
    _ ≡ .or (QF.and U (∃̇!ₖ R)) (.neg (∃̇!ₖ R)) := qorIffCongr (qiffTrans (q56_21 R) (QL.t4_3 _ _))
          (qiffSymm (qsym25_51 hR))                                               -- [✱25·51] [✱56·21]
    _ ≡ .or U (.neg (∃̇!ₖ R)) := QL.t5_62 _ _                                       -- [✱5·62] (1)
    _ ≡ U := qiffTrans (QL.t4_31 _ _) (qiffSymm (QThm.mp h3 (qiffMp (QL.t4_72 _ _))))  -- (1).(3).✱4·72

/-- ✱56·261 `⊢ :: R ∈ 2̇ . ⊃ :. S ⪽ R . ≡ : S = Λ̇ . ∨ . S = R`. PM's Dem., line by line, for the relations. PM's S is
    `T`. The print has "S = Λ" in the statement, where the Dem. has Λ̇, which is followed here. S has the premise that
    some φ! gives it, for the implication from left to right (`not_qthm_star56_261_without_given`). Nothing is asked
    of R. -/
theorem q56_261 [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)} (hT : QThm S (symGiven T)) :
    QThm S (imp (R ∈ₖ 𝟐̇ₖ) (iff (T ⪽ₖ R) (.or (T =ₖ Λ̇ₖ) (T =ₖ R)))) :=
  qdotElim (C := fun R => iff (T ⪽ₖ R) (.or (T =ₖ Λ̇ₖ) (T =ₖ R))) (Kind.ext_iff (qextRSubR T)
      (qextOr (Kind.ext_const _) (Kind.ext_eqR (Arg.isKind (.rel k l)) T)))
    (fun φ θ => qsubPair hT ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) R   -- ✱55·341 (1) (1).✱11·11·35.✱56·1
/-- ✱56·262 `⊢ :. R ∈ 2̇ . ⊃ : S ⪽ R . ∃̇!S . ≡ . S = R`. PM's Dem., line by line, for an S that some φ! gives. PM's S
    is `T`. Nothing is asked of the letters: each member of the equivalence asserts that some φ! gives S. -/
theorem q56_262 [Reducibility S] (R T : Sym V (.rel k l)) :
    QThm S (imp (R ∈ₖ 𝟐̇ₖ) (iff (QF.and (T ⪽ₖ R) (∃̇!ₖ T)) (T =ₖ R))) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  let G : Sym V (.rel k l) → QF V := fun T => imp (R ∈ₖ 𝟐̇ₖ) (iff (QF.and (T ⪽ₖ R) (∃̇!ₖ T)) (T =ₖ R))
  have h : ∀ φ, QThm S (G (Arg.app (.rel k l) φ)) := fun φ =>
    let T := Arg.app (V := V) (.rel k l) φ
    have gT := hK.red_p φ
    have h1 : QThm S (imp (R ∈ₖ 𝟐̇ₖ) (imp (T =ₖ R) (T ≠ₖ Λ̇ₖ))) :=                 -- ✱56·22 (1)
      have a : QThm S (imp (QF.and (R ∈ₖ 𝟐̇ₖ) (T =ₖ R)) (T ∈ₖ 𝟐̇ₖ)) :=
        qmprIff (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qextMem 𝟐̇ₖ T R))
      have b : QThm S (imp (T ∈ₖ 𝟐̇ₖ) (T ≠ₖ Λ̇ₖ)) := QThm.mp (qsyl (qmpIff (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _)
        (qextMem 𝟐̇ₖ T Λ̇ₖ))) (QThm.mp q56_22 (QL.t2_21 _ (.neg (T =ₖ Λ̇ₖ))))) (QL.t3_3 _ _ _)
        |> fun c => qsyl c (QL.t2_01 _)
      QThm.mp (qsyl a b) (QL.t3_3 _ _ _)
    have h2 : QThm S (imp (R ∈ₖ 𝟐̇ₖ) (iff (QF.and (T ⪽ₖ R) (T ≠ₖ Λ̇ₖ)) (T =ₖ R))) :=
      qsyl (qcomp h1 (q56_261 R gT)) (QL.t5_75 _ _ _)                              -- (1).✱5·75.✱56·261 (2)
    qimpIffTransL (qandCongrR _ (QThm.mp gT (qsym25_54Under (QL.t2_08 _)))) h2     -- (2).✱25·54
  have hG : Kind.Ext S (Arg.el (.rel k l)) G := Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff
    (Kind.ext_and (qextRSubL R) qextRNonempty) (Kind.ext_eqL hK R))
  qiffOfBothH (qsyl (QL.t3_27 _ _) (qnonemptyRGiven T)) (qeqGivenL T R) (qgivenImp hG h T)

section Product
variable (R T : Sym V (.rel k l))
/-- ✱56·27 `⊢ :. R ∈ 2̇ . ⊃ : ∃̇!R ∩̇ S . ≡ . R ∩̇ S ∈ 2̇`. PM's Dem., for the relations. Of its first equivalence, ∃̇!R ∩̇ S
    . ≡ . R ∩̇ S = R, only the implication from left to right is taken; the converse of the conclusion is had from
    ✱56·103, as in the Dem. PM's S is `T`. Nothing is asked of the letters. -/
theorem q56_27 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟐̇ₖ) (iff (∃̇!ₖ R ∩̇ₖ T) (R ∩̇ₖ T ∈ₖ 𝟐̇ₖ))) :=
  qdotElim (C := fun R => iff (∃̇!ₖ R ∩̇ₖ T) (R ∩̇ₖ T ∈ₖ 𝟐̇ₖ))
    (Kind.ext_iff ((qmapRInterL T).ext qextRNonempty) ((qmapRInterL T).ext (qextMem 𝟐̇ₖ)))
    (fun φ θ =>
      let P := symPair (Arg.app (V := V) k φ) (Arg.app (V := V) l θ)
      have gx := (Arg.isKind (S := S) k).red_p φ
      have gy := (Arg.isKind (S := S) l).red_p θ
      have s : QThm S (P ∩̇ₖ T ⪽ₖ P) := q10_11 fun _ => q10_11 fun _ => qsyl (qiffMp (qsym23_33 P T _ _)) (QL.t3_26 _ _)
                                                                                  -- ✱23·43
      have e : QThm S (imp (∃̇!ₖ P ∩̇ₖ T) (P ∩̇ₖ T =ₖ P)) := qsyl (qcomp (QL.t2_08 _) (qput s)) (qiffMp
        (QThm.mp (qgivenRInter P T) (qpairNonempty (QL.t2_08 _) (qput gx) (qput gy))))  -- ✱55·34
      qiffI (qmprIff (qput (qpairDot gx gy)) (qsyl e (qextMem 𝟐̇ₖ _ _)))            -- [✱56·16] (1)
        (q56_103 _)) R                                                            -- ✱56·103 (2) (3).✱11·11·35.✱56·1
/-- ✱56·28 `⊢ :. R ∈ 2̇ . ⊃ : ∃̇!R ∩̇ S . ≡ . R ⪽ S . ≡ . R ∩̇ S = R`. PM's Dem., line by line, for the relations. PM's S
    is `T`. The chain is the product of its two links. Nothing is asked of the letters. -/
theorem q56_28 [Reducibility S] : QThm S (imp (R ∈ₖ 𝟐̇ₖ)
    (QF.and (iff (∃̇!ₖ R ∩̇ₖ T) (R ⪽ₖ T)) (iff (R ⪽ₖ T) (R ∩̇ₖ T =ₖ R)))) :=
  have e : Kind.Ext S (Arg.el (.rel k l)) fun R => R ∩̇ₖ T =ₖ R := fun R R' =>
    qeqBoth (qmapRInterL T R R') (QL.t2_08 _)
  qdotElim (C := fun R => QF.and (iff (∃̇!ₖ R ∩̇ₖ T) (R ⪽ₖ T)) (iff (R ⪽ₖ T) (R ∩̇ₖ T =ₖ R)))
    (Kind.ext_and (Kind.ext_iff ((qmapRInterL T).ext qextRNonempty) (qextRSubL T)) (Kind.ext_iff (qextRSubL T) e))
    (fun φ θ =>
      have gx := (Arg.isKind (S := S) k).red_p φ
      have gy := (Arg.isKind (S := S) l).red_p θ
      qandI (qiffTrans (QThm.mp gx (qpairMeet (QL.t2_08 _) (qput gy) T))
          (qiffSymm (QThm.mp gx (qpairSub (QL.t2_08 _) (qput gy) T))))             -- ✱55·3 (1)
        (QThm.mp (qgivenPair _ _) (qsym23_621 T (QL.t2_08 _)))) R                  -- [✱23·621] (2)
end Product
/-- ✱56·281 `⊢ :. R ∈ 2ᵣ . ⊃ : ∃̇!R ∩̇ S . ≡ . R ⪽ S . ≡ . R ∩̇ S = R . ≡ . R ∩̇ S ∈ 2ᵣ`. PM's Dem., line by line. PM's
    S is `T`. The chain is the product of its three links, grouped from the left. Nothing is asked of the letters. -/
theorem q56_281 [Reducibility S] (R T : Sym V (.rel k k)) : QThm S (imp (R ∈ₖ 𝟐ᵣₖ)
    (QF.and (QF.and (iff (∃̇!ₖ R ∩̇ₖ T) (R ⪽ₖ T)) (iff (R ⪽ₖ T) (R ∩̇ₖ T =ₖ R)))
      (iff (R ∩̇ₖ T =ₖ R) (R ∩̇ₖ T ∈ₖ 𝟐ᵣₖ)))) :=
  let H : QF V := R ∈ₖ 𝟐ᵣₖ
  have h1 := qsyl (qtwoRDot R) (q56_28 R T)                                       -- ✱56·121 [✱56·28] (1)
  have l := qimpIffTrans (qsyl h1 (QL.t3_26 _ _)) (qsyl h1 (QL.t3_27 _ _))         -- ∃̇!R ∩̇ S . ≡ . R ∩̇ S = R
  have a : QThm S (imp H (imp (R ∩̇ₖ T =ₖ R) (R ∩̇ₖ T ∈ₖ 𝟐ᵣₖ))) :=
    QThm.mp (qmprIff (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qextMem 𝟐ᵣₖ _ R))) (QL.t3_3 _ _ _)  -- ✱13·13
  have h2 : QThm S (imp H (imp (∃̇!ₖ R ∩̇ₖ T) (R ∩̇ₖ T ∈ₖ 𝟐ᵣₖ))) := qimpImpTrans (qsyl l (QL.t3_26 _ _)) a  -- [(1)] (2)
  have h4 : QThm S (imp H (iff (∃̇!ₖ R ∩̇ₖ T) (R ∩̇ₖ T ∈ₖ 𝟐ᵣₖ))) := qiffUnder h2 (qput (q56_122 _))  -- ✱56·122 (3) (4)
  qcomp h1 (qimpIffTrans (qimpIffSymm l) h4)                                      -- (1).(4)

/-! ## ✱56·29 to ✱56·34 -/

/-- ✱56·29 `⊢ :: P, Q ∈ 2̇ . ⊃ :. P ⪽ Q ⊍ R . ≡ : P = Q . ∨ . P ⪽ R`. PM generalizes the implication from left to right
    first in P and then in Q, and adds the converse for any P and Q at the end. Here both implications are proved for the
    relations of two couples, and the equivalence is then generalized, first in Q and then in P (`qdotElim2`). The first
    line is ✱55·51 with z(x ↓ y)w for x(z ↓ w)y (✱55·31). Nothing is asked of the letters. -/
theorem q56_29 [Reducibility S] (P Q R : Sym V (.rel k l)) : QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ))
    (iff (P ⪽ₖ Q ⊍ₖ R) (.or (P =ₖ Q) (P ⪽ₖ R)))) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  let C : Sym V (.rel k l) → Sym V (.rel k l) → QF V := fun P Q => iff (P ⪽ₖ Q ⊍ₖ R) (.or (P =ₖ Q) (P ⪽ₖ R))
  qdotElim2 (C := C)
    (fun Q => Kind.ext_iff (qextRSubL _) (qextOr (Kind.ext_eqL hK Q) (qextRSubL R)))
    (fun P => Kind.ext_iff ((qmapRUnionL R).ext (qextRSubR P)) (qextOr (Kind.ext_eqR hK P) (Kind.ext_const _)))
    (fun φ θ ζ ω =>
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) l θ
      let z := Arg.app (V := V) k ζ
      let w := Arg.app (V := V) l ω
      have gx := (Arg.isKind (S := S) k).red_p φ
      have gy := (Arg.isKind (S := S) l).red_p θ
      have gz := (Arg.isKind (S := S) k).red_p ζ
      have gw := (Arg.isKind (S := S) l).red_p ω
      have e : QThm S (iff (symHolds z (symPair x y) w) (symPair x y =ₖ symPair z w)) := qiffTrans (qpairAt z x w y)
        (qiffTrans (qandIffCongr (qsym13_16 _ _) (qsym13_16 _ _))
          (qiffSymm (QThm.mp gx (qpairEq (QL.t2_08 _) (qput gy) (qput gw)))))      -- ✱55·31
      have h1 : QThm S (imp (symPair x y ⪽ₖ symPair z w ⊍ₖ R) (.or (symPair x y =ₖ symPair z w) (symPair x y ⪽ₖ R))) :=
        qsyl (qiffMpr (qcouple gz gw ((qmapRUnionL R).ext (qextRSubR (symPair x y)))))
          (qsyl (q55_51 (symPair x y) z w R) (qiffMp (qorIffCongr e (QL.t4_2 _))))  -- ✱55·51 [✱55·31] (1)
      have h5 : QThm S (imp (.or (symPair x y =ₖ symPair z w) (symPair x y ⪽ₖ R)) (symPair x y ⪽ₖ symPair z w ⊍ₖ R)) :=
        have s := qsym23_58 (S := S) (symPair z w) R
        QThm.mp (qandI (qmprIff (qput (QThm.mp s (QL.t3_26 _ _))) (qextRSubL _ _ _))
          (qsyl (qcomp (QL.t2_08 _) (qput (QThm.mp s (QL.t3_27 _ _)))) (qsym23_44 _ R _))) (QL.t3_44 _ _ _)
                                                                                  -- ✱23·58·61 (5)
      qiffI h1 h5) P Q                                                            -- (1).✱13·12 (2) (3) (4).Imp.(5)
/-- ✱56·3 `⊢ :. P, Q ∈ 2̇ . ⊃ : P ⪽ Q . ≡ . P = Q . ≡ . ∃̇!P ∩̇ Q`. PM's Dem., line by line, for the relations. The chain
    is the product of its two links. Nothing is asked of the letters. -/
theorem q56_3 [Reducibility S] (P Q : Sym V (.rel k l)) : QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ))
    (QF.and (iff (P ⪽ₖ Q) (P =ₖ Q)) (iff (P =ₖ Q) (∃̇!ₖ P ∩̇ₖ Q)))) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  let C : Sym V (.rel k l) → Sym V (.rel k l) → QF V := fun P Q =>
    QF.and (iff (P ⪽ₖ Q) (P =ₖ Q)) (iff (P =ₖ Q) (∃̇!ₖ P ∩̇ₖ Q))
  qdotElim2 (C := C)
    (fun Q => Kind.ext_and (Kind.ext_iff (qextRSubL Q) (Kind.ext_eqL hK Q))
      (Kind.ext_iff (Kind.ext_eqL hK Q) ((qmapRInterL Q).ext qextRNonempty)))
    (fun P => Kind.ext_and (Kind.ext_iff (qextRSubR P) (Kind.ext_eqR hK P))
      (Kind.ext_iff (Kind.ext_eqR hK P) ((qmapRInterR P).ext qextRNonempty)))
    (fun φ θ ζ ω =>
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) l θ
      let z := Arg.app (V := V) k ζ
      let w := Arg.app (V := V) l ω
      have gx := (Arg.isKind (S := S) k).red_p φ
      have gy := (Arg.isKind (S := S) l).red_p θ
      have e : QThm S (iff (symHolds x (symPair z w) y) (symPair x y =ₖ symPair z w)) := qiffTrans (qpairAt x z y w)
        (qiffSymm (QThm.mp gx (qpairEq (QL.t2_08 _) (qput gy) (qput ((Arg.isKind l).red_p ω)))))
      qandI (qiffTrans (QThm.mp gx (qpairSub (QL.t2_08 _) (qput gy) (symPair z w))) e)
        (qiffSymm (qiffTrans (QThm.mp gx (qpairMeet (QL.t2_08 _) (qput gy) (symPair z w))) e))) P Q  -- ✱55·3·31 (1)
                                                                                  -- (1).✱13·12 (2) (2).✱11·11·35.✱56·1
/-- ✱56·31 `⊢ :. P, Q ∈ 2̇ . ⊃ : P ≠ Q . ≡ . P ∩̇ Q = Λ̇` [✱56·3 . Transp] With ✱25·51. Nothing is asked of the letters. -/
theorem q56_31 [Reducibility S] (P Q : Sym V (.rel k l)) :
    QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)) (iff (P ≠ₖ Q) (P ∩̇ₖ Q =ₖ Λ̇ₖ))) :=
  qimpIffTransR (qnegUnder (qsyl (q56_3 P Q) (QL.t3_27 _ _))) (qsym25_51 (qgivenRInter P Q))  -- ✱56·3.Transp
/-- ✱56·32 `⊢ : P ∈ 2̇ . ⊃ . P ∩̇ Q ∈ 2̇ ∪ ι'Λ̇`. PM's Dem., line by line; ι'Λ̇ has the scope P ∩̇ Q ∈ 2̇ ∪ ι'Λ̇. Nothing
    is asked of the letters. -/
theorem q56_32 [Reducibility S] (P Q : Sym V (.rel k l)) : QThm S (imp (P ∈ₖ 𝟐̇ₖ)
    (symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun κ => P ∩̇ₖ Q ∈ₖ 𝟐̇ₖ ∪ₖ κ)) :=
  qsyl (qimpImpTrans (qput (qiffMp (qiffTrans (qiffNeg (qiffSymm (qsym25_51 (qgivenRInter P Q))))
        (qiffSymm (QL.t4_13 _))))) (qsyl (q56_27 P Q) (QL.t3_26 _ _)))                                         -- ✱56·27
    (qsyl (QL.t2_54 _ _) (qsyl (qiffMp (QL.t4_31 _ _)) (qiffMpr (qmemDotNull (P ∩̇ₖ Q)))))    -- [✱2·54.✱25·54] [✱51·236]
/-- ✱56·33 `⊢ :: P, Q ∈ 2̇ . ⊃ :. R ⪽ P ⊍ Q . ≡ : R = Λ̇ . ∨ . R = P . ∨ . R = Q . ∨ . R = P ⊍ Q`. PM's Dem., line by
    line, for the relations. The sum of four is grouped from the left. R has the premise that some φ! gives it, which
    PM does not print; it is for the implication from left to right (`not_qthm_star56_33_without_given`). Nothing is
    asked of P and Q. -/
theorem q56_33 [Reducibility S] (P Q : Sym V (.rel k l)) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)) (iff (R ⪽ₖ P ⊍ₖ Q)
      (.or (.or (.or (R =ₖ Λ̇ₖ) (R =ₖ P)) (R =ₖ Q)) (R =ₖ P ⊍ₖ Q)))) :=
  have e := Kind.ext_eqR (Arg.isKind (S := S) (.rel k l)) R
  qdotElim2 (C := fun P Q => iff (R ⪽ₖ P ⊍ₖ Q) (.or (.or (.or (R =ₖ Λ̇ₖ) (R =ₖ P)) (R =ₖ Q)) (R =ₖ P ⊍ₖ Q)))
    (fun Q => Kind.ext_iff ((qmapRUnionL Q).ext (qextRSubR R)) (qextOr (qextOr (qextOr (Kind.ext_const _) e)
      (Kind.ext_const _)) ((qmapRUnionL Q).ext e)))
    (fun P => Kind.ext_iff ((qmapRUnionR P).ext (qextRSubR R)) (qextOr (qextOr (Kind.ext_const _) e)
      ((qmapRUnionR P).ext e)))
    (fun φ θ ζ ω => qsubPairs hR ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ) ((Arg.isKind k).red_p ζ)
      ((Arg.isKind l).red_p ω)) P Q                                          -- ✱55·5.✱13·12 (1) (1).✱11·11·35.✱56·1
/-- ✱56·34 `⊢ :: P, Q ∈ 2̇ . P ≠ Q . ⊃ :. R ⪽ P ⊍ Q . ∃̇!R . R ≠ P ⊍ Q . ≡ : R = P . ∨ . R = Q`. PM's Dem., line by
    line, for an R that some φ! gives. Products of three are grouped from the left. Nothing is asked of the letters:
    each member of the equivalence asserts that some φ! gives R. -/
theorem q56_34 [Reducibility S] (P Q R : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)) (P ≠ₖ Q))
      (iff (QF.and (QF.and (R ⪽ₖ P ⊍ₖ Q) (∃̇!ₖ R)) (R ≠ₖ P ⊍ₖ Q)) (.or (R =ₖ P) (R =ₖ Q)))) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  let D : QF V := QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)
  let G : Sym V (.rel k l) → QF V := fun R => imp (QF.and D (P ≠ₖ Q))
    (iff (QF.and (QF.and (R ⪽ₖ P ⊍ₖ Q) (∃̇!ₖ R)) (R ≠ₖ P ⊍ₖ Q)) (.or (R =ₖ P) (R =ₖ Q)))
  have hG : Kind.Ext S (Arg.el (.rel k l)) G := Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (Kind.ext_and
    (Kind.ext_and (qextRSubL _) qextRNonempty) (qextNe _)) (qextOr (Kind.ext_eqL hK P) (Kind.ext_eqL hK Q)))
  have gP : QThm S (imp D (symGiven P)) := qsyl (QL.t3_26 _ _) (qmemGiven P _)
  have gQ : QThm S (imp D (symGiven Q)) := qsyl (QL.t3_27 _ _) (qmemGiven Q _)
  -- P ⊍ Q is neither P nor Q
  have nP : QThm S (imp (QF.and D (P ≠ₖ Q)) (P ⊍ₖ Q ≠ₖ P)) :=
    have a : QThm S (imp D (iff (P ⊍ₖ Q =ₖ P) (P =ₖ Q))) := qimpIffTrans
      (qimpIffTransL (QThm.mp (qsym23_57 P Q) (hK.congrL _ _ P)) (qimpIffSymm (qsym23_62 Q gP)))  -- ✱23·62
      (qimpIffTransR (qsyl (qsyl (QL.t3_22 _ _) (q56_3 Q P)) (QL.t3_26 _ _)) (qsym13_16 Q P))  -- [✱56·3]
    qsyl (qandMono (qsyl (qnegUnder a) (QL.t3_27 _ _)) (QL.t2_08 _)) (qsyl (QL.t3_22 _ _) (QL.t3_35 _ _))  -- [Transp]
  have nQ : QThm S (imp (QF.and D (P ≠ₖ Q)) (P ⊍ₖ Q ≠ₖ Q)) :=
    have a : QThm S (imp D (iff (P ⊍ₖ Q =ₖ Q) (P =ₖ Q))) := qimpIffTrans (qimpIffSymm (qsym23_62 P gQ))
      (qsyl (q56_3 P Q) (QL.t3_26 _ _))
    qsyl (qandMono (qsyl (qnegUnder a) (QL.t3_27 _ _)) (QL.t2_08 _)) (qsyl (QL.t3_22 _ _) (QL.t3_35 _ _))
  have h : ∀ φ, QThm S (G (Arg.app (.rel k l) φ)) := fun φ =>
    let R := Arg.app (V := V) (.rel k l) φ
    have gR := hK.red_p φ
    have n := QThm.mp gR (qsym25_54Under (S := S) (R := R) (QL.t2_08 _))
    have o : ∀ {Z : Sym V (.rel k l)}, QThm S (imp D (∃̇!ₖ Z)) → QThm S (imp D (imp (R =ₖ Z) (R ≠ₖ Λ̇ₖ))) := fun {Z} e =>
      QThm.mp (qsyl (qmprIff (qsyl (QL.t3_26 _ _) e) (qsyl (QL.t3_27 _ _) (qextRNonempty R Z))) (qiffMp n))
        (QL.t3_3 _ _ _)
    have eP : QThm S (imp D (∃̇!ₖ P)) := qsyl (QL.t3_26 _ _) (q56_103 P)            -- ✱56·103
    have eQ : QThm S (imp D (∃̇!ₖ Q)) := qsyl (QL.t3_27 _ _) (q56_103 Q)
    have eS : QThm S (imp D (∃̇!ₖ P ⊍ₖ Q)) := qsyl eP (q10_11_28 fun _ => q10_11_28 fun _ =>
      qsyl (QL.t2_2 _ _) (qiffMpr (qsym23_34 P Q _ _)))
    have h1 : QThm S (imp D (iff (QF.and (R ⪽ₖ P ⊍ₖ Q) (∃̇!ₖ R)) (.or (.or (R =ₖ P) (R =ₖ Q)) (R =ₖ P ⊍ₖ Q)))) :=
      qimpIffTransL (qandCongrR _ n) (qsyl (qcomp (qsyl (qcomp (qsyl (qcomp (o eP) (o eQ)) (QL.t3_44 _ _ _)) (o eS))
        (QL.t3_44 _ _ _)) (qimpIffTransR (q56_33 P Q gR) (qorFirst _ _ _ _))) (QL.t5_75 _ _ _))
                                                                                  -- ✱56·33·103.✱5·75.✱25·54 (1)
    have t : ∀ {Z : Sym V (.rel k l)}, QThm S (imp (QF.and D (P ≠ₖ Q)) (P ⊍ₖ Q ≠ₖ Z)) →
        QThm S (imp (QF.and D (P ≠ₖ Q)) (imp (R =ₖ Z) (R ≠ₖ P ⊍ₖ Q))) := fun {Z} e =>
      QThm.mp (qmprIff (qsyl (QL.t3_26 _ _) (qsyl e (qiffMp (qiffNeg (qsym13_16 _ _)))))
        (qsyl (QL.t3_27 _ _) (qextNe (P ⊍ₖ Q) R Z))) (QL.t3_3 _ _ _)              -- [✱13·181]
    have h4 := qsyl (qcomp (t nP) (t nQ)) (QL.t3_44 _ _ _)                         -- (2) (3) (4)
    qsyl (qcomp h4 (qimpIffTransR (qsyl (QL.t3_26 _ _) h1) (QL.t4_31 _ _))) (QL.t5_75 _ _ _)  -- (1).(4).✱5·75
  qiffOfBothH (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qnonemptyRGiven R)))
    (QThm.mp (qandI (qeqGivenL R P) (qeqGivenL R Q)) (QL.t3_44 _ _ _)) (qgivenImp hG h R)

/-! ## ✱56·35 to ✱56·4 -/

section Field
variable (R : Sym V (.rel k k))
/-- C'R ∈ 2 . ≡ . (∃x, y) . x ≠ y . C'R = ι'x ∪ ι'y (✱54·101), for any R: each member asserts that some φ! gives it. -/
theorem qfieldTwo [Reducibility S] : QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ 𝟐ₖ)
    (symEx fun x => symEx fun y => QF.and (x ≠ₖ y)
      (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qiffOfBoth (r := symGiven R) (qfieldGiven R _) (QThm.mp (q11_11 fun _ _ => qsyl (QL.t3_27 _ _) (qfieldGiven R _))
      (qiffMp (q11_35 _ _)))
    (qimpIffTrans (qrelField.atUnder (QL.t2_08 _) (qextMem 𝟐ₖ)) (qimpIffTransL (q54_101 (symFldCls R))
      (Kind.qimpEx fun _ => Kind.qimpEx fun _ => Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qimpIffSymm
        (qrelField.atUnder (QL.t2_08 _) (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))))))
/-- ✱56·35 `⊢ : C'R ∈ 2 . R ∩̇ R̆ = Λ̇ . ⊃ . R ∈ 2ᵣ`. PM's Dem., line by line. Nothing is asked of R: C'R ∈ 2 asserts
    that some φ! gives it. -/
theorem q56_35 [Reducibility S] :
    QThm S (imp (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ 𝟐ₖ) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ)) (R ∈ₖ 𝟐ᵣₖ)) :=
  let M : QF V := R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ
  let F : Sym V k → Sym V k → QF V := fun x y =>
    symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ
  have h1 : ∀ φ θ, QThm S (imp (QF.and M (QF.and (Arg.app k φ ≠ₖ Arg.app k θ) (F (Arg.app k φ) (Arg.app k θ))))
      (R ∈ₖ 𝟐ᵣₖ)) := fun φ θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) k θ
    have gx := (Arg.isKind (S := S) k).red_p φ
    have gy := (Arg.isKind (S := S) k).red_p θ
    have ne : QThm S (imp (QF.and M (QF.and (x ≠ₖ y) (F x y))) (x ≠ₖ y)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have a := qmpIff (qcomp (qsyl (QL.t3_27 M _) (QL.t3_27 (x ≠ₖ y) (F x y))) (QL.t3_26 _ _))
      (qsyl ne (q55_54 R x y))                                                    -- ✱55·54
    have t := q56_17 (S := S) gx gy
    have v : ∀ {u v : Sym V k}, QThm S (symGiven u) → QThm S (symGiven v) →
        QThm S (iff (symCouple u v fun P => P ∈ₖ 𝟐ᵣₖ) (x ≠ₖ y)) →
        QThm S (imp (QF.and M (QF.and (x ≠ₖ y) (F x y))) (imp (symCouple u v fun P => R =ₖ P) (R ∈ₖ 𝟐ᵣₖ))) :=
      fun {_ _} gu gv i => QThm.mp (qmprIff (qsyl (QL.t3_26 _ _) (qmprIff ne (qput (qiffTrans (qiffSymm
        (qcouple gu gv (qextMem 𝟐ᵣₖ))) i)))) (qsyl (QL.t3_27 _ _) (qputCouple gu gv (qextMem 𝟐ᵣₖ) R))) (QL.t3_3 _ _ _)
    qimpMpH a (qsyl (qcomp (v gx gy (qiffTrans (QThm.mp t (QL.t3_26 _ _)) (QThm.mp t (QL.t3_27 _ _))))
      (v gy gx (QThm.mp t (QL.t3_27 _ _)))) (QL.t3_44 _ _ _))                      -- [✱56·17] (1)
  qsyl (qandMono (qiffMp (qfieldTwo R)) (QL.t2_08 M)) (qsyl (QL.t3_22 _ _) (qexR fun φ => qexR fun θ => h1 φ θ))
                                                                                  -- (1).✱11·11·35.✱54·101
/-- ✱56·36 `⊢ : R ∈ 2ᵣ . ⊃ . C'R ∈ 2 . R ∩̇ R̆ = Λ̇`. PM's Dem., line by line. Nothing is asked of R. -/
theorem q56_36 [Reducibility S] :
    QThm S (imp (R ∈ₖ 𝟐ᵣₖ) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ 𝟐ₖ) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))) :=
  let M : QF V := R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ
  let F : Sym V k → Sym V k → QF V := fun x y =>
    symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ
  have h1 : ∀ x y : Sym V k, QThm S (imp (QF.and (x ≠ₖ y) (symCouple x y fun P => R =ₖ P))
      (QF.and (QF.and (x ≠ₖ y) (F x y)) M)) := fun x y =>
    qsyl (qcomp (QL.t3_26 _ _) (qmprIff (qsyl (QL.t3_27 _ _) (QL.t2_2 _ _)) (qsyl (QL.t3_26 _ _) (q55_54 R x y))))
      (qiffMpr (QL.t4_32 _ _ _))                                                  -- ✱55·54 (1)
  qsyl (qiffMp (q56_11 R)) (qsyl (q10_11_28 fun _ => q10_11_28 fun _ => h1 _ _)    -- (1).✱11·11·34.✱56·11
    (qsyl (qiffMp (qiffTrans (q10_11_281 fun _ => qex_and_perm _ _) (qex_and_perm _ _)))
      (qandMono (qiffMpr (qfieldTwo R)) (QL.t2_08 _))))                           -- [✱54·101.✱11·45]
/-- ✱56·37 `⊢ : R ∈ 2ᵣ . ≡ . C'R ∈ 2 . R ∩̇ R̆ = Λ̇` [✱56·35·36] -/
theorem q56_37 [Reducibility S] :
    QThm S (iff (R ∈ₖ 𝟐ᵣₖ) (QF.and (symDesc (𝐂ₖ ʻₖ R) fun γ => γ ∈ₖ 𝟐ₖ) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ))) :=
  qiffI (q56_36 R) (q56_35 R)                                                     -- ✱56·35·36
end Field

/-- P ∩̇ P̆ as a function of P: identical P give identical values. -/
theorem qmapMeetConv [Reducibility S] : KMap S fun P : Sym V (.rel k k) => P ∩̇ₖ P̆ₖ := fun P P' =>
  qeqTransUnder (qmapRInterL P̆ₖ P P') (qsyl (qkfunConv.2 P P') (qmapRInterR P' _ _))
/-- ✱56·38 `⊢ . 2ᵣ = C̆''2 ∩ R̂(R ∩̇ R̆ = Λ̇)`. PM's Dem., line by line, for the members. ✱33·122 is not needed beside
    ✱37·106, as in ✱56·113. -/
theorem q56_38 [Reducibility S] : QThm S ((𝟐ᵣₖ : Sym V (.cls (.rel k k))) =ₖ
    (𝐂ₖ̆ₖ ʻʻₖ 𝟐ₖ) ∩ₖ fun R => R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ) :=
  have e : Kind.Ext S (Arg.el (.rel k k)) fun R : Sym V (.rel k k) => R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ :=
    qmapMeetConv.ext (Kind.ext_eqL (Arg.isKind (.rel k k)) Λ̇ₖ)
  qsymEqMem qextTwoR fun φ => qiffTrans (q56_37 (Arg.app (.rel k k) φ)) (qiffSymm (qandIffCongr
    (qrelField.convMem 𝟐ₖ _)                                                      -- ✱37·106.✱33·122 (1)
    (qsym20_3 e ((Arg.isKind (.rel k k)).red_p φ))))                              -- ✱20·3 (2) (1).(2).✱56·37 [✱22·33]

/-- ✱56·381 for the class and the relation, at R and x that φ! and θ! give. PM's Dem., line by line. -/
theorem qfieldUnit [Reducibility S] (φ : V (Arg.rel k k).ty) (θ : V k.ty) :
    QThm S (iff (symFldCls (Arg.app (.rel k k) φ) =ₖ symUnit (Arg.app k θ))
      (Arg.app (.rel k k) φ =ₖ symPair (Arg.app k θ) (Arg.app k θ))) :=
  let R := Arg.app (V := V) (.rel k k) φ
  let x := Arg.app (V := V) k θ
  have gR := (Arg.isKind (S := S) (.rel k k)).red_p φ
  have gx := (Arg.isKind (S := S) k).red_p θ
  let F : QF V := symFldCls R =ₖ symUnit x
  have n : QThm S (imp F (∃̇!ₖ R)) := qsyl (qmprIff (qput (QThm.mp gx (qexUnit (QL.t2_08 _))))
    (qextNonempty (symFldCls R) (symUnit x))) (qiffMp (qsym33_24 R))               -- ✱33·24.✱51·161
  have s := qsym33_161 (S := S) R
  have h1 : QThm S (imp F (symDomCls R =ₖ symUnit x)) := qsyl (qcomp (qsyl n (qiffMpr (qexDom R)))
    (qmpIff (qput (QThm.mp s (QL.t3_26 _ _))) (qextSubR (symDomCls R) (symFldCls R) (symUnit x))))
    (qfillUnit _ gx)                                                              -- ✱33·161 [✱51·4] (1)
  have h2 : QThm S (imp F (symCdomCls R =ₖ symUnit x)) := qsyl (qcomp (qsyl n (qiffMpr (qexCdom R)))
    (qmpIff (qput (QThm.mp s (QL.t3_27 _ _))) (qextSubR (symCdomCls R) (symFldCls R) (symUnit x))))
    (qfillUnit _ gx)                                                              -- Similarly (2)
  have h3 : QThm S (imp F (R =ₖ symPair x x)) := qsyl (qcomp h1 h2)
    (qiffMp (QThm.mp gR (qsidesPair (QL.t2_08 _) (qput gx) (qput gx))))             -- (1).(2).✱55·16 (3)
  have h4 : QThm S (imp (R =ₖ symPair x x) F) := qeqTransUnder (qkfunField.2 R _)
    (qput (qsymEqTrans (QThm.mp gx (qpairFld (QL.t2_08 _) (qput gx))) (qsym22_56 (qkfunUnit.1 x))))  -- ✱55·15 (4)
  qiffI h3 h4                                                                     -- (3).(4)
/-- ✱56·381 `⊢ : C'R = ι'x . ≡ . R = x ↓ x`. PM's Dem., line by line, for the class and the relation (`qfieldUnit`).
    Line (4) wants ✱22·56 beside ✱55·15, for ι'x ∪ ι'x = ι'x. Nothing is asked of the letters: each member asserts that
    some φ! gives them. -/
theorem q56_381 [Reducibility S] (R : Sym V (.rel k k)) (x : Sym V k) :
    QThm S (iff (symDesc (𝐂ₖ ʻₖ R) fun α => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symCouple x x fun P => R =ₖ P)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  have hR := Arg.isKind (S := S) (.rel k k)
  let H : QF V := QF.and (symGiven R) (symGiven x)
  have gR : QThm S (imp H (symGiven R)) := QL.t3_26 _ _
  have gx : QThm S (imp H (symGiven x)) := QL.t3_27 _ _
  have m : KMap S fun x : Sym V k => symPair x x := fun x x' =>
    qeqTransUnder (qmapPairL x x x') (qmapPairR x' x x')
  qiffOfBoth (r := H) (qcomp (qfieldGiven R _) (qdescOut _ fun _ => qiotaGiven x _))
    (qsyl (qeqCoupleGiven R x x) (qandMono (QL.t2_08 _) (QL.t3_26 _ _)))
    (qimpIffTrans (qsideUnder qrelField gR gx) (qimpIffTrans
      (qliftUnder (G := fun R x => iff (symFldCls R =ₖ symUnit x) (R =ₖ symPair x x))
        (fun _ => Kind.ext_iff (qkfunField.ext (Kind.ext_eqL hC _)) (Kind.ext_eqL hR _))
        (fun R => Kind.ext_iff (qkfunUnit.ext (Kind.ext_eqR hC _)) (m.ext (Kind.ext_eqR hR R))) qfieldUnit gR gx)
      (qimpIffSymm (qeqCoupleUnder R gx gx))))
/-- ✱56·39 `⊢ . 2̇ − 2ᵣ = C̆''1`. PM's Dem., line by line, for the members, with ✱52·1, which its first line leaves
    out. -/
theorem q56_39 [Reducibility S] : QThm S ((𝟐̇ₖ : Sym V (.cls (.rel k k))) −ₖ 𝟐ᵣₖ =ₖ 𝐂ₖ̆ₖ ʻʻₖ 𝟏ₖ) :=
  have e : Kind.Ext S (Arg.el (.rel k k)) fun R : Sym V (.rel k k) => symEx fun a => symCouple a a fun P => R =ₖ P :=
    Kind.ext_ex fun _ => qextCouple fun _ => Kind.ext_eqL (Arg.isKind (.rel k k)) _
  qsymEqTrans q56_13 (qsymEqI (Arg.given_of_ext e) (qsymGivenImg _ _) fun φ =>     -- [✱56·13]
    let R := Arg.app (V := V) (.rel k k) φ
    qiffTrans (qsym20_3 e ((Arg.isKind (.rel k k)).red_p φ)) (qiffTrans
      (q10_11_281 fun _ => qiffSymm (q56_381 R _)) (qiffTrans (qexSide 𝐂ₖ R)       -- ✱56·381 (1)
        (qiffSymm (qrelField.convMem 𝟏ₖ R)))))                                    -- (1).✱37·106

/-- ✱56·4 for the relation, at x and y that φ! and θ! give. PM's Dem., line by line. -/
theorem qinSum [Reducibility S] (μ : Sym V (.cls (.rel k l))) (φ : V k.ty) (θ : V l.ty) :
    QThm S (imp (μ ⊂ₖ 𝟐̇ₖ) (iff (symPair (Arg.app k φ) (Arg.app l θ) ∈ₖ μ)
      (symHolds (Arg.app k φ) (ṡʻμ) (Arg.app l θ)))) :=
  let x := Arg.app (V := V) k φ
  let y := Arg.app (V := V) l θ
  have gx := (Arg.isKind (S := S) k).red_p φ
  have gy := (Arg.isKind (S := S) l).red_p θ
  let G : Sym V (.rel k l) → QF V := fun R => QF.and (R ∈ₖ μ) (symHolds x R y)
  have hG : Kind.Ext S (Arg.el (.rel k l)) G := Kind.ext_and (qextMem μ) (qextHoldsAny x y)
  let N : Sym V k → Sym V l → QF V := fun z w => symPair z w ∈ₖ μ
  have hN : PairExt S N x y := .ofExt ((qmapPairL y).ext (qextMem μ)) fun z => (qmapPairR z).ext (qextMem μ)
  qimpIffSymm
   (calc symHolds x (ṡʻμ) y
      ≡ symEx G := q41_11 μ x y                                                   -- ✱41·11
    _ ≡[μ ⊂ₖ 𝟐̇ₖ] symEx (fun R => QF.and (symEx fun z => symEx fun w => symCouple z w fun P => R =ₖ P) (G R)) :=
        Kind.qimpEx fun ρ => qimpIffTransR (qsyl (qimpImpTrans (qput (QL.t3_26 _ _)) (qimpImpTransR (q10_1 (fun ρ =>
          imp (Arg.app (.rel k l) ρ ∈ₖ μ) (Arg.app (.rel k l) ρ ∈ₖ 𝟐̇ₖ)) ρ) (qiffMp (q56_1 _)))) (qiffMp (QL.t4_71 _ _)))
          (QL.t4_3 _ _)                                                           -- (Hp)
    _ ≡ symEx (fun z => symEx fun w => G (symPair z w)) := qexThroughCouple hG     -- [✱56·1]
    _ ≡ symEx (fun z => symEx fun w => QF.and (QF.and (z =ₖ x) (w =ₖ y)) (N z w)) :=
        q10_11_281 fun _ => q10_11_281 fun _ => qiffTrans (qandCongrR _ (qiffTrans (qpairAt x _ y _)
          (qandIffCongr (qsym13_16 _ _) (qsym13_16 _ _)))) (QL.t4_3 _ _)
                                                                                  -- [✱55·13]
    _ ≡ N x y := QThm.mp gx (qsym13_22Under hN (QL.t2_08 _) (qput gy)))            -- [✱13·22]
/-- ✱56·4 `⊢ :. μ ⊂ 2̇ . ⊃ : x ↓ y ∈ μ . ≡ . x(ṡ'μ)y`, "the analogue of ✱53·23" (p. 403). PM's Dem., line by line, for
    the relation (`qinSum`). Nothing is asked of the letters: each member of the equivalence asserts that some φ! gives
    them. -/
theorem q56_4 [Reducibility S] (μ : Sym V (.cls (.rel k l))) (x : Sym V k) (y : Sym V l) :
    QThm S (imp (μ ⊂ₖ 𝟐̇ₖ) (iff (symCouple x y fun P => P ∈ₖ μ) (symHolds x (ṡʻμ) y))) :=
  let H : QF V := QF.and (symGiven x) (symGiven y)
  have hx : QThm S (imp H (symGiven x)) := QL.t3_26 _ _
  have hy : QThm S (imp H (symGiven y)) := QL.t3_27 _ _
  qiffOfBothH (r := H) (qcoupleGiven x y _) (qholdsGiven x _ y) (QThm.mp (qimpIffTrans
      (qsyl (QL.t3_26 _ _) (qcoupleUnder hx hy (qextMem μ)))
      (QThm.mp (qliftUnder (H := H) (G := fun x y => imp (μ ⊂ₖ 𝟐̇ₖ) (iff (symPair x y ∈ₖ μ) (symHolds x (ṡʻμ) y)))
          (fun y => Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff ((qmapPairL y).ext (qextMem μ)) (qextHoldsL _ y)))
          (fun x => Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff ((qmapPairR x).ext (qextMem μ)) (qextHoldsR _ x)))
          (qinSum μ) hx hy) (QL.t3_31 _ _ _))) (QL.t3_3 _ _ _))

/-! ## The notions for terms -/

/-- For terms x and y, 2̇ is R̂{(∃x, y) . R = x ↓ y} and 2ᵣ is R̂{(∃x, y) . x ≠ y . R = x ↓ y}, in the notation of the
    earlier files but for x ↓ y. -/
theorem check_star56_01 (a b : Ty) :
    (@symDotTwo V (.ind a) (.ind b) = fun R => ex fun x => ex fun y =>
      @symCouple V (.ind a) (.ind b) x y fun P => relEq R P) ∧
    @symTwoR V (.ind a) = fun R => ex fun x => ex fun y => QF.and (nident x y)
      (@symCouple V (.ind a) (.ind a) x y fun P => relEq R P) := ⟨rfl, rfl⟩
/-- ✱56·16, ✱56·17, ✱56·26 and ✱56·261 for terms x and y and relations R and S between terms, without a premise. PM's S
    is `T`. -/
theorem check_star56_terms [Reducibility S] {a b : Ty} (x u v : V a) (y : V b) (R T : V a → V b → QF V) :
    QThm S (@symCouple V (.ind a) (.ind b) x y fun P => symMem (k := .rel (.ind a) (.ind b)) P 𝟐̇ₖ) ∧
    QThm S (QF.and
      (iff (@symCouple V (.ind a) (.ind a) u v fun P => symMem (k := .rel (.ind a) (.ind a)) P 𝟐ᵣₖ)
        (@symCouple V (.ind a) (.ind a) v u fun P => symMem (k := .rel (.ind a) (.ind a)) P 𝟐ᵣₖ))
      (iff (@symCouple V (.ind a) (.ind a) v u fun P => symMem (k := .rel (.ind a) (.ind a)) P 𝟐ᵣₖ) (nident u v))) ∧
    QThm S (iff (symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel (.ind a) (.ind b)))) fun κ => R ∈ₖ 𝟐̇ₖ ∪ₖ κ)
      (.all fun x => .all fun y => .all fun z => .all fun w =>
        imp (QF.and (relHolds x R y) (relHolds z R w)) (QF.and (ident x z) (ident y w)))) ∧
    QThm S (imp (symMem (k := .rel (.ind a) (.ind b)) R 𝟐̇ₖ)
      (iff (relSubset T R) (.or (relEq T relEmpty) (relEq T R)))) :=
  ⟨q56_16 (k := .ind a) (l := .ind b) (Arg.given_ind x) (Arg.given_ind y),
    q56_17 (k := .ind a) (Arg.given_ind u) (Arg.given_ind v), q56_26 (k := .ind a) (l := .ind b) (Arg.given_rel R),
    q56_261 (k := .ind a) (l := .ind b) R (Arg.given_rel T)⟩
/-- ∃!2̇, if a predicative function gives something of each of the two kinds. -/
theorem qexDotTwo [Reducibility S] {x : Sym V k} {y : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (∃!ₖ (𝟐̇ₖ : Sym V (.cls (.rel k l)))) := qexOf (qextMem 𝟐̇ₖ) (qgivenPair _ _) (qpairDot hx hy)
/-- The first factor of ✱56·24, ∃!2̇, without the variables, for relations of classes or relations to classes or
    relations: Λ ↓ Λ, Λ ↓ Λ̇, Λ̇ ↓ Λ and Λ̇ ↓ Λ̇ are members of 2̇. -/
theorem check_star56_24_classes [Reducibility S] : QThm S (∃!ₖ (𝟐̇ₖ : Sym V (.cls (.rel (.cls k) (.cls l))))) ∧
    QThm S (∃!ₖ (𝟐̇ₖ : Sym V (.cls (.rel (.cls k) (.rel l m))))) ∧
    QThm S (∃!ₖ (𝟐̇ₖ : Sym V (.cls (.rel (.rel k l) (.cls m))))) ∧
    QThm S (∃!ₖ (𝟐̇ₖ : Sym V (.cls (.rel (.rel k l) (.rel m n))))) :=
  ⟨qexDotTwo qgivenNull qgivenNull, qexDotTwo qgivenNull qgivenRNull, qexDotTwo qgivenRNull qgivenNull,
    qexDotTwo qgivenRNull qgivenRNull⟩

/-! ## What the premises are for -/

/-- The first link of ✱56·17, x ↓ y ∈ 2ᵣ . ≡ . y ↓ x ∈ 2ᵣ, holds for any x and y: each member asserts that predicative
    functions give them. -/
theorem check_star56_17_first_link [Reducibility S] (x y : Sym V k) :
    QThm S (iff (symCouple x y fun P => P ∈ₖ 𝟐ᵣₖ) (symCouple y x fun P => P ∈ₖ 𝟐ᵣₖ)) :=
  let H : QF V := QF.and (symGiven x) (symGiven y)
  have hx : QThm S (imp H (symGiven x)) := QL.t3_26 _ _
  have hy : QThm S (imp H (symGiven y)) := QL.t3_27 _ _
  have hC := qextMem (S := S) (𝟐ᵣₖ : Sym V (.cls (.rel k k)))
  have g := fun φ => (Arg.isKind (S := S) k).red_p φ
  have e : ∀ φ θ, QThm S (iff (symPair (Arg.app k φ) (Arg.app k θ) ∈ₖ 𝟐ᵣₖ)
      (symPair (Arg.app k θ) (Arg.app k φ) ∈ₖ 𝟐ᵣₖ)) := fun φ θ =>
    qiffTrans (qpairTwoR (g φ) (g θ)) (qiffTrans (qiffNeg (qsym13_16 _ _)) (qiffSymm (qpairTwoR (g θ) (g φ))))
  qiffOfBoth (r := H) (qcoupleGiven x y _) (qsyl (qcoupleGiven y x _) (QL.t3_22 _ _))
    (qimpIffTrans (qcoupleUnder hx hy hC) (qimpIffTrans
      (qliftUnder (G := fun x y => iff (symPair x y ∈ₖ 𝟐ᵣₖ) (symPair y x ∈ₖ 𝟐ᵣₖ))
        (fun y => Kind.ext_iff ((qmapPairL y).ext hC) ((qmapPairR y).ext hC))
        (fun x => Kind.ext_iff ((qmapPairR x).ext hC) ((qmapPairL x).ext hC)) e hx hy)
      (qimpIffSymm (qcoupleUnder hy hx hC))))

/-- ✱56·261 for a given R and S, if R ∈ 2̇ implies that a predicative function gives S. PM's S is `T`. -/
theorem check_star56_261_less [Reducibility S] (R : Sym V (.rel k l)) {T : Sym V (.rel k l)}
    (hT : QThm S (imp (R ∈ₖ 𝟐̇ₖ) (symGiven T))) :
    QThm S (imp (R ∈ₖ 𝟐̇ₖ) (iff (T ⪽ₖ R) (.or (T =ₖ Λ̇ₖ) (T =ₖ R)))) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  qimpMpH (QL.t2_08 _) (qsyl hT (qgivenImp (G := fun T => imp (R ∈ₖ 𝟐̇ₖ) (iff (T ⪽ₖ R) (.or (T =ₖ Λ̇ₖ) (T =ₖ R))))
    (Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (qextRSubL R) (qextOr (Kind.ext_eqL hK _) (Kind.ext_eqL hK R))))
    (fun φ => q56_261 R (hK.red_p φ)) T))
/-- ✱56·33 for a given P, Q and R, if P, Q ∈ 2̇ implies that a predicative function gives R. -/
theorem check_star56_33_less [Reducibility S] (P Q : Sym V (.rel k l)) {R : Sym V (.rel k l)}
    (hR : QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)) (symGiven R))) :
    QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)) (iff (R ⪽ₖ P ⊍ₖ Q)
      (.or (.or (.or (R =ₖ Λ̇ₖ) (R =ₖ P)) (R =ₖ Q)) (R =ₖ P ⊍ₖ Q)))) :=
  have e := Kind.ext_eqL (Arg.isKind (S := S) (.rel k l))
  qimpMpH (QL.t2_08 _) (qsyl hR (qgivenImp (G := fun R => imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)) (iff (R ⪽ₖ P ⊍ₖ Q)
      (.or (.or (.or (R =ₖ Λ̇ₖ) (R =ₖ P)) (R =ₖ Q)) (R =ₖ P ⊍ₖ Q))))
    (Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (qextRSubL _) (qextOr (qextOr (qextOr (e _) (e _)) (e _)) (e _))))
    (fun φ => q56_33 P Q ((Arg.isKind (.rel k l)).red_p φ)) R))

/-- A proposition about A'ι'x, ι'x having the scope of ✱30·02, asserts that a predicative function gives x. -/
theorem qviaGiven [Reducibility S] {A : Sym V (.rel m (.cls k))} {x : Sym V k} (G : Sym V m → QF V) :
    QThm S (imp (symDesc (symFnVia A (fun α => α) (ιₖ ʻₖ x)) G) (symGiven x)) :=
  qsyl (qsyl (Kind.descE _) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun _ => qiotaGiven x _) (qiffMp (q10_23 _ _)))
/-- If none gives R, then nothing that is said of two pairs between which R holds is false. -/
theorem qnoTwoPairs [Reducibility S] (R : Sym V (.rel k l)) (G : Sym V k → Sym V l → Sym V k → Sym V l → QF V) :
    QThm S (imp (.neg (symGiven R)) (symAll fun x => symAll fun y => symAll fun z => symAll fun w =>
      imp (QF.and (symHolds x R y) (symHolds z R w)) (G x y z w))) :=
  q10_11_21 fun _ => q10_11_21 fun _ => q10_11_21 fun _ => q10_11_21 fun _ =>
    qnotGiven (qsyl (QL.t3_26 _ _) (qholdsGivenM _ R _))

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- V, of individuals and of classes of individuals -/
local notation "V₁" => (𝐕ₖ : Sym tagModel.den cl)
local notation "V₂" => (𝐕ₖ : Sym tagModel.den (Arg.cls cl))
/-- the relation of V ↓ V, for the class V of individuals -/
local notation "W₁" => (symPair V₁ V₁ : Sym tagModel.den (Arg.rel cl cl))

/-- ✱56·14 is not a theorem for every Lean function x of a class, in any system: D⃖'ι'x is a proposition about ι'x. -/
theorem not_qthm_star56_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (𝐃ₖ ʻₖ ((x ↓ₖ) : Sym tagModel.den (.rel (.rel (.cls cl) (.ind .ind)) (.ind .ind)))) fun κ =>
        symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ =ₖ 𝟐̇ₖ ∩ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qviaGiven _))
/-- ✱56·141 is not a theorem for every Lean function x of a class, in any system: as ✱56·14. -/
theorem not_qthm_star56_141_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (𝐃ₖ ʻₖ ((↓ₖ x) : Sym tagModel.den (.rel (.rel (.ind .ind) (.cls cl)) (.ind .ind)))) fun κ =>
        symDesc (symFnVia ᗡₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ =ₖ 𝟐̇ₖ ∩ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qviaGiven _))
/-- ✱56·15 is not a theorem for every Lean function x of a class, in any system: as ✱56·14. -/
theorem not_qthm_star56_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (𝐃ₖ ʻₖ (x ↓ₖ)) fun κ => symDesc (symFnCouple ιₖ x x) fun ν =>
        symDesc (symFnVia 𝐃ₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ −ₖ ν =ₖ 𝟐ᵣₖ ∩ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qdescOut _ fun _ => qviaGiven _))
/-- ✱56·151 is not a theorem for every Lean function x of a class, in any system: as ✱56·14. -/
theorem not_qthm_star56_151_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (𝐃ₖ ʻₖ (↓ₖ x)) fun κ => symDesc (symFnCouple ιₖ x x) fun ν =>
        symDesc (symFnVia ᗡₖ⃖ₖ (fun α => α) (ιₖ ʻₖ x)) fun μ => κ −ₖ ν =ₖ 𝟐ᵣₖ ∩ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qdescOut _ fun _ => qviaGiven _))

/-- ✱56·16 is not a theorem for every Lean function x of a class, in any system, although a predicative function gives
    the other letter; -/
theorem not_qthm_star56_16_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl), QThm S (symCouple x V₁ fun P => P ∈ₖ 𝟐̇ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleL (qthm_withRed (h taggedCls)))
/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star56_16_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl), QThm S (symCouple V₁ y fun P => P ∈ₖ 𝟐̇ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedCoupleR (qthm_withRed (h taggedCls)))
/-- ✱56·17 is not a theorem for every Lean function x of a class, in any system, although a predicative function gives
    the other letter: if none gives x, then x ≠ y; -/
theorem not_qthm_star56_17_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (QF.and (iff (symCouple x V₂ fun P => P ∈ₖ 𝟐ᵣₖ) (symCouple V₂ x fun P => P ∈ₖ 𝟐ᵣₖ))
        (iff (symCouple V₂ x fun P => P ∈ₖ 𝟐ᵣₖ) (x ≠ₖ V₂))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_27 _ _)))
    (qsyl (qcoupleGiven _ _ _) (QL.t3_27 _ _)) (QThm.mp (qeqGivenL _ _) (QL.t2_16 _ _)))
/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star56_17_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (QF.and (iff (symCouple V₂ y fun P => P ∈ₖ 𝟐ᵣₖ) (symCouple y V₂ fun P => P ∈ₖ 𝟐ᵣₖ))
        (iff (symCouple y V₂ fun P => P ∈ₖ 𝟐ᵣₖ) (V₂ ≠ₖ y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_27 _ _)))
    (qsyl (qcoupleGiven _ _ _) (QL.t3_26 _ _)) (QThm.mp (qeqGivenR _ _) (QL.t2_16 _ _)))

/-- For relations between individuals, no system on `emptyModel.den` proves ∃!2̇, the first conjunct of ✱56·24. The model
    `emptyModel` has no individuals (PM/Models/Finite.lean). -/
theorem not_qthm_star56_24_no_individuals (S : Sys emptyModel.den) :
    ¬ QThm S (∃!ₖ (𝟐̇ₖ : Sym emptyModel.den (.cls (.rel (.ind .ind) (.ind .ind))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys emptyModel.den) := ⟨rfl⟩
  have t := QL.t2_08 (S := ⟨S.compr, true, S.style⟩) (.atom "T" [])
  have e : QThm ⟨S.compr, true, S.style⟩ (imp (∃!ₖ (𝟐̇ₖ : Sym emptyModel.den (.cls (.rel (.ind .ind) (.ind .ind)))))
      (symEx (k := .ind .ind) fun _ => symEx (k := .ind .ind) fun _ => imp (.atom "T" []) (.atom "T" []))) :=
    QThm.mp (q10_11 fun ρ => qsyl (qiffMp (q56_1 (k := .ind .ind) (l := .ind .ind) (Arg.app (.rel (.ind .ind) (.ind .ind)) ρ)))
      (q10_11_28 fun _ => q10_11_28 fun _ => qput t)) (qiffMp (q10_23 _ _))
  not_qthm_of_countermodel emptyModel rfl (QThm.mp (qthm_withRed h) e)
/-- ✱56·26 is not a theorem for every Lean function R of two classes, in any system: if none gives R, the member on the
    right holds of it. -/
theorem not_qthm_star56_26_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (iff (symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym tagModel.den (.rel cl cl))) fun κ => R ∈ₖ 𝟐̇ₖ ∪ₖ κ)
        (symAll fun x => symAll fun y => symAll fun z => symAll fun w =>
          imp (QF.and (symHolds x R y) (symHolds z R w)) (QF.and (x =ₖ z) (y =ₖ w)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel))) (qdescOut _ fun _ => qmemGiven _ _)
    (qnoTwoPairs taggedRel _))
/-- ✱56·261 is not a theorem for every Lean function S of two classes, in any system: at R = V ↓ V, the relation, if
    none gives S. PM's S is `T`. -/
theorem not_qthm_star56_261_without_given (S : Sys tagModel.den) :
    ¬ ∀ T : Sym tagModel.den (.rel cl cl),
      QThm S (imp (W₁ ∈ₖ 𝟐̇ₖ) (iff (T ⪽ₖ W₁) (.or (T =ₖ Λ̇ₖ) (T =ₖ W₁)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (QThm.mp (qpairDot qgivenUniv qgivenUniv) (qthm_withRed (h taggedRel))))
    (QThm.mp (qandI (qeqGivenL _ _) (qeqGivenL _ _)) (QL.t3_44 _ _ _)) (qnoPairs taggedRel _))
/-- ✱56·33 is not a theorem for every Lean function R of two classes, in any system: at P = Q = V ↓ V, the relation, if
    none gives R. -/
theorem not_qthm_star56_33_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (imp (QF.and (W₁ ∈ₖ 𝟐̇ₖ) (W₁ ∈ₖ 𝟐̇ₖ)) (iff (R ⪽ₖ W₁ ⊍ₖ W₁)
        (.or (.or (.or (R =ₖ Λ̇ₖ) (R =ₖ W₁)) (R =ₖ W₁)) (R =ₖ W₁ ⊍ₖ W₁)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have m := qpairDot (S := ⟨S.compr, true, S.style⟩) (x := V₁) (y := V₁) qgivenUniv qgivenUniv
  have j : ∀ {p q g : QF tagModel.den}, QThm ⟨S.compr, true, S.style⟩ (imp p g) → QThm ⟨S.compr, true, S.style⟩
      (imp q g) → QThm ⟨S.compr, true, S.style⟩ (imp (.or p q) g) := fun a b => QThm.mp (qandI a b) (QL.t3_44 _ _ _)
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (QThm.mp (qandI m m) (qthm_withRed (h taggedRel))))
    (j (j (j (qeqGivenL _ _) (qeqGivenL _ _)) (qeqGivenL _ _)) (qeqGivenL _ _)) (qnoPairs taggedRel _))
end CounterModels
end PM

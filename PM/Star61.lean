import PM.Star60
/-!
  ✱61: the sub-relations of a given relation (1910 print, pp. 412–413; summary p. 412, numbered items pp. 412–413). The
  print has 48 numbered items: the definitions ✱61·01 to ✱61·04 (p. 412) and 44 propositions, ✱61·1 to ✱61·7. All 44
  are proved here.

    ✱61·01   Rl = λ̂P̂{λ = R̂(R ⪽ P)}               Df   (`QF.symRl`, `𝐑𝐥ₖ`)
    ✱61·02   Rl ex = λ̂P̂{λ = R̂(R ⪽ P . ∃̇!R)}       Df   (`QF.symRlEx`, `𝐑𝐥𝐞𝐱ₖ`)
    ✱61·03   Rel² = Rl'(Rel ↑ Rel)               Df   (`QF.symRel2`, `𝐑𝐞𝐥²ₖ`)
    ✱61·04   Rel³ = Rl'(Rel² ↑ Rel²)             Df   (`QF.symRel3`, `𝐑𝐞𝐥³ₖ`)
  Rl'P is the class of all relations contained in P, and Rl ex'P the class of those that hold of something. PM has no
  proposition on Rel² and Rel³; `check_star61_03_04` says which classes they are.

  PM gives no proof in ✱61: the propositions, "except that ✱61·371·372·373 imperfectly correspond to ✱60·371", "are the
  analogues of those with the same decimal part in ✱60. Proofs are omitted, as they are exactly analogous to those in
  ✱60" (p. 412). The proofs here follow those of PM/Star60.lean, by the lemmas of PM/KindParts.lean, with the
  propositions on relations for those on classes. The docstrings give the proofs of ✱61·371, ·372 and ·373, which use
  ✱56·261, that of ✱61·391, which uses ✱56·33, and the different first line of ✱61·38.

  Kinds of argument. P, Q and R are relations of things of any one kind to things of any one kind (`Arg`,
  PM/Star38.lean), in ✱61·373 of one kind to itself, as 2ᵣ asks, and λ is a class of such relations. The kinds are
  parameters of each proposition. PM's λ is `lam`.

  Conditions that PM does not print. In 22 of the 44 it is, of one or more letters, that some φ! gives the letter
  (`symGiven`), which PM proves of every relation (✱21·151).
  - P in ✱61·1, ·11 to ·15, ·24, ·3, ·31, ·34, ·5, ·501, ·51 and ·7; P and R in ·2; R in ·4; Q and R in ·43; Q in ·52
    and ·53; x and y in ·362 and ·37; x, y, z and w in ·39: 29 letters.
  - Where the letter is a term or a relation between terms it is a theorem (`Arg.given_ind`, `Arg.given_rel`;
    `check_star61_terms`). PM/Star50.lean and PM/Star51.lean say for which other letters it is.
  - Without its condition none of the 22 is a theorem for every Lean function (the counter-models at the end, one for
    each letter). The other 22 ask nothing of their letters.
  - In ✱61·1, ·11, ·2, ·43, ·52 and ·53 it is for one of the two implications only; the other holds without it
    (`check_star61_halves`). For fixed letters it is enough in these six and in ✱61·4 that one side imply the
    condition: the right member in ✱61·1, ·11, ·2 and ·43, the left member in ✱61·52 and ·53, and the whole hypothesis
    in ✱61·4 (`check_star61_1_less` and those after it).

  Scope, as in PM/Star60.lean and PM/Star55.lean: each printed Rl'P, Rl ex'P, x ↓ y, ι'R and 0ᵣ has the smallest
  printed proposition around it as its scope; the description written first has the larger scope. In Rl'(x ↓ y), ι'(x ↓
  y), Rl'(x ↓ y ⊍ z ↓ w) and ι'(x ↓ y ⊍ z ↓ w) the couples have the scope of ✱30·02, and in Rel³ so has Rel². ṡ'λ and
  ṗ'λ are relations here, and p'Rl''λ is a class, and no descriptions (PM/Star41.lean, PM/Star40.lean).

  The print. The statements were read from the page images of a scan of the 1910 print and compared with the Gutenberg
  #78050 transcription, and the print is followed. Two slips were found in it: ✱61·55 and ✱61·56 begin with "⊢ ." where
  "⊢ :" is wanted, since ". ≡ ." comes after; the second edition keeps them (1925, p. 394). The authors' published
  lists have nothing on these pages. The transcription differs from the print in four statements: it has "∃!" for the
  E! of ✱61·14 and ✱61·15, "Λ̇ ∈ Rl'P" for the ∃!Rl'P of ✱61·31, and 2 for the 2̇ of ✱61·391. The second edition
  changes no statement of ✱61 (pp. 393–394).

  `data/star61_ledger.json` has a row for each proposition, which records what its proof uses and compares the
  citations with those of its counterpart in ✱60, where there is one. The rows and the docstrings describe some
  differences of steps. Names: `q61_1` is ✱61·1, and so on.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k l m n k' l' m' n' : Arg}
/-- ✱61·01 `Rl = λ̂P̂{λ = R̂(R ⪽ P)}` Df (p. 412). -/
@[reducible] def symRl : Sym V (.rel (.cls (.rel k l)) (.rel k l)) := fun lam P => symEq lam fun R => symRSub R P
/-- ✱61·02 `Rl ex = λ̂P̂{λ = R̂(R ⪽ P . ∃̇!R)}` Df (p. 412). -/
@[reducible] def symRlEx : Sym V (.rel (.cls (.rel k l)) (.rel k l)) := fun lam P =>
  symEq lam fun R => QF.and (symRSub R P) (symRNonempty R)
/-- ✱61·03 `Rel² = Rl'(Rel ↑ Rel)` Df (p. 412). -/
@[reducible] def symRel2 : Sym V (.cls (.rel (.rel k l) (.rel m n))) → QF V := symFn symRl (symArrow symRel symRel)
/-- ✱61·04 `Rel³ = Rl'(Rel² ↑ Rel²)` Df (p. 412). -/
@[reducible] def symRel3 : Sym V (.cls (.rel (.rel (.rel k l) (.rel m n)) (.rel (.rel k' l') (.rel m' n')))) → QF V :=
  fun lam => symCoupleOf symRel2 symRel2 fun P => symHolds lam symRl P
end QF
/-- Rl (✱61·01) -/
scoped notation "𝐑𝐥ₖ" => QF.symRl
/-- Rl ex (✱61·02) -/
scoped notation "𝐑𝐥𝐞𝐱ₖ" => QF.symRlEx
/-- Rel² (✱61·03) -/
scoped notation "𝐑𝐞𝐥²ₖ" => QF.symRel2
/-- Rel³ (✱61·04) -/
scoped notation "𝐑𝐞𝐥³ₖ" => QF.symRel3

variable {V : Ty → Type} {S : Sys V} {k l m n k' l' m' n' : Arg}

/-! ## The functions to which Rl and Rl ex belong -/

/-- Rl belongs to R̂(R ⪽ P) as a function of P. -/
theorem qrelRl [Reducibility S] :
    KRel S (𝐑𝐥ₖ : Sym V (.rel (.cls (.rel k l)) (.rel k l))) (symParts fun R P => R ⪽ₖ P) := qrelPart qextRSubL qextRSubR
/-- R ⪽ P . ∃̇!R is extensional in R. -/
theorem qextRSubEx [Reducibility S] (P : Sym V (.rel k l)) :
    Kind.Ext S (Arg.el (.rel k l)) fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R) := Kind.ext_and (qextRSubL P) qextRNonempty
/-- Rl ex belongs to R̂(R ⪽ P . ∃̇!R) as a function of P. -/
theorem qrelRlEx [Reducibility S] :
    KRel S (𝐑𝐥𝐞𝐱ₖ : Sym V (.rel (.cls (.rel k l)) (.rel k l))) (symParts fun R P => QF.and (R ⪽ₖ P) (∃̇!ₖ R)) :=
  qrelPart qextRSubEx fun R => Kind.ext_and (qextRSubR R) (Kind.ext_const _)
/-- ✱25·58 with its two factors joined: `R ⪽ P . ∃̇!R . ⊃ . ∃̇!P` -/
theorem qrsubNonempty [Reducibility S] (P R : Sym V (.rel k l)) : QThm S (imp (QF.and (R ⪽ₖ P) (∃̇!ₖ R)) (∃̇!ₖ P)) :=
  qexR fun φ => qexR fun θ => qsyl (qsyl (QL.t3_22 _ _) (qsym23_46 R P _ _)) (qexHolds P (Arg.app k φ) (Arg.app l θ))
/-- So R ⪽ P . ∃̇!R asserts that predicative functions give R and P. -/
theorem qrsubGiven [Reducibility S] (P R : Sym V (.rel k l)) :
    QThm S (imp (QF.and (R ⪽ₖ P) (∃̇!ₖ R)) (QF.and (symGiven R) (symGiven P))) :=
  qcomp (qsyl (QL.t3_27 _ _) (qnonemptyRGiven R)) (qsyl (qrsubNonempty P R) (qnonemptyRGiven P))

/-! ## ✱61·1 to ✱61·24 -/

/-- ✱61·1 `⊢ : λ Rl P . ≡ . λ = R̂(R ⪽ P)`. As ✱60·1. P has the premise that some φ! gives it, which PM does not print;
    it is for the implication from right to left (`not_qthm_star61_1_without_given`). -/
theorem q61_1 [Reducibility S] (lam : Sym V (.cls (.rel k l))) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (iff (symHolds lam 𝐑𝐥ₖ P) (lam =ₖ fun R => R ⪽ₖ P)) := qrelRl.val lam hP
/-- ✱61·11 `⊢ : λ Rl ex P . ≡ . λ = R̂(R ⪽ P . ∃̇!R)`. As ✱60·11. P has the premise of ✱61·1
    (`not_qthm_star61_11_without_given`). -/
theorem q61_11 [Reducibility S] (lam : Sym V (.cls (.rel k l))) {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (iff (symHolds lam 𝐑𝐥𝐞𝐱ₖ P) (lam =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R))) := qrelRlEx.val lam hP
/-- ✱61·12 `⊢ . Rl'P = R̂(R ⪽ P)`. As ✱60·12, by ✱61·1. P has the premise of ✱61·1, since Rl'P is a description
    (`not_qthm_star61_12_without_given`). -/
theorem q61_12 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => lam =ₖ fun R => R ⪽ₖ P) :=
  (Arg.isKind _).descIs (qrelRl.1.1 P) fun χ => q61_1 (Arg.app _ χ) hP
/-- ✱61·13 `⊢ . Rl ex'P = R̂(R ⪽ P . ∃̇!R)`. As ✱60·13, by ✱61·11. P has the premise of ✱61·12
    (`not_qthm_star61_13_without_given`). -/
theorem q61_13 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => lam =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R)) :=
  (Arg.isKind _).descIs (qrelRlEx.1.1 P) fun χ => q61_11 (Arg.app _ χ) hP
/-- ✱61·14 `⊢ . E!Rl'P`. As ✱60·14, by ✱61·12. P has the premise of ✱61·12 (`not_qthm_star61_14_without_given`). -/
theorem q61_14 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) : QThm S (symE (𝐑𝐥ₖ ʻₖ P)) :=
  QThm.mp (q61_12 hP) (Kind.descE _)
/-- ✱61·15 `⊢ . E!Rl ex'P`. As ✱60·15, by ✱61·13. P has the premise of ✱61·12 (`not_qthm_star61_15_without_given`). -/
theorem q61_15 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) : QThm S (symE (𝐑𝐥𝐞𝐱ₖ ʻₖ P)) :=
  QThm.mp (q61_13 hP) (Kind.descE _)

/-- ✱61·2 `⊢ : R ∈ Rl'P . ≡ . R ⪽ P`. As ✱60·2. P and R have the premise that some φ! gives them, which PM does not
    print; it is for the implication from right to left (`not_qthm_star61_2_without_given_P`,
    `not_qthm_star61_2_without_given_R`). -/
theorem q61_2 [Reducibility S] {P R : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hR : QThm S (symGiven R)) :
    QThm S (iff (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam) (R ⪽ₖ P)) := qrelRl.partMem qextRSubL hP hR
/-- ✱61·21 `⊢ : R ∈ Rl ex'P . ≡ . R ⪽ P . ∃̇!R`. As ✱60·21. Nothing is asked of P and R: each member asserts that some
    φ! gives them (`qrsubGiven`). -/
theorem q61_21 [Reducibility S] (P R : Sym V (.rel k l)) :
    QThm S (iff (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => R ∈ₖ lam) (QF.and (R ⪽ₖ P) (∃̇!ₖ R))) :=
  qrelRlEx.partAny qextRSubEx (qrsubGiven P R)
/-- ✱61·22 `⊢ : R ∈ Rl ex'P . ≡ . R ∈ Rl'P . ∃̇!R`. As ✱60·22. Nothing is asked of P and R. -/
theorem q61_22 [Reducibility S] (P R : Sym V (.rel k l)) :
    QThm S (iff (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => R ∈ₖ lam) (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam) (∃̇!ₖ R))) :=
  qrelRl.partEx qextRSubL qrelRlEx qextRNonempty (qrsubGiven P R)
/-- ✱61·23 `⊢ : R ∈ Rl ex'P . ≡ . R ∈ Rl'P − ι'Λ̇`. As ✱60·23, with ✱53·53 for ✱53·52. Nothing is asked of P and R. -/
theorem q61_23 [Reducibility S] (P R : Sym V (.rel k l)) :
    QThm S (iff (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => R ∈ₖ lam)
      (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ => R ∈ₖ lam −ₖ μ)) :=
  qiffTrans (q61_22 P R) (qiffTrans (qdescAnd _ _ _) (qdescIff _ fun _ => q53_53 R _))
/-- ✱61·24 `⊢ . Rl ex'P = Rl'P − ι'Λ̇`. As ✱60·24, by ✱61·23. P has the premise of ✱61·12
    (`not_qthm_star61_24_without_given`). -/
theorem q61_24 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => symDesc (𝐑𝐥ₖ ʻₖ P) fun μ =>
      symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun ν => lam =ₖ μ −ₖ ν) :=
  have hC := Arg.isKind (S := S) (.cls (.rel k l))
  have i := qrelIota.is (qgivenRNull (S := S) (V := V) (k := k) (l := l))
  QThm.mp (qsymEqI (qrelRlEx.1.1 P) (qgivenInter _ _) fun φ =>
      qiffTrans (qiffSymm ((qrelRlEx.is hP).at (qextMemCls _))) (qiffTrans (q61_23 P (Arg.app (.rel k l) φ))
        ((qrelRl.is hP).at2 i (fun ν => (qmapInterL (−ₖν)).ext (qextMemCls _)) fun μ => (qmapDiffR μ).ext (qextMemCls _))))
    (qiffMpr ((qrelRlEx.is hP).at3 (qrelRl.is hP) i (fun _ _ => Kind.ext_eqL hC _)
      (fun lam ν => (qmapInterL (−ₖν)).ext (Kind.ext_eqR hC lam)) fun lam μ => (qmapDiffR μ).ext (Kind.ext_eqR hC lam)))

/-! ## ✱61·3 to ✱61·361 -/

/-- ✱61·3 `⊢ . Λ̇ ∈ Rl'P`. As ✱60·3, with ✱25·12 for ✱24·12. P has the premise of ✱61·12
    (`not_qthm_star61_3_without_given`). -/
theorem q61_3 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Λ̇ₖ ∈ₖ lam) := QThm.mp (qsym25_12 P) (qiffMpr (q61_2 hP qgivenRNull))
/-- ✱61·31 `⊢ . ∃!Rl'P`. As ✱60·31, by ✱61·3. P has the premise of ✱61·12 (`not_qthm_star61_31_without_given`). -/
theorem q61_31 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => ∃!ₖ lam) := QThm.mp (q61_3 hP) (qdescMono _ fun _ => qexOfMem Λ̇ₖ _)
/-- ✱61·32 for the classes that Rl'Λ̇ and ι'Λ̇ are: the lines of ✱60·32, with ✱25·13 for ✱24·13. -/
theorem qrlNull [Reducibility S] : QThm S ((fun R : Sym V (.rel k l) => R ⪽ₖ Λ̇ₖ) =ₖ symUnit Λ̇ₖ) :=
  qsymEqI (qrelRl.1.1 Λ̇ₖ) (qkfunUnit.1 Λ̇ₖ) fun φ => qiffTrans (qrelRl.partAt Λ̇ₖ φ)
    (qiffTrans (qiffSymm (qsym25_13 ((Arg.isKind (.rel k l)).red_p φ))) (qiffSymm (qmemUnit _ Λ̇ₖ)))
/-- ✱61·32 `⊢ . Rl'Λ̇ = ι'Λ̇`. As ✱60·32, for the classes (`qrlNull`), which are then put for the descriptions. -/
theorem q61_32 [Reducibility S] : QThm S (symDesc (𝐑𝐥ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun lam =>
    symDesc (ιₖ ʻₖ Λ̇ₖ) fun μ => lam =ₖ μ) :=
  (qrelRl.is qgivenRNull).eq (qrelIota.is qgivenRNull) .id .id qrlNull
/-- ✱61·321 `⊢ : P = Λ̇ . ≡ . Rl'P = ι'P`. As ✱60·321, with ✱25·12 for ✱24·12. Nothing is asked of P. -/
theorem q61_321 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (iff (P =ₖ Λ̇ₖ) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => symDesc (ιₖ ʻₖ P) fun μ => lam =ₖ μ)) :=
  qrelRl.partOnly qextRSubL qgivenRNull qsym25_12 qrlNull P
/-- Rl ex'Λ̇ = Λ for the class that Rl ex'Λ̇ is: as `qclExNull`, with ✱25·13 for ✱24·13 and ✱25·54 for ✱24·54. -/
theorem qrlExNull [Reducibility S] : QThm S ((fun R : Sym V (.rel k l) => QF.and (R ⪽ₖ Λ̇ₖ) (∃̇!ₖ R)) =ₖ Λₖ) :=
  QThm.mp (q10_11 fun φ => QThm.mp (QL.t3_24 _) (qiffMpr (qiffNeg (qiffTrans (qrelRlEx.partAt Λ̇ₖ φ)
      (qandIffCongr (qiffSymm (qsym25_13 ((Arg.isKind (.rel k l)).red_p φ)))
        (QThm.mp ((Arg.isKind (.rel k l)).red_p φ) (qsym25_54Under (QL.t2_08 _))))))))
    (qiffMp (qsym24_15 (qrelRlEx.1.1 Λ̇ₖ)))
/-- ✱61·33 `⊢ . Rl ex'Λ̇ = Λ ∩ Rel`. As ✱60·33, for the class (`qrlExNull`); that Λ ∩ Rel is Λ is `qinterRel`. -/
theorem q61_33 [Reducibility S] :
    QThm S (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun lam => lam =ₖ Λₖ ∩ₖ 𝐑𝐞𝐥ₖ) :=
  (qrelRlEx.is qgivenRNull).eqL .id (qsymEqTrans qrlExNull (qsymEqSymm (qinterRel qgivenNull)))
/-- ✱61·34 `⊢ . P ∈ Rl'P`. As ✱60·34, with ✱23·42 for ✱22·42. P has the premise of ✱61·12
    (`not_qthm_star61_34_without_given`). -/
theorem q61_34 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => P ∈ₖ lam) := QThm.mp (qsym23_42 P) (qiffMpr (q61_2 hP hP))
/-- ✱61·35 `⊢ : ∃̇!P . ⊃ . P ∈ Rl ex'P`. As ✱60·35. Nothing is asked of P, since ∃̇!P asserts that some φ! gives it. -/
theorem q61_35 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (imp (∃̇!ₖ P) (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => P ∈ₖ lam)) :=
  qsyl (qcomp (qmprIff (qput (qsym23_42 P)) (qrelRl.partUnder qextRSubL (qnonemptyRGiven P) (qnonemptyRGiven P)))
    (QL.t2_08 _)) (qiffMpr (q61_22 P P))
/-- ✱61·36 `⊢ : ∃̇!P . ⊃ . ∃!Rl ex'P`. As ✱60·36, by ✱61·35. -/
theorem q61_36 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (imp (∃̇!ₖ P) (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => ∃!ₖ lam)) :=
  qsyl (q61_35 P) (qdescMono _ fun _ => qexOfMem P _)
/-- ✱61·361 `⊢ : ∃̇!P . ≡ . ∃!Rl ex'P`. As ✱60·361, with ✱25·54 and ✱2·15 for ✱24·51. Nothing is asked of P. -/
theorem q61_361 [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (iff (∃̇!ₖ P) (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => ∃!ₖ lam)) :=
  qiffI (q61_36 P) (qrelRlEx.partNone qrlExNull
    (qsyl (qsyl (qsym25_54Under (QL.t2_08 _)) (QL.t3_27 _ _)) (QL.t2_15 _ _)))

/-! ## ✱61·362 and ✱61·37: the sub-relations of x ↓ y -/

section Couple
variable {x z : Sym V k} {y w : Sym V l}
/-- ✱61·362 for the classes, for x and y that predicative functions give, by ✱55·341 as ✱60·362 is by ✱51·401. -/
theorem qrlPair [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S ((fun R => R ⪽ₖ symPair x y) =ₖ symUnit (Λ̇ₖ : Sym V (.rel k l)) ∪ₖ symUnit (symPair x y)) :=
  qsymEqI (qrelRl.1.1 _) (qgivenUnion _ _) fun φ => qiffTrans (qrelRl.partAt _ φ)
    (qiffTrans (qsubPair ((Arg.isKind (.rel k l)).red_p φ) hx hy) (qiffSymm (qmemCouple _ _ _)))
/-- ✱61·362 `⊢ . Rl'(x ↓ y) = ι'Λ̇ ∪ ι'(x ↓ y)`. As ✱60·362, for the classes (`qrlPair`), with ✱55·341 for ✱51·401. In
    Rl'(x ↓ y) and ι'(x ↓ y) the couple has the scope of ✱30·02. x and y have the premise that some φ! gives them,
    which PM does not print (`not_qthm_star61_362_without_given_x`, `not_qthm_star61_362_without_given_y`). -/
theorem q61_362 [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symDesc (symFnCouple 𝐑𝐥ₖ x y) fun lam => symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ =>
      symDesc (symFnCouple ιₖ x y) fun ν => lam =ₖ μ ∪ₖ ν) :=
  have hC := Arg.isKind (S := S) (.cls (.rel k l))
  QThm.mp (qrlPair hx hy) (qiffMpr ((qrelRl.viaCouple hx hy).at3 (qrelIota.is qgivenRNull)
    (qrelIota.viaCouple hx hy) (fun _ _ => Kind.ext_eqL hC _)
    (fun lam ν => (qmapUnionL ν).ext (Kind.ext_eqR hC lam)) fun lam μ => (qmapUnionR μ).ext (Kind.ext_eqR hC lam)))
/-- ✱61·37 for the classes, for x and y that predicative functions give, by ✱55·34 as ✱60·37 is by ✱51·4. -/
theorem qrlExPair [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S ((fun R => QF.and (R ⪽ₖ symPair x y) (∃̇!ₖ R)) =ₖ symUnit (symPair x y)) :=
  qsymEqI (qrelRlEx.1.1 _) (qkfunUnit.1 _) fun φ => qiffTrans (qrelRlEx.partAt _ φ) (qiffTrans (QL.t4_3 _ _)
    (qiffTrans (QThm.mp hx (qpairNonempty (qput ((Arg.isKind (.rel k l)).red_p φ)) (QL.t2_08 _) (qput hy)))
      (qiffSymm (qmemUnit _ _))))
/-- ✱61·37 `⊢ . Rl ex'(x ↓ y) = ι'(x ↓ y)`. As ✱60·37, for the classes (`qrlExPair`), with ✱55·34 for ✱51·4. x and y
    have the premise of ✱61·362 (`not_qthm_star61_37_without_given_x`, `not_qthm_star61_37_without_given_y`). -/
theorem q61_37 [Reducibility S] (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symDesc (symFnCouple 𝐑𝐥𝐞𝐱ₖ x y) fun lam => symDesc (symFnCouple ιₖ x y) fun μ => lam =ₖ μ) :=
  (qrelRlEx.viaCouple hx hy).eq (qrelIota.viaCouple hx hy) .id .id (qrlExPair hx hy)
end Couple

/-! ## ✱61·371 to ✱61·391: the sub-relations of the members of 2̇ and 2ᵣ, and of their sums -/

/-- ✱61·371 `⊢ : R ∈ 2̇ . ⊃ . Rl'R = ι'Λ̇ ∪ ι'R`. This proposition and the next two "imperfectly correspond to ✱60·371"
    (p. 412), and PM gives no proof of them. By ✱61·2 and ✱56·261, for the classes. Nothing is asked of R, since R ∈ 2̇
    asserts that some φ! gives it. -/
theorem q61_371 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (R ∈ₖ 𝟐̇ₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun lam => symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ =>
      symDesc (ιₖ ʻₖ R) fun ν => lam =ₖ μ ∪ₖ ν)) :=
  have hC := Arg.isKind (S := S) (.cls (.rel k l))
  have g := qmemGiven (S := S) R 𝟐̇ₖ
  have e : QThm S (imp (R ∈ₖ 𝟐̇ₖ) (symParts (fun T R => T ⪽ₖ R) R =ₖ symUnit Λ̇ₖ ∪ₖ symUnit R)) :=
    qclsEqUnder (qput (qrelRl.1.1 R)) (qput (qgivenUnion _ _)) fun φ => qimpIffTransL (qrelRl.partAt R φ)
      (qimpIffTransR (q56_261 R ((Arg.isKind (.rel k l)).red_p φ)) (qiffSymm (qmemCouple _ _ _)))
  qmprIff e (qimpIffTrans (qrelRl.atUnder g (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))
    (qimpIffTransL ((qrelIota.is qgivenRNull).at (Kind.ext_desc _ fun _ => (qmapUnionL _).ext (Kind.ext_eqR hC _)))
      (qiotaUnder g ((qmapUnionR _).ext (Kind.ext_eqR hC _)))))
/-- If R ∈ κ implies R ∈ 2̇, then R ∈ κ . ⊃ . Rl'R ⊂ 0ᵣ ∪ κ: under R ∈ κ, each value of the apparent variable T with T
    ⪽ R is Λ̇ or R (✱56·261). -/
theorem qrlSubsets [Reducibility S] (R : Sym V (.rel k l)) {κ : Sym V (.cls (.rel k l))}
    (h : QThm S (imp (R ∈ₖ κ) (R ∈ₖ 𝟐̇ₖ))) :
    QThm S (imp (R ∈ₖ κ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun lam => symDesc 𝟎ᵣₖ fun ζ => lam ⊂ₖ ζ ∪ₖ κ)) :=
  have e : QThm S (imp (R ∈ₖ κ) (symParts (fun T R => T ⪽ₖ R) R ⊂ₖ symUnit Λ̇ₖ ∪ₖ κ)) := q10_11_21 fun φ =>
    let T := Arg.app (V := V) (.rel k l) φ
    have a : QThm S (imp (R ∈ₖ κ) (imp (T =ₖ R) (T ∈ₖ κ))) :=
      QThm.mp (qsyl (qextMem κ T R) (QL.t3_27 _ _)) (QL.t2_04 _ _ _)
    qsyl (qcomp (qimpImpTrans (qput (qiffMp (qrelRl.partAt R φ)))
        (qsyl h (qsyl (q56_261 R ((Arg.isKind (.rel k l)).red_p φ)) (QL.t3_26 _ _)))) a) (qsyl
      (qandMono (QL.t2_08 _) (qsyl (qcomp (qput (qiffMpr (qmemUnit T Λ̇ₖ))) (QL.t2_08 _)) (qsyl (QL.t3_48 _ _ _ _)
        (qimpCongr (QL.t2_08 _) (qiffMpr (qsym22_34 _ _ T)))))) (QL.t3_33 _ _ _))
  qmprIff e (qimpIffTransR (qrelRl.atUnder (qmemGiven R κ) (Kind.ext_desc _ fun _ => qextSubL _))
    (qzeroRIs.at ((qmapUnionL κ).ext (qextSubR _))))
/-- ✱61·372 `⊢ : R ∈ 2̇ . ⊃ . Rl'R ⊂ 0ᵣ ∪ 2̇`. By ✱56·261 (`qrlSubsets`, with 2̇ for κ). 0ᵣ is a description, ι'Λ̇
    (✱56·03). -/
theorem q61_372 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (R ∈ₖ 𝟐̇ₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun lam => symDesc 𝟎ᵣₖ fun ζ => lam ⊂ₖ ζ ∪ₖ 𝟐̇ₖ)) :=
  qrlSubsets R (QL.t2_08 _)
/-- ✱61·373 `⊢ : R ∈ 2ᵣ . ⊃ . Rl'R ⊂ 0ᵣ ∪ 2ᵣ`. By ✱56·261 (`qrlSubsets`, with 2ᵣ for κ), where ✱56·121 gives R ∈ 2̇
    from R ∈ 2ᵣ. R is a relation between things of one kind. -/
theorem q61_373 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟐ᵣₖ) (symDesc (𝐑𝐥ₖ ʻₖ R) fun lam => symDesc 𝟎ᵣₖ fun ζ => lam ⊂ₖ ζ ∪ₖ 𝟐ᵣₖ)) :=
  qrlSubsets R (qtwoRDot R)

/-- ✱61·38 `⊢ : R ∈ 2̇ . ≡ . Rl ex'R = ι'R`. As ✱60·38, except that (1) is had from ✱56·262 and not by way of ✱61·37,
    with ✱55·3 for ✱51·2, ✱55·134 for ✱51·161 and ✱56·1 for ✱52·1. Nothing is asked of R: each member asserts that some
    φ! gives it. -/
theorem q61_38 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (R ∈ₖ 𝟐̇ₖ) (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ R) fun lam => symDesc (ιₖ ʻₖ R) fun μ => lam =ₖ μ)) :=
  let P : Sym V (.rel k l) → Sym V (.cls (.rel k l)) := symParts fun T R => QF.and (T ⪽ₖ R) (∃̇!ₖ T)
  have h1 : QThm S (imp (R ∈ₖ 𝟐̇ₖ) (P R =ₖ symUnit R)) :=                          -- ✱56·262 (1)
    qclsEqUnder (qput (qrelRlEx.1.1 R)) (qput (qkfunUnit.1 R)) fun φ => qimpIffTransL (qrelRlEx.partAt R φ)
      (qimpIffTransR (q56_262 R (Arg.app (.rel k l) φ)) (qiffSymm (qmemUnit _ R)))
  have h3 : ∀ φ θ, QThm S (imp (P R =ₖ symUnit R) (iff (symHolds (Arg.app k φ) R (Arg.app l θ))
      (symPair (Arg.app k φ) (Arg.app l θ) =ₖ R))) := fun φ θ =>
    have gx := (Arg.isKind (S := S) k).red_p φ
    have gy := (Arg.isKind (S := S) l).red_p θ
    qimpIffTransL (qiffTrans (qiffSymm (QThm.mp gx (qpairSub (QL.t2_08 _) (qput gy) R)))  -- ✱55·3 (3)
        (QThm.mp (qexPairAny gx gy) (QL.t4_73 _ _)))                              -- ✱55·134
      (qpartSelfAt qextRSubEx (qgivenPair (Arg.app k φ) (Arg.app l θ)))           -- ✱61·21.✱10·1
  qrelRlEx.partSelf qextRSubEx (qmemGiven R _) h1 (QL.t3_27 _ _) (qimpIffTransR    -- (3).✱10·11·21·281
    (Kind.qimpEx fun φ => Kind.qimpEx (h3 φ)) (qiffSymm (qiffTrans (q56_1 R)      -- ✱56·1
      (q10_11_281 fun φ => q10_11_281 fun θ => qiffTrans (qcouple ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)
        (Kind.ext_eqR (Arg.isKind (.rel k l)) R)) (qsym13_16 _ _)))))

/-- ✱61·39 `⊢ . Rl'(x ↓ y ⊍ z ↓ w) = ι'Λ̇ ∪ ι'(x ↓ y) ∪ ι'(z ↓ w) ∪ ι'(x ↓ y ⊍ z ↓ w)`. As ✱60·39, for the classes,
    with ✱55·5 for ✱54·4. The sum of four is grouped from the left. The four letters have the premise of ✱61·362
    (`not_qthm_star61_39_without_given_x`, `not_qthm_star61_39_without_given_y`, `not_qthm_star61_39_without_given_z`,
    `not_qthm_star61_39_without_given_w`). -/
theorem q61_39 [Reducibility S] {x z : Sym V k} {y w : Sym V l} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y))
    (hz : QThm S (symGiven z)) (hw : QThm S (symGiven w)) :
    QThm S (symDesc (symFnCouples 𝐑𝐥ₖ x y z w) fun lam => symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ =>
      symDesc (symFnCouple ιₖ x y) fun ν => symDesc (symFnCouple ιₖ z w) fun ρ =>
        symDesc (symFnCouples ιₖ x y z w) fun σ => lam =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ) :=
  have hC := Arg.isKind (S := S) (.cls (.rel k l))
  have r := fun lam => Kind.ext_eqR hC lam
  have e : QThm S ((fun R => R ⪽ₖ symPair x y ⊍ₖ symPair z w) =ₖ symUnit (Λ̇ₖ : Sym V (.rel k l)) ∪ₖ
      symUnit (symPair x y) ∪ₖ symUnit (symPair z w) ∪ₖ symUnit (symPair x y ⊍ₖ symPair z w)) :=
    qsymEqI (qrelRl.1.1 _) (qgivenUnion _ _) fun φ =>
      let R := Arg.app (V := V) (.rel k l) φ
      qiffTrans (qrelRl.partAt _ φ) (qiffTrans (qsubPairs ((Arg.isKind (.rel k l)).red_p φ) hx hy hz hw)
        (qiffSymm (qmemFour R _ _ _ _)))
  QThm.mp e (qiffMpr (qiffTrans ((qrelRl.viaCouples hx hy hz hw).at (Kind.ext_desc _ fun _ =>
      Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))
    (qiffTrans ((qrelIota.is qgivenRNull).at (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun σ =>
      (((qmapUnionL (Arg.app _ σ)).comp ((qmapUnionL _).comp (qmapUnionL _)))).ext (r _)))
    ((qrelIota.viaCouple hx hy).at3 (qrelIota.viaCouple hz hw) (qrelIota.viaCouples hx hy hz hw)
      (fun ρ σ => ((qmapUnionL σ).comp ((qmapUnionL ρ).comp (qmapUnionR _))).ext (r _))
      (fun _ σ => ((qmapUnionL σ).comp (qmapUnionR _)).ext (r _)) fun _ _ => (qmapUnionR _).ext (r _)))))
/-- ✱61·391 `⊢ : P, Q ∈ 2̇ . ⊃ . Rl'(P ⊍ Q) = ι'Λ̇ ∪ ι'P ∪ ι'Q ∪ ι'(P ⊍ Q)`. By ✱61·2 and ✱56·33, for the classes. "P,
    Q ∈ 2̇" is P ∈ 2̇ . Q ∈ 2̇ (✱20·04). Nothing is asked of P and Q, since the hypothesis asserts that some φ! gives
    them. -/
theorem q61_391 [Reducibility S] (P Q : Sym V (.rel k l)) :
    QThm S (imp (QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)) (symDesc (𝐑𝐥ₖ ʻₖ (P ⊍ₖ Q)) fun lam =>
      symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ => symDesc (ιₖ ʻₖ P) fun ν => symDesc (ιₖ ʻₖ Q) fun ρ =>
        symDesc (ιₖ ʻₖ (P ⊍ₖ Q)) fun σ => lam =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ)) :=
  have hC := Arg.isKind (S := S) (.cls (.rel k l))
  have r := fun lam => Kind.ext_eqR hC lam
  let D : QF V := QF.and (P ∈ₖ 𝟐̇ₖ) (Q ∈ₖ 𝟐̇ₖ)
  have gP : QThm S (imp D (symGiven P)) := qsyl (QL.t3_26 _ _) (qmemGiven P _)
  have gQ : QThm S (imp D (symGiven Q)) := qsyl (QL.t3_27 _ _) (qmemGiven Q _)
  have gU := qgivenRUnion (S := S) P Q
  have e : QThm S (imp D (symParts (fun R P => R ⪽ₖ P) (P ⊍ₖ Q) =ₖ symUnit Λ̇ₖ ∪ₖ symUnit P ∪ₖ symUnit Q ∪ₖ
      symUnit (P ⊍ₖ Q))) := qclsEqUnder (qput (qrelRl.1.1 _)) (qput (qgivenUnion _ _)) fun φ =>
    qimpIffTransL (qrelRl.partAt _ φ) (qimpIffTransR (q56_33 P Q ((Arg.isKind (.rel k l)).red_p φ))
      (qiffSymm (qmemFour _ _ _ _ _)))
  qmprIff e (qimpIffTransL (qiffTrans ((qrelRl.is gU).at (Kind.ext_desc _ fun _ =>
        Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))
      ((qrelIota.is qgivenRNull).at (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun σ =>
        (((qmapUnionL (Arg.app _ σ)).comp ((qmapUnionL _).comp (qmapUnionL _)))).ext (r _))))
    (qimpIffTrans (qiotaUnder gP (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun σ =>
        ((qmapUnionL (Arg.app _ σ)).comp ((qmapUnionL _).comp (qmapUnionR _))).ext (r _)))
      (qimpIffTrans (qiotaUnder gQ (Kind.ext_desc _ fun σ => ((qmapUnionL (Arg.app _ σ)).comp (qmapUnionR _)).ext (r _)))
        (qput ((qrelIota.is gU).at ((qmapUnionR _).ext (r _)))))))

/-! ## ✱61·4 to ✱61·44 -/

/-- ✱61·4 `⊢ : Q ∈ Rl'P . R ⪽ Q . ⊃ . R ∈ Rl'P`. As ✱60·4, with ✱23·44 for ✱22·44. R has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star61_4_without_given`). -/
theorem q61_4 [Reducibility S] (P Q : Sym V (.rel k l)) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (imp (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (R ⪽ₖ Q)) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam)) :=
  qrelRl.partDown qextRSubL (qput hR) (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QThm.mp (qsym23_44 R Q P) (QL.t3_3 _ _ _)))
/-- ✱61·41 `⊢ : Q ∈ Rl'P . ⊃ . Q ∩̇ R ∈ Rl'P`. As ✱60·41, by ✱61·4 and ✱23·43. Nothing is asked of R. -/
theorem q61_41 [Reducibility S] (P Q R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∩̇ₖ R ∈ₖ lam)) :=
  qsyl (qcomp (QL.t2_08 _) (qput (qsym23_43 Q R))) (q61_4 P Q (qgivenRInter Q R))
/-- ✱61·42 `⊢ : Q ∈ Rl'P . R ⪽ Q . ∃̇!R . ⊃ . R ∈ Rl ex'P`. As ✱60·42. The product of three is grouped from the left.
    -/
theorem q61_42 [Reducibility S] (P Q R : Sym V (.rel k l)) :
    QThm S (imp (QF.and (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (R ⪽ₖ Q)) (∃̇!ₖ R))
      (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => R ∈ₖ lam)) :=
  qsyl (qcomp (qrelRl.partDown qextRSubL (qsyl (QL.t3_27 _ _) (qnonemptyRGiven R)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
    (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QThm.mp (qsym23_44 R Q P) (QL.t3_3 _ _ _)))) (QL.t3_27 _ _))
    (qiffMpr (q61_22 P R))
/-- ✱61·43 `⊢ : Q, R ∈ Rl'P . ≡ . Q ⊍ R ∈ Rl'P`. As ✱60·43, with ✱23·59 for ✱22·59. Q and R have the premise that some
    φ! gives them, which PM does not print; it is for the implication from right to left
    (`not_qthm_star61_43_without_given_Q`, `not_qthm_star61_43_without_given_R`). Nothing is asked of P. -/
theorem q61_43 [Reducibility S] (P : Sym V (.rel k l)) {Q R : Sym V (.rel k l)} (hQ : QThm S (symGiven Q))
    (hR : QThm S (symGiven R)) :
    QThm S (iff (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam))
      (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam)) := qrelRl.partJoin qextRSubL (qsym23_59 Q R P) hQ hR (qgivenRUnion Q R)
/-- ✱61·44 `⊢ : Q ∈ Rl'P . R ∈ Rl ex'P . ⊃ . Q ⊍ R ∈ Rl ex'P`. As ✱60·44, with ✱25·56 for ✱24·56. -/
theorem q61_44 [Reducibility S] (P Q R : Sym V (.rel k l)) :
    QThm S (imp (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => R ∈ₖ lam))
      (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam)) :=
  have c := qiffMp (q61_22 (S := S) P R)
  qsyl (qcomp
    (qrelRl.partJoinIn qextRSubL (qsym23_59 Q R P) (qgivenRUnion Q R) (QL.t3_26 _ _)
      (qsyl (QL.t3_27 _ _) (qsyl c (QL.t3_26 _ _))))
    (qsyl (qsyl (QL.t3_27 _ _) (qsyl c (QL.t3_27 _ _))) (qsyl (QThm.add _ _) (qiffMpr (qsym25_56 Q R)))))
    (qiffMpr (q61_22 P (Q ⊍ₖ R)))

/-! ## ✱61·5 to ✱61·56: ṡ and ṗ -/

/-- ṡ'Rl'P = P for the class that Rl'P is, for a P that a predicative function gives: as `qclSum`, with ✱41·11 for
    ✱40·11, x and y for x, and ✱23·42·46 for ✱22·42·46. -/
theorem qrlSum [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (ṡʻ(symParts (fun R P => R ⪽ₖ P) P) =ₖ P) :=
  qsymEqRI (qgivenRSum _) hP fun _ _ => qiffTrans (q41_11 _ _ _) (qrelRl.partPoint qextRSubL (qextHoldsAny _ _) hP
    (fun _ => qsyl (QL.t3_22 _ _) (qsym23_46 _ P _ _)) (qput (qsym23_42 P)))
/-- ✱61·5 `⊢ . ṡ'Rl'P = P`. As ✱60·5, for the class (`qrlSum`). P has the premise of ✱61·12
    (`not_qthm_star61_5_without_given`). -/
theorem q61_5 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => ṡʻlam =ₖ P) := (qrelRl.is hP).eqL qkfunRSum.2 (qrlSum hP)
/-- ṡ'Rl ex'P = P for the class that Rl ex'P is, for a P that a predicative function gives: as `qclExSum`. -/
theorem qrlExSum [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (ṡʻ(symParts (fun R P => QF.and (R ⪽ₖ P) (∃̇!ₖ R)) P) =ₖ P) :=
  qsymEqRI (qgivenRSum _) hP fun _ _ => qiffTrans (q41_11 _ _ _) (qrelRlEx.partPoint qextRSubEx (qextHoldsAny _ _) hP
    (fun _ => qsyl (qandMono (QL.t3_26 _ _) (QL.t2_08 _)) (qsyl (QL.t3_22 _ _) (qsym23_46 _ P _ _)))
    (qcomp (qput (qsym23_42 P)) (qexHolds P _ _)))
/-- ✱61·501 `⊢ . ṡ'Rl ex'P = P`. As ✱60·501, for the class (`qrlExSum`). P has the premise of ✱61·12
    (`not_qthm_star61_501_without_given`). -/
theorem q61_501 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => ṡʻlam =ₖ P) := (qrelRlEx.is hP).eqL qkfunRSum.2 (qrlExSum hP)
/-- ✱61·51 `⊢ . ṗ'Rl'P = Λ̇`. As ✱60·51, by ✱61·3 and ✱41·22. P has the premise of ✱61·12
    (`not_qthm_star61_51_without_given`). -/
theorem q61_51 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => ṗʻlam =ₖ Λ̇ₖ) := QThm.mp (q61_3 hP) (qdescMono _ fun _ => q41_22 _)
/-- ✱61·52 `⊢ : ṡ'λ ⪽ Q . ≡ . λ ⊂ Rl'Q`. As ✱60·52, with ✱41·151 for ✱40·151. Q has the premise that some φ! gives it,
    which PM does not print; it is for the implication from left to right (`not_qthm_star61_52_without_given`). Nothing
    is asked of λ. -/
theorem q61_52 [Reducibility S] (lam : Sym V (.cls (.rel k l))) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (ṡʻlam ⪽ₖ Q) (symDesc (𝐑𝐥ₖ ʻₖ Q) fun μ => lam ⊂ₖ μ)) :=
  qiffTrans (q41_151 lam Q) (qrelRl.partSub lam hQ)
/-- ✱61·53 `⊢ : Q ⪽ ṗ'λ . ≡ . Q ∈ p'Rl''λ`. As ✱60·53, with ✱41·15 for ✱40·15; Rl''λ is a class of classes, and its
    product is p'Rl''λ. Q has the premise of ✱61·52 (`not_qthm_star61_53_without_given`). Nothing is asked of λ. -/
theorem q61_53 [Reducibility S] (lam : Sym V (.cls (.rel k l))) {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (iff (Q ⪽ₖ ṗʻlam) (Q ∈ₖ pʻ𝐑𝐥ₖ ʻʻₖ lam)) :=
  qiffTrans (q41_15 lam Q) (qrelRl.partProduct qextRSubL lam hQ)
/-- ✱61·54 `⊢ . Rl'ṗ'λ = p'Rl''λ`. As ✱60·54, by ✱61·53. Nothing is asked of λ: a predicative function gives ṗ'λ. -/
theorem q61_54 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (symDesc (𝐑𝐥ₖ ʻₖ ṗʻlam) fun μ => μ =ₖ pʻ𝐑𝐥ₖ ʻʻₖ lam) :=
  (qrelRl.is (qgivenRProduct lam)).eqL .id (qsymEqI (qrelRl.1.1 _) (qgivenProduct _) fun φ =>
    qiffTrans (qrelRl.partAt _ φ) (q61_53 lam ((Arg.isKind (.rel k l)).red_p φ)))
/-- ✱61·55 `⊢ : Rl'P = Rl'Q . ≡ . P = Q`. As ✱60·55, with ṡ for s. Nothing is asked of P and Q. The print has "⊢ ."
    where "⊢ :" is wanted. -/
theorem q61_55 [Reducibility S] (P Q : Sym V (.rel k l)) :
    QThm S (iff (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => symDesc (𝐑𝐥ₖ ʻₖ Q) fun μ => lam =ₖ μ) (P =ₖ Q)) :=
  qrelRl.partEq qkfunRSum.2 (fun φ => qrlSum ((Arg.isKind (.rel k l)).red_p φ)) P Q
/-- ✱61·56 `⊢ : Rl ex'P = Rl ex'Q . ≡ . P = Q`. As ✱60·56. The print has "⊢ ." here too. -/
theorem q61_56 [Reducibility S] (P Q : Sym V (.rel k l)) :
    QThm S (iff (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ Q) fun μ => lam =ₖ μ) (P =ₖ Q)) :=
  qrelRlEx.partEq qkfunRSum.2 (fun φ => qrlExSum ((Arg.isKind (.rel k l)).red_p φ)) P Q

/-! ## ✱61·6 to ✱61·7 -/

/-- xPy implies that ŷ(y = x) ↑ ẑ(z = y), the relation, is a member of Rl ex'P, for any x, y and P (✱55·3, ✱61·21). -/
theorem qpairEx [Reducibility S] (x : Sym V k) (P : Sym V (.rel k l)) (y : Sym V l) :
    QThm S (imp (symHolds x P y) (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => symPair x y ∈ₖ lam)) :=
  have hx := qsyl (qholdsGiven (S := S) x P y) (QL.t3_26 _ _)
  have hy := qsyl (qholdsGiven (S := S) x P y) (QL.t3_27 _ _)
  qsyl (qcomp (qmprIff (QL.t2_08 _) (qpairSub hx hy P)) (qsyl (qsyl (qcomp (qreflUnder hx) (qreflUnder hy))
      (qiffMpr (qpairAt x x y y))) (qexHolds _ x y))) (qiffMpr (q61_21 P (symPair x y)))
/-- ✱61·6 `⊢ : xPy . ⊃ . x ↓ y ∈ Rl ex'P`. As ✱60·6, with ✱55·3 for ✱51·2 and ✱55·13 for ✱51·161, for the relation that
    x ↓ y is (`qpairEx`). Nothing is asked of the letters, since xPy asserts that some φ! gives them. -/
theorem q61_6 [Reducibility S] (x : Sym V k) (P : Sym V (.rel k l)) (y : Sym V l) :
    QThm S (imp (symHolds x P y) (symCouple x y fun Q => symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => Q ∈ₖ lam)) :=
  qmprIff (qpairEx x P y) (qcoupleUnder (qsyl (qholdsGiven x P y) (QL.t3_26 _ _)) (qsyl (qholdsGiven x P y) (QL.t3_27 _ _))
    (Kind.ext_desc _ fun _ => qextMem _))
/-- ✱61·62 `⊢ : xPy . zPw . ⊃ . x ↓ y ⊍ z ↓ w ∈ Rl ex'P`. As ✱60·62, by ✱61·6·44, for the relations that the couples
    are. Nothing is asked of the letters. -/
theorem q61_62 [Reducibility S] (x z : Sym V k) (P : Sym V (.rel k l)) (y w : Sym V l) :
    QThm S (imp (QF.and (symHolds x P y) (symHolds z P w)) (symCouple x y fun Q => symCouple z w fun R =>
      symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam)) :=
  let C : Sym V (.rel k l) → QF V := fun Q => symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => Q ∈ₖ lam
  have hC : Kind.Ext S (Arg.el (.rel k l)) C := Kind.ext_desc _ fun _ => qextMem _
  have g := fun (a : Sym V k) (b : Sym V l) => qholdsGiven (S := S) a P b
  qmprIff (qsyl (qandMono (qsyl (qpairEx x P y) (qsyl (qiffMp (q61_22 P _)) (QL.t3_26 _ _))) (qpairEx z P w))
      (q61_44 P (symPair x y) (symPair z w)))
    (qcouple2Under (qsyl (QL.t3_26 _ _) (qsyl (g x y) (QL.t3_26 _ _))) (qsyl (QL.t3_26 _ _) (qsyl (g x y) (QL.t3_27 _ _)))
      (qsyl (QL.t3_27 _ _) (qsyl (g z w) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (qsyl (g z w) (QL.t3_27 _ _)))
      (G := fun Q R => C (Q ⊍ₖ R)) (fun R => (qmapRUnionL R).ext hC) fun Q => (qmapRUnionR Q).ext hC)
/-- ✱61·7 `⊢ . Rl'P ∈ Cl'Rel`. The lines of ✱60·7, with ✱21·4 for ✱20·4: each R ∈ Rl'P is a member of Rel. PM has no
    analogue of Cls² here; Rel² is Rl'(Rel ↑ Rel). P has the premise of ✱61·12 (`not_qthm_star61_7_without_given`). -/
theorem q61_7 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => symDesc (𝐂𝐥ₖ ʻₖ 𝐑𝐞𝐥ₖ) fun μ => lam ∈ₖ μ) :=
  QThm.mp (QThm.mp (q10_11 fun φ => qsyl (qmemGiven _ _) (qiffMpr (qsym21_4 (Arg.app (.rel k l) φ))))
      (qiffMpr (qsym20_3 (qextSubL 𝐑𝐞𝐥ₖ) (qrelRl.1.1 P))))
    (qiffMpr ((qrelRl.is hP).at2 (qrelCl.is qgivenRelCls) (fun μ => qextMem μ) fun lam => qextMemCls lam))

/-! ## The definitions without a proposition, and the notions for terms -/

/-- Rel² is the class R̂(R ⪽ Rel ↑ Rel), and Rel³ is the class R̂(R ⪽ Rel² ↑ Rel²), Rel² being put for its description.
    PM has no proposition on ✱61·03 and ✱61·04. -/
theorem check_star61_03_04 [Reducibility S] :
    KIs S (𝐑𝐞𝐥²ₖ : Sym V (.cls (.rel (.rel k l) (.rel m n))) → QF V) (fun R => R ⪽ₖ 𝐑𝐞𝐥ₖ ⇡ₖ 𝐑𝐞𝐥ₖ) ∧
    KIs S (𝐑𝐞𝐥³ₖ : Sym V (.cls (.rel (.rel (.rel k l) (.rel m n)) (.rel (.rel k' l') (.rel m' n')))) → QF V)
      (fun R => R ⪽ₖ (fun R => R ⪽ₖ 𝐑𝐞𝐥ₖ ⇡ₖ 𝐑𝐞𝐥ₖ) ⇡ₖ fun R => R ⪽ₖ 𝐑𝐞𝐥ₖ ⇡ₖ 𝐑𝐞𝐥ₖ) :=
  have h : ∀ {k l m n : Arg}, KIs S (𝐑𝐞𝐥²ₖ : Sym V (.cls (.rel (.rel k l) (.rel m n))) → QF V)
    (fun R => R ⪽ₖ 𝐑𝐞𝐥ₖ ⇡ₖ 𝐑𝐞𝐥ₖ) := qrelRl.is (qgivenArrow _ _)
  ⟨h, (Arg.isKind _).descIs (qrelRl.1.1 _) fun χ => qiffTrans (h.at2 h (G := fun α β => symHolds (Arg.app _ χ) 𝐑𝐥ₖ (α ⇡ₖ β))
    (fun β => KMap.ext (F := fun α => α ⇡ₖ β) (fun α α' => Double.symArrow.2.1 α α' β) (qextHoldsR _ _))
    fun α => KMap.ext (F := fun β => α ⇡ₖ β) (fun β β' => Double.symArrow.2.2 α β β') (qextHoldsR _ _))
    (qrelRl.val _ (qgivenArrow _ _))⟩
/-- For relations between terms Rl is λ̂P̂{λ = R̂(R ⪽ P)} and Rl ex is λ̂P̂{λ = R̂(R ⪽ P . ∃̇!R)} in the notation of
    the earlier files. -/
theorem check_star61_01 (a b : Ty) :
    (@symRl V (.ind a) (.ind b) = fun lam P => relClsEq lam fun R => R ⪽ P) ∧
    @symRlEx V (.ind a) (.ind b) = fun lam P => relClsEq lam fun R => QF.and (R ⪽ P) (relNonempty R) := ⟨rfl, rfl⟩
/-- ✱61·2, ✱61·4, ✱61·43, ✱61·52 and ✱61·53 for relations P, Q and R between terms and any class λ of such relations,
    without a premise. -/
theorem check_star61_terms [Reducibility S] {a b : Ty} (P Q R : Sym V (.rel (.ind a) (.ind b)))
    (lam : Sym V (.cls (.rel (.ind a) (.ind b)))) :
    QThm S (iff (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam) (R ⪽ₖ P)) ∧
    QThm S (imp (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (R ⪽ₖ Q)) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam)) ∧
    QThm S (iff (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam))
      (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam)) ∧
    QThm S (iff (ṡʻlam ⪽ₖ Q) (symDesc (𝐑𝐥ₖ ʻₖ Q) fun μ => lam ⊂ₖ μ)) ∧
    QThm S (iff (Q ⪽ₖ ṗʻlam) (Q ∈ₖ pʻ𝐑𝐥ₖ ʻʻₖ lam)) :=
  have g : ∀ P : Sym V (.rel (.ind a) (.ind b)), QThm S (symGiven P) := Arg.given_rel
  ⟨q61_2 (g P) (g R), q61_4 P Q (g R), q61_43 P (g Q) (g R), q61_52 lam (g Q), q61_53 lam (g Q)⟩

/-! ## What the premises are for -/

section Halves
/-- G(Rl'P) is extensional in P, whatever G is. -/
theorem qextRlOf [Reducibility S] (G : Sym V (.cls (.rel k l)) → QF V) :
    Kind.Ext S (Arg.el (.rel k l)) fun P => symDesc (𝐑𝐥ₖ ʻₖ P) G :=
  qextDescCond (fun lam P => symHolds lam 𝐑𝐥ₖ P) (fun lam => qextHoldsR 𝐑𝐥ₖ lam) G
/-- G(Rl'P) asserts that a predicative function gives P. -/
theorem qrlGiven [Reducibility S] (P : Sym V (.rel k l)) (G : Sym V (.cls (.rel k l)) → QF V) :
    QThm S (imp (symDesc (𝐑𝐥ₖ ʻₖ P) G) (symGiven P)) := qsyl (Kind.descE _) (qiffMp (qrelRl.existsIff P))
/-- The implications of ✱61·1, ✱61·11, ✱61·2 and ✱61·43 from left to right, and of ✱61·52 and ✱61·53 from right to
    left, hold without a premise. -/
theorem check_star61_halves [Reducibility S] (lam : Sym V (.cls (.rel k l))) (P Q R : Sym V (.rel k l)) :
    QThm S (imp (symHolds lam 𝐑𝐥ₖ P) (lam =ₖ fun R => R ⪽ₖ P)) ∧
    QThm S (imp (symHolds lam 𝐑𝐥𝐞𝐱ₖ P) (lam =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R))) ∧
    QThm S (imp (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam) (R ⪽ₖ P)) ∧
    QThm S (imp (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam))
      (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam)) ∧
    QThm S (imp (symDesc (𝐑𝐥ₖ ʻₖ Q) fun μ => lam ⊂ₖ μ) (ṡʻlam ⪽ₖ Q)) ∧
    QThm S (imp (Q ∈ₖ pʻ𝐑𝐥ₖ ʻʻₖ lam) (Q ⪽ₖ ṗʻlam)) :=
  ⟨qrelRl.half lam P, qrelRlEx.half lam P, qrelRl.partOut qextRSubL P R,
    qrelRl.partJoinIn qextRSubL (qsym23_59 Q R P) (qgivenRUnion Q R) (QL.t3_26 _ _) (QL.t3_27 _ _),
    qiffHalf (A := fun Q => ṡʻlam ⪽ₖ Q) (B := fun Q => symDesc (𝐑𝐥ₖ ʻₖ Q) fun μ => lam ⊂ₖ μ) (qextRSubR _) (qextRlOf _)
      (fun φ => q61_52 lam ((Arg.isKind (.rel k l)).red_p φ)) (qrlGiven Q _),
    qiffHalf (A := fun Q => Q ⪽ₖ ṗʻlam) (B := fun Q => Q ∈ₖ pʻ𝐑𝐥ₖ ʻʻₖ lam) (qextRSubL _) (qextMem _)
      (fun φ => q61_53 lam ((Arg.isKind (.rel k l)).red_p φ)) (qmemGiven Q _)⟩

variable {lam : Sym V (.cls (.rel k l))} {P Q R : Sym V (.rel k l)}
/-- ✱61·1 for fixed λ and P, if λ = R̂(R ⪽ P) implies that a predicative function gives P. -/
theorem check_star61_1_less [Reducibility S] (hP : QThm S (imp (lam =ₖ fun R => R ⪽ₖ P) (symGiven P))) :
    QThm S (iff (symHolds lam 𝐑𝐥ₖ P) (lam =ₖ fun R => R ⪽ₖ P)) :=
  qiffLess (A := fun P => symHolds lam 𝐑𝐥ₖ P) (B := fun P => lam =ₖ symParts (fun R P => R ⪽ₖ P) P) (qextHoldsR _ lam)
    (qrelRl.1.ext (Kind.ext_eqR (Arg.isKind _) lam)) (fun φ => q61_1 lam ((Arg.isKind (.rel k l)).red_p φ))
    (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)) hP
/-- ✱61·11 likewise, with λ = R̂(R ⪽ P . ∃̇!R). -/
theorem check_star61_11_less [Reducibility S]
    (hP : QThm S (imp (lam =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R)) (symGiven P))) :
    QThm S (iff (symHolds lam 𝐑𝐥𝐞𝐱ₖ P) (lam =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R))) :=
  qiffLess (A := fun P => symHolds lam 𝐑𝐥𝐞𝐱ₖ P) (B := fun P => lam =ₖ symParts (fun R P => QF.and (R ⪽ₖ P) (∃̇!ₖ R)) P)
    (qextHoldsR _ lam) (qrelRlEx.1.ext (Kind.ext_eqR (Arg.isKind _) lam))
    (fun φ => q61_11 lam ((Arg.isKind (.rel k l)).red_p φ)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)) hP
/-- ✱61·2 for fixed P and R, if R ⪽ P implies that predicative functions give R and P. -/
theorem check_star61_2_less [Reducibility S] (h : QThm S (imp (R ⪽ₖ P) (QF.and (symGiven R) (symGiven P)))) :
    QThm S (iff (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam) (R ⪽ₖ P)) := qrelRl.partAny qextRSubL h
/-- ✱61·4 for fixed P, Q and R, if Q ∈ Rl'P . R ⪽ Q implies that a predicative function gives R. -/
theorem check_star61_4_less [Reducibility S]
    (hR : QThm S (imp (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (R ⪽ₖ Q)) (symGiven R))) :
    QThm S (imp (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (R ⪽ₖ Q)) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam)) :=
  qrelRl.partDown qextRSubL hR (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QThm.mp (qsym23_44 R Q P) (QL.t3_3 _ _ _)))
/-- ✱61·43 for fixed P, Q and R, if Q ⊍ R ∈ Rl'P implies that predicative functions give Q and R. -/
theorem check_star61_43_less [Reducibility S]
    (h : QThm S (imp (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam) (QF.and (symGiven Q) (symGiven R)))) :
    QThm S (iff (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam))
      (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam)) :=
  have m : Kind.Ext S (Arg.el (.rel k l)) fun Q => symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam :=
    Kind.ext_desc _ fun _ => qextMem _
  have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p
  qiffOfBoth (r := QF.and (symGiven Q) (symGiven R))
    (qandMono (qsyl (qrelRl.partGiven P Q) (QL.t3_26 _ _)) (qsyl (qrelRl.partGiven P R) (QL.t3_26 _ _))) h
    (qliftUnder (G := fun Q R => iff (QF.and (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ∈ₖ lam)
        (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => R ∈ₖ lam)) (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => Q ⊍ₖ R ∈ₖ lam))
      (fun R => Kind.ext_iff (Kind.ext_and m (Kind.ext_const _)) ((qmapRUnionL R).ext m))
      (fun Q => Kind.ext_iff (Kind.ext_and (Kind.ext_const _) m) ((qmapRUnionR Q).ext m))
      (fun φ θ => q61_43 P (g φ) (g θ)) (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱61·52 for fixed λ and Q, if ṡ'λ ⪽ Q implies that a predicative function gives Q. -/
theorem check_star61_52_less [Reducibility S] (hQ : QThm S (imp (ṡʻlam ⪽ₖ Q) (symGiven Q))) :
    QThm S (iff (ṡʻlam ⪽ₖ Q) (symDesc (𝐑𝐥ₖ ʻₖ Q) fun μ => lam ⊂ₖ μ)) :=
  qiffLess (A := fun Q => ṡʻlam ⪽ₖ Q) (B := fun Q => symDesc (𝐑𝐥ₖ ʻₖ Q) fun μ => lam ⊂ₖ μ) (qextRSubR _) (qextRlOf _)
    (fun φ => q61_52 lam ((Arg.isKind (.rel k l)).red_p φ)) hQ (qrlGiven Q _)
/-- ✱61·53 for fixed λ and Q, if Q ⪽ ṗ'λ implies that a predicative function gives Q. -/
theorem check_star61_53_less [Reducibility S] (hQ : QThm S (imp (Q ⪽ₖ ṗʻlam) (symGiven Q))) :
    QThm S (iff (Q ⪽ₖ ṗʻlam) (Q ∈ₖ pʻ𝐑𝐥ₖ ʻʻₖ lam)) :=
  qiffLess (A := fun Q => Q ⪽ₖ ṗʻlam) (B := fun Q => Q ∈ₖ pʻ𝐑𝐥ₖ ʻʻₖ lam) (qextRSubL _) (qextMem _)
    (fun φ => q61_53 lam ((Arg.isKind (.rel k l)).red_p φ)) hQ (qmemGiven Q _)
end Halves

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- V, of classes of individuals -/
local notation "V₂" => (𝐕ₖ : Sym tagModel.den (Arg.cls cl))
/-- V̇ and Λ̇, between classes of individuals -/
local notation "W₂" => (𝐕̇ₖ : Sym tagModel.den (Arg.rel cl cl))
local notation "O₂" => (Λ̇ₖ : Sym tagModel.den (Arg.rel cl cl))
/-- Λ̇, between classes of such classes -/
local notation "O₃" => (Λ̇ₖ : Sym tagModel.den (Arg.rel (Arg.cls cl) (Arg.cls cl)))
/-- Λ, of relations between classes of individuals -/
local notation "Λᵣ" => (Λₖ : Sym tagModel.den (Arg.cls (Arg.rel cl cl)))

/-- ✱61·1 is not a theorem for every Lean function P of two classes, in any system, at λ = R̂(R ⪽ P): the member on the
    right holds of it, and the other asserts that some φ! gives P. -/
theorem not_qthm_star61_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (iff (symHolds (symParts (fun R P => R ⪽ₖ P) P) 𝐑𝐥ₖ P)
        (symParts (fun R P => R ⪽ₖ P) P =ₖ fun R => R ⪽ₖ P)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp ((Arg.isKind _).reflX (qrelRl.1.1 taggedRel))
    (qiffMpr (qthm_withRed (h taggedRel)))) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱61·11 is not a theorem for every Lean function P of two classes, in any system, likewise. -/
theorem not_qthm_star61_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl),
      QThm S (iff (symHolds (symParts (fun R P => QF.and (R ⪽ₖ P) (∃̇!ₖ R)) P) 𝐑𝐥𝐞𝐱ₖ P)
        (symParts (fun R P => QF.and (R ⪽ₖ P) (∃̇!ₖ R)) P =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp ((Arg.isKind _).reflX (qrelRlEx.1.1 taggedRel))
    (qiffMpr (qthm_withRed (h taggedRel)))) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))
/-- ✱61·12 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl'P. -/
theorem not_qthm_star61_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => lam =ₖ fun R => R ⪽ₖ P) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·13 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl ex'P.
    -/
theorem not_qthm_star61_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => lam =ₖ fun R => QF.and (R ⪽ₖ P) (∃̇!ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·14 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl'P. -/
theorem not_qthm_star61_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symE (𝐑𝐥ₖ ʻₖ P)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfnGiven _ _))
/-- ✱61·15 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl ex'P.
    -/
theorem not_qthm_star61_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symE (𝐑𝐥𝐞𝐱ₖ ʻₖ P)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qfnGiven _ _))
/-- ✱61·2 is not a theorem for every Lean function P of two classes, in any system, at R = Λ̇: Λ̇ ⪽ P holds, and Λ̇ ∈
    Rl'P asserts that some φ! gives P; -/
theorem not_qthm_star61_2_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (iff (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => O₂ ∈ₖ lam) (O₂ ⪽ₖ P)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (QThm.mp (qsym25_12 taggedRel) (qiffMpr (qthm_withRed (h taggedRel)))))
/-- nor for every R, at P = V̇: R ⪽ V̇ holds, and R ∈ Rl'V̇ asserts that some φ! gives R. -/
theorem not_qthm_star61_2_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (iff (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => R ∈ₖ lam) (R ⪽ₖ W₂)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qrsubUniv taggedRel) (qiffMpr (qthm_withRed (h taggedRel))))
    (qdescOut _ fun _ => qmemGiven _ _))
/-- ✱61·24 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl ex'P.
    -/
theorem not_qthm_star61_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => symDesc (𝐑𝐥ₖ ʻₖ P) fun μ =>
        symDesc (ιₖ ʻₖ O₂) fun ν => lam =ₖ μ −ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·3 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl'P. -/
theorem not_qthm_star61_3_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => O₂ ∈ₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·31 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl'P. -/
theorem not_qthm_star61_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => ∃!ₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·34 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl'P. -/
theorem not_qthm_star61_34_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => P ∈ₖ lam) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·362 is not a theorem for every Lean function x of a class of classes, in any system, although a predicative
    function gives the other letter: it is a proposition about x ↓ y; -/
theorem not_qthm_star61_362_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl), QThm S (symDesc (symFnCouple 𝐑𝐥ₖ x V₂) fun lam => symDesc (ιₖ ʻₖ O₃) fun μ =>
        symDesc (symFnCouple ιₖ x V₂) fun ν => lam =ₖ μ ∪ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qcoupleViaGiven _) (QL.t3_26 _ _)))
/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star61_362_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl), QThm S (symDesc (symFnCouple 𝐑𝐥ₖ V₂ y) fun lam => symDesc (ιₖ ʻₖ O₃) fun μ =>
        symDesc (symFnCouple ιₖ V₂ y) fun ν => lam =ₖ μ ∪ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qcoupleViaGiven _) (QL.t3_27 _ _)))
/-- ✱61·37 is not a theorem for every Lean function x of a class of classes, in any system, although a predicative
    function gives the other letter: it is a proposition about x ↓ y; -/
theorem not_qthm_star61_37_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnCouple 𝐑𝐥𝐞𝐱ₖ x V₂) fun lam => symDesc (symFnCouple ιₖ x V₂) fun μ => lam =ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qcoupleViaGiven _) (QL.t3_26 _ _)))
/-- nor for every y, although one gives the other letter. -/
theorem not_qthm_star61_37_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnCouple 𝐑𝐥𝐞𝐱ₖ V₂ y) fun lam => symDesc (symFnCouple ιₖ V₂ y) fun μ => lam =ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qcoupleViaGiven _) (QL.t3_27 _ _)))
/-- ✱61·39 is not a theorem for every Lean function x of a class of classes, in any system, although predicative
    functions give the other letters: it is a proposition about x ↓ y ⊍ z ↓ w; -/
theorem not_qthm_star61_39_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnCouples 𝐑𝐥ₖ x V₂ V₂ V₂) fun lam => symDesc (ιₖ ʻₖ O₃) fun μ =>
        symDesc (symFnCouple ιₖ x V₂) fun ν => symDesc (symFnCouple ιₖ V₂ V₂) fun ρ =>
          symDesc (symFnCouples ιₖ x V₂ V₂ V₂) fun σ => lam =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qcouplesViaGiven _)
    (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
/-- nor for every y, although they give the other letters; -/
theorem not_qthm_star61_39_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnCouples 𝐑𝐥ₖ V₂ y V₂ V₂) fun lam => symDesc (ιₖ ʻₖ O₃) fun μ =>
        symDesc (symFnCouple ιₖ V₂ y) fun ν => symDesc (symFnCouple ιₖ V₂ V₂) fun ρ =>
          symDesc (symFnCouples ιₖ V₂ y V₂ V₂) fun σ => lam =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qcouplesViaGiven _)
    (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))))
/-- nor for every z, likewise; -/
theorem not_qthm_star61_39_without_given_z (S : Sys tagModel.den) :
    ¬ ∀ z : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnCouples 𝐑𝐥ₖ V₂ V₂ z V₂) fun lam => symDesc (ιₖ ʻₖ O₃) fun μ =>
        symDesc (symFnCouple ιₖ V₂ V₂) fun ν => symDesc (symFnCouple ιₖ z V₂) fun ρ =>
          symDesc (symFnCouples ιₖ V₂ V₂ z V₂) fun σ => lam =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qcouplesViaGiven _)
    (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- nor for every w, likewise. -/
theorem not_qthm_star61_39_without_given_w (S : Sys tagModel.den) :
    ¬ ∀ w : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnCouples 𝐑𝐥ₖ V₂ V₂ V₂ w) fun lam => symDesc (ιₖ ʻₖ O₃) fun μ =>
        symDesc (symFnCouple ιₖ V₂ V₂) fun ν => symDesc (symFnCouple ιₖ V₂ w) fun ρ =>
          symDesc (symFnCouples ιₖ V₂ V₂ V₂ w) fun σ => lam =ₖ μ ∪ₖ ν ∪ₖ ρ ∪ₖ σ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qsyl (qcouplesViaGiven _)
    (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
/-- ✱61·4 is not a theorem for every Lean function R of two classes, in any system, at P = Q = V̇: V̇ ∈ Rl'V̇ and R ⪽
    V̇ hold, and R ∈ Rl'V̇ asserts that some φ! gives R. -/
theorem not_qthm_star61_4_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (imp (QF.and (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => W₂ ∈ₖ lam) (R ⪽ₖ W₂))
        (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => R ∈ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (q61_34 qgivenRUniv) (qrsubUniv taggedRel))
    (qthm_withRed (h taggedRel))) (qdescOut _ fun _ => qmemGiven _ _))
/-- ✱61·43 is not a theorem for every Lean function Q of two classes, in any system, at P = R = V̇: Q ⊍ V̇ ∈ Rl'V̇
    holds, and Q ∈ Rl'V̇ asserts that some φ! gives Q; -/
theorem not_qthm_star61_43_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ Q : Sym tagModel.den (.rel cl cl),
      QThm S (iff (QF.and (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => Q ∈ₖ lam) (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => W₂ ∈ₖ lam))
        (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => Q ⊍ₖ W₂ ∈ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qrsubUniv _) (qiffMpr (q61_2 qgivenRUniv (qgivenRUnion _ _))))
    (qiffMpr (qthm_withRed (h taggedRel)))) (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => qmemGiven _ _)))
/-- nor for every R, at P = Q = V̇, likewise. -/
theorem not_qthm_star61_43_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (iff (QF.and (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => W₂ ∈ₖ lam) (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => R ∈ₖ lam))
        (symDesc (𝐑𝐥ₖ ʻₖ W₂) fun lam => W₂ ⊍ₖ R ∈ₖ lam)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qrsubUniv _) (qiffMpr (q61_2 qgivenRUniv (qgivenRUnion _ _))))
    (qiffMpr (qthm_withRed (h taggedRel)))) (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qmemGiven _ _)))
/-- ✱61·5 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl'P. -/
theorem not_qthm_star61_5_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => ṡʻlam =ₖ P) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·501 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl
    ex'P. -/
theorem not_qthm_star61_501_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symDesc (𝐑𝐥𝐞𝐱ₖ ʻₖ P) fun lam => ṡʻlam =ₖ P) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·51 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl'P. -/
theorem not_qthm_star61_51_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => ṗʻlam =ₖ O₂) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
/-- ✱61·52 is not a theorem for every Lean function Q of two classes, in any system, at λ = Λ: ṡ'Λ ⪽ Q holds, and Λ ⊂
    Rl'Q is a proposition about Rl'Q. -/
theorem not_qthm_star61_52_without_given (S : Sys tagModel.den) :
    ¬ ∀ Q : Sym tagModel.den (.rel cl cl), QThm S (iff (ṡʻΛᵣ ⪽ₖ Q) (symDesc (𝐑𝐥ₖ ʻₖ Q) fun μ => Λᵣ ⊂ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (QThm.mp (QThm.mp (qnoneIn _) (qiffMpr (q41_151 Λᵣ taggedRel)))
    (qiffMp (qthm_withRed (h taggedRel)))))
/-- ✱61·53 is not a theorem for every Lean function Q of two classes, in any system, at λ = Λ: Q ⪽ ṗ'Λ holds, and Q ∈
    p'Rl''Λ asserts that some φ! gives Q. -/
theorem not_qthm_star61_53_without_given (S : Sys tagModel.den) :
    ¬ ∀ Q : Sym tagModel.den (.rel cl cl), QThm S (iff (Q ⪽ₖ ṗʻΛᵣ) (Q ∈ₖ pʻ𝐑𝐥ₖ ʻʻₖ Λᵣ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qnoneIn _) (qiffMpr (q41_15 Λᵣ taggedRel)))
    (qiffMp (qthm_withRed (h taggedRel)))) (qmemGiven _ _))
/-- ✱61·7 is not a theorem for every Lean function P of two classes, in any system: it is a proposition about Rl'P. -/
theorem not_qthm_star61_7_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (𝐑𝐥ₖ ʻₖ P) fun lam => symDesc (𝐂𝐥ₖ ʻₖ 𝐑𝐞𝐥ₖ) fun μ => lam ∈ₖ μ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))
end CounterModels
end PM

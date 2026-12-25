import PM.Star74
import PM.KindSubrelations
/-!
  ✱80: elementary properties of selections (1910 print, pp. 505–518; summary pp. 505–506, numbered items pp. 506–518).
  The print has 76 numbered items: the definition ✱80·01 (p. 506) and 75 propositions, ✱80·1 to ✱80·94.

    ✱80·01   P_Δ = λ̂κ̂{λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ}   Df   (`QF.symSelections`, `P𝚫ₖ`)
  PM calls P_Δ'κ the class of "P-selections from κ" (p. 502): the one-many relations contained in P whose converse
  domain is κ. PM's S is `T` in Lean, where S names the system, and λ is `lam`.

  State of the file: the definition, and what follows from it for the proofs. The propositions are still to be stated.

  Types. P relates things of any kind to things of any kind (`Arg`, PM/Star38.lean), and κ is a class of things of the
  second. So P_Δ'κ is a class of relations of the type of P, and P_Δ a relation of such classes to classes of the type
  of κ. P may be ∈, or F, or itself a relation of relations. The κ of ✱80·84 is a class of classes, and P_Δ''κ a class
  of classes of relations. In ✱80·83 Λ is the null-class of relations.

  Conditions that PM does not print. 37 of the 75 have a premise, on 69 letters in all: that some φ! gives the letter
  (`symGiven`), as PM proves of every class and relation (✱20·151, ✱21·151).
  - On P: ✱80·14, ·21, ·26, ·28 and ·73; on Q: ·16; on M: ·71; on κ: ·24; on λ: ·6 and ·761; on β: ·94.
  - On P and κ: ✱80·11, ·12, ·23 and ·84; on P, Q and κ: ·15, ·17 and ·22; on P and y: ·45; on P, y and z: ·92; on P, α
    and β: ·82.
  - On κ and λ: ✱80·52, ·53, ·54, ·62, ·621, ·63, ·64, ·66, ·67, ·69, ·7, ·731 and ·75; on M, κ and λ: ·72; on R and κ:
    ·77 and ·771.
  In each the proposition implies, for some values of the other letters, that some φ! gives the letter. P_Δ'κ is a
  description, and a proposition about it asserts that predicative functions give P and κ (`qselsGiven`). So "R ∈ P_Δ'κ"
  in a hypothesis gives P, κ and R, and the other 38 ask nothing of their letters.

  Scope, as in PM/Star51.lean: each printed P_Δ'κ, Rl'P, ᗡ⃖'κ, D'R, ᗡ'R, R'y, P⃗'y, ι'y and x ↓ y has the smallest
  printed proposition around it as its scope, and the description written first has the larger scope. In ✱80·01 and
  ✱80·1 that proposition is "λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ". In "Λ̇ ∼∈ P_Δ'κ" of ✱80·28 it is the whole, and in "∼(κ ⊂
  ᗡ'P)" of ✱80·21 it is "κ ⊂ ᗡ'P". In P_Δ'ι'y, P_Δ'(κ − ι'y), P_Δ'(ι'y ∪ ι'z), Q_Δ'ᗡ'Q and ᗡ'ṡ'P_Δ'κ the inner
  description has the scope of ✱30·02 (`QF.symFnVia`, `QF.symFnUnion`). In (R'y) ↓ y the description R'y has the scope R
  = (R'y) ↓ y, as in ✱71·6. A chain of ≡ or of = is the product of its links. ṡ'λ is the relation that ✱41·02 defines,
  and no description.

  Brackets. R ⊍ S ↾ (λ − κ) of ✱80·651 is R ⊍ {S ↾ (λ − κ)}, R ↾ α ⊍ S ↾ −α of ✱80·36 is (R ↾ α) ⊍ (S ↾ −α), and M ∸ P ↾
  λ of ✱80·74 and ✱80·75 is M ∸ (P ↾ λ), as the Dem.s use them.

  The print. The statements, hints and Dem.s are those of the Gutenberg #78050 transcription, which was compared, for
  the text audit, with the page images of a scan of the 1910 print; ✱80·1 to ✱80·17 (p. 506) were read on the image
  again. In ✱80·13 the transcription has "λ P_Δ'κ" for the λ P_Δ κ of the print. The other differences known are in
  Dem.s and in the text between them.

  Names: `q80_1` is ✱80·1, and so on.
-/
namespace PM
namespace QF
open Arg (Sym)
variable {V : Ty → Type} {k l : Arg}
/-- ✱80·01 `P_Δ = λ̂κ̂{λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ} Df` (p. 506). Rl'P and ᗡ⃖'κ are descriptions, and the scope of each
    is the printed proposition λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ. P is a relation between things of any two kinds. -/
@[reducible] def symSelections (P : Sym V (.rel k l)) : Sym V (.rel (.cls (.rel k l)) (.cls l)) := fun lam κ =>
  symDesc (symFn symRl P) fun μ => symDesc (symFn (symRelata symCdom) κ) fun ν =>
    symEq lam (symInter (symInter (symSided symOne symCls) μ) ν)
/-- The class R̂(R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ), which P_Δ'κ is (✱80·14), ᗡ'R being written as the class that it is. -/
@[reducible] def symSelectionCls (P : Sym V (.rel k l)) (κ : Sym V (.cls l)) : Sym V (.cls (.rel k l)) := fun R =>
  QF.and (QF.and (symMem R (symSided symOne symCls)) (symRSub R P)) (symEq (symCdomCls R) κ)
end QF
/-- `P𝚫ₖ`, PM's P_Δ (✱80·01) -/
scoped postfix:max "𝚫ₖ" => QF.symSelections
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {j k l m : Arg}

/-! ## The sign P_Δ -/
section Sign
variable (P : Sym V (.rel k l)) (κ : Sym V (.cls l))
/-- `R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ` is extensional in R, -/
theorem qselsExt [Reducibility S] : Kind.Ext S (Arg.el (.rel k l)) (symSelectionCls P κ) :=
  Kind.ext_and (Kind.ext_and (qextMem _) (qextRSubL P)) (qkfunCdom.ext (Kind.ext_eqL (Arg.isKind _) κ))
/-- so that a predicative function gives the class R̂(R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ), whatever P and κ are; and
    identical κ have identical classes. -/
theorem qkfunSels [Reducibility S] : KFun S (symSelectionCls P) :=
  .ofCls (fun κ => qselsExt P κ) fun _ => Kind.ext_and (Kind.ext_const _) (Kind.ext_eqR (Arg.isKind _) _)
/-- R is a member of that class if and only if R ∈ 1 → Cls, R ⪽ P and ᗡ'R = κ, for any R, P and κ. -/
theorem qselsIn [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (R ∈ₖ symSelectionCls P κ) (symSelectionCls P κ R)) :=
  qsymMem (qselsExt P κ) (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qmemGiven R _))
/-- λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ is extensional in λ and in κ. -/
theorem qselsExtRel [Reducibility S] : (∀ κ, Kind.Ext S (Arg.el (.cls (.rel k l))) fun lam => P𝚫ₖ lam κ) ∧
    ∀ lam, Kind.Ext S (Arg.el (.cls l)) (P𝚫ₖ lam) :=
  ⟨fun κ => Kind.ext_desc (F := fun μ lam => symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ ((𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ) ∩ₖ ν) (𝐑𝐥ₖ ʻₖ P)
      fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _,
    fun lam => Kind.ext_desc (F := fun μ κ => symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ ((𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ) ∩ₖ ν) (𝐑𝐥ₖ ʻₖ P)
      fun _ => qextDescCond (fun ν κ => symHolds ν ᗡₖ⃖ₖ κ) (fun ν => qextHoldsR ᗡₖ⃖ₖ ν) _⟩
/-- (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ, with the classes that Rl'P and ᗡ⃖'κ are, is the class R̂(R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ). -/
theorem qselsParts [Reducibility S] :
    QThm S (((𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ fun R => R ⪽ₖ P) ∩ₖ symRelCls ᗡₖ κ =ₖ symSelectionCls P κ) :=
  qsymEqI (qgivenInter _ _) ((qkfunSels P).1 κ) fun φ =>
    have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p φ
    qiffTrans (qsym22_33 _ _ _) (qiffTrans (qandIffCongr (qiffTrans (qsym22_33 _ _ _)
        (qandCongrR _ (qrelRl.partAt P φ)))
      (qiffTrans (qmemRelata ᗡₖ κ _) (qiffTrans (qrelCdom.val κ g) (qsym13_16 _ _))))
      (qiffSymm (qselsIn P κ _)))
/-- λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ asserts that predicative functions give P and κ, Rl'P and ᗡ⃖'κ being descriptions, -/
theorem qselsLetters [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (imp (P𝚫ₖ lam κ) (QF.and (symGiven P) (symGiven κ))) :=
  let G := fun μ => symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ ((𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ) ∩ₖ ν
  qcomp (qsyl (Kind.descE G) (qfnGiven 𝐑𝐥ₖ P)) (qdescOut (G := G) _ fun _ => qsyl (Kind.descE _) (qfnGiven ᗡₖ⃖ₖ κ))
/-- and that one gives λ. -/
theorem qselsRelGiven [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (imp (P𝚫ₖ lam κ) (QF.and (symGiven lam) (symGiven κ))) :=
  let G := fun μ => symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ ((𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ) ∩ₖ ν
  qcomp (qdescOut (G := G) _ fun _ => qdescOut _ fun _ => qeqGivenL lam _) (qsyl (qselsLetters P κ lam) (QL.t3_27 _ _))
/-- `λ P_Δ κ . ≡ . λ = R̂(R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ)`, with the factors that predicative functions give P and κ, for
    any P, κ and λ. -/
theorem qselsAt [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (iff (symHolds lam P𝚫ₖ κ)
    (QF.and (QF.and (symGiven P) (symGiven κ)) (lam =ₖ symSelectionCls P κ))) :=
  have g := qselsLetters (S := S) P κ lam
  have u := qrelRl.at2Under (qrelRelata ᗡₖ) (QL.t3_26 (symGiven P) (symGiven κ)) (QL.t3_27 _ _)
    (G := fun μ ν => lam =ₖ ((𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ) ∩ₖ ν)
    (fun ν => (KMap.comp (F := fun β => β ∩ₖ ν) (qmapInterL ν) (qmapInterR _)).ext (Kind.ext_eqR (Arg.isKind _) lam))
    fun _ => (qmapInterR _).ext (Kind.ext_eqR (Arg.isKind _) lam)
  have e := qimpIffTransR u (QThm.mp (qselsParts P κ) ((Arg.isKind _).congrR _ _ lam))
  qiffTrans (qsymHoldsAny (qselsExtRel P).1 (qselsExtRel P).2 (qselsRelGiven P κ lam))
    (qiffI (qcomp g (qmpIff (QL.t2_08 _) (qsyl g e))) (qmprIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) e)))
/-- A proposition about P_Δ'κ asserts that predicative functions give P and κ. -/
theorem qselsGiven [Reducibility S] (G : Sym V (.cls (.rel k l)) → QF V) :
    QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) G) (QF.and (symGiven P) (symGiven κ))) :=
  qsyl (qsyl (Kind.descE G) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun χ => qsyl (qiffMp (qselsAt P κ (Arg.app _ χ)))
    (QL.t3_26 _ _)) (qiffMp (q10_23 _ _)))
end Sign
/-! ### P_Δ'κ is the class R̂(R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ) -/
section Values
variable {H : QF V} {P : Sym V (.rel k l)} {κ : Sym V (.cls l)}
/-- P_Δ belongs to that class as a function of κ, for a P that a predicative function gives. -/
theorem qrelSels [Reducibility S] (hP : QThm S (symGiven P)) : KRel S P𝚫ₖ (symSelectionCls P) :=
  ⟨qkfunSels P, fun φ θ => qiffTrans (qselsAt P _ (Arg.app _ φ))
    (qand_true_left (qandI hP ((Arg.isKind _).red_p θ)))⟩
/-- G(P_Δ'κ) is G of the class under H, if H implies that predicative functions give P and κ, for an extensional G. -/
theorem qselsUnder [Reducibility S] (hP : QThm S (imp H (symGiven P))) (hκ : QThm S (imp H (symGiven κ)))
    {G : Sym V (.cls (.rel k l)) → QF V} (hG : Kind.Ext S (Arg.el (.cls (.rel k l))) G) :
    QThm S (imp H (iff (symDesc (P𝚫ₖ ʻₖ κ) G) (G (symSelectionCls P κ)))) :=
  qdescPutUnder hG (qput ((qkfunSels P).1 κ)) fun χ =>
    qimpIffTransL (qiffTrans (qselsAt P κ (Arg.app _ χ)) (QL.t4_3 _ _))
      (qimpIffSymm (qsyl (qcomp hP hκ) (QL.t4_73 _ _)))
/-- G(P_Δ'κ) implies G of the class, for any P and κ and an extensional G. -/
theorem qselsOut [Reducibility S] {G : Sym V (.cls (.rel k l)) → QF V}
    (hG : Kind.Ext S (Arg.el (.cls (.rel k l))) G) : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) G) (G (symSelectionCls P κ))) :=
  qimpOfUnder (qselsGiven P κ G) (qselsUnder (QL.t3_26 _ _) (QL.t3_27 _ _) hG)
/-- ✱80·14 for any P, κ and R, with the class that ᗡ'R is: `R ∈ P_Δ'κ . ≡ . R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ`, the second
    member with the factor that a predicative function gives P. -/
theorem qselsMem [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls l)) (R : Sym V (.rel k l)) :
    QThm S (iff (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (QF.and (symGiven P) (symSelectionCls P κ R))) :=
  qiffI (qcomp (qsyl (qselsGiven P κ _) (QL.t3_26 _ _)) (qsyl (qselsOut (qextMemCls R)) (qiffMp (qselsIn P κ R))))
    (qmprIff (qsyl (QL.t3_27 _ _) (qiffMpr (qselsIn P κ R)))
      (qselsUnder (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qeqGivenR _ κ))) (qextMemCls R)))
/-- G{P_Δ'E(ιY)(ΦY)} is G of the class for EX under H, if H implies that a predicative function gives P and that
    (ιY)(ΦY) = X, for an extensional G and an E that preserves identity and whose values at the values of the variable
    predicative functions give. The inner description has the scope of ✱30·02. -/
theorem qselsVia [Reducibility S] (hP : QThm S (imp H (symGiven P))) {E : Sym V j → Sym V (.cls l)} (hE : KMap S E)
    (hg : ∀ θ, QThm S (symGiven (E (Arg.app j θ)))) {Φ : Sym V j → QF V} {X : Sym V j}
    (hX : QThm S (imp H (symDesc Φ fun T => T =ₖ X)))
    {G : Sym V (.cls (.rel k l)) → QF V} (hG : Kind.Ext S (Arg.el (.cls (.rel k l))) G) :
    QThm S (imp H (iff (symDesc (symFnVia P𝚫ₖ E Φ) G) (G (symSelectionCls P (E X))))) :=
  qsyl (qcomp hP hX) (qexR fun θ =>
    have a := QL.t3_27 (symGiven P) (QF.and (symAll fun T => iff (Φ T) (T =ₖ Arg.app j θ)) (Arg.app j θ =ₖ X))
    have c := qsyl a (QL.t3_27 _ _)
    qimpIffTrans (qdescPutUnder hG (qput ((qkfunSels P).1 (E (Arg.app j θ)))) fun χ =>
      qimpIffTrans (qsyl a (qsyl (QL.t3_26 _ _)
          ((Arg.isKind j).descUnder (hE.ext (qextHoldsR P𝚫ₖ (Arg.app _ χ))) θ)))
        (qimpIffTransL (qiffTrans (qselsAt P _ (Arg.app _ χ)) (QL.t4_3 _ _))
          (qimpIffSymm (qsyl (qcomp (QL.t3_26 _ _) (qput (hg θ))) (QL.t4_73 _ _)))))
      (qsyl c (hE.ext ((qkfunSels P).ext hG) _ _)))
/-- A proposition about P_Δ'E(ιY)(ΦY) asserts that a predicative function gives P, and E!(ιY)(ΦY). -/
theorem qselsViaGiven [Reducibility S] (P : Sym V (.rel k l)) (E : Sym V j → Sym V (.cls l)) (Φ : Sym V j → QF V)
    (G : Sym V (.cls (.rel k l)) → QF V) :
    QThm S (imp (symDesc (symFnVia P𝚫ₖ E Φ) G) (QF.and (symGiven P) (symE Φ))) :=
  qsyl (qsyl (Kind.descE G) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun χ => qcomp
      (qdescOut Φ fun φ => qsyl (qiffMp (qselsAt P (E (Arg.app j φ)) (Arg.app _ χ)))
        (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (Kind.descE _)) (qiffMp (q10_23 _ _)))
/-- `qselsMem` for P_Δ'E(ιY)(ΦY), under H, if H implies (ιY)(ΦY) = X, for any P and R and an E as in `qselsVia`. -/
theorem qselsViaMem [Reducibility S] {E : Sym V j → Sym V (.cls l)} (hE : KMap S E)
    (hg : ∀ θ, QThm S (symGiven (E (Arg.app j θ)))) {Φ : Sym V j → QF V} {X : Sym V j}
    (hX : QThm S (imp H (symDesc Φ fun T => T =ₖ X))) (R : Sym V (.rel k l)) :
    QThm S (imp H (iff (symDesc (symFnVia P𝚫ₖ E Φ) fun μ => R ∈ₖ μ)
      (QF.and (symGiven P) (symSelectionCls P (E X) R)))) :=
  qiffOfBothH (r := symGiven P) (qsyl (qselsViaGiven P E Φ _) (QL.t3_26 _ _)) (QL.t3_26 _ _) (QThm.mp (
    qimpIffTrans (qselsVia (QL.t3_26 (symGiven P) H) hE hg (qsyl (QL.t3_27 _ _) hX) (qextMemCls R))
      (qimpIffTransL (qselsIn _ _ _) (qimpIffTransR (qsyl (QL.t3_26 _ _) (QL.t4_73 _ (symGiven P)))
        (QL.t4_3 _ _)))) (QL.t3_3 _ _ _))
end Values
/-! ### What R ∈ P_Δ'κ says, under a hypothesis -/
section Facts
variable {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)))
include h
/-- From R ∈ P_Δ'κ under H (✱80·14): R ∈ 1 → Cls under H, -/
theorem qselsOne [Reducibility S] : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qsyl (qsyl h (qiffMp (qselsMem P κ R))) (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
/-- R ⪽ P under H, -/
theorem qselsSub [Reducibility S] : QThm S (imp H (R ⪽ₖ P)) :=
  qsyl (qsyl h (qiffMp (qselsMem P κ R))) (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
/-- ᗡ'R = κ under H, for the class that ᗡ'R is, -/
theorem qselsCdom [Reducibility S] : QThm S (imp H (symCdomCls R =ₖ κ)) :=
  qsyl (qsyl h (qiffMp (qselsMem P κ R))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
/-- and that predicative functions give P -/
theorem qselsGivenRel [Reducibility S] : QThm S (imp H (symGiven P)) :=
  qsyl (qsyl h (qselsGiven P κ _)) (QL.t3_26 _ _)
/-- and κ. -/
theorem qselsGivenCls [Reducibility S] : QThm S (imp H (symGiven κ)) :=
  qsyl (qsyl h (qselsGiven P κ _)) (QL.t3_27 _ _)
end Facts
/-- R ∈ P_Δ'κ under H, if H implies that a predicative function gives P, R ∈ 1 → Cls, R ⪽ P and ᗡ'R = κ, for the class
    that ᗡ'R is (✱80·14). -/
theorem qselsMake [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (hP : QThm S (imp H (symGiven P))) (h1 : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ))) (h2 : QThm S (imp H (R ⪽ₖ P)))
    (h3 : QThm S (imp H (symCdomCls R =ₖ κ))) : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) :=
  qsyl (qcomp hP (qcomp (qcomp h1 h2) h3)) (qiffMpr (qselsMem P κ R))
/-- From R ∈ P_Δ'κ under H: R ⪽ P ↾ κ under H (✱80·291). -/
theorem qselsLim [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) : QThm S (imp H (R ⪽ₖ P ↾ₖ κ)) :=
  q10_11_21 fun φ => q10_11_21 fun θ =>
    let p := symHolds (Arg.app k φ) R (Arg.app l θ)
    have a : QThm S (imp H (imp p (symHolds (Arg.app k φ) P (Arg.app l θ)))) := qsyl (qselsSub h)
      (q11_1 (fun φ θ => imp (symHolds (Arg.app k φ) R (Arg.app l θ)) (symHolds (Arg.app k φ) P (Arg.app l θ))) φ θ)
    have b : QThm S (imp H (imp p (Arg.app l θ ∈ₖ κ))) := qimpImpTrans
      (qput (qsyl (q10_24 (fun φ => symHolds (Arg.app k φ) R (Arg.app l θ)) φ) (qiffMpr (qsym33_131 R _))))
      (qsyl (qsyl (qselsCdom h) (qextMemCls (Arg.app l θ) _ _)) (QL.t3_26 _ _))
    qsyl (qsyl (qcomp a b) (QL.t3_43 _ _ _)) (qimpCongr (QL.t2_08 _) (qiffMpr (qsym35_101 P κ _ _)))
end PM

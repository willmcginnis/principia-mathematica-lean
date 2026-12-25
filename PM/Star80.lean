import PM.Star74
import PM.KindSubrelations
/-!
  ✱80: elementary properties of selections (1910 print, pp. 505–518; summary pp. 505–506, numbered items pp. 506–518).
  The print has 76 numbered items: the definition ✱80·01 (p. 506) and 75 propositions, ✱80·1 to ✱80·94.

    ✱80·01   P_Δ = λ̂κ̂{λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ}   Df   (`QF.symSelections`, `P𝚫ₖ`)
  PM calls P_Δ'κ the class of "P-selections from κ" (p. 502): the one-many relations contained in P whose converse
  domain is κ. PM's S is `T` in Lean, where S names the system, and λ is `lam`.

  State of the file: a draft. All 75 are stated; a proof that is still to be written is `sorry`.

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

/-! ## ✱80·1 to ✱80·17 -/
section First
variable (P Q R : Sym V (.rel k l)) (κ : Sym V (.cls l))
/-- ✱80·1 `⊢ : λ P_Δ κ . ≡ . λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ` [✱21·3 . (✱80·01)] The hint, for any λ, P and κ: each member
    asserts that predicative functions give the three. -/
theorem q80_1 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (iff (symHolds lam P𝚫ₖ κ)
    (symDesc (𝐑𝐥ₖ ʻₖ P) fun μ => symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ ∩ₖ ν)) :=
  qsymHoldsAny (qselsExtRel P).1 (qselsExtRel P).2 (qselsRelGiven P κ lam)
/-- ✱80·11 `⊢ . P_Δ'κ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ` [✱80·1 . ✱30·3] P and κ have the premise that some φ! gives each, which
    PM does not print. -/
theorem q80_11 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (symDesc (P𝚫ₖ ʻₖ κ) fun lam => symDesc (𝐑𝐥ₖ ʻₖ P) fun μ =>
      symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ ∩ₖ ν) :=
  QThm.mp (QThm.mp (QThm.mp (qandI (qandI hP hκ) ((Arg.isKind _).reflX ((qkfunSels P).1 κ)))
    (qiffMpr (qselsAt P κ (symSelectionCls P κ)))) (qiffMp (q80_1 P κ (symSelectionCls P κ))))
      (qiffMpr (((qrelSels hP).is hκ).at ((qselsExtRel P).1 κ)))
/-- ✱80·12 `⊢ . E!P_Δ'κ` [✱80·11 . ✱14·21] P and κ have the premise that some φ! gives each, which PM does not print.
    -/
theorem q80_12 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (symE (P𝚫ₖ ʻₖ κ)) :=
  ((qrelSels hP).is hκ).exists1
/-- ✱80·13 `⊢ : λ P_Δ κ . ≡ . λ = P_Δ'κ` [✱80·12 . ✱30·4] Nothing is asked of P and κ, although ✱80·12, which the hint
    cites, has a premise on each. -/
theorem q80_13 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (iff (symHolds lam P𝚫ₖ κ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => lam =ₖ μ)) :=
  qiffOfBoth (r := QF.and (symGiven P) (symGiven κ)) (qsyl (qiffMp (qselsAt P κ lam)) (QL.t3_26 _ _))
    (qselsGiven P κ _) (qimpIffTransL (qiffTrans (qselsAt P κ lam) (QL.t4_3 _ _))
      (qimpIffTrans (qimpIffSymm (QL.t4_73 _ _))
        (qimpIffSymm (qselsUnder (QL.t3_26 _ _) (QL.t3_27 _ _) (Kind.ext_eqR (Arg.isKind _) lam)))))
/-- ✱80·14 `⊢ : R ∈ P_Δ'κ . ≡ . R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ` [✱80·11 . ✱20·43 . ✱22·33 . ✱61·2 . ✱33·61] By
    `qselsMem`. P has the premise that some φ! gives it, which PM does not print; it is for the implication from right
    to left. -/
theorem q80_14 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (iff (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ P)) (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ κ))) :=
  qiffTrans (qselsMem P κ R) (qiffTrans (qand_true_left hP) (QThm.mp (qsyl (qsyl (QL.t3_26 _ _) (qmemGiven R _))
    (qimpIffSymm (qrelCdom.atUnder (QL.t2_08 _) (Kind.ext_eqL (Arg.isKind _) κ)))) (qiffMp (QL.t5_32 _ _ _))))
/-- ✱80·15 `⊢ : P ⪽ Q . ⊃ . P_Δ'κ ⊂ Q_Δ'κ` [✱80·14] P, Q and κ have the premise that some φ! gives each, which PM does
    not print. -/
theorem q80_15 [Reducibility S] {P Q : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hQ : QThm S (symGiven Q))
    {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) : QThm S (imp (P ⪽ₖ Q)
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ ⊂ₖ ν)) := sorry
/-- ✱80·16 `⊢ : R ∈ P_Δ'κ . R ⪽ Q . ⊃ . R ∈ Q_Δ'κ`. Q has the premise that some φ! gives it, which PM does not print. -/
theorem q80_16 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (R ⪽ₖ Q)) (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) :=
  sorry
/-- ✱80·17 `⊢ : Q ⪽ P . ⊃ . Q_Δ'κ = P_Δ'κ ∩ Rl'Q`. P, Q and κ have the premise that some φ! gives each, which PM does
    not print. -/
theorem q80_17 [Reducibility S] {P Q : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hQ : QThm S (symGiven Q))
    {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) : QThm S (imp (Q ⪽ₖ P) (symDesc (Q𝚫ₖ ʻₖ κ) fun lam =>
      symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (𝐑𝐥ₖ ʻₖ Q) fun ν => lam =ₖ μ ∩ₖ ν)) := sorry

/-! ## ✱80·2 to ✱80·291 -/
/-- ✱80·2 `⊢ : ∃!P_Δ'κ . ⊃ . κ ⊂ ᗡ'P`. -/
theorem q80_2 [Reducibility S] :
    QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) :=
  qsyl (qiffMp (qdescSome _)) (QThm.mp (q10_11 fun φ =>
    have h := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => Arg.app (.rel k l) φ ∈ₖ μ)
    qcdomPut (qselsGivenRel h) (qextSubR κ) (qmpIff (qsyl (qselsSub h) (qcdomMono _ P))
      (qsyl (qselsCdom h) (qextSubL _ _ _)))) (qiffMp (q10_23 _ _)))
/-- ✱80·21 `⊢ : ∼(κ ⊂ ᗡ'P) . ⊃ . P_Δ'κ = Λ` [✱80·2 . Transp] P has the premise that some φ! gives it, which PM does not
    print. Nothing is asked of κ: κ ⊂ ᗡ'P holds if none gives κ. -/
theorem q80_21 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (.neg (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) := sorry
/-- ✱80·22 `⊢ : P ↾ κ = Q ↾ κ . ⊃ . P_Δ'κ = Q_Δ'κ`. P, Q and κ have the premise that some φ! gives each, which PM does
    not print. -/
theorem q80_22 [Reducibility S] {P Q : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hQ : QThm S (symGiven Q))
    {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ =ₖ Q ↾ₖ κ)
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν)) := sorry
/-- ✱80·23 `⊢ . P_Δ'κ = (P ↾ κ)_Δ'κ`. P and κ have the premise that some φ! gives each, which PM does not print. -/
theorem q80_23 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc ((P ↾ₖ κ)𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν) := sorry
/-- ✱80·24 `⊢ : κ ⊂ ᗡ'P . Q = P ↾ κ . ⊃ . P_Δ'κ = Q_Δ'ᗡ'Q` [✱35·65 . ✱80·23] κ has the premise that some φ! gives it,
    which PM does not print. -/
theorem q80_24 [Reducibility S] {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ) (Q =ₖ P ↾ₖ κ)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ =>
      symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) := sorry
/-- ✱80·25 `⊢ : ∃!P_Δ'κ . Q = P ↾ κ . ⊃ . P_Δ'κ = Q_Δ'ᗡ'Q` [✱80·2·24] Nothing is asked of κ, although ✱80·24 has a
    premise on that letter. -/
theorem q80_25 [Reducibility S] : QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (Q =ₖ P ↾ₖ κ))
    (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) := sorry
/-- ✱80·26 `⊢ . P_Δ'Λ = ι'Λ̇`. "Note that P_Δ'Λ is a unit class, not the null-class. It is owing to this fact (as will
    appear later) that, if μ is any cardinal, μ⁰ = 1" (p. 507). P has the premise that some φ! gives it, which PM does
    not print. -/
theorem q80_26 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (P𝚫ₖ ʻₖ Λₖ) fun μ => symDesc (ιₖ ʻₖ Λ̇ₖ) fun ν => μ =ₖ ν) := sorry
/-- ✱80·27 `⊢ : ∃!κ . ⊃ . Λ̇_Δ'κ = Λ`. -/
theorem q80_27 [Reducibility S] :
    QThm S (imp (∃!ₖ κ) (symDesc ((Λ̇ₖ : Sym V (.rel k l))𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) := sorry
/-- ✱80·28 `⊢ : ∃!κ . ⊃ . Λ̇ ∼∈ P_Δ'κ`. P has the premise that some φ! gives it, which PM does not print. -/
theorem q80_28 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (∃!ₖ κ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => Λ̇ₖ ∼∈ₖ μ)) := sorry
/-- ✱80·29 `⊢ : R ∈ P_Δ'κ . ⊃ . R = R ↾ κ`. -/
theorem q80_29 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (R =ₖ R ↾ₖ κ)) := sorry
/-- ✱80·291 `⊢ : R ∈ P_Δ'κ . ⊃ . R ⪽ P ↾ κ`. -/
theorem q80_291 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (R ⪽ₖ P ↾ₖ κ)) := sorry

/-! ## ✱80·3 to ✱80·36 -/
/-- ✱80·3 `⊢ : R ∈ P_Δ'κ . y ∈ κ . ⊃ . E!R'y`. -/
theorem q80_3 [Reducibility S] (y : Sym V l) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symE (R ʻₖ y))) := sorry
/-- ✱80·31 `⊢ : R ∈ P_Δ'κ . y ∈ κ . ⊃ . R'y ∈ P⃗'y`. -/
theorem q80_31 [Reducibility S] (y : Sym V l) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ))
      (symDesc (R ʻₖ y) fun x => symDesc (P⃗ₖ ʻₖ y) fun α => x ∈ₖ α)) := sorry
/-- ✱80·32 `⊢ :. R ∈ P_Δ'κ . ⊃ : y ∈ κ . ≡ . E!R'y . ≡ . R'y ∈ P⃗'y`. -/
theorem q80_32 [Reducibility S] (y : Sym V l) : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (QF.and (iff (y ∈ₖ κ) (symE (R ʻₖ y)))
      (iff (symE (R ʻₖ y)) (symDesc (R ʻₖ y) fun x => symDesc (P⃗ₖ ʻₖ y) fun α => x ∈ₖ α)))) := sorry
/-- ✱80·33 `⊢ : R ∈ P_Δ'κ . ⊃ . D'R ⊂ P''κ`. -/
theorem q80_33 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ P ʻʻₖ κ)) := sorry
/-- ✱80·34 `⊢ : R ∈ P_Δ'κ . ⊃ . E!!R''κ . R''κ = D'R`. -/
theorem q80_34 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (QF.and (E‼ₖ R ʻʻ κ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R ʻʻₖ κ =ₖ γ))) := sorry
/-- ✱80·35 `⊢ : R ∈ P_Δ'κ . ⊃ . D'R = x̂{(∃y) . y ∈ κ . x = R'y}` [✱37·6 . ✱80·34] -/
theorem q80_35 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (𝐃ₖ ʻₖ R) fun γ =>
    γ =ₖ fun x => symEx fun y => QF.and (y ∈ₖ κ) (symDesc (R ʻₖ y) fun z => x =ₖ z))) := sorry
/-- ✱80·36 `⊢ : R, S ∈ P_Δ'κ . ⊃ . R ↾ α ⊍ S ↾ −α ∈ P_Δ'κ`. -/
theorem q80_36 [Reducibility S] (T : Sym V (.rel k l)) (α : Sym V (.cls l)) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => T ∈ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => (R ↾ₖ α) ⊍ₖ (T ↾ₖ −ₖα) ∈ₖ μ)) := sorry
end First

/-! ## ✱80·4 to ✱80·46 -/
section Couples
variable (P R : Sym V (.rel k l)) (κ : Sym V (.cls l)) (x x' : Sym V k) (y : Sym V l)
/-- ✱80·4 `⊢ : R ∈ P_Δ'κ . y ∈ κ . xRy . x'Py . ⊃ . {(R ∸ x ↓ y) ⊍ x' ↓ y} ∈ P_Δ'κ`. "This proposition is important"
    (p. 509): the selected referent of y may be replaced by any other referent of y. -/
theorem q80_4 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x R y)) (symHolds x' P y))
    (symCouple x y fun Q => symCouple x' y fun M => symDesc (P𝚫ₖ ʻₖ κ) fun μ => (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) := sorry
/-- ✱80·41 `⊢ : R ∈ P_Δ'κ . y ∈ κ . x'Py . ⊃ . [{R ∸ (R'y) ↓ y} ⊍ x' ↓ y] ∈ P_Δ'κ`. -/
theorem q80_41 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x' P y))
    (symDesc (R ʻₖ y) fun x => symCouple x y fun Q => symCouple x' y fun M => symDesc (P𝚫ₖ ʻₖ κ) fun μ =>
      (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) := sorry
/-- ✱80·42 `⊢ : ∃!P_Δ'κ . ⊃ . ṡ'P_Δ'κ = P ↾ κ`. -/
theorem q80_42 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
    (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ṡʻμ =ₖ P ↾ₖ κ)) := sorry
/-- ✱80·43 `⊢ : xPy . ≡ . x ↓ y ∈ P_Δ'ι'y`. -/
theorem q80_43 [Reducibility S] : QThm S (iff (symHolds x P y)
    (symCouple x y fun Q => symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => Q ∈ₖ μ)) :=
  qcoupleIff (Kind.ext_desc _ fun _ => qextMem _) (qholdsGiven x P y) (
    have hx := QL.t3_26 (S := S) (symGiven x) (symGiven y)
    have hy := QL.t3_27 (S := S) (symGiven x) (symGiven y)
    have s := qpairSub hx hy P
    have c := qpairCdom hx y
    have o := qoneL (H := QF.and (symGiven x) (symGiven y)) (qput (qpairOne x y))
    qimpIffSymm (qimpIffTrans (qselsViaMem (E := fun α => α) KMap.id (fun θ => (Arg.isKind _).red_p θ)
        (qiotaIs hy) (symPair x y))
      (qiffUnder (qsyl s (qsyl (QL.t3_26 _ _) (qimpCongr (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
          (QL.t2_08 _))))
        (QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (qholdsGivenM x P y)) (qcomp (qcomp (qsyl (QL.t3_26 _ _) o)
          (qmprIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) s))) (qsyl (QL.t3_26 _ _) c))) (QL.t3_3 _ _ _)))))
/-- ✱80·44 `⊢ : R ∈ P_Δ'ι'y . ⊃ . R = (R'y) ↓ y`. -/
theorem q80_44 [Reducibility S] : QThm S (imp (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ)
    (symDesc (R ʻₖ y) fun x => symCouple x y fun Q => R =ₖ Q)) := sorry
/-- ✱80·45 `⊢ . P_Δ'ι'y = ↓y''P⃗'y`. P and y have the premise that some φ! gives each, which PM does not print. -/
theorem q80_45 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {y : Sym V l}
    (hy : QThm S (symGiven y)) : QThm S (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ =>
      symDesc (P⃗ₖ ʻₖ y) fun α => μ =ₖ (↓ₖ y) ʻʻₖ α) := sorry
/-- ✱80·46 `⊢ : ∃!P_Δ'ι'y . ≡ . ∃!P⃗'y . ≡ . y ∈ ᗡ'P` [✱80·45 . ✱37·45 . ✱33·41] Nothing is asked of P and y, although
    ✱80·45 has a premise on each. -/
theorem q80_46 [Reducibility S] : QThm S (QF.and
    (iff (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => ∃!ₖ μ) (symDesc (P⃗ₖ ʻₖ y) fun α => ∃!ₖ α))
    (iff (symDesc (P⃗ₖ ʻₖ y) fun α => ∃!ₖ α) (symDesc (ᗡₖ ʻₖ P) fun γ => y ∈ₖ γ))) := sorry
end Couples

/-! ## ✱80·5 to ✱80·54 -/
section Sums
variable (P Q R T M : Sym V (.rel k l)) (κ lam : Sym V (.cls l))
/-- ✱80·5 `⊢ : κ ∩ λ = Λ . R ∈ P_Δ'κ . S ∈ Q_Δ'λ . ⊃ . R ⊍ S ∈ (P ⊍ Q)_Δ'(κ ∪ λ)`. -/
theorem q80_5 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ T ∈ₖ μ)) := sorry
/-- ✱80·51 `⊢ : λ ∩ ᗡ'P = Λ . R ∈ P_Δ'κ . S ∈ Q_Δ'λ . ⊃ . R ⊍ S ∈ (P ⊍ Q)_Δ'(κ ∪ λ)`. -/
theorem q80_51 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
      (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ T ∈ₖ μ)) := sorry
/-- ✱80·511 `⊢ : κ ∩ ᗡ'Q = Λ . λ ∩ ᗡ'P = Λ . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ . M ↾ κ = M ∩̇ P . M ↾ λ = M ∩̇ Q`. -/
theorem q80_511 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
      (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
    (QF.and (M ↾ₖ κ =ₖ M ∩̇ₖ P) (M ↾ₖ lam =ₖ M ∩̇ₖ Q))) := sorry
/-- ✱80·52 `⊢ : κ ∩ ᗡ'Q = Λ . λ ∩ ᗡ'P = Λ . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ . M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ Q_Δ'λ`. κ and λ have the
    premise that some φ! gives each, which PM does not print. -/
theorem q80_52 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp
      (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
        (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) := sorry
/-- ✱80·53 `⊢ :. κ ∩ ᗡ'Q = Λ . λ ∩ ᗡ'P = Λ . ⊃ : M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ≡ . (∃R, S) . R ∈ P_Δ'κ . S ∈ Q_Δ'λ .
    M = R ⊍ S`. κ and λ have the premise that some φ! gives each, which PM does not print. -/
theorem q80_53 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp
      (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
      (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T =>
        QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
          (M =ₖ R ⊍ₖ T)))) := sorry
/-- ✱80·54 `⊢ :. κ ∩ ᗡ'Q = Λ . λ ∩ ᗡ'P = Λ . ⊃ : R ∈ P_Δ'κ . S ∈ Q_Δ'λ . ≡ . (∃M) . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . R = M ↾ κ .
    S = M ↾ λ`. κ and λ have the premise that some φ! gives each, which PM does not print. -/
theorem q80_54 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp
      (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
      (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M =>
        QF.and (QF.and (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) := sorry

/-! ## ✱80·6 to ✱80·69 -/
/-- ✱80·6 `⊢ : R ∈ P_Δ'κ . λ ⊂ κ . ⊃ . R ↾ λ ∈ P_Δ'λ`. λ, `lam` in Lean, has the premise that some φ! gives it, which PM
    does not print. -/
theorem q80_6 [Reducibility S] {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (lam ⊂ₖ κ))
      (symDesc (P𝚫ₖ ʻₖ lam) fun μ => R ↾ₖ lam ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (lam ⊂ₖ κ)
  qselsMake (qselsGivenRel h) (qsyl (qselsOne h) (q71_26 R lam))
    (qsyl (qcomp (qput (qsym35_441 R lam)) (qselsSub h)) (qsym23_44 _ _ _))
    (qeqTransUnder (qput (qsym35_64 R lam)) (qmpIff
      (qmprIff (QL.t3_27 _ _) (qsyl (qselsCdom h) (qextSubR lam _ _))) (qsym22_621 _ (qput hlam))))
/-- ✱80·61 `⊢ : M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ . ⊃ . M ↾ (κ ∪ λ) ∈ P_Δ'(κ ∪ λ)`. -/
theorem q80_61 [Reducibility S] : QThm S (imp
    (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)) := sorry
/-- ✱80·62 `⊢ : M ∈ P_Δ'(κ ∪ λ) . ⊃ . M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ` [✱80·6 . ✱22·58] κ and λ have the premise that some
    φ! gives each, which PM does not print. -/
theorem q80_62 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) := sorry
/-- ✱80·621 `⊢ : M ↾ (κ ∪ λ) ∈ P_Δ'(κ ∪ λ) . ⊃ . M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ`. κ and λ have the premise that some φ!
    gives each, which PM does not print. -/
theorem q80_621 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) := sorry
/-- ✱80·63 `⊢ : M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ . ≡ . M ↾ (κ ∪ λ) ∈ P_Δ'(κ ∪ λ)` [✱80·61·621] κ and λ have the premise
    that some φ! gives each, which PM does not print. -/
theorem q80_63 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)) := sorry
/-- ✱80·64 `⊢ :. ᗡ'M = κ ∪ λ . ⊃ : M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ . ≡ . M ∈ P_Δ'(κ ∪ λ)`. κ and λ have the premise that
    some φ! gives each, which PM does not print. -/
theorem q80_64 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ M) fun γ => γ =ₖ κ ∪ₖ lam)
      (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))
        (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))) := sorry
/-- ✱80·65 `⊢ : κ ∩ λ = Λ . R ∈ P_Δ'κ . S ∈ P_Δ'λ . ⊃ . R ⊍ S ∈ P_Δ'(κ ∪ λ)` [✱80·5 P/Q . ✱23·56] -/
theorem q80_65 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ T ∈ₖ μ)) := sorry
/-- ✱80·651 `⊢ : R ∈ P_Δ'κ . S ∈ P_Δ'λ . ⊃ . R ⊍ S ↾ (λ − κ) ∈ P_Δ'(κ ∪ λ)`. -/
theorem q80_651 [Reducibility S] : QThm S (imp
    (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ (T ↾ₖ (lam −ₖ κ)) ∈ₖ μ)) := sorry
/-- ✱80·66 `⊢ :. κ ∩ λ = Λ . ⊃ : M ∈ P_Δ'(κ ∪ λ) . ≡ . (∃R, S) . R ∈ P_Δ'κ . S ∈ P_Δ'λ . M = R ⊍ S`. κ and λ have the
    premise that some φ! gives each, which PM does not print. -/
theorem q80_66 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
      (iff (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T =>
        QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
          (M =ₖ R ⊍ₖ T)))) := sorry
/-- ✱80·661 `⊢ : κ ∩ λ = Λ . R ∈ P_Δ'κ . S ∈ P_Δ'λ . ⊃ . R = (R ⊍ S) ↾ κ . S = (R ⊍ S) ↾ λ`. -/
theorem q80_661 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (QF.and (R =ₖ (R ⊍ₖ T) ↾ₖ κ) (T =ₖ (R ⊍ₖ T) ↾ₖ lam))) := sorry
/-- ✱80·67 `⊢ :. κ ∩ λ = Λ . ⊃ : R ∈ P_Δ'κ . S ∈ P_Δ'λ . ≡ . (∃M) . M ∈ P_Δ'(κ ∪ λ) . R = M ↾ κ . S = M ↾ λ`. κ and λ
    have the premise that some φ! gives each, which PM does not print. -/
theorem q80_67 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
      (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M =>
        QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) := sorry
/-- ✱80·68 `⊢ : R ∈ P_Δ'(κ − ι'y) . y ∈ κ . xPy . ⊃ . R ⊍ x ↓ y ∈ P_Δ'κ`. -/
theorem q80_68 [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (imp
    (QF.and (QF.and (symDesc (symFnVia P𝚫ₖ (fun α => κ −ₖ α) (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x P y))
    (symCouple x y fun Q => symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ⊍ₖ Q ∈ₖ μ)) := sorry
/-- ✱80·69 `⊢ : ∃!P_Δ'(κ ∪ λ) . ≡ . ∃!P_Δ'κ . ∃!P_Δ'λ`. κ and λ have the premise that some φ! gives each, which PM does
    not print. -/
theorem q80_69 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (iff (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) := sorry

/-! ## ✱80·7 to ✱80·78 -/
/-- ✱80·7 `⊢ : ᗡ'P ∩ ᗡ'Q = Λ . κ ⊂ ᗡ'P . λ ⊂ ᗡ'Q . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ . M ∸ Q ∈ P_Δ'κ . M ∸ P ∈ Q_Δ'λ`. κ and λ
    have the premise that some φ! gives each, which PM does not print. -/
theorem q80_7 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp
      (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
        (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
        (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ))) := sorry
/-- ✱80·71 `⊢ : ᗡ'P ∩ ᗡ'Q = Λ . M ∸ Q ∈ P_Δ'κ . M ∸ P ∈ Q_Δ'λ . ⊃ . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ)`. M has the premise that some
    φ! gives it, which PM does not print. -/
theorem q80_71 [Reducibility S] {M : Sym V (.rel k l)} (hM : QThm S (symGiven M)) : QThm S (imp
    (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ)) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)) := sorry
/-- ✱80·72 `⊢ :. ᗡ'P ∩ ᗡ'Q = Λ . κ ⊂ ᗡ'P . λ ⊂ ᗡ'Q . ⊃ : M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ≡ . M ∸ Q ∈ P_Δ'κ . M ∸ P ∈ Q_Δ'λ`
    [✱80·7·71] M, κ and λ have the premise that some φ! gives each, which PM does not print. -/
theorem q80_72 [Reducibility S] {M : Sym V (.rel k l)} (hM : QThm S (symGiven M)) {κ lam : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) : QThm S (imp
      (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
        (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
      (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
        (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ)))) :=
  sorry
/-- ✱80·73 `⊢ : Q = P ↾ κ . R = P ↾ λ . ⊃ . P_Δ'(κ ∪ λ) = (Q ⊍ R)_Δ'(κ ∪ λ)`. P has the premise that some φ! gives it,
    which PM does not print. -/
theorem q80_73 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ =>
      symDesc ((Q ⊍ₖ R)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ =ₖ ν)) := sorry
/-- ✱80·731 `⊢ : Q = P ↾ κ . R = P ↾ λ . κ ∪ λ ⊂ ᗡ'P . ⊃ . κ = ᗡ'Q . λ = ᗡ'R`. κ and λ have the premise that some φ!
    gives each, which PM does not print. -/
theorem q80_731 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (symDesc (ᗡₖ ʻₖ P) fun γ => κ ∪ₖ lam ⊂ₖ γ))
      (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ =ₖ γ) (symDesc (ᗡₖ ʻₖ R) fun γ => lam =ₖ γ))) := sorry
/-- ✱80·732 `⊢ : Q = P ↾ κ . R = P ↾ λ . κ ∩ λ = Λ . ⊃ . ᗡ'Q ∩ ᗡ'R = Λ`. -/
theorem q80_732 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (κ ∩ₖ lam =ₖ Λₖ))
    (symDesc (ᗡₖ ʻₖ Q) fun γ => symDesc (ᗡₖ ʻₖ R) fun δ => γ ∩ₖ δ =ₖ Λₖ)) := sorry
/-- ✱80·74 `⊢ : κ ∩ λ = Λ . M ∈ P_Δ'(κ ∪ λ) . ⊃ . M ↾ κ = M ↾ −λ = M ∸ P ↾ λ . M ↾ λ = M ↾ −κ = M ∸ P ↾ κ`. -/
theorem q80_74 [Reducibility S] : QThm S (imp
    (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
    (QF.and (QF.and (M ↾ₖ κ =ₖ M ↾ₖ −ₖlam) (M ↾ₖ −ₖlam =ₖ M ∩̇ₖ ∸ₖ(P ↾ₖ lam)))
      (QF.and (M ↾ₖ lam =ₖ M ↾ₖ −ₖκ) (M ↾ₖ −ₖκ =ₖ M ∩̇ₖ ∸ₖ(P ↾ₖ κ))))) := sorry
/-- ✱80·75 `⊢ : κ ∩ λ = Λ . M ∈ P_Δ'(κ ∪ λ) . ⊃ . M ∸ P ↾ λ ∈ P_Δ'κ . M ∸ P ↾ κ ∈ P_Δ'λ` [✱80·62·74] κ and λ have the
    premise that some φ! gives each, which PM does not print. -/
theorem q80_75 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖ(P ↾ₖ lam) ∈ₖ μ)
        (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖ(P ↾ₖ κ) ∈ₖ μ))) := sorry
/-- ✱80·76 `⊢ : M ∈ P_Δ'μ . R ∈ P_Δ'κ . R ⪽ M . ⊃ . M ∸ R ∈ P_Δ'(μ − κ)`. -/
theorem q80_76 [Reducibility S] (μ : Sym V (.cls l)) : QThm S (imp
    (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (R ⪽ₖ M))
    (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν)) := sorry
/-- ✱80·761 `⊢ : κ ∩ λ = Λ . M ∈ P_Δ'(κ ∪ λ) . R ∈ P_Δ'κ . R ⪽ M . ⊃ . M ∸ R ∈ P_Δ'λ`. λ, `lam` in Lean, has the premise
    that some φ! gives it, which PM does not print. -/
theorem q80_761 [Reducibility S] {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (R ⪽ₖ M))
    (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖR ∈ₖ μ)) := sorry
/-- ✱80·77 `⊢ : M ∈ P_Δ'μ . M ∸ R ∈ P_Δ'(μ − κ) . R ⪽ M . κ ⊂ μ . ⊃ . R ∈ P_Δ'κ`. R and κ have the premise that some φ!
    gives each, which PM does not print. -/
theorem q80_77 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) (μ : Sym V (.cls l)) : QThm S (imp
      (QF.and (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν)
        (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν)) (R ⪽ₖ M)) (κ ⊂ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) := sorry
/-- ✱80·771 `⊢ : κ ∩ λ = Λ . M ∈ P_Δ'(κ ∪ λ) . M ∸ R ∈ P_Δ'λ . R ⪽ M . ⊃ . R ∈ P_Δ'κ`. R and κ have the premise that
    some φ! gives each, which PM does not print. -/
theorem q80_771 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp
      (QF.and (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
        (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖR ∈ₖ μ)) (R ⪽ₖ M))
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) := sorry
/-- ✱80·78 `⊢ : M ∈ P_Δ'μ . xMy . ⊃ . M ∸ x ↓ y ∈ P_Δ'(μ − ι'y)`. -/
theorem q80_78 [Reducibility S] (μ : Sym V (.cls l)) (x : Sym V k) (y : Sym V l) : QThm S (imp
    (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν) (symHolds x M y))
    (symCouple x y fun Q => symDesc (symFnVia P𝚫ₖ (fun α => μ −ₖ α) (ιₖ ʻₖ y)) fun ν => M ∩̇ₖ ∸ₖQ ∈ₖ ν)) := sorry
end Sums

/-! ## ✱80·8 to ✱80·84 -/
section Arguments
variable (P : Sym V (.rel k l)) (κ α β : Sym V (.cls l))
/-- ✱80·8 `⊢ : ∃!P_Δ'κ . ⊃ . ᗡ'ṡ'P_Δ'κ = κ`. -/
theorem q80_8 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
    (symDesc (symFnVia ᗡₖ (fun μ => ṡʻμ) (P𝚫ₖ ʻₖ κ)) fun γ => γ =ₖ κ)) := sorry
/-- ✱80·81 `⊢ : ∃!P_Δ'α . P_Δ'α = P_Δ'β . ⊃ . α = β`. -/
theorem q80_81 [Reducibility S] : QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => ∃!ₖ μ)
    (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => μ =ₖ ν)) (α =ₖ β)) := sorry
/-- ✱80·82 `⊢ : α ≠ β . ⊃ . P_Δ'α ∩ P_Δ'β = Λ`. P, α and β have the premise that some φ! gives each, which PM does not
    print. -/
theorem q80_82 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {α β : Sym V (.cls l)}
    (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) : QThm S (imp (α ≠ₖ β)
      (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => μ ∩ₖ ν =ₖ Λₖ)) := sorry
/-- ✱80·83 `⊢ . (−ι'Λ) ↿ P_Δ ∈ 1 → 1`. -/
theorem q80_83 [Reducibility S] :
    QThm S (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls (.rel k l)))) fun μ => (−ₖμ) ↿ₖ P𝚫ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) := sorry
/-- ✱80·84 `⊢ : Λ ∼∈ P_Δ''κ . ⊃ . P_Δ''κ sm κ`, κ being a class of classes of things of the kind of y in xPy. P and κ
    have the premise that some φ! gives each, which PM does not print. -/
theorem q80_84 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls (.cls l))}
    (hκ : QThm S (symGiven κ)) :
    QThm S (imp (Λₖ ∼∈ₖ P𝚫ₖ ʻʻₖ κ) (symHolds (P𝚫ₖ ʻʻₖ κ) 𝐬𝐦ₖ κ)) := sorry
end Arguments

/-! ## ✱80·9 to ✱80·94 -/
section Two
variable (P M : Sym V (.rel k l)) (β : Sym V (.cls l)) (y z : Sym V l)
/-- ✱80·9 `⊢ :. y ≠ z . ⊃ : M ∈ P_Δ'(ι'y ∪ ι'z) . ≡ . (∃u, v) . uPy . vPz . M = u ↓ y ⊍ v ↓ z`. -/
theorem q80_9 [Reducibility S] : QThm S (imp (y ≠ₖ z)
    (iff (symDesc (symFnUnion P𝚫ₖ y z) fun μ => M ∈ₖ μ) (symEx fun u => symEx fun v =>
      QF.and (QF.and (symHolds u P y) (symHolds v P z))
        (symCouple u y fun Q => symCouple v z fun R => M =ₖ Q ⊍ₖ R)))) := sorry
/-- ✱80·91 `⊢ : M ∈ P_Δ'(ι'y ∪ ι'z) . ⊃ . M = (M'y) ↓ y ⊍ (M'z) ↓ z`. -/
theorem q80_91 [Reducibility S] : QThm S (imp (symDesc (symFnUnion P𝚫ₖ y z) fun μ => M ∈ₖ μ)
    (symDesc (M ʻₖ y) fun u => symCouple u y fun Q => symDesc (M ʻₖ z) fun v => symCouple v z fun R =>
      M =ₖ Q ⊍ₖ R)) := sorry
/-- ✱80·92 `⊢ : y ≠ z . ⊃ . D''P_Δ'(ι'y ∪ ι'z) = ξ̂{(∃u, v) . uPy . vPz . ξ = ι'u ∪ ι'v}`. P, y and z have the premise
    that some φ! gives each, which PM does not print. -/
theorem q80_92 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {y z : Sym V l}
    (hy : QThm S (symGiven y)) (hz : QThm S (symGiven z)) : QThm S (imp (y ≠ₖ z)
      (symDesc (symFnUnion P𝚫ₖ y z) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun ξ => symEx fun u => symEx fun v =>
        QF.and (QF.and (symHolds u P y) (symHolds v P z))
          (symDesc (ιₖ ʻₖ u) fun α => symDesc (ιₖ ʻₖ v) fun β => ξ =ₖ α ∪ₖ β))) := sorry
/-- ✱80·93 `⊢ : ∃!P_Δ'(ι'y ∪ ι'z) . ≡ . y, z ∈ ᗡ'P` [✱80·46·69] -/
theorem q80_93 [Reducibility S] : QThm S (iff (symDesc (symFnUnion P𝚫ₖ y z) fun μ => ∃!ₖ μ)
    (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => y ∈ₖ γ) (symDesc (ᗡₖ ʻₖ P) fun γ => z ∈ₖ γ))) := sorry
/-- ✱80·94 `⊢ : ∃!P_Δ'(β ∪ ι'z) . ≡ . ∃!P_Δ'β . z ∈ ᗡ'P` [✱80·46·69] β has the premise that some φ! gives it, which PM
    does not print. -/
theorem q80_94 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) :
    QThm S (iff (symDesc (symFnVia P𝚫ₖ (fun α => β ∪ₖ α) (ιₖ ʻₖ z)) fun μ => ∃!ₖ μ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ β) fun μ => ∃!ₖ μ) (symDesc (ᗡₖ ʻₖ P) fun γ => z ∈ₖ γ))) := sorry
end Two
end PM

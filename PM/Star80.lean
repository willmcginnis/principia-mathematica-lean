import PM.Star74
import PM.KindSubrelations
import PM.KindLimitSums
import PM.KindRemainders
/-!
  ✱80: elementary properties of selections (1910 print, pp. 505–518; summary pp. 505–506, numbered items pp. 506–518).
  The print has 76 numbered items: the definition ✱80·01 (p. 506) and 75 propositions, ✱80·1 to ✱80·94, all proved here.

    ✱80·01   P_Δ = λ̂κ̂{λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ}   Df   (`QF.symSelections`, `P𝚫ₖ`)
  PM calls P_Δ'κ the class of "P-selections from κ" (p. 502): the one-many relations contained in P whose converse
  domain is κ. PM's S is `T` in Lean, where S names the system, and λ is `lam`.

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
  in a hypothesis gives P, κ and R, and the other 38 ask nothing of their letters. Without its premises none of the 37
  is a theorem for every Lean function in the place of the letter (the counter-models at the end, one for each of the 69
  letters). For relations between terms and classes of terms each of the premises is a theorem; four such cases are in
  `check_star80_terms`. The κ of ✱80·84 is a class of classes at every type.

  Scope, as in PM/Star51.lean: each printed P_Δ'κ, Rl'P, ᗡ⃖'κ, D'R, ᗡ'R, R'y, P⃗'y, ι'y and x ↓ y has the smallest
  printed proposition around it as its scope, and the description written first has the larger scope. In ✱80·01 and
  ✱80·1 that proposition is "λ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ". In "Λ̇ ∼∈ P_Δ'κ" of ✱80·28 it is the whole, and in "∼(κ ⊂
  ᗡ'P)" of ✱80·21 it is "κ ⊂ ᗡ'P". In P_Δ'ι'y, P_Δ'(κ − ι'y), P_Δ'(ι'y ∪ ι'z), Q_Δ'ᗡ'Q and ᗡ'ṡ'P_Δ'κ the inner
  description has the scope of ✱30·02 (`QF.symFnVia`, `QF.symFnUnion`). In (R'y) ↓ y the description R'y has the scope R
  = (R'y) ↓ y, as in ✱71·6. A chain of ≡ or of = is the product of its links. ṡ'λ is the relation that ✱41·02 defines,
  and no description.

  Brackets. R ⊍ S ↾ (λ − κ) of ✱80·651 is R ⊍ {S ↾ (λ − κ)}, R ↾ α ⊍ S ↾ −α of ✱80·36 is (R ↾ α) ⊍ (S ↾ −α), and M ∸ P ↾
  λ of ✱80·74 and ✱80·75 is M ∸ (P ↾ λ), as the Dem.s use them.

  The print. Every statement, hint and Dem. was read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. No statement was found wrong. These slips were found, all in the points of two
  Dem.s:
  - ✱80·53 (p. 512): lines (1) and (2) begin "✱80·52 . ⊃ ⊢" and "✱80·29 . ⊃ ⊢", without the "⊢ ." that stands before
    the number elsewhere;
  - ✱80·53, line (3) (p. 512): "Hp . ⊃ . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ ." where "Hp . ⊃ : M ∈ …" is wanted, as in line (4);
  - ✱80·66, the line before (4) (p. 513): it ends without ":", which the like lines of ✱80·53 and ✱80·54 have.
  In reading the 57 Dem.s no line was found to be false or to lack a hypothesis. The second edition
  has the ":" of ✱80·66 (p. 491), and has ✱80·53 as the first has it (p. 489). The rest was not compared with it.
  The factor y ∈ κ of ✱80·4 follows from the others (`check_star80_4_without_factor`). The summary (p. 505) explains
  ✱80·41 for a y "where y ∈ ᗡ'P"; the proposition has y ∈ κ.

  The transcription differs from the print in ✱80·13, where it has "λ P_Δ'κ" for λ P_Δ κ; in ✱80·291, whose statement
  begins with "⊢ :." for "⊢ :"; and in the Dem. of ✱80·91, where it has Q̆ for Q̂ twice. docs/FIDELITY.md has the rest.

  What each proof has in common with PM's Dem. or hint, and where it departs, is recorded in `data/star80_ledger.json`,
  with a row for each, and the principal changes are in its docstring too. ✱80·14 is used in the proofs as `qselsMem`,
  for any P, κ and R, and its three parts as `qselsOne`, `qselsSub` and `qselsCdom`.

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
    asserts that predicative functions give the three (`qselsRelGiven`). -/
theorem q80_1 [Reducibility S] (lam : Sym V (.cls (.rel k l))) : QThm S (iff (symHolds lam P𝚫ₖ κ)
    (symDesc (𝐑𝐥ₖ ʻₖ P) fun μ => symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ ∩ₖ ν)) :=
  qsymHoldsAny (qselsExtRel P).1 (qselsExtRel P).2 (qselsRelGiven P κ lam)
/-- ✱80·11 `⊢ . P_Δ'κ = (1 → Cls) ∩ Rl'P ∩ ᗡ⃖'κ` [✱80·1 . ✱30·3] The hint, with ✱80·1 at the class that P_Δ'κ is
    (`qrelSels`). P and κ have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_11_without_given_P`, `not_qthm_star80_11_without_given_κ`). -/
theorem q80_11 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (symDesc (P𝚫ₖ ʻₖ κ) fun lam => symDesc (𝐑𝐥ₖ ʻₖ P) fun μ =>
      symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ ∩ₖ ν) :=
  QThm.mp (QThm.mp (QThm.mp (qandI (qandI hP hκ) ((Arg.isKind _).reflX ((qkfunSels P).1 κ)))
    (qiffMpr (qselsAt P κ (symSelectionCls P κ)))) (qiffMp (q80_1 P κ (symSelectionCls P κ))))
      (qiffMpr (((qrelSels hP).is hκ).at ((qselsExtRel P).1 κ)))
/-- ✱80·12 `⊢ . E!P_Δ'κ` [✱80·11 . ✱14·21] From the class that P_Δ'κ is (`qrelSels`), and not from ✱80·11. P and κ
    have the premise that some φ! gives each, which PM does not print (`not_qthm_star80_12_without_given_P`,
    `not_qthm_star80_12_without_given_κ`). -/
theorem q80_12 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (symE (P𝚫ₖ ʻₖ κ)) :=
  ((qrelSels hP).is hκ).exists1
/-- ✱80·13 `⊢ : λ P_Δ κ . ≡ . λ = P_Δ'κ` [✱80·12 . ✱30·4] Nothing is asked of P and κ, although ✱80·12, which the hint
    cites, has a premise on each: each member asserts that predicative functions give the two. -/
theorem q80_13 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (iff (symHolds lam P𝚫ₖ κ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => lam =ₖ μ)) :=
  qiffOfBoth (r := QF.and (symGiven P) (symGiven κ)) (qsyl (qiffMp (qselsAt P κ lam)) (QL.t3_26 _ _))
    (qselsGiven P κ _) (qimpIffTransL (qiffTrans (qselsAt P κ lam) (QL.t4_3 _ _))
      (qimpIffTrans (qimpIffSymm (QL.t4_73 _ _))
        (qimpIffSymm (qselsUnder (QL.t3_26 _ _) (QL.t3_27 _ _) (Kind.ext_eqR (Arg.isKind _) lam)))))
/-- ✱80·14 `⊢ : R ∈ P_Δ'κ . ≡ . R ∈ 1 → Cls . R ⪽ P . ᗡ'R = κ` [✱80·11 . ✱20·43 . ✱22·33 . ✱61·2 . ✱33·61] By the
    class that P_Δ'κ is (`qselsMem`). The premise is for the implication from right to left. P has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star80_14_without_given`). -/
theorem q80_14 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (iff (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ P)) (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ κ))) :=
  qiffTrans (qselsMem P κ R) (qiffTrans (qand_true_left hP) (QThm.mp (qsyl (qsyl (QL.t3_26 _ _) (qmemGiven R _))
    (qimpIffSymm (qrelCdom.atUnder (QL.t2_08 _) (Kind.ext_eqL (Arg.isKind _) κ)))) (qiffMp (QL.t5_32 _ _ _))))
/-- R ∈ P_Δ'κ under H, from the same for the class that P_Δ'κ is, if H implies that a predicative function gives P; -/
theorem qselsOfCls [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (hP : QThm S (imp H (symGiven P))) (h : QThm S (imp H (R ∈ₖ symSelectionCls P κ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) :=
  qsyl (qcomp hP (qsyl h (qiffMp (qselsIn P κ R)))) (qiffMpr (qselsMem P κ R))
/-- and back, for any P. -/
theorem qselsToCls [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) : QThm S (imp H (R ∈ₖ symSelectionCls P κ)) :=
  qsyl h (qselsOut (qextMemCls R))
/-- ✱80·15 `⊢ : P ⪽ Q . ⊃ . P_Δ'κ ⊂ Q_Δ'κ` [✱80·14] The hint. P, Q and κ have the premise that some φ! gives each,
    which PM does not print (`not_qthm_star80_15_without_given_P`, `not_qthm_star80_15_without_given_Q`,
    `not_qthm_star80_15_without_given_κ`). -/
theorem q80_15 [Reducibility S] {P Q : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hQ : QThm S (symGiven Q))
    {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) : QThm S (imp (P ⪽ₖ Q)
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ ⊂ₖ ν)) :=
  qsyl (q10_11_21 fun φ => qded (
      have h := qselsOfCls (qput hP) (QL.t3_27 (P ⪽ₖ Q) (Arg.app (.rel k l) φ ∈ₖ symSelectionCls P κ))
      qselsToCls (qselsMake (qput hQ) (qselsOne h) (qsyl (qcomp (qselsSub h) (QL.t3_26 _ _)) (qsym23_44 _ _ _))
        (qselsCdom h))))
    (qiffMpr (((qrelSels hP).is hκ).at2 ((qrelSels hQ).is hκ) (fun _ => qextSubL _) fun _ => qextSubR _))
/-- ✱80·16 `⊢ : R ∈ P_Δ'κ . R ⪽ Q . ⊃ . R ∈ Q_Δ'κ`. PM's Dem. Q has the premise that some φ! gives it, which PM does
    not print (`not_qthm_star80_16_without_given`). -/
theorem q80_16 [Reducibility S] {Q : Sym V (.rel k l)} (hQ : QThm S (symGiven Q)) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (R ⪽ₖ Q)) (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (R ⪽ₖ Q)
  qselsMake (qput hQ) (qselsOne h) (QL.t3_27 _ _) (qselsCdom h)
/-- ✱80·17 `⊢ : Q ⪽ P . ⊃ . Q_Δ'κ = P_Δ'κ ∩ Rl'Q`. PM's Dem., at each R, for the classes. P, Q and κ have the premise
    that some φ! gives each, which PM does not print (`not_qthm_star80_17_without_given_P`,
    `not_qthm_star80_17_without_given_Q`, `not_qthm_star80_17_without_given_κ`). -/
theorem q80_17 [Reducibility S] {P Q : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hQ : QThm S (symGiven Q))
    {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) : QThm S (imp (Q ⪽ₖ P) (symDesc (Q𝚫ₖ ʻₖ κ) fun lam =>
      symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (𝐑𝐥ₖ ʻₖ Q) fun ν => lam =ₖ μ ∩ₖ ν)) :=
  qsyl (qsymEqH ((qkfunSels Q).1 κ) (qgivenInter _ (symParts (fun R P => R ⪽ₖ P) Q)) fun φ => qiffIn (
      have h := qselsOfCls (qput hQ) (QL.t3_27 (Q ⪽ₖ P) (Arg.app (.rel k l) φ ∈ₖ symSelectionCls Q κ))
      qmeetIn (qselsToCls (qselsMake (qput hP) (qselsOne h) (qsyl (qcomp (qselsSub h) (QL.t3_26 _ _)) (qsym23_44 _ _ _))
        (qselsCdom h))) (qsyl (qselsSub h) (qiffMpr (qrelRl.partAt Q φ)))) (
      have h := qselsOfCls (qput hP) (qmeetL (QL.t3_27 _ _))
      qselsToCls (qselsMake (qput hQ) (qselsOne h) (qsyl (qmeetR (QL.t3_27 _ _)) (qiffMp (qrelRl.partAt Q φ)))
        (qselsCdom h))))
    (qiffMpr (((qrelSels hQ).is hκ).at3 ((qrelSels hP).is hκ) (qrelRl.is hQ)
      (fun _ _ => Kind.ext_eqL (Arg.isKind _) _) (fun _ ν => (qmapInterL ν).ext (Kind.ext_eqR (Arg.isKind _) _))
      fun _ μ => (qmapInterR μ).ext (Kind.ext_eqR (Arg.isKind _) _)))

/-! ## ✱80·2 to ✱80·291 -/
/-- ✱80·2 `⊢ : ∃!P_Δ'κ . ⊃ . κ ⊂ ᗡ'P`. PM's Dem. -/
theorem q80_2 [Reducibility S] :
    QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) :=
  qsyl (qiffMp (qdescSome _)) (QThm.mp (q10_11 fun φ =>
    have h := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => Arg.app (.rel k l) φ ∈ₖ μ)
    qcdomPut (qselsGivenRel h) (qextSubR κ) (qmpIff (qsyl (qselsSub h) (qcdomMono _ P))
      (qsyl (qselsCdom h) (qextSubL _ _ _)))) (qiffMp (q10_23 _ _)))
/-- ✱80·21 `⊢ : ∼(κ ⊂ ᗡ'P) . ⊃ . P_Δ'κ = Λ` [✱80·2 . Transp] The hint. Nothing is asked of κ: κ ⊂ ᗡ'P holds if none
    gives κ. P has the premise that some φ! gives it, which PM does not print (`not_qthm_star80_21_without_given`). -/
theorem q80_21 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (.neg (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) :=
  let A := .neg (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)
  -- if no φ! gave κ, κ would have no member, and so κ ⊂ ᗡ'P
  have gκ : QThm S (imp A (symGiven κ)) := qcases (symGiven κ) (QL.t3_27 _ _) (qclash
    (qcdomPut (qput hP) (qextSubR κ) (q10_11_21 fun θ => qded (qclash (qsyl (QL.t3_27 _ _) (qmemGivenR (Arg.app l θ) κ))
      (qweak (QL.t3_27 _ _))))) (QL.t3_26 _ _))
  have n : QThm S (imp A (.neg (∃!ₖ symSelectionCls P κ))) := qrefute (qsyl
    (qmprIff (QL.t3_27 _ _) (qweak (qselsUnder (qput hP) gκ qextNonempty))) (q80_2 P κ)) (QL.t3_26 _ _)
  qmprIff (qmpIff n (qsym24_51Under (qput ((qkfunSels P).1 κ))))
    (qselsUnder (qput hP) gκ (Kind.ext_eqL (Arg.isKind _) _))
/-- If H implies R ∈ P_Δ'κ and P ↾ κ = Q ↾ κ, and that a predicative function gives Q, then R ∈ Q_Δ'κ under H. -/
theorem qselsSwap [Reducibility S] {H : QF V} {P Q R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (hQ : QThm S (imp H (symGiven Q)))
    (e : QThm S (imp H (P ↾ₖ κ =ₖ Q ↾ₖ κ))) : QThm S (imp H (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) :=
  qselsMake hQ (qselsOne h) (qsyl (qcomp (qmpIff (qselsLim h) (qsyl e (qextRSubR R _ _))) (qput (qsym35_441 Q κ)))
    (qsym23_44 _ _ _)) (qselsCdom h)
/-- If H implies P ↾ κ = Q ↾ κ, and that predicative functions give P and Q, then P_Δ'κ and Q_Δ'κ are one class under H:
    ✱80·22 for the classes. -/
theorem qselsSame [Reducibility S] {H : QF V} {P Q : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (hP : QThm S (imp H (symGiven P))) (hQ : QThm S (imp H (symGiven Q))) (e : QThm S (imp H (P ↾ₖ κ =ₖ Q ↾ₖ κ))) :
    QThm S (imp H (symSelectionCls P κ =ₖ symSelectionCls Q κ)) :=
  qsymEqH ((qkfunSels P).1 κ) ((qkfunSels Q).1 κ) fun _ => qiffIn
    (qselsToCls (qselsSwap (qselsOfCls (qweak hP) (QL.t3_27 _ _)) (qweak hQ) (qweak e)))
    (qselsToCls (qselsSwap (qselsOfCls (qweak hQ) (QL.t3_27 _ _)) (qweak hP) (qweak (qturnUnder e))))
/-- `P_Δ'κ = Q_Δ'λ` under H, from the same for the classes, if H implies that predicative functions give the letters. -/
theorem qselsPut2 [Reducibility S] {H : QF V} {P Q : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (hP : QThm S (imp H (symGiven P))) (hQ : QThm S (imp H (symGiven Q))) (hκ : QThm S (imp H (symGiven κ)))
    (hlam : QThm S (imp H (symGiven lam))) (e : QThm S (imp H (symSelectionCls P κ =ₖ symSelectionCls Q lam))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ lam) fun ν => μ =ₖ ν)) :=
  qmprIff (qmprIff e (qselsUnder hQ hlam (Kind.ext_eqR (Arg.isKind _) _)))
    (qselsUnder hP hκ (G := fun μ => symDesc (Q𝚫ₖ ʻₖ lam) fun ν => μ =ₖ ν)
      (Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _))
/-- ✱80·22 `⊢ : P ↾ κ = Q ↾ κ . ⊃ . P_Δ'κ = Q_Δ'κ`. The two halves by ✱80·291 and ✱35·441 (`qselsSwap`): R ⪽ P gives R
    ⪽ P ↾ κ, which is Q ↾ κ, and that is contained in Q. PM has the equivalence of R ⪽ P and R ⪽ P ↾ κ under ᗡ'R = κ.
    P, Q and κ have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_22_without_given_P`, `not_qthm_star80_22_without_given_Q`,
    `not_qthm_star80_22_without_given_κ`). -/
theorem q80_22 [Reducibility S] {P Q : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hQ : QThm S (symGiven Q))
    {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) : QThm S (imp (P ↾ₖ κ =ₖ Q ↾ₖ κ)
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν)) :=
  qselsPut2 (qput hP) (qput hQ) (qput hκ) (qput hκ) (qselsSame (qput hP) (qput hQ) (QL.t2_08 _))
/-- ✱80·23 `⊢ . P_Δ'κ = (P ↾ κ)_Δ'κ`. PM's Dem., by the lemma from which ✱80·22 is had (`qselsSame`). P and κ have the
    premise that some φ! gives each, which PM does not print (`not_qthm_star80_23_without_given_P`,
    `not_qthm_star80_23_without_given_κ`). -/
theorem q80_23 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc ((P ↾ₖ κ)𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν) :=
  have g := qgivenLimCdom (S := S) P κ
  QThm.mp (QL.t2_08 (symGiven P)) (qselsPut2 (qput hP) (qput g) (qput hκ) (qput hκ) (qselsSame (qput hP) (qput g)
    (qput (qsymEqSymm (qlimSelf P κ)))))
/-- `P_Δ'κ = Q_Δ'ᗡ'Q` under H, if H implies κ ⊂ ᗡ'P, for the class that ᗡ'P is, Q = P ↾ κ, and that predicative
    functions give P and κ: ✱80·24 with its premise under the hypothesis. -/
theorem qselsWhole [Reducibility S] {H : QF V} {P Q : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (hP : QThm S (imp H (symGiven P))) (hκ : QThm S (imp H (symGiven κ))) (h1 : QThm S (imp H (κ ⊂ₖ symCdomCls P)))
    (h2 : QThm S (imp H (Q =ₖ P ↾ₖ κ))) : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ =>
      symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) :=
  have gQ := qsyl h2 (qeqGivenL _ _)
  have c := qeqTransUnder (qsyl h2 (qkfunCdom.2 _ _)) (qlimCdom hκ h1)
  have e := qselsSame hP gQ (qturnUnder (qeqTransUnder (qsyl h2 (qmapLimL κ _ _)) (qput (qlimSelf P κ))))
  qmprIff (qmprIff (qeqTransUnder e (qsyl (qturnUnder c) ((qkfunSels Q).2 _ _))) (qselsVia gQ (E := fun γ => γ) KMap.id
      (fun θ => (Arg.isKind _).red_p θ) (qcdomPut gQ (Kind.ext_eqL (Arg.isKind _) _) (qput ((Arg.isKind _).reflX
        (qkfunCdom.1 Q)))) (Kind.ext_eqR (Arg.isKind _) _)))
    (qselsUnder hP hκ (G := fun μ => symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)
      (Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _))
/-- ✱80·24 `⊢ : κ ⊂ ᗡ'P . Q = P ↾ κ . ⊃ . P_Δ'κ = Q_Δ'ᗡ'Q` [✱35·65 . ✱80·23] The hint, under the hypothesis
    (`qselsWhole`), the description ᗡ'Q being put for κ. κ has the premise that some φ! gives it, which PM does not
    print (`not_qthm_star80_24_without_given`). -/
theorem q80_24 [Reducibility S] {κ : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ) (Q =ₖ P ↾ₖ κ)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ =>
      symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) :=
  qselsWhole (qsyl (QL.t3_26 _ _) (qcdomGiven P _)) (qput hκ) (qsyl (QL.t3_26 _ _) (qrelCdom.imp P (qextSubR κ)))
    (QL.t3_27 _ _)
/-- ✱80·25 `⊢ : ∃!P_Δ'κ . Q = P ↾ κ . ⊃ . P_Δ'κ = Q_Δ'ᗡ'Q` [✱80·2·24] The hint. Nothing is asked of κ, although ✱80·24
    has a premise on that letter: it is had by the lemma of ✱80·24, whose premise is under the hypothesis
    (`qselsWhole`). -/
theorem q80_25 [Reducibility S] : QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (Q =ₖ P ↾ₖ κ))
    (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) :=
  have g := qsyl (QL.t3_26 (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (Q =ₖ P ↾ₖ κ)) (qselsGiven P κ _)
  qselsWhole (qsyl g (QL.t3_26 _ _)) (qsyl g (QL.t3_27 _ _)) (qsyl (qsyl (QL.t3_26 _ _) (q80_2 P κ))
    (qrelCdom.imp P (qextSubR κ))) (QL.t3_27 _ _)
/-- ✱80·26 `⊢ . P_Δ'Λ = ι'Λ̇`. PM's Dem., with ✱33·241 for things of any kind (`qcdomNone`). "Note that P_Δ'Λ is a
    unit class, not the null-class. It is owing to this fact (as will appear later) that, if μ is any cardinal, μ⁰ =
    1" (p. 507). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star80_26_without_given`). -/
theorem q80_26 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (symDesc (P𝚫ₖ ʻₖ Λₖ) fun μ => symDesc (ιₖ ʻₖ Λ̇ₖ) fun ν => μ =ₖ ν) :=
  ((qrelSels hP).is qgivenNull).eq (qrelIota.is qgivenRNull) .id .id (qsymEqI ((qkfunSels P).1 _) (qkfunUnit.1 _)
    fun φ =>
    have g := (Arg.isKind (S := S) (V := V) (.rel k l)).red_p φ
    have n : QThm S (symSelectionCls P Λₖ Λ̇ₖ) := qandI (qandI qnullOne.1 (qsym25_12 P)) (QThm.mp ((Arg.isKind _).reflX
      qgivenRNull) (qiffMpr (QThm.mp qgivenRNull (qcdomNone (QL.t2_08 _)))))
    qiffTrans (qselsIn P Λₖ _) (qiffTrans (qiffI (qsyl (QL.t3_27 _ _) (qiffMp (QThm.mp g (qcdomNone (QL.t2_08 _)))))
      (qmprIff (qput n) (qselsExt P Λₖ _ _))) (qiffSymm (qmemUnit _ _))))
/-- ✱80·27 `⊢ : ∃!κ . ⊃ . Λ̇_Δ'κ = Λ`. PM's Dem. -/
theorem q80_27 [Reducibility S] :
    QThm S (imp (∃!ₖ κ) (symDesc ((Λ̇ₖ : Sym V (.rel k l))𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) :=
  have g := qnonemptyGiven (S := S) κ
  qmprIff (qmpIff (q10_11_21 fun φ =>
      have h := qselsOfCls (qput qgivenRNull) (QL.t3_27 (∃!ₖ κ) (Arg.app (.rel k l) φ ∈ₖ symSelectionCls Λ̇ₖ κ))
      have e := qsyl (qselsSub h) (qiffMpr (qsym25_13 ((Arg.isKind (.rel k l)).red_p φ)))
      qrefute (QL.t3_26 _ _) (qsyl (qeqTransUnder (qturnUnder (qselsCdom h)) (qmprIff e (qcdomNone (qput
        ((Arg.isKind (.rel k l)).red_p φ))))) (qsym24_51 κ))) (qput (qsym24_15 ((qkfunSels _).1 κ))))
    (qselsUnder (qput qgivenRNull) g (Kind.ext_eqL (Arg.isKind _) _))
/-- ✱80·28 `⊢ : ∃!κ . ⊃ . Λ̇ ∼∈ P_Δ'κ`. By contradiction: if Λ̇ ∈ P_Δ'κ, then κ = ᗡ'Λ̇ = Λ. PM goes by ∃̇!R for each R
    in P_Δ'κ. P has the premise that some φ! gives it, which PM does not print (`not_qthm_star80_28_without_given`).
    -/
theorem q80_28 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (∃!ₖ κ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => Λ̇ₖ ∼∈ₖ μ)) :=
  qmprIff (
      have h := qselsOfCls (qput hP) (QL.t3_27 (∃!ₖ κ) (Λ̇ₖ ∈ₖ symSelectionCls P κ))
      qrefute (QL.t3_26 _ _) (qsyl (qeqTransUnder (qturnUnder (qselsCdom h)) (qput (QThm.mp ((Arg.isKind _).reflX
        qgivenRNull) (qiffMpr (QThm.mp qgivenRNull (qcdomNone (QL.t2_08 _))))))) (qsym24_51 κ)))
    (qselsUnder (qput hP) (qnonemptyGiven κ) (qextNeg (qextMemCls Λ̇ₖ)))
/-- ✱80·29 `⊢ : R ∈ P_Δ'κ . ⊃ . R = R ↾ κ`. PM's Dem. -/
theorem q80_29 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (R =ₖ R ↾ₖ κ)) :=
  have h := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  qturnUnder (qlimAll (qsyl (qselsOne h) (qmemGiven R _)) (qsubOfEq (qselsCdom h)))
/-- ✱80·291 `⊢ : R ∈ P_Δ'κ . ⊃ . R ⪽ P ↾ κ`. PM's Dem. (`qselsLim`). -/
theorem q80_291 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (R ⪽ₖ P ↾ₖ κ)) :=
  qselsLim (QL.t2_08 _)

/-! ## ✱80·3 to ✱80·36 -/
/-- From R ∈ P_Δ'κ under H: y ∈ ᗡ'R . ≡ . y ∈ κ under H, for the class that ᗡ'R is and any y. -/
theorem qselsArg [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (y : Sym V l) :
    QThm S (imp H (iff (y ∈ₖ symCdomCls R) (y ∈ₖ κ))) := qsyl (qselsCdom h) (qextMemCls y _ _)
/-- ✱80·3 `⊢ : R ∈ P_Δ'κ . y ∈ κ . ⊃ . E!R'y`. PM's Dem. -/
theorem q80_3 [Reducibility S] (y : Sym V l) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symE (R ʻₖ y))) :=
  have h := QL.t3_26 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)
  qsyl (qcomp (qselsOne h) (qmprIff (QL.t3_27 _ _) (qselsArg h y))) (qoneE R y)
/-- ✱80·31 `⊢ : R ∈ P_Δ'κ . y ∈ κ . ⊃ . R'y ∈ P⃗'y`. PM's Dem., (R'y)Ry being had first and xRy . ⊃ . xPy used under
    the description R'y. -/
theorem q80_31 [Reducibility S] (y : Sym V l) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ))
      (symDesc (R ʻₖ y) fun x => symDesc (P⃗ₖ ʻₖ y) fun α => x ∈ₖ α)) :=
  have h := QL.t3_26 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)
  qimpMpH (qsyl (qcomp (qselsOne h) (qmprIff (QL.t3_27 _ _) (qselsArg h y))) (qoneHas R y)) (qdescMonoH _ fun _ =>
    qded
    (qmprIff (qsyl (qrSubTake (qweak (qselsSub h)) (QL.t3_27 _ _)) (qiffMpr (qmemReferents P _ y)))
      (qweak ((qrelReferents P).atUnder (qsyl (QL.t3_27 _ _) (qmemGiven y κ)) (qextMemCls _)))))
/-- ✱80·32 `⊢ :. R ∈ P_Δ'κ . ⊃ : y ∈ κ . ≡ . E!R'y . ≡ . R'y ∈ P⃗'y`. PM's Dem. -/
theorem q80_32 [Reducibility S] (y : Sym V l) : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (QF.and (iff (y ∈ₖ κ) (symE (R ʻₖ y)))
      (iff (symE (R ʻₖ y)) (symDesc (R ʻₖ y) fun x => symDesc (P⃗ₖ ʻₖ y) fun α => x ∈ₖ α)))) :=
  have h := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  have a := qmpIff (qsyl (QL.t3_27 (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symE (R ʻₖ y))) (qsym33_43 R y))
    (qweak (qselsArg h y))
  qcomp (qiffIn (q80_3 P R κ y) a) (qiffIn (qsyl (qcomp (QL.t3_26 _ _) a) (q80_31 P R κ y)) (qsyl (QL.t3_27 _ _)
    (Kind.descE _)))
/-- ✱80·33 `⊢ : R ∈ P_Δ'κ . ⊃ . D'R ⊂ P''κ`. Shorter than PM's Dem.: by ✱80·291, D'R ⊂ D'(P ↾ κ), which is P''κ by
    ✱37·401. -/
theorem q80_33 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ P ʻʻₖ κ)) :=
  have h := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  qdomPut (qsyl (qselsOne h) (qmemGiven R _)) (qextSubL _) (qmpIff (qsyl (qselsLim h) (qdomMono R _))
    (qput (QThm.mp (qsym37_401 P κ) (qextSubR _ _ _))))
/-- ✱80·34 `⊢ : R ∈ P_Δ'κ . ⊃ . E!!R''κ . R''κ = D'R`. PM's Dem. -/
theorem q80_34 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
    (QF.and (E‼ₖ R ʻʻ κ) (symDesc (𝐃ₖ ʻₖ R) fun γ => R ʻʻₖ κ =ₖ γ))) :=
  have h := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  have e := qturnUnder (qselsCdom h)
  qcomp (qsyl (qcomp (qselsOne h) (qsubOfEq e)) (qoneImgE R κ)) (qdomPut (qsyl (qselsOne h) (qmemGiven R _))
    (Kind.ext_eqR (Arg.isKind _) _) (qeqTransUnder (qsyl e (qmapImg R _ _)) (qput (qsym37_25 R))))
/-- ✱80·35 `⊢ : R ∈ P_Δ'κ . ⊃ . D'R = x̂{(∃y) . y ∈ κ . x = R'y}` [✱37·6 . ✱80·34] At each x, by ✱71·36: xRy is x =
    R'y, and y ∈ κ since ᗡ'R = κ. The hint has ✱37·6. -/
theorem q80_35 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (𝐃ₖ ʻₖ R) fun γ =>
    γ =ₖ fun x => symEx fun y => QF.and (y ∈ₖ κ) (symDesc (R ʻₖ y) fun z => x =ₖ z))) :=
  have h := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
  have gR := qsyl (qselsOne h) (qmemGiven R _)
  qdomPut gR (Kind.ext_eqL (Arg.isKind _) _) (qsymEqMemH (Kind.ext_ex fun θ => qextHoldsL R (Arg.app l θ)) fun φ =>
    qimpIffTransL (qsym33_13 R _) (Kind.qimpEx fun θ => qimpIffTransR (qimpIffTrans (qsyl (qselsOne h)
      (qsyl (q71_36 R (Arg.app k φ) (Arg.app l θ)) (qiffMp (QL.t4_21 _ _)))) (qiffIn (qcomp (qmpIff
        (qsyl (qsyl (QL.t3_27 _ _) (Kind.descE _)) (qsym33_43 R _)) (qweak (qselsArg h _))) (QL.t3_27 _ _))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
      (QL.t4_2 _)))
/-- If H implies R ∈ P_Δ'κ, S ∈ Q_Δ'λ and κ ∩ λ = Λ, and that R and S are contained in U, which a predicative function
    gives, then R ⊍ S ∈ U_Δ'(κ ∪ λ) under H: ✱80·5 and ✱80·65 together. -/
theorem qselsSum [Reducibility S] {H : QF V} {P Q U R T : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (hU : QThm S (imp H (symGiven U))) (h1 : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)))
    (h2 : QThm S (imp H (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))) (hd : QThm S (imp H (κ ∩ₖ lam =ₖ Λₖ)))
    (s1 : QThm S (imp H (R ⪽ₖ U))) (s2 : QThm S (imp H (T ⪽ₖ U))) :
    QThm S (imp H (symDesc (U𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ T ∈ₖ μ)) :=
  have gR := qsyl (qselsOne h1) (qmemGiven R _)
  have gT := qsyl (qselsOne h2) (qmemGiven T _)
  have d : QThm S (imp H (symCdomCls R ∩ₖ symCdomCls T =ₖ Λₖ)) := qeqTransUnder (qsyl (qselsCdom h1) (qmapInterL _ _ _))
    (qeqTransUnder (qsyl (qselsCdom h2) (qmapInterR _ _ _)) hd)
  qselsMake hU (qsyl (qcomp (qcomp (qselsOne h1) (qselsOne h2)) (qmprIff d (qrelCdom.at2Under qrelCdom gR gT
      (fun δ => (qmapInterL δ).ext (Kind.ext_eqL (Arg.isKind _) _)) fun γ =>
        (qmapInterR γ).ext (Kind.ext_eqL (Arg.isKind _) _)))) (q71_24 R T))
    (qsyl (qcomp s1 s2) (qiffMp (qsym23_59 R T U)))
    (qeqTransUnder (qput (qsym33_261 R T)) (qeqTransUnder (qsyl (qselsCdom h1) (qmapUnionL _ _ _))
      (qsyl (qselsCdom h2) (qmapUnionR _ _ _))))
/-- From R ∈ P_Δ'κ under H: R ↾ λ ∈ P_Δ'(κ ∩ λ) under H, for any λ. -/
theorem qselsPart [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (lam : Sym V (.cls l)) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (κ ∩ₖ lam)) fun μ => R ↾ₖ lam ∈ₖ μ)) :=
  qselsMake (qselsGivenRel h) (qsyl (qselsOne h) (q71_26 R lam))
    (qsyl (qcomp (qput (qsym35_441 R lam)) (qselsSub h)) (qsym23_44 _ _ _))
    (qeqTransUnder (qput (qsymEqTrans (qsym35_64 R lam) (qsym22_51 _ _))) (qsyl (qselsCdom h) (qmapInterL _ _ _)))
/-- R ∈ P_Δ'κ under H, from R ∈ P_Δ'λ and λ = κ under H. -/
theorem qselsMove [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ lam) fun μ => R ∈ₖ μ))) (e : QThm S (imp H (lam =ₖ κ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) :=
  qselsMake (qselsGivenRel h) (qselsOne h) (qselsSub h) (qeqTransUnder (qselsCdom h) e)
/-- ✱80·36 `⊢ : R, S ∈ P_Δ'κ . ⊃ . R ↾ α ⊍ S ↾ −α ∈ P_Δ'κ`. PM's Dem., with R ↾ α ∈ P_Δ'(κ ∩ α) and S ↾ −α ∈ P_Δ'(κ −
    α) first (`qselsPart`), and then their sum (`qselsSum`). -/
theorem q80_36 [Reducibility S] (T : Sym V (.rel k l)) (α : Sym V (.cls l)) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => T ∈ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => (R ↾ₖ α) ⊍ₖ (T ↾ₖ −ₖα) ∈ₖ μ)) :=
  have a := QL.t3_26 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => T ∈ₖ μ)
  have b := QL.t3_27 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => T ∈ₖ μ)
  have a' := qselsPart a α
  have b' := qselsPart b (−ₖα)
  qselsMove (qselsSum (qselsGivenRel a) a' b' (qsplitApart κ α) (qselsSub a') (qselsSub b'))
      (qsym24_41 (qselsGivenCls a) α)
end First

/-! ## ✱80·4 to ✱80·46 -/
section Couples
variable (P R : Sym V (.rel k l)) (κ : Sym V (.cls l)) (x x' : Sym V k) (y : Sym V l)
/-- If H implies R ∈ P_Δ'κ and xRy, then R ∸ x ↓ y ∈ P_Δ'(κ − ι'y) under H, for the relation that x ↓ y is and the class
    that ι'y is: ✱80·78 for them. -/
theorem qselsDrop [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)} {x : Sym V k} {y : Sym V l}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (hx : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (κ −ₖ symUnit y)) fun μ => R ∩̇ₖ ∸ₖ(symPair x y) ∈ₖ μ)) :=
  have gx := qsyl hx (qholdsLeft x R y)
  have s := qmprIff hx (qpairSub gx (qsyl hx (qholdsRight x R y)) R)
  qselsMake (qselsGivenRel h) (qoneClsSub (qput (qgivenRInter _ _)) (qselsOne h) (qput (qsym23_43 _ _)))
    (qsyl (qcomp (qput (qsym23_43 _ _)) (qselsSub h)) (qsym23_44 _ _ _))
    (qeqTransUnder (qsyl (qcomp (qselsOne h) s) (qcdomDiff _ _)) (qeqTransUnder (qsyl (qselsCdom h) (qmapDiffL _ _ _))
      (qsyl (qpairCdom gx y) (qmapDiffR _ _ _))))
/-- If H implies xPy, then x ↓ y ∈ P_Δ'ι'y under H, for the relation that x ↓ y is and the class that ι'y is (✱80·43).
    -/
theorem qselsPair [Reducibility S] {H : QF V} {P : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
    (h : QThm S (imp H (symHolds x P y))) : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (symUnit y)) fun μ => symPair x y ∈ₖ μ)) :=
  have gx := qsyl h (qholdsLeft x P y)
  qselsMake (qsyl h (qholdsGivenM x P y)) (qoneL (qput (qpairOne x y)))
    (qmprIff h (qpairSub gx (qsyl h (qholdsRight x P y)) P)) (qpairCdom gx y)
/-- If H implies R ∈ P_Δ'κ, xRy and x'Py, then (R ∸ x ↓ y) ⊍ x' ↓ y ∈ P_Δ'κ under H, for the relations that the couples
    are: ✱80·4 for them. That y is a κ is not asked: it follows from xRy. -/
theorem qselsTurn [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V
    (.cls l)} {x x' : Sym V k} {y : Sym V l}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (hx : QThm S (imp H (symHolds x R y)))
    (hx' : QThm S (imp H (symHolds x' P y))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => (R ∩̇ₖ ∸ₖ(symPair x y)) ⊍ₖ symPair x' y ∈ₖ μ)) :=
  have a := qselsDrop h hx
  have b := qselsPair hx'
  qselsMove (qselsSum (qselsGivenRel h) a b (qremApart _ _) (qselsSub a) (qselsSub b))
    (qlessBack (qselsGivenCls h) (qiotaSubUnder (qmpIff (qcdomHas hx) (qselsArg h y))))
/-- ✱80·4 `⊢ : R ∈ P_Δ'κ . y ∈ κ . xRy . x'Py . ⊃ . {(R ∸ x ↓ y) ⊍ x' ↓ y} ∈ P_Δ'κ`. PM's Dem., in the parts that
    ✱80·78 and ✱80·65 are for the classes (`qselsDrop`, `qselsSum`). The factor y ∈ κ is not used: it follows from R ∈
    P_Δ'κ and xRy (`check_star80_4_without_factor`). "This proposition is important" (p. 509): the selected referent
    of y may be replaced by any other referent of y. -/
theorem q80_4 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x R y)) (symHolds x' P y))
    (symCouple x y fun Q => symCouple x' y fun M => symDesc (P𝚫ₖ ʻₖ κ) fun μ => (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x R y))
    (symHolds x' P y)
  have hx := qsyl h (QL.t3_27 _ _)
  have hx' := QL.t3_27 (S := S) (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x R y))
    (symHolds x' P y)
  have gy := qsyl hx (qholdsRight x R y)
  qmprIff (qselsTurn (qsyl h (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) hx hx')
      (qcouple2Under (qsyl hx (qholdsLeft x R y)) gy
    (qsyl hx' (qholdsLeft x' P y)) gy (G := fun Q M => symDesc (P𝚫ₖ ʻₖ κ) fun μ => (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)
    (fun M => (KMap.comp (qmapRUnionL M) (qmapRDiffR R)).ext (qextMemDesc _))
    fun Q => (qmapRUnionR (R ∩̇ₖ ∸ₖQ)).ext (qextMemDesc _))
/-- ✱80·41 `⊢ : R ∈ P_Δ'κ . y ∈ κ . x'Py . ⊃ . [{R ∸ (R'y) ↓ y} ⊍ x' ↓ y] ∈ P_Δ'κ`. PM's Dem., the description R'y
    standing outside. -/
theorem q80_41 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x' P y))
    (symDesc (R ʻₖ y) fun x => symCouple x y fun Q => symCouple x' y fun M => symDesc (P𝚫ₖ ʻₖ κ) fun μ =>
      (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x' P y)
  have r := qsyl h (QL.t3_26 _ _)
  qimpMpH (qsyl (qcomp (qselsOne r) (qmprIff (qsyl h (QL.t3_27 _ _)) (qselsArg r y))) (qoneHas R y))
    (qdescMonoH _ fun φ => qded (qsyl (qcomp (qcomp (qweak h) (QL.t3_27 _ _)) (qweak (QL.t3_27 _ _)))
      (q80_4 P R κ (Arg.app k φ) x' y)))
/-- ✱80·42 `⊢ : ∃!P_Δ'κ . ⊃ . ṡ'P_Δ'κ = P ↾ κ`. PM's Dem., with ✱80·4 (`qselsTurn`) at an x that has R to y, in the
    place of ✱80·41. -/
theorem q80_42 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
    (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ṡʻμ =ₖ P ↾ₖ κ)) :=
  have g := qsyl (QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)) (qselsGiven P κ _)
  have gP := qsyl g (QL.t3_26 _ _)
  qmprIff (qrelEqUnder (qput (qgivenRSum _)) (qput (qgivenLimCdom P κ)) fun φ θ => qiffIn
      (qexOut (qsyl (QL.t3_27 _ _) (qiffMp (q41_11 _ _ _))) fun _ => qrSubTake
        (qselsLim (qselsOfCls (qweak (qweak gP)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (qexOut (qsyl (QL.t3_26 _ _) (qiffMp (qdescSome _))) fun ρ =>
        have r := QL.t3_27 (S := S) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
          (symHolds (Arg.app k φ) (P ↾ₖ κ) (Arg.app l θ))) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => Arg.app (.rel k l) ρ ∈ₖ μ)
        qcdomOut (qmprIff (qlimR (qweak (QL.t3_27 _ _))) (qselsArg r _)) fun _ => qsyl (qcomp
          (qselsToCls (qselsTurn (qweak r) (QL.t3_27 _ _) (qlimL (qweak (qweak (QL.t3_27 _ _))))))
          (qrJoinR (qput (qpairHasAt φ θ)))) (q41_141 _ _ _ _)))
    (qselsUnder gP (qsyl g (QL.t3_27 _ _)) (qkfunRSum.ext (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱80·43 `⊢ : xPy . ≡ . x ↓ y ∈ P_Δ'ι'y`. PM's Dem. -/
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
/-- If H implies R ∈ P_Δ'ι'y, for the class that ι'y is, and xRy, then R = x ↓ y under H, for the relation that x ↓ y
    is. -/
theorem qselsIsPair [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {x : Sym V k} {y : Sym V l}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (symUnit y)) fun μ => R ∈ₖ μ))) (hx : QThm S (imp H (symHolds x R y))) :
    QThm S (imp H (R =ₖ symPair x y)) :=
  have gx := qsyl hx (qholdsLeft x R y)
  have gy := qsyl hx (qholdsRight x R y)
  qmpIff (qcomp (qsyl hx (qexHolds R x y)) (qrSubOf fun φ θ =>
      have t := qsyl (qmpIff (qcdomHas (QL.t3_27 _ _)) (qweak (qselsArg h (Arg.app l θ)))) (qiffMp (qmemUnit _ _))
      qsyl (qcomp (qoneOut (qweak (qselsOne h)) (qextGet (G := fun y => symHolds (Arg.app k φ) R y) (qextHoldsR R _) t
        (QL.t3_27 _ _)) (qweak hx)) t) (qiffMpr (qpairAt _ _ _ _))))
    (qpairNonempty (qsyl (qselsOne h) (qmemGiven R _)) gx gy)
/-- `R ∈ P_Δ'ι'y`, with the class that ι'y is, under H, from the same with the description ι'y (✱30·02); -/
theorem qselsUnitOut [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {y : Sym V l}
    (h : QThm S (imp H (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (symUnit y)) fun μ => R ∈ₖ μ)) :=
  qsyl (qmpIff h (qselsViaMem KMap.id (fun θ => (Arg.isKind _).red_p θ)
    (qiotaIs (qsyl (qsyl h (qselsViaGiven P _ _ _)) (qsyl (QL.t3_27 _ _) (qfnGiven _ y)))) R))
      (qiffMpr (qselsMem P _ R))
/-- and back, if H implies that a predicative function gives y. -/
theorem qselsUnitIn [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {y : Sym V l}
    (hy : QThm S (imp H (symGiven y)))
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (symUnit y)) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ)) :=
  qmprIff (qsyl h (qiffMp (qselsMem P _ R))) (qselsViaMem KMap.id (fun θ => (Arg.isKind _).red_p θ) (qiotaIs hy) R)
/-- ✱80·44 `⊢ : R ∈ P_Δ'ι'y . ⊃ . R = (R'y) ↓ y`. At values, not by D'R = ι'R'y: for the x that has R to y, R ⪽ x ↓ y,
    and so R = x ↓ y by ✱55·34 (`qselsIsPair`). -/
theorem q80_44 [Reducibility S] : QThm S (imp (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ)
    (symDesc (R ʻₖ y) fun x => symCouple x y fun Q => R =ₖ Q)) :=
  have h := qselsUnitOut (QL.t2_08 (S := S) (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ))
  have gy := qsyl (qselsViaGiven (S := S) P (fun α => α) (ιₖ ʻₖ y) fun μ => R ∈ₖ μ) (qsyl (QL.t3_27 _ _) (qfnGiven _ y))
  qimpMpH (qsyl (qcomp (qselsOne h) (qmprIff (qunitHas gy) (qselsArg h y))) (qoneHas R y))
    (qdescMonoH _ fun φ => qded (qmprIff (qselsIsPair (qweak h) (QL.t3_27 _ _))
      (qeqCoupleUnder R (qput ((Arg.isKind k).red_p φ)) (qweak gy))))
/-- `R ∈ P_Δ'ι'y . ≡ . (∃x) . xPy . R = x ↓ y` under H, with the class that ι'y is and the relation that x ↓ y is, for
    any P and R, if H implies that a predicative function gives y. (If none does, ŷ(z = y) is Λ, and Λ̇ is a selection
    from it.) -/
theorem qselsUnit [Reducibility S] {H : QF V} (P R : Sym V (.rel k l)) {y : Sym V l} (hy : QThm S (imp H (symGiven y)))
    :
    QThm S (imp H (iff (symDesc (P𝚫ₖ ʻₖ (symUnit y)) fun μ => R ∈ₖ μ)
      (symEx fun x => QF.and (symHolds x P y) (R =ₖ symPair x y)))) :=
  have h := QL.t3_27 (S := S) H (symDesc (P𝚫ₖ ʻₖ (symUnit y)) fun μ => R ∈ₖ μ)
  qiffIn (qcdomOut (qmprIff (qunitHas (qweak hy)) (qselsArg h y)) fun φ => qsyl (qcomp
      (qrSubTake (qweak (qselsSub h)) (QL.t3_27 _ _)) (qselsIsPair (qweak h) (QL.t3_27 _ _)))
      (q10_24 (fun φ => QF.and (symHolds (Arg.app k φ) P y) (R =ₖ symPair (Arg.app k φ) y)) φ))
    (qexR fun _ => qextPut (qextMemDesc _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qselsPair (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
/-- ✱80·45 `⊢ . P_Δ'ι'y = ↓y''P⃗'y`. PM's Dem., both halves at once (`qselsUnit`). P and y have the premise that some
    φ! gives each, which PM does not print (`not_qthm_star80_45_without_given_P`,
    `not_qthm_star80_45_without_given_y`). -/
theorem q80_45 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {y : Sym V l}
    (hy : QThm S (symGiven y)) : QThm S (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ =>
      symDesc (P⃗ₖ ʻₖ y) fun α => μ =ₖ (↓ₖ y) ʻʻₖ α) :=
  (((qrelSels hP).via1 (qrelIota.is hy))).eq ((qrelReferents P).is hy) .id (qmapImg (↓ₖ y)) (
    qsymEqI ((qkfunSels P).1 _) ((qkfunImg _).1 _) fun _ => qiffTrans (qiffSymm (((qrelSels hP).is (qkfunUnit.1 y)).at
      (qextMemCls _))) (qiffTrans (QThm.mp hy (qselsUnit P _ (QL.t2_08 _))) (qiffTrans (q10_11_281 fun χ => qandCongrL _
        (qiffSymm (qmemReferents P (Arg.app k χ) y))) (qiffSymm ((qrelDownR hy).mem _ _)))))
/-- ✱80·46 `⊢ : ∃!P_Δ'ι'y . ≡ . ∃!P⃗'y . ≡ . y ∈ ᗡ'P` [✱80·45 . ✱37·45 . ✱33·41] Not from ✱80·45, which has a premise
    on each letter. ∃!P_Δ'ι'y and ∃!P⃗'y are each equivalent to y ∈ ᗡ'P, by the lemma of ✱80·45 (`qselsUnit`) and by
    ✱33·41. Nothing is asked of P and y. -/
theorem q80_46 [Reducibility S] : QThm S (QF.and
    (iff (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => ∃!ₖ μ) (symDesc (P⃗ₖ ʻₖ y) fun α => ∃!ₖ α))
    (iff (symDesc (P⃗ₖ ʻₖ y) fun α => ∃!ₖ α) (symDesc (ᗡₖ ʻₖ P) fun γ => y ∈ₖ γ))) :=
  let A := symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => ∃!ₖ μ
  let D := y ∈ₖ symCdomCls P
  have a : QThm S (iff A D) := qiffI
    (qexOut (qiffMp (qdescSome _)) fun _ =>
      have r := QL.t3_27 (S := S) A _
      qexOut (qmpIff (qselsUnitOut r) (qselsUnit P _ (qsyl (qsyl r (qselsViaGiven P _ _ _)) (qsyl (QL.t3_27 _ _)
        (qfnGiven _ y))))) fun _ => qcdomHas (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
    (qcdomOut (QL.t2_08 D) fun _ => qsyl (qexIn (qextMemDesc _) (qput (qgivenPair _ y)) (qselsUnitIn
      (qweak (qmemGiven y _)) (qselsPair (QL.t3_27 D _)))) (qiffMpr (qdescSome _)))
  have b : QThm S (iff (symDesc (P⃗ₖ ʻₖ y) fun α => ∃!ₖ α) D) := qiffTrans (qiffI
      ((qrelReferents P).imp y qextNonempty) (qmprIff (QL.t2_08 _) ((qrelReferents P).atUnder
        (qsyl (qiffMpr (qsym33_41 P y)) (qmemGiven y _)) qextNonempty))) (qiffSymm (qsym33_41 P y))
  qandI (qiffTrans a (qiffSymm b)) (qiffTrans b (qiffSymm (qinCdom P y)))
end Couples

/-! ## ✱80·5 to ✱80·54 -/
section Sums
variable (P Q R T M : Sym V (.rel k l)) (κ lam : Sym V (.cls l))
/-- Under H, from R ∈ P_Δ'κ and λ ∩ ᗡ'P = Λ, for the class that ᗡ'P is: κ ∩ λ = Λ. -/
theorem qselsApart [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (hd : QThm S (imp H (lam ∩ₖ symCdomCls P =ₖ Λₖ))) :
    QThm S (imp H (κ ∩ₖ lam =ₖ Λₖ)) :=
  qapartUnder fun _ => qabsurd (qapart (qweak (qweak hd)) (QL.t3_27 _ _) (qsubTake
    (qsyl (qweak (qweak (qselsSub h))) (qcdomMono R P)) (qweak (qmprIff (QL.t3_27 _ _) (qweak (qselsArg h _))))))
/-- Under H, from R ∈ P_Δ'κ, S ∈ Q_Δ'λ and κ ∩ λ = Λ: R ⊍ S ∈ (P ⊍ Q)_Δ'(κ ∪ λ). -/
theorem qselsSumOf [Reducibility S] {H : QF V} {P Q R T : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (b : QThm S
      (imp H (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)))
    (hd : QThm S (imp H (κ ∩ₖ lam =ₖ Λₖ))) :
    QThm S (imp H (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ T ∈ₖ μ)) :=
  qselsSum (qput (qgivenRUnion P Q)) a b hd (qrSubL (qselsSub a) Q) (qrSubR (qselsSub b) P)
/-- ✱80·5 `⊢ : κ ∩ λ = Λ . R ∈ P_Δ'κ . S ∈ Q_Δ'λ . ⊃ . R ⊍ S ∈ (P ⊍ Q)_Δ'(κ ∪ λ)`. PM's Dem. (`qselsSum`). -/
theorem q80_5 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ T ∈ₖ μ)) :=
  qselsSumOf (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
/-- ✱80·51 `⊢ : λ ∩ ᗡ'P = Λ . R ∈ P_Δ'κ . S ∈ Q_Δ'λ . ⊃ . R ⊍ S ∈ (P ⊍ Q)_Δ'(κ ∪ λ)`. PM's Dem., κ ∩ λ = Λ being had
    at each y. -/
theorem q80_51 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
      (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ T ∈ₖ μ)) :=
  have a := qsyl (QL.t3_26 (S := S) (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ)
    (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (QL.t3_27 _ _)
  qselsSumOf a (QL.t3_27 _ _) (qselsApart a (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qcdomMeet lam P))))
/-- M ↾ κ = M ∩̇ P under H, if H implies M ⪽ P ⊍ Q and, for the classes that ᗡ'M, ᗡ'P and ᗡ'Q are, ᗡ'M = κ ∪ λ, κ ∩ ᗡ'Q
    = Λ and λ ∩ ᗡ'P = Λ. -/
theorem qhalf [Reducibility S] {H : QF V} {P Q M : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (s : QThm S (imp H (M ⪽ₖ P ⊍ₖ Q))) (c : QThm S (imp H (symCdomCls M =ₖ κ ∪ₖ lam)))
    (e1 : QThm S (imp H (κ ∩ₖ symCdomCls Q =ₖ Λₖ))) (e2 : QThm S (imp H (lam ∩ₖ symCdomCls P =ₖ Λₖ))) :
    QThm S (imp H (M ↾ₖ κ =ₖ M ∩̇ₖ P)) :=
  qrelEqUnder (qput (qgivenLimCdom M κ)) (qput (qgivenRInter M P)) fun φ θ => qiffIn
    (have m := qlimL (QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (M ↾ₖ κ) (Arg.app l θ)))
     qrMeetIn m (qrJoinOut (qrSubTake (qweak s) m) (QL.t3_27 _ _)
      (qapart (qweak (qweak e1)) (qweak (qlimR (QL.t3_27 _ _))) (qcdomHas (QL.t3_27 _ _)))))
    (have m := qrMeetL (QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (M ∩̇ₖ P) (Arg.app l θ)))
     qlimIn m (qjoinOut (qeqTake (qweak c) (qcdomHas m)) (QL.t3_27 _ _)
      (qapart (qweak (qweak e2)) (QL.t3_27 _ _) (qcdomHas (qweak (qrMeetR (QL.t3_27 _ _)))))))
/-- M ↾ λ = M ∩̇ Q under H, on the same conditions. -/
theorem qhalfR [Reducibility S] {H : QF V} {P Q M : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (s : QThm S (imp H (M ⪽ₖ P ⊍ₖ Q))) (c : QThm S (imp H (symCdomCls M =ₖ κ ∪ₖ lam)))
    (e1 : QThm S (imp H (κ ∩ₖ symCdomCls Q =ₖ Λₖ))) (e2 : QThm S (imp H (lam ∩ₖ symCdomCls P =ₖ Λₖ))) :
    QThm S (imp H (M ↾ₖ lam =ₖ M ∩̇ₖ Q)) :=
  qhalf (qrSubTrans s (qput (QThm.mp (qsym23_57 P Q) (qeqSubR _ _)))) (qeqTransUnder c (qput (qsym22_57 κ lam))) e2 e1
/-- ✱80·511 `⊢ : κ ∩ ᗡ'Q = Λ . λ ∩ ᗡ'P = Λ . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ . M ↾ κ = M ∩̇ P . M ↾ λ = M ∩̇ Q`. At values x
    and y (`qhalf`): if xMy and y ∈ κ, then xPy, since y is no member of ᗡ'Q; and the other way round. PM has a chain
    of identities by ✱35. -/
theorem q80_511 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
      (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
    (QF.and (M ↾ₖ κ =ₖ M ∩̇ₖ P) (M ↾ₖ lam =ₖ M ∩̇ₖ Q))) :=
  have h := QL.t3_26 (S := S) (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ)
      (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have m := QL.t3_27 (S := S) (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ)
    (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ)) (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have e1 := qsyl (qsyl h (QL.t3_26 _ _)) (qcdomMeet κ Q)
  have e2 := qsyl (qsyl h (QL.t3_27 _ _)) (qcdomMeet lam P)
  qcomp (qhalf (qselsSub m) (qselsCdom m) e1 e2) (qhalfR (qselsSub m) (qselsCdom m) e1 e2)
/-- M ↾ κ ∈ P_Δ'κ under H, if H implies M ∈ U_Δ'μ, κ ⊂ μ, M ↾ κ = M ∩̇ P, and that predicative functions give P and κ.
    -/
theorem qselsHalf [Reducibility S] {H : QF V} {P U M : Sym V (.rel k l)} {κ μ : Sym V (.cls l)}
    (m : QThm S (imp H (symDesc (U𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν))) (hs : QThm S (imp H (κ ⊂ₖ μ)))
    (e : QThm S (imp H (M ↾ₖ κ =ₖ M ∩̇ₖ P))) (hP : QThm S (imp H (symGiven P))) (hκ : QThm S (imp H (symGiven κ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => M ↾ₖ κ ∈ₖ ν)) :=
  qselsMake hP (qsyl (qselsOne m) (q71_26 M κ))
    (qextPut (G := fun T => T ⪽ₖ P) (qextRSubL P) e (qrSubOf fun _ _ => qrMeetR (QL.t3_27 _ _)))
    (qlimCdom hκ (qextPut (G := fun γ => κ ⊂ₖ γ) (qextSubR κ) (qselsCdom m) hs))
/-- ✱80·52 `⊢ : κ ∩ ᗡ'Q = Λ . λ ∩ ᗡ'P = Λ . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ . M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ Q_Δ'λ`. PM's Dem.
    (`qselsHalf`). κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_52_without_given_κ`, `not_qthm_star80_52_without_given_lambda`). -/
theorem q80_52 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp
      (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
        (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) :=
  have h := QL.t3_26 (S := S) (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ)
      (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have m := QL.t3_27 (S := S) (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ)
    (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ)) (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have e := q80_511 (S := S) P Q M κ lam
  qcomp (qselsHalf m (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _))) (qsyl e (QL.t3_26 _ _))
      (qsyl (qsyl h (QL.t3_27 _ _)) (qcdomGiven P _)) (qput hκ))
    (qselsHalf m (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_27 _ _))) (qsyl e (QL.t3_27 _ _))
      (qsyl (qsyl h (QL.t3_26 _ _)) (qcdomGiven Q _)) (qput hlam))
/-- M = M ↾ κ ⊍ M ↾ λ under H, if H implies M ∈ P_Δ'(κ ∪ λ) (✱80·29, ✱35·412). -/
theorem qselsSplit [Reducibility S] {H : QF V} {P M : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (m : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))) :
    QThm S (imp H (M =ₖ (M ↾ₖ κ) ⊍ₖ (M ↾ₖ lam))) :=
  qeqTransUnder (qturnUnder (qlimAll (qsyl (qselsOne m) (qmemGiven M _)) (qsubOfEq (qselsCdom m))))
    (qput (qlimUnion M κ lam))
/-- `p . q . M = R ⊍ S`, with p and q on R ∈ P_Δ'κ and S ∈ Q_Δ'λ, is extensional in S, and with "(∃S)" before it in R.
    -/
theorem qextSplit [Reducibility S] (P Q M : Sym V (.rel k l)) (κ lam : Sym V (.cls l)) :
    (∀ R, Kind.Ext S (Arg.el (.rel k l)) fun T => QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
      (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T)) ∧
    Kind.Ext S (Arg.el (.rel k l)) fun R => symEx fun T => QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
      (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T) :=
  ⟨fun R => Kind.ext_and (Kind.ext_and (Kind.ext_const _) (qextMemDesc _))
      ((qmapRUnionR R).ext (Kind.ext_eqR (Arg.isKind _) M)),
    Kind.ext_ex fun θ => Kind.ext_and (Kind.ext_and (qextMemDesc _) (Kind.ext_const _))
      ((qmapRUnionL (Arg.app _ θ)).ext (Kind.ext_eqR (Arg.isKind _) M))⟩
/-- (∃R, S) . R ∈ P_Δ'κ . S ∈ Q_Δ'λ . M = R ⊍ S under H, from M ↾ κ ∈ P_Δ'κ, M ↾ λ ∈ Q_Δ'λ and M = M ↾ κ ⊍ M ↾ λ. -/
theorem qsplitIn [Reducibility S] {H : QF V} {P Q M : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ)))
    (b : QThm S (imp H (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ)))
    (e : QThm S (imp H (M =ₖ (M ↾ₖ κ) ⊍ₖ (M ↾ₖ lam)))) :
    QThm S (imp H (symEx fun R => symEx fun T => QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
      (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T))) :=
  qexIn (qextSplit P Q M κ lam).2 (qput (qgivenLimCdom M κ)) (qexIn ((qextSplit P Q M κ lam).1 _)
    (qput (qgivenLimCdom M lam)) (qcomp (qcomp a b) e))
/-- ✱80·53 `⊢ :. κ ∩ ᗡ'Q = Λ . λ ∩ ᗡ'P = Λ . ⊃ : M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ≡ . (∃R, S) . R ∈ P_Δ'κ . S ∈ Q_Δ'λ . M = R ⊍
    S`. PM's Dem. κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_53_without_given_κ`, `not_qthm_star80_53_without_given_lambda`). -/
theorem q80_53 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp
      (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
      (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T =>
        QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
          (M =ₖ R ⊍ₖ T)))) :=
  let H := QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ)
  have m := QL.t3_27 (S := S) H (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have h := q80_52 (S := S) P Q M hκ hlam
  qiffIn (qsplitIn (qsyl h (QL.t3_26 _ _)) (qsyl h (QL.t3_27 _ _)) (qselsSplit m))
    (qexOut (QL.t3_27 _ _) fun ρ => qexOut (QL.t3_27 _ _) fun τ =>
      have f := QL.t3_27 (S := S) (QF.and (QF.and H _) _) (QF.and (QF.and
        (symDesc (P𝚫ₖ ʻₖ κ) fun μ => Arg.app (.rel k l) ρ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => Arg.app (.rel k l)
          τ ∈ₖ μ))
          (M =ₖ Arg.app (.rel k l) ρ ⊍ₖ Arg.app (.rel k l) τ))
      have a := qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      qextPut (qextMemDesc _) (qsyl f (QL.t3_27 _ _)) (qselsSumOf a (qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
        (qselsApart a (qweak (qweak (qweak (qsyl (QL.t3_27 _ _) (qcdomMeet lam P))))))))
/-- R = (R ⊍ S) ↾ κ under H, from R ∈ P_Δ'κ, S ∈ Q_Δ'λ and κ ∩ λ = Λ under H (✱80·29, ✱35·644); -/
theorem qselsBack [Reducibility S] {H : QF V} {P Q R T : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (b : QThm S
      (imp H (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)))
    (hd : QThm S (imp H (κ ∩ₖ lam =ₖ Λₖ))) : QThm S (imp H (R =ₖ (R ⊍ₖ T) ↾ₖ κ)) :=
  qturnUnder (qeqTransUnder (qlimSum R T κ (qapartUnder fun _ => qabsurd (qapart (qweak (qweak hd)) (QL.t3_27 _ _)
      (qmpIff (qweak (QL.t3_27 _ _)) (qweak (qweak (qselsArg b _)))))))
    (qlimAll (qsyl (qselsOne a) (qmemGiven R _)) (qsubOfEq (qselsCdom a))))
/-- and S = (R ⊍ S) ↾ λ. -/
theorem qselsBackR [Reducibility S] {H : QF V} {P Q R T : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (b : QThm S
      (imp H (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)))
    (hd : QThm S (imp H (κ ∩ₖ lam =ₖ Λₖ))) : QThm S (imp H (T =ₖ (R ⊍ₖ T) ↾ₖ lam)) :=
  qeqTransUnder (qselsBack b a (qeqTransUnder (qput (qsym22_51 lam κ)) hd))
      (qput (QThm.mp (qsym23_57 T R) (qmapLimL lam _ _)))
/-- (∃M) . M ∈ U_Δ'μ . R = M ↾ κ . S = M ↾ λ under H, from the same of R ⊍ S. -/
theorem qjoinedIn [Reducibility S] {H : QF V} {U R T : Sym V (.rel k l)} {κ lam μ : Sym V (.cls l)}
    (m : QThm S (imp H (symDesc (U𝚫ₖ ʻₖ μ) fun ν => R ⊍ₖ T ∈ₖ ν))) (a : QThm S (imp H (R =ₖ (R ⊍ₖ T) ↾ₖ κ)))
    (b : QThm S (imp H (T =ₖ (R ⊍ₖ T) ↾ₖ lam))) : QThm S (imp H (symEx fun M => QF.and
      (QF.and (symDesc (U𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam))) :=
  qexIn (Kind.ext_and (Kind.ext_and (qextMemDesc _) ((qmapLimL κ).ext (Kind.ext_eqR (Arg.isKind _) R)))
    ((qmapLimL lam).ext (Kind.ext_eqR (Arg.isKind _) T))) (qput (qgivenRUnion R T)) (qcomp (qcomp m a) b)
/-- ✱80·54 `⊢ :. κ ∩ ᗡ'Q = Λ . λ ∩ ᗡ'P = Λ . ⊃ : R ∈ P_Δ'κ . S ∈ Q_Δ'λ . ≡ . (∃M) . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . R = M ↾ κ
    . S = M ↾ λ`. PM's Dem. κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_54_without_given_κ`, `not_qthm_star80_54_without_given_lambda`). -/
theorem q80_54 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp
      (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
      (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M =>
        QF.and (QF.and (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) :=
  let H := QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ)
  have r := QL.t3_27 (S := S) H (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
  have a := qsyl r (QL.t3_26 _ _)
  have b := qsyl r (QL.t3_27 _ _)
  have d := qselsApart a (qweak (qsyl (QL.t3_27 _ _) (qcdomMeet lam P)))
  qiffIn (qjoinedIn (qselsSumOf a b d) (qselsBack a b d) (qselsBackR a b d)) (qexOut (QL.t3_27 _ _) fun ρ =>
    have f := QL.t3_27 (S := S) (QF.and H _) (QF.and (QF.and (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ =>
      Arg.app (.rel k l) ρ ∈ₖ μ) (R =ₖ Arg.app (.rel k l) ρ ↾ₖ κ)) (T =ₖ Arg.app (.rel k l) ρ ↾ₖ lam))
    have h := qsyl (qcomp (qweak (QL.t3_26 _ _)) (qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))
      (q80_52 P Q (Arg.app (.rel k l) ρ) hκ hlam)
    qcomp (qextPut (qextMemDesc _) (qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl h (QL.t3_26 _ _)))
      (qextPut (qextMemDesc _) (qsyl f (QL.t3_27 _ _)) (qsyl h (QL.t3_27 _ _))))

/-! ## ✱80·6 to ✱80·69 -/
/-- ✱80·6 `⊢ : R ∈ P_Δ'κ . λ ⊂ κ . ⊃ . R ↾ λ ∈ P_Δ'λ`. PM's Dem. λ, `lam` in Lean, has the premise that some φ! gives
    it, which PM does not print (`not_qthm_star80_6_without_given`). -/
theorem q80_6 [Reducibility S] {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (lam ⊂ₖ κ))
      (symDesc (P𝚫ₖ ʻₖ lam) fun μ => R ↾ₖ lam ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (lam ⊂ₖ κ)
  qselsMake (qselsGivenRel h) (qsyl (qselsOne h) (q71_26 R lam))
    (qsyl (qcomp (qput (qsym35_441 R lam)) (qselsSub h)) (qsym23_44 _ _ _))
    (qeqTransUnder (qput (qsym35_64 R lam)) (qmpIff
      (qmprIff (QL.t3_27 _ _) (qsyl (qselsCdom h) (qextSubR lam _ _))) (qsym22_621 _ (qput hlam))))
/-- R ↾ λ ∈ P_Δ'λ under H, if H implies R ∈ P_Δ'κ, λ ⊂ κ and that a predicative function gives λ: ✱80·6. -/
theorem qselsLess [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (hlam : QThm S (imp H (symGiven lam)))
    (s : QThm S (imp H (lam ⊂ₖ κ))) : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ lam) fun μ => R ↾ₖ lam ∈ₖ μ)) :=
  qselsMake (qselsGivenRel h) (qsyl (qselsOne h) (q71_26 R lam)) (qrSubTrans (qput (qsym35_441 R lam)) (qselsSub h))
    (qlimCdom hlam (qextPut (G := fun γ => lam ⊂ₖ γ) (qextSubR lam) (qselsCdom h) s))
/-- R ⊍ S ↾ (λ − κ) ∈ P_Δ'(κ ∪ λ) under H, from R ∈ P_Δ'κ and S ∈ P_Δ'λ under H: ✱80·651. -/
theorem qselsOver [Reducibility S] {H : QF V} {P R T : Sym V (.rel k l)} {κ lam : Sym V (.cls l)}
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) (b : QThm S
      (imp H (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ (T ↾ₖ (lam −ₖ κ)) ∈ₖ μ)) :=
  have c := qselsLess b (qput (qgivenInter lam (−ₖκ))) (qput (qsym22_43 lam (−ₖκ)))
  qselsMove (qselsSum (qselsGivenRel a) a c (qremApartR κ lam) (qselsSub a) (qselsSub c))
    (qput (qsymEqSymm (qsym22_91 κ lam)))
/-- ✱80·61 `⊢ : M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ . ⊃ . M ↾ (κ ∪ λ) ∈ P_Δ'(κ ∪ λ)`. PM's Dem., the relation M ↾ κ ⊍ (M ↾
    λ) ↾ (λ − κ) being shown to be M ↾ (κ ∪ λ) at values. -/
theorem q80_61 [Reducibility S] : QThm S (imp
    (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)) :=
  let H := QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ)
  qextPut (qextMemDesc _) (qrelEqUnder (qput (qgivenLimCdom M _)) (qput (qgivenRUnion _ _)) fun φ θ =>
      qiffIn (
        have m := qlimL (QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (M ↾ₖ (κ ∪ₖ lam)) (Arg.app l θ)))
        have c := qlimR (QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (M ↾ₖ (κ ∪ₖ lam)) (Arg.app l θ)))
        qcases (Arg.app l θ ∈ₖ κ) (qrJoinL (qlimIn (qweak m) (QL.t3_27 _ _))) (
          have z := qjoinOut (qweak c) (qclash (QL.t3_27 _ _) (qweak (QL.t3_27 _ _))) (QL.t3_27 _ _)
          qrJoinR (qlimIn (qlimIn (qweak m) z) (qlessIn z (QL.t3_27 _ _)))))
        (qrJoinOut (QL.t3_27 _ _) (qlimIn (qlimL (QL.t3_27 _ _)) (qjoinL (qlimR (QL.t3_27 _ _))))
          (qlimIn (qlimL (qlimL (QL.t3_27 _ _))) (qjoinR (qlimR (qlimL (QL.t3_27 _ _)))))))
    (qselsOver (QL.t3_26 _ _) (QL.t3_27 _ _))
/-- ✱80·62 `⊢ : M ∈ P_Δ'(κ ∪ λ) . ⊃ . M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ` [✱80·6 . ✱22·58] The hint. κ and λ (`lam` in
    Lean) have the premise that some φ! gives each, which PM does not print (`not_qthm_star80_62_without_given_κ`,
    `not_qthm_star80_62_without_given_lambda`). -/
theorem q80_62 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) :=
  have h := QL.t2_08 (S := S) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  qcomp (qsyl (qcomp h (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _)))) (q80_6 P M (κ ∪ₖ lam) hκ))
    (qsyl (qcomp h (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_27 _ _)))) (q80_6 P M (κ ∪ₖ lam) hlam))
/-- ✱80·621 `⊢ : M ↾ (κ ∪ λ) ∈ P_Δ'(κ ∪ λ) . ⊃ . M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ`. PM's Dem., with M ↾ κ = {M ↾ (κ ∪ λ)}
    ↾ κ in one step (`qlimShort`). κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not
    print (`not_qthm_star80_621_without_given_κ`, `not_qthm_star80_621_without_given_lambda`). -/
theorem q80_621 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) :=
  have h := q80_62 (S := S) P (M ↾ₖ (κ ∪ₖ lam)) hκ hlam
  qcomp (qextPut (qextMemDesc _) (qlimShort M (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _))))
      (qsyl h (QL.t3_26 _ _)))
    (qextPut (qextMemDesc _) (qlimShort M (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_27 _ _)))) (qsyl h (QL.t3_27 _ _)))
/-- ✱80·63 `⊢ : M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ . ≡ . M ↾ (κ ∪ λ) ∈ P_Δ'(κ ∪ λ)` [✱80·61·621] The hint. κ and λ (`lam`
    in Lean) have the premise that some φ! gives each, which PM does not print (`not_qthm_star80_63_without_given_κ`,
    `not_qthm_star80_63_without_given_lambda`). -/
theorem q80_63 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)) :=
  qiffI (q80_61 P M κ lam) (q80_621 P M hκ hlam)
/-- ✱80·64 `⊢ :. ᗡ'M = κ ∪ λ . ⊃ : M ↾ κ ∈ P_Δ'κ . M ↾ λ ∈ P_Δ'λ . ≡ . M ∈ P_Δ'(κ ∪ λ)`. PM's Dem. κ and λ (`lam` in
    Lean) have the premise that some φ! gives each, which PM does not print (`not_qthm_star80_64_without_given_κ`,
    `not_qthm_star80_64_without_given_lambda`). -/
theorem q80_64 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ M) fun γ => γ =ₖ κ ∪ₖ lam)
      (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))
        (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))) :=
  have c := qrelCdom.imp (S := S) M (Kind.ext_eqL (Arg.isKind _) (κ ∪ₖ lam))
  qimpIffTransL (q80_63 P M hκ hlam) (qsyl (qlimAll (qcdomGiven M _) (qsubOfEq c)) (qextMemDesc _ _ _))
/-- ✱80·65 `⊢ : κ ∩ λ = Λ . R ∈ P_Δ'κ . S ∈ P_Δ'λ . ⊃ . R ⊍ S ∈ P_Δ'(κ ∪ λ)` [✱80·5 P/Q . ✱23·56] By the lemma from
    which ✱80·5 is had (`qselsSum`), with P for the relation that contains both, so that P ⊍ P = P is not needed. -/
theorem q80_65 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ T ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)
  have a := qsyl h (QL.t3_27 _ _)
  have b := QL.t3_27 (S := S) (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)
  qselsSum (qselsGivenRel a) a b (qsyl h (QL.t3_26 _ _)) (qselsSub a) (qselsSub b)
/-- ✱80·651 `⊢ : R ∈ P_Δ'κ . S ∈ P_Δ'λ . ⊃ . R ⊍ S ↾ (λ − κ) ∈ P_Δ'(κ ∪ λ)`. PM's Dem. (`qselsOver`). -/
theorem q80_651 [Reducibility S] : QThm S (imp
    (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => R ⊍ₖ (T ↾ₖ (lam −ₖ κ)) ∈ₖ μ)) :=
  qselsOver (QL.t3_26 _ _) (QL.t3_27 _ _)
/-- ✱80·66 `⊢ :. κ ∩ λ = Λ . ⊃ : M ∈ P_Δ'(κ ∪ λ) . ≡ . (∃R, S) . R ∈ P_Δ'κ . S ∈ P_Δ'λ . M = R ⊍ S`. PM's Dem. κ and λ
    (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_66_without_given_κ`, `not_qthm_star80_66_without_given_lambda`). -/
theorem q80_66 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
      (iff (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T =>
        QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
          (M =ₖ R ⊍ₖ T)))) :=
  have m := QL.t3_27 (S := S) (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have h := qsyl m (q80_62 P M hκ hlam)
  qiffIn (qsplitIn (qsyl h (QL.t3_26 _ _)) (qsyl h (QL.t3_27 _ _)) (qselsSplit m))
    (qexOut (QL.t3_27 _ _) fun ρ => qexOut (QL.t3_27 _ _) fun τ =>
      have f := QL.t3_27 (S := S) (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) _) _) (QF.and (QF.and
        (symDesc (P𝚫ₖ ʻₖ κ) fun μ => Arg.app (.rel k l) ρ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => Arg.app (.rel k l)
          τ ∈ₖ μ))
          (M =ₖ Arg.app (.rel k l) ρ ⊍ₖ Arg.app (.rel k l) τ))
      have g := qsyl f (QL.t3_26 _ _)
      qextPut (qextMemDesc _) (qsyl f (QL.t3_27 _ _)) (qsyl (qcomp (qcomp (qweak (qweak (QL.t3_26 _ _)))
        (qsyl g (QL.t3_26 _ _))) (qsyl g (QL.t3_27 _ _))) (q80_65 P _ _ κ lam)))
/-- ✱80·661 `⊢ : κ ∩ λ = Λ . R ∈ P_Δ'κ . S ∈ P_Δ'λ . ⊃ . R = (R ⊍ S) ↾ κ . S = (R ⊍ S) ↾ λ`. PM's Dem. (`qselsBack`,
    `qselsBackR`). -/
theorem q80_661 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
    (QF.and (R =ₖ (R ⊍ₖ T) ↾ₖ κ) (T =ₖ (R ⊍ₖ T) ↾ₖ lam))) :=
  have h := QL.t3_26 (S := S) (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)
  have a := qsyl h (QL.t3_27 _ _)
  have b := QL.t3_27 (S := S) (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)
  qcomp (qselsBack a b (qsyl h (QL.t3_26 _ _))) (qselsBackR a b (qsyl h (QL.t3_26 _ _)))
/-- ✱80·67 `⊢ :. κ ∩ λ = Λ . ⊃ : R ∈ P_Δ'κ . S ∈ P_Δ'λ . ≡ . (∃M) . M ∈ P_Δ'(κ ∪ λ) . R = M ↾ κ . S = M ↾ λ`. PM's
    Dem. κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_67_without_given_κ`, `not_qthm_star80_67_without_given_lambda`). -/
theorem q80_67 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (κ ∩ₖ lam =ₖ Λₖ)
      (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M =>
        QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) :=
  let H := κ ∩ₖ lam =ₖ Λₖ
  let A := QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)
  have g : QThm S (imp (QF.and H A) (QF.and (QF.and H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))) :=
    qcomp (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
  have e := qsyl g (q80_661 P R T κ lam)
  qiffIn (qjoinedIn (qsyl g (q80_65 P R T κ lam)) (qsyl e (QL.t3_26 _ _)) (qsyl e (QL.t3_27 _ _)))
    (qexOut (QL.t3_27 _ _) fun ρ =>
    have f := QL.t3_27 (S := S) (QF.and H _) (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ =>
      Arg.app (.rel k l) ρ ∈ₖ μ) (R =ₖ Arg.app (.rel k l) ρ ↾ₖ κ)) (T =ₖ Arg.app (.rel k l) ρ ↾ₖ lam))
    have h := qsyl (qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))) (q80_62 P (Arg.app (.rel k l) ρ) hκ hlam)
    qcomp (qextPut (qextMemDesc _) (qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qsyl h (QL.t3_26 _ _)))
      (qextPut (qextMemDesc _) (qsyl f (QL.t3_27 _ _)) (qsyl h (QL.t3_27 _ _))))
/-- ✱80·68 `⊢ : R ∈ P_Δ'(κ − ι'y) . y ∈ κ . xPy . ⊃ . R ⊍ x ↓ y ∈ P_Δ'κ`. PM's Dem. -/
theorem q80_68 [Reducibility S] (x : Sym V k) (y : Sym V l) : QThm S (imp
    (QF.and (QF.and (symDesc (symFnVia P𝚫ₖ (fun α => κ −ₖ α) (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ) (y ∈ₖ κ)) (symHolds x P y))
    (symCouple x y fun Q => symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ⊍ₖ Q ∈ₖ μ)) :=
  let B := QF.and (symDesc (symFnVia P𝚫ₖ (fun α => κ −ₖ α) (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ) (y ∈ₖ κ)
  have p := QL.t3_27 (S := S) B (symHolds x P y)
  have m := qsyl (QL.t3_26 (S := S) B (symHolds x P y)) (QL.t3_27 _ _)
  have gx := qsyl p (qholdsLeft x P y)
  have gy := qsyl p (qholdsRight x P y)
  have r := qsyl (qmpIff (qsyl (QL.t3_26 (S := S) B (symHolds x P y)) (QL.t3_26 _ _))
      (qselsViaMem (E := fun α => κ −ₖ α)
    (qmapDiffR κ) (fun _ => qgivenInter _ _) (qiotaIs gy) R)) (qiffMpr (qselsMem P (κ −ₖ symUnit y) R))
  have q := qselsPair p
  qmprIff (qselsMove (qselsSum (qselsGivenRel r) r q (qremApart κ (symUnit y)) (qselsSub r) (qselsSub q))
      (qlessBack (qsyl m (qmemGivenR y κ)) (qiotaSubUnder m)))
    (qcoupleUnder gx gy ((qmapRUnionR R).ext (qextMemDesc _)))
/-- ✱80·69 `⊢ : ∃!P_Δ'(κ ∪ λ) . ≡ . ∃!P_Δ'κ . ∃!P_Δ'λ`. PM's Dem. κ and λ (`lam` in Lean) have the premise that some
    φ! gives each, which PM does not print (`not_qthm_star80_69_without_given_κ`,
    `not_qthm_star80_69_without_given_lambda`). -/
theorem q80_69 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (iff (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) :=
  qiffI (qdescHasOut (QL.t2_08 _) fun φ =>
      have h := qsyl (QL.t3_27 (S := S) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ) _) (q80_62 P (Arg.app _ φ) hκ hlam)
      qcomp (qdescHas (qsyl h (QL.t3_26 _ _))) (qdescHas (qsyl h (QL.t3_27 _ _))))
    (qdescHasOut (QL.t3_26 _ _) fun _ => qdescHasOut (qweak (QL.t3_27 _ _)) fun _ =>
      qdescHas (qselsOver (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)))

/-! ## ✱80·7 to ✱80·78 -/
/-- From R ∈ P_Δ'κ under H: κ ⊂ ᗡ'P under H, for the class that ᗡ'P is (✱80·2). -/
theorem qselsArgSub [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {κ : Sym V (.cls l)}
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))) : QThm S (imp H (κ ⊂ₖ symCdomCls P)) :=
  qextGet (G := fun γ => γ ⊂ₖ symCdomCls P) (qextSubL _) (qselsCdom h) (qsyl (qselsSub h) (qcdomMono R P))
/-- ✱80·7 `⊢ : ᗡ'P ∩ ᗡ'Q = Λ . κ ⊂ ᗡ'P . λ ⊂ ᗡ'Q . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ⊃ . M ∸ Q ∈ P_Δ'κ . M ∸ P ∈ Q_Δ'λ`. PM's
    Dem., with P ∩̇ Q = Λ̇ and ✱25·491 together at values (`qlessOther`). κ and λ (`lam` in Lean) have the premise
    that some φ! gives each, which PM does not print (`not_qthm_star80_7_without_given_κ`,
    `not_qthm_star80_7_without_given_lambda`). -/
theorem q80_7 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp
      (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
        (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
        (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ))) :=
  let A := QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
      (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)
  have m := QL.t3_27 (S := S) (QF.and A (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have h := QL.t3_26 (S := S) (QF.and A (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have hp := qsyl h (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
  have hq := qsyl h (QL.t3_27 _ _)
  have d := qsyl h (qsyl (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qcdomsMeet P Q))
  have sp := qsyl hp (qrelCdom.imp P (qextSubR κ))
  have sq := qsyl hq (qrelCdom.imp Q (qextSubR lam))
  have e1 := qapartSub (β := symCdomCls Q) d sp (qput (qsym22_42 _))
  have e2 := qapartSub (β := symCdomCls P) (qmeetTurn d) sq (qput (qsym22_42 _))
  have p := qhalf (qselsSub m) (qselsCdom m) e1 e2
  have q := qhalfR (qselsSub m) (qselsCdom m) e1 e2
  have s' := qrSubTrans (qselsSub m) (qput (QThm.mp (qsym23_57 P Q) (qeqSubR _ _)))
  qcomp (qextPut (qextMemDesc _) (qeqTransUnder (qlessOther (qselsSub m) d) (qturnUnder p)) (qselsHalf m
      (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _))) p (qsyl hp (qcdomGiven P _)) (qput hκ)))
    (qextPut (qextMemDesc _) (qeqTransUnder (qlessOther s' (qmeetTurn d)) (qturnUnder q)) (qselsHalf m
      (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_27 _ _))) q (qsyl hq (qcdomGiven Q _)) (qput hlam)))
/-- ✱80·71 `⊢ : ᗡ'P ∩ ᗡ'Q = Λ . M ∸ Q ∈ P_Δ'κ . M ∸ P ∈ Q_Δ'λ . ⊃ . M ∈ (P ⊍ Q)_Δ'(κ ∪ λ)`. PM's Dem., with P ∩̇ Q =
    Λ̇ and ✱25·493 together at values (`qlessSum`), and κ ∩ λ = Λ from κ ⊂ ᗡ'P and λ ⊂ ᗡ'Q. M has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star80_71_without_given`). -/
theorem q80_71 [Reducibility S] {M : Sym V (.rel k l)} (hM : QThm S (symGiven M)) : QThm S (imp
    (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ)) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ))
    (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)) :=
  let A := QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
    (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ)
  have b := QL.t3_27 (S := S) A (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ)
  have h := QL.t3_26 (S := S) A (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ)
  have a := qsyl h (QL.t3_27 _ _)
  have d := qsyl h (qsyl (QL.t3_26 _ _) (qcdomsMeet P Q))
  qextPut (qextMemDesc _) (qlessSum (qput hM) d) (qselsSumOf a b (qapartSub d (qselsArgSub a) (qselsArgSub b)))
/-- ✱80·72 `⊢ :. ᗡ'P ∩ ᗡ'Q = Λ . κ ⊂ ᗡ'P . λ ⊂ ᗡ'Q . ⊃ : M ∈ (P ⊍ Q)_Δ'(κ ∪ λ) . ≡ . M ∸ Q ∈ P_Δ'κ . M ∸ P ∈ Q_Δ'λ`
    [✱80·7·71] The hint. M, κ and λ (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_72_without_given_M`, `not_qthm_star80_72_without_given_κ`,
    `not_qthm_star80_72_without_given_lambda`). -/
theorem q80_72 [Reducibility S] {M : Sym V (.rel k l)} (hM : QThm S (symGiven M)) {κ lam : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) : QThm S (imp
      (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
        (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
      (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
        (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ)))) :=
  qiffIn (q80_7 P Q M hκ hlam) (qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
    (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (q80_71 P Q κ lam hM))
/-- ✱80·73 `⊢ : Q = P ↾ κ . R = P ↾ λ . ⊃ . P_Δ'(κ ∪ λ) = (Q ⊍ R)_Δ'(κ ∪ λ)`. PM's Dem., with the lemma from which
    ✱80·23 is had (`qselsSame`). P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star80_73_without_given`). -/
theorem q80_73 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) :
    QThm S (imp (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ =>
      symDesc ((Q ⊍ₖ R)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ =ₖ ν)) :=
  have u := qeqTransUnder (qsyl (QL.t3_26 (S := S) (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (qmapRUnionL R _ _))
    (qeqTransUnder (qsyl (QL.t3_27 _ _) (qmapRUnionR (P ↾ₖ κ) _ _)) (qput (qsymEqSymm (qlimUnion P κ lam))))
  have g := qput (H := QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (qgivenUnion (S := S) κ lam)
  qselsPut2 (qput hP) (qput (qgivenRUnion Q R)) g g (qselsSame (qput hP) (qput (qgivenRUnion Q R)) (qturnUnder
    (qeqTransUnder (qsyl u (qmapLimL (κ ∪ₖ lam) _ _)) (qput (qlimSelf P (κ ∪ₖ lam))))))
/-- ✱80·731 `⊢ : Q = P ↾ κ . R = P ↾ λ . κ ∪ λ ⊂ ᗡ'P . ⊃ . κ = ᗡ'Q . λ = ᗡ'R`. PM's Dem. κ and λ (`lam` in Lean) have
    the premise that some φ! gives each, which PM does not print (`not_qthm_star80_731_without_given_κ`,
    `not_qthm_star80_731_without_given_lambda`). -/
theorem q80_731 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (symDesc (ᗡₖ ʻₖ P) fun γ => κ ∪ₖ lam ⊂ₖ γ))
      (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ =ₖ γ) (symDesc (ᗡₖ ʻₖ R) fun γ => lam =ₖ γ))) :=
  have h := QL.t3_26 (S := S) (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (symDesc (ᗡₖ ʻₖ P) fun γ => κ ∪ₖ lam ⊂ₖ γ)
  have s := qsyl (qsyl (QL.t3_27 (S := S) (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam))
    (symDesc (ᗡₖ ʻₖ P) fun γ => κ ∪ₖ lam ⊂ₖ γ)) (qrelCdom.imp P (qextSubR _))) (qiffMpr (qsym22_59 _ _ _))
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl h (QL.t3_27 _ _)
  qcomp (qcdomPut (qsyl a (qeqGivenL _ _)) (Kind.ext_eqR (Arg.isKind _) κ) (qturnUnder (qeqTransUnder
      (qsyl a (qkfunCdom.2 _ _)) (qlimCdom (qput hκ) (qsyl s (QL.t3_26 _ _))))))
    (qcdomPut (qsyl b (qeqGivenL _ _)) (Kind.ext_eqR (Arg.isKind _) lam) (qturnUnder (qeqTransUnder
      (qsyl b (qkfunCdom.2 _ _)) (qlimCdom (qput hlam) (qsyl s (QL.t3_27 _ _))))))
/-- ✱80·732 `⊢ : Q = P ↾ κ . R = P ↾ λ . κ ∩ λ = Λ . ⊃ . ᗡ'Q ∩ ᗡ'R = Λ`. PM's Dem. -/
theorem q80_732 [Reducibility S] : QThm S (imp
    (QF.and (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (κ ∩ₖ lam =ₖ Λₖ))
    (symDesc (ᗡₖ ʻₖ Q) fun γ => symDesc (ᗡₖ ʻₖ R) fun δ => γ ∩ₖ δ =ₖ Λₖ)) :=
  have h := QL.t3_26 (S := S) (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (κ ∩ₖ lam =ₖ Λₖ)
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl h (QL.t3_27 _ _)
  have sub : ∀ {A : QF V} {T : Sym V (.rel k l)} {γ : Sym V (.cls l)}, QThm S (imp A (T =ₖ P ↾ₖ γ)) →
      QThm S (imp A (symCdomCls T ⊂ₖ γ)) := fun {_ _ γ} e => qextPut (G := fun δ => δ ⊂ₖ γ) (qextSubL γ)
    (qeqTransUnder (qsyl e (qkfunCdom.2 _ _)) (qput (qsym35_64 P γ))) (qput (qsym22_43 γ _))
  qmprIff (qapartSub (QL.t3_27 _ _) (sub a) (sub b)) (qrelCdom.at2Under qrelCdom (qsyl a (qeqGivenL _ _))
    (qsyl b (qeqGivenL _ _)) (fun δ => (qmapInterL δ).ext (Kind.ext_eqL (Arg.isKind _) _))
    fun γ => (qmapInterR γ).ext (Kind.ext_eqL (Arg.isKind _) _))
/-- ✱80·74 `⊢ : κ ∩ λ = Λ . M ∈ P_Δ'(κ ∪ λ) . ⊃ . M ↾ κ = M ↾ −λ = M ∸ P ↾ λ . M ↾ λ = M ↾ −κ = M ∸ P ↾ κ`. At values
    x and y (`qlimOther`, `qlimLess`): for a y in κ ∪ λ, y ∈ κ exactly if y is no λ. PM has a chain of identities by
    ✱24, ✱25 and ✱35. -/
theorem q80_74 [Reducibility S] : QThm S (imp
    (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
    (QF.and (QF.and (M ↾ₖ κ =ₖ M ↾ₖ −ₖlam) (M ↾ₖ −ₖlam =ₖ M ∩̇ₖ ∸ₖ(P ↾ₖ lam)))
      (QF.and (M ↾ₖ lam =ₖ M ↾ₖ −ₖκ) (M ↾ₖ −ₖκ =ₖ M ∩̇ₖ ∸ₖ(P ↾ₖ κ))))) :=
  have d := QL.t3_26 (S := S) (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have m := QL.t3_27 (S := S) (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
  have c := qselsCdom m
  qcomp (qcomp (qlimOther c d) (qlimLess lam (qselsSub m)))
    (qcomp (qlimOther (qeqTransUnder c (qput (qsym22_57 κ lam))) (qmeetTurn d)) (qlimLess κ (qselsSub m)))
/-- ✱80·75 `⊢ : κ ∩ λ = Λ . M ∈ P_Δ'(κ ∪ λ) . ⊃ . M ∸ P ↾ λ ∈ P_Δ'κ . M ∸ P ↾ κ ∈ P_Δ'λ` [✱80·62·74] The hint. κ and λ
    (`lam` in Lean) have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_75_without_given_κ`, `not_qthm_star80_75_without_given_lambda`). -/
theorem q80_75 [Reducibility S] {κ lam : Sym V (.cls l)} (hκ : QThm S (symGiven κ)) (hlam : QThm S (symGiven lam)) :
    QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
      (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖ(P ↾ₖ lam) ∈ₖ μ)
        (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖ(P ↾ₖ κ) ∈ₖ μ))) :=
  have h := qsyl (QL.t3_27 (S := S) (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)) (q80_62 P M hκ hlam)
  have e := q80_74 (S := S) P M κ lam
  have t : ∀ {A B C : QF V}, QThm S (imp A (QF.and B C)) → QThm S (imp A B) ∧ QThm S (imp A C) := fun h =>
    ⟨qsyl h (QL.t3_26 _ _), qsyl h (QL.t3_27 _ _)⟩
  qcomp (qextGet (qextMemDesc _) (qeqTransUnder (t (t e).1).1 (t (t e).1).2) (t h).1)
    (qextGet (qextMemDesc _) (qeqTransUnder (t (t e).2).1 (t (t e).2).2) (t h).2)
/-- M ∸ R ∈ P_Δ'(μ − κ) under H, from M ∈ P_Δ'μ, R ∈ P_Δ'κ and R ⪽ M under H: ✱80·76. -/
theorem qselsMinus [Reducibility S] {H : QF V} {P M R : Sym V (.rel k l)} {κ μ : Sym V (.cls l)}
    (m : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν))) (r : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)))
    (s : QThm S (imp H (R ⪽ₖ M))) : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν)) :=
  qselsMake (qselsGivenRel m) (qoneClsSub (qput (qgivenRInter _ _)) (qselsOne m) (qput (qsym23_43 _ _)))
    (qrSubTrans (qput (qsym23_43 _ _)) (qselsSub m)) (qeqTransUnder (qsyl (qcomp (qselsOne m) s) (qcdomDiff _ _))
      (qeqTransUnder (qsyl (qselsCdom m) (qmapDiffL _ _ _)) (qsyl (qselsCdom r) (qmapDiffR _ _ _))))
/-- R ∈ P_Δ'κ under H, from M ∈ P_Δ'μ, M ∸ R ∈ P_Δ'(μ − κ), R ⪽ M and κ ⊂ μ under H, if H implies that predicative
    functions give R and κ: ✱80·77. -/
theorem qselsRest [Reducibility S] {H : QF V} {P M R : Sym V (.rel k l)} {κ μ : Sym V (.cls l)}
    (gR : QThm S (imp H (symGiven R))) (gκ : QThm S (imp H (symGiven κ)))
    (m : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν)))
    (r : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν))) (s : QThm S (imp H (R ⪽ₖ M)))
    (hs : QThm S (imp H (κ ⊂ₖ μ))) : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) :=
  -- μ − κ = ᗡ'M − ᗡ'R
  have e := qeqTransUnder (qturnUnder (qselsCdom r)) (qsyl (qcomp (qselsOne m) s) (qcdomDiff M R))
  have c := qselsCdom m
  qselsMake (qselsGivenRel m) (qoneClsSub gR (qselsOne m) s) (qrSubTrans s (qselsSub m))
    (qclsEqUnder (qput (qkfunCdom.1 R)) gκ fun θ => qiffIn
      (qcases (Arg.app l θ ∈ₖ κ) (QL.t3_27 _ _) (qclash (qweak (QL.t3_27 _ _)) (qlessNot (qeqTake (qweak (qweak e))
        (qlessIn (qeqTake (qweak (qweak c)) (qsubTake (qweak (qweak (qsyl s (qcdomMono R M)))) (qweak (QL.t3_27 _ _))))
          (QL.t3_27 _ _))))))
      (qcases (Arg.app l θ ∈ₖ symCdomCls R) (QL.t3_27 _ _) (qclash (qweak (QL.t3_27 _ _)) (qlessNot (qeqTakeR
        (qweak (qweak e)) (qlessIn (qeqTakeR (qweak (qweak c)) (qsubTake (qweak (qweak hs)) (qweak (QL.t3_27 _ _))))
          (QL.t3_27 _ _)))))))
/-- ✱80·76 `⊢ : M ∈ P_Δ'μ . R ∈ P_Δ'κ . R ⪽ M . ⊃ . M ∸ R ∈ P_Δ'(μ − κ)`. PM's Dem. (`qselsMinus`). -/
theorem q80_76 [Reducibility S] (μ : Sym V (.cls l)) : QThm S (imp
    (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν) (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) (R ⪽ₖ M))
    (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν)) :=
  qselsMinus (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱80·761 `⊢ : κ ∩ λ = Λ . M ∈ P_Δ'(κ ∪ λ) . R ∈ P_Δ'κ . R ⪽ M . ⊃ . M ∸ R ∈ P_Δ'λ`. PM's Dem. λ, `lam` in Lean, has
    the premise that some φ! gives it, which PM does not print (`not_qthm_star80_761_without_given`). -/
theorem q80_761 [Reducibility S] {lam : Sym V (.cls l)} (hlam : QThm S (symGiven lam)) : QThm S (imp
    (QF.and (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (R ⪽ₖ M))
    (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖR ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (R ⪽ₖ M)
  have a := qsyl h (QL.t3_26 _ _)
  qselsMove (qselsMinus (qsyl a (QL.t3_27 _ _)) (qsyl h (QL.t3_27 _ _)) (QL.t3_27 _ _))
    (qsumLess (qput hlam) (qsyl a (QL.t3_26 _ _)))
/-- ✱80·77 `⊢ : M ∈ P_Δ'μ . M ∸ R ∈ P_Δ'(μ − κ) . R ⪽ M . κ ⊂ μ . ⊃ . R ∈ P_Δ'κ`. Not by M ∸ (M ∸ R). R ⪽ M gives R ∈
    1 → Cls and R ⪽ P, and ᗡ'R = κ is had at each y from μ − κ = ᗡ'M − ᗡ'R (✱72·91) and κ ⊂ μ (`qselsRest`). PM
    applies ✱80·76 to M ∸ R and shows that M ∸ (M ∸ R) = R. R and κ have the premise that some φ! gives each, which PM
    does not print (`not_qthm_star80_77_without_given_R`, `not_qthm_star80_77_without_given_κ`). -/
theorem q80_77 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) (μ : Sym V (.cls l)) : QThm S (imp
      (QF.and (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν)
        (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν)) (R ⪽ₖ M)) (κ ⊂ₖ μ))
      (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) :=
  have h := QL.t3_26 (S := S) (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν)
    (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν)) (R ⪽ₖ M)) (κ ⊂ₖ μ)
  have a := qsyl h (QL.t3_26 _ _)
  qselsRest (qput hR) (qput hκ) (qsyl a (QL.t3_26 _ _)) (qsyl a (QL.t3_27 _ _)) (qsyl h (QL.t3_27 _ _)) (QL.t3_27 _ _)
/-- ✱80·771 `⊢ : κ ∩ λ = Λ . M ∈ P_Δ'(κ ∪ λ) . M ∸ R ∈ P_Δ'λ . R ⪽ M . ⊃ . R ∈ P_Δ'κ`. PM's Dem., with the lemma from
    which ✱80·77 is had (`qselsRest`). R and κ have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_771_without_given_R`, `not_qthm_star80_771_without_given_κ`). -/
theorem q80_771 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) {κ : Sym V (.cls l)}
    (hκ : QThm S (symGiven κ)) : QThm S (imp
      (QF.and (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
        (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖR ∈ₖ μ)) (R ⪽ₖ M))
      (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
    (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖR ∈ₖ μ)) (R ⪽ₖ M)
  have a := qsyl h (QL.t3_26 _ _)
  have b := qsyl h (QL.t3_27 _ _)
  qselsRest (qput hR) (qput hκ) (qsyl a (QL.t3_27 _ _)) (qselsMove b (qturnUnder (qsumLess (qselsGivenCls b)
    (qsyl a (QL.t3_26 _ _))))) (QL.t3_27 _ _) (qput (QThm.mp (qsym22_58 κ lam) (QL.t3_26 _ _)))
/-- `R ∈ P_Δ'E(ι'y)`, with the class that ι'y is, under H, from the same with the description ι'y (✱30·02), for an E
    that preserves identity and whose values predicative functions give; -/
theorem qselsViaOut [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {y : Sym V m}
    {E : Sym V (.cls m) → Sym V (.cls l)} (hE : KFun S E)
    (h : QThm S (imp H (symDesc (symFnVia P𝚫ₖ E (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (E (symUnit y))) fun μ => R ∈ₖ μ)) :=
  qsyl (qmpIff h (qselsViaMem hE.2 (fun _ => hE.1 _) (qiotaIs (qsyl (qsyl h (qselsViaGiven P _ _ _))
    (qsyl (QL.t3_27 _ _) (qfnGiven _ y)))) R)) (qiffMpr (qselsMem P _ R))
/-- and back, if H implies that a predicative function gives y. -/
theorem qselsViaIn [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {y : Sym V m}
    {E : Sym V (.cls m) → Sym V (.cls l)} (hE : KFun S E) (hy : QThm S (imp H (symGiven y)))
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (E (symUnit y))) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (symDesc (symFnVia P𝚫ₖ E (ιₖ ʻₖ y)) fun μ => R ∈ₖ μ)) :=
  qmprIff (qsyl h (qiffMp (qselsMem P _ R))) (qselsViaMem hE.2 (fun _ => hE.1 _) (qiotaIs hy) R)
/-- ✱80·78 `⊢ : M ∈ P_Δ'μ . xMy . ⊃ . M ∸ x ↓ y ∈ P_Δ'(μ − ι'y)`. PM's Dem., with the lines of ✱80·76 for x ↓ y
    (`qselsDrop`). -/
theorem q80_78 [Reducibility S] (μ : Sym V (.cls l)) (x : Sym V k) (y : Sym V l) : QThm S (imp
    (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν) (symHolds x M y))
    (symCouple x y fun Q => symDesc (symFnVia P𝚫ₖ (fun α => μ −ₖ α) (ιₖ ʻₖ y)) fun ν => M ∩̇ₖ ∸ₖQ ∈ₖ ν)) :=
  have m := QL.t3_26 (S := S) (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν) (symHolds x M y)
  have h := QL.t3_27 (S := S) (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν) (symHolds x M y)
  have gy := qsyl h (qholdsRight x M y)
  qmprIff (qselsViaIn ⟨fun _ => qgivenInter _ _, qmapDiffR μ⟩ gy (qselsDrop m h))
      (qcoupleUnder (qsyl h (qholdsLeft x M y))
    gy ((qmapRDiffR M).ext (qextMemDesc _)))
end Sums

/-! ## ✱80·8 to ✱80·84 -/
section Arguments
variable (P : Sym V (.rel k l)) (κ α β : Sym V (.cls l))
/-- ✱80·8 `⊢ : ∃!P_Δ'κ . ⊃ . ᗡ'ṡ'P_Δ'κ = κ`. PM's Dem. -/
theorem q80_8 [Reducibility S] : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
    (symDesc (symFnVia ᗡₖ (fun μ => ṡʻμ) (P𝚫ₖ ʻₖ κ)) fun γ => γ =ₖ κ)) :=
  let H := symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ
  have g := qselsGiven (S := S) P κ fun μ => ∃!ₖ μ
  have gP := qsyl g (QL.t3_26 _ _)
  have gκ := qsyl g (QL.t3_27 _ _)
  have e : QThm S (imp H (ṡʻsymSelectionCls P κ =ₖ P ↾ₖ κ)) :=
    qmpIff (q80_42 P κ) (qselsUnder gP gκ (qkfunRSum.ext (Kind.ext_eqL (Arg.isKind _) _)))
  qmprIff (qeqTransUnder (qsyl e (qkfunCdom.2 _ _)) (qlimCdom gκ (qsyl (q80_2 P κ) (qrelCdom.imp P (qextSubR κ)))))
    (qviaPut qrelCdom qkfunRSum (qmprIff (qput ((Arg.isKind _).reflX ((qkfunSels P).1 κ)))
      (qselsUnder gP gκ (Kind.ext_eqL (Arg.isKind _) _))) (Kind.ext_eqL (Arg.isKind _) κ))
/-- α = β under H, from R ∈ P_Δ'α and R ∈ Q_Δ'β under H: each is ᗡ'R. -/
theorem qselsArgEq [Reducibility S] {H : QF V} {P Q R : Sym V (.rel k l)} {α β : Sym V (.cls l)}
    (a : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ α) fun μ => R ∈ₖ μ))) (b : QThm S (imp H (symDesc (Q𝚫ₖ ʻₖ β) fun μ => R ∈ₖ μ)))
      :
    QThm S (imp H (α =ₖ β)) := qeqTransUnder (qturnUnder (qselsCdom a)) (qselsCdom b)
/-- ✱80·81 `⊢ : ∃!P_Δ'α . P_Δ'α = P_Δ'β . ⊃ . α = β`. Shorter than PM's Dem.: an R that is a member of P_Δ'α is one of
    P_Δ'β, and so α = ᗡ'R = β (`qselsArgEq`). PM goes by ✱80·8. -/
theorem q80_81 [Reducibility S] : QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ α) fun μ => ∃!ₖ μ)
    (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => μ =ₖ ν)) (α =ₖ β)) :=
  let G := fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => μ =ₖ ν
  have e := qsyl (QL.t3_27 (S := S) (symDesc (P𝚫ₖ ʻₖ α) fun μ => ∃!ₖ μ) (symDesc (P𝚫ₖ ʻₖ α) G)) (qsyl
    (qselsOut (G := G) (Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _))
      (qselsOut (Kind.ext_eqR (Arg.isKind _) _)))
  qdescHasOut (QL.t3_26 _ _) fun _ =>
    have r := QL.t3_27 (S := S) _ (symDesc (P𝚫ₖ ʻₖ α) fun μ => Arg.app (.rel k l) _ ∈ₖ μ)
    qselsArgEq r (qselsOfCls (qselsGivenRel r) (qeqTake (qweak e) (qselsToCls r)))
/-- ✱80·82 `⊢ : α ≠ β . ⊃ . P_Δ'α ∩ P_Δ'β = Λ`. PM's Dem., for one R that would be a member of both. P, α and β have
    the premise that some φ! gives each, which PM does not print (`not_qthm_star80_82_without_given_P`,
    `not_qthm_star80_82_without_given_α`, `not_qthm_star80_82_without_given_β`). -/
theorem q80_82 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {α β : Sym V (.cls l)}
    (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) : QThm S (imp (α ≠ₖ β)
      (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => μ ∩ₖ ν =ₖ Λₖ)) :=
  qmprIff (qapartUnder fun _ => qrefute (qselsArgEq (qselsOfCls (qput hP) (qweak (QL.t3_27 (S := S) (α ≠ₖ β) _)))
      (qselsOfCls (qput hP) (QL.t3_27 (S := S) (QF.and (α ≠ₖ β) _) _))) (qweak (QL.t3_26 _ _)))
    (qput (((qrelSels hP).is hα).at2 ((qrelSels hP).is hβ) (fun ν => (qmapInterL ν).ext (Kind.ext_eqL (Arg.isKind _) _))
      fun μ => (qmapInterR μ).ext (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱80·83 `⊢ . (−ι'Λ) ↿ P_Δ ∈ 1 → 1`. PM's Dem., with what λ P_Δ α says for the class (`qselsAt`) in the place of
    ✱80·12·13, so that nothing is asked of P. P_Δ is one-many since λ is that class; and an R that is a member of λ
    gives α = ᗡ'R = β, as in ✱80·81. -/
theorem q80_83 [Reducibility S] :
    QThm S (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls (.rel k l)))) fun μ => (−ₖμ) ↿ₖ P𝚫ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) :=
  let A := (−ₖ(symUnit (Λₖ : Sym V (.cls (.rel k l))))) ↿ₖ P𝚫ₖ
  -- λ A α asserts that λ is not Λ, that a predicative function gives P, and that λ is the class for α
  have a : ∀ φ θ, QThm S (imp (symHolds (Arg.app _ φ) A (Arg.app (.cls l) θ)) (QF.and (Arg.app _ φ ≠ₖ Λₖ)
      (QF.and (symGiven P) (Arg.app _ φ =ₖ symSelectionCls P (Arg.app _ θ))))) := fun _ _ =>
    qsyl (qiffMp (qsym35_1 _ P𝚫ₖ _ _)) (qandMono (qsyl (qcomplOut (QL.t2_08 _)) (qiffMp (qiffNeg (qmemUnit _ _))))
      (qsyl (qiffMp (qselsAt P _ _)) (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))))
  QThm.mp (QThm.mp (qandI
      (q10_11 fun φ => q10_11 fun ψ => q10_11 fun θ =>
        qeqTransUnder (qsyl (QL.t3_26 _ _) (qsyl (a φ θ) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
          (qturnUnder (qsyl (QL.t3_27 _ _) (qsyl (a ψ θ) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))))
      (q10_11 fun φ => q10_11 fun θ => q10_11 fun χ =>
        let B := QF.and (symHolds (Arg.app _ φ) A (Arg.app (.cls l) θ)) (symHolds (Arg.app _ φ) A (Arg.app (.cls l) χ))
        have p := qsyl (QL.t3_26 (S := S) (symHolds (Arg.app _ φ) A (Arg.app (.cls l) θ))
          (symHolds (Arg.app _ φ) A (Arg.app (.cls l) χ))) (a φ θ)
        have q := qsyl (QL.t3_27 (S := S) (symHolds (Arg.app _ φ) A (Arg.app (.cls l) θ))
          (symHolds (Arg.app _ φ) A (Arg.app (.cls l) χ))) (a φ χ)
        have n : QThm S (imp B (∃!ₖ Arg.app (.cls (.rel k l)) φ)) := qcases (∃!ₖ Arg.app (.cls (.rel k l)) φ)
            (QL.t3_27 _ _)
          (qclash (qsyl (QL.t3_27 _ _) (qiffMp (qsym24_51n ((Arg.isKind _).red_p φ)))) (qweak (qsyl p (QL.t3_26 _ _))))
        qexOut n fun _ =>
          have g := qweak (qsyl p (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
          qselsArgEq (qselsOfCls g (qeqTake (qweak (qsyl p (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (QL.t3_27 _ _)))
            (qselsOfCls g (qeqTake (qweak (qsyl q (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (QL.t3_27 _ _)))))
    (qiffMpr (q71_172 (qgivenLimDom _ _)))) (qiffMpr (qnullIs.at (G := fun μ => (−ₖμ) ↿ₖ P𝚫ₖ ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)
      ((KMap.comp (F := fun α => α ↿ₖ P𝚫ₖ) (fun α β => Double.symLimDom.2.1 α β P𝚫ₖ) qmapCompl).ext (qextMem _))))
/-- ✱80·84 `⊢ : Λ ∼∈ P_Δ''κ . ⊃ . P_Δ''κ sm κ`. Shorter than PM's Dem., which limits P_Δ to −ι'Λ and uses ✱80·83 and
    ✱73·22. Here P_Δ ↾ κ is the correlator (`qsameCorr`, from ✱73·28): for α and β in κ, P_Δ'α = P_Δ'β gives α = β,
    since P_Δ'α is not Λ. κ is a class of classes of things of the kind of y in xPy. P and κ have the premise that
    some φ! gives each, which PM does not print (`not_qthm_star80_84_without_given_P`,
    `not_qthm_star80_84_without_given_κ`). -/
theorem q80_84 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {κ : Sym V (.cls (.cls l))}
    (hκ : QThm S (symGiven κ)) :
    QThm S (imp (Λₖ ∼∈ₖ P𝚫ₖ ʻʻₖ κ) (symHolds (P𝚫ₖ ʻʻₖ κ) 𝐬𝐦ₖ κ)) :=
  qsimOf (qsameCorr (qrelSels hP) hκ fun φ θ => qded (qiffIn (
      let H := QF.and (Λₖ ∼∈ₖ P𝚫ₖ ʻʻₖ κ) (QF.and (Arg.app (.cls l) φ ∈ₖ κ) (Arg.app (.cls l) θ ∈ₖ κ))
      let E := symSelectionCls P (Arg.app (.cls l) φ) =ₖ symSelectionCls P (Arg.app (.cls l) θ)
      -- the class for φ! is not Λ
      have n : QThm S (imp (QF.and H E) (∃!ₖ symSelectionCls P (Arg.app (.cls l) φ))) :=
        qcases (∃!ₖ symSelectionCls P (Arg.app (.cls l) φ)) (QL.t3_27 _ _) (qclash
          (qsyl (qcomp (qweak (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qturnUnder (qsyl (QL.t3_27 _ _)
            (qiffMp (qsym24_51n ((qkfunSels P).1 _)))))) (qsyl (q10_24 (fun φ => QF.and (Arg.app (.cls l) φ ∈ₖ κ)
              (Λₖ =ₖ symSelectionCls P (Arg.app (.cls l) φ))) φ) (qiffMpr ((qrelSels hP).mem _ κ))))
          (qweak (qweak (QL.t3_26 _ _))))
      qexOut n fun _ => qselsArgEq (qselsOfCls (qput hP) (QL.t3_27 _ _))
        (qselsOfCls (qput hP) (qeqTake (qweak (QL.t3_27 H E)) (QL.t3_27 _ _))))
    (qsyl (QL.t3_27 _ _) ((qkfunSels P).2 _ _))))
end Arguments

/-! ## ✱80·9 to ✱80·94 -/
section Two
variable (P M : Sym V (.rel k l)) (β : Sym V (.cls l)) (y z : Sym V l)
/-- A proposition about P_Δ'(ι'y ∪ ι'z) asserts that predicative functions give P, y and z. -/
theorem qselsTwoGiven [Reducibility S] (P : Sym V (.rel k l)) (y z : Sym V l) (G : Sym V (.cls (.rel k l)) → QF V) :
    QThm S (imp (symDesc (symFnUnion P𝚫ₖ y z) G) (QF.and (symGiven P) (QF.and (symGiven y) (symGiven z)))) :=
  qsyl (qsyl (Kind.descE G) (Arg.isKind _).exOf) (QThm.mp (q10_11 fun χ => qcomp
      (qdescOut _ fun φ => qdescOut (G := fun γ => symHolds (Arg.app _ χ) P𝚫ₖ (Arg.app _ φ ∪ₖ γ)) _ fun _ =>
        qsyl (qiffMp (qselsAt P _ (Arg.app _ χ)))
        (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
      (qiota2Given y z fun β γ => symHolds (Arg.app _ χ) P𝚫ₖ (β ∪ₖ γ))) (qiffMp (q10_23 _ _)))
/-- G{P_Δ'(ι'y ∪ ι'z)} is G of the class for ι'y ∪ ι'z under H, with the classes that ι'y and ι'z are, if H implies that
    predicative functions give P, y and z, for an extensional G. -/
theorem qselsTwo [Reducibility S] {H : QF V} {P : Sym V (.rel k l)} {y z : Sym V l} (hP : QThm S (imp H (symGiven P)))
    (hy : QThm S (imp H (symGiven y))) (hz : QThm S (imp H (symGiven z))) {G : Sym V (.cls (.rel k l)) → QF V}
    (hG : Kind.Ext S (Arg.el (.cls (.rel k l))) G) :
    QThm S (imp H (iff (symDesc (symFnUnion P𝚫ₖ y z) G) (G (symSelectionCls P (symUnit y ∪ₖ symUnit z))))) :=
  qdescPutUnder hG (qput ((qkfunSels P).1 _)) fun χ => qimpIffTrans (qiotaUnionUnder hy hz
      (qextHoldsR P𝚫ₖ (Arg.app _ χ)))
    (qimpIffTransL (qiffTrans (qselsAt P _ (Arg.app _ χ)) (QL.t4_3 _ _))
      (qimpIffSymm (qsyl (qcomp hP (qput (qgivenUnion _ _))) (QL.t4_73 _ _))))
/-- `R ∈ P_Δ'(ι'y ∪ ι'z)`, with the classes that ι'y and ι'z are, under H, from the same with the descriptions; -/
theorem qselsTwoOut [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {y z : Sym V l}
    (h : QThm S (imp H (symDesc (symFnUnion P𝚫ₖ y z) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (symUnit y ∪ₖ symUnit z)) fun μ => R ∈ₖ μ)) :=
  have g := qsyl h (qselsTwoGiven P y z _)
  have gP := qsyl g (QL.t3_26 _ _)
  qselsOfCls gP (qmpIff h (qselsTwo gP (qsyl g (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
    (qsyl g (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qextMemCls R)))
/-- and back, if H implies that predicative functions give y and z. -/
theorem qselsTwoIn [Reducibility S] {H : QF V} {P R : Sym V (.rel k l)} {y z : Sym V l}
    (hy : QThm S (imp H (symGiven y))) (hz : QThm S (imp H (symGiven z)))
    (h : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (symUnit y ∪ₖ symUnit z)) fun μ => R ∈ₖ μ))) :
    QThm S (imp H (symDesc (symFnUnion P𝚫ₖ y z) fun μ => R ∈ₖ μ)) :=
  qmprIff (qselsToCls h) (qselsTwo (qselsGivenRel h) hy hz (qextMemCls R))
/-- M = u ↓ y ⊍ v ↓ z under H, for the relations that the couples are, from M ∈ P_Δ'(ι'y ∪ ι'z), uMy and vMz under H. -/
theorem qselsTwoIs [Reducibility S] {H : QF V} {P M : Sym V (.rel k l)} {y z : Sym V l} {u v : Sym V k}
    (m : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (symUnit y ∪ₖ symUnit z)) fun μ => M ∈ₖ μ)))
    (hu : QThm S (imp H (symHolds u M y))) (hv : QThm S (imp H (symHolds v M z))) :
    QThm S (imp H (M =ₖ symPair u y ⊍ₖ symPair v z)) :=
  have s := qsym22_58 (S := S) (symUnit y) (symUnit z)
  have a := qselsIsPair (qselsLess m (qput (qkfunUnit.1 y)) (qput (QThm.mp s (QL.t3_26 _ _))))
    (qlimIn hu (qunitHas (qsyl hu (qholdsRight u M y))))
  have b := qselsIsPair (qselsLess m (qput (qkfunUnit.1 z)) (qput (QThm.mp s (QL.t3_27 _ _))))
    (qlimIn hv (qunitHas (qsyl hv (qholdsRight v M z))))
  qeqTransUnder (qselsSplit m) (qeqTransUnder (qsyl a (qmapRUnionL _ _ _)) (qsyl b (qmapRUnionR _ _ _)))
/-- u ↓ y ⊍ v ↓ z ∈ P_Δ'(ι'y ∪ ι'z) under H, for the relations and classes that these are, from y ≠ z, uPy and vPz. -/
theorem qselsTwoHas [Reducibility S] {H : QF V} {P : Sym V (.rel k l)} {y z : Sym V l} {u v : Sym V k}
    (n : QThm S (imp H (y ≠ₖ z))) (hu : QThm S (imp H (symHolds u P y))) (hv : QThm S (imp H (symHolds v P z))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ (symUnit y ∪ₖ symUnit z)) fun μ => symPair u y ⊍ₖ symPair v z ∈ₖ μ)) :=
  have a := qselsPair hu
  have b := qselsPair hv
  qselsSum (qselsGivenRel a) a b (qunitsApart n) (qselsSub a) (qselsSub b)
/-- From M ∈ P_Δ'κ and y ∈ κ under H, what follows from yM-referents: C under H, if it follows from φ!My at each value.
    -/
theorem qselsTake [Reducibility S] {H C : QF V} {P M : Sym V (.rel k l)} {κ : Sym V (.cls l)} {y : Sym V l}
    (m : QThm S (imp H (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∈ₖ μ))) (hy : QThm S (imp H (y ∈ₖ κ)))
    (h : ∀ φ, QThm S (imp (QF.and H (symHolds (Arg.app k φ) M y)) C)) : QThm S (imp H C) :=
  qcdomOut (qmprIff hy (qselsArg m y)) h
/-- ✱80·9 `⊢ :. y ≠ z . ⊃ : M ∈ P_Δ'(ι'y ∪ ι'z) . ≡ . (∃u, v) . uPy . vPz . M = u ↓ y ⊍ v ↓ z`. The halves of M by
    ✱80·62 and the lines of ✱80·66, and each half a couple by the lines of ✱80·44 (`qselsTwoIs`); and back by the
    lines of ✱80·65 (`qselsTwoHas`). -/
theorem q80_9 [Reducibility S] : QThm S (imp (y ≠ₖ z)
    (iff (symDesc (symFnUnion P𝚫ₖ y z) fun μ => M ∈ₖ μ) (symEx fun u => symEx fun v =>
      QF.and (QF.and (symHolds u P y) (symHolds v P z))
        (symCouple u y fun Q => symCouple v z fun R => M =ₖ Q ⊍ₖ R)))) :=
  let A := symDesc (symFnUnion P𝚫ₖ y z) fun μ => M ∈ₖ μ
  let F := fun u v => QF.and (QF.and (symHolds u P y) (symHolds v P z))
    (symCouple u y fun Q => symCouple v z fun R => M =ₖ Q ⊍ₖ R)
  have two : ∀ {H : QF V} (φ ψ : V k.ty), QThm S (imp H (symGiven y)) → QThm S (imp H (symGiven z)) → QThm S (imp H (iff
      (symCouple (Arg.app k φ) y fun Q => symCouple (Arg.app k ψ) z fun R => M =ₖ Q ⊍ₖ R)
      (M =ₖ symPair (Arg.app k φ) y ⊍ₖ symPair (Arg.app k ψ) z))) := fun φ ψ gy gz =>
    qcouple2Under (qput ((Arg.isKind k).red_p φ)) gy (qput ((Arg.isKind k).red_p ψ)) gz
      (G := fun Q R => M =ₖ Q ⊍ₖ R) (fun R => (qmapRUnionL R).ext (Kind.ext_eqR (Arg.isKind _) M))
      fun Q => (qmapRUnionR Q).ext (Kind.ext_eqR (Arg.isKind _) M)
  have a := QL.t3_27 (S := S) (y ≠ₖ z) A
  have g := qsyl a (qsyl (qselsTwoGiven P y z _) (QL.t3_27 _ _))
  have m := qselsTwoOut a
  qiffIn (qselsTake m (qjoinL (qunitHas (qsyl g (QL.t3_26 _ _)))) fun φ =>
      qselsTake (qweak m) (qjoinR (qunitHas (qweak (qsyl g (QL.t3_27 _ _))))) fun ψ =>
        have u := qweak (A := symHolds (Arg.app k ψ) M z) (QL.t3_27 (S := S) (QF.and (y ≠ₖ z) A)
            (symHolds (Arg.app k φ) M y))
        have v := QL.t3_27 (S := S) (QF.and (QF.and (y ≠ₖ z) A) (symHolds (Arg.app k φ) M y))
            (symHolds (Arg.app k ψ) M z)
        have m' := qweak (A := symHolds (Arg.app k ψ) M z) (qweak (A := symHolds (Arg.app k φ) M y) m)
        qsyl (qcomp (qcomp (qrSubTake (qselsSub m') u) (qrSubTake (qselsSub m') v)) (qmprIff (qselsTwoIs m' u v)
          (two φ ψ (qsyl u (qholdsRight _ M y)) (qsyl v (qholdsRight _ M z)))))
          (qsyl (q10_24 (fun ψ => F (Arg.app k φ) (Arg.app k ψ)) ψ) (q10_24 (fun φ => symEx (F (Arg.app k φ))) φ)))
    (qexOut (QL.t3_27 _ _) fun φ => qexOut (QL.t3_27 _ _) fun ψ =>
      have f := QL.t3_27 (S := S) (QF.and (QF.and (y ≠ₖ z) (symEx fun u => symEx (F u))) (symEx (F (Arg.app k φ))))
        (F (Arg.app k φ) (Arg.app k ψ))
      have u := qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
      have v := qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
      have gy := qsyl u (qholdsRight _ P y)
      have gz := qsyl v (qholdsRight _ P z)
      qextPut (qextMemDesc _) (qmpIff (qsyl f (QL.t3_27 _ _)) (two φ ψ gy gz))
        (qselsTwoIn gy gz (qselsTwoHas (qweak (qweak (QL.t3_26 _ _))) u v)))
/-- ✱80·91 `⊢ : M ∈ P_Δ'(ι'y ∪ ι'z) . ⊃ . M = (M'y) ↓ y ⊍ (M'z) ↓ z`. Not by ✱71·6. M is the sum of its halves M ↾ ι'y
    and M ↾ ι'z, and each half is a couple (`qselsTwoIs`), for the values u and v of M'y and M'z. -/
theorem q80_91 [Reducibility S] : QThm S (imp (symDesc (symFnUnion P𝚫ₖ y z) fun μ => M ∈ₖ μ)
    (symDesc (M ʻₖ y) fun u => symCouple u y fun Q => symDesc (M ʻₖ z) fun v => symCouple v z fun R =>
      M =ₖ Q ⊍ₖ R)) :=
  let H := symDesc (symFnUnion P𝚫ₖ y z) fun μ => M ∈ₖ μ
  have h := QL.t2_08 (S := S) H
  have m := qselsTwoOut h
  have g := qsyl h (qsyl (qselsTwoGiven P y z _) (QL.t3_27 _ _))
  have gy := qsyl g (QL.t3_26 _ _)
  have gz := qsyl g (QL.t3_27 _ _)
  have has : ∀ {w : Sym V l}, QThm S (imp H (w ∈ₖ symUnit y ∪ₖ symUnit z)) →
      QThm S (imp H (symDesc (M ʻₖ w) fun u => symHolds u M w)) := fun {w} i =>
    qsyl (qcomp (qselsOne m) (qmprIff i (qselsArg m w))) (qoneHas M w)
  qimpMpH (has (qjoinL (qunitHas gy))) (qdescMonoH _ fun φ => qded (qmprIff
    (qimpMpH (qweak (has (qjoinR (qunitHas gz)))) (qdescMonoH _ fun ψ => qded (qmprIff
      (qselsTwoIs (qweak (qweak m)) (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _))
      (qcoupleUnder (G := fun R => M =ₖ symPair (Arg.app k φ) y ⊍ₖ R) (qput ((Arg.isKind k).red_p ψ))
        (qweak (qweak gz)) ((qmapRUnionR _).ext (Kind.ext_eqR (Arg.isKind _) M))))))
    (qcoupleUnder (G := fun Q => symDesc (M ʻₖ z) fun v => symCouple v z fun R => M =ₖ Q ⊍ₖ R)
      (qput ((Arg.isKind k).red_p φ)) (qweak gy) (Kind.ext_desc (F := fun v Q => symCouple v z fun R => M =ₖ Q ⊍ₖ R) _
        fun _ => qextCouple fun R => (qmapRUnionL R).ext (Kind.ext_eqR (Arg.isKind _) M)))))
/-- D'(u ↓ y ⊍ v ↓ z) = ι'u ∪ ι'v under H, for the relations and classes that these are, if H implies that predicative
    functions give y and z (✱33·26, ✱55·15). -/
theorem qdomPairs [Reducibility S] {H : QF V} (u v : Sym V k) {y z : Sym V l} (hy : QThm S (imp H (symGiven y)))
    (hz : QThm S (imp H (symGiven z))) :
    QThm S (imp H (symDomCls (symPair u y ⊍ₖ symPair v z) =ₖ symUnit u ∪ₖ symUnit v)) :=
  qeqTransUnder (qput (qsym33_26 _ _)) (qeqTransUnder (qsyl (qpairDom u hy) (qmapUnionL _ _ _))
    (qsyl (qpairDom v hz) (qmapUnionR _ _ _)))
/-- ✱80·92 `⊢ : y ≠ z . ⊃ . D''P_Δ'(ι'y ∪ ι'z) = ξ̂{(∃u, v) . uPy . vPz . ξ = ι'u ∪ ι'v}`. PM's Dem., with the lines
    of ✱80·9. P, y and z have the premise that some φ! gives each, which PM does not print
    (`not_qthm_star80_92_without_given_P`, `not_qthm_star80_92_without_given_y`,
    `not_qthm_star80_92_without_given_z`). -/
theorem q80_92 [Reducibility S] {P : Sym V (.rel k l)} (hP : QThm S (symGiven P)) {y z : Sym V l}
    (hy : QThm S (symGiven y)) (hz : QThm S (symGiven z)) : QThm S (imp (y ≠ₖ z)
      (symDesc (symFnUnion P𝚫ₖ y z) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun ξ => symEx fun u => symEx fun v =>
        QF.and (QF.and (symHolds u P y) (symHolds v P z))
          (symDesc (ιₖ ʻₖ u) fun α => symDesc (ιₖ ʻₖ v) fun β => ξ =ₖ α ∪ₖ β))) :=
  let F := fun (ξ : Sym V (.cls k)) (u v : Sym V k) => QF.and (QF.and (symHolds u P y) (symHolds v P z))
    (symDesc (ιₖ ʻₖ u) fun α => symDesc (ιₖ ʻₖ v) fun β => ξ =ₖ α ∪ₖ β)
  let C := symSelectionCls P (symUnit y ∪ₖ symUnit z)
  have un : ∀ {H : QF V} (χ : V (Arg.cls k).ty) (φ ψ : V k.ty), QThm S (imp H (iff
      (symDesc (ιₖ ʻₖ Arg.app k φ) fun α => symDesc (ιₖ ʻₖ Arg.app k ψ) fun β => Arg.app (.cls k) χ =ₖ α ∪ₖ β)
      (Arg.app (.cls k) χ =ₖ symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k ψ)))) := fun _ φ ψ =>
    qiotaUnionUnder (qput ((Arg.isKind k).red_p φ)) (qput ((Arg.isKind k).red_p ψ)) (Kind.ext_eqR (Arg.isKind _) _)
  qmprIff (qsymEqMemH (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextHoldsL 𝐃ₖ _)) fun χ => qimpIffTransL
      (qrelDom.mem _ C) (qiffIn
      (qexOut (QL.t3_27 _ _) fun ρ =>
        let R := Arg.app (.rel k l) ρ
        have f := QL.t3_27 (S := S) (QF.and (y ≠ₖ z) (symEx fun R => QF.and (R ∈ₖ C)
            (Arg.app (.cls k) χ =ₖ symDomCls R)))
          (QF.and (R ∈ₖ C) (Arg.app (.cls k) χ =ₖ symDomCls R))
        have m := qselsOfCls (qput hP) (qsyl f (QL.t3_26 _ _))
        have e := qsyl f (QL.t3_27 _ _)
        qselsTake m (qjoinL (qunitHas (qput hy))) fun φ => qselsTake (qweak m) (qjoinR (qunitHas (qput hz))) fun ψ =>
          have u := qweak (A := symHolds (Arg.app k ψ) R z) (QL.t3_27 (S := S) _ (symHolds (Arg.app k φ) R y))
          have v := QL.t3_27 (S := S) _ (symHolds (Arg.app k ψ) R z)
          have m' := qweak (A := symHolds (Arg.app k ψ) R z) (qweak (A := symHolds (Arg.app k φ) R y) m)
          qsyl (qcomp (qcomp (qrSubTake (qselsSub m') u) (qrSubTake (qselsSub m') v)) (qmprIff (qeqTransUnder
              (qweak (qweak e)) (qeqTransUnder (qsyl (qselsTwoIs m' u v) (qkfunDom.2 _ _))
                (qdomPairs _ _ (qput hy) (qput hz))))
              (un χ φ ψ)))
            (qsyl (q10_24 (fun ψ => F (Arg.app _ χ) (Arg.app k φ) (Arg.app k ψ)) ψ)
              (q10_24 (fun φ => symEx (F (Arg.app _ χ) (Arg.app k φ))) φ)))
      (qexOut (QL.t3_27 _ _) fun φ => qexOut (QL.t3_27 _ _) fun ψ =>
        have f := QL.t3_27 (S := S) (QF.and (QF.and (y ≠ₖ z) (symEx fun u => symEx (F (Arg.app _ χ) u)))
          (symEx (F (Arg.app _ χ) (Arg.app k φ)))) (F (Arg.app _ χ) (Arg.app k φ) (Arg.app k ψ))
        have t := qselsTwoHas (qweak (qweak (QL.t3_26 _ _))) (qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
          (qsyl f (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)))
        qexIn (G := fun R => QF.and (R ∈ₖ C) (Arg.app (.cls k) χ =ₖ symDomCls R)) (Kind.ext_and (qextMem C)
          (qkfunDom.ext (Kind.ext_eqR (Arg.isKind _) _))) (qput (qgivenRUnion _ _)) (qcomp (qselsToCls t)
            (qeqTransUnder (qmpIff (qsyl f (QL.t3_27 _ _)) (un χ φ ψ)) (qturnUnder
              (qdomPairs _ _ (qput hy) (qput hz))))))))
    (qselsTwo (qput hP) (qput hy) (qput hz) ((qmapImg 𝐃ₖ).ext (Kind.ext_eqL (Arg.isKind _) _)))
/-- ✱80·93 `⊢ : ∃!P_Δ'(ι'y ∪ ι'z) . ≡ . y, z ∈ ᗡ'P` [✱80·46·69] Not by the hint. From left to right by ✱80·2, since y
    and z are members of ι'y ∪ ι'z; from right to left by the couples u ↓ y and v ↓ z and ✱80·651 (`qselsOver`).
    Nothing is asked of P, y and z, although ✱80·69, which the hint cites, has premises. -/
theorem q80_93 [Reducibility S] : QThm S (iff (symDesc (symFnUnion P𝚫ₖ y z) fun μ => ∃!ₖ μ)
    (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => y ∈ₖ γ) (symDesc (ᗡₖ ʻₖ P) fun γ => z ∈ₖ γ))) :=
  have h := QL.t2_08 (S := S) (symDesc (symFnUnion P𝚫ₖ y z) fun μ => ∃!ₖ μ)
  qiffI (qdescHasOut h fun _ =>
      have m := QL.t3_27 (S := S) (symDesc (symFnUnion P𝚫ₖ y z) fun μ => ∃!ₖ μ) _
      have g := qsyl m (qsyl (qselsTwoGiven P y z _) (QL.t3_27 _ _))
      have s := qselsArgSub (qselsTwoOut m)
      qcomp (qsyl (qsubTake s (qjoinL (qunitHas (qsyl g (QL.t3_26 _ _))))) (qiffMpr (qinCdom P y)))
        (qsyl (qsubTake s (qjoinR (qunitHas (qsyl g (QL.t3_27 _ _))))) (qiffMpr (qinCdom P z))))
    (qcdomOut (qsyl (QL.t3_26 _ _) (qiffMp (qinCdom P y))) fun _ =>
      qcdomOut (qweak (qsyl (QL.t3_27 _ _) (qiffMp (qinCdom P z)))) fun _ =>
        have u := qweak (QL.t3_27 (S := S) _ (symHolds _ P y))
        have v := QL.t3_27 (S := S) _ (symHolds _ P z)
        qdescHas (qselsTwoIn (qsyl u (qholdsRight _ P y)) (qsyl v (qholdsRight _ P z))
          (qselsOver (qselsPair u) (qselsPair v))))
/-- ✱80·94 `⊢ : ∃!P_Δ'(β ∪ ι'z) . ≡ . ∃!P_Δ'β . z ∈ ᗡ'P` [✱80·46·69] As ✱80·93, with β for ι'y, by the lines of ✱80·6
    and ✱80·651. β has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star80_94_without_given`). -/
theorem q80_94 [Reducibility S] {β : Sym V (.cls l)} (hβ : QThm S (symGiven β)) :
    QThm S (iff (symDesc (symFnVia P𝚫ₖ (fun α => β ∪ₖ α) (ιₖ ʻₖ z)) fun μ => ∃!ₖ μ)
      (QF.and (symDesc (P𝚫ₖ ʻₖ β) fun μ => ∃!ₖ μ) (symDesc (ᗡₖ ʻₖ P) fun γ => z ∈ₖ γ))) :=
  have E : KFun S fun α : Sym V (.cls l) => β ∪ₖ α := ⟨fun _ => qgivenUnion _ _, qmapUnionR β⟩
  qiffI (qdescHasOut (QL.t2_08 _) fun _ =>
      have a := QL.t3_27 (S := S) (symDesc (symFnVia P𝚫ₖ (fun α => β ∪ₖ α) (ιₖ ʻₖ z)) fun μ => ∃!ₖ μ) _
      have m := qselsViaOut E a
      have gz := qsyl (qsyl a (qselsViaGiven P _ _ _)) (qsyl (QL.t3_27 _ _) (qfnGiven _ z))
      qcomp (qdescHas (qselsLess m (qput hβ) (qput (QThm.mp (qsym22_58 β (symUnit z)) (QL.t3_26 _ _)))))
        (qsyl (qsubTake (qselsArgSub m) (qjoinR (qunitHas gz))) (qiffMpr (qinCdom P z))))
    (qdescHasOut (QL.t3_26 _ _) fun _ => qcdomOut (qweak (qsyl (QL.t3_27 _ _) (qiffMp (qinCdom P z)))) fun _ =>
      have v := QL.t3_27 (S := S) _ (symHolds _ P z)
      qdescHas (qselsViaIn E (qsyl v (qholdsRight _ P z)) (qselsOver (qweak (QL.t3_27 _ _)) (qselsPair v))))
end Two
/-! ## Checks -/
/-- For a relation between terms and classes of terms ✱80·12, ✱80·14, ✱80·53 and ✱80·84 hold as printed: each premise on
    a letter is a theorem there. The κ of ✱80·84 is a class of classes, and keeps its premise. -/
theorem check_star80_terms [Reducibility S] {a b : Ty} (P Q M R : Sym V (.rel (.ind a) (.ind b)))
    (κ lam : Sym V (.cls (.ind b))) {ξ : Sym V (.cls (.cls (.ind b)))} (hξ : QThm S (symGiven ξ)) :
    QThm S (symE (P𝚫ₖ ʻₖ κ)) ∧
    QThm S (iff (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
      (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ P)) (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ κ))) ∧
    QThm S (imp
      (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
      (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T =>
        QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
          (M =ₖ R ⊍ₖ T)))) ∧
    QThm S (imp (Λₖ ∼∈ₖ P𝚫ₖ ʻʻₖ ξ) (symHolds (P𝚫ₖ ʻʻₖ ξ) 𝐬𝐦ₖ ξ)) :=
  ⟨q80_12 (Arg.given_rel P) (Arg.given_cls κ), q80_14 R κ (Arg.given_rel P),
    q80_53 P Q M (Arg.given_cls κ) (Arg.given_cls lam), q80_84 (Arg.given_rel P) hξ⟩
/-- ✱80·4 without its factor y ∈ κ: `R ∈ P_Δ'κ . xRy . x'Py . ⊃ . {(R ∸ x ↓ y) ⊍ x' ↓ y} ∈ P_Δ'κ`. The factor follows
    from the first two, since y ∈ ᗡ'R and ᗡ'R = κ. -/
theorem check_star80_4_without_factor [Reducibility S] (P R : Sym V (.rel k l)) (κ : Sym V (.cls l)) (x x' : Sym V k)
    (y : Sym V l) : QThm S (imp
      (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symHolds x R y)) (symHolds x' P y))
      (symCouple x y fun Q => symCouple x' y fun M => symDesc (P𝚫ₖ ʻₖ κ) fun μ => (R ∩̇ₖ ∸ₖQ) ⊍ₖ M ∈ₖ μ)) :=
  have h := QL.t3_26 (S := S) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symHolds x R y)) (symHolds x' P y)
  have r := qsyl h (QL.t3_26 _ _)
  have hx := qsyl h (QL.t3_27 _ _)
  qsyl (qcomp (qcomp (qcomp r (qmpIff (qcdomHas hx) (qselsArg r y))) hx) (QL.t3_27 _ _)) (q80_4 P R κ x x' y)

/-! ## What the premises are for -/
/-! ### What the counter-models use: P-selections from Λ, and what holds if no φ! gives a letter -/
section Needs
variable {j : Arg} {H A B C g : QF V}
/-- g is proved, if A implies `B . ≡ . C`, C implies g, and ∼g implies A and B; -/
theorem qneedR (h : QThm S (imp A (iff B C))) (a : QThm S (imp (.neg g) A)) (b : QThm S (imp (.neg g) B))
    (c : QThm S (imp C g)) : QThm S g :=
  QThm.mp (qsyl (qimpMpH b (qsyl (qsyl a h) (QL.t3_26 _ _))) c) (QL.t2_18 _)
/-- or if B implies g, and ∼g implies A and C. -/
theorem qneedL (h : QThm S (imp A (iff B C))) (a : QThm S (imp (.neg g) A)) (b : QThm S (imp (.neg g) C))
    (c : QThm S (imp B g)) : QThm S g :=
  QThm.mp (qsyl (qimpMpH b (qsyl (qsyl a h) (QL.t3_27 _ _))) c) (QL.t2_18 _)
/-- (∃φ) . Dφ implies what every Dφ implies. -/
theorem qexGives {τ : Ty} {D : V τ → QF V} (h : ∀ x, QThm S (imp (D x) C)) : QThm S (imp (ex D) C) :=
  QThm.mp (q10_11 h) (qiffMp (q10_23 _ _))
/-- A proposition about P_Δ'κ asserts that a predicative function gives P, -/
theorem qselsNeedsRel [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls l))
    (G : Sym V (.cls (.rel k l)) → QF V) : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) G) (symGiven P)) :=
  qsyl (qselsGiven P κ G) (QL.t3_26 _ _)
/-- and that one gives κ. -/
theorem qselsNeedsCls [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls l))
    (G : Sym V (.cls (.rel k l)) → QF V) : QThm S (imp (symDesc (P𝚫ₖ ʻₖ κ) G) (symGiven κ)) :=
  qsyl (qselsGiven P κ G) (QL.t3_27 _ _)
/-- E!P_Δ'κ asserts that a predicative function gives P. -/
theorem qselsExists [Reducibility S] (P : Sym V (.rel k l)) (κ : Sym V (.cls l)) :
    QThm S (imp (symE (P𝚫ₖ ʻₖ κ)) (symGiven P)) :=
  qsyl (Arg.isKind _).exOf (qexGives fun _ => qsyl (qiffMp (qselsAt P κ _)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
/-- R = Λ̇ under H, if H implies that a predicative function gives R and that R holds between no two things. -/
theorem qisNull [Reducibility S] {R : Sym V (.rel k l)} (gR : QThm S (imp H (symGiven R)))
    (n : ∀ φ θ, QThm S (imp H (.neg (symHolds (Arg.app k φ) R (Arg.app l θ))))) : QThm S (imp H (R =ₖ Λ̇ₖ)) :=
  qrelEqUnder gR (qput qgivenRNull) fun φ θ => qiffIn (qclash (QL.t3_27 _ _) (qweak (n φ θ)))
    (qclash (QL.t3_27 _ _) (qput (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ))))
/-- R ∈ P_Δ'μ under H, if H implies R = Λ̇, μ = Λ and that a predicative function gives P (✱80·26). -/
theorem qselsNull [Reducibility S] {P R : Sym V (.rel k l)} {μ : Sym V (.cls l)} (hP : QThm S (imp H (symGiven P)))
    (r : QThm S (imp H (R =ₖ Λ̇ₖ))) (m : QThm S (imp H (μ =ₖ Λₖ))) :
    QThm S (imp H (symDesc (P𝚫ₖ ʻₖ μ) fun ν => R ∈ₖ ν)) :=
  qselsMake hP (qextPut (G := fun R => R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (qextMem _) r (qput qnullOne.1))
    (qextPut (G := fun R => R ⪽ₖ P) (qextRSubL P) r (qput (qsym25_12 P)))
    (qeqTransUnder (qeqTransUnder (qsyl r (qkfunCdom.2 _ _)) (qput qnullSides.1)) (qturnUnder m))
variable (T : Sym V (.rel k l)) (β : Sym V (.cls l)) (α : Sym V (.cls k))
/-- Λ̇ = Λ̇ -/
theorem qnullIs0 [Reducibility S] : QThm S (imp H ((Λ̇ₖ : Sym V (.rel k l)) =ₖ Λ̇ₖ)) :=
  qput ((Arg.isKind _).reflX qgivenRNull)
/-- Λ = Λ -/
theorem qclsNull0 [Reducibility S] : QThm S (imp H ((Λₖ : Sym V (.cls k)) =ₖ Λₖ)) :=
  qput ((Arg.isKind _).reflX qgivenNull)
/-- Λ̇ ↾ β = Λ̇, -/
theorem qnullLim [Reducibility S] : QThm S (imp H ((Λ̇ₖ : Sym V (.rel k l)) ↾ₖ β =ₖ Λ̇ₖ)) :=
  qisNull (qput (qgivenLimCdom _ β)) fun φ θ => qrefute (qlimL (QL.t3_27 _ _))
    (qput (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)))
/-- and so Λ̇ ↾ β ∈ Cls → 1, -/
theorem qnullLimMany [Reducibility S] : QThm S ((Λ̇ₖ : Sym V (.rel k l)) ↾ₖ β ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) :=
  QThm.mp (qgivenRNull (k := k) (l := l)) (qextPut (G := fun R => R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (qextMem _) (qnullLim β)
    (qput qnullOne.2.1))
/-- R ↾ Λ = Λ̇, whatever R is, -/
theorem qlimByNull [Reducibility S] : QThm S (imp H (T ↾ₖ Λₖ =ₖ Λ̇ₖ)) :=
  qisNull (qput (qgivenLimCdom T Λₖ)) fun _ θ => qrefute (qlimR (QL.t3_27 _ _)) (qput (qsym24_105 (Arg.app l θ)))
/-- Λ̇ ∩̇ R = Λ̇, -/
theorem qnullMeet [Reducibility S] : QThm S (imp H ((Λ̇ₖ : Sym V (.rel k l)) ∩̇ₖ T =ₖ Λ̇ₖ)) :=
  qisNull (qput (qgivenRInter _ T)) fun φ θ => qrefute (qrMeetL (QL.t3_27 _ _))
    (qput (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)))
/-- (Λ̇ ⊍ Λ̇) ↾ β = Λ̇, and Λ̇ ⊍ Λ̇ = Λ̇. -/
theorem qnullSum [Reducibility S] : QThm S (imp H ((Λ̇ₖ : Sym V (.rel k l)) ⊍ₖ Λ̇ₖ =ₖ Λ̇ₖ)) ∧
    QThm S (imp H (((Λ̇ₖ : Sym V (.rel k l)) ⊍ₖ Λ̇ₖ) ↾ₖ β =ₖ Λ̇ₖ)) :=
  have n := fun φ θ => qsym25_105 (S := S) ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)
  ⟨qisNull (qput (qgivenRUnion _ _)) fun φ θ => qabsurd (qrJoinOut (QL.t3_27 _ _) (qclash (QL.t3_27 _ _) (qput (n φ θ)))
      (qclash (QL.t3_27 _ _) (qput (n φ θ)))),
    qisNull (qput (qgivenLimCdom _ β)) fun φ θ => qabsurd (qrJoinOut (qlimL (QL.t3_27 _ _)) (qclash (QL.t3_27 _ _)
      (qput (n φ θ))) (qclash (QL.t3_27 _ _) (qput (n φ θ))))⟩
/-- If no predicative function gives R: R ∩̇ U = Λ̇, for any U; -/
theorem qoffMeetRel [Reducibility S] (U : Sym V (.rel k l)) : QThm S (imp (.neg (symGiven T)) (T ∩̇ₖ U =ₖ Λ̇ₖ)) :=
  qisNull (qput (qgivenRInter T U)) fun _ _ => qrefute (qsyl (qrMeetL (QL.t3_27 _ _)) (qholdsGivenM _ T _))
      (QL.t3_26 _ _)
/-- if none gives α: α ∩ γ = Λ, for any γ, -/
theorem qoffMeetCls [Reducibility S] (γ : Sym V (.cls k)) : QThm S (imp (.neg (symGiven α)) (α ∩ₖ γ =ₖ Λₖ)) :=
  qapartUnder fun _ => qabsurd (qclash (qsyl (qweak (QL.t3_27 _ _)) (qmemGivenR _ α)) (qweak (QL.t3_26 _ _)))
/-- γ ∩ α = Λ, -/
theorem qoffMeetClsR [Reducibility S] (γ : Sym V (.cls k)) : QThm S (imp (.neg (symGiven α)) (γ ∩ₖ α =ₖ Λₖ)) :=
  qmeetTurn (qoffMeetCls α γ)
/-- α ∪ Λ = Λ -/
theorem qoffJoin [Reducibility S] : QThm S (imp (.neg (symGiven α)) (α ∪ₖ Λₖ =ₖ Λₖ)) := qoffUnion α qgivenNull
/-- and Λ ∪ α = Λ. -/
theorem qoffJoinR [Reducibility S] : QThm S (imp (.neg (symGiven α)) (Λₖ ∪ₖ α =ₖ Λₖ)) :=
  qeqTransUnder (qput (qsym22_57 Λₖ α)) (qoffJoin α)
/-- Λ ∩ γ = Λ -/
theorem qnullMeetCls [Reducibility S] (γ : Sym V (.cls k)) : QThm S (imp H (Λₖ ∩ₖ γ =ₖ Λₖ)) :=
  qput (QThm.mp ((Arg.isKind _).reflX qgivenNull) (qsym24_34 Λₖ γ))
/-- G(ᗡ'Λ̇) under H, if H implies GΛ, for an extensional G. -/
theorem qcdomNullPut [Reducibility S] {G : Sym V (.cls l) → QF V} (hG : Kind.Ext S (Arg.el (.cls l)) G)
    (h : QThm S (imp H (G Λₖ))) : QThm S (imp H (symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) G)) :=
  qcdomPut (qput qgivenRNull) hG (qextPut hG (qput qnullSides.1) h)
/-- β ∩ ᗡ'Λ̇ = Λ under H, if H implies β ∩ Λ = Λ. -/
theorem qcdomNullMeet [Reducibility S] {β : Sym V (.cls l)} (h : QThm S (imp H (β ∩ₖ Λₖ =ₖ Λₖ))) :
    QThm S (imp H (symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun γ => β ∩ₖ γ =ₖ Λₖ)) :=
  qcdomNullPut ((qmapInterR β).ext (Kind.ext_eqL (Arg.isKind _) _)) h
/-- ᗡ'Λ̇ ∩ ᗡ'Λ̇ = Λ -/
theorem qcdomNulls [Reducibility S] : QThm S (imp H (symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun γ =>
    symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel j l))) fun δ => γ ∩ₖ δ =ₖ Λₖ)) :=
  qcdomNullPut (G := fun γ => symDesc (ᗡₖ ʻₖ (Λ̇ₖ : Sym V (.rel j l))) fun δ => γ ∩ₖ δ =ₖ Λₖ) (Kind.ext_desc
    (F := fun δ γ => γ ∩ₖ δ =ₖ Λₖ) _ fun δ => (qmapInterL (Arg.app _ δ)).ext (Kind.ext_eqL (Arg.isKind _) _))
    (qcdomNullMeet (qnullMeetCls Λₖ))
/-- If no predicative function gives β: ∃!(x ↓ z)_Δ'(β ∪ ι'z), with the relation that x ↓ z is, for x and z that are
    given; for β ∪ ι'z is then ι'z. -/
theorem qoffPair [Reducibility S] (β : Sym V (.cls l)) {x : Sym V k} {z : Sym V l} (hx : QThm S (symGiven x))
    (hz : QThm S (symGiven z)) : QThm S (imp (.neg (symGiven β))
      (symDesc (symFnVia (symPair x z)𝚫ₖ (fun α => β ∪ₖ α) (ιₖ ʻₖ z)) fun μ => ∃!ₖ μ)) :=
  qdescHas (qselsViaIn ⟨fun _ => qgivenUnion _ _, qmapUnionR β⟩ (qput hz)
      (qselsMove (qselsPair (qpairHas (qput hx) (qput hz)))
    (qturnUnder (qoffUnion β (qkfunUnit.1 z)))))
end Needs
section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- ✱80·11 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    it is about P_Δ'κ, and so asserts that some φ! gives P. -/
theorem not_qthm_star80_11_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ κ) fun lam => symDesc (𝐑𝐥ₖ ʻₖ P) fun μ => symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ
          (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ ∩ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _))
/-- ✱80·11 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ it is
    about P_Δ'κ, and so asserts that some φ! gives κ. -/
theorem not_qthm_star80_11_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ κ) fun lam => symDesc (𝐑𝐥ₖ ʻₖ P) fun μ => symDesc (ᗡₖ⃖ₖ ʻₖ κ) fun ν => lam =ₖ
          (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) ∩ₖ μ ∩ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _))
/-- ✱80·12 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    it asserts E!P_Δ'κ, and so that some φ! gives P. -/
theorem not_qthm_star80_12_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (symE (P𝚫ₖ ʻₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qselsExists _ _))
/-- ✱80·12 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ it
    asserts E!P_Δ'κ, and so that some φ! gives κ. -/
theorem not_qthm_star80_12_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (symE (P𝚫ₖ ʻₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qfnGiven _ _))
/-- ✱80·14 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at R =
    Λ̇ and κ = Λ the right member holds, and the left, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star80_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (iff (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R ⪽ₖ P))
          (symDesc (ᗡₖ ʻₖ R) fun γ => γ =ₖ κ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (qandI qnullOne.1 (qsym25_12 _))
      (QThm.mp qnullSides.1 (qiffMpr ((qrelCdom.is qgivenRNull).at
      (Kind.ext_eqL (Arg.isKind _) _))))) (qiffMpr (qthm_withRed (h taggedRel Λ̇ₖ Λₖ)))) (qselsNeedsRel _ _ _))
/-- ✱80·15 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = Λ, if no φ! gives P, then P ⪽ Q holds, and the consequent, which is about P_Δ'κ, asserts that some φ!
    gives P. -/
theorem not_qthm_star80_15_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ⪽ₖ Q) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ ⊂ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λ̇ₖ Λₖ)) (qselsNeedsRel _ _ _) (qoffSub _ _))
/-- ✱80·15 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at P =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about Q_Δ'κ, asserts that some φ! gives Q. -/
theorem not_qthm_star80_15_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ⪽ₖ Q) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ ⊂ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qsym25_12 _) (qthm_withRed (h Λ̇ₖ taggedRel Λₖ)))
      (qdescOut _ fun _ => (qselsNeedsRel _ _ _)))
/-- ✱80·15 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Q = Λ̇
    the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_15_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ⪽ₖ Q) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ ⊂ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qsym25_12 _) (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls))) (qselsNeedsCls _ _ _))
/-- ✱80·16 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at P = R
    = Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about Q_Δ'κ, asserts that some φ! gives Q. -/
theorem not_qthm_star80_16_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (R ⪽ₖ Q)) (symDesc (Q𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ))
          := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI (QThm.mp qgivenRNull (qselsNull (QL.t2_08 _) qnullIs0 qclsNull0))
      (qsym25_12 _)) (qthm_withRed (h Λ̇ₖ taggedRel Λ̇ₖ Λₖ))) (qselsNeedsRel _ _ _))
/-- ✱80·17 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star80_17_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q ⪽ₖ P) (symDesc (Q𝚫ₖ ʻₖ κ) fun lam => symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (𝐑𝐥ₖ ʻₖ Q)
          fun ν => lam =ₖ μ ∩ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qsym25_12 _) (qthm_withRed (h taggedRel Λ̇ₖ Λₖ)))
      (qdescOut _ fun _ => (qselsNeedsRel _ _ _)))
/-- ✱80·17 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at P =
    Λ̇ and κ = Λ, if no φ! gives Q, then Q ⪽ P holds, and the consequent, which is about Q_Δ'κ, asserts that some φ!
    gives Q. -/
theorem not_qthm_star80_17_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q ⪽ₖ P) (symDesc (Q𝚫ₖ ʻₖ κ) fun lam => symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (𝐑𝐥ₖ ʻₖ Q)
          fun ν => lam =ₖ μ ∩ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel Λₖ)) (qselsNeedsRel _ _ _) (qoffSub _ _))
/-- ✱80·17 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Q = Λ̇
    the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_17_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (Q ⪽ₖ P) (symDesc (Q𝚫ₖ ʻₖ κ) fun lam => symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (𝐑𝐥ₖ ʻₖ Q)
          fun ν => lam =ₖ μ ∩ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (qsym25_12 _) (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls))) (qselsNeedsCls _ _ _))
/-- ✱80·21 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ =
    Λ, if no φ! gives P, then no proposition about ᗡ'P holds, so that ∼(κ ⊂ ᗡ'P) does, and the consequent, which is
    about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star80_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (.neg (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => μ =ₖ Λₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _)
      (QThm.mp (qcdomGiven _ _) (QL.t2_16 _ _)))
/-- ✱80·22 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at Q =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star80_22_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ =ₖ Q ↾ₖ κ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qsym24_105 (Λₖ : Sym tagModel.den cl))
      (qeqTransUnder (qlimByNull _) (qturnUnder (qlimByNull _)))) (qthm_withRed (h taggedRel Λ̇ₖ Λₖ)))
        (qselsNeedsRel _ _ _))
/-- ✱80·22 is not a theorem for every Lean function Q of the type of a relation between classes, in any system: at P =
    Λ̇ and κ = Λ the hypothesis holds, and the consequent, which is about Q_Δ'κ, asserts that some φ! gives Q. -/
theorem not_qthm_star80_22_without_given_Q (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ =ₖ Q ↾ₖ κ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (QThm.mp (qsym24_105 (Λₖ : Sym tagModel.den cl))
      (qeqTransUnder (qlimByNull _) (qturnUnder (qlimByNull _)))) (qthm_withRed (h Λ̇ₖ taggedRel Λₖ)))
        (qdescOut _ fun _ => (qselsNeedsRel _ _ _)))
/-- ✱80·22 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Q = Λ̇
    the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_22_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (P ↾ₖ κ =ₖ Q ↾ₖ κ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (Q𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp ((Arg.isKind _).reflX (qgivenLimCdom _ _))
      (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls))) (qselsNeedsCls _ _ _))
/-- ✱80·23 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = Λ
    it is about P_Δ'κ, and so asserts that some φ! gives P. -/
theorem not_qthm_star80_23_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc ((P ↾ₖ κ)𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qselsNeedsRel _ _ _))
/-- ✱80·23 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ it is
    about P_Δ'κ, and so asserts that some φ! gives κ. -/
theorem not_qthm_star80_23_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc ((P ↾ₖ κ)𝚫ₖ ʻₖ κ) fun ν => μ =ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qselsNeedsCls _ _ _))
/-- ✱80·24 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ and Q
    = P ↾ κ, if no φ! gives κ, then κ ⊂ ᗡ'P holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives
    κ. -/
theorem not_qthm_star80_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ) (Q =ₖ P ↾ₖ κ))
          (symDesc (P𝚫ₖ ʻₖ κ) fun μ => symDesc (symFnVia Q𝚫ₖ (fun γ => γ) (ᗡₖ ʻₖ Q)) fun ν => μ =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ↾ₖ taggedCls) taggedCls)) (qselsNeedsCls _ _ _)
      (qcomp (qoffSides _).2 (qput ((Arg.isKind _).reflX (qgivenLimCdom _ _)))))
/-- ✱80·26 is not a theorem for every Lean function P of the type of a relation between classes, in any system: it is
    about P_Δ'Λ, and so asserts that some φ! gives P. -/
theorem not_qthm_star80_26_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (P𝚫ₖ ʻₖ Λₖ) fun μ => symDesc (ιₖ ʻₖ Λ̇ₖ) fun ν => μ =ₖ ν) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qselsNeedsRel _ _ _))
/-- ✱80·28 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = V
    the hypothesis holds, and the consequent, which is about P_Δ'κ, asserts that some φ! gives P. -/
theorem not_qthm_star80_28_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (∃!ₖ κ) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => Λ̇ₖ ∼∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qexUniv (X := (Λₖ : Sym tagModel.den cl)) qgivenNull)
      (qthm_withRed (h taggedRel 𝐕ₖ))) (qselsNeedsRel _ _ _))
/-- ✱80·45 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at y = Λ
    it is about P_Δ'ι'y, and so asserts that some φ! gives P. -/
theorem not_qthm_star80_45_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (y : Sym tagModel.den cl),
      QThm S (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => symDesc (P⃗ₖ ʻₖ y) fun α => μ =ₖ (↓ₖ y) ʻʻₖ α)
          := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel Λₖ)) (qsyl (qselsViaGiven _ _ _ _) (QL.t3_26 _ _)))
/-- ✱80·45 is not a theorem for every Lean function y of the type of a class of classes, in any system: at P = Λ̇ it is
    about P_Δ'ι'y, and so asserts that some φ! gives y. -/
theorem not_qthm_star80_45_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl (.cls cl))) (y : Sym tagModel.den ((.cls cl))),
      QThm S (symDesc (symFnVia P𝚫ₖ (fun α => α) (ιₖ ʻₖ y)) fun μ => symDesc (P⃗ₖ ʻₖ y) fun α => μ =ₖ (↓ₖ y) ʻʻₖ α)
          := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h Λ̇ₖ taggedCls)) (qsyl (qselsViaGiven _ _ _ _)
      (qsyl (QL.t3_27 _ _) (qfnGiven _ _))))
/-- ✱80·52 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is
    about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_52_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ)
          (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ)) (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
            (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ)))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qcomp (qcomp (qcdomNullMeet (qoffMeetCls _ _))
        (qcdomNullMeet (qnullMeetCls _))) (qselsNull (qput (qgivenRUnion _ _)) qnullIs0 (qoffJoin _))))
/-- ✱80·52 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is
    about Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_52_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ)
          (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ)) (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
            (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ)))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)) (qcomp (qcomp (qcdomNullMeet (qnullMeetCls _))
        (qcdomNullMeet (qoffMeetCls _ _))) (qselsNull (qput (qgivenRUnion _ _)) qnullIs0 (qoffJoinR _))))
/-- ✱80·53 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ, and the hypothesis and the left member of the
    equivalence hold; the right, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_53_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
          (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T => QF.and
            (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T))))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qcomp (qcdomNullMeet (qoffMeetCls _ _)) (qcdomNullMeet (qnullMeetCls _)))
        (qselsNull (qput (qgivenRUnion _ _)) qnullIs0 (qoffJoin _))
      (qexGives fun _ => qexGives fun _ => (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))))
/-- ✱80·53 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ, and the hypothesis and the left member of the
    equivalence hold; the right, which is about Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_53_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
          (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (symEx fun R => symEx fun T => QF.and
            (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T))))
              := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qcomp (qcdomNullMeet (qnullMeetCls _)) (qcdomNullMeet (qoffMeetCls _ _)))
        (qselsNull (qput (qgivenRUnion _ _)) qnullIs0 (qoffJoinR _))
      (qexGives fun _ => qexGives fun _ => (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)))))
/-- ✱80·54 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ, and the hypothesis and, with M = Λ̇ ⊍ Λ̇, the right
    member of the equivalence hold; the left, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_54_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (T : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
          (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
            (symEx fun M => QF.and (QF.and (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ))
              (T =ₖ M ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qcomp (qcdomNullMeet (qoffMeetCls _ _)) (qcdomNullMeet (qnullMeetCls _)))
        (qjoinedIn (qselsNull (qput (qgivenRUnion _ _)) (qnullSum Λₖ).1 (qoffJoin _)) (qturnUnder (qnullSum _).2)
      (qturnUnder (qnullSum _).2))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱80·54 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ, and the hypothesis and, with M = Λ̇ ⊍ Λ̇, the right
    member of the equivalence hold; the left, which is about Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_54_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (T : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ ∩ₖ γ =ₖ Λₖ) (symDesc (ᗡₖ ʻₖ P) fun γ => lam ∩ₖ γ =ₖ Λₖ))
          (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ))
            (symEx fun M => QF.and (QF.and (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ))
              (T =ₖ M ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qcomp (qcdomNullMeet (qnullMeetCls _)) (qcdomNullMeet (qoffMeetCls _ _)))
        (qjoinedIn (qselsNull (qput (qgivenRUnion _ _)) (qnullSum Λₖ).1 (qoffJoinR _)) (qturnUnder (qnullSum _).2)
      (qturnUnder (qnullSum _).2))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)))
/-- ✱80·6 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = R = Λ̇ and
    κ = Λ, if no φ! gives λ, then the hypothesis holds, and the consequent, which is about P_Δ'λ, asserts that some φ!
    gives λ. -/
theorem not_qthm_star80_6_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ) (lam ⊂ₖ κ))
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => R ↾ₖ lam ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qcomp (qselsNull (qput qgivenRNull) qnullIs0 qclsNull0) (qnoMembers _ _)))
/-- ✱80·62 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is
    about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_62_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ)
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoin _)))
/-- ✱80·62 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is
    about P_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_62_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ)
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)) (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoinR _)))
/-- ✱80·621 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is
    about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_621_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)
          (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qselsNull (qput qgivenRNull) (qnullLim _) (qoffJoin _)))
/-- ✱80·621 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is
    about P_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_621_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)
          (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)) (qselsNull (qput qgivenRNull) (qnullLim _) (qoffJoinR _)))
/-- ✱80·63 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ and the right member holds; the left, which is about
    P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_63_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))
          (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls Λₖ)))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qselsNull (qput qgivenRNull) (qnullLim _) (qoffJoin _)))
/-- ✱80·63 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ and the right member holds; the left, which is about
    P_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_63_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ))
          (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ↾ₖ (κ ∪ₖ lam) ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λₖ taggedCls)))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)) (qselsNull (qput qgivenRNull) (qnullLim _) (qoffJoinR _)))
/-- ✱80·64 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ, and the hypothesis and the right member of the
    equivalence hold; the left, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_64_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (ᗡₖ ʻₖ M) fun γ => γ =ₖ κ ∪ₖ lam) (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ)
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ)) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qcdomNullPut (Kind.ext_eqL (Arg.isKind _) _) (qturnUnder (qoffJoin _)))
      (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoin _)) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱80·64 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ, and the hypothesis and the right member of the
    equivalence hold; the left, which is about P_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_64_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (ᗡₖ ʻₖ M) fun γ => γ =ₖ κ ∪ₖ lam) (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ↾ₖ κ ∈ₖ μ)
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ↾ₖ lam ∈ₖ μ)) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qcdomNullPut (Kind.ext_eqL (Arg.isKind _) _) (qturnUnder (qoffJoinR _)))
      (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoinR _)) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)))
/-- ✱80·66 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ, and the hypothesis and the left member of the
    equivalence hold; the right, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_66_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
          (symEx fun R => symEx fun T => QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
            (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls Λₖ)) (qoffMeetCls _ _)
      (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoin _))
      (qexGives fun _ => qexGives fun _ => (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))))
/-- ✱80·66 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ, and the hypothesis and the left member of the
    equivalence hold; the right, which is about P_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_66_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)
          (symEx fun R => symEx fun T => QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
            (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (M =ₖ R ⊍ₖ T)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λₖ taggedCls)) (qnullMeetCls _)
      (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoinR _))
      (qexGives fun _ => qexGives fun _ => (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)))))
/-- ✱80·67 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ, and the hypothesis and, with M = Λ̇ ⊍ Λ̇, the right
    member of the equivalence hold; the left, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_67_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M => QF.and
            (QF.and (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedCls Λₖ)) (qoffMeetCls _ _)
      (qjoinedIn (qselsNull (qput qgivenRNull) (qnullSum Λₖ).1 (qoffJoin _)) (qturnUnder (qnullSum _).2)
      (qturnUnder (qnullSum _).2))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱80·67 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ, and the hypothesis and, with M = Λ̇ ⊍ Λ̇, the right
    member of the equivalence hold; the left, which is about P_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_67_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (T : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (κ ∩ₖ lam =ₖ Λₖ) (iff (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => T ∈ₖ μ)) (symEx fun M => QF.and
            (QF.and (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (R =ₖ M ↾ₖ κ)) (T =ₖ M ↾ₖ lam)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedL (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ Λₖ taggedCls)) (qnullMeetCls _)
      (qjoinedIn (qselsNull (qput qgivenRNull) (qnullSum Λₖ).1 (qoffJoinR _)) (qturnUnder (qnullSum _).2)
      (qturnUnder (qnullSum _).2))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)))
/-- ✱80·69 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇ and λ
    = Λ, if no φ! gives κ, then κ ∪ λ = Λ and the left member holds; the right, which is about P_Δ'κ, asserts that some
    φ! gives κ. -/
theorem not_qthm_star80_69_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (iff (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h Λ̇ₖ taggedCls Λₖ)))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qdescHas (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoin _))))
/-- ✱80·69 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Λ̇ and κ
    = Λ, if no φ! gives λ, then κ ∪ λ = Λ and the left member holds; the right, which is about P_Δ'λ, asserts that some
    φ! gives λ. -/
theorem not_qthm_star80_69_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (iff (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => ∃!ₖ μ) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => ∃!ₖ μ)
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => ∃!ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls)))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)) (qdescHas (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoinR _))))
/-- ✱80·7 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and with
    Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is about
    P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_7_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
          (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
            (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ)
              (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qcomp (qcomp (qcomp qcdomNulls (qoffSides _).2) (qput qnullIn.2))
      (qselsNull (qput (qgivenRUnion _ _)) qnullIs0 (qoffJoin _))))
/-- ✱80·7 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and with
    Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is about
    Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_7_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
          (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
            (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)) (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ)
              (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)) (qcomp (qcomp (qcomp qcdomNulls (qput qnullIn.2)) (qoffSides _).2)
      (qselsNull (qput (qgivenRUnion _ _)) qnullIs0 (qoffJoinR _))))
/-- ✱80·71 is not a theorem for every Lean function M of the type of a relation between classes, in any system: at P = Q
    = Λ̇ and κ = λ = Λ, if no φ! gives M, then M ∸ Q = Λ̇ and M ∸ P = Λ̇, and the hypothesis holds; the consequent, M ∈
    (P ⊍ Q)_Δ'(κ ∪ λ), asserts that some φ! gives M. -/
theorem not_qthm_star80_71_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
          (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ)) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ))
            (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel Λₖ Λₖ)) (qdescOut _ fun _ => qmemGiven _ _)
      (qcomp (qcomp qcdomNulls (qselsNull (qput qgivenRNull) (qoffMeetRel _ _) qclsNull0))
        (qselsNull (qput qgivenRNull) (qoffMeetRel _ _) qclsNull0)))
/-- ✱80·72 is not a theorem for every Lean function M of the type of a relation between classes, in any system: at P = Q
    = Λ̇ and κ = λ = Λ, if no φ! gives M, then M ∸ Q = Λ̇ and M ∸ P = Λ̇, and the right member of the equivalence holds;
    the left asserts that some φ! gives M. -/
theorem not_qthm_star80_72_without_given_M (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
          (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
            (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (QF.and
              (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedL (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedRel Λₖ Λₖ))
      (qcomp (qcomp qcdomNulls (qput qnullIn.2)) (qput qnullIn.2))
      (qcomp (qselsNull (qput qgivenRNull) (qoffMeetRel _ _) qclsNull0)
        (qselsNull (qput qgivenRNull) (qoffMeetRel _ _) qclsNull0)) (qdescOut _ fun _ => qmemGiven _ _))
/-- ✱80·72 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ, and the hypothesis and the left member of the
    equivalence hold; the right, which is about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_72_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
          (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
            (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (QF.and
              (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qcomp (qcomp qcdomNulls (qoffSides _).2) (qput qnullIn.2)) (qselsNull (qput (qgivenRUnion _ _)) qnullIs0
        (qoffJoin _))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)))
/-- ✱80·72 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ, and the hypothesis and the left member of the
    equivalence hold; the right, which is about Q_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_72_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (symDesc (ᗡₖ ʻₖ P) fun γ => symDesc (ᗡₖ ʻₖ Q) fun δ => γ ∩ₖ δ =ₖ Λₖ)
          (symDesc (ᗡₖ ʻₖ P) fun γ => κ ⊂ₖ γ)) (symDesc (ᗡₖ ʻₖ Q) fun γ => lam ⊂ₖ γ))
            (iff (symDesc ((P ⊍ₖ Q)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ) (QF.and
              (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖQ ∈ₖ μ) (symDesc (Q𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖP ∈ₖ μ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedR (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qcomp (qcomp qcdomNulls (qput qnullIn.2)) (qoffSides _).2) (qselsNull (qput (qgivenRUnion _ _)) qnullIs0
        (qoffJoinR _))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)))
/-- ✱80·73 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ = λ
    = Λ, Q = P ↾ κ and R = P ↾ λ the hypothesis holds, and the consequent, which is about P_Δ'(κ ∪ λ), asserts that some
    φ! gives P. -/
theorem not_qthm_star80_73_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => symDesc
          ((Q ⊍ₖ R)𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun ν => μ =ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qandI ((Arg.isKind _).reflX (qgivenLimCdom _ _))
      ((Arg.isKind _).reflX (qgivenLimCdom _ _))) (qthm_withRed (h taggedRel (taggedRel ↾ₖ Λₖ) (taggedRel ↾ₖ Λₖ)
        Λₖ Λₖ))) (qselsNeedsRel _ _ _))
/-- ✱80·731 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇, Q =
    P ↾ κ, R = P ↾ λ and λ = Λ, if no φ! gives κ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent asserts
    that one does. -/
theorem not_qthm_star80_731_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (symDesc (ᗡₖ ʻₖ P) fun γ => κ ∪ₖ lam ⊂ₖ γ))
          (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ =ₖ γ) (symDesc (ᗡₖ ʻₖ R) fun γ => lam =ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ↾ₖ taggedCls) (Λ̇ₖ ↾ₖ Λₖ) taggedCls Λₖ))
      (qsyl (QL.t3_26 _ _) (qdescOut _ fun _ => qeqGivenL _ _)) (qcomp (qput
        (qandI ((Arg.isKind _).reflX (qgivenLimCdom _ _))
      ((Arg.isKind _).reflX (qgivenLimCdom _ _)))) (qcdomNullPut (qextSubR _) (qsubOfEq (qoffJoin _)))))
/-- ✱80·731 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = Λ̇, Q =
    P ↾ κ, R = P ↾ λ and κ = Λ, if no φ! gives λ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent asserts
    that one does. -/
theorem not_qthm_star80_731_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (Q : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (Q =ₖ P ↾ₖ κ) (R =ₖ P ↾ₖ lam)) (symDesc (ᗡₖ ʻₖ P) fun γ => κ ∪ₖ lam ⊂ₖ γ))
          (QF.and (symDesc (ᗡₖ ʻₖ Q) fun γ => κ =ₖ γ) (symDesc (ᗡₖ ʻₖ R) fun γ => lam =ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ (Λ̇ₖ ↾ₖ Λₖ) (Λ̇ₖ ↾ₖ taggedCls) Λₖ taggedCls))
      (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qeqGivenL _ _)) (qcomp (qput
        (qandI ((Arg.isKind _).reflX (qgivenLimCdom _ _))
      ((Arg.isKind _).reflX (qgivenLimCdom _ _)))) (qcdomNullPut (qextSubR _) (qsubOfEq (qoffJoinR _)))))
/-- ✱80·75 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at λ = Λ and
    with Λ̇ for the relations, if no φ! gives κ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is
    about P_Δ'κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_75_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
          (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖ(P ↾ₖ lam) ∈ₖ μ)
            (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖ(P ↾ₖ κ) ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ taggedCls Λₖ))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qcomp (qoffMeetCls _ _)
        (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoin _))))
/-- ✱80·75 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at κ = Λ and
    with Λ̇ for the relations, if no φ! gives λ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is
    about P_Δ'λ, asserts that some φ! gives λ. -/
theorem not_qthm_star80_75_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls cl))
        (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
          (QF.and (symDesc (P𝚫ₖ ʻₖ κ) fun μ => M ∩̇ₖ ∸ₖ(P ↾ₖ lam) ∈ₖ μ)
            (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖ(P ↾ₖ κ) ∈ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λₖ taggedCls))
      (qsyl (QL.t3_27 _ _) (qselsNeedsCls _ _ _)) (qcomp (qnullMeetCls _)
        (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoinR _))))
/-- ✱80·761 is not a theorem for every Lean function λ of the type of a class of classes, in any system: at P = M = R =
    Λ̇ and κ = Λ, if no φ! gives λ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is about P_Δ'λ,
    asserts that some φ! gives λ. -/
theorem not_qthm_star80_761_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
          (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) (R ⪽ₖ M)) (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖR ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ Λₖ taggedCls)) (qselsNeedsCls _ _ _)
      (qcomp (qcomp (qcomp (qnullMeetCls _) (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoinR _)))
        (qselsNull (qput qgivenRNull) qnullIs0 qclsNull0))
      (qput (qsym23_42 _))))
/-- ✱80·77 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at P = M
    = Λ̇ and κ = μ = Λ, if no φ! gives R, then R ⪽ M and the hypothesis hold; the consequent, R ∈ P_Δ'κ, asserts that
    some φ! gives R. -/
theorem not_qthm_star80_77_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (μ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν)
          (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν)) (R ⪽ₖ M)) (κ ⊂ₖ μ))
            (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel Λ̇ₖ Λₖ Λₖ)) (qdescOut _ fun _ => qmemGiven _ _)
      (qcomp (qcomp (qcomp (qselsNull (qput qgivenRNull) qnullIs0 qclsNull0)
      (qselsNull (qput qgivenRNull) (qnullMeet _) (qnullMeetCls _))) (qoffSub _ _)) (qput (qsym22_42 _))))
/-- ✱80·77 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = M = R =
    Λ̇ and μ = Λ, if no φ! gives κ, then κ ⊂ μ and the hypothesis hold, and the consequent, which is about P_Δ'κ,
    asserts that some φ! gives κ. -/
theorem not_qthm_star80_77_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (μ : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (symDesc (P𝚫ₖ ʻₖ μ) fun ν => M ∈ₖ ν)
          (symDesc (P𝚫ₖ ʻₖ (μ −ₖ κ)) fun ν => M ∩̇ₖ ∸ₖR ∈ₖ ν)) (R ⪽ₖ M)) (κ ⊂ₖ μ))
            (symDesc (P𝚫ₖ ʻₖ κ) fun ν => R ∈ₖ ν)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedCls Λₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qcomp (qcomp (qselsNull (qput qgivenRNull) qnullIs0 qclsNull0)
      (qselsNull (qput qgivenRNull) (qnullMeet _) (qnullMeetCls _))) (qput (qsym23_42 _))) (qnoMembers _ _)))
/-- ✱80·771 is not a theorem for every Lean function R of the type of a relation between classes, in any system: at P =
    M = Λ̇ and κ = λ = Λ, if no φ! gives R, then R ⪽ M and the hypothesis hold; the consequent, R ∈ P_Δ'κ, asserts that
    some φ! gives R. -/
theorem not_qthm_star80_771_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖR ∈ₖ μ)) (R ⪽ₖ M)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedRel Λ̇ₖ Λₖ Λₖ)) (qdescOut _ fun _ => qmemGiven _ _)
      (qcomp (qcomp (qcomp (qnullMeetCls _) (qselsNull (qput qgivenRNull) qnullIs0 (qput (qsym22_56 qgivenNull))))
      (qselsNull (qput qgivenRNull) (qnullMeet _) qclsNull0)) (qoffSub _ _)))
/-- ✱80·771 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = M = R =
    Λ̇ and λ = Λ, if no φ! gives κ, then κ ∪ λ = Λ and the hypothesis holds, and the consequent, which is about P_Δ'κ,
    asserts that some φ! gives κ. -/
theorem not_qthm_star80_771_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (R : Sym tagModel.den (.rel cl cl)) (M : Sym tagModel.den (.rel cl cl))
        (κ : Sym tagModel.den (.cls cl)) (lam : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (QF.and (QF.and (κ ∩ₖ lam =ₖ Λₖ) (symDesc (P𝚫ₖ ʻₖ (κ ∪ₖ lam)) fun μ => M ∈ₖ μ))
          (symDesc (P𝚫ₖ ʻₖ lam) fun μ => M ∩̇ₖ ∸ₖR ∈ₖ μ)) (R ⪽ₖ M)) (symDesc (P𝚫ₖ ʻₖ κ) fun μ => R ∈ₖ μ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λ̇ₖ Λ̇ₖ taggedCls Λₖ)) (qselsNeedsCls _ _ _)
      (qcomp (qcomp (qcomp (qoffMeetCls _ _) (qselsNull (qput qgivenRNull) qnullIs0 (qoffJoin _)))
      (qselsNull (qput qgivenRNull) (qnullMeet _) qclsNull0)) (qput (qsym23_42 _))))
/-- ✱80·82 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at α = Λ
    and β = V the hypothesis holds, and the consequent, which is about P_Δ'α, asserts that some φ! gives P. -/
theorem not_qthm_star80_82_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (α ≠ₖ β) (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => μ ∩ₖ ν =ₖ Λₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qsym24_1 (k := cl) (tagModel.lam1 fun _ => true))
      (qthm_withRed (h taggedRel Λₖ 𝐕ₖ))) (qselsNeedsRel _ _ _))
/-- ✱80·82 is not a theorem for every Lean function α of the type of a class of classes, in any system: at P = Λ̇ and β
    = Λ, if no φ! gives α, then α ≠ β holds, and the consequent, which is about P_Δ'α, asserts that some φ! gives α. -/
theorem not_qthm_star80_82_without_given_α (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (α ≠ₖ β) (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => μ ∩ₖ ν =ₖ Λₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λₖ)) (qselsNeedsCls _ _ _)
      (QThm.mp (qeqGivenL _ _) (QL.t2_16 _ _)))
/-- ✱80·82 is not a theorem for every Lean function β of the type of a class of classes, in any system: at P = Λ̇ and α
    = Λ, if no φ! gives β, then α ≠ β holds, and the consequent, which is about P_Δ'β, asserts that some φ! gives β. -/
theorem not_qthm_star80_82_without_given_β (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (α ≠ₖ β) (symDesc (P𝚫ₖ ʻₖ α) fun μ => symDesc (P𝚫ₖ ʻₖ β) fun ν => μ ∩ₖ ν =ₖ Λₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls)) (qdescOut _ fun _ => (qselsNeedsCls _ _ _))
      (QThm.mp (qeqGivenR _ _) (QL.t2_16 _ _)))
/-- ✱80·84 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at κ =
    ι'Λ, if no φ! gives P, then P_Δ''κ has no member and the hypothesis holds; the consequent, P_Δ''κ sm κ, gives it
    one, since Λ is a κ, and so asserts that some φ! gives P. -/
theorem not_qthm_star80_84_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (κ : Sym tagModel.den (.cls (.cls cl))),
      QThm S (imp (Λₖ ∼∈ₖ P𝚫ₖ ʻʻₖ κ) (symHolds (P𝚫ₖ ʻʻₖ κ) 𝐬𝐦ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qthm_withRed (h taggedRel (symUnit Λₖ)))
      (qsyl (qmprIff (qexUnit (qput qgivenNull)) (q73_36 _ _)) (qexGives fun _ =>
      qsyl (qiffMp (qsym37_1 _ _ _)) (qexGives fun _ => qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qselsAt _ _ _))
        (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))))) (QThm.mp (qsyl (qiffMp (qsym37_1 _ _ _)) (qexGives fun _ =>
      qsyl (QL.t3_27 _ _) (qsyl (qiffMp (qselsAt _ _ _)) (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))))) (QL.t2_16 _ _)))
/-- ✱80·84 is not a theorem for every Lean function κ of the type of a class of classes, in any system: at P = Λ̇, a
    relation of individuals to individuals, if no φ! gives κ, then P_Δ''κ has no member and the hypothesis holds; the
    consequent, P_Δ''κ sm κ, asserts that some φ! gives κ. -/
theorem not_qthm_star80_84_without_given_κ (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel (.ind .ind) (.ind .ind))) (κ : Sym tagModel.den (.cls cl)),
      QThm S (imp (Λₖ ∼∈ₖ P𝚫ₖ ʻʻₖ κ) (symHolds (P𝚫ₖ ʻʻₖ κ) 𝐬𝐦ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls)) (qholdsRight _ _ _)
      (QThm.mp (qsyl (qiffMp (qsym37_1 _ _ _)) (qexGives fun _ =>
      qsyl (QL.t3_26 _ _) (qmemGivenR _ _))) (QL.t2_16 _ _)))
/-- ✱80·92 is not a theorem for every Lean function P of the type of a relation between classes, in any system: at y = Λ
    and z = V the hypothesis holds, and the consequent, which is about P_Δ'(ι'y ∪ ι'z), asserts that some φ! gives P. -/
theorem not_qthm_star80_92_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (y : Sym tagModel.den cl) (z : Sym tagModel.den cl),
      QThm S (imp (y ≠ₖ z) (symDesc (symFnUnion P𝚫ₖ y z) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun ξ => symEx fun u => symEx fun v =>
          QF.and (QF.and (symHolds u P y) (symHolds v P z)) (symDesc (ιₖ ʻₖ u) fun α => symDesc (ιₖ ʻₖ v)
              fun β => ξ =ₖ α ∪ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (QThm.mp (qsym24_1 (k := .ind .ind) ()) (qthm_withRed (h taggedRel Λₖ 𝐕ₖ)))
      (qsyl (qselsTwoGiven _ _ _ _) (QL.t3_26 _ _)))
/-- ✱80·92 is not a theorem for every Lean function y of the type of a class of classes, in any system: at P = Λ̇ and z
    = Λ, if no φ! gives y, then y ≠ z holds, and the consequent, which is about P_Δ'(ι'y ∪ ι'z), asserts that one does.
    -/
theorem not_qthm_star80_92_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl (.cls cl))) (y : Sym tagModel.den ((.cls cl)))
        (z : Sym tagModel.den ((.cls cl))),
      QThm S (imp (y ≠ₖ z) (symDesc (symFnUnion P𝚫ₖ y z) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun ξ => symEx fun u => symEx fun v =>
          QF.and (QF.and (symHolds u P y) (symHolds v P z)) (symDesc (ιₖ ʻₖ u) fun α => symDesc (ιₖ ʻₖ v)
              fun β => ξ =ₖ α ∪ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls Λₖ))
      (qsyl (qselsTwoGiven _ _ _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
      (QThm.mp (qeqGivenL _ _) (QL.t2_16 _ _)))
/-- ✱80·92 is not a theorem for every Lean function z of the type of a class of classes, in any system: at P = Λ̇ and y
    = Λ, if no φ! gives z, then y ≠ z holds, and the consequent, which is about P_Δ'(ι'y ∪ ι'z), asserts that one does.
    -/
theorem not_qthm_star80_92_without_given_z (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl (.cls cl))) (y : Sym tagModel.den ((.cls cl)))
        (z : Sym tagModel.den ((.cls cl))),
      QThm S (imp (y ≠ₖ z) (symDesc (symFnUnion P𝚫ₖ y z) fun μ => 𝐃ₖ ʻʻₖ μ =ₖ fun ξ => symEx fun u => symEx fun v =>
          QF.and (QF.and (symHolds u P y) (symHolds v P z)) (symDesc (ιₖ ʻₖ u) fun α => symDesc (ιₖ ʻₖ v)
              fun β => ξ =ₖ α ∪ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ Λₖ taggedCls))
      (qsyl (qselsTwoGiven _ _ _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
      (QThm.mp (qeqGivenR _ _) (QL.t2_16 _ _)))
/-- ✱80·94 is not a theorem for every Lean function β of the type of a class of classes, in any system: at P = Λ ↓ Λ and
    z = Λ, if no φ! gives β, then β ∪ ι'z = ι'z and the left member holds, since P is a selection from ι'z; the right,
    which is about P_Δ'β, asserts that some φ! gives β. -/
theorem not_qthm_star80_94_without_given (S : Sys tagModel.den) :
    ¬ ∀ (P : Sym tagModel.den (.rel cl cl)) (β : Sym tagModel.den (.cls cl)) (z : Sym tagModel.den cl),
      QThm S (iff (symDesc (symFnVia P𝚫ₖ (fun α => β ∪ₖ α) (ιₖ ʻₖ z)) fun μ => ∃!ₖ μ)
          (QF.and (symDesc (P𝚫ₖ ʻₖ β) fun μ => ∃!ₖ μ) (symDesc (ᗡₖ ʻₖ P) fun γ => z ∈ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h (symPair Λₖ Λₖ) taggedCls Λₖ)))
      (qsyl (QL.t3_26 _ _) (qselsNeedsCls _ _ _)) (qoffPair _ qgivenNull qgivenNull))
end CounterModels
end PM

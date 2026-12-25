import PM.Star91
import PM.KindOneManyPowers
/-!
  ✱92: powers of one-many and many-one relations (1910 print, pp. 601–606; summary p. 601, numbered items pp. 602–606).
  The print has 41 numbered items, ✱92·1 to ✱92·34, and all are propositions.

  What the number is for: if R ∈ 1 → Cls, a power of R multiplied by the converse of a power of R is contained in a
  power of R or in the converse of one. ✱92·31 and ✱92·311 give R_✱ | R̆_✱ and R̆_✱ | R_✱. ✱96 and ✱97 use the number.

  State of the file: all 41 are stated and proved.

  Types. R, P, Q and T relate things of any one kind.

  Conditions that PM does not print. There is none: each proposition has a hypothesis on R, which implies that some φ!
  gives R, and P, Q and T are given as members of Potid'R or Pot'R.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In Cnv'(T ↾ D'P) and Cnv'{(ᗡ'P) ↿ T} the inner description has the scope of ✱30·02
  (`QF.symFnVia`).

  Brackets. T | Q | Q̆ is (T | Q) | Q̆, and so with every product of three.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared
  with the Gutenberg #78050 transcription. In ✱92·191 the transcription has P | Q ∈ Potid'R for the P, Q ∈ Potid'R of
  the print. No slip of the print was found in a statement. The second edition leaves out the first factor of the
  hypotheses of ✱92·144 to ✱92·147 (p. 575), and they hold without it (`check_star92_144_without_factor` and the three
  like it). In ✱92·13 and ✱92·131 T need not be in Potid'R. In the Dem.s of the print the reference ✱91·171 of ✱92·14
  should be ✱91·373, and the ✱23·42 of ✱92·144 should be ✱22·42; line (4) of ✱92·32 has an ∪ for ⊍ (p. 606).
  Every line of the Dem.s was also read for a line that is false, or that needs a hypothesis that is not printed. None
  was found. That is a reading, and not a proof of the lines. PM proves the propositions for R ∈ 1 → Cls and omits the
  proofs of those for R ∈ Cls → 1, "as these are always exactly analogous" (p. 602): their docstrings say of which
  proposition they are the counterpart.

  The ledger `data/star92_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.

  Names: `q92_1` is ✱92·1, and so on.
-/
namespace PM
open QF
open Arg (Sym)
variable {V : Ty → Type} {S : Sys V} {k : Arg}

/-! ## ✱92·1 to ✱92·133 -/
/-- I ↾ α ∈ 1 → 1 (✱72·17, ✱71·26·271). -/
theorem qlimIdentOne [Reducibility S] {H : QF V} (α : Sym V (.cls k)) :
    QThm S (imp H ((𝐈ₖ : Sym V (.rel k k)) ↾ₖ α ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) := qoneBoth
  (qput (QThm.mp (QThm.mp (QThm.mp q72_17 (qiffMp (q71_103 _))) (QL.t3_26 _ _)) (q71_26 𝐈ₖ α)))
  (qput (QThm.mp (QThm.mp (QThm.mp q72_17 (qiffMp (q71_103 _))) (QL.t3_27 _ _)) (q71_271 𝐈ₖ α)))
/-- ✱92·1 `⊢ : R ∈ 1 → Cls . ⊃ . Potid'R ⊂ 1 → Cls`. PM's Dem. -/
theorem q92_1 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qpotidSub (qmemGiven R _) (qoneL (qlimIdentOne _)) fun τ => qsyl (qcomp (QL.t3_27 _ _) (QL.t3_26 _ _))
    (q71_25 (Arg.app (.rel k k) τ) R)
/-- ✱92·101 `⊢ : R ∈ Cls → 1 . ⊃ . Potid'R ⊂ Cls → 1` [Proof as in ✱92·1] The hint. -/
theorem q92_101 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => lam ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qpotidSub (qmemGiven R _) (qoneR (qlimIdentOne _)) fun τ => qsyl (qcomp (QL.t3_27 _ _) (QL.t3_26 _ _))
    (q71_251 (Arg.app (.rel k k) τ) R)
/-- ✱92·102 `⊢ : R ∈ 1 → 1 . ⊃ . Potid'R ⊂ 1 → 1` [Proof as in ✱92·1] The hint. -/
theorem q92_102 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qpotidSub (qmemGiven R _) (qlimIdentOne _) fun τ => qsyl (qcomp (QL.t3_27 _ _) (QL.t3_26 _ _))
    (q71_252 (Arg.app (.rel k k) τ) R)
/-- ✱92·11 `⊢ : R ∈ 1 → Cls . ⊃ . R_po | R̆ ⪽ R_✱ . R_po | R̆ = R_✱ ↾ D'R`. PM's Dem. -/
theorem q92_11 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and (R₍ₚₒ₎ₖ ❘ₖ R̆ₖ ⪽ₖ R✱ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => R₍ₚₒ₎ₖ ❘ₖ
      R̆ₖ =ₖ R✱ₖ ↾ₖ α))) :=
  have g := qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  have e := qeqTransUnder (S := S) (qput (QThm.mp (QThm.mp (q91_52 R) (QL.t3_26 _ _)) ((qrelProdR R̆ₖ).1.2 _ _)))
    (qprodOneLim (QL.t2_08 (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) R✱ₖ)
  qcomp (qrSubTrans (qsyl e (qeqSubR _ _)) (qput (qsym35_441 _ _)))
    (qdomPut g ((qmapLim R✱ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)) e)
/-- ✱92·111 `⊢ : R ∈ Cls → 1 . ⊃ . R̆ | R_po ⪽ R_✱ . R̆ | R_po = (ᗡ'R) ↿ R_✱` [Proof as in ✱92·11] The hint. -/
theorem q92_111 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (R̆ₖ ❘ₖ R₍ₚₒ₎ₖ ⪽ₖ R✱ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => R̆ₖ ❘ₖ
      R₍ₚₒ₎ₖ =ₖ β ↿ₖ R✱ₖ))) :=
  have g := qmemGiven (S := S) R (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  have a := qeqTransUnder (H := R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (S := S) (qput (QThm.mp (q91_52 R) (QL.t3_26 _ _)))
    (qput (QThm.mp (q91_52 R) (QL.t3_27 _ _)))
  have e := qeqTransUnder (qsyl a ((qrelProdL R̆ₖ).1.2 _ _)) (qeqTransUnder (qturnUnder
    (qput (qsym34_21 R̆ₖ R R✱ₖ))) (qprodManyLim (QL.t2_08 _) R✱ₖ))
  qcomp (qrSubTrans (qsyl e (qeqSubR _ _)) (qput (qsym35_44 _ _)))
    (qcdomPut g ((Double.symLimDom.right R✱ₖ).1.ext (Kind.ext_eqR (Arg.isKind _) _)) e)
/-- R | R_po = R_po | R for every R. -/
theorem qrpoComm [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (R ❘ₖ R₍ₚₒ₎ₖ =ₖ R₍ₚₒ₎ₖ ❘ₖ R) :=
  have e := QThm.mp (q91_52 (S := S) R) (QL.t3_26 _ _)
  have f := qsymEqTrans e (QThm.mp (q91_52 R) (QL.t3_27 _ _))
  qsymEqTrans (QThm.mp e ((qrelProdL R).1.2 _ _)) (qsymEqSymm
    (qsymEqTrans (QThm.mp f ((qrelProdR R).1.2 _ _)) (qsym34_21 R R✱ₖ R)))
/-- ✱92·112 `⊢ : R ∈ 1 → Cls . ⊃ . R | R_po | R̆ = R_po ↾ D'R` [✱92·11 . ✱91·52] R | R_po is R_po | R by ✱91·52, and R
    | R̆ is I ↾ D'R, as in ✱92·11, which is not needed itself. -/
theorem q92_112 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => R ❘ₖ R₍ₚₒ₎ₖ ❘ₖ R̆ₖ =ₖ R₍ₚₒ₎ₖ ↾ₖ α)) :=
  qdomPut (qmemGiven R _) ((qmapLim R₍ₚₒ₎ₖ).ext (Kind.ext_eqR (Arg.isKind _) _))
    (qeqTransUnder (qput (QThm.mp (qrpoComm R) ((qrelProdR R̆ₖ).1.2 _ _))) (qprodOneLim (QL.t2_08 _) _))
/-- ✱92·113 `⊢ : R ∈ Cls → 1 . ⊃ . R̆ | R_po | R = (ᗡ'R) ↿ R_po` [✱92·111 . ✱91·52] R_po | R is R | R_po by ✱91·52,
    and R̆ | R is I ↾ ᗡ'R, as in ✱92·111, which is not needed itself. -/
theorem q92_113 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => R̆ₖ ❘ₖ R₍ₚₒ₎ₖ ❘ₖ R =ₖ β ↿ₖ R₍ₚₒ₎ₖ)) :=
  qcdomPut (qmemGiven R _) ((Double.symLimDom.right R₍ₚₒ₎ₖ).1.ext (Kind.ext_eqR (Arg.isKind _) _))
    (qeqTransUnder (qput (qsym34_21 R̆ₖ R₍ₚₒ₎ₖ R)) (qeqTransUnder
      (qsyl (qturnUnder (qput (qrpoComm R))) ((qrelProdL R̆ₖ).1.2 _ _))
      (qeqTransUnder (qturnUnder (qput (qsym34_21 R̆ₖ R R₍ₚₒ₎ₖ))) (qprodManyLim (QL.t2_08 _) _))))
/-- ✱92·12 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . ⊃ . R_po | R̆ = R_✱` [✱92·11 . ✱35·66] The hint. -/
theorem q92_12 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α))
      (R₍ₚₒ₎ₖ ❘ₖ R̆ₖ =ₖ R✱ₖ)) :=
  have g := qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  have e := qmpIff (qsyl (q92_11 R) (QL.t3_27 _ _))
    (qrelDom.atUnder g ((qmapLim R✱ₖ).ext (Kind.ext_eqR (Arg.isKind _) _)))
  qeqTransUnder (qweak e) (qlimAll (qput (qgivenAncestral R))
    (qsubTrans (qput (q10_11 fun _ => qcdomOut (QL.t2_08 _) fun _ => qancRight (QL.t3_27 _ _)))
      (qsubOfEq (qfieldDomEq (QL.t3_27 _ _)))))
/-- ✱92·121 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . ⊃ . R̆ | R_po = R_✱` [✱92·111 . ✱35·63] The hint. -/
theorem q92_121 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β))
      (R̆ₖ ❘ₖ R₍ₚₒ₎ₖ =ₖ R✱ₖ)) :=
  have g := qmemGiven (S := S) R (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  have e := qmpIff (qsyl (q92_111 R) (QL.t3_27 _ _))
    (qrelCdom.atUnder g ((Double.symLimDom.right R✱ₖ).1.ext (Kind.ext_eqR (Arg.isKind _) _)))
  qeqTransUnder (qweak e) (qlimAllDom (qput (qgivenAncestral R))
    (qsubTrans (qput (q10_11 fun _ => qiffMp (qancDom R _)))
      (qsubOfEq (qfieldCdomEq (QL.t3_27 _ _)))))
/-- ✱92·13 without its factor T ∈ Potid'R. T is any relation with things of that kind for its relata. -/
theorem check_star92_13_without_factor [Reducibility S] {j : Arg} (R Q : Sym V (.rel k k)) (T : Sym V (.rel j k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symDesc (𝐃ₖ ʻₖ Q) fun α => T ❘ₖ Q ❘ₖ Q̆ₖ =ₖ T ↾ₖ α)) :=
  have q := QL.t3_27 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => Q ∈ₖ lam)
  have g := qsyl q (qpotidGiven R _)
  have s := qmpIff (qsyl (QL.t3_26 _ _) (q92_1 R)) (qpotidUnder g (qextSubL _))
  have one := qsubTake s (qmpIff q (qpotidUnder g (qextMemCls Q)))
  qdomPut (qsyl (qpotidOut q) (qholdsLeft _ _ _)) ((qmapLim T).ext (Kind.ext_eqR (Arg.isKind _) _)) (qprodOneLim one T)
/-- ✱92·13 `⊢ : R ∈ 1 → Cls . Q, T ∈ Potid'R . ⊃ . T | Q | Q̆ = T ↾ D'Q`. PM's Dem. The factor T ∈ Potid'R is not
    needed (`check_star92_13_without_factor`). -/
theorem q92_13 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ Q) fun α => T ❘ₖ Q ❘ₖ Q̆ₖ =ₖ T ↾ₖ α)) :=
  qsyl (QL.t3_26 _ _) (check_star92_13_without_factor R Q T)
/-- ✱92·131 without its factor T ∈ Potid'R. T is any relation with things of that kind for its referents. -/
theorem check_star92_131_without_factor [Reducibility S] {j : Arg} (R Q : Sym V (.rel k k)) (T : Sym V (.rel k j)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symDesc (ᗡₖ ʻₖ Q) fun β => Q̆ₖ ❘ₖ Q ❘ₖ T =ₖ β ↿ₖ T)) :=
  have q := QL.t3_27 (S := S) (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => Q ∈ₖ lam)
  have g := qsyl q (qpotidGiven R _)
  have s := qmpIff (qsyl (QL.t3_26 _ _) (q92_101 R)) (qpotidUnder g (qextSubL _))
  have one := qsubTake s (qmpIff q (qpotidUnder g (qextMemCls Q)))
  qcdomPut (qsyl (qpotidOut q) (qholdsLeft _ _ _)) ((Double.symLimDom.right T).1.ext (Kind.ext_eqR (Arg.isKind _) _))
    (qprodManyLim one T)
/-- ✱92·131 `⊢ : R ∈ Cls → 1 . Q, T ∈ Potid'R . ⊃ . Q̆ | Q | T = (ᗡ'Q) ↿ T`. The counterpart of ✱92·13. The factor T ∈
    Potid'R is not needed (`check_star92_131_without_factor`). -/
theorem q92_131 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => T ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q) fun β => Q̆ₖ ❘ₖ Q ❘ₖ T =ₖ β ↿ₖ T)) :=
  qsyl (QL.t3_26 _ _) (check_star92_131_without_factor R Q T)
/-- ✱92·132 `⊢ : R ∈ 1 → Cls . Q, T ∈ Potid'R . ⊃ . Q | T | Q̆ ⪽ T` [✱92·13 . ✱91·34] The hint. -/
theorem q92_132 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => T ∈ₖ lam)) (Q ❘ₖ T ❘ₖ Q̆ₖ ⪽ₖ T)) :=
  have q := qsyl (QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => Q ∈ₖ lam))
    (symPotid R fun lam => T ∈ₖ lam)) (QL.t3_27 _ _)
  have c := qsyl (qcomp q (QL.t3_27 _ _)) (q91_34 R Q T)
  have e := qmpIff (q92_13 R Q T) (qrelDom.atUnder (qsyl (qpotidOut q) (qholdsLeft _ _ _))
    ((qmapLim T).ext (Kind.ext_eqR (Arg.isKind _) _)))
  have f := qsyl c ((qrelProdR Q̆ₖ).1.2 _ _)
  qrSubTrans (qsyl (qeqTransUnder f e) (qeqSubR _ _)) (qput (qsym35_441 _ _))
/-- ✱92·133 `⊢ : R ∈ Cls → 1 . Q, T ∈ Potid'R . ⊃ . Q̆ | T | Q ⪽ T`. The counterpart of ✱92·132. -/
theorem q92_133 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => T ∈ₖ lam)) (Q̆ₖ ❘ₖ T ❘ₖ Q ⪽ₖ T)) :=
  have q := qsyl (QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => Q ∈ₖ lam))
    (symPotid R fun lam => T ∈ₖ lam)) (QL.t3_27 _ _)
  have c := qsyl (qcomp (QL.t3_27 _ _) q) (q91_34 R T Q)
  have e := qmpIff (q92_131 R Q T) (qrelCdom.atUnder (qsyl (qpotidOut q) (qholdsLeft _ _ _))
    ((Double.symLimDom.right T).1.ext (Kind.ext_eqR (Arg.isKind _) _)))
  have f := qeqTransUnder (qput (qsym34_21 Q̆ₖ T Q)) (qeqTransUnder (qsyl c ((qrelProdL Q̆ₖ).1.2 _ _))
    (qturnUnder (qput (qsym34_21 Q̆ₖ Q T))))
  qrSubTrans (qsyl (qeqTransUnder f e) (qeqSubR _ _)) (qput (qsym35_44 _ _))

/-! ## ✱92·14 to ✱92·153 -/
/-- ✱92·14 `⊢ : ᗡ'R ⊂ D'R . Q ∈ Pot'R . ⊃ . D'Q = D'R`. ᗡ'R ⊂ D'R is, for a serial relation, "the condition that the
    series may have no last term" (p. 601). PM's Dem., with ᗡ'S ⊂ ᗡ'R beside D'S = D'R in the induction. PM cites
    ✱91·171 (p. 603), whose step has no S ∈ Pot'R; line (1) of the Dem. uses it, and ✱91·373 has it. -/
theorem q92_14 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α)
      (symPot R fun lam => Q ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ β)) :=
  let φ := fun T : Sym V (.rel k k) => QF.and (symDomCls T =ₖ symDomCls R) (symCdomCls T ⊂ₖ symCdomCls R)
  have q := QL.t3_27 (S := S) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α)
    (symPot R fun lam => Q ∈ₖ lam)
  have g := qsyl q (qpotGiven R _)
  have c := qmpIff (QL.t3_26 _ _) (qrelCdom.at2Under qrelDom g g (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _)
    fun _ => qextSubR _)
  have r := qtsInd (φ := φ) (Kind.ext_and (qkfunDom.ext (Kind.ext_eqL (Arg.isKind _) _)) (qkfunCdom.ext (qextSubL _)))
    (qpotOut q) (fun τ => qcomp (qeqTransUnder (qdomOverAny (Arg.app (.rel k k) τ) R
      (qsubTrans (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)) (qweak c))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qput (qprodCdomIn _ _))) (qcomp (qeqSelf (qput (qkfunDom.1 R))) (qput (qsym22_42 _)))
  qmprIff (qsyl r (QL.t3_26 _ _)) (qrelDom.at2Under qrelDom (qsyl (qpotOut q) (qholdsLeft _ _ _)) g
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱92·141 `⊢ : D'R ⊂ ᗡ'R . Q ∈ Pot'R . ⊃ . ᗡ'Q = ᗡ'R`. PM prints no proof. The lines of ✱92·14, for the
    converse domains. -/
theorem q92_141 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β)
      (symPot R fun lam => Q ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α =ₖ β)) :=
  have q := QL.t3_27 (S := S) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β)
    (symPot R fun lam => Q ∈ₖ lam)
  have g := qsyl q (qpotGiven R _)
  have c := qmpIff (QL.t3_26 _ _) (qrelDom.at2Under qrelCdom g g (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _)
    fun _ => qextSubR _)
  have e := qtsInd (φ := fun T => symCdomCls T =ₖ symCdomCls R) (qkfunCdom.ext (Kind.ext_eqL (Arg.isKind _) _))
    (qpotOut q) (fun τ => qcdomOver (Arg.app (.rel k k) τ) R (qsubTrans (qweak c)
      (qsubOfEq (qturnUnder (QL.t3_27 _ _))))) (qeqSelf (qput (qkfunCdom.1 R)))
  qmprIff e (qrelCdom.at2Under qrelCdom (qsyl (qpotOut q) (qholdsLeft _ _ _)) g
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱92·142 `⊢ : ᗡ'R ⊂ D'R . Q ∈ Potid'R . ⊃ . D'Q = D'R`. By induction on Q from I ↾ C'R, as ✱92·14. PM takes the
    case Q = I ↾ C'R apart by ✱91·23. -/
theorem q92_142 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α)
      (symPotid R fun lam => Q ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ β)) :=
  have q := QL.t3_27 (S := S) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α)
    (symPotid R fun lam => Q ∈ₖ lam)
  have g := qsyl q (qpotidGiven R _)
  have f := qfieldDomEq (R := R) (S := S) (QL.t3_26 _ (symPotid R fun lam => Q ∈ₖ lam))
  have c := qsubTrans (qput (QThm.mp (qsym33_161 R) (QL.t3_27 _ _))) (qsubOfEq f)
  have a := qeqTransUnder (qput (qsymEqI (qkfunDom.1 _) (qkfunField.1 R) (qidentSides (symFldCls R)).1)) f
  have b := qsubTrans (qput (q10_11 fun θ => qiffMp ((qidentSides (symFldCls R)).2 θ))) (qsubOfEq f)
  let φ := fun T : Sym V (.rel k k) => QF.and (symDomCls T =ₖ symDomCls R) (symCdomCls T ⊂ₖ symDomCls R)
  have e := qtsInd (φ := φ) (Kind.ext_and (qkfunDom.ext (Kind.ext_eqL (Arg.isKind _) _)) (qkfunCdom.ext (qextSubL _)))
    (qpotidOut q) (fun τ => qcomp (qeqTransUnder (qdomOverAny (Arg.app (.rel k k) τ) R
      (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        (qsubTrans (qput (qprodCdomIn _ _)) (qweak c))) (qcomp a b)
  qmprIff (qsyl e (QL.t3_26 _ _)) (qrelDom.at2Under qrelDom (qsyl (qpotidOut q) (qholdsLeft _ _ _)) g
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱92·143 `⊢ : D'R ⊂ ᗡ'R . Q ∈ Potid'R . ⊃ . ᗡ'Q = ᗡ'R`. PM prints no proof. The lines of ✱92·142, for the
    converse domains. -/
theorem q92_143 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β)
      (symPotid R fun lam => Q ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α =ₖ β)) :=
  have q := QL.t3_27 (S := S) (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ R) fun α => β ⊂ₖ α)
    (symPotid R fun lam => Q ∈ₖ lam)
  have g := qsyl q (qpotidGiven R _)
  have f := qfieldCdomEq (R := R) (S := S) (QL.t3_26 _ (symPotid R fun lam => Q ∈ₖ lam))
  have c := qsubTrans (qput (QThm.mp (qsym33_161 R) (QL.t3_26 _ _))) (qsubOfEq f)
  have a := qeqTransUnder (qput (qsymEqI (qkfunCdom.1 _) (qkfunField.1 R) (qidentSides (symFldCls R)).2)) f
  have e := qtsInd (φ := fun T => symCdomCls T =ₖ symCdomCls R) (qkfunCdom.ext (Kind.ext_eqL (Arg.isKind _) _))
    (qpotidOut q) (fun τ => qcdomOver (Arg.app (.rel k k) τ) R
      (qsubTrans (qweak c) (qsubOfEq (qturnUnder (QL.t3_27 _ _))))) a
  qmprIff e (qrelCdom.at2Under qrelCdom (qsyl (qpotidOut q) (qholdsLeft _ _ _)) g
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
/-- ✱92·144 without its factor R ∈ 1 → Cls, as the second edition has it (p. 575). -/
theorem check_star92_144_without_factor [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α) (symPotid R fun lam => Q ∈ₖ lam)) (QF.and (symDesc (ᗡₖ ʻₖ Q) fun β => symDesc
      (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α) (symDesc (ᗡₖ ʻₖ Q) fun β => symDesc (𝐃ₖ ʻₖ Q) fun α => β ⊂ₖ α))) :=
  let A := symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α
  have a := QL.t3_26 (S := S) A (symPotid R fun lam => Q ∈ₖ lam)
  have q := QL.t3_27 (S := S) A (symPotid R fun lam => Q ∈ₖ lam)
  have r := qsyl q (qpotidGiven R _)
  have g := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  have h := a
  have f := qmpIff (qsyl q (q91_27 R Q)) (qrelField.at2Under qrelField g r
    (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _) fun _ => qextSubR _)
  have s := qsubTrans (qput (QThm.mp (qsym33_161 Q) (QL.t3_27 _ _))) (qsubTrans f (qsubOfEq (qfieldDomEq h)))
  have e := qmpIff (qsyl (qcomp h q) (q92_142 R Q)) (qrelDom.at2Under qrelDom g r
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  qcomp (qmprIff s (qrelCdom.at2Under qrelDom g r (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _) fun _ => qextSubR _))
    (qmprIff (qsubTrans s (qsubOfEq (qturnUnder e))) (qrelCdom.at2Under qrelDom g g
      (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _) fun _ => qextSubR _))
/-- ✱92·144 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . Q ∈ Potid'R . ⊃ . ᗡ'Q ⊂ D'R . ᗡ'Q ⊂ D'Q`. The second edition has it without
    the first factor (p. 575). It holds without that factor (`check_star92_144_without_factor`). By ✱91·27, C'R being
    D'R, and ✱92·142. PM takes the case Q = I ↾ C'R apart by ✱91·23; the reference ✱23·42 for line (4) (p. 603) should
    be ✱22·42. -/
theorem q92_144 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => Q ∈ₖ lam)) (QF.and (symDesc (ᗡₖ ʻₖ Q) fun β => symDesc
      (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α) (symDesc (ᗡₖ ʻₖ Q) fun β => symDesc (𝐃ₖ ʻₖ Q) fun α => β ⊂ₖ α))) :=
  qsyl (qandMono (QL.t3_27 _ _) (QL.t2_08 _)) (check_star92_144_without_factor R Q)
/-- ✱92·145 without its factor R ∈ Cls → 1, as the second edition has it (p. 575). -/
theorem check_star92_145_without_factor [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β) (symPotid R fun lam => Q ∈ₖ lam)) (QF.and (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc
      (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ Q) fun β => α ⊂ₖ β))) :=
  let A := symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ R) fun α => β ⊂ₖ α
  have a := QL.t3_26 (S := S) A (symPotid R fun lam => Q ∈ₖ lam)
  have q := QL.t3_27 (S := S) A (symPotid R fun lam => Q ∈ₖ lam)
  have r := qsyl q (qpotidGiven R _)
  have g := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  have h := a
  have f := qmpIff (qsyl q (q91_27 R Q)) (qrelField.at2Under qrelField g r
    (G := fun α β => α ⊂ₖ β) (fun _ => qextSubL _) fun _ => qextSubR _)
  have s := qsubTrans (qput (QThm.mp (qsym33_161 Q) (QL.t3_26 _ _))) (qsubTrans f (qsubOfEq (qfieldCdomEq h)))
  have e := qmpIff (qsyl (qcomp h q) (q92_143 R Q)) (qrelCdom.at2Under qrelCdom g r
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  qcomp (qmprIff s (qrelDom.at2Under qrelCdom g r (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _) fun _ => qextSubR _))
    (qmprIff (qsubTrans s (qsubOfEq (qturnUnder e))) (qrelDom.at2Under qrelCdom g g
      (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _) fun _ => qextSubR _))
/-- ✱92·145 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . Q ∈ Potid'R . ⊃ . D'Q ⊂ ᗡ'R . D'Q ⊂ ᗡ'Q`. The second edition has it without
    the first factor (p. 575). It holds without that factor (`check_star92_145_without_factor`). The counterpart of
    ✱92·144. -/
theorem q92_145 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => Q ∈ₖ lam)) (QF.and (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc
      (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ Q) fun β => α ⊂ₖ β))) :=
  qsyl (qandMono (QL.t3_27 _ _) (QL.t2_08 _)) (check_star92_145_without_factor R Q)
/-- ✱92·146 without its factor R ∈ 1 → Cls, as the second edition has it (p. 575). -/
theorem check_star92_146_without_factor [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ Q)
      fun α => T ↾ₖ α =ₖ T)) :=
  let A := symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α
  let H := QF.and (QF.and A (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)
  have a : QThm S (imp H A) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have t : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)) := QL.t3_27 _ _
  have r := qsyl q (qpotidGiven R _)
  have g := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  have u := qsyl (qpotidOut t) (qholdsLeft _ _ _)
  have e := qmpIff (qsyl (qcomp a q) (q92_142 R Q)) (qrelDom.at2Under qrelDom g r
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  have s := qmpIff (qsyl (qsyl (qcomp a t) (check_star92_144_without_factor R T)) (QL.t3_26 _ _))
    (qrelCdom.at2Under qrelDom u r (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _) fun _ => qextSubR _)
  qdomPut g ((qmapLim T).ext (Kind.ext_eqL (Arg.isKind _) _))
    (qlimAll u (qsubTrans s (qsubOfEq (qturnUnder e))))
/-- ✱92·146 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . Q, T ∈ Potid'R . ⊃ . T ↾ D'Q = T`. The second edition has it without the
    first factor (p. 575). It holds without that factor (`check_star92_146_without_factor`). PM's Dem. -/
theorem q92_146 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ Q)
      fun α => T ↾ₖ α =ₖ T)) :=
  qsyl (qandMono (qandMono (QL.t3_27 _ _) (QL.t2_08 _)) (QL.t2_08 _)) (check_star92_146_without_factor R Q T)
/-- ✱92·147 without its factor R ∈ Cls → 1, as the second edition has it (p. 575). -/
theorem check_star92_147_without_factor [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q)
      fun β => β ↿ₖ T =ₖ T)) :=
  let A := symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ R) fun α => β ⊂ₖ α
  let H := QF.and (QF.and A (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)
  have a : QThm S (imp H A) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have t : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)) := QL.t3_27 _ _
  have r := qsyl q (qpotidGiven R _)
  have g := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  have u := qsyl (qpotidOut t) (qholdsLeft _ _ _)
  have e := qmpIff (qsyl (qcomp a q) (q92_143 R Q)) (qrelCdom.at2Under qrelCdom g r
    (G := fun α β => α =ₖ β) (fun _ => Kind.ext_eqL (Arg.isKind _) _) fun _ => Kind.ext_eqR (Arg.isKind _) _)
  have s := qmpIff (qsyl (qsyl (qcomp a t) (check_star92_145_without_factor R T)) (QL.t3_26 _ _))
    (qrelDom.at2Under qrelCdom u r (G := fun β α => β ⊂ₖ α) (fun _ => qextSubL _) fun _ => qextSubR _)
  qcdomPut g ((Double.symLimDom.right T).1.ext (Kind.ext_eqL (Arg.isKind _) _))
    (qlimAllDom u (qsubTrans s (qsubOfEq (qturnUnder e))))
/-- ✱92·147 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . Q, T ∈ Potid'R . ⊃ . (ᗡ'Q) ↿ T = T`. The second edition has it without the
    first factor (p. 575). It holds without that factor (`check_star92_147_without_factor`). The counterpart of
    ✱92·146. -/
theorem q92_147 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q)
      fun β => β ↿ₖ T =ₖ T)) :=
  qsyl (qandMono (qandMono (QL.t3_27 _ _) (QL.t2_08 _)) (QL.t2_08 _)) (check_star92_147_without_factor R Q T)
/-- ✱92·15 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . Q, T ∈ Potid'R . ⊃ . T | Q | Q̆ = T` [✱92·13·146] The hint. -/
theorem q92_15 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam))
      (T ❘ₖ Q ❘ₖ Q̆ₖ =ₖ T)) :=
  let A := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α)
  let H := QF.and (QF.and A (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)
  have a : QThm S (imp H A) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have t : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)) := QL.t3_27 _ _
  have g := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  have e := qmpIff (qsyl (qcomp (qcomp (qsyl a (QL.t3_26 _ _)) q) t) (q92_13 R Q T))
    (qrelDom.atUnder g ((qmapLim T).ext (Kind.ext_eqR (Arg.isKind _) _)))
  qeqTransUnder e (qmpIff (q92_146 R Q T)
    (qrelDom.atUnder g ((qmapLim T).ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- ✱92·151 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . Q, T ∈ Potid'R . ⊃ . Q̆ | Q | T = T`. The counterpart of ✱92·15. -/
theorem q92_151 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam))
      (Q̆ₖ ❘ₖ Q ❘ₖ T =ₖ T)) :=
  let A := QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ R) fun α => β ⊂ₖ α)
  let H := QF.and (QF.and A (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)
  have a : QThm S (imp H A) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have t : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)) := QL.t3_27 _ _
  have g := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  have e := qmpIff (qsyl (qcomp (qcomp (qsyl a (QL.t3_26 _ _)) q) t) (q92_131 R Q T))
    (qrelCdom.atUnder g ((Double.symLimDom.right T).1.ext (Kind.ext_eqR (Arg.isKind _) _)))
  qeqTransUnder e (qmpIff (q92_147 R Q T)
    (qrelCdom.atUnder g ((Double.symLimDom.right T).1.ext (Kind.ext_eqL (Arg.isKind _) _))))
/-- ✱92·152 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . Q, T ∈ Potid'R . ⊃ . Q | T | Q̆ = T` [✱92·15 . ✱91·34] The hint. -/
theorem q92_152 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam))
      (Q ❘ₖ T ❘ₖ Q̆ₖ =ₖ T)) :=
  let A := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α)
  let H := QF.and (QF.and A (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have t : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)) := QL.t3_27 _ _
  have c := qsyl (qcomp q t) (q91_34 R Q T)
  have f := qsyl c ((qrelProdR Q̆ₖ).1.2 _ _)
  qeqTransUnder f (q92_15 R Q T)
/-- ✱92·153 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . Q, T ∈ Potid'R . ⊃ . Q̆ | T | Q = T`. The counterpart of ✱92·152. -/
theorem q92_153 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam))
      (Q̆ₖ ❘ₖ T ❘ₖ Q =ₖ T)) :=
  let A := QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ R) fun α => β ⊂ₖ α)
  let H := QF.and (QF.and A (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have t : QThm S (imp H (symPotid R fun lam => T ∈ₖ lam)) := QL.t3_27 _ _
  have c := qsyl (qcomp t q) (q91_34 R T Q)
  have f := qeqTransUnder (qput (qsym34_21 Q̆ₖ T Q)) (qeqTransUnder (qsyl c ((qrelProdL Q̆ₖ).1.2 _ _))
    (qturnUnder (qput (qsym34_21 Q̆ₖ Q T))))
  qeqTransUnder f (q92_151 R Q T)

/-! ## ✱92·16 to ✱92·191 -/
/-- ✱92·16 `⊢ :. R ∈ 1 → Cls . P, Q ∈ Potid'R . ⊃ : (∃T) : T ∈ Potid'R : P | Q̆ = T ↾ D'Q . ∨ . P | Q̆ = Cnv'(T ↾
    D'P)`. PM's Dem. -/
theorem q92_16 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam)
      (.or (symDesc (𝐃ₖ ʻₖ Q) fun α => P ❘ₖ Q̆ₖ =ₖ T ↾ₖ α) (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun α => T ↾ₖ α)
      (𝐃ₖ ʻₖ P)) fun U => P ❘ₖ Q̆ₖ =ₖ U)))) :=
  let H := QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam)
  have r : QThm S (imp H (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have p : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := QL.t3_27 _ _
  qimpMpH (qsyl (qcomp p q) (q91_46 R P Q)) (qsyl (q10_11_21 fun τ => qded (
    let T := Arg.app (V := V) (.rel k k) τ
    let K := QF.and H (QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ T ❘ₖ P) (P =ₖ T ❘ₖ Q)))
    have t : QThm S (imp K (symPotid R fun lam => T ∈ₖ lam)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    qcomp t (qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qsyl (qmprIff
        (have g := qweak (A := Q =ₖ T ❘ₖ P) (qweak (A := QF.and (symPotid R fun lam => T ∈ₖ lam)
            (.or (Q =ₖ T ❘ₖ P) (P =ₖ T ❘ₖ Q))) (qsyl (qpotidOut p) (qholdsLeft _ _ _)))
         have e := qmpIff (qsyl (qcomp (qweak (qweak (qcomp r p))) (qweak t)) (q92_13 R P T))
           (qrelDom.atUnder g ((qmapLim T).ext (Kind.ext_eqR (Arg.isKind _) _)))
         qeqTransUnder (qput (qprodTurn P Q)) (qsyl (qeqTransUnder (qsyl (QL.t3_27 _ _)
           ((qrelProdR P̆ₖ).1.2 _ _)) e) (qkfunConv.2 _ _)))
        (qviaPut qrelCnv (qkfunLimCdom T) (qdomPut (qweak (qweak (qsyl (qpotidOut p) (qholdsLeft _ _ _))))
          (Kind.ext_eqL (Arg.isKind _) _) (qeqSelf (qput (qkfunDom.1 _)))) (Kind.ext_eqR (Arg.isKind _) _)))
        (qorIn _ _))
      (qsyl (qmprIff
        (have g := qweak (A := P =ₖ T ❘ₖ Q) (qweak (A := QF.and (symPotid R fun lam => T ∈ₖ lam)
            (.or (Q =ₖ T ❘ₖ P) (P =ₖ T ❘ₖ Q))) (qsyl (qpotidOut q) (qholdsLeft _ _ _)))
         have e := qmpIff (qsyl (qcomp (qweak (qweak (qcomp r q))) (qweak t)) (q92_13 R Q T))
           (qrelDom.atUnder g ((qmapLim T).ext (Kind.ext_eqR (Arg.isKind _) _)))
         qeqTransUnder (qsyl (QL.t3_27 _ _) ((qrelProdR Q̆ₖ).1.2 _ _)) e)
        (qrelDom.atUnder (qweak (qweak (qsyl (qpotidOut q) (qholdsLeft _ _ _))))
          ((qmapLim T).ext (Kind.ext_eqR (Arg.isKind _) _)))) (QL.t2_2 _ _))))) (q10_28 _ _))
/-- ✱92·161 `⊢ :. R ∈ Cls → 1 . P, Q ∈ Potid'R . ⊃ : (∃T) : T ∈ Potid'R : Q̆ | P = (ᗡ'Q) ↿ T . ∨ . Q̆ | P = Cnv'{(ᗡ'P)
    ↿ T}`. The counterpart of ✱92·16, by ✱91·45 for ✱91·46. -/
theorem q92_161 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam)
      (.or (symDesc (ᗡₖ ʻₖ Q) fun β => Q̆ₖ ❘ₖ P =ₖ β ↿ₖ T) (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun β => β ↿ₖ T)
      (ᗡₖ ʻₖ P)) fun U => Q̆ₖ ❘ₖ P =ₖ U)))) :=
  let H := QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam)
  have r : QThm S (imp H (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have p : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := QL.t3_27 _ _
  have d : ∀ T : Sym V (.rel k k), KFun S fun β => β ↿ₖ T := fun T => (Double.symLimDom.right T).1
  qimpMpH (qsyl (qcomp p q) (q91_45 R P Q)) (qsyl (q10_11_21 fun τ => qded (
    let T := Arg.app (V := V) (.rel k k) τ
    let K := QF.and H (QF.and (symPotid R fun lam => T ∈ₖ lam) (.or (Q =ₖ P ❘ₖ T) (P =ₖ Q ❘ₖ T)))
    have t : QThm S (imp K (symPotid R fun lam => T ∈ₖ lam)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    qcomp t (qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qsyl (qmprIff
        (have g := qweak (A := Q =ₖ P ❘ₖ T) (qweak (A := QF.and (symPotid R fun lam => T ∈ₖ lam)
            (.or (Q =ₖ P ❘ₖ T) (P =ₖ Q ❘ₖ T))) (qsyl (qpotidOut p) (qholdsLeft _ _ _)))
         have e := qmpIff (qsyl (qcomp (qweak (qweak (qcomp r p))) (qweak t)) (q92_131 R P T))
           (qrelCdom.atUnder g ((d T).ext (Kind.ext_eqR (Arg.isKind _) _)))
         qeqTransUnder (qput (qprodTurnL Q P)) (qsyl (qeqTransUnder (qeqTransUnder (qsyl (QL.t3_27 _ _)
           ((qrelProdL P̆ₖ).1.2 _ _)) (qturnUnder (qput (qsym34_21 P̆ₖ P T)))) e) (qkfunConv.2 _ _)))
        (qviaPut qrelCnv (d T) (qcdomPut (qweak (qweak (qsyl (qpotidOut p) (qholdsLeft _ _ _))))
          (Kind.ext_eqL (Arg.isKind _) _) (qeqSelf (qput (qkfunCdom.1 _)))) (Kind.ext_eqR (Arg.isKind _) _)))
        (qorIn _ _))
      (qsyl (qmprIff
        (have g := qweak (A := P =ₖ Q ❘ₖ T) (qweak (A := QF.and (symPotid R fun lam => T ∈ₖ lam)
            (.or (Q =ₖ P ❘ₖ T) (P =ₖ Q ❘ₖ T))) (qsyl (qpotidOut q) (qholdsLeft _ _ _)))
         have e := qmpIff (qsyl (qcomp (qweak (qweak (qcomp r q))) (qweak t)) (q92_131 R Q T))
           (qrelCdom.atUnder g ((d T).ext (Kind.ext_eqR (Arg.isKind _) _)))
         qeqTransUnder (qeqTransUnder (qsyl (QL.t3_27 _ _) ((qrelProdL Q̆ₖ).1.2 _ _))
           (qturnUnder (qput (qsym34_21 Q̆ₖ Q T)))) e)
        (qrelCdom.atUnder (qweak (qweak (qsyl (qpotidOut q) (qholdsLeft _ _ _))))
          ((d T).ext (Kind.ext_eqR (Arg.isKind _) _)))) (QL.t2_2 _ _))))) (q10_28 _ _))
/-- ✱92·17 `⊢ : R ∈ 1 → Cls . P, Q ∈ Potid'R . ⊃ . (∃T) . T ∈ Potid'R . P | Q̆ ⪽ T ⊍ T̆`. PM's Dem. -/
theorem q92_17 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam)
      (P ❘ₖ Q̆ₖ ⪽ₖ T ⊍ₖ T̆ₖ))) :=
  let H := QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam)
  have p : QThm S (imp H (symGiven P)) := qsyl (qpotidOut (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qholdsLeft _ _ _)
  have q : QThm S (imp H (symGiven Q)) := qsyl (qpotidOut (QL.t3_27 _ _)) (qholdsLeft _ _ _)
  qimpMpH (q92_16 R P Q) (qsyl (q10_11_21 fun τ => qded (
    let T := Arg.app (V := V) (.rel k k) τ
    qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qrSubL (qrSubTrans (qsyl (qmpIff (QL.t3_27 _ _) (qrelDom.atUnder (qweak (qweak q))
        ((qmapLim T).ext (Kind.ext_eqR (Arg.isKind _) _)))) (qeqSubR _ _))
          (qput (qsym35_441 T _))) T̆ₖ)
      (qrSubR (qrSubTrans (qsyl (qeqTransUnder (qmpIff (QL.t3_27 _ _)
        (qviaPut qrelCnv (qkfunLimCdom T) (qdomPut (qweak (qweak p)) (Kind.ext_eqL (Arg.isKind _) _)
          (qeqSelf (qput (qkfunDom.1 _)))) (Kind.ext_eqR (Arg.isKind _) _)))
            (qput (qsym35_52 T _))) (qeqSubR _ _)) (qput (qsym35_44 _ _))) T)))) (q10_28 _ _))
/-- ✱92·171 `⊢ : R ∈ Cls → 1 . P, Q ∈ Potid'R . ⊃ . (∃T) . T ∈ Potid'R . Q̆ | P ⪽ T ⊍ T̆`. The counterpart of ✱92·17. -/
theorem q92_171 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam)
      (Q̆ₖ ❘ₖ P ⪽ₖ T ⊍ₖ T̆ₖ))) :=
  let H := QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam)
  have p : QThm S (imp H (symGiven P)) := qsyl (qpotidOut (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (qholdsLeft _ _ _)
  have q : QThm S (imp H (symGiven Q)) := qsyl (qpotidOut (QL.t3_27 _ _)) (qholdsLeft _ _ _)
  qimpMpH (q92_161 R P Q) (qsyl (q10_11_21 fun τ => qded (
    let T := Arg.app (V := V) (.rel k k) τ
    qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qrSubL (qrSubTrans (qsyl (qmpIff (QL.t3_27 _ _) (qrelCdom.atUnder (qweak (qweak q))
        ((Double.symLimDom.right T).1.ext (Kind.ext_eqR (Arg.isKind _) _)))) (qeqSubR _ _))
          (qput (qsym35_44 _ T))) T̆ₖ)
      (qrSubR (qrSubTrans (qsyl (qeqTransUnder (qmpIff (QL.t3_27 _ _)
        (qviaPut qrelCnv (Double.symLimDom.right T).1 (qcdomPut (qweak (qweak p)) (Kind.ext_eqL (Arg.isKind _) _)
          (qeqSelf (qput (qkfunCdom.1 _)))) (Kind.ext_eqR (Arg.isKind _) _)))
            (qput (qsym35_51 _ T))) (qeqSubR _ _)) (qput (qsym35_441 _ _))) T)))) (q10_28 _ _))
/-- Identical relations have identical ancestrals. -/
theorem qmapAncestral [Reducibility S] : KMap S (symAncestral : Sym V (.rel k k) → Sym V (.rel k k)) :=
  fun R T =>
    have h := qsyl (qeqSubR (S := S) R T) (q90_18 R T)
    have i := qsyl (qsyl (qturnUnder (QL.t2_08 (S := S) (R =ₖ T))) (qeqSubR _ _)) (q90_18 T R)
    qsymEqRH (qgivenAncestral R) (qgivenAncestral T) fun _ _ =>
      qiffIn (qrSubTake (qweak h) (QL.t3_27 _ _)) (qrSubTake (qweak i) (QL.t3_27 _ _))
/-- Identical relations have identical classes of powers including the identity on the field. -/
theorem qmapPotidCls [Reducibility S] : KMap S (symPotidCls : Sym V (.rel k k) → Sym V (.cls (.rel k k))) :=
  fun R T =>
    have p : QThm S (imp (R =ₖ T) (symProdR (k := k) R =ₖ symProdR T)) :=
      qsymEqRH (qgivenProdR R) (qgivenProdR T) fun φ θ =>
        qimpIffTransL ((qrelProdR R).2 φ θ) (qimpIffTransR (qsyl (Double.symRProd.2.2 (Arg.app (.rel k k) θ) R T)
          ((Arg.isKind _).congrR _ _ _)) (qiffSymm ((qrelProdR T).2 φ θ)))
    have a := qsyl p (qmapAncestral _ _)
    have b := qsyl ((qkfunField (S := S)).2 R T) (qkfunLimIdent.2 _ _)
    qsymEqH ((qkfunReferents _).1 _) ((qkfunReferents _).1 _) fun φ =>
      qimpIffTransL (qmemReferents R₍ₜₛ₎ₖ _ _) (qimpIffTrans (qsyl a (qextHoldsAny (Arg.app (.rel k k) φ) _ _ _))
        (qimpIffTransR (qsyl b (qextHoldsR T₍ₜₛ₎ₖ _ _ _)) (qiffSymm (qmemReferents T₍ₜₛ₎ₖ _ _))))
/-- If H gives R and some φ! gives T, then T ∈ Potid'R and T̆ ∈ Potid'R̆ are equivalent under H for the classes. -/
theorem qpotidTurnUnder [Reducibility S] {H : QF V} {R T : Sym V (.rel k k)} (g : QThm S (imp H (symGiven R)))
    (t : QThm S (symGiven T)) : QThm S (imp H (iff (T ∈ₖ symPotidCls R) (T̆ₖ ∈ₖ symPotidCls R̆ₖ))) :=
  qsyl g (qgivenImp (G := fun R => iff (T ∈ₖ symPotidCls R) (T̆ₖ ∈ₖ symPotidCls R̆ₖ))
    (Kind.ext_iff (qmapPotidCls.ext (qextMemCls T)) (qkfunConv.ext (qmapPotidCls.ext (qextMemCls T̆ₖ))))
    (fun ρ =>
      have r := (Arg.isKind (S := S) (.rel k k)).red_p ρ
      qiffTrans (qiffSymm ((qpotidIs r).at (qextMemCls T))) (qiffTrans (q91_521 r t)
        ((qpotidIs (qkfunConv.1 _)).at (qextMemCls T̆ₖ)))) R)
/-- If H gives R, membership of X in Potid'R ∪ Potid'R̆ is membership in the union of their classes under H. -/
theorem qpotidUnionUnder [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} (g : QThm S (imp H (symGiven R)))
    (X : Sym V (.rel k k)) : QThm S (imp H (iff (symPotid R fun α => symPotid R̆ₖ fun β => X ∈ₖ α ∪ₖ β)
      (X ∈ₖ symPotidCls R ∪ₖ symPotidCls R̆ₖ))) :=
  qimpIffTransR (qpotidUnder g (Kind.ext_desc (F := fun β α => X ∈ₖ α ∪ₖ β) _ fun _ =>
    (qmapUnionL _).ext (qextMemCls X))) ((qpotidIs (qkfunConv.1 R)).at ((qmapUnionR _).ext (qextMemCls X)))
/-- ✱92·18 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . P, Q ∈ Potid'R . ⊃ . P | Q̆ ∈ Potid'R ∪ Potid'R̆`. PM's Dem. -/
theorem q92_18 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun α => symPotid R̆ₖ fun β => P ❘ₖ Q̆ₖ ∈ₖ α ∪ₖ β)) :=
  let A := QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
    (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α)
  let H := QF.and (QF.and A (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam)
  have a : QThm S (imp H A) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have p : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := QL.t3_27 _ _
  let X := P ❘ₖ Q̆ₖ
  have r := qsyl p (qpotidGiven R _)
  have g := qsyl (qpotidOut p) (qholdsLeft _ _ _)
  have u := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  have h := qsyl (qcomp (qcomp (qsyl a (QL.t3_26 _ _)) p) q) (q92_16 R P Q)
  qmprIff (qexOut h fun τ =>
    let T := Arg.app (V := V) (.rel k k) τ
    let K := QF.and H (QF.and (symPotid R fun lam => T ∈ₖ lam)
      (.or (symDesc (𝐃ₖ ʻₖ Q) fun α => X =ₖ T ↾ₖ α)
        (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun α => T ↾ₖ α) (𝐃ₖ ʻₖ P)) fun U => X =ₖ U)))
    have t : QThm S (imp K (symPotid R fun lam => T ∈ₖ lam)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have m := qmpIff t (qpotidUnder (qweak r) (qextMemCls T))
    have n := qmpIff m (qpotidTurnUnder (qweak r) ((Arg.isKind _).red_p τ))
    have f := (qkfunLimCdom (S := S) T)
    have e := qmpIff (qsyl (qcomp (qweak (qcomp a q)) t) (q92_146 R Q T))
      (qrelDom.atUnder (qweak u) (f.ext (Kind.ext_eqL (Arg.isKind _) _)))
    have j := qmpIff (qsyl (qcomp (qweak (qcomp a p)) t) (q92_146 R P T))
      (qrelDom.atUnder (qweak g) (f.ext (Kind.ext_eqL (Arg.isKind _) _)))
    qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qjoinL (qextPut (G := fun U => U ∈ₖ symPotidCls R) (qextMem _) (qeqTransUnder (qmpIff (QL.t3_27 _ _)
        (qrelDom.atUnder (qweak (qweak u)) (f.ext (Kind.ext_eqR (Arg.isKind _) X)))) (qweak e)) (qweak m)))
      (qjoinR (qextPut (G := fun U => U ∈ₖ symPotidCls R̆ₖ) (qextMem _) (qeqTransUnder (qmpIff (QL.t3_27 _ _)
        (qviaPut qrelCnv f (qdomPut (qweak (qweak g)) (Kind.ext_eqL (Arg.isKind _) _)
          (qeqSelf (qput (qkfunDom.1 _)))) (Kind.ext_eqR (Arg.isKind _) X))) (qweak (qsyl j (qkfunConv.2 _ _))))
            (qweak n)))) (qpotidUnionUnder r X)
/-- ✱92·181 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . P, Q ∈ Potid'R . ⊃ . Q̆ | P ∈ Potid'R ∪ Potid'R̆`. The counterpart of
    ✱92·18. -/
theorem q92_181 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun α => symPotid R̆ₖ fun β => Q̆ₖ ❘ₖ P ∈ₖ α ∪ₖ β)) :=
  let A := QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
    (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ᗡₖ ʻₖ R) fun α => β ⊂ₖ α)
  let H := QF.and (QF.and A (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam)
  have a : QThm S (imp H A) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have p : QThm S (imp H (symPotid R fun lam => P ∈ₖ lam)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have q : QThm S (imp H (symPotid R fun lam => Q ∈ₖ lam)) := QL.t3_27 _ _
  let X := Q̆ₖ ❘ₖ P
  have r := qsyl p (qpotidGiven R _)
  have g := qsyl (qpotidOut p) (qholdsLeft _ _ _)
  have u := qsyl (qpotidOut q) (qholdsLeft _ _ _)
  have h := qsyl (qcomp (qcomp (qsyl a (QL.t3_26 _ _)) p) q) (q92_161 R P Q)
  qmprIff (qexOut h fun τ =>
    let T := Arg.app (V := V) (.rel k k) τ
    let K := QF.and H (QF.and (symPotid R fun lam => T ∈ₖ lam)
      (.or (symDesc (ᗡₖ ʻₖ Q) fun α => X =ₖ α ↿ₖ T)
        (symDesc (symFnVia 𝐂𝐧𝐯ₖ (fun α => α ↿ₖ T) (ᗡₖ ʻₖ P)) fun U => X =ₖ U)))
    have t : QThm S (imp K (symPotid R fun lam => T ∈ₖ lam)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
    have m := qmpIff t (qpotidUnder (qweak r) (qextMemCls T))
    have n := qmpIff m (qpotidTurnUnder (qweak r) ((Arg.isKind _).red_p τ))
    have f := ((Double.symLimDom (S := S)).right T).1
    have e := qmpIff (qsyl (qcomp (qweak (qcomp a q)) t) (q92_147 R Q T))
      (qrelCdom.atUnder (qweak u) (f.ext (Kind.ext_eqL (Arg.isKind _) _)))
    have j := qmpIff (qsyl (qcomp (qweak (qcomp a p)) t) (q92_147 R P T))
      (qrelCdom.atUnder (qweak g) (f.ext (Kind.ext_eqL (Arg.isKind _) _)))
    qorOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qjoinL (qextPut (G := fun U => U ∈ₖ symPotidCls R) (qextMem _) (qeqTransUnder (qmpIff (QL.t3_27 _ _)
        (qrelCdom.atUnder (qweak (qweak u)) (f.ext (Kind.ext_eqR (Arg.isKind _) X)))) (qweak e)) (qweak m)))
      (qjoinR (qextPut (G := fun U => U ∈ₖ symPotidCls R̆ₖ) (qextMem _) (qeqTransUnder (qmpIff (QL.t3_27 _ _)
        (qviaPut qrelCnv f (qcdomPut (qweak (qweak g)) (Kind.ext_eqL (Arg.isKind _) _)
          (qeqSelf (qput (qkfunCdom.1 _)))) (Kind.ext_eqR (Arg.isKind _) X))) (qweak (qsyl j (qkfunConv.2 _ _))))
            (qweak n)))) (qpotidUnionUnder r X)
/-- ✱92·19 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . P, Q ∈ Potid'R . ⊃ : P | Q̆ ∈ Potid'R . ∨ . Q | P̆ ∈ Potid'R`. PM's Dem. -/
theorem q92_19 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam))
      (.or (symPotid R fun lam => P ❘ₖ Q̆ₖ ∈ₖ lam) (symPotid R fun lam => Q ❘ₖ P̆ₖ ∈ₖ lam))) :=
  have h := q92_18 (S := S) R P Q
  have r := qsyl h (qpotidGiven R _)
  have c := qpotidTurnUnder r (qgivenRProd Q P̆ₖ)
  qjoinOut (qmpIff h (qpotidUnionUnder r _))
    (qsyl (qmprIff (QL.t3_27 _ _) (qpotidUnder (qweak r) (qextMemCls _))) (QL.t2_2 _ _))
    (qsyl (qmprIff (qmprIff (qextGet (G := fun X => X ∈ₖ symPotidCls R̆ₖ) (qextMem _)
      (qput (qprodTurn P Q)) (QL.t3_27 _ _)) (qweak c)) (qpotidUnder (qweak r) (qextMemCls _))) (qorIn _ _))
/-- ✱92·191 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . P, Q ∈ Potid'R . ⊃ : P̆ | Q ∈ Potid'R . ∨ . Q̆ | P ∈ Potid'R`. The
    counterpart of ✱92·19. -/
theorem q92_191 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam))
      (.or (symPotid R fun lam => P̆ₖ ❘ₖ Q ∈ₖ lam) (symPotid R fun lam => Q̆ₖ ❘ₖ P ∈ₖ lam))) :=
  have h := q92_181 (S := S) R P Q
  have r := qsyl h (qpotidGiven R _)
  have c := qpotidTurnUnder r (qgivenRProd P̆ₖ Q)
  qjoinOut (qmpIff h (qpotidUnionUnder r _))
    (qsyl (qmprIff (QL.t3_27 _ _) (qpotidUnder (qweak r) (qextMemCls _))) (qorIn _ _))
    (qsyl (qmprIff (qmprIff (qextGet (G := fun X => X ∈ₖ symPotidCls R̆ₖ) (qextMem _)
      (qput (qprodTurnL Q P)) (QL.t3_27 _ _)) (qweak c)) (qpotidUnder (qweak r) (qextMemCls _))) (QL.t2_2 _ _))

/-! ## ✱92·3 to ✱92·34 -/
/-- If under H some T ∈ Potid'R has X ⪽ T ⊍ T̆, then X ⪽ R_✱ ⊍ R̆_✱ under H. -/
theorem qpotidBothSub [Reducibility S] {H : QF V} {R X : Sym V (.rel k k)}
    (h : QThm S (imp H (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam) (X ⪽ₖ T ⊍ₖ T̆ₖ)))) :
    QThm S (imp H (X ⪽ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) :=
  qexOut h fun τ =>
    let T := Arg.app (V := V) (.rel k k) τ
    let K := QF.and H (QF.and (symPotid R fun lam => T ∈ₖ lam) (X ⪽ₖ T ⊍ₖ T̆ₖ))
    have a : QThm S (imp K (T ⪽ₖ R✱ₖ)) := qsyl (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)) (q91_58 R T)
    have b : QThm S (imp K (T̆ₖ ⪽ₖ R✱ₖ̆ₖ)) :=
      qrSubOf fun _ _ => qconvIn (qrSubTake (qweak a) (qconvOut (QL.t3_27 _ _)))
    qrSubTrans (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
      (qsyl (qcomp (qrSubL a _) (qrSubR b _)) (qiffMp (qsym23_59 _ _ _)))
/-- ✱92·3 `⊢ : R ∈ 1 → Cls . P, Q ∈ Potid'R . ⊃ . P | Q̆ ⪽ R_✱ ⊍ R̆_✱`. PM's Dem. -/
theorem q92_3 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (P ❘ₖ Q̆ₖ ⪽ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) :=
  qpotidBothSub (q92_17 R P Q)
/-- ✱92·301 `⊢ : R ∈ Cls → 1 . P, Q ∈ Potid'R . ⊃ . P̆ | Q ⪽ R_✱ ⊍ R̆_✱`. The counterpart of ✱92·3. -/
theorem q92_301 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (P̆ₖ ❘ₖ Q ⪽ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) :=
  qpotidBothSub (qsyl (qcomp (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (QL.t3_27 _ _))
    (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))) (q92_171 R Q P))
/-- If H gives R and xR_✱y under H, then some P ∈ Potid'R has xPy under H. -/
theorem qancPowerOut [Reducibility S] {H : QF V} {R : Sym V (.rel k k)} {x y : Sym V k}
    (g : QThm S (imp H (symGiven R))) (h : QThm S (imp H (symHolds x R✱ₖ y))) :
    QThm S (imp H (symEx fun P => QF.and (symPotid R fun lam => P ∈ₖ lam) (symHolds x P y))) :=
  have e := qsyl g (qgivenImp (G := fun R => R✱ₖ =ₖ ṡʻ(symPotidCls R))
    (qmapAncestral.extEq (qmapRSum.comp qmapPotidCls)) (fun ρ =>
      have r := (Arg.isKind (S := S) (.rel k k)).red_p ρ
      QThm.mp (q91_55 r) (qiffMp ((qpotidIs r).at (qmapRSum.ext (Kind.ext_eqR (Arg.isKind _) _))))) R)
  qmpIff (qsyl (qrEqTake e h) (qiffMp (q41_11 _ x y))) (Kind.qimpEx fun π =>
    qsyl (qimpIffSymm (qpotidUnder g (qextMemCls (Arg.app (.rel k k) π)))) (QL.t4_36 _ _ _))
/-- ✱92·31 `⊢ : R ∈ 1 → Cls . ⊃ . R_✱ | R̆_✱ = R_✱ ⊍ R̆_✱`. At each couple: from xR_✱z and yR_✱z the P and Q of ✱92·3
    are had by ✱91·55 (`qancPowerOut`), and the converse is xR_✱x. PM has it for the relations, by ✱41·51 and ✱91·521.
    -/
theorem q92_31 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R✱ₖ ❘ₖ R✱ₖ̆ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) :=
  have g := qmemGiven (S := S) R (𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)
  qrelEqUnder (qput (qgivenRProd _ _)) (qput (qgivenRUnion _ _)) fun _ _ => qiffIn
    (qprodOut (QL.t3_27 _ _) fun _ =>
      qexOut (qancPowerOut (qweak (qweak g)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
        fun π => qexOut (qweak (qancPowerOut (qweak (qweak g))
          (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))) fun χ =>
            qrSubTake (qsyl (qcomp (qcomp (qweak (qweak (qweak (QL.t3_26 _ _))))
              (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
                (q92_3 R (Arg.app (.rel k k) π) (Arg.app (.rel k k) χ)))
              (qprodIn (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
                (qconvIn (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))))
    (qrJoinOut (QL.t3_27 _ _)
      (qprodIn (QL.t3_27 _ _) (qconvIn (qancSelf (qancRight (QL.t3_27 _ _)))))
      (qprodIn (qancSelf (qancRight (qconvOut (QL.t3_27 _ _)))) (QL.t3_27 _ _)))
/-- ✱92·311 `⊢ : R ∈ Cls → 1 . ⊃ . R̆_✱ | R_✱ = R_✱ ⊍ R̆_✱`. The counterpart of ✱92·31. -/
theorem q92_311 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R✱ₖ̆ₖ ❘ₖ R✱ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) :=
  have g := qmemGiven (S := S) R (𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)
  qrelEqUnder (qput (qgivenRProd _ _)) (qput (qgivenRUnion _ _)) fun _ _ => qiffIn
    (qprodOut (QL.t3_27 _ _) fun _ =>
      qexOut (qancPowerOut (qweak (qweak g)) (qconvOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))))
        fun π => qexOut (qweak (qancPowerOut (qweak (qweak g))
          (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) fun χ =>
            qrSubTake (qsyl (qcomp (qcomp (qweak (qweak (qweak (QL.t3_26 _ _))))
              (qweak (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))
                (q92_301 R (Arg.app (.rel k k) π) (Arg.app (.rel k k) χ)))
              (qprodIn (qconvIn (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
                (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
    (qrJoinOut (QL.t3_27 _ _)
      (qprodIn (qconvIn (qancSelf (qancLeft (QL.t3_27 _ _)))) (QL.t3_27 _ _))
      (qprodIn (QL.t3_27 _ _) (qancSelf (qancLeft (qconvOut (QL.t3_27 _ _))))))
/-- ✱92·312 `⊢ : R ∈ 1 → 1 . ⊃ . R_✱ | R̆_✱ = R̆_✱ | R_✱ = R_✱ ⊍ R̆_✱` [✱92·31·311] The hint. -/
theorem q92_312 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (R✱ₖ ❘ₖ R✱ₖ̆ₖ =ₖ R✱ₖ̆ₖ ❘ₖ R✱ₖ) (R✱ₖ̆ₖ ❘ₖ R✱ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ))) :=
  have e := qsyl (qoneL (QL.t2_08 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (q92_31 R)
  have f := qsyl (qoneR (QL.t2_08 (S := S) (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ))) (q92_311 R)
  qcomp (qeqTransUnder e (qturnUnder f)) f
/-- ✱92·32 `⊢ : R ∈ 1 → 1 . ⊃ . (R_✱ ⊍ R̆_✱) | (R ⊍ R̆) ⪽ R_✱ ⊍ R̆_✱`. PM's Dem., the four products at each couple. In
    line (4) the print has the ∪ of classes once for ⊍ (p. 606). -/
theorem q92_32 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((R✱ₖ ⊍ₖ R✱ₖ̆ₖ) ❘ₖ (R ⊍ₖ R̆ₖ) ⪽ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) :=
  have h := q92_312 (S := S) R
  have b := qsyl h (QL.t3_27 _ _)
  have a := qeqTransUnder (qsyl h (QL.t3_26 _ _)) b
  have s := q90_151 (S := S) R
  qrSubOf fun _ _ => qprodOut (QL.t3_27 _ _) fun _ =>
    qrJoinOut (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qrJoinOut (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qrJoinL (qancStep (qweak (QL.t3_27 _ _)) (QL.t3_27 _ _)))
        (qrEqTake (qweak (qweak (qweak (qweak a)))) (qprodIn (qweak (QL.t3_27 _ _))
          (qconvIn (qrSubTake (qput s) (qconvOut (QL.t3_27 _ _)))))))
      (qrJoinOut (qweak (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))
        (qrEqTake (qweak (qweak (qweak (qweak b)))) (qprodIn (qweak (QL.t3_27 _ _))
          (qrSubTake (qput s) (QL.t3_27 _ _))))
        (qrJoinR (qconvIn (qancStepBack (qconvOut (QL.t3_27 _ _)) (qconvOut (qweak (QL.t3_27 _ _)))))))
/-- ✱92·33 `⊢ : R ∈ 1 → 1 . ⊃ . (R ⊍ R̆)_✱ = R_✱ ⊍ R̆_✱`. PM's Dem., with induction along (R ⊍ R̆)_✱ (✱90·112) and not
    over the powers of R ⊍ R̆. -/
theorem q92_33 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((R ⊍ₖ R̆ₖ)✱ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) :=
  let W := R ⊍ₖ R̆ₖ
  let U := R✱ₖ ⊍ₖ R✱ₖ̆ₖ
  have i := qsym23_58 (S := S) R R̆ₖ
  have a := QThm.mp (QThm.mp i (QL.t3_26 _ _)) (q90_18 R W)
  have b := QThm.mp (QThm.mp i (QL.t3_27 _ _)) (q90_18 R̆ₖ W)
  have c := q90_132 (S := S) R
  qrelEqUnder (qput (qgivenAncestral W)) (qput (qgivenRUnion _ _)) fun φ _ => qiffIn
    (qancInd (φ := fun z => symHolds (Arg.app k φ) U z) (qextHoldsR U _) (QL.t3_27 _ _)
      (fun _ _ => qrSubTake (qweak (qweak (q92_32 R))) (qprodIn (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
        (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
      (qjoinOut (qeqTake (qput (qsym33_262 R R̆ₖ)) (qancLeft (QL.t3_27 _ _)))
        (qrJoinL (qancSelf (QL.t3_27 _ _))) (qrJoinR (qrEqTake (qput c) (qancSelf (QL.t3_27 _ _))))))
    (qrJoinOut (QL.t3_27 _ _) (qrSubTake (qput a) (QL.t3_27 _ _))
      (qrSubTake (qput b) (qrEqTake (qturnUnder (qput c)) (QL.t3_27 _ _))))
/-- ✱92·34 `⊢ : R ∈ 1 → 1 . ⊃ . (R ⊍ R̆)_po = R_✱ ⊍ R̆_✱`. From left to right by ✱91·52 and ✱92·33·32. From right to
    left: x has R or R̆ to some z, and z has it to x; so there is a way from x to y with a first step, which is enough
    by ✱91·52. PM has a chain of identities, from ✱91·52 to ✱91·75. -/
theorem q92_34 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((R ⊍ₖ R̆ₖ)₍ₚₒ₎ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) :=
  let H := R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ
  let W := R ⊍ₖ R̆ₖ
  have w := QThm.mp (q91_52 (S := S) W) (QL.t3_26 _ _)
  have w' := qeqTransUnder (H := H) (qput w) (qput (QThm.mp (q91_52 W) (QL.t3_27 _ _)))
  have a : QThm S (imp H _) := q92_33 R
  have turn : ∀ {K : QF V} {x y : Sym V k}, QThm S (imp K (symHolds x W y)) → QThm S (imp K (symHolds y W x)) :=
    fun h => qrJoinOut h (qrJoinR (qconvIn (QL.t3_27 _ _))) (qrJoinL (qconvOut (QL.t3_27 _ _)))
  qrelEqUnder (qput (qgivenRpo W)) (qput (qgivenRUnion _ _)) fun φ θ => qiffIn
    (qrSubTake (qweak (q92_32 R)) (qprodOut (qrEqTake (qweak (qput w)) (QL.t3_27 _ _)) fun _ =>
      qprodIn (qrEqTake (qweak (qweak a)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))))
    (have s := qrEqTake (qturnUnder (qweak a)) (QL.t3_27 (S := S) H (symHolds (Arg.app k φ) (R✱ₖ ⊍ₖ R✱ₖ̆ₖ)
       (Arg.app k θ)))
     qexOut (qsyl (qancLeft s) (qiffMp (qsym33_132 W _))) fun _ =>
       have z := qorOut (QL.t3_27 (S := S) _ _) (QL.t3_27 _ _) (turn (QL.t3_27 _ _))
       qrEqTake (qturnUnder (qweak (qweak w'))) (qprodIn z (qancStepBack (turn z) (qweak s))))
end PM

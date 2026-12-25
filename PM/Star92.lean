import PM.Star91
import PM.KindOneManyPowers
/-!
  ✱92: powers of one-many and many-one relations (1910 print, pp. 601–606; summary p. 601, numbered items pp. 602–606).
  The print has 41 numbered items, ✱92·1 to ✱92·34, and all are propositions.

  What the number is for: if R ∈ 1 → Cls, a power of R multiplied by the converse of a power of R is contained in a
  power of R or in the converse of one. ✱92·31 and ✱92·311 give R_✱ | R̆_✱ and R̆_✱ | R_✱. ✱96 and ✱97 use the number.

  State of the file: a draft. All 41 are stated; a proof that is still to be written is `sorry`.

  Types. R, P, Q and T relate things of any one kind.

  Conditions that PM does not print. There is none: each proposition has a hypothesis on R, which implies that some φ!
  gives R, and P, Q and T are given as members of Potid'R or Pot'R.

  Scope, as in PM/Star51.lean and PM/Star80.lean: each printed description has the smallest printed proposition around
  it as its scope, and the one written first has the larger scope. A chain of identities or of ≡ is the product of its
  links, grouped from the left. In Cnv'(T ↾ D'P) and Cnv'{(ᗡ'P) ↿ T} the inner description has the scope of ✱30·02
  (`QF.symFnVia`).

  Brackets. T | Q | Q̆ is (T | Q) | Q̆, and so with every product of three.

  The print. The statements, hints and Dem.s were read on the page images of a scan of the 1910 print and compared with
  the Gutenberg #78050 transcription. In ✱92·191 the transcription has P | Q ∈ Potid'R for the P, Q ∈ Potid'R of the
  print. No slip of the print was found in a statement. The second edition leaves out the first factor of the hypotheses
  of ✱92·144 to ✱92·147 (p. 575).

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
/-- ✱92·1 `⊢ : R ∈ 1 → Cls . ⊃ . Potid'R ⊂ 1 → Cls` -/
theorem q92_1 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ)) :=
  qpotidSub (qmemGiven R _) (qoneL (qlimIdentOne _)) fun τ => qsyl (qcomp (QL.t3_27 _ _) (QL.t3_26 _ _))
    (q71_25 (Arg.app (.rel k k) τ) R)
/-- ✱92·101 `⊢ : R ∈ Cls → 1 . ⊃ . Potid'R ⊂ Cls → 1` [Proof as in ✱92·1] -/
theorem q92_101 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => lam ⊂ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ)) :=
  qpotidSub (qmemGiven R _) (qoneR (qlimIdentOne _)) fun τ => qsyl (qcomp (QL.t3_27 _ _) (QL.t3_26 _ _))
    (q71_251 (Arg.app (.rel k k) τ) R)
/-- ✱92·102 `⊢ : R ∈ 1 → 1 . ⊃ . Potid'R ⊂ 1 → 1` [Proof as in ✱92·1] -/
theorem q92_102 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => lam ⊂ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ)) :=
  qpotidSub (qmemGiven R _) (qlimIdentOne _) fun τ => qsyl (qcomp (QL.t3_27 _ _) (QL.t3_26 _ _))
    (q71_252 (Arg.app (.rel k k) τ) R)
/-- ✱92·11 `⊢ : R ∈ 1 → Cls . ⊃ . R_po | R̆ ⪽ R_✱ . R_po | R̆ = R_✱ ↾ D'R` -/
theorem q92_11 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (QF.and (R₍ₚₒ₎ₖ ❘ₖ R̆ₖ ⪽ₖ R✱ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => R₍ₚₒ₎ₖ ❘ₖ
      R̆ₖ =ₖ R✱ₖ ↾ₖ α))) := sorry
/-- ✱92·111 `⊢ : R ∈ Cls → 1 . ⊃ . R̆ | R_po ⪽ R_✱ . R̆ | R_po = (ᗡ'R) ↿ R_✱` [Proof as in ✱92·11] -/
theorem q92_111 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (QF.and (R̆ₖ ❘ₖ R₍ₚₒ₎ₖ ⪽ₖ R✱ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => R̆ₖ ❘ₖ
      R₍ₚₒ₎ₖ =ₖ β ↿ₖ R✱ₖ))) := sorry
/-- ✱92·112 `⊢ : R ∈ 1 → Cls . ⊃ . R | R_po | R̆ = R_po ↾ D'R` [✱92·11 . ✱91·52] -/
theorem q92_112 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => R ❘ₖ R₍ₚₒ₎ₖ ❘ₖ R̆ₖ =ₖ R₍ₚₒ₎ₖ ↾ₖ α)) := sorry
/-- ✱92·113 `⊢ : R ∈ Cls → 1 . ⊃ . R̆ | R_po | R = (ᗡ'R) ↿ R_po` [✱92·111 . ✱91·52] -/
theorem q92_113 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => R̆ₖ ❘ₖ R₍ₚₒ₎ₖ ❘ₖ R =ₖ β ↿ₖ R₍ₚₒ₎ₖ)) := sorry
/-- ✱92·12 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . ⊃ . R_po | R̆ = R_✱` [✱92·11 . ✱35·66] -/
theorem q92_12 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α))
      (R₍ₚₒ₎ₖ ❘ₖ R̆ₖ =ₖ R✱ₖ)) := sorry
/-- ✱92·121 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . ⊃ . R̆ | R_po = R_✱` [✱92·111 . ✱35·63] -/
theorem q92_121 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β))
      (R̆ₖ ❘ₖ R₍ₚₒ₎ₖ =ₖ R✱ₖ)) := sorry
/-- ✱92·13 `⊢ : R ∈ 1 → Cls . Q, T ∈ Potid'R . ⊃ . T | Q | Q̆ = T ↾ D'Q` -/
theorem q92_13 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ Q) fun α => T ❘ₖ Q ❘ₖ Q̆ₖ =ₖ T ↾ₖ α)) :=
  have h := QL.t3_26 (S := S) (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => Q ∈ₖ lam))
    (symPotid R fun lam => T ∈ₖ lam)
  have q := qpotidOut (qsyl h (QL.t3_27 _ _))
  have one := qtsInd (φ := fun T => T ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (qextMem _) q (fun τ => qsyl (qcomp (QL.t3_27 _ _)
    (qweak (qsyl h (QL.t3_26 _ _)))) (q71_25 (Arg.app (.rel k k) τ) R)) (qoneL (qlimIdentOne _))
  have g := qsyl q (qholdsLeft _ _ _)
  have e := qmpIff (qsyl one (qiffMp (q71_19 Q))) (qrelDom.atUnder g (qextProdIdent (Q ❘ₖ Q̆ₖ)))
  qmprIff (qeqTransUnder (qput (qsym34_21 T Q Q̆ₖ)) (qeqTransUnder (qsyl e ((qrelProdL T).1.2 _ _)) (qput (q50_6 T _))))
    (qrelDom.atUnder g ((qmapLim T).ext (Kind.ext_eqR (Arg.isKind _) _)))
/-- ✱92·131 `⊢ : R ∈ Cls → 1 . Q, T ∈ Potid'R . ⊃ . Q̆ | Q | T = (ᗡ'Q) ↿ T` -/
theorem q92_131 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => T ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q) fun β => Q̆ₖ ❘ₖ Q ❘ₖ T =ₖ β ↿ₖ T)) := sorry
/-- ✱92·132 `⊢ : R ∈ 1 → Cls . Q, T ∈ Potid'R . ⊃ . Q | T | Q̆ ⪽ T` [✱92·13 . ✱91·34] -/
theorem q92_132 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => T ∈ₖ lam)) (Q ❘ₖ T ❘ₖ Q̆ₖ ⪽ₖ T)) := sorry
/-- ✱92·133 `⊢ : R ∈ Cls → 1 . Q, T ∈ Potid'R . ⊃ . Q̆ | T | Q ⪽ T` -/
theorem q92_133 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun lam => T ∈ₖ lam)) (Q̆ₖ ❘ₖ T ❘ₖ Q ⪽ₖ T)) := sorry

/-! ## ✱92·14 to ✱92·153 -/
/-- ✱92·14 `⊢ : ᗡ'R ⊂ D'R . Q ∈ Pot'R . ⊃ . D'Q = D'R`. ᗡ'R ⊂ D'R is, for a serial relation, "the condition that the
    series may have no last term" (p. 601). -/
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
/-- ✱92·141 `⊢ : D'R ⊂ ᗡ'R . Q ∈ Pot'R . ⊃ . ᗡ'Q = ᗡ'R` -/
theorem q92_141 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β)
      (symPot R fun lam => Q ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α =ₖ β)) := sorry
/-- ✱92·142 `⊢ : ᗡ'R ⊂ D'R . Q ∈ Potid'R . ⊃ . D'Q = D'R` -/
theorem q92_142 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α)
      (symPotid R fun lam => Q ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ β)) := sorry
/-- ✱92·143 `⊢ : D'R ⊂ ᗡ'R . Q ∈ Potid'R . ⊃ . ᗡ'Q = ᗡ'R` -/
theorem q92_143 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β)
      (symPotid R fun lam => Q ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α =ₖ β)) := sorry
/-- ✱92·144 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . Q ∈ Potid'R . ⊃ . ᗡ'Q ⊂ D'R . ᗡ'Q ⊂ D'Q`. The second edition has it without
    the first factor (p. 575). -/
theorem q92_144 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => Q ∈ₖ lam)) (QF.and (symDesc (ᗡₖ ʻₖ Q) fun β => symDesc
      (𝐃ₖ ʻₖ R) fun α => β ⊂ₖ α) (symDesc (ᗡₖ ʻₖ Q) fun β => symDesc (𝐃ₖ ʻₖ Q) fun α => β ⊂ₖ α))) := sorry
/-- ✱92·145 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . Q ∈ Potid'R . ⊃ . D'Q ⊂ ᗡ'R . D'Q ⊂ ᗡ'Q`. The second edition has it without
    the first factor (p. 575). -/
theorem q92_145 [Reducibility S] (R Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => Q ∈ₖ lam)) (QF.and (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc
      (ᗡₖ ʻₖ R) fun β => α ⊂ₖ β) (symDesc (𝐃ₖ ʻₖ Q) fun α => symDesc (ᗡₖ ʻₖ Q) fun β => α ⊂ₖ β))) := sorry
/-- ✱92·146 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . Q, T ∈ Potid'R . ⊃ . T ↾ D'Q = T`. The second edition has it without the
    first factor (p. 575). -/
theorem q92_146 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (𝐃ₖ ʻₖ Q)
      fun α => T ↾ₖ α =ₖ T)) := sorry
/-- ✱92·147 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . Q, T ∈ Potid'R . ⊃ . (ᗡ'Q) ↿ T = T`. The second edition has it without the
    first factor (p. 575). -/
theorem q92_147 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam)) (symDesc (ᗡₖ ʻₖ Q)
      fun β => β ↿ₖ T =ₖ T)) := sorry
/-- ✱92·15 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . Q, T ∈ Potid'R . ⊃ . T | Q | Q̆ = T` [✱92·13·146] -/
theorem q92_15 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam))
      (T ❘ₖ Q ❘ₖ Q̆ₖ =ₖ T)) := sorry
/-- ✱92·151 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . Q, T ∈ Potid'R . ⊃ . Q̆ | Q | T = T` -/
theorem q92_151 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam))
      (Q̆ₖ ❘ₖ Q ❘ₖ T =ₖ T)) := sorry
/-- ✱92·152 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . Q, T ∈ Potid'R . ⊃ . Q | T | Q̆ = T` [✱92·15 . ✱91·34] -/
theorem q92_152 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam))
      (Q ❘ₖ T ❘ₖ Q̆ₖ =ₖ T)) := sorry
/-- ✱92·153 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . Q, T ∈ Potid'R . ⊃ . Q̆ | T | Q = T` -/
theorem q92_153 [Reducibility S] (R Q T : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => Q ∈ₖ lam)) (symPotid R fun lam => T ∈ₖ lam))
      (Q̆ₖ ❘ₖ T ❘ₖ Q =ₖ T)) := sorry

/-! ## ✱92·16 to ✱92·191 -/
/-- ✱92·16 `⊢ :. R ∈ 1 → Cls . P, Q ∈ Potid'R . ⊃ : (∃T) : T ∈ Potid'R : P | Q̆ = T ↾ D'Q . ∨ . P | Q̆ = Cnv'(T ↾ D'P)`
    -/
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
/-- ✱92·161 `⊢ :. R ∈ Cls → 1 . P, Q ∈ Potid'R . ⊃ : (∃T) : T ∈ Potid'R : Q̆ | P = (ᗡ'Q) ↿ T . ∨ . Q̆ | P = Cnv'{(ᗡ'P) ↿
    T}` -/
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
/-- ✱92·17 `⊢ : R ∈ 1 → Cls . P, Q ∈ Potid'R . ⊃ . (∃T) . T ∈ Potid'R . P | Q̆ ⪽ T ⊍ T̆` -/
theorem q92_17 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam)
      (P ❘ₖ Q̆ₖ ⪽ₖ T ⊍ₖ T̆ₖ))) := sorry
/-- ✱92·171 `⊢ : R ∈ Cls → 1 . P, Q ∈ Potid'R . ⊃ . (∃T) . T ∈ Potid'R . Q̆ | P ⪽ T ⊍ T̆` -/
theorem q92_171 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (symEx fun T => QF.and (symPotid R fun lam => T ∈ₖ lam)
      (Q̆ₖ ❘ₖ P ⪽ₖ T ⊍ₖ T̆ₖ))) := sorry
/-- ✱92·18 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . P, Q ∈ Potid'R . ⊃ . P | Q̆ ∈ Potid'R ∪ Potid'R̆` -/
theorem q92_18 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun α => symPotid R̆ₖ fun β => P ❘ₖ Q̆ₖ ∈ₖ α ∪ₖ β)) := sorry
/-- ✱92·181 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . P, Q ∈ Potid'R . ⊃ . Q̆ | P ∈ Potid'R ∪ Potid'R̆` -/
theorem q92_181 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam))
      (symPotid R fun α => symPotid R̆ₖ fun β => Q̆ₖ ❘ₖ P ∈ₖ α ∪ₖ β)) := sorry
/-- ✱92·19 `⊢ : R ∈ 1 → Cls . ᗡ'R ⊂ D'R . P, Q ∈ Potid'R . ⊃ : P | Q̆ ∈ Potid'R . ∨ . Q | P̆ ∈ Potid'R` -/
theorem q92_19 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (𝐃ₖ ʻₖ R)
      fun α => β ⊂ₖ α)) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam))
      (.or (symPotid R fun lam => P ❘ₖ Q̆ₖ ∈ₖ lam) (symPotid R fun lam => Q ❘ₖ P̆ₖ ∈ₖ lam))) := sorry
/-- ✱92·191 `⊢ : R ∈ Cls → 1 . D'R ⊂ ᗡ'R . P, Q ∈ Potid'R . ⊃ : P̆ | Q ∈ Potid'R . ∨ . Q̆ | P ∈ Potid'R` -/
theorem q92_191 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (ᗡₖ ʻₖ R)
      fun β => α ⊂ₖ β)) (symPotid R fun lam => P ∈ₖ lam)) (symPotid R fun lam => Q ∈ₖ lam))
      (.or (symPotid R fun lam => P̆ₖ ❘ₖ Q ∈ₖ lam) (symPotid R fun lam => Q̆ₖ ❘ₖ P ∈ₖ lam))) := sorry

/-! ## ✱92·3 to ✱92·34 -/
/-- ✱92·3 `⊢ : R ∈ 1 → Cls . P, Q ∈ Potid'R . ⊃ . P | Q̆ ⪽ R_✱ ⊍ R̆_✱` -/
theorem q92_3 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (P ❘ₖ Q̆ₖ ⪽ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) := sorry
/-- ✱92·301 `⊢ : R ∈ Cls → 1 . P, Q ∈ Potid'R . ⊃ . P̆ | Q ⪽ R_✱ ⊍ R̆_✱` -/
theorem q92_301 [Reducibility S] (R P Q : Sym V (.rel k k)) :
    QThm S (imp (QF.and (QF.and (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (symPotid R fun lam => P ∈ₖ lam))
      (symPotid R fun lam => Q ∈ₖ lam)) (P̆ₖ ❘ₖ Q ⪽ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) := sorry
/-- ✱92·31 `⊢ : R ∈ 1 → Cls . ⊃ . R_✱ | R̆_✱ = R_✱ ⊍ R̆_✱` -/
theorem q92_31 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝐂𝐥𝐬ₖ) (R✱ₖ ❘ₖ R✱ₖ̆ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) := sorry
/-- ✱92·311 `⊢ : R ∈ Cls → 1 . ⊃ . R̆_✱ | R_✱ = R_✱ ⊍ R̆_✱` -/
theorem q92_311 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝐂𝐥𝐬ₖ ⟶ₖ 𝟏ₖ) (R✱ₖ̆ₖ ❘ₖ R✱ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) := sorry
/-- ✱92·312 `⊢ : R ∈ 1 → 1 . ⊃ . R_✱ | R̆_✱ = R̆_✱ | R_✱ = R_✱ ⊍ R̆_✱` [✱92·31·311] -/
theorem q92_312 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) (QF.and (R✱ₖ ❘ₖ R✱ₖ̆ₖ =ₖ R✱ₖ̆ₖ ❘ₖ R✱ₖ) (R✱ₖ̆ₖ ❘ₖ R✱ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ))) := sorry
/-- ✱92·32 `⊢ : R ∈ 1 → 1 . ⊃ . (R_✱ ⊍ R̆_✱) | (R ⊍ R̆) ⪽ R_✱ ⊍ R̆_✱` -/
theorem q92_32 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((R✱ₖ ⊍ₖ R✱ₖ̆ₖ) ❘ₖ (R ⊍ₖ R̆ₖ) ⪽ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) := sorry
/-- ✱92·33 `⊢ : R ∈ 1 → 1 . ⊃ . (R ⊍ R̆)_✱ = R_✱ ⊍ R̆_✱` -/
theorem q92_33 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ∈ₖ 𝟏ₖ ⟶ₖ 𝟏ₖ) ((R ⊍ₖ R̆ₖ)✱ₖ =ₖ R✱ₖ ⊍ₖ R✱ₖ̆ₖ)) := sorry
/-- ✱92·34 `⊢ : R ∈ 1 → 1 . ⊃ . (R ⊍ R̆)_po = R_✱ ⊍ R̆_✱` -/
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

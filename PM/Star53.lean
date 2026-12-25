import PM.KindCouples
/-!
  ✱53: miscellaneous propositions involving unit classes (1910 print, pp. 368–375; summary pp. 368–369, numbered items
  pp. 369–375). The print has 53 numbered items, ✱53·01 to ✱53·641, and no definition: ✱53·01 to ✱53·04 are
  propositions. All 53 are proved here.

  Kinds of argument. The letters stand for things of any kind (`Arg`, PM/Star38.lean): α, β and γ for classes of
  things of any kind, κ and λ for classes of classes, or, with ṗ and ṡ, classes of relations, R for a relation of
  things of any two kinds. In ✱53·6 R relates things of one kind, since R⃗''α and R⃖''α have the same α. s is the
  relation of s'κ to κ (`𝐬ₖ`, PM/Star42.lean).

  Conditions that PM does not print. Twenty-eight of the 53 have one, always that some φ! gives a real letter
  (`symGiven`), of a class α that (∃φ) . α = ẑ(φ!z), and the like of a relation.
  - The letters: α in ✱53·01, ·02, ·14, ·15, ·22, ·222, ·231, ·61 and ·611, α and β in ✱53·1 and ·11; R in ✱53·03, ·04,
    ·16, ·17, ·614, ·615, ·62 and ·621, R and S in ✱53·12 and ·13; κ in ✱53·24 and ·33, κ and λ in ✱53·34 and ·35; x in
    ✱53·301, x and y in ✱53·221 and ·302.
  - PM proves this of every class and every relation (✱20·151, ✱21·151), and its letters stand for nothing else. A Lean
    letter may be any Lean function of its type, and of some of these it is not a theorem (`taggedCls`, PM/Star50.lean,
    and `taggedRel`, PM/Star40.lean).
  - It is a theorem for a term, a class of terms and a relation between terms (`Arg.given_ind`, `Arg.given_cls`,
    `Arg.given_rel`), for a class of classes of terms that `ClsExpr` builds and for a class of relations between terms
    that `RelExpr` builds (`Arg.given_clsExpr`, `Arg.given_relExpr`). So where the letters are built on terms, x and y
    being terms and R, S relations between terms, the condition is a theorem but in ✱53·24, ·33, ·34 and ·35, whose κ
    and λ are classes of classes even then; these four hold for a κ and a λ that `ClsExpr` builds. α in ✱53·18 and γ in
    ✱53·62 and ·621 are classes of classes too, and have no condition. PM/Star50.lean says what holds at higher types.
  - Without its condition none of the 28 is a theorem for every Lean function (the counter-models at the end, one for
    each letter). The other 25 ask nothing of their letters: a hypothesis or each member of an equivalence asserts what
    is wanted, or only the members of the class count.

  Scope, as in PM/Star51.lean: a description has the smallest printed proposition around it as its scope, once for
  each time it is printed, and of several the one written first has the larger scope. In ι'ι'x, ι'R'x and ῐ'R⃗'y the
  inner description has the scope of ✱30·02 (`QF.symFnVia`). p'κ, s'κ, ṗ'λ and ṡ'λ are macros (✱40·01, ·02, ✱41·01,
  ·02) and so are not descriptions. A chain is the product of its links, grouped from the left. In ✱53·612, ·613, ·63
  and ·631 the description in ᗡ'R ≠ V or D'R ≠ V has the whole inequality as its scope, as in ✱51·21, so the hypothesis
  asserts that some φ! gives R. With the scope inside the negation a condition on R would be needed.

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed. In statements the transcription has a stray ι' in ✱53·04,
  "cap" for the sign ∩̇ in ✱53·16, ⊂ for the first ⊃ in ✱53·25, → for the second arrow in ✱53·6 and ᗡ'R for D'R in the
  conclusion of ✱53·613; in the hints of ✱53·33 and ✱53·34 a star for the point; in the remark after ✱53·12 p'κ for ṗ'κ;
  and in Dem.s no "). β" after (∃β in ✱53·02, ῐ''ι'α for ῐ''ι''α in ✱53·222, x ∈ α ⊃ x . for x ∈ α . ⊃ₓ . in ✱53·231,
  ι'λ for s'λ in ✱53·35, and in ✱53·6 no star before 24·13 and no bracket before ∃x. No slip was found in the print. The
  second edition changes no statement (1925, pp. 353–358). The authors' published lists have no entry for these pages.

  The ledger `data/star53_ledger.json` has a row for each proof of a numbered proposition, which compares its citations
  with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps.
  Names: `q53_1` is ✱53·1, and so on. PM's λ is `lam`, and PM's relation S is `T`, `S` being the system of rules.
-/
namespace PM
open QF
open Arg (Sym)

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## ✱53·01 to ✱53·18 -/

/-- ✱53·01 for the class ŷ(y = α) that ι'α is. -/
theorem qproductUnit [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (pʻ(symUnit α) =ₖ α) :=
  qsymEqI (qgivenProduct _) hα fun φ =>
    let x := Arg.app (V := V) k φ
    calc (x ∈ₖ pʻ(symUnit α))
        ≡ symAll (fun β => imp (β ∈ₖ symUnit α) (x ∈ₖ β)) := qproductAt _ φ         -- ✱40·1
      _ ≡ symAll (fun β => imp (β =ₖ α) (x ∈ₖ β)) :=
          q10_11_271 fun _ => QThm.mp (qmemUnit _ α) (QL.t4_84 _ _ _)              -- [✱51·15]
      _ ≡ (x ∈ₖ α) := QThm.mp hα (qsym13_191Under (qextMemCls x) (QL.t2_08 _))      -- [✱13·191]
/-- ✱53·02 likewise. -/
theorem qsumUnit [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (sʻ(symUnit α) =ₖ α) :=
  qsymEqI (qgivenSum _) hα fun φ =>
    let x := Arg.app (V := V) k φ
    calc (x ∈ₖ sʻ(symUnit α))
        ≡ symEx (fun β => QF.and (β ∈ₖ symUnit α) (x ∈ₖ β)) := q40_11 _ x           -- ✱40·11
      _ ≡ symEx (fun β => QF.and (β =ₖ α) (x ∈ₖ β)) := q10_11_281 fun _ => qandCongrL _ (qmemUnit _ α)  -- [✱51·15]
      _ ≡ (x ∈ₖ α) := QThm.mp hα (qsym13_195Under (qextMemCls x) (QL.t2_08 _))      -- [✱13·195]
/-- ✱53·03 likewise, -/
theorem qRProductUnit [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (ṗʻ(symUnit R) =ₖ R) :=
  qsymEqRI (qgivenRProduct _) hR fun φ θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) l θ
    calc symHolds x (ṗʻ(symUnit R)) y
        ≡ symAll (fun T => imp (T ∈ₖ symUnit R) (symHolds x T y)) := qRProductAt _ φ θ  -- ✱41·1
      _ ≡ symAll (fun T => imp (T =ₖ R) (symHolds x T y)) :=
          q10_11_271 fun _ => QThm.mp (qmemUnit _ R) (QL.t4_84 _ _ _)              -- [✱51·15]
      _ ≡ symHolds x R y := QThm.mp hR (qsym13_191Under (qextHoldsAny x y) (QL.t2_08 _))  -- [✱13·191]
/-- and ✱53·04. -/
theorem qRSumUnit [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (ṡʻ(symUnit R) =ₖ R) :=
  qsymEqRI (qgivenRSum _) hR fun φ θ =>
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) l θ
    calc symHolds x (ṡʻ(symUnit R)) y
        ≡ symEx (fun T => QF.and (T ∈ₖ symUnit R) (symHolds x T y)) := q41_11 _ x y  -- ✱41·11
      _ ≡ symEx (fun T => QF.and (T =ₖ R) (symHolds x T y)) :=
          q10_11_281 fun _ => qandCongrL _ (qmemUnit _ R)                         -- [✱51·15]
      _ ≡ symHolds x R y := QThm.mp hR (qsym13_195Under (qextHoldsAny x y) (QL.t2_08 _))  -- [✱13·195]

/-- ✱53·01 `⊢ . p'ι'α = α`. PM's Dem., line by line, for the class ŷ(y = α) that ι'α is (`qproductUnit`), which is
    then put for the description. α has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star53_01_without_given`). -/
theorem q53_01 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (ιₖ ʻₖ α) fun κ => pʻκ =ₖ α) := (qrelIota.is hα).eqL qproductCongr (qproductUnit hα)

/-- ✱53·02 `⊢ . s'ι'α = α`. PM's Dem., line by line, for the class (`qsumUnit`). α has the premise of ✱53·01
    (`not_qthm_star53_02_without_given`). -/
theorem q53_02 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (ιₖ ʻₖ α) fun κ => sʻκ =ₖ α) := (qrelIota.is hα).eqL qsumCongr (qsumUnit hα)

/-- ✱53·03 `⊢ . ṗ'ι'R = R` [Proof as in ✱53·01] With ✱41·1 for ✱40·1, for the class (`qRProductUnit`). R has the
    premise that some φ! gives it, which PM does not print (`not_qthm_star53_03_without_given`). -/
theorem q53_03 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (ιₖ ʻₖ R) fun lam => ṗʻlam =ₖ R) := (qrelIota.is hR).eqL qkfunRProduct.2 (qRProductUnit hR)

/-- ✱53·04 `⊢ . ṡ'ι'R = R` [Proof as in ✱53·02] With ✱41·11 for ✱40·11, for the class (`qRSumUnit`). R has the premise
    of ✱53·03 (`not_qthm_star53_04_without_given`). -/
theorem q53_04 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (ιₖ ʻₖ R) fun lam => ṡʻlam =ₖ R) := (qrelIota.is hR).eqL qkfunRSum.2 (qRSumUnit hR)

/-- ✱53·14 for the class that ι'α is. -/
theorem qproductAdd [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (pʻ(κ ∪ₖ symUnit α) =ₖ pʻκ ∩ₖ α) :=
  qsymEqTrans (q40_18 κ _) ((qmapInterR (pʻκ)).put (qproductUnit hα))               -- ✱40·18 [✱53·01]
/-- ✱53·15 likewise. -/
theorem qsumAdd [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (sʻ(κ ∪ₖ symUnit α) =ₖ sʻκ ∪ₖ α) :=
  qsymEqTrans (qsymEqSymm (q40_171 κ _)) ((qmapUnionR (sʻκ)).put (qsumUnit hα))     -- ✱40·171 [✱53·02]
/-- ✱53·16 likewise, -/
theorem qRProductAdd [Reducibility S] (lam : Sym V (.cls (.rel k l))) {R : Sym V (.rel k l)}
    (hR : QThm S (symGiven R)) : QThm S (ṗʻ(lam ∪ₖ symUnit R) =ₖ ṗʻlam ∩̇ₖ R) :=
  qsymEqTrans (q41_18 lam _) ((qmapRInterR (ṗʻlam)).put (qRProductUnit hR))         -- ✱41·18 [✱53·03]
/-- and ✱53·17. -/
theorem qRSumAdd [Reducibility S] (lam : Sym V (.cls (.rel k l))) {R : Sym V (.rel k l)}
    (hR : QThm S (symGiven R)) : QThm S (ṡʻ(lam ∪ₖ symUnit R) =ₖ ṡʻlam ⊍ₖ R) :=
  qsymEqTrans (qsymEqSymm (q41_171 lam _)) ((qmapRUnionR (ṡʻlam)).put (qRSumUnit hR))  -- ✱41·171 [✱53·04]
/-- ✱53·11 for the classes that ι'α and ι'β are. -/
theorem qsumCouple [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (sʻ(symUnit α ∪ₖ symUnit β) =ₖ α ∪ₖ β) :=
  qsymEqTrans (qsumAdd _ hβ) ((qmapUnionL β).put (qsumUnit hα))

/-- ✱53·1 `⊢ . p'(ι'α ∪ ι'β) = α ∩ β`. PM's Dem., line by line, for the classes that ι'α and ι'β are. α and β have the
    premise of ✱53·01 (`not_qthm_star53_1_without_given_alpha`, `not_qthm_star53_1_without_given_beta`). -/
theorem q53_1 [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (symDesc (ιₖ ʻₖ α) fun κ => symDesc (ιₖ ʻₖ β) fun μ => pʻ(κ ∪ₖ μ) =ₖ α ∩ₖ β) :=
  QThm.mp (qsymEqTrans (qproductAdd _ hβ) ((qmapInterL β).put (qproductUnit hα)))
    (qiffMpr (qiotaUnion hα hβ (KMap.ext qproductCongr (Kind.ext_eqL (Arg.isKind (.cls k)) (α ∩ₖ β)))))

/-- ✱53·11 `⊢ . s'(ι'α ∪ ι'β) = α ∪ β`. PM's Dem., line by line, for the classes (`qsumCouple`). α and β have the
    premise of ✱53·01 (`not_qthm_star53_11_without_given_alpha`, `not_qthm_star53_11_without_given_beta`). -/
theorem q53_11 [Reducibility S] {α β : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hβ : QThm S (symGiven β)) :
    QThm S (symDesc (ιₖ ʻₖ α) fun κ => symDesc (ιₖ ʻₖ β) fun μ => sʻ(κ ∪ₖ μ) =ₖ α ∪ₖ β) :=
  QThm.mp (qsumCouple hα hβ)
    (qiffMpr (qiotaUnion hα hβ (KMap.ext qsumCongr (Kind.ext_eqL (Arg.isKind (.cls k)) (α ∪ₖ β)))))

/-- ✱53·12 `⊢ . ṗ'(ι'R ∪ ι'S) = R ∩̇ S` [✱41·18 . ✱53·03] PM's S is `T`. R and S have the premise of ✱53·03
    (`not_qthm_star53_12_without_given_R`, `not_qthm_star53_12_without_given_S`). -/
theorem q53_12 [Reducibility S] {R T : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (hT : QThm S (symGiven T)) :
    QThm S (symDesc (ιₖ ʻₖ R) fun lam => symDesc (ιₖ ʻₖ T) fun μ => ṗʻ(lam ∪ₖ μ) =ₖ R ∩̇ₖ T) :=
  QThm.mp (qsymEqTrans (qRProductAdd _ hT) ((qmapRInterL T).put (qRProductUnit hR)))
    (qiffMpr (qiotaUnion hR hT (KMap.ext qkfunRProduct.2 (Kind.ext_eqL (Arg.isKind (.rel k l)) (R ∩̇ₖ T)))))

/-- ✱53·13 `⊢ . ṡ'(ι'R ∪ ι'S) = R ⊍ S` [✱41·171 . ✱53·04] PM's S is `T`. R and S have the premise of ✱53·03
    (`not_qthm_star53_13_without_given_R`, `not_qthm_star53_13_without_given_S`). -/
theorem q53_13 [Reducibility S] {R T : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (hT : QThm S (symGiven T)) :
    QThm S (symDesc (ιₖ ʻₖ R) fun lam => symDesc (ιₖ ʻₖ T) fun μ => ṡʻ(lam ∪ₖ μ) =ₖ R ⊍ₖ T) :=
  QThm.mp (qsymEqTrans (qRSumAdd _ hT) ((qmapRUnionL T).put (qRSumUnit hR)))
    (qiffMpr (qiotaUnion hR hT (KMap.ext qkfunRSum.2 (Kind.ext_eqL (Arg.isKind (.rel k l)) (R ⊍ₖ T)))))

/-- ✱53·14 `⊢ . p'(κ ∪ ι'α) = p'κ ∩ α`. PM's Dem., line by line, for the class (`qproductAdd`). α has the premise of
    ✱53·01 (`not_qthm_star53_14_without_given`). Nothing is asked of κ. -/
theorem q53_14 [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (ιₖ ʻₖ α) fun μ => pʻ(κ ∪ₖ μ) =ₖ pʻκ ∩ₖ α) :=
  (qrelIota.is hα).eqL (KMap.comp qproductCongr (qmapUnionR κ)) (qproductAdd κ hα)

/-- ✱53·15 `⊢ . s'(κ ∪ ι'α) = s'κ ∪ α` [Proof as in ✱53·14] With ✱40·171 and ✱53·02 (`qsumAdd`). α has the premise of
    ✱53·01 (`not_qthm_star53_15_without_given`). -/
theorem q53_15 [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDesc (ιₖ ʻₖ α) fun μ => sʻ(κ ∪ₖ μ) =ₖ sʻκ ∪ₖ α) :=
  (qrelIota.is hα).eqL (KMap.comp qsumCongr (qmapUnionR κ)) (qsumAdd κ hα)

/-- ✱53·16 `⊢ . ṗ'(λ ∪ ι'R) = ṗ'λ ∩̇ R` [Proof as in ✱53·14] With ✱41·18 and ✱53·03 (`qRProductAdd`). R has the
    premise of ✱53·03 (`not_qthm_star53_16_without_given`). -/
theorem q53_16 [Reducibility S] (lam : Sym V (.cls (.rel k l))) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (ιₖ ʻₖ R) fun μ => ṗʻ(lam ∪ₖ μ) =ₖ ṗʻlam ∩̇ₖ R) :=
  (qrelIota.is hR).eqL (KMap.comp qkfunRProduct.2 (qmapUnionR lam)) (qRProductAdd lam hR)

/-- ✱53·17 `⊢ . ṡ'(λ ∪ ι'R) = ṡ'λ ⊍ R` [Proof as in ✱53·14] With ✱41·171 and ✱53·04 (`qRSumAdd`). R has the premise of
    ✱53·03 (`not_qthm_star53_17_without_given`). -/
theorem q53_17 [Reducibility S] (lam : Sym V (.cls (.rel k l))) {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (ιₖ ʻₖ R) fun μ => ṡʻ(lam ∪ₖ μ) =ₖ ṡʻlam ⊍ₖ R) :=
  (qrelIota.is hR).eqL (KMap.comp qkfunRSum.2 (qmapUnionR lam)) (qRSumAdd lam hR)

/-- `x ∈ α . ⊃ . (α − ι'x) ∪ ι'x = α` for the class that ι'x is, at an x that a predicative function gives (✱51·221). -/
theorem qtakePut [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (imp (x ∈ₖ α) ((α −ₖ symUnit x) ∪ₖ symUnit x =ₖ α)) :=
  have i := qrelIota.is hx
  have e := Kind.ext_eqL (Arg.isKind (S := S) (.cls k)) α
  qsyl (qiffMp (q51_221 x α)) (qiffMp (i.at2 i (G := fun β γ => (α −ₖ β) ∪ₖ γ =ₖ α)
    (fun γ => (KMap.comp (qmapUnionL γ) (qmapDiffR α)).ext e) fun _ => (qmapUnionR _).ext e))
/-- `x ∼∈ α . ⊃ : y ∈ α − ι'x . ≡ . y ∈ α`, likewise, for the y that φ! gives: what ✱51·222 says of the members. -/
theorem qdiffAt [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) (φ : V k.ty) :
    QThm S (imp (x ∼∈ₖ α) (iff (Arg.app k φ ∈ₖ α −ₖ symUnit x) (Arg.app k φ ∈ₖ α))) :=
  qimpIffTransL (qsym22_32 α (symUnit x) _) (qimpIffSymm (qsyl (qsyl
    (qiffMp (qiffTrans (QThm.mp hx (qunitNull (QL.t2_08 _) α)) (qiffTrans (qnullComm _ _) (qsym24_39 α (symUnit x)))))
      (q10_1 (fun φ => imp (Arg.app k φ ∈ₖ α) (Arg.app k φ ∼∈ₖ symUnit x)) φ))   -- ✱51·211.✱24·39
    (qiffMp (QL.t4_71 _ _))))

/-- ✱53·18 for the class that ι'Λ is. -/
theorem qsumDiffNull [Reducibility S] (α : Sym V (.cls (.cls k))) : QThm S (sʻ(α −ₖ symUnit Λₖ) =ₖ sʻα) :=
  have h1 : QThm S (imp (Λₖ ∈ₖ α) (sʻ(α −ₖ symUnit Λₖ) =ₖ sʻα)) :=
    qsyl (qtakePut qgivenNull α) (qsyl (qsumCongr _ _)                             -- ✱51·221
      (qiffMp (QThm.mp (qsymEqTrans (qsumAdd (α −ₖ symUnit Λₖ) qgivenNull) (qsym24_24 (qgivenSum _)))
        ((Arg.isKind (.cls k)).congrL _ _ (sʻα)))))                                -- [✱53·15] [✱24·24] (1)
  have h2 : QThm S (imp (Λₖ ∼∈ₖ α) (sʻ(α −ₖ symUnit Λₖ) =ₖ sʻα)) :=
    qsymEqH (qgivenSum _) (qgivenSum _) fun φ => qimpIffTransL (q40_11 _ (Arg.app k φ)) (qimpIffTransR
      (Kind.qimpEx fun θ => qsyl (qdiffAt qgivenNull α θ) (QL.t4_36 _ _ _)) (qiffSymm (q40_11 α (Arg.app k φ))))  -- (2)
  QThm.mp (qandI h1 h2) (qiffMp (QL.t4_83 _ _))                                    -- (1).(2)

/-- ✱53·18 `⊢ . s'(α − ι'Λ) = s'α`. PM's Dem., for the class that ι'Λ is (`qsumDiffNull`); α is a class of classes. In
    line (2) PM has α − ι'Λ = α by ✱51·222, which would ask that some φ! gives α. Here the two classes are only shown
    to have the same members, by the lines of ✱51·211 and ✱24·39, and that is enough for their sums. So nothing is
    asked of α. -/
theorem q53_18 [Reducibility S] (α : Sym V (.cls (.cls k))) :
    QThm S (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => sʻ(α −ₖ μ) =ₖ sʻα) :=
  (qrelIota.is qgivenNull).eqL (KMap.comp qsumCongr (qmapDiffR α)) (qsumDiffNull α)

/-- ✱53·181 `⊢ . ṡ'(λ − ι'Λ̇) = ṡ'λ` [Proof as in ✱53·18] With ✱53·17 for ✱53·15 and ✱25·24 for ✱24·24; line (2) as
    there. -/
theorem q53_181 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ => ṡʻ(lam −ₖ μ) =ₖ ṡʻlam) :=
  have h1 : QThm S (imp (Λ̇ₖ ∈ₖ lam) (ṡʻ(lam −ₖ symUnit Λ̇ₖ) =ₖ ṡʻlam)) :=
    qsyl (qtakePut qgivenRNull lam) (qsyl (qkfunRSum.2 _ _)                        -- ✱51·221
      (qiffMp (QThm.mp (qsymEqTrans (qRSumAdd (lam −ₖ symUnit Λ̇ₖ) qgivenRNull) (qsym25_24 (qgivenRSum _)))
        ((Arg.isKind (.rel k l)).congrL _ _ (ṡʻlam)))))                            -- [✱53·17] [✱25·24] (1)
  have h2 : QThm S (imp (Λ̇ₖ ∼∈ₖ lam) (ṡʻ(lam −ₖ symUnit Λ̇ₖ) =ₖ ṡʻlam)) :=
    qsymEqRH (qgivenRSum _) (qgivenRSum _) fun φ θ => qimpIffTransL (q41_11 _ (Arg.app k φ) (Arg.app l θ))
      (qimpIffTransR (Kind.qimpEx fun ρ => qsyl (qdiffAt qgivenRNull lam ρ) (QL.t4_36 _ _ _))
        (qiffSymm (q41_11 lam (Arg.app k φ) (Arg.app l θ))))                       -- (2)
  (qrelIota.is qgivenRNull).eqL (KMap.comp qkfunRSum.2 (qmapDiffR lam))
    (QThm.mp (qandI h1 h2) (qiffMp (QL.t4_83 _ _)))                                -- (1).(2)

/-! ## ✱53·2 to ✱53·25 -/

/-- ✱53·2 `⊢ : κ ∈ 1 . ⊃ . ῐ'κ = p'κ = s'κ`. PM's Dem., line by line; that ῐ'κ has exactly the same members as p'κ
    gives the identity because E!ῐ'κ (✱52·15). The chain is the product of its two links. -/
theorem q53_2 [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (imp (κ ∈ₖ 𝟏ₖ) (QF.and (symDesc (ιₖ̆ₖ ʻₖ κ) fun α => α =ₖ pʻκ) (pʻκ =ₖ sʻκ))) :=
  have h := fun φ : V k.ty => q52_601 (S := S) (qextMemCls (Arg.app k φ)) κ       -- ✱52·601 (1)
  qcomp (qdescEqMem (qgivenProduct κ) (qiffMp (q52_15 κ)) fun φ => qimpIffTransR (qsyl (h φ) (QL.t3_26 _ _))
      (qiffSymm (qproductAt κ φ)))                                                -- (1).✱40·1
    (qsymEqH (qgivenProduct κ) (qgivenSum κ) fun φ => qimpIffTransL (qproductAt κ φ) (qimpIffTransR
      (qsyl (h φ) (QL.t3_27 _ _)) (qiffSymm (q40_11 κ (Arg.app k φ)))))            -- (1).✱40·1·11

/-- ✱53·21 `⊢ : λ ∈ 1 . ⊃ . ῐ'λ = ṗ'λ = ṡ'λ` [Similar proof] With ✱41·1·11 for ✱40·1·11. -/
theorem q53_21 [Reducibility S] (lam : Sym V (.cls (.rel k l))) :
    QThm S (imp (lam ∈ₖ 𝟏ₖ) (QF.and (symDesc (ιₖ̆ₖ ʻₖ lam) fun R => R =ₖ ṗʻlam) (ṗʻlam =ₖ ṡʻlam))) :=
  have h := fun (φ : V k.ty) (θ : V l.ty) => q52_601 (S := S) (qextHoldsAny (Arg.app k φ) (Arg.app l θ)) lam
                                                                                  -- ✱52·601 (1)
  qcomp (qdescEqHolds (qgivenRProduct lam) (qiffMp (q52_15 lam)) fun φ θ => qimpIffTransR
      (qsyl (h φ θ) (QL.t3_26 _ _)) (qiffSymm (qRProductAt lam φ θ)))              -- (1).✱41·1
    (qsymEqRH (qgivenRProduct lam) (qgivenRSum lam) fun φ θ => qimpIffTransL (qRProductAt lam φ θ) (qimpIffTransR
      (qsyl (h φ θ) (QL.t3_27 _ _)) (qiffSymm (q41_11 lam (Arg.app k φ) (Arg.app l θ)))))  -- (1).✱41·1·11

/-- ✱53·22 `⊢ . s'ι''α = α`. PM's Dem.; its first two lines are ✱40·4 for ι, which belongs to a function. α has the
    premise of ✱53·01 (`not_qthm_star53_22_without_given`). -/
theorem q53_22 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (sʻ(ιₖ ʻʻₖ α) =ₖ α) :=
  qsymEqI (qgivenSum _) hα fun φ =>
    let x := Arg.app (V := V) k φ
    calc (x ∈ₖ sʻ(ιₖ ʻʻₖ α))
        ≡ symEx (fun y => QF.and (y ∈ₖ α) (x ∈ₖ symUnit y)) := qrelIota.sumAt α φ   -- ✱40·11 [✱37·64.✱51·12]
      _ ≡ symEx (fun y => QF.and (y ∈ₖ α) (x =ₖ y)) := q10_11_281 fun _ => qandCongrR _ (qmemUnit x _)  -- [✱51·15]
      _ ≡ (x ∈ₖ α) := qexSame (qextMem α) φ                                        -- [✱13·195]

/-- ✱53·221 for the classes that ι'x, ι'y, ι'ι'x and ι'ι'y are. -/
theorem qimgCouple [Reducibility S] {R : Sym V (.rel m k)} {F : Sym V k → Sym V m} (h : KRel S R F) {x y : Sym V k}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (R ʻʻₖ (symUnit x ∪ₖ symUnit y) =ₖ symUnit (F x) ∪ₖ symUnit (F y)) :=
  qsymEqI (qsymGivenImg _ _) (qgivenUnion _ _) fun φ =>
    let α := Arg.app (V := V) m φ
    calc (α ∈ₖ R ʻʻₖ (symUnit x ∪ₖ symUnit y))
        ≡ symEx (fun z => QF.and (z ∈ₖ symUnit x ∪ₖ symUnit y) (α =ₖ F z)) := h.mem α _
      _ ≡ .or (α =ₖ F x) (α =ₖ F y) := QThm.mp hx (qcoupleEx (ψ := fun z => α =ₖ F z)
          (h.1.ext (Kind.ext_eqR (Arg.isKind m) α)) (QL.t2_08 _) (qput hy))
      _ ≡ (α ∈ₖ symUnit (F x) ∪ₖ symUnit (F y)) := qiffSymm (qmemCouple α _ _)
/-- ι'ι'x, a description with ι'x in it (✱30·02), is ẑ{z = ŷ(y = x)}. -/
theorem qiotaIota [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    KIs S (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ x)) (symUnit (symUnit x)) := qrelIota.via1 (qrelIota.is hx)

/-- ✱53·221 `⊢ . ι''(ι'x ∪ ι'y) = ι'ι'x ∪ ι'ι'y`. PM's Dem.; its first two lines are ✱38·13 for ι, which belongs to a
    function (`qimgCouple`). In ι'ι'x the inner description has the scope of ✱30·02. x and y have the premise that
    some φ! gives them, which PM does not print (`not_qthm_star53_221_without_given_x`,
    `not_qthm_star53_221_without_given_y`). -/
theorem q53_221 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β =>
      symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ x)) fun γ => symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ y)) fun δ =>
        ιₖ ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  QThm.mp (qimgCouple qrelIota hx hy) (qiffMpr (qiffTrans
    (qiotaUnion hx hy (G := fun P => symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ x)) fun γ =>
        symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ y)) fun δ => ιₖ ʻʻₖ P =ₖ γ ∪ₖ δ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qmapImg ιₖ).ext (Kind.ext_eqL hC _)))
    ((qiotaIota hx).at2 (qiotaIota hy) (G := fun γ δ => ιₖ ʻʻₖ (symUnit x ∪ₖ symUnit y) =ₖ γ ∪ₖ δ)
      (fun δ => (qmapUnionL δ).ext (Kind.ext_eqR hC _)) fun γ => (qmapUnionR γ).ext (Kind.ext_eqR hC _))))

/-- ῐ''ι''α = α, for an α that a predicative function gives. -/
theorem qconvImgIota [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (ιₖ̆ₖ ʻʻₖ ιₖ ʻʻₖ α =ₖ α) :=
  qsymEqI (qsymGivenImg _ _) hα fun φ =>
    let x := Arg.app (V := V) k φ
    calc (x ∈ₖ ιₖ̆ₖ ʻʻₖ ιₖ ʻʻₖ α)
        ≡ symEx (fun β => QF.and (β ∈ₖ ιₖ ʻʻₖ α) (symHolds x ιₖ̆ₖ β)) := qsym37_1 _ _ x
      _ ≡ symEx (fun y => QF.and (y ∈ₖ α) (symHolds x ιₖ̆ₖ (symUnit y))) := qrelIota.exImg α (qextHoldsR ιₖ̆ₖ x)
      _ ≡ symEx (fun y => QF.and (y ∈ₖ α) (x =ₖ y)) := q10_11_281 fun θ => qandCongrR _ (qiffTrans
          (qsym31_11 ιₖ (symUnit (Arg.app k θ)) x) (qiffTrans (qrelIota.val _ ((Arg.isKind k).red_p φ))
            (qiffTrans (QThm.mp ((Arg.isKind k).red_p θ) (qunitEq (QL.t2_08 _))) (qsym13_16 _ _))))  -- [✱51·511]
      _ ≡ (x ∈ₖ α) := qexSame (qextMem α) φ                                        -- [✱13·195]

/-- ✱53·222 `⊢ : κ = ι''α . ⊃ . α = ῐ''κ`. PM's Dem., with ✱37·1 and ✱37·64 where it has ✱37·67; and x = ῐ'ι'y is had
    as xῐ(ι'y), by the lines of ✱51·511. α has the premise of ✱53·01, since the hypothesis does not assert it
    (`not_qthm_star53_222_without_given`). -/
theorem q53_222 [Reducibility S] (κ : Sym V (.cls (.cls k))) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (imp (κ =ₖ ιₖ ʻʻₖ α) (α =ₖ ιₖ̆ₖ ʻʻₖ κ)) :=
  qsyl (qmapImg ιₖ̆ₖ κ _) (qsyl (qiffMp (QThm.mp (qconvImgIota hα) ((Arg.isKind (.cls k)).congrR _ _ _)))
    ((Arg.isKind (.cls k)).symm _ _))

/-- `α ∈ 1 . ⊃ : x ∈ α . ≡ . xῐα` -/
theorem qoneConv [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (iff (x ∈ₖ α) (symHolds x ιₖ̆ₖ α))) :=
  qimpIffTransR (qsyl (q52_6 α x) (QL.t4_22 _ _ _)) (QThm.mp (q51_51 α x) (QL.t3_27 _ _))  -- ✱52·6.✱51·51

/-- ✱53·23 `⊢ : κ ⊂ 1 . ⊃ . s'κ = ῐ''κ`. PM goes from κ ⊂ 1 to (∃α) . κ = ι''α by ✱52·31, which asks that some φ!
    gives κ, and then by ✱53·22·222. Here the members are compared: for an α ∈ 1, x ∈ α . ≡ . xῐα, by ✱52·6 and ✱51·51
    (`qoneConv`). So nothing is asked of κ. -/
theorem q53_23 [Reducibility S] (κ : Sym V (.cls (.cls k))) : QThm S (imp (κ ⊂ₖ 𝟏ₖ) (sʻκ =ₖ ιₖ̆ₖ ʻʻₖ κ)) :=
  qsymEqH (qgivenSum _) (qsymGivenImg _ _) fun φ => qimpIffTransL (q40_11 κ (Arg.app k φ)) (qimpIffTransR
    (Kind.qimpEx fun θ => qsyl (qimpImpTransR (q10_1 (fun θ => imp (Arg.app (.cls k) θ ∈ₖ κ) (Arg.app (.cls k) θ ∈ₖ 𝟏ₖ))
        θ) (qoneConv _ (Arg.app k φ))) (qiffMp (QL.t5_32 _ _ _))) (qiffSymm (qsym37_1 _ κ _)))

/-- ✱53·231 `⊢ :. x ∈ α . ⊃_x . x = y : ≡ : α = Λ . ∨ . α = ι'y`. PM's Dem., line by line. α has the premise of
    ✱53·01, for the implication from left to right (`not_qthm_star53_231_without_given`). Nothing is asked of y. -/
theorem q53_231 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (y : Sym V k) :
    QThm S (iff (symAll fun x => imp (x ∈ₖ α) (x =ₖ y))
      (.or (α =ₖ Λₖ) (symDesc (ιₖ ʻₖ y) fun β => α =ₖ β))) :=
  let P : QF V := symAll fun x => imp (x ∈ₖ α) (x =ₖ y)
  have h1 : QThm S (iff (QF.and P (∃!ₖ α)) (symDesc (ιₖ ʻₖ y) fun β => α =ₖ β)) :=
    qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp (q51_141 α y) (QL.t3_26 _ _)))      -- ✱51·141 (1)
  have h2 : QThm S (iff (QF.and P (.neg (∃!ₖ α))) (α =ₖ Λₖ)) :=
    qiffTrans (qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp (q10_53 _ _) (qiffMp (QL.t4_71 _ _)))))  -- ✱10·53 [✱4·71]
      (QThm.mp hα (qsym24_51Under (QL.t2_08 _)))                                  -- [✱24·51] (2)
  qiffTrans (QL.t4_42 P (∃!ₖ α)) (qiffTrans (qorIffCongr h1 h2) (QL.t4_31 _ _))     -- (1).(2).✱4·42·39

/-- s'κ = Λ . ≡ : α ∈ κ . ⊃_α . α = Λ, the lines of ✱53·24 before its last; nothing is asked of κ. -/
theorem qsumNull [Reducibility S] (κ : Sym V (.cls (.cls k))) :
    QThm S (iff (sʻκ =ₖ Λₖ) (symAll fun α => imp (α ∈ₖ κ) (α =ₖ Λₖ))) :=
  calc (sʻκ =ₖ Λₖ)
      ≡ symAll (fun x => .neg (symEx fun α => QF.and (x ∈ₖ α) (α ∈ₖ κ))) :=
        qiffTrans (qiffSymm (qsym24_15 (qgivenSum κ))) (q10_11_271 fun _ => qiffNeg (qiffTrans (q40_11 κ _)
          (q10_11_281 fun _ => QL.t4_3 _ _)))                                     -- ✱24·15.✱40·11
    _ ≡ symAll (fun x => symAll fun α => imp (x ∈ₖ α) (α ∼∈ₖ κ)) := q10_11_271 fun _ => q10_51 _ _  -- [✱10·51]
    _ ≡ symAll (fun α => imp (∃!ₖ α) (α ∼∈ₖ κ)) :=
        qiffTrans (q11_2 _) (q10_11_271 fun _ => q10_23 _ _)                      -- [✱11·2.✱10·23]
    _ ≡ symAll (fun α => imp (α ≠ₖ Λₖ) (α ∼∈ₖ κ)) := q10_11_271 fun φ => QThm.mp
        (QThm.mp ((Arg.isKind (.cls k)).red_p φ) (qsym24_54Under (QL.t2_08 _))) (QL.t4_84 _ _ _)  -- [✱24·54]
    _ ≡ symAll (fun α => imp (α ∈ₖ κ) (α =ₖ Λₖ)) := q10_11_271 fun _ => qiffSymm (QL.t4_1 _ _)  -- [Transp]

/-- ✱53·24 `⊢ :. s'κ = Λ . ≡ : κ = Λ ∩ Cls . ∨ . κ = ι'Λ`. PM's Dem., line by line; the lines before the last are
    `qsumNull`. "Λ ∩ Cls" is the Λ of the type of κ, as PM says (p. 371): Cls is `QF.symCls` (✱20·03), and Λ ∩ Cls =
    Λ. κ has the premise that some φ! gives it, which PM does not print, for the implication from left to right
    (`not_qthm_star53_24_without_given`). -/
theorem q53_24 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (sʻκ =ₖ Λₖ) (.or (κ =ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => κ =ₖ μ))) :=
  qiffTrans (qsumNull κ) (qiffTrans (q53_231 hκ Λₖ) (qorIffCongr                    -- [✱53·231]
    (qiffSymm (QThm.mp (qinterCls qgivenNull) ((Arg.isKind (.cls (.cls k))).congrR _ _ κ))) (QL.t4_2 _)))

/-- ✱53·25 `⊢ :. s'κ ∩ s'λ = Λ . ⊃ : κ ∩ λ = Λ ∩ Cls . ∨ . κ ∩ λ = ι'Λ`. PM's Dem., line by line. Nothing is asked of
    κ and λ, since some φ! gives κ ∩ λ whatever they are. -/
theorem q53_25 [Reducibility S] (κ lam : Sym V (.cls (.cls k))) :
    QThm S (imp (sʻκ ∩ₖ sʻlam =ₖ Λₖ) (.or (κ ∩ₖ lam =ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ)
      (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => κ ∩ₖ lam =ₖ μ))) :=
  qsyl (qsyl (qmpIff (qput (q40_181 κ lam)) (qextSubR (sʻ(κ ∩ₖ lam)) _ _)) (qiffMpr (qsym24_13 (qgivenSum _))))
    (qiffMp (q53_24 (qgivenInter κ lam)))                                         -- ✱40·181 [✱53·24]

/-! ## ✱53·3 to ✱53·4 -/

/-- ✱53·3 for the class ŷ(yRx) that R⃗'x is, and for any x: `E!R'x . ≡ . ŷ(yRx) ∈ 1`. -/
theorem qreferentsOne [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l) :
    QThm S (iff (symE (R ʻₖ x)) (symRefCls R x ∈ₖ 𝟏ₖ)) :=
  calc symE (R ʻₖ x)
      ≡ symEx (fun b => symAll fun y => iff (symHolds y R x) (y =ₖ b)) := QL.t4_2 _  -- ✱30·2
    _ ≡ symEx (fun b => symAll fun y => iff (y ∈ₖ symRefCls R x) (y =ₖ b)) := q10_11_281 fun _ =>
        q10_11_271 fun _ => qiffIffCongr (qiffSymm (qmemReferents R _ x)) (QL.t4_2 _)  -- [✱32·18]
    _ ≡ (symRefCls R x ∈ₖ 𝟏ₖ) := qiffSymm (q52_11 _)                               -- [✱51·15.✱20·31.✱52·1]

/-- ✱53·3 `⊢ : E!R'x . ≡ . R⃗'x ∈ 1`. PM's Dem. for the class ŷ(yRx) that R⃗'x is (`qreferentsOne`), its last three
    steps being ✱52·11. Nothing is asked of x: each member asserts that some φ! gives it. -/
theorem q53_3 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l) :
    QThm S (iff (symE (R ʻₖ x)) (symDesc (R⃗ₖ ʻₖ x) fun α => α ∈ₖ 𝟏ₖ)) :=
  qiffOfBoth (qfnGiven R x) (qsyl (Kind.descE _) (qfnGiven R⃗ₖ x))
    (qimpIffTransL (qreferentsOne R x) (qimpIffSymm ((qrelReferents R).atUnder (QL.t2_08 _) (qextMem 𝟏ₖ))))

/-- ✱53·301 for the classes, under H, if H implies that a predicative function gives x. -/
theorem qimgUnit [Reducibility S] {H : QF V} (R : Sym V (.rel k l)) {x : Sym V l} (hx : QThm S (imp H (symGiven x))) :
    QThm S (imp H (R ʻʻₖ symUnit x =ₖ symRefCls R x)) :=
  qsymEqH (qsymGivenImg _ _) ((qkfunReferents R).1 x) fun φ =>
    let y := Arg.app (V := V) k φ
    calc (y ∈ₖ R ʻʻₖ symUnit x)
        ≡ symEx (fun z => QF.and (z =ₖ x) (symHolds y R z)) :=
          qiffTrans (qsym37_1 R _ y) (q10_11_281 fun _ => qandCongrL _ (qmemUnit _ x))  -- ✱37·1.✱51·15
      _ ≡[H] symHolds y R x := qsym13_195Under (qextHoldsR R y) hx                 -- [✱13·195]
      _ ≡ (y ∈ₖ symRefCls R x) := qiffSymm (qmemReferents R y x)                   -- [✱32·18]

/-- ✱53·301 `⊢ . R''ι'x = R⃗'x`. PM's Dem., line by line, for the classes (`qimgUnit`). x has the premise of ✱53·221
    (`not_qthm_star53_301_without_given`). -/
theorem q53_301 [Reducibility S] (R : Sym V (.rel k l)) {x : Sym V l} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ x) fun β => R ʻʻₖ α =ₖ β) :=
  (qrelIota.is hx).eq ((qrelReferents R).is hx) (qmapImg R) .id (QThm.mp hx (qimgUnit R (QL.t2_08 _)))

/-- ✱53·302 `⊢ . R''(ι'x ∪ ι'y) = R⃗'x ∪ R⃗'y` [✱37·22 . ✱53·301] x and y have the premise of ✱53·221
    (`not_qthm_star53_302_without_given_x`, `not_qthm_star53_302_without_given_y`). -/
theorem q53_302 [Reducibility S] (R : Sym V (.rel k l)) {x y : Sym V l} (hx : QThm S (symGiven x))
    (hy : QThm S (symGiven y)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (R⃗ₖ ʻₖ x) fun γ =>
      symDesc (R⃗ₖ ʻₖ y) fun δ => R ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) :=
  have hC := Arg.isKind (S := S) (.cls k)
  have e : QThm S (R ʻʻₖ (symUnit x ∪ₖ symUnit y) =ₖ symRefCls R x ∪ₖ symRefCls R y) :=
    qsymEqTrans (qsym37_22 R _ _) (qsymEqTrans ((qmapUnionL _).put (QThm.mp hx (qimgUnit R (QL.t2_08 _))))
      ((qmapUnionR _).put (QThm.mp hy (qimgUnit R (QL.t2_08 _)))))                 -- ✱37·22.✱53·301
  QThm.mp e (qiffMpr (qiffTrans
    (qiotaUnion hx hy (G := fun P => symDesc (R⃗ₖ ʻₖ x) fun γ => symDesc (R⃗ₖ ʻₖ y) fun δ => R ʻʻₖ P =ₖ γ ∪ₖ δ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qmapImg R).ext (Kind.ext_eqL hC _)))
    (((qrelReferents R).is hx).at2 ((qrelReferents R).is hy)
      (G := fun γ δ => R ʻʻₖ (symUnit x ∪ₖ symUnit y) =ₖ γ ∪ₖ δ)
      (fun δ => (qmapUnionL δ).ext (Kind.ext_eqR hC _)) fun γ => (qmapUnionR γ).ext (Kind.ext_eqR hC _))))

section Description
variable (R : Sym V (.rel k l)) (x : Sym V l) (θ : V k.ty)
/-- What E!R'x says of b, (y) : yRx . ≡ . y = b, implies that a predicative function gives x, -/
theorem qdescGivesArg [Reducibility S] :
    QThm S (imp (symAll fun y => iff (symHolds y R x) (y =ₖ Arg.app k θ)) (symGiven x)) :=
  qsyl (q10_24 (fun θ => symAll fun y => iff (symHolds y R x) (y =ₖ Arg.app k θ)) θ) (qfnGiven R x)
/-- and that ŷ(y = b) = ŷ(yRx). -/
theorem qunitReferents [Reducibility S] :
    QThm S (imp (symAll fun y => iff (symHolds y R x) (y =ₖ Arg.app k θ)) (symUnit (Arg.app k θ) =ₖ symRefCls R x)) :=
  qsymEqH (qkfunUnit.1 _) ((qkfunReferents R).1 x) fun φ => qimpIffTransL (qmemUnit _ _) (qimpIffTransR
    (qimpIffSymm (q10_1 (fun φ => iff (symHolds (Arg.app k φ) R x) (Arg.app k φ =ₖ Arg.app k θ)) φ))
    (qiffSymm (qmemReferents R _ x)))
end Description

/-- ✱53·31 `⊢ : E!R'x . ⊃ . R''ι'x = ι'R'x = R⃗'x`. PM's Dem., line by line, for the b that R'x is. In ι'R'x the inner
    description has the scope of ✱30·02. The hypothesis asserts that some φ! gives x. -/
theorem q53_31 [Reducibility S] (R : Sym V (.rel k l)) (x : Sym V l) :
    QThm S (imp (symE (R ʻₖ x)) (QF.and
      (symDesc (ιₖ ʻₖ x) fun α => symDesc (symFnVia ιₖ (fun y => y) (R ʻₖ x)) fun β => R ʻʻₖ α =ₖ β)
      (symDesc (symFnVia ιₖ (fun y => y) (R ʻₖ x)) fun α => symDesc (R⃗ₖ ʻₖ x) fun β => α =ₖ β))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  QThm.mp (q10_11 fun θ =>
    have g := qdescGivesArg (S := S) R x θ
    have e := qunitReferents (S := S) R x θ                                       -- ✱51·11.✱14·18 [✱30·4] [✱32·13] (1)
    qcomp
      (qmprIff (qeqTransUnder (qimgUnit R g) (qsyl e (hC.symm _ _))) (qimpIffTrans     -- (1).✱53·301
        (qiotaUnder g (G := fun α => symDesc (symFnVia ιₖ (fun y => y) (R ʻₖ x)) fun β => R ʻʻₖ α =ₖ β)
          (Kind.ext_desc _ fun _ => (qmapImg R).ext (Kind.ext_eqL hC _)))
        (qrelIota.viaUnder (R ʻₖ x) θ (Kind.ext_eqR hC (R ʻʻₖ symUnit x)))))
      (qmprIff e (qimpIffTrans
        (qrelIota.viaUnder (R ʻₖ x) θ (G := fun α => symDesc (R⃗ₖ ʻₖ x) fun β => α =ₖ β)
          (Kind.ext_desc _ fun _ => Kind.ext_eqL hC _))
        ((qrelReferents R).atUnder g (Kind.ext_eqR hC (symUnit (Arg.app k θ))))))) (qiffMp (q10_23 _ _))

/-- ✱53·32 `⊢ : E!R'x . E!R'y . ⊃ . R''(ι'x ∪ ι'y) = ι'R'x ∪ ι'R'y`. PM's Dem., with the lines of ✱53·31 for the b
    that R'x is and the c that R'y is. -/
theorem q53_32 [Reducibility S] (R : Sym V (.rel k l)) (x y : Sym V l) :
    QThm S (imp (QF.and (symE (R ʻₖ x)) (symE (R ʻₖ y)))
      (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (symFnVia ιₖ (fun z => z) (R ʻₖ x)) fun γ =>
        symDesc (symFnVia ιₖ (fun z => z) (R ʻₖ y)) fun δ => R ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qEOut (QL.t3_26 _ _) fun θ => qEOut (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) fun η =>
    have px := qsyl (QL.t3_26 (QF.and (QF.and (symE (R ʻₖ x)) (symE (R ʻₖ y)))
      (symAll fun z => iff (symHolds z R x) (z =ₖ Arg.app k θ))) (symAll fun z => iff (symHolds z R y)
        (z =ₖ Arg.app k η))) (QL.t3_27 (S := S) _ _)
    have py := QL.t3_27 (S := S) (QF.and (QF.and (symE (R ʻₖ x)) (symE (R ʻₖ y)))
      (symAll fun z => iff (symHolds z R x) (z =ₖ Arg.app k θ))) (symAll fun z => iff (symHolds z R y)
        (z =ₖ Arg.app k η))
    have gx := qsyl px (qdescGivesArg R x θ)
    have gy := qsyl py (qdescGivesArg R y η)
    have ex := qeqTransUnder (qimgUnit R gx) (qsyl (qsyl px (qunitReferents R x θ)) (hC.symm _ _))
    have ey := qeqTransUnder (qimgUnit R gy) (qsyl (qsyl py (qunitReferents R y η)) (hC.symm _ _))  -- ✱53·31
    have e := qeqTransUnder (qput (qsym37_22 R (symUnit x) (symUnit y)))           -- ✱37·22 (1)
      (qeqTransUnder (qsyl ex (qmapUnionL (R ʻʻₖ symUnit y) _ _)) (qsyl ey (qmapUnionR (symUnit (Arg.app k θ)) _ _)))
    qmprIff e (qimpIffTrans
      (qiotaUnionUnder gx gy (G := fun P => symDesc (symFnVia ιₖ (fun z => z) (R ʻₖ x)) fun γ =>
          symDesc (symFnVia ιₖ (fun z => z) (R ʻₖ y)) fun δ => R ʻʻₖ P =ₖ γ ∪ₖ δ)
        (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qmapImg R).ext (Kind.ext_eqL hC _)))
      (qimpIffTrans (qsyl px (qrelIota.viaUnder (R ʻₖ x) θ (G := fun γ =>
          symDesc (symFnVia ιₖ (fun z => z) (R ʻₖ y)) fun δ => R ʻʻₖ (symUnit x ∪ₖ symUnit y) =ₖ γ ∪ₖ δ)
          (Kind.ext_desc _ fun _ => (qmapUnionL _).ext (Kind.ext_eqR hC _))))
        (qsyl py (qrelIota.viaUnder (R ʻₖ y) η (G := fun δ =>
          R ʻʻₖ (symUnit x ∪ₖ symUnit y) =ₖ symUnit (Arg.app k θ) ∪ₖ δ) ((qmapUnionR _).ext (Kind.ext_eqR hC _))))))

/-- ✱53·33 `⊢ . s''ι'κ = ι's'κ` [✱53·31 s/R] κ has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star53_33_without_given`). -/
theorem q53_33 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (symDesc (ιₖ ʻₖ κ) fun α => symDesc (ιₖ ʻₖ sʻκ) fun β => 𝐬ₖ ʻʻₖ α =ₖ β) :=
  have h := QThm.mp (QThm.mp (qrelSum.is hκ).exists1 (q53_31 𝐬ₖ κ)) (QL.t3_26 _ _)  -- ✱53·31 s/R
  (qrelIota.is hκ).eq (qrelIota.is (qgivenSum κ)) (qmapImg 𝐬ₖ) .id
    ((qrelIota.is hκ).out (qrelIota.via1 (qrelSum.is hκ)) (qmapImg 𝐬ₖ) .id h)

/-- ✱53·34 for the classes. -/
theorem qsumCoupleImg [Reducibility S] {κ lam : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    (hlam : QThm S (symGiven lam)) :
    QThm S (𝐬ₖ ʻʻₖ (symUnit κ ∪ₖ symUnit lam) =ₖ symUnit (sʻκ) ∪ₖ symUnit (sʻlam)) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  have h := QThm.mp (qandI (qrelSum.is hκ).exists1 (qrelSum.is hlam).exists1) (q53_32 𝐬ₖ κ lam)  -- ✱53·32 s/R
  QThm.mp h (qiffMp (qiffTrans
    (qiotaUnion hκ hlam (G := fun P => symDesc (symFnVia ιₖ (fun z => z) (𝐬ₖ ʻₖ κ)) fun γ =>
        symDesc (symFnVia ιₖ (fun z => z) (𝐬ₖ ʻₖ lam)) fun δ => 𝐬ₖ ʻʻₖ P =ₖ γ ∪ₖ δ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qmapImg 𝐬ₖ).ext (Kind.ext_eqL hC _)))
    ((qrelIota.via1 (qrelSum.is hκ)).at2 (qrelIota.via1 (qrelSum.is hlam))
      (G := fun γ δ => 𝐬ₖ ʻʻₖ (symUnit κ ∪ₖ symUnit lam) =ₖ γ ∪ₖ δ)
      (fun δ => (qmapUnionL δ).ext (Kind.ext_eqR hC _)) fun γ => (qmapUnionR γ).ext (Kind.ext_eqR hC _))))

/-- ✱53·34 `⊢ . s''(ι'κ ∪ ι'λ) = ι's'κ ∪ ι's'λ` [✱53·32 s/R] κ and λ have the premise of ✱53·33
    (`not_qthm_star53_34_without_given_kappa`, `not_qthm_star53_34_without_given_lambda`). -/
theorem q53_34 [Reducibility S] {κ lam : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    (hlam : QThm S (symGiven lam)) :
    QThm S (symDesc (ιₖ ʻₖ κ) fun α => symDesc (ιₖ ʻₖ lam) fun β => symDesc (ιₖ ʻₖ sʻκ) fun γ =>
      symDesc (ιₖ ʻₖ sʻlam) fun δ => 𝐬ₖ ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  QThm.mp (qsumCoupleImg hκ hlam) (qiffMpr (qiffTrans
    (qiotaUnion hκ hlam (G := fun P => symDesc (ιₖ ʻₖ sʻκ) fun γ => symDesc (ιₖ ʻₖ sʻlam) fun δ =>
        𝐬ₖ ʻʻₖ P =ₖ γ ∪ₖ δ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qmapImg 𝐬ₖ).ext (Kind.ext_eqL hC _)))
    ((qrelIota.is (qgivenSum κ)).at2 (qrelIota.is (qgivenSum lam))
      (G := fun γ δ => 𝐬ₖ ʻʻₖ (symUnit κ ∪ₖ symUnit lam) =ₖ γ ∪ₖ δ)
      (fun δ => (qmapUnionL δ).ext (Kind.ext_eqR hC _)) fun γ => (qmapUnionR γ).ext (Kind.ext_eqR hC _))))

/-- ✱53·35 `⊢ . s's''(ι'κ ∪ ι'λ) = s'κ ∪ s'λ = s'(κ ∪ λ)`. PM's first Dem., line by line; it gives both links. The
    second, by ✱42·1, is followed as far as the first link by `check_star53_35_second`. κ and λ have the premise of
    ✱53·33, for the first link (`not_qthm_star53_35_without_given_kappa`, `not_qthm_star53_35_without_given_lambda`). -/
theorem q53_35 [Reducibility S] {κ lam : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    (hlam : QThm S (symGiven lam)) :
    QThm S (QF.and
      (symDesc (ιₖ ʻₖ κ) fun α => symDesc (ιₖ ʻₖ lam) fun β => sʻ(𝐬ₖ ʻʻₖ (α ∪ₖ β)) =ₖ sʻκ ∪ₖ sʻlam)
      (sʻκ ∪ₖ sʻlam =ₖ sʻ(κ ∪ₖ lam))) :=
  qandI (QThm.mp (qsymEqTrans (KMap.put qsumCongr (qsumCoupleImg hκ hlam)) (qsumCouple (qgivenSum κ) (qgivenSum lam)))
                                                                                  -- ✱53·34 [✱53·11]
      (qiffMpr (qiotaUnion hκ hlam ((KMap.comp qsumCongr (qmapImg 𝐬ₖ)).ext (Kind.ext_eqL (Arg.isKind _) _)))))
    (q40_171 κ lam)                                                               -- [✱40·171]
/-- The first link of ✱53·35 by the second proof that PM gives (p. 373), by ✱42·1, ✱53·11 and ✱40·171, with the classes
    put for ι'κ and ι'λ: s's''(ι'κ ∪ ι'λ) = s's'(ι'κ ∪ ι'λ) = s'(κ ∪ λ) = s'κ ∪ s'λ. The last step is the other link,
    ✱40·171, from right to left. -/
theorem check_star53_35_second [Reducibility S] {κ lam : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ))
    (hlam : QThm S (symGiven lam)) : QThm S (sʻ(𝐬ₖ ʻʻₖ (symUnit κ ∪ₖ symUnit lam)) =ₖ sʻκ ∪ₖ sʻlam) :=
  qsymEqTrans (q42_1 _)                                                           -- ✱42·1
    (qsymEqTrans (KMap.put qsumCongr (qsumCouple hκ hlam))                        -- [✱53·11]
      (qsymEqSymm (q40_171 κ lam)))                                               -- [✱40·171]

/-- ✱53·4 `⊢ : x = R'y . ≡ . R⃗'y ∈ 1 . x ∈ R⃗'y . ≡ . ι'x = R⃗'y . ≡ . x = ῐ'R⃗'y`. PM's Dem., line by line, for the
    class that R⃗'y is, which is then put for the description. The chain is the product of its three links. Nothing is
    asked of x and y: each of the four members asserts that some φ! gives them. -/
theorem q53_4 [Reducibility S] (x : Sym V k) (R : Sym V (.rel k l)) (y : Sym V l) :
    QThm S (QF.and (QF.and
      (iff (symDesc (R ʻₖ y) fun z => x =ₖ z)
        (QF.and (symDesc (R⃗ₖ ʻₖ y) fun α => α ∈ₖ 𝟏ₖ) (symDesc (R⃗ₖ ʻₖ y) fun α => x ∈ₖ α)))
      (iff (QF.and (symDesc (R⃗ₖ ʻₖ y) fun α => α ∈ₖ 𝟏ₖ) (symDesc (R⃗ₖ ʻₖ y) fun α => x ∈ₖ α))
        (symDesc (ιₖ ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ y) fun β => α =ₖ β)))
      (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ y) fun β => α =ₖ β)
        (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃗ₖ ʻₖ y)) fun z => x =ₖ z))) :=
  let r : QF V := QF.and (symGiven x) (symGiven y)
  let ρ := symRefCls R y
  have hC := Arg.isKind (S := S) (.cls k)
  have gx : QThm S (imp r (symGiven x)) := QL.t3_26 _ _
  have gy : QThm S (imp r (symGiven y)) := QL.t3_27 _ _
  have rA : QThm S (imp (symDesc (R ʻₖ y) fun z => x =ₖ z) r) :=
    qcomp (qeqDescGiven _ x) (qsyl (Kind.descE _) (qfnGiven R y))
  have rB : QThm S (imp (QF.and (symDesc (R⃗ₖ ʻₖ y) fun α => α ∈ₖ 𝟏ₖ) (symDesc (R⃗ₖ ʻₖ y) fun α => x ∈ₖ α)) r) :=
    qsyl (QL.t3_27 _ _) (qcomp (qdescOut _ fun _ => qmemGiven x _) (qsyl (Kind.descE _) (qfnGiven R⃗ₖ y)))
  have rC : QThm S (imp (symDesc (ιₖ ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ y) fun β => α =ₖ β) r) :=
    qcomp (qiotaGiven x _) (qdescOut _ fun _ => qsyl (Kind.descE _) (qfnGiven R⃗ₖ y))
  have rD : QThm S (imp (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃗ₖ ʻₖ y)) fun z => x =ₖ z) r) :=
    qcomp (qeqDescGiven _ x) (qsyl (qsyl (Kind.descE _) (Arg.isKind k).exOf)
      (QThm.mp (q10_11 fun _ => qsyl (Kind.descE _) (qfnGiven R⃗ₖ y)) (qiffMp (q10_23 _ _))))
  have a : QThm S (imp r (iff (symDesc (R ʻₖ y) fun z => x =ₖ z) (QF.and (ρ ∈ₖ 𝟏ₖ) (x ∈ₖ ρ)))) :=
    calc symDesc (R ʻₖ y) (fun z => x =ₖ z)
        ≡ QF.and (symE (R ʻₖ y)) (symDesc (R ʻₖ y) fun z => x =ₖ z) :=
          qiffTrans (QThm.mp (Kind.descE _) (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _)  -- ✱14·21.✱4·71
      _ ≡[r] QF.and (symE (R ʻₖ y)) (symHolds x R y) := qsyl (qsyl gx (qgivenImp (G := fun x =>
            imp (symE (R ʻₖ y)) (iff (symDesc (R ʻₖ y) fun z => x =ₖ z) (symHolds x R y)))
          (Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (qextEqDesc _) (qextHoldsL R y)))
          (fun φ => (Arg.isKind k).d30_4 (qextHoldsL R y) ((Arg.isKind k).red_p φ)) x)) (qiffMp (QL.t5_32 _ _ _))
                                                                                  -- [✱30·4.✱5·32]
      _ ≡ QF.and (ρ ∈ₖ 𝟏ₖ) (x ∈ₖ ρ) := qandIffCongr (qreferentsOne R y) (qiffSymm (qmemReferents R x y))
                                                                                  -- [✱53·3.✱32·18]
  have b : QThm S (imp r (iff (QF.and (symDesc (R⃗ₖ ʻₖ y) fun α => α ∈ₖ 𝟏ₖ) (symDesc (R⃗ₖ ʻₖ y) fun α => x ∈ₖ α))
      (QF.and (ρ ∈ₖ 𝟏ₖ) (x ∈ₖ ρ)))) :=
    Kind.qimpAndIffCongr ((qrelReferents R).atUnder gy (qextMem 𝟏ₖ)) ((qrelReferents R).atUnder gy (qextMemCls x))
  have c : QThm S (imp r (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ y) fun β => α =ₖ β)
      (symDesc (ιₖ ʻₖ x) fun α => α =ₖ ρ))) :=
    qdescIffUnder _ fun _ => (qrelReferents R).atUnder gy (Kind.ext_eqR hC _)
  have d : QThm S (imp r (iff (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (R⃗ₖ ʻₖ y)) fun z => x =ₖ z)
      (symDesc (ιₖ̆ₖ ʻₖ ρ) fun z => x =ₖ z))) :=
    qdescCongrUnder _ fun χ => (qrelReferents R).atUnder gy (qextHoldsR ιₖ̆ₖ (Arg.app k χ))
  have h2 : QThm S (imp r (iff (QF.and (ρ ∈ₖ 𝟏ₖ) (x ∈ₖ ρ)) (symDesc (ιₖ ʻₖ x) fun α => α =ₖ ρ))) :=
    calc QF.and (ρ ∈ₖ 𝟏ₖ) (x ∈ₖ ρ)
        ≡ QF.and (ρ ∈ₖ 𝟏ₖ) (symDesc (ιₖ ʻₖ x) fun α => α =ₖ ρ) :=
          QThm.mp (qsyl (q52_6 ρ x) (QL.t3_26 _ _)) (qiffMp (QL.t5_32 _ _ _))      -- [✱52·6.✱5·32]
      _ ≡[r] symDesc (ιₖ ʻₖ x) (fun α => α =ₖ ρ) := qimpIffSymm (qimpIffTransR (qsyl
          (QThm.mp (qmpIff (qsyl (QL.t3_26 _ _) (qunitOneUnder gx)) (qsyl (qmpIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _)
            (qiotaUnder gx (Kind.ext_eqL hC ρ)))) (qextMem 𝟏ₖ (symUnit x) ρ))) (QL.t3_3 _ _ _))
          (qiffMp (QL.t4_71 _ _))) (QL.t4_3 _ _))                                  -- [✱52·22] (2)
  have h3 : QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => α =ₖ ρ) (symDesc (ιₖ̆ₖ ʻₖ ρ) fun z => x =ₖ z)) :=
    qiffTrans (qdescIff _ fun _ => qsym13_16 _ _) (qiotaInv ρ x)                   -- [✱51·51] (3)
  qandI (qandI (qiffOfBoth rA rB (qimpIffTrans a (qimpIffSymm b)))
      (qiffOfBoth rB rC (qimpIffTrans b (qimpIffTrans h2 (qimpIffSymm c)))))
    (qiffOfBoth rC rD (qimpIffTrans c (qimpIffTransL h3 (qimpIffSymm d))))         -- (1).(2).(3)

/-! ## ✱53·5 to ✱53·53 -/

/-- ✱53·5 `⊢ : ∃!α . ≡ . α ∈ Cls − ι'Λ`. PM's Dem., line by line, for α where PM writes ẑ(φz). α ∈ Cls is ✱20·4 here,
    for an α that some φ! gives; each member asserts that one does. -/
theorem q53_5 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (∃!ₖ α) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun κ => α ∈ₖ 𝐂𝐥𝐬ₖ −ₖ κ)) :=
  qiffTrans (qiffOfBoth (r := symGiven α) (qnonemptyGiven α) (qsyl (QL.t3_26 _ _) (qmemGiven α 𝐂𝐥𝐬ₖ))
    (calc (∃!ₖ α)
        ≡[symGiven α] QF.and (α ∈ₖ 𝐂𝐥𝐬ₖ) (∃!ₖ α) := qimpIffTransR (qsyl (qiffMpr (qsym20_4 α)) (QL.t4_73 _ _))
            (QL.t4_3 _ _)                                                         -- ✱20·41
      _ ≡[symGiven α] QF.and (α ∈ₖ 𝐂𝐥𝐬ₖ) (α ≠ₖ Λₖ) :=
          Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qsym24_54Under (QL.t2_08 _))))   -- [✱24·54]
    (q51_3 α 𝐂𝐥𝐬ₖ qgivenNull)                                                      -- [✱51·3]

/-- ✱53·51 `⊢ : ∃̇!R . ≡ . R ∈ Rel − ι'Λ̇` [Proof as in ✱53·5] With ✱25·54 for ✱24·54 and Rel, `QF.symRel`
    (✱21·03). -/
theorem q53_51 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (iff (∃̇!ₖ R) (symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun lam => R ∈ₖ 𝐑𝐞𝐥ₖ −ₖ lam)) :=
  qiffTrans (qiffOfBoth (r := symGiven R) (qnonemptyRGiven R) (qsyl (QL.t3_26 _ _) (qmemGiven R 𝐑𝐞𝐥ₖ))
    (calc (∃̇!ₖ R)
        ≡[symGiven R] QF.and (R ∈ₖ 𝐑𝐞𝐥ₖ) (∃̇!ₖ R) := qimpIffTransR (qsyl (qiffMpr (qsym21_4 R)) (QL.t4_73 _ _))
            (QL.t4_3 _ _)                                                         -- ✱21·41
      _ ≡[symGiven R] QF.and (R ∈ₖ 𝐑𝐞𝐥ₖ) (R ≠ₖ Λ̇ₖ) :=
          Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qsym25_54Under (QL.t2_08 _))))   -- [✱25·54]
    (q51_3 R 𝐑𝐞𝐥ₖ qgivenRNull)                                                     -- [✱51·3]

/-- ✱53·52 `⊢ : α ∈ κ . ∃!α . ≡ . α ∈ κ − ι'Λ`. PM's Dem., line by line. -/
theorem q53_52 [Reducibility S] (α : Sym V (.cls k)) (κ : Sym V (.cls (.cls k))) :
    QThm S (iff (QF.and (α ∈ₖ κ) (∃!ₖ α)) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun μ => α ∈ₖ κ −ₖ μ)) :=
  qiffTrans (QThm.mp (qsym24_54Under (qmemGiven α κ)) (qiffMp (QL.t5_32 _ _ _)))   -- ✱24·54
    (q51_3 α κ qgivenNull)                                                        -- [✱51·3]

/-- ✱53·53 `⊢ : R ∈ λ . ∃̇!R . ≡ . R ∈ λ − ι'Λ̇` [Proof as in ✱53·52] -/
theorem q53_53 [Reducibility S] (R : Sym V (.rel k l)) (lam : Sym V (.cls (.rel k l))) :
    QThm S (iff (QF.and (R ∈ₖ lam) (∃̇!ₖ R)) (symDesc (ιₖ ʻₖ (Λ̇ₖ : Sym V (.rel k l))) fun μ => R ∈ₖ lam −ₖ μ)) :=
  qiffTrans (QThm.mp (qsym25_54Under (qmemGiven R lam)) (qiffMp (QL.t5_32 _ _ _)))  -- ✱25·54
    (q51_3 R lam qgivenRNull)                                                     -- [✱51·3]

/-! ## ✱53·6 to ✱53·641

  R⃗ is the relation of ŷ(yRx) to x, and R⃖ that of ŷ(xRy) to x. PM proves the propositions on R⃗''α and leaves those
  on R⃖''α to the reader. Both are had here from one set of lemmas: A is a relation that belongs to a function F whose
  values are classes, and C is the class of the x for which ∃!Fx. For R⃗ it is ᗡ'R (✱33·41), and for R⃖ it is D'R
  (✱33·4). -/

section Null
variable {A : Sym V (.rel (.cls m) l)} {F : Sym V l → Sym V (.cls m)} {C : Sym V (.cls l)} {H : QF V}
/-- If H implies ∃!α and x ∈ α . ⊃ . Fx = Λ, then H implies A''α = ι'Λ. -/
theorem qimgNull [Reducibility S] (h : KRel S A F) {α : Sym V (.cls l)} (hn : QThm S (imp H (∃!ₖ α)))
    (e : ∀ θ, QThm S (imp H (imp (Arg.app l θ ∈ₖ α) (F (Arg.app l θ) =ₖ Λₖ)))) :
    QThm S (imp H (A ʻʻₖ α =ₖ symUnit Λₖ)) :=
  qsymEqH (qsymGivenImg _ _) (qkfunUnit.1 _) fun φ =>
    let β := Arg.app (V := V) (.cls m) φ
    calc (β ∈ₖ A ʻʻₖ α)
        ≡ symEx (fun x => QF.and (x ∈ₖ α) (β =ₖ F x)) := h.mem β α                  -- ✱37·7
      _ ≡[H] symEx (fun x => QF.and (x ∈ₖ α) (β =ₖ Λₖ)) := Kind.qimpEx fun θ => qsyl
          (qimpImpTransR (e θ) ((Arg.isKind (.cls m)).congrR _ _ β)) (qiffMp (QL.t5_32 _ _ _))  -- (1)
      _ ≡ QF.and (∃!ₖ α) (β =ₖ Λₖ) := qex_and_perm _ _                              -- [✱10·35]
      _ ≡[H] (β =ₖ Λₖ) := qimpIffSymm (qimpIffTransR (qsyl hn (QL.t4_73 _ _)) (QL.t4_3 _ _))  -- [✱4·73]
      _ ≡ (β ∈ₖ symUnit Λₖ) := qiffSymm (qmemUnit β Λₖ)                            -- [✱51·11]
variable (h : KRel S A F) (hC : ∀ θ, QThm S (iff (Arg.app l θ ∈ₖ C) (∃!ₖ F (Arg.app l θ))))
include h hC
/-- `∃!α . α ∩ C = Λ . ⊃ . A''α = ι'Λ`, the two members of the hypothesis under H. -/
theorem qimgNullOff [Reducibility S] {α : Sym V (.cls l)} (hn : QThm S (imp H (∃!ₖ α)))
    (hd : QThm S (imp H (α ∩ₖ C =ₖ Λₖ))) : QThm S (imp H (A ʻʻₖ α =ₖ symUnit Λₖ)) :=
  qimgNull h hn fun θ => qimpImpTransR
    (qsyl (qsyl hd (qiffMp (qsym24_39 α C))) (q10_1 (fun θ => imp (Arg.app l θ ∈ₖ α) (Arg.app l θ ∼∈ₖ C)) θ))
    (qsyl (qiffMp (qiffNeg (hC θ))) (qiffMp (QThm.mp (h.1.1 _) (qsym24_51Under (QL.t2_08 _)))))  -- ✱33·41 (1)
/-- `∃!−C . ⊃ . A''(−C) = ι'Λ` -/
theorem qimgCompl [Reducibility S] : QThm S (imp (∃!ₖ −ₖC) (A ʻʻₖ −ₖC =ₖ symUnit Λₖ)) :=
  qimgNullOff h hC (QL.t2_08 _) (qput (QThm.mp (qsym24_21 C) (qiffMp (qnullComm _ _))))  -- ✱24·21
/-- `C ⊂ α . C ≠ α . ⊃ . A''α = A''C ∪ ι'Λ`, likewise, if H implies that predicative functions give C and α. -/
theorem qimgBeyond [Reducibility S] {α : Sym V (.cls l)} (gC : QThm S (imp H (symGiven C)))
    (gα : QThm S (imp H (symGiven α))) (hs : QThm S (imp H (C ⊂ₖ α))) (hne : QThm S (imp H (C ≠ₖ α))) :
    QThm S (imp H (A ʻʻₖ α =ₖ A ʻʻₖ C ∪ₖ symUnit Λₖ)) :=
  have h1 : QThm S (imp H (α =ₖ C ∪ₖ (α −ₖ C))) := qsym24_411 gα hs                -- ✱22·92 (1)
  have d : QThm S ((α −ₖ C) ∩ₖ C =ₖ Λₖ) := QThm.mp (q10_11 fun _ => qsyl (qiffMp (qsym22_32 α C _)) (QL.t3_27 _ _))
    (qiffMpr (qsym24_39 _ C))
  have h2 : QThm S (imp H (A ʻʻₖ (α −ₖ C) =ₖ symUnit Λₖ)) :=
    qimgNullOff h hC (qmpIff hne (qsym24_6 gC gα hs)) (qput d)                     -- ✱24·6 [✱24·21.✱53·601] (2)
  qeqTransUnder (qsyl h1 (qmapImg A _ _)) (qeqTransUnder (qput (qsym37_22 A C _))  -- (1).✱37·22
    (qsyl h2 (qmapUnionR (A ʻʻₖ C) _ _)))                                          -- [(2)]
/-- `C ≠ V . ⊃ . A''V = A''C ∪ ι'Λ`, for a C that a predicative function gives. -/
theorem qimgUniv [Reducibility S] (gC : QThm S (symGiven C)) :
    QThm S (imp (C ≠ₖ 𝐕ₖ) (A ʻʻₖ 𝐕ₖ =ₖ A ʻʻₖ C ∪ₖ symUnit Λₖ)) :=
  qimgBeyond h hC (qput gC) (qput qgivenUniv) (qput (qsym24_11 C)) (QL.t2_08 _)    -- ✱53·61.✱24·11
/-- `A''C = A''V − ι'Λ`, likewise. -/
theorem qimgDiff [Reducibility S] (gC : QThm S (symGiven C)) : QThm S (A ʻʻₖ C =ₖ (A ʻʻₖ 𝐕ₖ) −ₖ symUnit Λₖ) :=
  have h1 : QThm S (imp (C ≠ₖ 𝐕ₖ) ((A ʻʻₖ 𝐕ₖ) −ₖ symUnit Λₖ =ₖ (A ʻʻₖ C) −ₖ symUnit Λₖ)) :=
    qeqTransUnder (qsyl (qimgUniv h hC gC) (qmapInterL (−ₖ(symUnit Λₖ)) _ _)) (qput (qsumDiff _ _))
                                                                                  -- ✱53·612.✱22·68.✱24·21 (1)
  have h2 : QThm S (imp (C =ₖ 𝐕ₖ) ((A ʻʻₖ 𝐕ₖ) −ₖ symUnit Λₖ =ₖ (A ʻʻₖ C) −ₖ symUnit Λₖ)) :=
    qsyl ((Arg.isKind (.cls l)).symm _ _) (KMap.comp (qmapInterL (−ₖ(symUnit Λₖ))) (qmapImg A) _ _)  -- ✱22·481 (2)
  have n : QThm S (Λₖ ∼∈ₖ A ʻʻₖ C) := QThm.mp (QThm.mp (q10_11 fun θ => qiffMp (hC θ))
    (qiffMpr (h.allImg C qextNonempty))) (qiffMpr (qsym24_63 _))                   -- ✱37·772
  have h3 : QThm S ((A ʻʻₖ C) −ₖ symUnit Λₖ =ₖ A ʻʻₖ C) :=
    QThm.mp n (qsyl (qiffMp (QThm.mp qgivenNull (qunitNull (QL.t2_08 _) (A ʻʻₖ C)))) (qsyl (qiffMp (qnullComm _ _))
      (qiffMp (QThm.mp (qsymGivenImg A C) (qsym24_313 (symUnit Λₖ) (QL.t2_08 _))))))  -- ✱51·36.✱22·621 (3)
  qsymEqTrans (qsymEqSymm h3) (qsymEqSymm (QThm.mp (qandI h2 h1) (qiffMp (QL.t4_83 _ _))))  -- (1).(2).(3)
/-- `A''C ⊂ γ . ≡ . A''V ⊂ γ ∪ ι'Λ`, likewise. -/
theorem qimgSub [Reducibility S] (gC : QThm S (symGiven C)) (γ : Sym V (.cls (.cls m))) :
    QThm S (iff (A ʻʻₖ C ⊂ₖ γ) (A ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ symUnit Λₖ)) :=
  calc (A ʻʻₖ C ⊂ₖ γ)
      ≡ ((A ʻʻₖ 𝐕ₖ) −ₖ symUnit Λₖ ⊂ₖ γ) := QThm.mp (qimgDiff h hC gC) (qextSubL γ _ _)  -- ✱53·614
    _ ≡ (A ʻʻₖ 𝐕ₖ ⊂ₖ symUnit Λₖ ∪ₖ γ) := qsym24_43 _ _ γ                          -- [✱24·43]
    _ ≡ (A ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ symUnit Λₖ) := QThm.mp (qsym22_57 _ γ) (qextSubR _ _ _)
end Null

section Sides
variable {H : QF V} {R : Sym V (.rel k l)}
/-- G(ᗡ'R) from G{ŷ((∃x) . xRy)}, under H, for an extensional G, if H implies that a predicative function gives R. -/
theorem qcdomPut [Reducibility S] (gR : QThm S (imp H (symGiven R))) {G : Sym V (.cls l) → QF V}
    (hG : Kind.Ext S (Arg.el (.cls l)) G) (h : QThm S (imp H (G (symCdomCls R)))) :
    QThm S (imp H (symDesc (ᗡₖ ʻₖ R) G)) := qmprIff h (qrelCdom.atUnder gR hG)
/-- The same for D'R. -/
theorem qdomPut [Reducibility S] (gR : QThm S (imp H (symGiven R))) {G : Sym V (.cls k) → QF V}
    (hG : Kind.Ext S (Arg.el (.cls k)) G) (h : QThm S (imp H (G (symDomCls R)))) :
    QThm S (imp H (symDesc (𝐃ₖ ʻₖ R) G)) := qmprIff h (qrelDom.atUnder gR hG)
/-- A proposition about ᗡ'R asserts that a predicative function gives R, -/
theorem qcdomGiven [Reducibility S] (R : Sym V (.rel k l)) (G : Sym V (.cls l) → QF V) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) G) (symGiven R)) := qsyl (Kind.descE _) (qfnGiven ᗡₖ R)
/-- and so does one about D'R. -/
theorem qdomGiven [Reducibility S] (R : Sym V (.rel k l)) (G : Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) G) (symGiven R)) := qsyl (Kind.descE _) (qfnGiven 𝐃ₖ R)
/-- G(ι'Λ) from G{ŷ(y = Λ)}, under H, for an extensional G. -/
theorem qnullPut [Reducibility S] {G : Sym V (.cls (.cls k)) → QF V} (hG : Kind.Ext S (Arg.el (.cls (.cls k))) G)
    (h : QThm S (imp H (G (symUnit Λₖ)))) : QThm S (imp H (symDesc (ιₖ ʻₖ Λₖ) G)) :=
  qsyl h (qiffMpr ((qrelIota.is qgivenNull).at hG))
/-- ŷ(yRx) = Λ, if R = Λ̇, for a value of the apparent variable x: R⃗'x = Λ. -/
theorem qrefClsNull [Reducibility S] (R : Sym V (.rel k l)) (θ : V l.ty) :
    QThm S (imp (R =ₖ Λ̇ₖ) (symRefCls R (Arg.app l θ) =ₖ Λₖ)) :=
  qsyl (q10_11_21 fun φ => qsyl (qextHoldsAny (Arg.app k φ) (Arg.app l θ) R Λ̇ₖ) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t2_16 _ _) (QThm.mp (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) (QL.t2_27 _ _)))))
    (qiffMp (qiffTrans (q10_11_271 fun φ => qiffNeg (qiffSymm (qmemReferents R (Arg.app k φ) _)))
      (qsym24_15 ((qkfunReferents R).1 _))))
/-- Likewise ŷ(xRy) = Λ. -/
theorem qrelClsNull [Reducibility S] (R : Sym V (.rel k l)) (φ : V k.ty) :
    QThm S (imp (R =ₖ Λ̇ₖ) (symRelCls R (Arg.app k φ) =ₖ Λₖ)) :=
  qsyl (q10_11_21 fun θ => qsyl (qextHoldsAny (Arg.app k φ) (Arg.app l θ) R Λ̇ₖ) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t2_16 _ _) (QThm.mp (qsym25_105 ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)) (QL.t2_27 _ _)))))
    (qiffMp (qiffTrans (q10_11_271 fun θ => qiffNeg (qiffSymm (qmemRelata R _ (Arg.app l θ))))
      (qsym24_15 ((qkfunRelata R).1 _))))
end Sides

/-- ✱53·6 `⊢ : R = Λ̇ . ∃!α . ⊃ . R⃗''α = ι'Λ . R⃖''α = ι'Λ`. PM's Dem. from line (2) on (`qimgNull`). Line (1), R⃗'x
    = Λ, is derived from R = Λ̇ by comparing the members (`qrefClsNull`), where PM has ✱33·15·241 and ✱24·13. R relates
    things of one kind, since R⃗ and R⃖ are taken of one class α. -/
theorem q53_6 [Reducibility S] (R : Sym V (.rel k k)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (R =ₖ Λ̇ₖ) (∃!ₖ α)) (QF.and (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ α =ₖ κ)
      (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ α =ₖ κ))) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  qcomp (qnullPut (Kind.ext_eqR hC _) (qimgNull (qrelReferents R) (QL.t3_27 _ _) fun θ =>
      qsyl (qsyl (QL.t3_26 _ _) (qrefClsNull R θ)) (QL.t2_02 _ _)))              -- (1).✱37·7 … (2)
    (qnullPut (Kind.ext_eqR hC _) (qimgNull (qrelRelata R) (QL.t3_27 _ _) fun φ =>
      qsyl (qsyl (QL.t3_26 _ _) (qrelClsNull R φ)) (QL.t2_02 _ _)))                -- Similarly (3)

/-- ✱53·601 `⊢ : ∃!α . α ∩ ᗡ'R = Λ . ⊃ . R⃗''α = ι'Λ`. PM's Dem., line by line (`qimgNullOff`, `qimgNull`), with
    ✱33·41 and ✱24·51 in line (1). -/
theorem q53_601 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) :
    QThm S (imp (QF.and (∃!ₖ α) (symDesc (ᗡₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ))
      (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ α =ₖ κ)) :=
  qnullPut (Kind.ext_eqR (Arg.isKind _) _) (qimgNullOff (qrelReferents R) (fun _ => qsym33_41 R _) (QL.t3_26 _ _)
    (qsyl (QL.t3_27 _ _) (qrelCdom.imp R (qextInterEq α Λₖ))))

/-- ✱53·602 `⊢ : ∃!α . α ∩ D'R = Λ . ⊃ . R⃖''α = ι'Λ` [Proof as in ✱53·601] With ✱33·4 for ✱33·41. -/
theorem q53_602 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (∃!ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun β => α ∩ₖ β =ₖ Λₖ))
      (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ α =ₖ κ)) :=
  qnullPut (Kind.ext_eqR (Arg.isKind _) _) (qimgNullOff (qrelRelata R) (fun _ => qsym33_4 R _) (QL.t3_26 _ _)
    (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextInterEq α Λₖ))))

/-- ✱53·603 `⊢ : ∃!−ᗡ'R . ⊃ . R⃗''(−ᗡ'R) = ι'Λ` [✱24·21 . ✱53·601] The lines of ✱53·601 are used for the class that
    ᗡ'R is (`qimgCompl`). The hypothesis asserts that some φ! gives R. -/
theorem q53_603 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun β => ∃!ₖ −ₖβ)
      (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ (−ₖβ) =ₖ κ)) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  qcdomPut (qcdomGiven R _) (Kind.ext_desc _ fun _ => (KMap.comp (qmapImg R⃗ₖ) qmapCompl).ext (Kind.ext_eqL hC _))
    (qnullPut (Kind.ext_eqR hC _) (qsyl (qrelCdom.imp R (qmapCompl.ext qextNonempty))
      (qimgCompl (qrelReferents R) fun _ => qsym33_41 R _)))

/-- ✱53·604 `⊢ : ∃!−D'R . ⊃ . R⃖''(−D'R) = ι'Λ` [✱24·21 . ✱53·602] As ✱53·603. -/
theorem q53_604 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun β => ∃!ₖ −ₖβ)
      (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ (−ₖβ) =ₖ κ)) :=
  have hC := Arg.isKind (S := S) (.cls (.cls l))
  qdomPut (qdomGiven R _) (Kind.ext_desc _ fun _ => (KMap.comp (qmapImg R⃖ₖ) qmapCompl).ext (Kind.ext_eqL hC _))
    (qnullPut (Kind.ext_eqR hC _) (qsyl (qrelDom.imp R (qmapCompl.ext qextNonempty))
      (qimgCompl (qrelRelata R) fun _ => qsym33_4 R _)))

/-- X = A''γ ∪ ι'Λ is extensional in γ, and in the class that ι'Λ is. -/
theorem qextImgAdd [Reducibility S] (A : Sym V (.rel m l)) (X : Sym V (.cls m)) :
    (∀ κ, Kind.Ext S (Arg.el (.cls l)) fun β => X =ₖ A ʻʻₖ β ∪ₖ κ) ∧
      ∀ β, Kind.Ext S (Arg.el (.cls m)) fun κ => X =ₖ A ʻʻₖ β ∪ₖ κ :=
  have hC := Arg.isKind (S := S) (.cls m)
  ⟨fun κ => (KMap.comp (qmapUnionL κ) (qmapImg A)).ext (Kind.ext_eqR hC X), fun _ => (qmapUnionR _).ext
      (Kind.ext_eqR hC X)⟩

/-- ✱53·61 `⊢ : ᗡ'R ⊂ α . ᗡ'R ≠ α . ⊃ . R⃗''α = R⃗''ᗡ'R ∪ ι'Λ`. PM's Dem., line by line, for the class that ᗡ'R is
    (`qimgBeyond`), with ✱24·411 for ✱22·92. α has the premise of ✱53·01, which the hypothesis does not assert
    (`not_qthm_star53_61_without_given`). -/
theorem q53_61 [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls l)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => β ⊂ₖ α) (symDesc (ᗡₖ ʻₖ R) fun β => β ≠ₖ α))
      (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ α =ₖ R⃗ₖ ʻʻₖ β ∪ₖ κ)) :=
  qcdomPut (qsyl (QL.t3_26 _ _) (qcdomGiven R _)) (Kind.ext_desc _ fun _ => (qextImgAdd R⃗ₖ _).1 _)
    (qnullPut ((qextImgAdd R⃗ₖ _).2 _) (qimgBeyond (qrelReferents R) (fun _ => qsym33_41 R _) (qput (qkfunCdom.1 R))
      (qput hα) (qsyl (QL.t3_26 _ _) (qrelCdom.imp R (qextSubL α))) (qsyl (QL.t3_27 _ _) (qrelCdom.imp R (qextNe α)))))

/-- ✱53·611 `⊢ : D'R ⊂ α . D'R ≠ α . ⊃ . R⃖''α = R⃖''D'R ∪ ι'Λ` [Proof as in ✱53·61] α has the premise of ✱53·01
    (`not_qthm_star53_611_without_given`). -/
theorem q53_611 [Reducibility S] (R : Sym V (.rel k l)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun β => β ⊂ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun β => β ≠ₖ α))
      (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ α =ₖ R⃖ₖ ʻʻₖ β ∪ₖ κ)) :=
  qdomPut (qsyl (QL.t3_26 _ _) (qdomGiven R _)) (Kind.ext_desc _ fun _ => (qextImgAdd R⃖ₖ _).1 _)
    (qnullPut ((qextImgAdd R⃖ₖ _).2 _) (qimgBeyond (qrelRelata R) (fun _ => qsym33_4 R _) (qput (qkfunDom.1 R))
      (qput hα) (qsyl (QL.t3_26 _ _) (qrelDom.imp R (qextSubL α))) (qsyl (QL.t3_27 _ _) (qrelDom.imp R (qextNe α)))))

/-- ✱53·612 `⊢ : ᗡ'R ≠ V . ⊃ . R⃗''V = R⃗''ᗡ'R ∪ ι'Λ` [✱53·61 . ✱24·11] ᗡ'R has the whole inequality as its scope, so
    that the hypothesis asserts that some φ! gives R. -/
theorem q53_612 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun β => β ≠ₖ 𝐕ₖ)
      (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ =ₖ R⃗ₖ ʻʻₖ β ∪ₖ κ)) :=
  qcdomPut (qcdomGiven R _) (Kind.ext_desc _ fun _ => (qextImgAdd R⃗ₖ _).1 _) (qnullPut ((qextImgAdd R⃗ₖ _).2 _)
    (qsyl (qrelCdom.imp R (qextNe 𝐕ₖ)) (qimgUniv (qrelReferents R) (fun _ => qsym33_41 R _) (qkfunCdom.1 R))))

/-- ✱53·613 `⊢ : D'R ≠ V . ⊃ . R⃖''V = R⃖''D'R ∪ ι'Λ` [✱53·611 . ✱24·11] D'R has the scope of ᗡ'R in ✱53·612. -/
theorem q53_613 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun β => β ≠ₖ 𝐕ₖ)
      (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ =ₖ R⃖ₖ ʻʻₖ β ∪ₖ κ)) :=
  qdomPut (qdomGiven R _) (Kind.ext_desc _ fun _ => (qextImgAdd R⃖ₖ _).1 _) (qnullPut ((qextImgAdd R⃖ₖ _).2 _)
    (qsyl (qrelDom.imp R (qextNe 𝐕ₖ)) (qimgUniv (qrelRelata R) (fun _ => qsym33_4 R _) (qkfunDom.1 R))))

/-- ✱53·614 `⊢ . R⃗''ᗡ'R = R⃗''V − ι'Λ`. PM's Dem., line by line, for the class that ᗡ'R is (`qimgDiff`): the step
    that has ✱22·68 and ✱24·21 is ✱22·9 (`qsumDiff`), Λ ∼∈ R⃗''ᗡ'R is had from ✱37·63 and ✱24·63, as ✱37·772 is, and line (3)
    has ✱51·211 and ✱24·313 for ✱51·36 and ✱22·621. R has the premise of ✱53·03
    (`not_qthm_star53_614_without_given`). -/
theorem q53_614 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ β =ₖ (R⃗ₖ ʻʻₖ 𝐕ₖ) −ₖ κ) :=
  (qrelCdom.is hR).eq (qrelIota.is qgivenNull) (qmapImg R⃗ₖ) (qmapDiffR _)
    (qimgDiff (qrelReferents R) (fun _ => qsym33_41 R _) (qkfunCdom.1 R))

/-- ✱53·615 `⊢ . R⃖''D'R = R⃖''V − ι'Λ` [Proof as in ✱53·614] R has the premise of ✱53·03
    (`not_qthm_star53_615_without_given`). -/
theorem q53_615 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ β =ₖ (R⃖ₖ ʻʻₖ 𝐕ₖ) −ₖ κ) :=
  (qrelDom.is hR).eq (qrelIota.is qgivenNull) (qmapImg R⃖ₖ) (qmapDiffR _)
    (qimgDiff (qrelRelata R) (fun _ => qsym33_4 R _) (qkfunDom.1 R))

/-- ✱53·62 `⊢ : R⃗''ᗡ'R ⊂ γ . ≡ . R⃗''V ⊂ γ ∪ ι'Λ`. PM's Dem., line by line, for the class that ᗡ'R is (`qimgSub`);
    the terms of ι'Λ ∪ γ are exchanged after ✱24·43. R has the premise of ✱53·03, for the implication from right to
    left (`not_qthm_star53_62_without_given`). Nothing is asked of γ. -/
theorem q53_62 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (γ : Sym V (.cls (.cls k))) :
    QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun β => R⃗ₖ ʻʻₖ β ⊂ₖ γ) (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ κ)) :=
  qiffTrans ((qrelCdom.is hR).at ((qmapImg R⃗ₖ).ext (qextSubL γ))) (qiffTrans
    (qimgSub (qrelReferents R) (fun _ => qsym33_41 R _) (qkfunCdom.1 R) γ)
    (qiffSymm ((qrelIota.is qgivenNull).at ((qmapUnionR γ).ext (qextSubR _)))))

/-- ✱53·621 `⊢ : R⃖''D'R ⊂ γ . ≡ . R⃖''V ⊂ γ ∪ ι'Λ` [Proof as in ✱53·62] R has the premise of ✱53·03, as there
    (`not_qthm_star53_621_without_given`). -/
theorem q53_621 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (γ : Sym V (.cls (.cls l))) :
    QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun β => R⃖ₖ ʻʻₖ β ⊂ₖ γ) (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ κ)) :=
  qiffTrans ((qrelDom.is hR).at ((qmapImg R⃖ₖ).ext (qextSubL γ))) (qiffTrans
    (qimgSub (qrelRelata R) (fun _ => qsym33_4 R _) (qkfunDom.1 R) γ)
    (qiffSymm ((qrelIota.is qgivenNull).at ((qmapUnionR γ).ext (qextSubR _)))))

/-- D'A = A''V, for a relation A that belongs to a function (✱37·78, ✱37·781). -/
theorem qdomImg [Reducibility S] {A : Sym V (.rel m l)} {F : Sym V l → Sym V m} (h : KFun S F)
    (hA : A = fun X Y => X =ₖ F Y) : KIs S (𝐃ₖ ʻₖ A) (A ʻʻₖ 𝐕ₖ) := by
  subst hA; exact (qrelDom.is h.given).eqL .id (qsymEqSymm (qsym37_28 _))

/-- ✱53·63 `⊢ : ᗡ'R ≠ V . ⊃ . D'R⃗ = R⃗''ᗡ'R ∪ ι'Λ` [✱37·78 . ✱53·612] That D'R⃗ is R⃗''V is ✱37·28 for R⃗, as in
    ✱37·78 (`qdomImg`). -/
theorem q53_63 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun β => β ≠ₖ 𝐕ₖ) (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun α =>
      symDesc (ᗡₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => α =ₖ R⃗ₖ ʻʻₖ β ∪ₖ κ)) :=
  qsyl (q53_612 R) (qiffMpr ((qdomImg (qkfunReferents R) rfl).at                  -- ✱37·78.✱53·612
    (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _)))

/-- ✱53·631 `⊢ : D'R ≠ V . ⊃ . D'R⃖ = R⃖''D'R ∪ ι'Λ` [✱37·781 . ✱53·613] As ✱53·63. -/
theorem q53_631 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun β => β ≠ₖ 𝐕ₖ) (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun α =>
      symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => α =ₖ R⃖ₖ ʻʻₖ β ∪ₖ κ)) :=
  qsyl (q53_613 R) (qiffMpr ((qdomImg (qkfunRelata R) rfl).at                     -- ✱37·781.✱53·613
    (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind _) _)))

/-- ✱53·64 `⊢ : ᗡ'R = V . ⊃ . D'R⃗ = R⃗''ᗡ'R` [✱37·78] By `qdomImg`, as ✱53·63. -/
theorem q53_64 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun β => β =ₖ 𝐕ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃗ₖ) fun α => symDesc (ᗡₖ ʻₖ R) fun β => α =ₖ R⃗ₖ ʻʻₖ β)) :=
  have hC := Arg.isKind (S := S) (.cls (.cls k))
  qsyl (qcdomPut (G := fun β => R⃗ₖ ʻʻₖ 𝐕ₖ =ₖ R⃗ₖ ʻʻₖ β) (qcdomGiven R _) ((qmapImg R⃗ₖ).ext (Kind.ext_eqR hC _))
      (qsyl (qrelCdom.imp R (Kind.ext_eqL (Arg.isKind (.cls l)) 𝐕ₖ)) (qsyl (qmapImg R⃗ₖ _ _) (hC.symm _ _))))
    (qiffMpr ((qdomImg (qkfunReferents R) rfl).at (Kind.ext_desc _ fun _ => Kind.ext_eqL hC _)))  -- ✱37·78

/-- ✱53·641 `⊢ : D'R = V . ⊃ . D'R⃖ = R⃖''D'R` [✱37·781] As ✱53·64. -/
theorem q53_641 [Reducibility S] (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun β => β =ₖ 𝐕ₖ)
      (symDesc (𝐃ₖ ʻₖ R⃖ₖ) fun α => symDesc (𝐃ₖ ʻₖ R) fun β => α =ₖ R⃖ₖ ʻʻₖ β)) :=
  have hC := Arg.isKind (S := S) (.cls (.cls l))
  qsyl (qdomPut (G := fun β => R⃖ₖ ʻʻₖ 𝐕ₖ =ₖ R⃖ₖ ʻʻₖ β) (qdomGiven R _) ((qmapImg R⃖ₖ).ext (Kind.ext_eqR hC _))
      (qsyl (qrelDom.imp R (Kind.ext_eqL (Arg.isKind (.cls k)) 𝐕ₖ)) (qsyl (qmapImg R⃖ₖ _ _) (hC.symm _ _))))
    (qiffMpr ((qdomImg (qkfunRelata R) rfl).at (Kind.ext_desc _ fun _ => Kind.ext_eqL hC _)))  -- ✱37·781

/-! ## The notions for terms -/

/-- ✱53·3 and ✱53·301 for a relation between terms, in the notation of the earlier files but for 1 and ι. -/
theorem check_star53_terms [Reducibility S] {a b : Ty} (R : V a → V b → QF V) (x : V b) :
    QThm S (iff (exists1 (R ʻ x)) (descCls (R⃗ ʻ x) fun α => symMem (k := .cls (.ind a)) α 𝟏ₖ)) ∧
    QThm S (descCls (fun β => symHolds (k := .cls (.ind b)) (l := .ind b) β ιₖ x) fun α => descCls (R⃗ ʻ x) fun β =>
      clsEq (R ʻʻ α) β) :=
  ⟨q53_3 (k := .ind a) (l := .ind b) R x, q53_301 (k := .ind a) (l := .ind b) R (Arg.given_ind x)⟩

/-! ## What the premises are for -/

/-- A proposition about ι'x and ι'y asserts that a predicative function gives x, -/
theorem qneedFst [Reducibility S] {x y : Sym V k} {G : Sym V (.cls k) → Sym V (.cls k) → QF V}
    (h : QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) (G α))) : QThm S (symGiven x) := qneedDesc h
/-- and that one gives y. -/
theorem qneedSnd [Reducibility S] {x y : Sym V k} {G : Sym V (.cls k) → Sym V (.cls k) → QF V}
    (h : QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) (G α))) : QThm S (symGiven y) :=
  QThm.mp h (qsyl (qiota2Given x y _) (QL.t3_27 _ _))
/-- A''α = κ ∪ ι'Λ asserts that a predicative function gives α, since A''α then has a member. -/
theorem qneedImg [Reducibility S] (A : Sym V (.rel (.cls m) l)) (α : Sym V (.cls l)) (κ : Sym V (.cls (.cls m))) :
    QThm S (imp (symDesc (ιₖ ʻₖ Λₖ) fun μ => A ʻʻₖ α =ₖ κ ∪ₖ μ) (symGiven α)) :=
  have i := qrelIota.is (S := S) (qgivenNull (k := m))
  have n : QThm S (Λₖ ∈ₖ κ ∪ₖ symUnit Λₖ) := QThm.mp (QThm.mp (QThm.mp ((Arg.isKind (.cls m)).reflX qgivenNull)
    (qiffMpr (qmemUnit _ _))) (QThm.add _ _)) (qiffMpr (qsym22_34 κ _ _))
  qsyl (qiffMp (i.at ((qmapUnionR κ).ext (Kind.ext_eqR (Arg.isKind _) (A ʻʻₖ α)))))
      (qsyl (qmprIff (qput n) (qextMemCls Λₖ _ _))
    (qsyl (qiffMp (qsym37_1 A α _)) (QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (qmemGivenR _ α))
        (qiffMp (q10_23 _ _)))))
/-- If no predicative function gives R, then R⃗''V ⊂ γ ∪ ι'Λ, since every R⃗'x is Λ; -/
theorem qreferentsNone [Reducibility S] (R : Sym V (.rel k l)) (γ : Sym V (.cls (.cls k))) :
    QThm S (imp (.neg (symGiven R)) (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ κ)) :=
  qsyl (q10_11_21 fun θ => qsyl (qsyl (q10_11_21 fun φ => qsyl (QThm.mp (qholdsGivenM (Arg.app k φ) R (Arg.app l θ))
      (QL.t2_16 _ _)) (qiffMpr (qiffNeg (qmemReferents R _ _)))) (qiffMp (qsym24_15 ((qkfunReferents R).1 _))))
    (qsyl (qsyl (qiffMpr (qmemUnit _ Λₖ)) (qsyl (QThm.add _ _) (qiffMpr (qsym22_34 γ _ _)))) (QL.t2_02 _ _)))
    (qsyl (qiffMpr ((qrelReferents R).allImg 𝐕ₖ (qextMem (γ ∪ₖ symUnit Λₖ))))
      (qiffMpr ((qrelIota.is qgivenNull).at ((qmapUnionR γ).ext (qextSubR _)))))
/-- and the same for R⃖. -/
theorem qrelataNone [Reducibility S] (R : Sym V (.rel k l)) (γ : Sym V (.cls (.cls l))) :
    QThm S (imp (.neg (symGiven R)) (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ κ)) :=
  qsyl (q10_11_21 fun φ => qsyl (qsyl (q10_11_21 fun θ => qsyl (QThm.mp (qholdsGivenM (Arg.app k φ) R (Arg.app l θ))
      (QL.t2_16 _ _)) (qiffMpr (qiffNeg (qmemRelata R _ _)))) (qiffMp (qsym24_15 ((qkfunRelata R).1 _))))
    (qsyl (qsyl (qiffMpr (qmemUnit _ Λₖ)) (qsyl (QThm.add _ _) (qiffMpr (qsym22_34 γ _ _)))) (QL.t2_02 _ _)))
    (qsyl (qiffMpr ((qrelRelata R).allImg 𝐕ₖ (qextMem (γ ∪ₖ symUnit Λₖ))))
      (qiffMpr ((qrelIota.is qgivenNull).at ((qmapUnionR γ).ext (qextSubR _)))))
/-- ᗡ'Λ̇ and D'Λ̇ are Λ, as classes: ✱33·29 without C'Λ̇. -/
theorem qnullSides [Reducibility S] : QThm S (symCdomCls (Λ̇ₖ : Sym V (.rel k l)) =ₖ Λₖ) ∧
    QThm S (symDomCls (Λ̇ₖ : Sym V (.rel k l)) =ₖ Λₖ) :=
  have n := fun φ θ => qsym25_105 (S := S) ((Arg.isKind k).red_p φ) ((Arg.isKind l).red_p θ)
  ⟨QThm.mp (q10_11 fun θ => QThm.mp (QThm.mp (q10_11 fun φ => n φ θ) (qiffMpr (q10_252 _)))
      (qiffMpr (qiffNeg (qsym33_131 Λ̇ₖ _)))) (qiffMp (qsym24_15 (qkfunCdom.1 _))),
    QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp (q10_11 fun θ => n φ θ) (qiffMpr (q10_252 _)))
      (qiffMpr (qiffNeg (qsym33_13 Λ̇ₖ _)))) (qiffMp (qsym24_15 (qkfunDom.1 _)))⟩

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)

/-- ✱53·01 is not a theorem for every Lean function α of a class, in any system. -/
theorem not_qthm_star53_01_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ α) fun κ => pʻκ =ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- The same for ✱53·02. -/
theorem not_qthm_star53_02_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ α) fun κ => sʻκ =ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- ✱53·03 is not a theorem for every Lean function R of two classes, in any system. -/
theorem not_qthm_star53_03_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (ιₖ ʻₖ R) fun lam => ṗʻlam =ₖ R) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))

/-- The same for ✱53·04. -/
theorem not_qthm_star53_04_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (ιₖ ʻₖ R) fun lam => ṡʻlam =ₖ R) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))

/-- ✱53·1 is not a theorem for every Lean function α of a class, in any system, although a predicative function gives
    the other letter; -/
theorem not_qthm_star53_1_without_given_alpha (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ α) fun κ => symDesc (ιₖ ʻₖ 𝐕ₖ) fun μ => pʻ(κ ∪ₖ μ) =ₖ α ∩ₖ 𝐕ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedFst (qthm_withRed (h taggedCls)))

/-- nor for every one in the other place. -/
theorem not_qthm_star53_1_without_given_beta (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ 𝐕ₖ) fun κ => symDesc (ιₖ ʻₖ β) fun μ => pʻ(κ ∪ₖ μ) =ₖ 𝐕ₖ ∩ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSnd (qthm_withRed (h taggedCls)))

/-- ✱53·11 is not a theorem for every Lean function α of a class, in any system, although a predicative function gives
    the other letter; -/
theorem not_qthm_star53_11_without_given_alpha (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ α) fun κ => symDesc (ιₖ ʻₖ 𝐕ₖ) fun μ => sʻ(κ ∪ₖ μ) =ₖ α ∪ₖ 𝐕ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedFst (qthm_withRed (h taggedCls)))

/-- nor for every one in the other place. -/
theorem not_qthm_star53_11_without_given_beta (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ 𝐕ₖ) fun κ => symDesc (ιₖ ʻₖ β) fun μ => sʻ(κ ∪ₖ μ) =ₖ 𝐕ₖ ∪ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSnd (qthm_withRed (h taggedCls)))

/-- ✱53·12 is not a theorem for every Lean function R of two classes, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star53_12_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (ιₖ ʻₖ R) fun κ => symDesc (ιₖ ʻₖ 𝐕̇ₖ) fun μ => ṗʻ(κ ∪ₖ μ) =ₖ R ∩̇ₖ 𝐕̇ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedFst (qthm_withRed (h taggedRel)))

/-- nor for every one in the other place. -/
theorem not_qthm_star53_12_without_given_S (S : Sys tagModel.den) :
    ¬ ∀ T : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (ιₖ ʻₖ 𝐕̇ₖ) fun κ => symDesc (ιₖ ʻₖ T) fun μ => ṗʻ(κ ∪ₖ μ) =ₖ 𝐕̇ₖ ∩̇ₖ T) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedSnd (qthm_withRed (h taggedRel)))

/-- ✱53·13 is not a theorem for every Lean function R of two classes, in any system, although a predicative function
    gives the other letter; -/
theorem not_qthm_star53_13_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (ιₖ ʻₖ R) fun κ => symDesc (ιₖ ʻₖ 𝐕̇ₖ) fun μ => ṡʻ(κ ∪ₖ μ) =ₖ R ⊍ₖ 𝐕̇ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedFst (qthm_withRed (h taggedRel)))

/-- nor for every one in the other place. -/
theorem not_qthm_star53_13_without_given_S (S : Sys tagModel.den) :
    ¬ ∀ T : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (ιₖ ʻₖ 𝐕̇ₖ) fun κ => symDesc (ιₖ ʻₖ T) fun μ => ṡʻ(κ ∪ₖ μ) =ₖ 𝐕̇ₖ ⊍ₖ T) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedSnd (qthm_withRed (h taggedRel)))

/-- ✱53·14 is not a theorem for every Lean function α of a class, in any system. -/
theorem not_qthm_star53_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ιₖ ʻₖ α) fun μ => pʻ(κ ∪ₖ μ) =ₖ pʻκ ∩ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h Λₖ taggedCls)))

/-- The same for ✱53·15. -/
theorem not_qthm_star53_15_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (α : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ιₖ ʻₖ α) fun μ => sʻ(κ ∪ₖ μ) =ₖ sʻκ ∪ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h Λₖ taggedCls)))

/-- The same for ✱53·16 and R. -/
theorem not_qthm_star53_16_without_given (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.rel cl cl))) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (ιₖ ʻₖ R) fun μ => ṗʻ(lam ∪ₖ μ) =ₖ ṗʻlam ∩̇ₖ R) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h Λₖ taggedRel)))

/-- The same for ✱53·17 and R. -/
theorem not_qthm_star53_17_without_given (S : Sys tagModel.den) :
    ¬ ∀ (lam : Sym tagModel.den (.cls (.rel cl cl))) (R : Sym tagModel.den (.rel cl cl)),
      QThm S (symDesc (ιₖ ʻₖ R) fun μ => ṡʻ(lam ∪ₖ μ) =ₖ ṡʻlam ⊍ₖ R) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h Λₖ taggedRel)))

/-- ✱53·22 is not a theorem for every Lean function α of a class, in any system. -/
theorem not_qthm_star53_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (sʻ(ιₖ ʻʻₖ α) =ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qeqGivenR _ _))

/-- ✱53·221 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives y; -/
theorem not_qthm_star53_221_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ 𝐕ₖ) fun β =>
        symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ x)) fun γ => symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ 𝐕ₖ)) fun δ =>
          ιₖ ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedFst (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives x. -/
theorem not_qthm_star53_221_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ 𝐕ₖ) fun α => symDesc (ιₖ ʻₖ y) fun β =>
        symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ 𝐕ₖ)) fun γ => symDesc (symFnVia ιₖ (fun α => α) (ιₖ ʻₖ y)) fun δ =>
          ιₖ ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSnd (qthm_withRed (h taggedCls)))

/-- ✱53·222 is not a theorem for every Lean function α of a class, in any system: at κ = ι''α its conclusion asserts
    that a predicative function gives α. -/
theorem not_qthm_star53_222_without_given (S : Sys tagModel.den) :
    ¬ ∀ (κ : Sym tagModel.den (.cls (.cls cl))) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (κ =ₖ ιₖ ʻʻₖ α) (α =ₖ ιₖ̆ₖ ʻʻₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp ((Arg.isKind (.cls (.cls cl))).reflX (qsymGivenImg _ _))
      (qthm_withRed (h (ιₖ ʻʻₖ taggedCls) taggedCls))) (qeqGivenL _ _))

/-- ✱53·231 is not a theorem for every Lean function α of a class, in any system: if no predicative function gives α,
    then α has no members. -/
theorem not_qthm_star53_231_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (y : Sym tagModel.den cl),
      QThm S (iff (symAll fun x => imp (x ∈ₖ α) (x =ₖ y)) (.or (α =ₖ Λₖ) (symDesc (ιₖ ʻₖ y) fun β => α =ₖ β))) := fun
          h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls 𝐕ₖ)))
    (QThm.mp (qandI (qeqGivenL _ _) (qeqDescGiven _ _)) (QL.t3_44 _ _ _)) (qnoMembers taggedCls _))

/-- ✱53·24 is not a theorem for every Lean function κ of a class of classes, in any system: if no predicative function
    gives κ, then s'κ = Λ. -/
theorem not_qthm_star53_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ κ : Sym tagModel.den (.cls cl),
      QThm S (iff (sʻκ =ₖ Λₖ) (.or (κ =ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ)
        (symDesc (ιₖ ʻₖ (Λₖ : Sym tagModel.den cl)) fun μ => κ =ₖ μ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls)))
    (QThm.mp (qandI (qeqGivenL _ _) (qeqDescGiven _ _)) (QL.t3_44 _ _ _))
    (qsyl (qnoMembers taggedCls _) (qiffMpr (qsumNull taggedCls))))

/-- ✱53·301 is not a theorem for every Lean function x of a class, in any system. -/
theorem not_qthm_star53_301_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (R⃗ₖ ʻₖ x) fun β => R ʻʻₖ α =ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h Λ̇ₖ taggedCls)))

/-- ✱53·302 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives y; -/
theorem not_qthm_star53_302_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ 𝐕ₖ) fun β => symDesc (R⃗ₖ ʻₖ x) fun γ =>
        symDesc (R⃗ₖ ʻₖ 𝐕ₖ) fun δ => R ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedFst (qthm_withRed (h Λ̇ₖ taggedCls)))

/-- nor for every y, although one gives x. -/
theorem not_qthm_star53_302_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl (.cls cl))) (y : Sym tagModel.den (.cls cl)),
      QThm S (symDesc (ιₖ ʻₖ 𝐕ₖ) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (R⃗ₖ ʻₖ 𝐕ₖ) fun γ =>
        symDesc (R⃗ₖ ʻₖ y) fun δ => R ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSnd (qthm_withRed (h Λ̇ₖ taggedCls)))

/-- ✱53·33 is not a theorem for every Lean function κ of a class of classes, in any system. -/
theorem not_qthm_star53_33_without_given (S : Sys tagModel.den) :
    ¬ ∀ κ : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ κ) fun α => symDesc (ιₖ ʻₖ sʻκ) fun β => 𝐬ₖ ʻʻₖ α =ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- ✱53·34 is not a theorem for every Lean function κ of a class of classes, in any system, although a predicative
    function gives λ; -/
theorem not_qthm_star53_34_without_given_kappa (S : Sys tagModel.den) :
    ¬ ∀ κ : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ κ) fun α => symDesc (ιₖ ʻₖ (𝐕ₖ : Sym tagModel.den (.cls cl))) fun β => symDesc
          (ιₖ ʻₖ sʻκ) fun γ =>
        symDesc (ιₖ ʻₖ sʻ(𝐕ₖ : Sym tagModel.den (.cls cl))) fun δ => 𝐬ₖ ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedFst (qthm_withRed (h taggedCls)))

/-- nor for every λ, although one gives κ. -/
theorem not_qthm_star53_34_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ lam : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ (𝐕ₖ : Sym tagModel.den (.cls cl))) fun α => symDesc (ιₖ ʻₖ lam) fun β => symDesc
          (ιₖ ʻₖ sʻ(𝐕ₖ : Sym tagModel.den (.cls cl))) fun γ =>
        symDesc (ιₖ ʻₖ sʻlam) fun δ => 𝐬ₖ ʻʻₖ (α ∪ₖ β) =ₖ γ ∪ₖ δ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSnd (qthm_withRed (h taggedCls)))

/-- The same for ✱53·35 and κ, by its first link; -/
theorem not_qthm_star53_35_without_given_kappa (S : Sys tagModel.den) :
    ¬ ∀ κ : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (symDesc (ιₖ ʻₖ κ) fun α => symDesc (ιₖ ʻₖ (𝐕ₖ : Sym tagModel.den (.cls cl))) fun β => sʻ(𝐬ₖ ʻʻₖ (α ∪ₖ β)) =ₖ
            sʻκ ∪ₖ sʻ(𝐕ₖ : Sym tagModel.den (.cls cl)))
        (sʻκ ∪ₖ sʻ(𝐕ₖ : Sym tagModel.den (.cls cl)) =ₖ sʻ(κ ∪ₖ (𝐕ₖ : Sym tagModel.den (.cls cl))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedFst (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_26 _ _)))

/-- and λ. -/
theorem not_qthm_star53_35_without_given_lambda (S : Sys tagModel.den) :
    ¬ ∀ lam : Sym tagModel.den (.cls cl),
      QThm S (QF.and
        (symDesc (ιₖ ʻₖ (𝐕ₖ : Sym tagModel.den (.cls cl))) fun α => symDesc (ιₖ ʻₖ lam) fun β => sʻ(𝐬ₖ ʻʻₖ (α ∪ₖ β))
            =ₖ sʻ(𝐕ₖ : Sym tagModel.den (.cls cl)) ∪ₖ sʻlam)
        (sʻ(𝐕ₖ : Sym tagModel.den (.cls cl)) ∪ₖ sʻlam =ₖ sʻ((𝐕ₖ : Sym tagModel.den (.cls cl)) ∪ₖ lam))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSnd (QThm.mp (qthm_withRed (h taggedCls)) (QL.t3_26 _ _)))

/-- ✱53·61 is not a theorem for every Lean function α of a class, in any system, although a predicative function gives
    R: at R = Λ̇, if none gives α. -/
theorem not_qthm_star53_61_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (ᗡₖ ʻₖ R) fun β => β ⊂ₖ α) (symDesc (ᗡₖ ʻₖ R) fun β => β ≠ₖ α))
        (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ α =ₖ R⃗ₖ ʻʻₖ β ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
    (qdescOut _ fun _ => qneedImg _ _ _) (qcomp
      (qput (QThm.mp (QThm.mp (qsym24_12 _) (qiffMpr (QThm.mp (qnullSides (l := cl) (k := cl)).1
          (qextSubL taggedCls _ _))))
        (qiffMpr ((qrelCdom.is qgivenRNull).at (qextSubL taggedCls)))))
      (qsyl (QThm.mp (qeqGivenR _ taggedCls) (QL.t2_16 _ _))
          (qiffMpr ((qrelCdom.is qgivenRNull).at (qextNe taggedCls))))))

/-- The same for ✱53·611. -/
theorem not_qthm_star53_611_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (QF.and (symDesc (𝐃ₖ ʻₖ R) fun β => β ⊂ₖ α) (symDesc (𝐃ₖ ʻₖ R) fun β => β ≠ₖ α))
        (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ α =ₖ R⃖ₖ ʻʻₖ β ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h Λ̇ₖ taggedCls))
    (qdescOut _ fun _ => qneedImg _ _ _) (qcomp
      (qput (QThm.mp (QThm.mp (qsym24_12 _) (qiffMpr (QThm.mp (qnullSides (l := cl) (k := cl)).2
          (qextSubL taggedCls _ _))))
        (qiffMpr ((qrelDom.is qgivenRNull).at (qextSubL taggedCls)))))
      (qsyl (QThm.mp (qeqGivenR _ taggedCls) (QL.t2_16 _ _))
          (qiffMpr ((qrelDom.is qgivenRNull).at (qextNe taggedCls))))))

/-- ✱53·614 is not a theorem for every Lean function R of two classes, in any system. -/
theorem not_qthm_star53_614_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (ᗡₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ β =ₖ (R⃗ₖ ʻʻₖ 𝐕ₖ) −ₖ κ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))

/-- The same for ✱53·615. -/
theorem not_qthm_star53_615_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl),
      QThm S (symDesc (𝐃ₖ ʻₖ R) fun β => symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ β =ₖ (R⃖ₖ ʻʻₖ 𝐕ₖ) −ₖ κ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (qthm_withRed (h taggedRel)))

/-- ✱53·62 is not a theorem for every Lean function R of two classes, in any system: if no predicative function gives
    R, then R⃗''V ⊂ γ ∪ ι'Λ. -/
theorem not_qthm_star53_62_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (γ : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (symDesc (ᗡₖ ʻₖ R) fun β => R⃗ₖ ʻʻₖ β ⊂ₖ γ)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃗ₖ ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel Λₖ))) (qcdomGiven _ _) (qreferentsNone _ _))

/-- The same for ✱53·621. -/
theorem not_qthm_star53_621_without_given (S : Sys tagModel.den) :
    ¬ ∀ (R : Sym tagModel.den (.rel cl cl)) (γ : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (symDesc (𝐃ₖ ʻₖ R) fun β => R⃖ₖ ʻʻₖ β ⊂ₖ γ)
        (symDesc (ιₖ ʻₖ Λₖ) fun κ => R⃖ₖ ʻʻₖ 𝐕ₖ ⊂ₖ γ ∪ₖ κ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedRel Λₖ))) (qdomGiven _ _) (qrelataNone _ _))

end CounterModels
end PM

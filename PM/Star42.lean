import PM.Star41
/-!
  ✱42: miscellaneous propositions (1910 print, pp. 336–339; summary p. 336, numbered items pp. 336–339). The print has
  9 numbered items, the propositions ✱42·1 to ✱42·31, and no definition. All 9 are proved here.

  "They are concerned chiefly with classes of classes of classes, or with relations of relations of relations" (p.
  336). ✱42·1 to ✱42·13 are the associative laws for s, p, ṡ and ṗ. s''κ and p''κ need s and p as relations, which PM
  takes "to be also defined" (p. 318); they are `QF.symSumOf` and `QF.symProductOf`.

  Kinds of argument. In ✱42·1 and ✱42·11 κ is a class of classes of classes of things of any kind, in ✱42·12 and
  ✱42·13 λ is a class of classes of relations of things of any two kinds. In ✱42·2 P relates relations of things of
  one kind to such relations, and in ✱42·21 and ✱42·22 it is a like relation one step up. PM writes C and F for the
  relations of ✱33·03 and ✱33·04 at each of these types, F² for F ❘ F and F³ for F² ❘ F, where the factors are of
  different types; these are `QF.symFieldSq` and `QF.symFieldCube`.

  Conditions that PM does not print. ✱42·2, ✱42·21 and ✱42·22 have one: some φ! gives P (`symGiven P`). C'P is
  (ιγ)(γCP), and a proposition about it asserts that P is so given (`qfieldGiven`). The premise is proved for a
  relation of relations between terms that `RelExpr` builds in each of its arguments (`Arg.given_relRelExpr`), so that
  for these ✱42·2 holds as printed (`check_star42_2_relExpr`), and in general for a relation that is extensional in
  both terms (`qgivenRel`). For the P of ✱42·21 and ✱42·22, one step higher, the repository has no proof that every
  expression of PM's notation is extensional. Without the premise the three are not theorems for every Lean function
  (the counter-models at the end). The other six hold for any Lean functions that stand for symbols of their kinds.

  Scope, as in PM/Star41.lean. In a chain each link is a proposition, and C'P has the link it stands in as its scope,
  once for each time it is printed there. C'ṡ'C'P is C'(ṡ'(C'P)): by ✱30·02 the inner C'P has the scope γC(ṡ'C'P), and
  the outer description that of the link (`QF.symFnVia`). A chain is the product of its links, grouped from the left.

  The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the Gutenberg
  #78050 transcription, and the print is followed: in ✱42·2, ✱42·21 and ✱42·22 it has the arrow of F²⃗ and F³⃗ over F
  with its exponent, and the transcription over F alone. The authors' published lists have no entry for these pages,
  and the second edition changes no statement (1925, pp. 320–323).

  The ledger `data/star42_ledger.json` has a row for each proof of a numbered proposition, which
  compares its citations with those of PM's Dem. or hint where PM gives one. The row and the
  docstring describe some differences of steps. Names: `q42_1` is ✱42·1, and so on. PM's λ is `lam`.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- s, the relation of s'κ to κ (p. 318). -/
@[reducible] def symSumOf : Sym V (.rel (.cls k) (.cls (.cls k))) := fun α κ => symEq α (sʻκ)
/-- p, the relation of p'κ to κ (p. 318). -/
@[reducible] def symProductOf : Sym V (.rel (.cls k) (.cls (.cls k))) := fun α κ => symEq α (pʻκ)
/-- F² = F | F (✱34·02), the second F being that of relations between relations. -/
@[reducible] def symFieldSq : Sym V (.rel k (.rel (.rel k k) (.rel k k))) := symRProd symFieldOf symFieldOf
/-- F³ = F² | F (✱34·03). -/
@[reducible] def symFieldCube : Sym V (.rel k (.rel (.rel (.rel k k) (.rel k k)) (.rel (.rel k k) (.rel k k)))) :=
  symRProd symFieldSq symFieldOf
end QF

/-- s as a relation -/
scoped notation "𝐬ₖ" => QF.symSumOf
/-- p as a relation -/
scoped notation "𝐩ₖ" => QF.symProductOf
/-- F² -/
scoped notation "𝐅²ₖ" => QF.symFieldSq
/-- F³ -/
scoped notation "𝐅³ₖ" => QF.symFieldCube

variable {V : Ty → Type} {S : Sys V} {k l : Arg}

/-- s belongs to s'κ as a function of κ, -/
theorem qrelSum [Reducibility S] : KRel S (𝐬ₖ : Sym V (.rel (.cls k) (.cls (.cls k)))) symSum :=
  KFun.toRel ⟨qgivenSum, qsumCongr⟩
/-- and p to p'κ. -/
theorem qrelProduct [Reducibility S] : KRel S (𝐩ₖ : Sym V (.rel (.cls k) (.cls (.cls k)))) symProduct :=
  KFun.toRel ⟨qgivenProduct, qproductCongr⟩

/-! ## ✱42·1 to ✱42·13: the associative laws -/

/-- ✱42·1 `⊢ . s's''κ = s's'κ`. "Here κ must, for significance, be a class of classes of classes" (p. 336). s is the
    relation of s'κ to κ (p. 318). The lines are PM's. -/
theorem q42_1 [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))) : QThm S (sʻ𝐬ₖ ʻʻₖ κ =ₖ sʻsʻκ) :=
  qsymEqI (qgivenSum _) (qgivenSum _) fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ sʻ𝐬ₖ ʻʻₖ κ)
        ≡ symEx (fun α => QF.and (α ∈ₖ κ) (x ∈ₖ sʻα)) := qrelSum.sumAt κ φ         -- ✱40·4
      _ ≡ symEx (fun α => QF.and (α ∈ₖ κ) (symEx fun ξ => QF.and (ξ ∈ₖ α) (x ∈ₖ ξ))) :=
          q10_11_281 fun θ => qandCongrR _ (q40_11 (Arg.app (.cls (.cls k)) θ) x)  -- [✱40·11]
      _ ≡ symEx (fun ξ => QF.and (symEx fun α => QF.and (α ∈ₖ κ) (ξ ∈ₖ α)) (x ∈ₖ ξ)) := qiffSymm (qexThrough _ _ _)
                                                                                  -- [✱11·6]
      _ ≡ symEx (fun ξ => QF.and (ξ ∈ₖ sʻκ) (x ∈ₖ ξ)) :=
          q10_11_281 fun η => qandCongrL _ (qiffSymm (q40_11 κ (Arg.app (.cls k) η)))  -- [✱40·11]
      _ ≡ (x ∈ₖ sʻsʻκ) := qiffSymm (q40_11 _ x)                                   -- [✱40·11]

/-- ✱42·11 `⊢ . p'p''κ = p's'κ`. The lines are PM's. p is the relation of p'κ to κ (p. 318). -/
theorem q42_11 [Reducibility S] (κ : Sym V (.cls (.cls (.cls k)))) : QThm S (pʻ𝐩ₖ ʻʻₖ κ =ₖ pʻsʻκ) :=
  qsymEqI (qgivenProduct _) (qgivenProduct _) fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ pʻ𝐩ₖ ʻʻₖ κ)
        ≡ symAll (fun β => imp (β ∈ₖ κ) (x ∈ₖ pʻβ)) := qrelProduct.productAt κ φ   -- ✱40·41
      _ ≡ symAll (fun β => symAll fun γ => imp (QF.and (β ∈ₖ κ) (γ ∈ₖ β)) (x ∈ₖ γ)) :=
          qiffTrans (q10_11_271 fun θ => QThm.mp (qproductAt (Arg.app (.cls (.cls k)) θ) φ) (QL.t4_85 _ _ _))
            (qiffSymm (q11_62 _ _ _))                                             -- [✱40·1.✱11·62]
      _ ≡ symAll (fun γ => imp (symEx fun β => QF.and (β ∈ₖ κ) (γ ∈ₖ β)) (x ∈ₖ γ)) :=
          qiffTrans (q11_2 _) (q10_11_271 fun _ => q10_23 _ _)                    -- [✱11·2.✱10·23]
      _ ≡ symAll (fun γ => imp (γ ∈ₖ sʻκ) (x ∈ₖ γ)) :=
          q10_11_271 fun η => QThm.mp (qiffSymm (q40_11 κ (Arg.app (.cls k) η))) (QL.t4_84 _ _ _)  -- [✱40·11]
      _ ≡ (x ∈ₖ pʻsʻκ) := qiffSymm (qproductAt _ φ)                               -- [✱40·1]

/-- ✱42·12 `⊢ . ṡ'ṡ''λ = ṡ's'λ`. λ is a class of classes of relations. The first line uses ✱38·13 and ✱13·195 beside
    ✱41·11, and the third ✱11·6 beside ✱40·11; the Dem. names none of the three. The lines are PM's otherwise. -/
theorem q42_12 [Reducibility S] (lam : Sym V (.cls (.cls (.rel k l)))) : QThm S (ṡʻ𝐬̇ₖ ʻʻₖ lam =ₖ ṡʻsʻlam) :=
  qsymEqRI (qgivenRSum _) (qgivenRSum _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṡʻ𝐬̇ₖ ʻʻₖ lam) y
        ≡ symEx (fun μ => QF.and (μ ∈ₖ lam) (symHolds x (ṡʻμ) y)) := qrelRSum.rsumAt lam x y  -- ✱41·11
      _ ≡ symEx (fun μ => QF.and (μ ∈ₖ lam) (symEx fun P => QF.and (P ∈ₖ μ) (symHolds x P y))) :=
          q10_11_281 fun σ => qandCongrR _ (q41_11 (Arg.app (.cls (.rel k l)) σ) x y)  -- [✱41·11]
      _ ≡ symEx (fun P => QF.and (P ∈ₖ sʻlam) (symHolds x P y)) :=
          qiffTrans (qiffSymm (qexThrough _ _ _)) (q10_11_281 fun ρ => qandCongrL _
              (qiffSymm (q40_11 lam (Arg.app (.rel k l) ρ))))
                                                                                  -- [✱40·11]
      _ ≡ symHolds x (ṡʻsʻlam) y := qiffSymm (q41_11 _ x y)                       -- [✱41·11]

/-- ✱42·13 `⊢ . ṗ'ṗ''λ = ṗ's'λ`. The first line uses ✱37·63 beside ✱41·1, and the second ✱11·62; the Dem. names
    neither. The lines are PM's otherwise. -/
theorem q42_13 [Reducibility S] (lam : Sym V (.cls (.cls (.rel k l)))) : QThm S (ṗʻ𝐩̇ₖ ʻʻₖ lam =ₖ ṗʻsʻlam) :=
  qsymEqRI (qgivenRProduct _) (qgivenRProduct _) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app l θ
    calc symHolds x (ṗʻ𝐩̇ₖ ʻʻₖ lam) y
        ≡ symAll (fun μ => imp (μ ∈ₖ lam) (symHolds x (ṗʻμ) y)) := qrelRProduct.rproductAt lam φ θ  -- ✱41·1
      _ ≡ symAll (fun μ => symAll fun R => imp (QF.and (μ ∈ₖ lam) (R ∈ₖ μ)) (symHolds x R y)) :=
          qiffTrans (q10_11_271 fun σ => QThm.mp (qRProductAt (Arg.app (.cls (.rel k l)) σ) φ θ) (QL.t4_85 _ _ _))
            (qiffSymm (q11_62 _ _ _))                                             -- [✱41·1]
      _ ≡ symAll (fun R => imp (symEx fun μ => QF.and (μ ∈ₖ lam) (R ∈ₖ μ)) (symHolds x R y)) :=
          qiffTrans (q11_2 _) (q10_11_271 fun _ => q10_23 _ _)                    -- [✱11·2.✱10·23]
      _ ≡ symAll (fun R => imp (R ∈ₖ sʻlam) (symHolds x R y)) :=
          q10_11_271 fun ρ => QThm.mp (qiffSymm (q40_11 lam (Arg.app (.rel k l) ρ))) (QL.t4_84 _ _ _)  -- [✱40·11]
      _ ≡ symHolds x (ṗʻsʻlam) y := qiffSymm (qRProductAt _ φ θ)                  -- [✱41·1]

/-! ## ✱42·2 to ✱42·22: relations between relations -/

/-- s'C''α as a function of α -/
theorem qmapSumField [Reducibility S] : KMap S fun α : Sym V (.cls (.rel k k)) => sʻ𝐂ₖ ʻʻₖ α := .comp qmapSum
    (qmapImg 𝐂ₖ)
/-- C'P, for a P that a predicative function gives, -/
theorem qisField [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    KIs S (𝐂ₖ ʻₖ P) (symFldCls P) := qrelField.is hP
/-- and C'ṡ'(ια)(Φα), if (ια)(Φα) = α. -/
theorem qisFieldSum [Reducibility S] {Φ : Sym V (.cls (.rel k k)) → QF V} {α : Sym V (.cls (.rel k k))}
    (h : KIs S Φ α) : KIs S (symFnVia 𝐂ₖ symRSum Φ) (symFldCls (ṡʻα)) := qrelField.via qkfunRSum h

/-- ✱42·2 `⊢ . C'ṡ'C'P = s'C''C'P = F''C'P = F²⃗'P`. "This proposition assumes that P is a relation between relations"
    (p. 338). The three links are grouped from the left. C'P has the link it stands in as its scope, but in C'ṡ'C'P,
    where by ✱30·02 it is that of γC(ṡ'C'P). The lines are PM's, for the class put for C'P; ✱33·5 is used as C'P =
    x̂(xFP), and ✱37·38 as ✱37·3 with F for both relations, the two F being of different types. P has the premise that
    some φ! gives it, which PM does not print (`not_qthm_star42_2_without_given`). -/
theorem q42_2 [Reducibility S] {P : Sym V (.rel (.rel k k) (.rel k k))} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (QF.and
      (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ => symDesc (𝐂ₖ ʻₖ P) fun α => γ =ₖ sʻ𝐂ₖ ʻʻₖ α)
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ β))
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ P) fun γ => 𝐅ₖ ʻʻₖ α =ₖ γ)) :=
  have c := qisField hP
  have h3 : QThm S (𝐅ₖ ʻʻₖ symFldCls P =ₖ symRefCls 𝐅²ₖ P) :=
    qsymEqTrans (QThm.mp (qfieldReferents hP) (qmapImg 𝐅ₖ _ _))                    -- ✱33·5
      (qsymEqSymm (qsym37_3 𝐅ₖ 𝐅ₖ P))                                             -- [✱37·38] (3)
  qandI (qandI
      ((qisFieldSum c).eq c .id qmapSumField
        ((qisField (qgivenRSum _)).outL .id (q41_45 (symFldCls P))))              -- ✱41·45 (1)
      (c.eq c qmapSumField (qmapImg 𝐅ₖ) (q40_56 (symFldCls P))))                  -- ✱40·56 (2)
    (c.eq ((qrelReferents 𝐅²ₖ).is hP) (qmapImg 𝐅ₖ) .id h3)                         -- (1).(2).(3)

/-- ✱42·21 `⊢ . s'C'''C''C'P = C''s'C''C'P = C''C'ṡ'C'P = C''F''C'P = C''F²⃗'P`. P is "a relation of relations of
    relations" (p. 339). The four links are grouped from the left; the first is ✱40·38 turned, and C'' is taken of the
    members of ✱42·2 for the others. P has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star42_21_without_given`). -/
theorem q42_21 [Reducibility S]
    {P : Sym V (.rel (.rel (.rel k k) (.rel k k)) (.rel (.rel k k) (.rel k k)))} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (QF.and (QF.and
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => sʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ β)
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ => 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ))
      (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ => symDesc (𝐂ₖ ʻₖ P) fun α => 𝐂ₖ ʻʻₖ γ =ₖ 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α))
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ P) fun γ => 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ)) :=
  have c := qisField hP
  have d := qisFieldSum c
  have e := (qrelReferents (S := S) 𝐅²ₖ).is hP
  have h := q42_2 hP                                                              -- ✱42·2
  have l1 := d.out c .id qmapSumField (QThm.mp (QThm.mp h (QL.t3_26 _ _)) (QL.t3_26 _ _))
  have l2 := c.out c qmapSumField (qmapImg 𝐅ₖ) (QThm.mp (QThm.mp h (QL.t3_26 _ _)) (QL.t3_27 _ _))
  have l3 := c.out e (qmapImg 𝐅ₖ) .id (QThm.mp h (QL.t3_27 _ _))
  have h1 := qsymEqSymm (q40_38 𝐂ₖ (𝐂ₖ ʻʻₖ symFldCls P))                          -- ✱40·38 (1)
  have m := qmapImg (S := S) (𝐂ₖ : Sym V (.rel (.cls k) (.rel k k)))
  have hs : KMap S fun α : Sym V (.cls (.rel (.rel k k) (.rel k k))) => sʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α :=
    .comp qmapSum (.comp (qmapImg (symEps 𝐂ₖ)) (qmapImg 𝐂ₖ))
  qandI (qandI (qandI (c.eq c hs (.comp m qmapSumField) h1)                       -- (1).✱42·2
    (c.eq d (.comp m qmapSumField) m (m.put (qsymEqSymm l1))))
    (d.eq c m (.comp m (qmapImg 𝐅ₖ)) (m.put (qsymEqTrans l1 l2))))
    (c.eq e (.comp m (qmapImg 𝐅ₖ)) m (m.put l3))

/-- P = Q . ⊃ . the class of the terms that have P to Z is that of the terms that have Q to Z. -/
theorem qreferentsPut [Reducibility S] {P Q : Sym V (.rel k l)} (h : QThm S (P =ₖ Q)) (Z : Sym V l) :
    QThm S (symRefCls P Z =ₖ symRefCls Q Z) :=
  qsymEqI ((qkfunReferents P).1 Z) ((qkfunReferents Q).1 Z) fun φ => qiffTrans (qmemReferents P (Arg.app k φ) Z)
    (qiffTrans (QThm.mp h (qextHoldsAny (Arg.app k φ) Z P Q)) (qiffSymm (qmemReferents Q (Arg.app k φ) Z)))

/-- ✱42·22 `⊢ . s's'C'''C''C'P = s'C''s'C''C'P = s'C''C'ṡ'C'P = C'ṡ'C'ṡ'C'P = s'C''F''C'P = F''F''C'P = F''F²⃗'P =
    F³⃗'P` [✱42·21 . ✱41·45 . ✱40·56 . ✱42·2 . ✱37·3] The seven links are grouped from the left. The last uses ✱34·21
    beside ✱37·3: F³ is F² ❘ F (✱34·03), and ✱37·3 gives the link for F ❘ F². P has the premise that some φ! gives it,
    which PM does not print (`not_qthm_star42_22_without_given`). -/
theorem q42_22 [Reducibility S]
    {P : Sym V (.rel (.rel (.rel k k) (.rel k k)) (.rel (.rel k k) (.rel k k)))} (hP : QThm S (symGiven P)) :
    QThm S (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => sʻsʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α =ₖ sʻ𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ β)
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ => sʻ𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ α =ₖ sʻ𝐂ₖ ʻʻₖ γ))
      (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ =>
        symDesc (symFnVia 𝐂ₖ symRSum (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P))) fun δ => sʻ𝐂ₖ ʻʻₖ γ =ₖ δ))
      (symDesc (symFnVia 𝐂ₖ symRSum (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P))) fun δ =>
        symDesc (𝐂ₖ ʻₖ P) fun α => δ =ₖ sʻ𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α))
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => sʻ𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ 𝐅ₖ ʻʻₖ β))
      (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ P) fun γ => 𝐅ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ γ))
      (symDesc (𝐅²ₖ⃗ₖ ʻₖ P) fun γ => symDesc (𝐅³ₖ⃗ₖ ʻₖ P) fun δ => 𝐅ₖ ʻʻₖ γ =ₖ δ)) :=
  have c := qisField hP
  have d := qisFieldSum c
  have b := qisFieldSum d
  have e := (qrelReferents (S := S) 𝐅²ₖ).is hP
  have m := qmapImg (S := S) (𝐂ₖ : Sym V (.rel (.cls k) (.rel k k)))
  have f := qmapImg (S := S) (𝐅ₖ : Sym V (.rel k (.rel k k)))
  have hs : KMap S fun α : Sym V (.cls (.rel (.rel k k) (.rel k k))) => sʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α :=
    .comp qmapSum (.comp (qmapImg (symEps 𝐂ₖ)) (qmapImg 𝐂ₖ))
  have h := q42_21 hP                                                             -- ✱42·21
  have l1 := c.out c hs (.comp m qmapSumField) (QThm.mp (QThm.mp (QThm.mp h (QL.t3_26 _ _)) (QL.t3_26 _ _))
      (QL.t3_26 _ _))
  have l2 := c.out d (.comp m qmapSumField) m (QThm.mp (QThm.mp (QThm.mp h (QL.t3_26 _ _)) (QL.t3_26 _ _))
      (QL.t3_27 _ _))
  have l3 := d.out c m (.comp m (qmapImg 𝐅ₖ)) (QThm.mp (QThm.mp h (QL.t3_26 _ _)) (QL.t3_27 _ _))
  have l4 := c.out e (qmapImg 𝐅ₖ) .id (QThm.mp (q42_2 hP) (QL.t3_27 _ _))          -- ✱42·2
  have a := (qisField (qgivenRSum _)).outL .id (q41_45 (symFldCls (ṡʻsymFldCls P)))  -- ✱41·45
  have t := qsymEqTrans (qreferentsPut (qsym34_21 𝐅ₖ 𝐅ₖ 𝐅ₖ) P) (qsym37_3 𝐅ₖ 𝐅²ₖ P)  -- ✱37·3
  have sm := qmapSumField (S := S) (V := V) (k := k)
  have sc := fun {j : Arg} {G : Sym V j → Sym V (.cls (.rel k k))} (hG : KMap S G) =>
    KMap.comp (F := fun α => sʻ𝐂ₖ ʻʻₖ α) sm hG
  qandI (qandI (qandI (qandI (qandI (qandI
    (c.eq c (.comp qmapSum hs) (sc qmapSumField) (qmapSum.put l1))
    (c.eq d (sc qmapSumField) sm (qmapSum.put l2)))
    (d.eq b sm .id (qsymEqSymm a)))
    (b.eq c .id (sc (qmapImg 𝐅ₖ)) (qsymEqTrans a (qmapSum.put l3))))
    (c.eq c (sc (qmapImg 𝐅ₖ)) (.comp f (qmapImg 𝐅ₖ)) (q40_56 (𝐅ₖ ʻʻₖ symFldCls P))))  -- ✱40·56
    (c.eq e (.comp f (qmapImg 𝐅ₖ)) f (f.put l4)))
    (e.eq ((qrelReferents 𝐅³ₖ).is hP) f .id (qsymEqSymm t))

/-! ## ✱42·3 and ✱42·31 -/

/-- ✱42·3 `⊢ . s's''R⃗''α = s'R''α`. R relates classes to something. The lines are PM's. -/
theorem q42_3 [Reducibility S] (R : Sym V (.rel (.cls k) l)) (α : Sym V (.cls l)) :
    QThm S (sʻ𝐬ₖ ʻʻₖ R⃗ₖ ʻʻₖ α =ₖ sʻR ʻʻₖ α) :=
  qsymEqTrans (q42_1 (R⃗ₖ ʻʻₖ α)) (qmapSum.put (q40_5 R α))                         -- ✱42·1 [✱40·5]

/-- ✱42·31 `⊢ . s's''R⃖''α = s'R̆''α` [Proof as in ✱42·3] The lines of ✱42·3, with ✱40·52 for ✱40·5. R relates
    something to classes. -/
theorem q42_31 [Reducibility S] (R : Sym V (.rel k (.cls l))) (α : Sym V (.cls k)) :
    QThm S (sʻ𝐬ₖ ʻʻₖ R⃖ₖ ʻʻₖ α =ₖ sʻR̆ₖ ʻʻₖ α) :=
  qsymEqTrans (q42_1 (R⃖ₖ ʻʻₖ α)) (qmapSum.put (q40_52 R α))                        -- ✱42·1 . ✱40·52

/-! ## The definitions and some instances checked -/

/-- ✱42·1 for a class of classes of classes of terms, x ∈ s's''κ and x ∈ s's'κ written out. -/
theorem check_star42_1_terms [Reducibility S] {a : Ty} (κ : Sym V (.cls (.cls (.cls (.ind a))))) (x : V a) :
    QThm S (iff (x ∈ (sʻ𝐬ₖ ʻʻₖ κ : V a → QF V)) (clsEx fun ξ => QF.and
      (symEx (k := .cls (.cls (.ind a))) fun α => QF.and (α ∈ₖ κ) (ξ ∈ α)) (x ∈ ξ))) :=
  qiffTrans (QThm.mp (q42_1 κ) (qextMemCls (k := .ind a) x _ _)) (qiffTrans (q40_11 (k := .ind a) (sʻκ) x)
    (q10_11_281 fun η => qandCongrL _ (q40_11 κ (Arg.app (.cls (.ind a)) η))))

/-- A relation between relations between terms that `RelExpr` builds in each of its arguments is given by some φ!, so
    that the premise of ✱42·2 holds for it. -/
theorem Arg.given_relRelExpr [Reducibility S] {a b c d : Ty} {P : (V a → V b → QF V) → (V c → V d → QF V) → QF V}
    (h1 : ∀ T, RelExpr fun R => P R T) (h2 : ∀ R, RelExpr (P R)) :
    QThm S (symGiven (k := .rel (.rel (.ind a) (.ind b)) (.rel (.ind c) (.ind d))) P) :=
  qgivenRel (k := .rel (.ind a) (.ind b)) (l := .rel (.ind c) (.ind d))
    (fun T => qrel21_18 (fun R => P R T) (relExpr_ext (h1 T))) fun R => qrel21_18 (P R) (relExpr_ext (h2 R))

/-- ✱42·2 for such a relation, with no premise about what is derivable. -/
theorem check_star42_2_relExpr [Reducibility S] {a : Ty} {P : (V a → V a → QF V) → (V a → V a → QF V) → QF V}
    (h1 : ∀ T, RelExpr fun R => P R T) (h2 : ∀ R, RelExpr (P R)) :
    let P' : Sym V (.rel (.rel (.ind a) (.ind a)) (.rel (.ind a) (.ind a))) := P
    QThm S (QF.and (QF.and
      (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P')) fun γ => symDesc (𝐂ₖ ʻₖ P') fun α => γ =ₖ sʻ𝐂ₖ ʻʻₖ α)
      (symDesc (𝐂ₖ ʻₖ P') fun α => symDesc (𝐂ₖ ʻₖ P') fun β => sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ β))
      (symDesc (𝐂ₖ ʻₖ P') fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ P') fun γ => 𝐅ₖ ʻʻₖ α =ₖ γ)) :=
  q42_2 (k := .ind a) (Arg.given_relRelExpr h1 h2)

/-! ## What the premise of ✱42·2 to ✱42·22 is for -/

/-- A proposition about C'P asserts that P is given by a predicative function. -/
theorem qfieldGiven [Reducibility S] (P : Sym V (.rel k k)) (G : Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc (𝐂ₖ ʻₖ P) G) (symGiven P)) := qsyl (Kind.descE _) (qfnGiven 𝐂ₖ P)

section CounterModels
/-- The formula p with each φ!(x, y) in it replaced by the proposition that the predicative function φ has the tag
    `false`, at the variables of `tagModel` (PM/Models/Finite.lean): a Lean function that looks at how a relation is
    written, as `tagExpr` looks at a class. -/
def retag : QF tagModel.den → QF tagModel.den
  | .app2 (a := a) (b := b) (k := j) f _ _ => .app1 (a := Ty.fn2 a b j) (k := 0) (tagModel.lam1 fun f => !f.2) f
  | .atom s xs => .atom s xs
  | .app1 f x => .app1 f x
  | .neg p => .neg (retag p)
  | .or p q => .or (retag p) (retag q)
  | .all φ => .all fun x => retag (φ x)

/-- If X̂Ŷ(FX) is given by a predicative function, F is the same for identical X. -/
theorem qleftGives [Reducibility S] (F : Sym V k → QF V) (o : V l.ty)
    (h : QThm S (symGiven (k := .rel k l) fun X _ => F X)) (φ θ : V k.ty) :
    QThm S (imp (Arg.app k φ =ₖ Arg.app k θ) (iff (F (Arg.app k φ)) (F (Arg.app k θ)))) :=
  have r := fun φ => QThm.mp h ((Arg.isRel k l).holdsRed (Arg.isKind k) (Arg.isKind l) (fun X _ => F X) φ o)
  qimpIffTransL (qiffSymm (r φ)) (qimpIffTransR (qextHoldsL (fun X _ => F X) (Arg.app l o) (Arg.app k φ)
      (Arg.app k θ)) (r θ))

/-- R̂T̂(…): a relation between relations between terms that says of R how it is written. -/
@[reducible] def writtenRel : Sym tagModel.den (.rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind))) :=
  fun R _ => retag (R () ())
/-- That some φ! gives it is not a theorem of any system. -/
theorem not_qthm_writtenRel_given (S : Sys tagModel.den) : ¬ QThm S (symGiven writtenRel) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let φ : tagModel.den (Ty.pred2 .ind .ind) := tagModel.lam2 fun _ _ => true
  let θ : tagModel.den (Ty.pred2 .ind .ind) := (φ.1, true)
  not_qthm_of_countermodel tagModel rfl (qleftGives (S := ⟨S.compr, true, S.style⟩) (k := .rel (.ind .ind) (.ind .ind))
    (l := .rel (.ind .ind) (.ind .ind)) (fun R => retag (R () ())) φ (qthm_withRed h) φ θ)

/-- ✱42·2 is not a theorem for every Lean function P of two relations, in any system. -/
theorem not_qthm_star42_2_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind))),
      QThm S (QF.and (QF.and
        (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ => symDesc (𝐂ₖ ʻₖ P) fun α => γ =ₖ sʻ𝐂ₖ ʻʻₖ α)
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ β))
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ P) fun γ => 𝐅ₖ ʻʻₖ α =ₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_writtenRel_given _ (QThm.mp (QThm.mp (qthm_withRed (h writtenRel)) (QL.t3_27 _ _)) (qfieldGiven _ _))

/-- The like for relations of relations of relations. It asks how Q is written at x̂ŷ(x = y) and itself. -/
@[reducible] def writtenRel2 : Sym tagModel.den (.rel (.rel (.rel (.ind .ind) (.ind .ind))
    (.rel (.ind .ind) (.ind .ind)))
    (.rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind)))) :=
  fun Q _ => retag (Q (fun x y => ident x y) fun x y => ident x y)
/-- That some φ! gives it is not a theorem of any system. -/
theorem not_qthm_writtenRel2_given (S : Sys tagModel.den) : ¬ QThm S (symGiven writtenRel2) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  let m : Arg := .rel (.ind .ind) (.ind .ind)
  let φ : tagModel.den (Ty.pred2 m.ty m.ty) := tagModel.lam2 fun _ _ => true
  let θ : tagModel.den (Ty.pred2 m.ty m.ty) := (φ.1, true)
  not_qthm_of_countermodel tagModel rfl (qsyl
    ((Arg.isRel (S := ⟨S.compr, true, S.style⟩) m m).eqOf ((Arg.isKind (.rel m m)).red_p φ) (Arg.app (.rel m m) θ))
    (qleftGives (S := ⟨S.compr, true, S.style⟩) (k := .rel m m) (l := .rel m m)
      (fun Q => retag (Q (fun x y => ident x y) fun x y => ident x y)) φ (qthm_withRed h) φ θ))

/-- ✱42·21 is not a theorem for every Lean function P of two relations between relations, in any system. -/
theorem not_qthm_star42_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel (.rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind)))
        (.rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind)))),
      QThm S (QF.and (QF.and (QF.and
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => sʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ β)
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ => 𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ))
        (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ => symDesc (𝐂ₖ ʻₖ P) fun α => 𝐂ₖ ʻʻₖ γ =ₖ 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α))
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ P) fun γ => 𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐂ₖ ʻʻₖ γ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have h1 := QThm.mp (QThm.mp (QThm.mp (qthm_withRed (h writtenRel2)) (QL.t3_26 _ _)) (QL.t3_26 _ _)) (QL.t3_26 _ _)
  not_qthm_writtenRel2_given _ (QThm.mp h1 (qfieldGiven _ _))

/-- The same for ✱42·22. -/
theorem not_qthm_star42_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel (.rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind)))
        (.rel (.rel (.ind .ind) (.ind .ind)) (.rel (.ind .ind) (.ind .ind)))),
      QThm S (QF.and (QF.and (QF.and (QF.and (QF.and (QF.and
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => sʻsʻ𝐂ₖ ʻʻʻₖ 𝐂ₖ ʻʻₖ α =ₖ sʻ𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ β)
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ => sʻ𝐂ₖ ʻʻₖ sʻ𝐂ₖ ʻʻₖ α =ₖ sʻ𝐂ₖ ʻʻₖ γ))
        (symDesc (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P)) fun γ =>
          symDesc (symFnVia 𝐂ₖ symRSum (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P))) fun δ => sʻ𝐂ₖ ʻʻₖ γ =ₖ δ))
        (symDesc (symFnVia 𝐂ₖ symRSum (symFnVia 𝐂ₖ symRSum (𝐂ₖ ʻₖ P))) fun δ =>
          symDesc (𝐂ₖ ʻₖ P) fun α => δ =ₖ sʻ𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α))
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐂ₖ ʻₖ P) fun β => sʻ𝐂ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ 𝐅ₖ ʻʻₖ β))
        (symDesc (𝐂ₖ ʻₖ P) fun α => symDesc (𝐅²ₖ⃗ₖ ʻₖ P) fun γ => 𝐅ₖ ʻʻₖ 𝐅ₖ ʻʻₖ α =ₖ 𝐅ₖ ʻʻₖ γ))
        (symDesc (𝐅²ₖ⃗ₖ ʻₖ P) fun γ => symDesc (𝐅³ₖ⃗ₖ ʻₖ P) fun δ => 𝐅ₖ ʻʻₖ γ =ₖ δ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  have h1 := QThm.mp (QThm.mp (QThm.mp (QThm.mp (QThm.mp (QThm.mp (qthm_withRed (h writtenRel2)) (QL.t3_26 _ _))
      (QL.t3_26 _ _)) (QL.t3_26 _ _)) (QL.t3_26 _ _)) (QL.t3_26 _ _)) (QL.t3_26 _ _)
  not_qthm_writtenRel2_given _ (QThm.mp h1 (qfieldGiven _ _))
end CounterModels

end PM

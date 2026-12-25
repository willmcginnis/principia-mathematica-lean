import PM.Star53
/-!
  ✱54: cardinal couples (1910 print, pp. 376–382; summary pp. 376–377, numbered items pp. 377–382). The print has 34
  numbered items: the definitions ✱54·01 and ✱54·02 (p. 377) and 32 propositions, ✱54·1 to ✱54·6. All 32 are proved
  here.

    ✱54·01   0 = ι'Λ                                      Df   (`QF.symZero`, `𝟎ₖ`)
    ✱54·02   2 = α̂{(∃x, y) . x ≠ y . α = ι'x ∪ ι'y}       Df   (`QF.symTwo`, `𝟐ₖ`)
  2 is the class of all couples, that is of all classes ι'x ∪ ι'y with x ≠ y. ✱54·43 is the proposition from which "it
  will follow, when arithmetical addition has been defined, that 1 + 1 = 2" (p. 379). That 0 and 2 are cardinal
  numbers is not proved in ✱54: PM leaves it "to a later stage" (p. 376), and so it is with 1 + 1 = 2, which is
  ✱110·643. PM's Dem. of ✱110·643 (Vol II, p. 86) cites ✱54·3 and not ✱54·43.

  Kinds of argument. x and y are things of any one kind (`Arg`, PM/Star38.lean), 1 and 2 classes of classes of such
  things, 0 the class whose only member is the Λ of that type; the kind is a parameter of each proposition.

  0 is a description. By ✱54·01 it stands for ι'Λ, so `𝟎ₖ` is the condition of that description, and a proposition
  about 0 is one about ι'Λ, with the scope that ι'Λ would have there. By ✱51·11 it is the class ŷ(y = Λ) (`qzeroIs`).

  Conditions that PM does not print. Fifteen of the 32 have one.
  - In all fifteen it is, of one or more letters, that some φ! gives the letter (`symGiven`), of a class α that
    (∃φ) . α = ẑ(φ!z): x in ✱54·21; x and y in ✱54·26, ·27 and ·46; β, x and y in ✱54·4; β in ✱54·41 and ·411; α in
    ✱54·56; and x and y in the seven of the next item. PM proves this of every class (✱20·151), and α stands for nothing
    else. A Lean letter may be any Lean function of its type, and of some of these it is not a theorem (`taggedCls`,
    PM/Star50.lean).
  - In ✱54·44, ·441, ·442, ·443, ·45, ·451 and ·452 there is one of φ besides: that it has equivalent values at
    identical pairs, at the pairs that the proposition names (`PairExt`): (x, x), (x, y), (y, x) and (y, y), or in
    ✱54·441 to ·443, where z ≠ w, (x, y) and (y, x). PM proves this, for all pairs, of every φ (✱13·12, and ✱20·18 for
    a class). A Lean function φ of two classes need not have the property. A φ that is extensional in both arguments
    has it at every pair (`PairExt.ofExt`).
  - Where x, y, z and w are terms and α, β classes of terms, all of these are theorems (`Arg.given_ind`,
    `Arg.given_cls`; `Kind.ext_ind` with `PairExt.ofExt`), and all 32 hold as printed. PM/Star50.lean and
    PM/Star51.lean say for which other letters and functions they are.
  - Without its condition none of the fifteen is a theorem for every Lean function (the counter-models at the end: one
    for each letter, and for φ one for each pair). The other 17, ✱54·43 among them, ask nothing of
    their letters, since a hypothesis such as α ∈ 1, or each member of an equivalence, asserts what is wanted.

  Scope, as in PM/Star51.lean: each printed ι'x has the smallest printed proposition around it as its scope. "x, y ∈
  α" is x ∈ α . y ∈ α (✱20·04), so that in z, w ∈ ι'x ∪ ι'y there are four descriptions. In α ∼∈ 0 ∪ 1 ∪ 2 (✱54·56) 0
  has the whole of that as its scope; since E!ι'Λ it would make no difference to give it the narrower one. A chain is
  the product of its links, and products and sums of several terms are grouped from the left (✱4·34, ✱2·33).

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed. In statements the transcription has no braces after α̂ in
  ✱54·55 and, in ✱54·6, the sign of R'y for the accent of x' and y'; elsewhere "54.41" for the number, ✱54·02 for
  ✱54·102 in the hint of ✱54·411, and in Dem.s ι for a ∨ in ✱54·42, "13.12" in ✱54·43 and λ for Λ in ✱54·5. In the
  print itself there are five slips, none in a statement. The Dem. of ✱54·4 cites "✱34·8" for line (5): ✱34·8 is
  about relations, and the step is ✱3·48, which is cited two lines before. In the Dem. of ✱54·41 "11·11·35" has no
  star, and line (3) has ":" for ". ⊃ :" after β ⊂ α, and begins "⊢ :." where the two assertions before it, with the
  same ":." after their first ⊃, begin "⊢ ::". The Dem. of ✱54·441 has "[✱13·15" without its closing bracket. The
  second edition has all but the last as they are here (1925, p. 361), and has the bracket (p. 362). It changes no
  statement (pp. 360–365). The authors' published lists have one entry for these pages, on a reference in the remark
  after ✱54·6 (p. 382), which the transcription follows.

  The ledger `data/star54_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q54_1` is ✱54·1,
  and so on. PM's φ is `ψ`.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- ✱54·01 `0 = ι'Λ` Df (p. 377). -/
@[reducible] def symZero : Sym V (.cls (.cls k)) → QF V := symFn symIota symNull
/-- ✱54·02 `2 = α̂{(∃x, y) . x ≠ y . α = ι'x ∪ ι'y}` Df (p. 377). -/
@[reducible] def symTwo : Sym V (.cls (.cls k)) := fun α => symEx fun x => symEx fun y => QF.and (symNe x y)
  (symDesc (symFn symIota x) fun β => symDesc (symFn symIota y) fun γ => symEq α (symUnion β γ))
end QF

/-- 0 (✱54·01) -/
scoped notation "𝟎ₖ" => QF.symZero
/-- 2 (✱54·02) -/
scoped notation "𝟐ₖ" => QF.symTwo

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## Steps used throughout, each listed in the ledger where used -/

section Couples
variable {H : QF V} {x y : Sym V k}
/-- α = ι'x ∪ ι'y . ≡ . α = ŷ(y = x) ∪ ẑ(z = y), under H, if H implies that predicative functions give x and y. -/
theorem qeqCouple [Reducibility S] (α : Sym V (.cls k)) (hx : QThm S (imp H (symGiven x)))
    (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
      (α =ₖ symUnit x ∪ₖ symUnit y))) := qiotaUnionUnder hx hy (Kind.ext_eqR (Arg.isKind (.cls k)) α)
/-- The same at x and y that φ! and θ! give. -/
theorem qeqCoupleAt [Reducibility S] (α : Sym V (.cls k)) (φ θ : V k.ty) :
    QThm S (iff (symDesc (ιₖ ʻₖ Arg.app k φ) fun β => symDesc (ιₖ ʻₖ Arg.app k θ) fun γ => α =ₖ β ∪ₖ γ)
      (α =ₖ symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k θ))) :=
  qiotaUnion ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ) (Kind.ext_eqR (Arg.isKind (.cls k)) α)
/-- ŷ(y = x) ∪ ẑ(z = y) as a function of x, and of y: identical x give identical classes. -/
theorem qmapCouple [Reducibility S] (y : Sym V k) :
    KMap S (fun x : Sym V k => symUnit x ∪ₖ symUnit y) ∧ KMap S fun x : Sym V k => symUnit y ∪ₖ symUnit x :=
  ⟨KMap.comp (qmapUnionL _) qkfunUnit.2, KMap.comp (qmapUnionR _) qkfunUnit.2⟩
/-- What holds of ŷ(y = x) ∪ ẑ(z = y), given Q(x, y), for all values of the apparent variables x and y holds of α if
    (∃x, y) . Q(x, y) . α = ι'x ∪ ι'y, for an extensional proposition. -/
theorem qcoupleElim [Reducibility S] {C : Sym V (.cls k) → QF V} (hC : Kind.Ext S (Arg.el (.cls k)) C)
    {Q : Sym V k → Sym V k → QF V} (h : ∀ φ θ, QThm S (imp (Q (Arg.app k φ) (Arg.app k θ))
      (C (symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k θ))))) (α : Sym V (.cls k)) :
    QThm S (imp (symEx fun x => symEx fun y => QF.and (Q x y)
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) (C α)) :=
  QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun θ => qmprIff (qsyl (QL.t3_26 _ _) (h φ θ))
    (qsyl (qsyl (QL.t3_27 _ _) (qiffMp (qeqCoupleAt α φ θ))) (hC α _))) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _))
end Couples

/-- 0 = ι'Λ is the class ŷ(y = Λ). -/
theorem qzeroIs [Reducibility S] : KIs S (𝟎ₖ : Sym V (.cls (.cls k)) → QF V) (symUnit Λₖ) := qrelIota.is qgivenNull
/-- (∃x, y) . x ≠ y . α = ι'x ∪ ι'y is extensional in α. -/
theorem qextTwo [Reducibility S] : Kind.Ext S (Arg.el (.cls k)) (𝟐ₖ : Sym V (.cls (.cls k))) :=
  Kind.ext_ex fun _ => Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _)
    (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind (.cls k)) _)

/-! ## ✱54·1 to ✱54·3 -/

/-- ✱54·1 `⊢ . 0 = ι'Λ` [(✱54·01)] By the definition 0 stands for ι'Λ, so that the two members are one description,
    and the identity is that of the class ŷ(y = Λ) with itself. -/
theorem q54_1 [Reducibility S] : QThm S (symDesc (𝟎ₖ : Sym V (.cls (.cls k)) → QF V) fun κ =>
    symDesc (ιₖ ʻₖ Λₖ) fun μ => κ =ₖ μ) :=
  qzeroIs.eq (qrelIota.is qgivenNull) .id .id ((Arg.isKind _).reflX (qkfunUnit.1 _))

/-- ✱54·101 `⊢ : α ∈ 2 . ≡ . (∃x, y) . x ≠ y . α = ι'x ∪ ι'y` [(✱54·02)] With the step of ✱20·3, which the hint leaves
    out. α is any Lean function: each member asserts that some φ! gives it. -/
theorem q54_101 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟐ₖ) (symEx fun x => symEx fun y => QF.and (x ≠ₖ y)
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ))) :=
  qsymMem qextTwo (QThm.mp (q10_11 fun _ => QThm.mp (q10_11 fun _ => qsyl (QL.t3_27 _ _)
    (qdescOut _ fun φ => qdescOut _ fun θ => qeqGivenL α (Arg.app (.cls k) φ ∪ₖ Arg.app (.cls k) θ)))
    (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _)))

/-- ✱54·102 `⊢ : α ∈ 0 . ≡ . α = Λ` [✱54·1] With ✱51·15 for the class that ι'Λ is. -/
theorem q54_102 [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (symDesc 𝟎ₖ fun κ => α ∈ₖ κ) (α =ₖ Λₖ)) :=
  qiffTrans (qzeroIs.at (qextMemCls α)) (qmemUnit α Λₖ)

/-- ✱54·21 `⊢ : ι'x ∪ ι'y = ι'x ∪ ι'z . ≡ . y = z` [✱51·41] x has the premise of ✱51·41, that some φ! gives it, which
    PM does not print (`not_qthm_star54_21_without_given`). -/
theorem q54_21 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y z : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ x) fun γ =>
      symDesc (ιₖ ʻₖ z) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ) (y =ₖ z)) := q51_41 hx y z

/-- ✱54·22 `⊢ :. ι'x ∪ ι'y = ι'z ∪ ι'w . ≡ : x = z . y = w . ∨ . x = w . y = z` [✱51·43] Nothing is asked of the
    letters. -/
theorem q54_22 [Reducibility S] (x y z w : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ z) fun γ =>
        symDesc (ιₖ ʻₖ w) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)
      (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z)))) := q51_43 x y z w

/-- ✱54·25 for the classes, at x and y that φ! and θ! give. -/
theorem qcoupleOne [Reducibility S] (φ θ : V k.ty) :
    QThm S (iff (symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k θ) ∈ₖ 𝟏ₖ) (Arg.app k φ =ₖ Arg.app k θ)) :=
  let X := symUnit (Arg.app k φ)
  let Y := symUnit (Arg.app k θ)
  have hC := Arg.isKind (S := S) (.cls k)
  have gx := (Arg.isKind (S := S) k).red_p φ
  have gy := (Arg.isKind (S := S) k).red_p θ
  have s := qsym22_58 (S := S) X Y
  have p : ∀ {Z : Sym V (.cls k)}, QThm S (Z ∈ₖ 𝟏ₖ) → QThm S (Z ⊂ₖ X ∪ₖ Y) →
      QThm S (imp (X ∪ₖ Y ∈ₖ 𝟏ₖ) (Z =ₖ X ∪ₖ Y)) := fun h1 hs =>
    qmpIff (qput hs) (qsyl (qcomp (qput h1) (QL.t2_08 _)) (qoneSub _ (X ∪ₖ Y)))    -- ✱52·46·1.✱22·58
  have h1 : QThm S (imp (X ∪ₖ Y ∈ₖ 𝟏ₖ) (X =ₖ Y)) := qeqTransUnder (p (qunitOne gx) (QThm.mp s (QL.t3_26 _ _)))
    (qsyl (p (qunitOne gy) (QThm.mp s (QL.t3_27 _ _))) (hC.symm _ _))             -- [✱20·23] (1)
  have h2 : QThm S (imp (X =ₖ Y) (X ∪ₖ Y ∈ₖ 𝟏ₖ)) := qmprIff (qput (qunitOne gx)) (qsyl
    (qeqTransUnder (qsyl (hC.symm _ _) (qmapUnionR X Y X)) (qput (qsym22_56 (qkfunUnit.1 _))))
    (qextMem 𝟏ₖ _ _))                                                             -- ✱22·56 [✱52·22] (2)
  qiffTrans (qiffI h1 h2) (QThm.mp gx (qunitEq (QL.t2_08 _)))                      -- (1).(2) [✱51·23]

/-- ✱54·25 `⊢ : ι'x ∪ ι'y ∈ 1 . ≡ . x = y`. PM's Dem., line by line, for the classes (`qcoupleOne`). Nothing is asked
    of x and y: each member asserts that some φ! gives them. -/
theorem q54_25 [Reducibility S] (x y : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => α ∪ₖ β ∈ₖ 𝟏ₖ) (x =ₖ y)) :=
  let H : QF V := QF.and (symGiven x) (symGiven y)
  have hx : QThm S (imp H (symGiven x)) := QL.t3_26 _ _
  have hy : QThm S (imp H (symGiven y)) := QL.t3_27 _ _
  have e : QThm S (imp H (iff (symUnit x ∪ₖ symUnit y ∈ₖ 𝟏ₖ) (x =ₖ y))) := qliftUnder
    (G := fun x y => iff (symUnit x ∪ₖ symUnit y ∈ₖ 𝟏ₖ) (x =ₖ y))
    (fun y => Kind.ext_iff ((qmapCouple y).1.ext (qextMem 𝟏ₖ)) (Kind.ext_eqL (Arg.isKind k) y))
    (fun x => Kind.ext_iff ((qmapCouple x).2.ext (qextMem 𝟏ₖ)) (Kind.ext_eqR (Arg.isKind k) x)) qcoupleOne hx hy
  qiffOfBoth (r := H) (qiota2Given x y _) (qcomp (qeqGivenL x y) (qeqGivenR x y))
    (qimpIffTrans (qiotaUnionUnder hx hy (qextMem 𝟏ₖ)) e)

/-- ✱54·26 for the classes, at x and y that φ! and θ! give. -/
theorem qcoupleTwo [Reducibility S] (φ θ : V k.ty) :
    QThm S (iff (symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k θ) ∈ₖ 𝟐ₖ) (Arg.app k φ ≠ₖ Arg.app k θ)) :=
  let x := Arg.app (V := V) k φ
  let y := Arg.app (V := V) k θ
  have hK := Arg.isKind (S := S) k
  have gx := hK.red_p φ
  have gy := hK.red_p θ
  -- (∃z, w) . z ≠ w . u = z . v = w . ≡ . u ≠ v
  have s : ∀ {u v : Sym V k}, QThm S (symGiven u) → QThm S (symGiven v) →
      QThm S (iff (symEx fun z => symEx fun w => QF.and (z ≠ₖ w) (QF.and (u =ₖ z) (v =ₖ w))) (u ≠ₖ v)) :=
    fun {u v} gu gv => qiffTrans (q10_11_281 fun ζ => qiffTrans (q10_11_281 fun _ =>
        qiffTrans (QL.t4_3 _ _) (qiffTrans (QL.t4_32 _ _ _) (qandCongrR _ (qandCongrL _ (qsym13_16 v _)))))
      (qiffTrans (q10_35 _ _) (qandCongrR _ (QThm.mp gv (qsym13_195Under (ψ := fun w => Arg.app k ζ ≠ₖ w) (qextNeR _)
        (QL.t2_08 _)))))) (qiffTrans (q10_11_281 fun _ => qandCongrL _ (qsym13_16 u _))
      (QThm.mp gu (qsym13_195Under (ψ := fun z => z ≠ₖ v) (qextNe v) (QL.t2_08 _))))
  calc (symUnit x ∪ₖ symUnit y ∈ₖ 𝟐ₖ)
      ≡ symEx (fun z => symEx fun w => QF.and (z ≠ₖ w) (symDesc (ιₖ ʻₖ z) fun β => symDesc (ιₖ ʻₖ w) fun γ =>
          symUnit x ∪ₖ symUnit y =ₖ β ∪ₖ γ)) := q54_101 _                          -- ✱54·101
    _ ≡ symEx (fun z => symEx fun w => QF.and (z ≠ₖ w) (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z)))) :=
        q10_11_281 fun ζ => q10_11_281 fun ω => qandCongrR _ (qiffTrans (qiffSymm (qiotaUnion gx gy
          (G := fun P => symDesc (ιₖ ʻₖ Arg.app k ζ) fun β => symDesc (ιₖ ʻₖ Arg.app k ω) fun γ => P =ₖ β ∪ₖ γ)
          (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => Kind.ext_eqL (Arg.isKind (.cls k)) _)))
            (q54_22 x y _ _))                                                     -- [✱54·22]
    _ ≡ .or (symEx fun z => symEx fun w => QF.and (z ≠ₖ w) (QF.and (x =ₖ z) (y =ₖ w)))
          (symEx fun z => symEx fun w => QF.and (z ≠ₖ w) (QF.and (x =ₖ w) (y =ₖ z))) :=
        qiffTrans (q10_11_281 fun _ => q10_11_281 fun _ => QL.t4_4 _ _ _) (qiffSymm (q11_41 _ _))  -- [✱4·4.✱11·41]
    _ ≡ .or (x ≠ₖ y) (y ≠ₖ x) := qorIffCongr (s gx gy) (qiffTrans (q10_11_281 fun _ => q10_11_281 fun _ =>
        qandCongrR _ (QL.t4_3 _ _)) (s gy gx))                                    -- [✱13·22]
    _ ≡ (x ≠ₖ y) := qiffTrans (qorIffCongr (QL.t4_2 _) (qiffNeg (qsym13_16 y x))) (qiffSymm (QL.t4_25 _))  -- [✱13·16]
/-- The same for any x and y, under H, if H implies that predicative functions give them. -/
theorem qcoupleTwoUnder [Reducibility S] {H : QF V} {x y : Sym V k} (hx : QThm S (imp H (symGiven x)))
    (hy : QThm S (imp H (symGiven y))) : QThm S (imp H (iff (symUnit x ∪ₖ symUnit y ∈ₖ 𝟐ₖ) (x ≠ₖ y))) :=
  qliftUnder (G := fun x y => iff (symUnit x ∪ₖ symUnit y ∈ₖ 𝟐ₖ) (x ≠ₖ y))
    (fun y => Kind.ext_iff ((qmapCouple y).1.ext (qextMem 𝟐ₖ)) (qextNe y))
    (fun x => Kind.ext_iff ((qmapCouple x).2.ext (qextMem 𝟐ₖ)) (qextNeR x)) qcoupleTwo hx hy

/-- ✱54·26 `⊢ : ι'x ∪ ι'y ∈ 2 . ≡ . x ≠ y`. PM's Dem., line by line, for the classes (`qcoupleTwo`), with ✱13·195
    taken twice for ✱13·22. x and y have the premise that some φ! gives them, which PM does not print; it is for the
    implication from right to left (`not_qthm_star54_26_without_given_x`, `not_qthm_star54_26_without_given_y`). -/
theorem q54_26 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => α ∪ₖ β ∈ₖ 𝟐ₖ) (x ≠ₖ y)) :=
  qiffTrans (qiotaUnion hx hy (qextMem 𝟐ₖ)) (QThm.mp hx (qcoupleTwoUnder (QL.t2_08 _) (qput hy)))

/-- ✱54·27 `⊢ . ι'x ∪ ι'y ∈ 1 ∪ 2` [✱54·25·26] x and y have the premise of ✱54·26
    (`not_qthm_star54_27_without_given_x`, `not_qthm_star54_27_without_given_y`). -/
theorem q54_27 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => α ∪ₖ β ∈ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) :=
  have a := qiffSymm (qiffTrans (qiffSymm (qiotaUnion hx hy (qextMem 𝟏ₖ))) (q54_25 (S := S) x y))  -- ✱54·25
  have b := qiffSymm (qiffTrans (qiffSymm (qiotaUnion hx hy (qextMem 𝟐ₖ))) (q54_26 hx hy))  -- ✱54·26
  QThm.mp (QThm.mp (QL.t2_11 (x =ₖ y)) (qiffMp (qorIffCongr a b)))
    (qsyl (qiffMpr (qsym22_34 𝟏ₖ 𝟐ₖ _)) (qiffMpr (qiotaUnion hx hy (qextMem _))))

/-- α ∈ 1 ∪ 2 . ≡ . (∃x, y) . α = ι'x ∪ ι'y: what ✱54·271 says of the members. -/
theorem qmemOneTwo [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (α ∈ₖ 𝟏ₖ ∪ₖ 𝟐ₖ)
    (symEx fun x => symEx fun y => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  let E : Sym V k → Sym V k → QF V := fun x y => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ
  have d : QThm S (iff (symEx fun x => symEx fun y => QF.and (x =ₖ y) (E x y))
      (symEx fun x => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)) :=
    q10_11_281 fun φ =>
      have g := (Arg.isKind (S := S) k).red_p φ
      qiffTrans (q10_11_281 fun θ => qandIffCongr (qsym13_16 _ _) (qeqCoupleAt α φ θ)) (qiffTrans
        (QThm.mp g (qsym13_195Under (ψ := fun y => α =ₖ symUnit (Arg.app k φ) ∪ₖ symUnit y)
          ((qmapCouple (Arg.app k φ)).2.ext (Kind.ext_eqR hC α)) (QL.t2_08 _)))   -- [✱13·195]
        (qiffTrans (QThm.mp (qsym22_56 (qkfunUnit.1 _)) (hC.congrR _ _ α))         -- [✱22·56]
          (qiffSymm ((qrelIota.is g).at (Kind.ext_eqR hC α)))))
  qiffSymm
   (calc symEx (fun x => symEx fun y => E x y)
      ≡ symEx (fun x => symEx fun y => .or (QF.and (x =ₖ y) (E x y)) (QF.and (x ≠ₖ y) (E x y))) :=
        q10_11_281 fun _ => q10_11_281 fun _ => qiffTrans (QL.t4_42 _ _) (qorIffCongr (QL.t4_3 _ _) (QL.t4_3 _ _))
                                                                                  -- ✱4·42 (1) (1).✱11·11·341
    _ ≡ .or (symEx fun x => symEx fun y => QF.and (x =ₖ y) (E x y))
          (symEx fun x => symEx fun y => QF.and (x ≠ₖ y) (E x y)) := qiffSymm (q11_41 _ _)  -- ✱11·41
    _ ≡ .or (α ∈ₖ 𝟏ₖ) (α ∈ₖ 𝟐ₖ) := qorIffCongr (qiffTrans d (qiffSymm (q52_1 α))) (qiffSymm (q54_101 α))
                                                                                  -- [✱52·1.✱54·101]
    _ ≡ (α ∈ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) := qiffSymm (qsym22_34 𝟏ₖ 𝟐ₖ α))                         -- [✱22·34]

/-- ✱54·271 `⊢ . 1 ∪ 2 = α̂{(∃x, y) . α = ι'x ∪ ι'y}`. PM's Dem., line by line, for the members (`qmemOneTwo`). -/
theorem q54_271 [Reducibility S] : QThm S ((𝟏ₖ : Sym V (.cls (.cls k))) ∪ₖ 𝟐ₖ =ₖ fun α => symEx fun x => symEx fun y =>
    symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ) :=
  qsymEqMem (qextUnion _ _) fun _ => qmemOneTwo _

/-- α ∩ ι'x = Λ . α ∪ ι'x = β . ≡ . x ∈ β . α = β − ι'x, ✱51·22 for the class that ι'x is. -/
theorem qtakeUnit [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {x : Sym V k}
    (hx : QThm S (symGiven x)) (β : Sym V (.cls k)) :
    QThm S (iff (QF.and (α ∩ₖ symUnit x =ₖ Λₖ) (α ∪ₖ symUnit x =ₖ β)) (QF.and (x ∈ₖ β) (α =ₖ β −ₖ symUnit x))) :=
  have i := qrelIota.is hx
  qiffTrans (qiffSymm (qandIffCongr (i.at (qextInterEq α Λₖ)) (i.at ((qextUnionEq β).2 α))))
    (qiffTrans (q51_22 hα x β) (qandCongrR _ (i.at (qextEqDiff α β))))

/-- α ∈ 2 . ≡ . (∃x) . x ∈ α . α − ι'x ∈ 1: what ✱54·3 says of the members. PM's Dem., line by line. -/
theorem qmemTwo [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (α ∈ₖ 𝟐ₖ)
    (symEx fun x => QF.and (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => α −ₖ β ∈ₖ 𝟏ₖ))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qiffSymm
   (calc symEx (fun x => QF.and (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => α −ₖ β ∈ₖ 𝟏ₖ))
        ≡ symEx (fun x => symEx fun y => QF.and (x ∈ₖ α) (symUnit y =ₖ α −ₖ symUnit x)) := q10_11_281 fun φ =>
          have g := (Arg.isKind (S := S) k).red_p φ
          qiffTrans (qandCongrR _ (qiffTrans ((qrelIota.is g).at ((qmapDiffR α).ext (qextMem 𝟏ₖ))) (qiffTrans
            (q52_1 _) (q10_11_281 fun θ => qiffTrans ((qrelIota.is ((Arg.isKind k).red_p θ)).at (Kind.ext_eqR hC _))
              (qsym13_16 _ _))))) (qiffSymm (q10_35 _ _))                          -- ✱52·1.✱10·35
      _ ≡ symEx (fun x => symEx fun y => QF.and (x ≠ₖ y)
            (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) := q10_11_281 fun φ => q10_11_281 fun
                θ =>
          have gx := (Arg.isKind (S := S) k).red_p φ
          have gy := (Arg.isKind (S := S) k).red_p θ
          qiffTrans (qiffSymm (qtakeUnit (qkfunUnit.1 (Arg.app k θ)) gx α)) (qandIffCongr  -- [✱51·22 ι'y, α/α, β]
            (qiffTrans (qnullComm _ _) (qiffTrans (qiffSymm ((qrelIota.is gx).at2 (qrelIota.is gy)
              (G := fun α β => α ∩ₖ β =ₖ Λₖ) (fun β => qextInterEqL β Λₖ) fun α => qextInterEq α Λₖ)) (q51_231 gx gy)))
            (qiffTrans (QThm.mp (qsym22_57 _ _) (hC.congrL _ _ α)) (qiffTrans (qsym13_16 _ _)
              (qiffSymm (qeqCoupleAt α φ θ)))))                                   -- [✱51·231
      _ ≡ (α ∈ₖ 𝟐ₖ) := qiffSymm (q54_101 α))                                       --  .✱54·101]

/-- ✱54·3 `⊢ . 2 = α̂{(∃x) . x ∈ α . α − ι'x ∈ 1}`. PM's Dem., line by line, for the members (`qmemTwo`). ι'x has the
    scope α − ι'x ∈ 1. -/
theorem q54_3 [Reducibility S] : QThm S ((𝟐ₖ : Sym V (.cls (.cls k))) =ₖ fun α => symEx fun x =>
    QF.and (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => α −ₖ β ∈ₖ 𝟏ₖ)) := qsymEqMem qextTwo fun _ => qmemTwo _

/-! ## ✱54·4 to ✱54·43 -/

/-- α ⊂ ι'x ∪ β . x ∼∈ α . ⊃ . α ⊂ β, ✱51·25 for the class that ι'x is. -/
theorem qsubOff [Reducibility S] (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)) (β : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ⊂ₖ symUnit x ∪ₖ β) (x ∼∈ₖ α)) (α ⊂ₖ β)) :=
  qsyl (qiffMpr (qandCongrL _ ((qrelIota.is hx).at ((qmapUnionL β).ext (qextSubR α))))) (q51_25 α x β)
/-- α ⊂ ι'x . ≡ : α = Λ . ∨ . α = ι'x, ✱51·401 for the class that ι'x is. -/
theorem qsubUnit [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {x : Sym V k}
    (hx : QThm S (symGiven x)) : QThm S (iff (α ⊂ₖ symUnit x) (.or (α =ₖ Λₖ) (α =ₖ symUnit x))) :=
  have i := qrelIota.is hx
  qiffTrans (qiffSymm (i.at (qextSubR α))) (qiffTrans (q51_401 hα hx)
    (qorIffCongr (QL.t4_2 _) (i.at (Kind.ext_eqR (Arg.isKind (.cls k)) α))))
/-- p . q ⊃ r and p . ∼q ⊃ r give p ⊃ r. -/
theorem qcases {p r : QF V} (q : QF V) (h1 : QThm S (imp (QF.and p q) r)) (h2 : QThm S (imp (QF.and p (.neg q)) r)) :
    QThm S (imp p r) :=
  qsyl (qcomp (QThm.mp h1 (QL.t3_3 _ _ _)) (QThm.mp h2 (QL.t3_3 _ _ _))) (qiffMp (QL.t4_83 q r))

/-- ✱54·4 for the classes. PM's Dem., line by line. -/
theorem qsubCouple [Reducibility S] {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) {x y : Sym V k}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (β ⊂ₖ symUnit x ∪ₖ symUnit y) (.or (.or (.or (β =ₖ Λₖ) (β =ₖ symUnit x)) (β =ₖ symUnit y))
      (β =ₖ symUnit x ∪ₖ symUnit y))) :=
  let X := symUnit x
  let Y := symUnit y
  let P : QF V := β ⊂ₖ X ∪ₖ Y
  have s := qsym22_58 (S := S) X Y
  have h1 : QThm S (imp (QF.and P (QF.and (x ∈ₖ β) (y ∈ₖ β))) (β =ₖ X ∪ₖ Y)) :=
    qmpIff (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (qandMono
        (qiffMp (QThm.mp hx (qunitSub (QL.t2_08 _) β))) (qiffMp (QThm.mp hy (qunitSub (QL.t2_08 _) β))))
      (qiffMp (qsym22_59 X Y β))))) (qsym22_41 (qput hβ) (qput (qgivenUnion X Y)))  -- ✱51·2 [Fact] [✱22·41] (1)
  have h2 : QThm S (imp (QF.and P (y ∼∈ₖ β)) (.or (β =ₖ Λₖ) (β =ₖ X))) :=
    qsyl (qsyl (qandMono (qiffMp (QThm.mp (qsym22_57 X Y) (qextSubR β _ _))) (QL.t2_08 _)) (qsubOff β hy X))
      (qiffMp (qsubUnit hβ hx))                                                   -- ✱51·25 [✱51·401] (2)
  have h3 : QThm S (imp (QF.and P (x ∼∈ₖ β)) (.or (β =ₖ Λₖ) (β =ₖ Y))) :=
    qsyl (qsubOff β hx Y) (qiffMp (qsubUnit hβ hy))                                -- Similarly (3)
  have h4 : QThm S (imp (QF.and P (.neg (QF.and (x ∈ₖ β) (y ∈ₖ β)))) (.or (.or (β =ₖ Λₖ) (β =ₖ X)) (β =ₖ Y))) :=
    qsyl (qiffMp (qiffTrans (qandCongrR P (QL.t4_51 _ _)) (QL.t4_4 _ _ _))) (QThm.mp (qandI
      (qsyl h3 (QThm.mp (qandI (qsyl (QL.t2_2 _ _) (QL.t2_2 _ _)) (QThm.add _ _)) (QL.t3_44 _ _ _)))
      (qsyl h2 (QL.t2_2 _ _))) (QL.t3_44 _ _ _))                                  -- (2).(3).✱3·48 (4)
  have h5 := qcases (QF.and (x ∈ₖ β) (y ∈ₖ β)) (qsyl h1 (QThm.add (.or (.or (β =ₖ Λₖ) (β =ₖ X)) (β =ₖ Y)) _))
    (qsyl h4 (QL.t2_2 _ _))                                                       -- (1).(4) (5)
  have b : ∀ {Z : Sym V (.cls k)}, QThm S (Z ⊂ₖ X ∪ₖ Y) → QThm S (imp (β =ₖ Z) P) := fun {Z} h =>
    qmprIff (qput h) (qextSubL (X ∪ₖ Y) β Z)
  qiffI h5 (QThm.mp (qandI (QThm.mp (qandI (QThm.mp (qandI (b (qsym24_12 _)) (b (QThm.mp s (QL.t3_26 _ _))))
      (QL.t3_44 _ _ _)) (b (QThm.mp s (QL.t3_27 _ _)))) (QL.t3_44 _ _ _)) (b (qsym22_42 _))) (QL.t3_44 _ _ _))
                                                                                  -- ✱24·12.✱22·58·42 (6) (5).(6)

/-- ✱54·4 `⊢ :. β ⊂ ι'x ∪ ι'y . ≡ : β = Λ . ∨ . β = ι'x . ∨ . β = ι'y . ∨ . β = ι'x ∪ ι'y`. PM's Dem., line by line,
    for the classes (`qsubCouple`). For line (5) the print cites "✱34·8", a proposition on relations, where ✱3·48 is
    meant; here the two cases are joined by ✱4·83. β has the premise that some φ! gives it, for the implication from
    left to right, and x and y for the one from right to left; PM prints none of the three
    (`not_qthm_star54_4_without_given_beta`, `not_qthm_star54_4_without_given_x`,
    `not_qthm_star54_4_without_given_y`). -/
theorem q54_4 [Reducibility S] {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) {x y : Sym V k}
    (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => β ⊂ₖ γ ∪ₖ δ)
      (.or (.or (.or (β =ₖ Λₖ) (symDesc (ιₖ ʻₖ x) fun γ => β =ₖ γ)) (symDesc (ιₖ ʻₖ y) fun γ => β =ₖ γ))
        (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => β =ₖ γ ∪ₖ δ))) :=
  have e := Kind.ext_eqR (Arg.isKind (S := S) (.cls k)) β
  qiffTrans (qiotaUnion hx hy (qextSubR β)) (qiffTrans (qsubCouple hβ hx hy) (qiffSymm (qorIffCongr (qorIffCongr
    (qorIffCongr (QL.t4_2 _) ((qrelIota.is hx).at e)) ((qrelIota.is hy).at e)) (qiotaUnion hx hy e))))

/-- What holds of ŷ(y = x) ∪ ẑ(z = y) for all values of the apparent variables x and y with x ≠ y holds of α if α ∈ 2, for
    an extensional proposition: [✱13·12] [✱11·11·35] [✱54·101]. -/
theorem qtwoElim [Reducibility S] {C : Sym V (.cls k) → QF V} (hC : Kind.Ext S (Arg.el (.cls k)) C)
    (h : ∀ φ θ, QThm S (imp (Arg.app k φ ≠ₖ Arg.app k θ) (C (symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k θ)))))
    (α : Sym V (.cls k)) : QThm S (imp (α ∈ₖ 𝟐ₖ) (C α)) :=
  qsyl (qiffMp (q54_101 α)) (qcoupleElim hC (Q := fun x y => x ≠ₖ y) h α)

/-- ✱54·41 `⊢ :: α ∈ 2 . ⊃ :. β ⊂ α . ⊃ : β = Λ . ∨ . β ∈ 1 . ∨ . β ∈ 2`. PM's Dem., line by line; `qtwoElim` has
    the steps from every x and y with x ≠ y to an α ∈ 2. In line (3) the print has "β ⊂ α :" for "β ⊂ α . ⊃ :" (p. 378),
    and is false so (`check_star54_41_line_3`). β has the premise of ✱54·4 (`not_qthm_star54_41_without_given`). -/
theorem q54_41 [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (α ∈ₖ 𝟐ₖ) (imp (β ⊂ₖ α) (.or (.or (β =ₖ Λₖ) (β ∈ₖ 𝟏ₖ)) (β ∈ₖ 𝟐ₖ)))) :=
  qtwoElim (C := fun α => imp (β ⊂ₖ α) (.or (.or (β =ₖ Λₖ) (β ∈ₖ 𝟏ₖ)) (β ∈ₖ 𝟐ₖ)))
    (Kind.ext_imp (qextSubR β) (Kind.ext_const _)) (fun φ θ =>
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) k θ
      have gx := (Arg.isKind (S := S) k).red_p φ
      have gy := (Arg.isKind (S := S) k).red_p θ
      have one : ∀ {z : Sym V k}, QThm S (symGiven z) → QThm S (imp (β =ₖ symUnit z) (β ∈ₖ 𝟏ₖ)) := fun g =>
        qmprIff (qput (qunitOne g)) (qextMem 𝟏ₖ β _)                               -- ✱52·1 (1)
      have two : QThm S (imp (x ≠ₖ y) (imp (β =ₖ symUnit x ∪ₖ symUnit y) (β ∈ₖ 𝟐ₖ))) :=
        QThm.mp (qmprIff (qsyl (QL.t3_26 _ _) (qiffMpr (qcoupleTwo φ θ))) (qsyl (QL.t3_27 _ _) (qextMem 𝟐ₖ β _)))
          (QL.t3_3 _ _ _)                                                         -- ✱54·26 (2)
      have a : QThm S (imp (.or (.or (β =ₖ Λₖ) (β =ₖ symUnit x)) (β =ₖ symUnit y)) (.or (β =ₖ Λₖ) (β ∈ₖ 𝟏ₖ))) :=
        QThm.mp (qandI (QThm.mp (qandI (QL.t2_2 _ _) (qsyl (one gx) (QThm.add _ _))) (QL.t3_44 _ _ _))
          (qsyl (one gy) (QThm.add _ _))) (QL.t3_44 _ _ _)
      qimpImpTrans (qput (qiffMp (qsubCouple hβ gx gy))) (qsyl (qcomp (qput a) two) (QL.t3_48 _ _ _ _))) α
                                                                                  -- (1).(2).✱54·4

/-- β ∈ 0 ∪ 1 ∪ 2 . ≡ : β = Λ . ∨ . β ∈ 1 . ∨ . β ∈ 2 -/
theorem qmemUpToTwo [Reducibility S] (β : Sym V (.cls k)) :
    QThm S (iff (symDesc 𝟎ₖ fun ζ => β ∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) (.or (.or (β =ₖ Λₖ) (β ∈ₖ 𝟏ₖ)) (β ∈ₖ 𝟐ₖ))) :=
  qiffTrans (qzeroIs.at (KMap.ext (qmapUnionL 𝟏ₖ) ((qmapUnionL 𝟐ₖ).ext (qextMemCls β)))) (qiffTrans (qsym22_34 _ 𝟐ₖ β)
    (qorIffCongr (qiffTrans (qsym22_34 _ 𝟏ₖ β) (qorIffCongr (qmemUnit β Λₖ) (QL.t4_2 _))) (QL.t4_2 _)))

/-- ✱54·411 `⊢ :. α ∈ 2 . ⊃ : β ⊂ α . ⊃ . β ∈ 0 ∪ 1 ∪ 2` [✱54·41·102] β has the premise of ✱54·4
    (`not_qthm_star54_411_without_given`). -/
theorem q54_411 [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (α ∈ₖ 𝟐ₖ) (imp (β ⊂ₖ α) (symDesc 𝟎ₖ fun ζ => β ∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ))) :=
  qimpImpTransR (q54_41 α hβ) (qiffMpr (qmemUpToTwo β))                            -- ✱54·41·102

/-- The propositional part of ✱54·42: `a ∨ b ∨ c ∨ d . e . ∼d . ≡ . b ∨ c`, if e is ∼a and each of b, c, d implies e,
    and if H implies that b ∨ c implies ∼d. -/
theorem qthreeOfFour {H a b c d e : QF V} (h1 : QThm S (iff e (.neg a))) (h2 : QThm S (imp (.or (.or b c) d) e))
    (h3 : QThm S (imp H (imp (.or b c) (.neg d)))) :
    QThm S (imp H (iff (QF.and (QF.and (.or (.or (.or a b) c) d) e) (.neg d)) (.or b c))) :=
  have s : QThm S (iff (.or (.or (.or a b) c) d) (.or (.or (.or b c) d) a)) :=
    qiffTrans (qorIffCongr (QL.t4_33 _ _ _) (QL.t4_2 _)) (qiffTrans (QL.t4_33 _ _ _) (QL.t4_31 _ _))
  have t : QThm S (iff (QF.and (.or (.or (.or a b) c) d) e) (.or (.or b c) d)) :=
    qiffTrans (qandIffCongr s h1) (qiffTrans (QL.t5_61 _ _) (qiffSymm (QThm.mp (qsyl h2 (qiffMp h1))
      (qiffMp (QL.t4_71 _ _)))))                                                  -- (1)
  qimpIffTransL (qiffTrans (qandCongrL _ t) (QL.t5_61 _ _)) (qimpIffSymm (qsyl h3 (qiffMp (QL.t4_71 _ _))))

/-- ✱54·42 `⊢ :: α ∈ 2 . ⊃ :. β ⊂ α . ∃!β . β ≠ α . ≡ . β ∈ ι''α`. PM's Dem., line by line, with ✱24·54 for ✱24·53 and
    ✱10·24 for ✱51·161; `qthreeOfFour` has the propositional part of (1) and (2). Nothing is asked of β: each member
    of the equivalence asserts that some φ! gives it. -/
theorem q54_42 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟐ₖ) (iff (QF.and (QF.and (β ⊂ₖ α) (∃!ₖ β)) (β ≠ₖ α)) (β ∈ₖ ιₖ ʻʻₖ α))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qiffOfBothH (r := symGiven β) (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qnonemptyGiven β))) (qmemGiven β _)
    (qgivenImp (G := fun β => imp (α ∈ₖ 𝟐ₖ) (iff (QF.and (QF.and (β ⊂ₖ α) (∃!ₖ β)) (β ≠ₖ α)) (β ∈ₖ ιₖ ʻʻₖ α)))
      (Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (Kind.ext_and (Kind.ext_and (qextSubL α) qextNonempty) (qextNe α))
        (qextMem _))) (fun η =>
    let β := Arg.app (V := V) (.cls k) η
    have gβ := hC.red_p η
    qtwoElim (C := fun α => iff (QF.and (QF.and (β ⊂ₖ α) (∃!ₖ β)) (β ≠ₖ α)) (β ∈ₖ ιₖ ʻʻₖ α))
      (Kind.ext_iff (Kind.ext_and (Kind.ext_and (qextSubR β) (Kind.ext_const _)) (qextNeR β))
        ((qmapImg ιₖ).ext (qextMemCls β))) (fun φ θ =>
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) k θ
      let X := symUnit x
      let Y := symUnit y
      have gx := (Arg.isKind (S := S) k).red_p φ
      have gy := (Arg.isKind (S := S) k).red_p θ
      have nU : ∀ {z : Sym V k}, QThm S (symGiven z) → QThm S (∃!ₖ symUnit z) := fun {z} g =>
        qexOf (qextMem _) g (QThm.mp ((Arg.isKind k).reflX g) (qiffMpr (qmemUnit z z)))  -- ✱51·161
      have n : ∀ {Z : Sym V (.cls k)}, QThm S (∃!ₖ Z) → QThm S (imp (β =ₖ Z) (∃!ₖ β)) := fun {Z} h =>
        qmprIff (qput h) (qextNonempty β Z)
      have u : ∀ {Z : Sym V (.cls k)}, QThm S (Z ∈ₖ 𝟏ₖ) → QThm S (imp (x ≠ₖ y) (Z ≠ₖ X ∪ₖ Y)) := fun {Z} h =>
        QThm.mp (qsyl (qmpIff (qput h) (qextMem 𝟏ₖ Z (X ∪ₖ Y))) (qiffMp (qcoupleOne φ θ))) (QL.t2_16 _ _)
                                                                                  -- ✱54·25.Transp.✱52·22
      have w : ∀ {z : Sym V k}, QThm S (symGiven z) → QThm S (imp (x ≠ₖ y) (imp (β =ₖ symUnit z) (β ≠ₖ X ∪ₖ Y))) :=
        fun {z} g => QThm.mp (qmprIff (qsyl (QL.t3_26 _ _) (u (qunitOne g))) (qsyl (QL.t3_27 _ _)
          (qextNe (X ∪ₖ Y) β (symUnit z)))) (QL.t3_3 _ _ _)                        -- [✱13·12] (2)
      calc QF.and (QF.and (β ⊂ₖ X ∪ₖ Y) (∃!ₖ β)) (β ≠ₖ X ∪ₖ Y)
          ≡ QF.and (QF.and (.or (.or (.or (β =ₖ Λₖ) (β =ₖ X)) (β =ₖ Y)) (β =ₖ X ∪ₖ Y)) (∃!ₖ β)) (β ≠ₖ X ∪ₖ Y) :=
            qandCongrL _ (qandCongrL _ (qsubCouple gβ gx gy))                      -- ✱54·4
        _ ≡[x ≠ₖ y] .or (β =ₖ X) (β =ₖ Y) := qthreeOfFour (QThm.mp gβ (qsym24_54Under (QL.t2_08 _)))
            (QThm.mp (qandI (QThm.mp (qandI (n (nU gx)) (n (nU gy))) (QL.t3_44 _ _ _))
              (n (QThm.mp (QThm.mp (nU gx) (QL.t2_2 _ _)) (qiffMpr (qsym24_56 X Y))))) (QL.t3_44 _ _ _))
            (qsyl (qcomp (w gx) (w gy)) (QL.t3_44 _ _ _))                          -- [✱24·53·56.✱51·161] (1).(2)
        _ ≡ symEx (fun z => QF.and (z ∈ₖ X ∪ₖ Y) (β =ₖ symUnit z)) := qiffSymm (QThm.mp gx
            (qcoupleEx (ψ := fun z => β =ₖ symUnit z) (qkfunUnit.ext (Kind.ext_eqR hC β)) (QL.t2_08 _) (qput gy)))
                                                                                  -- [✱51·235]
        _ ≡ (β ∈ₖ ιₖ ʻʻₖ (X ∪ₖ Y)) := qiffSymm (qrelIota.mem β _)) α) β)           -- [✱37·6] (3) (3).✱11·11·35.✱54·101

/-- ✱54·43 `⊢ :. α, β ∈ 1 . ⊃ : α ∩ β = Λ . ≡ . α ∪ β ∈ 2`. PM adds: "From this proposition it will follow, when
    arithmetical addition has been defined, that 1 + 1 = 2" (p. 379). What it says: if α has just one member and β has
    just one member, then α and β have no member in common if and only if α ∪ β has just two members. What it does not
    say: that 1 + 1 = 2, since it has no sign for the addition of cardinal numbers, which PM defines in Volume II, and
    "1 + 1 = 2" itself is ✱110·643 there; nor is it proved in ✱54 that 1 and 2 are cardinal numbers. If two classes of
    one member each have a member in common, they are the same class, and α ∪ β has just one member; that is why the
    proposition is an equivalence and not the statement that α ∪ β ∈ 2. Premises: none beside reducibility. α and β
    may be any Lean functions, since α ∈ 1 asserts that some φ! gives α. The proof and PM's Dem.: for x and y that
    predicative functions give, `qcoupleTwo` is ✱54·26 for the classes ŷ(y = x) and ẑ(z = y), and ✱51·231 completes the
    equivalence through x ≠ y, which is then reversed. [✱13·12] is the extensionality of the proposition in α and in β.
    `qoneElim2` applies ✱52·1 and ✱10·11·23 to α and to β separately, which does the work of PM's ✱11·11·35 and ✱11·54.
    `check_star54_43_plain` states it without ι, 1 and 2. -/
theorem q54_43 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)) (iff (α ∩ₖ β =ₖ Λₖ) (α ∪ₖ β ∈ₖ 𝟐ₖ))) :=
  qoneElim2 (C := fun α β => iff (α ∩ₖ β =ₖ Λₖ) (α ∪ₖ β ∈ₖ 𝟐ₖ))
    (fun β => Kind.ext_iff (qextInterEqL β Λₖ) ((qmapUnionL β).ext (qextMem 𝟐ₖ)))
    (fun α => Kind.ext_iff (qextInterEq α Λₖ) ((qmapUnionR α).ext (qextMem 𝟐ₖ))) (fun φ θ =>
      have gx := (Arg.isKind (S := S) k).red_p φ
      have gy := (Arg.isKind (S := S) k).red_p θ
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) k θ
      qiffSymm
       (calc (symUnit x ∪ₖ symUnit y ∈ₖ 𝟐ₖ)
          ≡ (x ≠ₖ y) := qcoupleTwo φ θ                                            -- ✱54·26
        _ ≡ (symUnit x ∩ₖ symUnit y =ₖ Λₖ) := qiffSymm (qiffTrans (qiffSymm ((qrelIota.is gx).at2 (qrelIota.is gy)
              (G := fun α β => α ∩ₖ β =ₖ Λₖ) (fun β => qextInterEqL β Λₖ) fun α => qextInterEq α Λₖ))
            (q51_231 gx gy)))) α β                                                -- [✱51·231]

/-! ## Functions of two things -/

/-- Identical pairs give equivalent propositions, at x and y: z = x . w = y . ⊃ : ψ(z, w) . ≡ . ψ(x, y), for z and w of
    the forms `Arg.app k ξ` and `Arg.app l η`, the values of the apparent variables. -/
def PairExt {l : Arg} (S : Sys V) (ψ : Sym V k → Sym V l → QF V) (x : Sym V k) (y : Sym V l) : Prop :=
  ∀ φ θ, QThm S (QF.imp (QF.and (Arg.app k φ =ₖ x) (Arg.app l θ =ₖ y)) (iff (ψ (Arg.app k φ) (Arg.app l θ)) (ψ x y)))
/-- It holds if identical z have equivalent ψ(z, y) and, for every z, identical w have equivalent ψ(z, w). -/
theorem PairExt.ofExt {l : Arg} {ψ : Sym V k → Sym V l → QF V} {x : Sym V k} {y : Sym V l}
    (h1 : Kind.Ext S (Arg.el k) fun z => ψ z y) (h2 : ∀ z, Kind.Ext S (Arg.el l) (ψ z)) : PairExt S ψ x y := fun φ θ =>
  qimpIffTrans (qsyl (QL.t3_27 _ _) (h2 (Arg.app k φ) (Arg.app l θ) y)) (qsyl (QL.t3_26 _ _) (h1 (Arg.app k φ) x))
/-- ∼ψ has it if ψ has. -/
theorem PairExt.neg {l : Arg} {ψ : Sym V k → Sym V l → QF V} {x : Sym V k} {y : Sym V l} (e : PairExt S ψ x y) :
    PairExt S (fun z w => .neg (ψ z w)) x y := fun φ θ => qsyl (e φ θ) (qiffMp (QL.t4_11 _ _))
section Under
variable {l : Arg} {H : QF V} {ψ : Sym V k → Sym V l → QF V} {x : Sym V k} {y : Sym V l}
/-- (∃z, w) . z = x . w = y, if H implies that predicative functions give x and y. -/
theorem qexPair [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (symEx fun z => symEx fun w => QF.and (z =ₖ x) (w =ₖ y))) :=
  qsyl (qcomp (qsyl hx (q10_11_28 fun _ => (Arg.isKind k).symm _ _))
      (qsyl hy (q10_11_28 fun _ => (Arg.isKind l).symm _ _)))
    (qiffMpr (qiffTrans (q10_11_281 fun _ => q10_35 _ _) (qex_and_perm _ _)))
/-- ✱13·21: `z = x . w = y . ⊃_{z,w} . ψ(z, w) : ≡ . ψ(x, y)`, for a ψ as in `PairExt`, if H implies that
    predicative functions give x and y. -/
theorem qsym13_21Under [Reducibility S] (e : PairExt S ψ x y) (hx : QThm S (imp H (symGiven x)))
    (hy : QThm S (imp H (symGiven y))) :
    QThm S (imp H (iff (symAll fun z => symAll fun w => imp (QF.and (z =ₖ x) (w =ₖ y)) (ψ z w)) (ψ x y))) :=
  calc symAll (fun z => symAll fun w => imp (QF.and (z =ₖ x) (w =ₖ y)) (ψ z w))
      ≡ symAll (fun z => symAll fun w => imp (QF.and (z =ₖ x) (w =ₖ y)) (ψ x y)) :=
        q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (e φ θ) (qiffMp (QL.t5_74 _ _ _))
    _ ≡ imp (symEx fun z => symEx fun w => QF.and (z =ₖ x) (w =ₖ y)) (ψ x y) := q11_35 _ _
    _ ≡[H] ψ x y := qsyl (qexPair hx hy) (QL.t5_5 _ _)
end Under
/-- `(a, b) : a = z . b = w . ⊃ . ψ(a, b)`: a function that is extensional in z and in w, whatever ψ is. -/
@[reducible] def symClosed (ψ : Sym V k → Sym V k → QF V) (z w : Sym V k) : QF V :=
  symAll fun a => symAll fun b => imp (QF.and (a =ₖ z) (b =ₖ w)) (ψ a b)
/-- With members z and w of a class ẑ(Mz), M extensional, ψ and the function `symClosed ψ` say the same. -/
theorem qclosedAll [Reducibility S] {M : Sym V k → QF V} (hM : Kind.Ext S (Arg.el k) M) (ψ : Sym V k → Sym V k → QF V) :
    QThm S (iff (symAll fun z => symAll fun w => imp (QF.and (M z) (M w)) (ψ z w))
      (symAll fun z => symAll fun w => imp (QF.and (M z) (M w)) (symClosed ψ z w))) :=
  let X := symAll fun z => symAll fun w => imp (QF.and (M z) (M w)) (ψ z w)
  have inst : ∀ (F : Sym V k → Sym V k → QF V) φ θ, QThm S (imp (symAll fun z => symAll fun w => F z w)
      (F (Arg.app k φ) (Arg.app k θ))) := fun F φ θ =>
    qsyl (q10_1 (fun φ => symAll fun w => F (Arg.app k φ) w) φ) (q10_1 (fun θ => F (Arg.app k φ) (Arg.app k θ)) θ)
  have refl := fun φ => (Arg.isKind (S := S) (V := V) k).refl φ
  qiffI
    (q10_11_21 fun φ => q10_11_21 fun θ => QThm.mp (q10_11_21 fun α => q10_11_21 fun β =>
        let Y := QF.and (M (Arg.app k φ)) (M (Arg.app k θ))
        let Z := QF.and (Arg.app k α =ₖ Arg.app k φ) (Arg.app k β =ₖ Arg.app k θ)
        have z : QThm S (imp (QF.and (QF.and X Y) Z) Z) := QL.t3_27 _ _
        have y : QThm S (imp (QF.and (QF.and X Y) Z) Y) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
        have x : QThm S (imp (QF.and (QF.and X Y) Z) X) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
        have ma := qmprIff (qsyl y (QL.t3_26 _ _)) (qsyl (qsyl z (QL.t3_26 _ _)) (hM (Arg.app k α) (Arg.app k φ)))
        have mb := qmprIff (qsyl y (QL.t3_27 _ _)) (qsyl (qsyl z (QL.t3_27 _ _)) (hM (Arg.app k β) (Arg.app k θ)))
        QThm.mp (qimpMpH (qcomp ma mb) (qsyl x (inst (fun z w => imp (QF.and (M z) (M w)) (ψ z w)) α β)))
            (QL.t3_3 _ _ _))
      (QL.t3_3 _ _ _))
    (q10_11_21 fun φ => q10_11_21 fun θ => qsyl (inst (fun z w => imp (QF.and (M z) (M w)) (symClosed ψ z w)) φ θ)
      (QThm.mp (qsyl (inst (fun a b => imp (QF.and (a =ₖ Arg.app k φ) (b =ₖ Arg.app k θ)) (ψ a b)) φ θ)
        (QThm.mp (qandI (refl φ) (refl θ)) (QL.t2_27 _ _))) (QL.t2_05 _ _ _)))
/-- `(∃a, b) . a = z . b = w . ψ(a, b)`, written with `symClosed` for ∼ψ; extensional in z and in w too. -/
@[reducible] def symMet (ψ : Sym V k → Sym V k → QF V) (z w : Sym V k) : QF V :=
  .neg (symClosed (fun a b => .neg (ψ a b)) z w)
/-- What `qclosedAll` says of (z, w), said of (∃z, w): ✱11·52 twice, and `qclosedAll` for ∼ψ. -/
theorem qmetEx [Reducibility S] {M : Sym V k → QF V} (hM : Kind.Ext S (Arg.el k) M) (ψ : Sym V k → Sym V k → QF V) :
    QThm S (iff (symEx fun z => symEx fun w => QF.and (QF.and (M z) (M w)) (ψ z w))
      (symEx fun z => symEx fun w => QF.and (QF.and (M z) (M w)) (symMet ψ z w))) :=
  qiffTrans (q11_52 _ _) (qiffTrans (qiffNeg (qiffTrans (qclosedAll hM fun a b => .neg (ψ a b))
      (q10_11_271 fun _ => q10_11_271 fun _ => QThm.mp (QL.t4_13 _) (QL.t4_85 _ _ _)))) (qiffSymm (q11_52 _ _)))
/-- `symClosed ψ` and `symMet ψ` are extensional in both arguments. -/
theorem qclosedExt [Reducibility S] (ψ : Sym V k → Sym V k → QF V) :
    (∀ w, Kind.Ext S (Arg.el k) fun z => symClosed ψ z w) ∧ ∀ z, Kind.Ext S (Arg.el k) (symClosed ψ z) :=
  have hK := Arg.isKind (S := S) (V := V) k
  ⟨fun _ => Kind.ext_all fun _ => Kind.ext_all fun _ =>
      Kind.ext_imp (Kind.ext_and (Kind.ext_eqR hK _) (Kind.ext_const _)) (Kind.ext_const _),
    fun _ => Kind.ext_all fun _ => Kind.ext_all fun _ =>
      Kind.ext_imp (Kind.ext_and (Kind.ext_const _) (Kind.ext_eqR hK _)) (Kind.ext_const _)⟩
theorem qmetExt [Reducibility S] (ψ : Sym V k → Sym V k → QF V) :
    (∀ w, Kind.Ext S (Arg.el k) fun z => symMet ψ z w) ∧ ∀ z, Kind.Ext S (Arg.el k) (symMet ψ z) :=
  have h := qclosedExt (S := S) fun a b => .neg (ψ a b)
  ⟨fun w z z' => qsyl (h.1 w z z') (qiffMp (QL.t4_11 _ _)), fun z w w' => qsyl (h.2 z w w') (qiffMp (QL.t4_11 _ _))⟩
/-- At a pair at which identical pairs have equivalent ψ, each says what ψ says (✱13·21). -/
theorem qclosedAt [Reducibility S] {ψ : Sym V k → Sym V k → QF V} {a b : Sym V k} (ga : QThm S (symGiven a))
    (gb : QThm S (symGiven b)) (e : PairExt S ψ a b) : QThm S (iff (symClosed ψ a b) (ψ a b)) :=
  QThm.mp ga (qsym13_21Under e (QL.t2_08 _) (qput gb))
theorem qmetAt [Reducibility S] {ψ : Sym V k → Sym V k → QF V} {a b : Sym V k} (ga : QThm S (symGiven a))
    (gb : QThm S (symGiven b)) (e : PairExt S ψ a b) : QThm S (iff (symMet ψ a b) (ψ a b)) :=
  qiffTrans (qiffNeg (qclosedAt ga gb e.neg)) (qiffSymm (QL.t4_13 _))

/-! ## ✱54·44 to ✱54·46 -/
section Pairs
variable {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) {ψ : Sym V k → Sym V k → QF V}

include hx hy
/-- z ∈ ι'x ∪ ι'y . w ∈ ι'x ∪ ι'y, with the classes put for the descriptions, at x and y that predicative functions
    give. -/
theorem qtwoMembers [Reducibility S] (z w : Sym V k) : QThm S (iff
    (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ))
    (QF.and (z ∈ₖ symUnit x ∪ₖ symUnit y) (w ∈ₖ symUnit x ∪ₖ symUnit y))) :=
  qandIffCongr (qiotaUnion hx hy (qextMemCls z)) (qiotaUnion hx hy (qextMemCls w))

include hx hy
/-- ✱54·44 for a φ that is extensional in both arguments: PM's Dem., line by line. "z, w ∈ ι'x ∪ ι'y" is z ∈ ι'x ∪ ι'y .
    w ∈ ι'x ∪ ι'y (✱20·04), with ι'x and ι'y printed in each. ✱54·44 itself asks less of φ. -/
theorem qpairsAll [Reducibility S]
    (h1x : Kind.Ext S (Arg.el k) fun z => ψ z x) (h1y : Kind.Ext S (Arg.el k) fun z => ψ z y)
    (h2 : ∀ z, Kind.Ext S (Arg.el k) (ψ z)) : QThm S (iff
    (symAll fun z => symAll fun w => imp
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (QF.and (QF.and (QF.and (ψ x x) (ψ x y)) (ψ y x)) (ψ y y))) :=
  let P : Sym V (.cls k) := symUnit x ∪ₖ symUnit y
  have all : ∀ {χ : Sym V k → QF V}, Kind.Ext S (Arg.el k) χ →
      QThm S (iff (symAll fun z => imp (z ∈ₖ P) (χ z)) (QF.and (χ x) (χ y))) := fun h =>
    QThm.mp hx (qcoupleAll h (QL.t2_08 _) (qput hy))                               -- ✱51·234
  calc symAll (fun z => symAll fun w => imp
        (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
          (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
      ≡ symAll (fun z => symAll fun w => imp (QF.and (z ∈ₖ P) (w ∈ₖ P)) (ψ z w)) := q10_11_271 fun _ =>
        q10_11_271 fun _ => QThm.mp (qtwoMembers hx hy _ _) (QL.t4_84 _ _ _)
    _ ≡ symAll (fun z => imp (z ∈ₖ P) (symAll fun w => imp (w ∈ₖ P) (ψ z w))) := q11_62 _ _ _  -- ✱11·62
    _ ≡ symAll (fun z => imp (z ∈ₖ P) (QF.and (ψ z x) (ψ z y))) :=
        q10_11_271 fun _ => QThm.mp (all (h2 _)) (QL.t4_85 _ _ _)                   -- ✱51·234
    _ ≡ QF.and (QF.and (ψ x x) (ψ x y)) (QF.and (ψ y x) (ψ y y)) := all (Kind.ext_and h1x h1y)
                                                                                  -- [✱51·234.✱10·29]
    _ ≡ QF.and (QF.and (QF.and (ψ x x) (ψ x y)) (ψ y x)) (ψ y y) := qiffSymm (QL.t4_32 _ _ _)

/-- ✱54·45 for such a φ, by its hint, ✱51·235, used for w and then for z. -/
theorem qpairsEx [Reducibility S]
    (h1x : Kind.Ext S (Arg.el k) fun z => ψ z x) (h1y : Kind.Ext S (Arg.el k) fun z => ψ z y)
    (h2 : ∀ z, Kind.Ext S (Arg.el k) (ψ z)) : QThm S (iff
    (symEx fun z => symEx fun w => QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (.or (.or (.or (ψ x x) (ψ x y)) (ψ y x)) (ψ y y))) :=
  let P : Sym V (.cls k) := symUnit x ∪ₖ symUnit y
  have some : ∀ {χ : Sym V k → QF V}, Kind.Ext S (Arg.el k) χ →
      QThm S (iff (symEx fun z => QF.and (z ∈ₖ P) (χ z)) (.or (χ x) (χ y))) := fun h =>
    QThm.mp hx (qcoupleEx h (QL.t2_08 _) (qput hy))                                -- ✱51·235
  calc symEx (fun z => symEx fun w => QF.and
        (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
          (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
      ≡ symEx (fun z => symEx fun w => QF.and (z ∈ₖ P) (QF.and (w ∈ₖ P) (ψ z w))) := q10_11_281 fun _ =>
        q10_11_281 fun _ => qiffTrans (qandCongrL _ (qtwoMembers hx hy _ _)) (QL.t4_32 _ _ _)
    _ ≡ symEx (fun z => QF.and (z ∈ₖ P) (symEx fun w => QF.and (w ∈ₖ P) (ψ z w))) := q11_55 _ _
    _ ≡ symEx (fun z => QF.and (z ∈ₖ P) (.or (ψ z x) (ψ z y))) :=
        q10_11_281 fun _ => qandCongrR _ (some (h2 _))                             -- ✱51·235
    _ ≡ .or (.or (ψ x x) (ψ x y)) (.or (ψ y x) (ψ y y)) := some (qextOr h1x h1y)  -- ✱51·235
    _ ≡ .or (.or (.or (ψ x x) (ψ x y)) (ψ y x)) (ψ y y) := qiffSymm (QL.t4_33 _ _ _)

/-- ✱54·44 `⊢ :. z, w ∈ ι'x ∪ ι'y . ⊃_{z,w} . φ(z, w) : ≡ . φ(x, x) . φ(x, y) . φ(y, x) . φ(y, y)`. PM's φ is `ψ`. PM's
    Dem., line by line, is `qpairsAll`, for `symClosed ψ`, which is extensional in both arguments and says what ψ says
    of all members of a class together (`qclosedAll`), and what ψ says at each of the four pairs (✱13·21). Of φ it is
    asked that it has equivalent values at identical pairs, at the four pairs that the proposition names (`PairExt`),
    and of x and y that some φ! gives them. PM prints none of these (`not_qthm_star54_44_without_pair_xx`,
    `not_qthm_star54_44_without_pair_xy`, `not_qthm_star54_44_without_pair_yx`, `not_qthm_star54_44_without_pair_yy`,
    `not_qthm_star54_44_without_given_x`, `not_qthm_star54_44_without_given_y`). -/
theorem q54_44 [Reducibility S] (exx : PairExt S ψ x x) (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x)
    (eyy : PairExt S ψ y y) : QThm S (iff
    (symAll fun z => symAll fun w => imp
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (QF.and (QF.and (QF.and (ψ x x) (ψ x y)) (ψ y x)) (ψ y y))) :=
  have h := qclosedExt (S := S) ψ
  qiffTrans (qclosedAll (M := fun z => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => qextMem _) ψ)
    (qiffTrans (qpairsAll hx hy (h.1 x) (h.1 y) h.2) (qandIffCongr (qandIffCongr (qandIffCongr (qclosedAt hx hx exx)
      (qclosedAt hx hy exy)) (qclosedAt hy hx eyx)) (qclosedAt hy hy eyy)))

/-- ✱54·441 `⊢ :: z, w ∈ ι'x ∪ ι'y . z ≠ w . ⊃_{z,w} . φ(z, w) : ≡ :. x = y : ∨ : φ(x, y) . φ(y, x)`. PM's Dem., line
    by line. The premises are those of ✱54·44 at the pairs (x, y) and (y, x), since z = w ∨ φ(z, w) has equivalent
    values at identical pairs at (x, x) and (y, y) whatever φ is (`not_qthm_star54_441_without_pair_xy`,
    `not_qthm_star54_441_without_pair_yx`, `not_qthm_star54_441_without_given_x`,
    `not_qthm_star54_441_without_given_y`). -/
theorem q54_441 [Reducibility S] (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x) : QThm S (iff
    (symAll fun z => symAll fun w => imp (QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (z ≠ₖ w)) (ψ z w))
    (.or (x =ₖ y) (QF.and (ψ x y) (ψ y x)))) :=
  have hK := Arg.isKind (S := S) k
  have same : ∀ {a : Sym V k}, QThm S (symGiven a) → PairExt S (fun z w => .or (z =ₖ w) (ψ z w)) a a := fun g _ _ =>
    qsyl (qcomp (qsyl (qsyl (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (hK.symm _ _))) (hK.trans _ _ _)) (QL.t2_2 _ _))
      (qput (QThm.mp (hK.reflX g) (QL.t2_2 _ _)))) (QL.t5_1 _ _)
  have other : ∀ {a b : Sym V k}, PairExt S ψ a b → PairExt S (fun z w => .or (z =ₖ w) (ψ z w)) a b :=
      fun {a b} e φ θ =>
    qorUnder (qimpIffTrans (qsyl (QL.t3_26 _ _) (hK.congrL (Arg.app k φ) a (Arg.app k θ)))
      (qsyl (QL.t3_27 _ _) (hK.congrR (Arg.app k θ) b a))) (e φ θ)
  have r : ∀ {z : Sym V k}, QThm S (symGiven z) → QThm S (.or (z =ₖ z) (ψ z z)) := fun g =>
    QThm.mp (hK.reflX g) (QL.t2_2 _ _)                                            -- ✱13·15
  calc symAll (fun z => symAll fun w => imp (QF.and
        (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
          (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (z ≠ₖ w)) (ψ z w))
      ≡ symAll (fun z => symAll fun w => imp
        (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
          (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (.or (z =ₖ w) (ψ z w))) :=
        q10_11_271 fun _ => q10_11_271 fun _ => QL.t5_6 _ _ _                      -- ✱5·6
    _ ≡ QF.and (QF.and (QF.and (.or (x =ₖ x) (ψ x x)) (.or (x =ₖ y) (ψ x y))) (.or (y =ₖ x) (ψ y x)))
          (.or (y =ₖ y) (ψ y y)) := q54_44 hx hy (ψ := fun z w => .or (z =ₖ w) (ψ z w))
        (same hx) (other exy) (other eyx) (same hy)                               -- [✱54·44]
    _ ≡ QF.and (.or (x =ₖ y) (ψ x y)) (.or (y =ₖ x) (ψ y x)) := qiffTrans
        (qiffTrans (QL.t4_3 _ _) (qand_true_left (r hy))) (qandCongrL _ (qand_true_left (r hx)))  -- [✱13·15]
    _ ≡ .or (x =ₖ y) (QF.and (ψ x y) (ψ y x)) := qiffTrans (qandCongrR _ (qorIffCongr (qsym13_16 y x) (QL.t4_2 _)))
        (qiffSymm (QL.t4_41 _ _ _))                                               -- [✱13·16.✱4·41]


/-- ✱54·442 `⊢ :: x ≠ y . ⊃ :. z, w ∈ ι'x ∪ ι'y . z ≠ w . ⊃_{z,w} . φ(z, w) : ≡ . φ(x, y) . φ(y, x)` [✱54·441] The
    premises are those of ✱54·441 (`not_qthm_star54_442_without_pair_xy`, `not_qthm_star54_442_without_pair_yx`,
    `not_qthm_star54_442_without_given_x`, `not_qthm_star54_442_without_given_y`). -/
theorem q54_442 [Reducibility S] (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x) : QThm S (imp (x ≠ₖ y) (iff
    (symAll fun z => symAll fun w => imp (QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (z ≠ₖ w)) (ψ z w))
    (QF.and (ψ x y) (ψ y x)))) :=
  qimpIffTransL (q54_441 hx hy exy eyx) (qimpIffSymm (QL.t4_74 _ _))              -- ✱54·441


/-- ✱54·443 `⊢ :: x ≠ y : φ(x, y) . ≡ . φ(y, x) : ⊃ :. z, w ∈ ι'x ∪ ι'y . z ≠ w . ⊃_{z,w} . φ(z, w) : ≡ . φ(x, y)`
    [✱54·442] The premises are those of ✱54·441 (`not_qthm_star54_443_without_pair_xy`,
    `not_qthm_star54_443_without_pair_yx`, `not_qthm_star54_443_without_given_x`,
    `not_qthm_star54_443_without_given_y`). -/
theorem q54_443 [Reducibility S] (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x) :
    QThm S (imp (QF.and (x ≠ₖ y) (iff (ψ x y) (ψ y x))) (iff
    (symAll fun z => symAll fun w => imp (QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (z ≠ₖ w)) (ψ z w))
    (ψ x y))) :=
  qimpIffTrans (qsyl (QL.t3_26 _ _) (q54_442 hx hy exy eyx))                      -- ✱54·442
    (qimpIffSymm (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qiffMp (QL.t4_71 _ _)))))


/-- ✱54·45 `⊢ :. (∃z, w) . z, w ∈ ι'x ∪ ι'y . φ(z, w) . ≡ : φ(x, x) . ∨ . φ(x, y) . ∨ . φ(y, x) . ∨ . φ(y, y)`
    [✱51·235] The hint is followed in `qpairsEx`, for `symMet ψ`, which is extensional and says what ψ says of all
    members together (`qmetEx`) and at each of the four pairs. The premises are those of ✱54·44
    (`not_qthm_star54_45_without_pair_xx`, `not_qthm_star54_45_without_pair_xy`, `not_qthm_star54_45_without_pair_yx`,
    `not_qthm_star54_45_without_pair_yy`, `not_qthm_star54_45_without_given_x`,
    `not_qthm_star54_45_without_given_y`). -/
theorem q54_45 [Reducibility S] (exx : PairExt S ψ x x) (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x)
    (eyy : PairExt S ψ y y) : QThm S (iff
    (symEx fun z => symEx fun w => QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (.or (.or (.or (ψ x x) (ψ x y)) (ψ y x)) (ψ y y))) :=
  have h := qmetExt (S := S) ψ
  qiffTrans (qmetEx (M := fun z => symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
      (Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => qextMem _) ψ)
    (qiffTrans (qpairsEx hx hy (h.1 x) (h.1 y) h.2) (qorIffCongr (qorIffCongr (qorIffCongr (qmetAt hx hx exx)
      (qmetAt hx hy exy)) (qmetAt hy hx eyx)) (qmetAt hy hy eyy)))

/-- ✱54·451 `⊢ :: ∼φ(x, x) . ∼φ(y, y) . ⊃ :. (∃z, w) . z, w ∈ ι'x ∪ ι'y . φ(z, w) . ≡ : φ(x, y) . ∨ . φ(y, x)` [✱54·45]
    The premises are those of ✱54·44 (`not_qthm_star54_451_without_pair_xx`, `not_qthm_star54_451_without_pair_xy`,
    `not_qthm_star54_451_without_pair_yx`, `not_qthm_star54_451_without_pair_yy`,
    `not_qthm_star54_451_without_given_x`, `not_qthm_star54_451_without_given_y`). -/
theorem q54_451 [Reducibility S] (exx : PairExt S ψ x x) (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x)
    (eyy : PairExt S ψ y y) : QThm S (imp (QF.and (.neg (ψ x x)) (.neg (ψ y y))) (iff
    (symEx fun z => symEx fun w => QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (.or (ψ x y) (ψ y x)))) :=
  qimpIffTransL (qiffTrans (q54_45 hx hy exx exy eyx eyy) (qiffTrans (QL.t4_31 _ _)
      (qorIffCongr (QL.t4_2 _) (QL.t4_33 _ _ _))))
    (qimpIffTrans (qimpIffSymm (qsyl (QL.t3_27 _ _) (QL.t4_74 _ _)))              -- ✱54·45
      (qimpIffSymm (qsyl (QL.t3_26 _ _) (QL.t4_74 _ _))))


/-- ✱54·452 `⊢ :: ∼φ(x, x) . ∼φ(y, y) : φ(x, y) . ≡ . φ(y, x) : ⊃ : (∃z, w) . z, w ∈ ι'x ∪ ι'y . φ(z, w) . ≡ . φ(x, y)`
    [✱54·451] The premises are those of ✱54·44 (`not_qthm_star54_452_without_pair_xx`,
    `not_qthm_star54_452_without_pair_xy`, `not_qthm_star54_452_without_pair_yx`,
    `not_qthm_star54_452_without_pair_yy`, `not_qthm_star54_452_without_given_x`,
    `not_qthm_star54_452_without_given_y`). -/
theorem q54_452 [Reducibility S] (exx : PairExt S ψ x x) (exy : PairExt S ψ x y) (eyx : PairExt S ψ y x)
    (eyy : PairExt S ψ y y) : QThm S (imp
    (QF.and (QF.and (.neg (ψ x x)) (.neg (ψ y y))) (iff (ψ x y) (ψ y x))) (iff
    (symEx fun z => symEx fun w => QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (ψ z w))
    (ψ x y))) :=
  qimpIffTrans (qsyl (QL.t3_26 _ _) (q54_451 hx hy exx exy eyx eyy))                      -- ✱54·451
    (qimpIffTransL (QL.t4_31 _ _) (qimpIffSymm (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (qiffMp (QL.t4_72 _ _))))))
end Pairs

/-- ✱54·46 `⊢ : (∃z, w) . z, w ∈ ι'x ∪ ι'y . z ≠ w . ≡ . x ≠ y` [✱54·452 . ✱13·15·16] z ≠ w is extensional in both, so
    that only x and y have a premise, that of ✱54·26, for the implication from right to left
    (`not_qthm_star54_46_without_given_x`, `not_qthm_star54_46_without_given_y`). -/
theorem q54_46 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) : QThm S (iff
    (symEx fun z => symEx fun w => QF.and
      (QF.and (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => z ∈ₖ β ∪ₖ γ)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => w ∈ₖ β ∪ₖ γ)) (z ≠ₖ w)) (x ≠ₖ y)) :=
  have hK := Arg.isKind (S := S) k
  have ne : ∀ a b : Sym V k, PairExt S (fun z w => z ≠ₖ w) a b := fun _ b => .ofExt (qextNe b) fun z => qextNeR z
  have n : ∀ {z : Sym V k}, QThm S (symGiven z) → QThm S (.neg (z ≠ₖ z)) := fun g =>
    QThm.mp (hK.reflX g) (QL.t2_12 _)                                             -- ✱13·15
  QThm.mp (qandI (qandI (n hx) (n hy)) (qiffNeg (qsym13_16 x y)))                  -- ✱13·16
    (q54_452 hx hy (ψ := fun z w => z ≠ₖ w) (ne x x) (ne x y) (ne y x) (ne y y))      -- ✱54·452

/-! ## ✱54·5 to ✱54·6 -/

/-- ι'z is not a member of 2: [✱54·26 z, z/x, y . ✱13·15], for the class. -/
theorem qunitNotTwo [Reducibility S] (φ : V k.ty) : QThm S (symUnit (Arg.app k φ) ∼∈ₖ 𝟐ₖ) :=
  QThm.mp (QThm.mp ((Arg.isKind k).refl φ) (QL.t2_12 _)) (qiffMpr (qiffNeg (qiffTrans
    (QThm.mp (qsymEqSymm (qsym22_56 (qkfunUnit.1 (Arg.app k φ)))) (qextMem 𝟐ₖ _ _)) (qcoupleTwo φ φ))))

/-- ✱54·5 for the class that ι'z ∪ ι'w is, at z and w that φ! and θ! give, and for any α. PM's Dem., line by line. -/
theorem qtwoSub [Reducibility S] (φ θ : V k.ty) (α : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟐ₖ) (iff (α ⊂ₖ symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k θ))
      (α =ₖ symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k θ)))) :=
  let P := symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k θ)
  qofMem (G := fun α => iff (α ⊂ₖ P) (α =ₖ P)) (Kind.ext_iff (qextSubL P) (Kind.ext_eqL (Arg.isKind (.cls k)) P)) 𝟐ₖ
    (fun η =>
      let α := Arg.app (V := V) (.cls k) η
      have gα := (Arg.isKind (S := S) (.cls k)).red_p η
      have h2 : QThm S (imp (α ∈ₖ 𝟐ₖ) (α ≠ₖ Λₖ)) := qsyl (qsyl (qiffMp (qmemTwo α)) (q10_11_28 fun _ => QL.t3_26 _ _))
        (qiffMp (QThm.mp gα (qsym24_54Under (QL.t2_08 _))))                       -- ✱54·3.✱24·54 (2)
      have h3 : ∀ χ : V k.ty, QThm S (imp (α ∈ₖ 𝟐ₖ) (α ≠ₖ symUnit (Arg.app k χ))) := fun χ =>
        QThm.mp (qsyl (qsyl (qextMem 𝟐ₖ α (symUnit (Arg.app k χ))) (QL.t3_26 _ _))
          (qsyl (QL.t2_16 _ _) (QThm.mp (qunitNotTwo χ) (QL.t2_27 _ _)))) (QL.t2_03 _ _)  -- (3) (3) w/z (4)
      have h5 : QThm S (imp (α ∈ₖ 𝟐ₖ) (imp (α ⊂ₖ P) (α =ₖ P))) := qimpImpTrans
        (qput (qiffMp (qsubCouple gα ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ))))  -- ✱54·4 (1)
        (qsyl (qcomp (qcomp h2 (h3 φ)) (h3 θ)) (qsyl (qiffMp (qiffTrans (qandCongrL _ (QL.t4_56 _ _)) (QL.t4_56 _ _)))
          (QThm.mp (QL.t2_53 _ _) (QL.t2_04 _ _ _))))                             -- (1).(2).(3).(4).✱2·53 (5)
      qiffUnder h5 (qput (qmprIff (qput (qsym22_42 P)) (qextSubL P α P)))) α       -- ✱22·42 (6) (5).(6)

/-- ✱54·5 `⊢ :. α ∈ 2 . ⊃ : α ⊂ ι'z ∪ ι'w . ≡ . α = ι'z ∪ ι'w`. PM's Dem., line by line, for the classes (`qtwoSub`).
    Nothing is asked of the letters: α ∈ 2 asserts that some φ! gives α, and each member of the equivalence that one
    gives z and w. -/
theorem q54_5 [Reducibility S] (α : Sym V (.cls k)) (z w : Sym V k) :
    QThm S (imp (α ∈ₖ 𝟐ₖ) (iff (symDesc (ιₖ ʻₖ z) fun β => symDesc (ιₖ ʻₖ w) fun γ => α ⊂ₖ β ∪ₖ γ)
      (symDesc (ιₖ ʻₖ z) fun β => symDesc (ιₖ ʻₖ w) fun γ => α =ₖ β ∪ₖ γ))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  let r : QF V := QF.and (symGiven z) (symGiven w)
  have gz : QThm S (imp (QF.and r (α ∈ₖ 𝟐ₖ)) (symGiven z)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have gw : QThm S (imp (QF.and r (α ∈ₖ 𝟐ₖ)) (symGiven w)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have e : QThm S (imp (QF.and r (α ∈ₖ 𝟐ₖ)) (iff (α ⊂ₖ symUnit z ∪ₖ symUnit w) (α =ₖ symUnit z ∪ₖ symUnit w))) :=
    qimpMpH (QL.t3_27 _ _) (qliftUnder (G := fun z w => imp (α ∈ₖ 𝟐ₖ)
        (iff (α ⊂ₖ symUnit z ∪ₖ symUnit w) (α =ₖ symUnit z ∪ₖ symUnit w)))
      (fun w => Kind.ext_imp (Kind.ext_const _)
        (Kind.ext_iff ((qmapCouple w).1.ext (qextSubR α)) ((qmapCouple w).1.ext (Kind.ext_eqR hC α))))
      (fun z => Kind.ext_imp (Kind.ext_const _)
        (Kind.ext_iff ((qmapCouple z).2.ext (qextSubR α)) ((qmapCouple z).2.ext (Kind.ext_eqR hC α))))
      (fun φ θ => qtwoSub φ θ α) gz gw)
  qiffOfBothH (r := r) (qiota2Given z w _) (qiota2Given z w _) (QThm.mp (qimpIffTrans
    (qiotaUnionUnder gz gw (qextSubR α)) (qimpIffTrans e (qimpIffSymm (qeqCouple α gz gw)))) (QL.t3_3 _ _ _))

/-- ✱54·51 `⊢ :. α ∈ 2 . β ∈ 1 ∪ 2 . ⊃ : α ⊂ β . ≡ . α = β`. PM's Dem., line by line. -/
theorem q54_51 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ∈ₖ 𝟐ₖ) (β ∈ₖ 𝟏ₖ ∪ₖ 𝟐ₖ)) (iff (α ⊂ₖ β) (α =ₖ β))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  let C : Sym V (.cls k) → QF V := fun β => imp (α ∈ₖ 𝟐ₖ) (iff (α ⊂ₖ β) (α =ₖ β))
  have c : Kind.Ext S (Arg.el (.cls k)) C :=
    Kind.ext_imp (Kind.ext_const _) (Kind.ext_iff (qextSubR α) (Kind.ext_eqR hC α))
  have h : QThm S (imp (β ∈ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) (C β)) := qsyl (qiffMp (qmemOneTwo β))      -- ✱54·271
    (QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun θ => qmprIff (qput (qtwoSub φ θ α))  -- ✱54·5 (1)
      (qsyl (qiffMp (qeqCoupleAt β φ θ)) (c β _))) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _)))  -- ✱11·11·35 (2)
  QThm.mp (QThm.mp h (QL.t2_04 _ _ _)) (QL.t3_31 _ _ _)

/-- ✱54·52 `⊢ :. α, β ∈ 2 . ⊃ : α ⊂ β . ≡ . α = β . ≡ . β ⊂ α` [✱54·51] The chain is the product of its two links. -/
theorem q54_52 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ∈ₖ 𝟐ₖ) (β ∈ₖ 𝟐ₖ)) (QF.and (iff (α ⊂ₖ β) (α =ₖ β)) (iff (α =ₖ β) (β ⊂ₖ α)))) :=
  have up : ∀ γ : Sym V (.cls k), QThm S (imp (γ ∈ₖ 𝟐ₖ) (γ ∈ₖ 𝟏ₖ ∪ₖ 𝟐ₖ)) := fun γ =>
    qsyl (QThm.add _ _) (qiffMpr (qsym22_34 𝟏ₖ 𝟐ₖ γ))
  qcomp (qsyl (qandMono (QL.t2_08 _) (up β)) (q54_51 α β))                         -- ✱54·51
    (qimpIffSymm (qimpIffTransR (qsyl (qsyl (QL.t3_22 _ _) (qandMono (QL.t2_08 _) (up α))) (q54_51 β α))
      (qsym13_16 β α)))

/-- x, y ∈ α . ⊃ . ι'x ∪ ι'y ⊂ α, for the classes. -/
theorem qcoupleSub [Reducibility S] (x y : Sym V k) (α : Sym V (.cls k)) :
    QThm S (imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (symUnit x ∪ₖ symUnit y ⊂ₖ α)) :=
  have u : ∀ z : Sym V k, QThm S (imp (z ∈ₖ α) (symUnit z ⊂ₖ α)) := fun z =>
    qmpIff (QL.t2_08 _) (qunitSub (qmemGiven z α) α)                               -- ✱51·2
  qsyl (qandMono (u x) (u y)) (qiffMp (qsym22_59 _ _ α))                          -- [✱22·59]

/-- ✱54·53 `⊢ : α ∈ 2 . x, y ∈ α . x ≠ y . ⊃ . α = ι'x ∪ ι'y`. PM's Dem., line by line. The hypothesis asserts that
    some φ! gives α, x and y. -/
theorem q54_53 [Reducibility S] (α : Sym V (.cls k)) (x y : Sym V k) :
    QThm S (imp (QF.and (QF.and (α ∈ₖ 𝟐ₖ) (QF.and (x ∈ₖ α) (y ∈ₖ α))) (x ≠ₖ y))
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) :=
  let H : QF V := QF.and (QF.and (α ∈ₖ 𝟐ₖ) (QF.and (x ∈ₖ α) (y ∈ₖ α))) (x ≠ₖ y)
  have m : QThm S (imp H (QF.and (x ∈ₖ α) (y ∈ₖ α))) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have gx : QThm S (imp H (symGiven x)) := qsyl m (qsyl (QL.t3_26 _ _) (qmemGiven x α))
  have gy : QThm S (imp H (symGiven y)) := qsyl m (qsyl (QL.t3_27 _ _) (qmemGiven y α))
  have h2 : QThm S (imp H (symUnit x ∪ₖ symUnit y ∈ₖ 𝟐ₖ)) := qmprIff (QL.t3_27 _ _) (qcoupleTwoUnder gx gy)
                                                                                  -- ✱54·26 (2)
  qmprIff (qmprIff (qsyl m (qcoupleSub x y α)) (qsyl (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) h2)  -- (1).(2)
    (qsyl (q54_52 α _) (QL.t3_27 _ _)))) (qeqCouple α gx gy)                      -- ✱54·52

/-- α = ι'x ∪ ι'y . ⊃ . x, y ∈ α -/
theorem qcoupleHas [Reducibility S] (α : Sym V (.cls k)) (x y : Sym V k) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ) (QF.and (x ∈ₖ α) (y ∈ₖ α))) :=
  let D : QF V := symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ
  have gx : QThm S (imp D (symGiven x)) := qsyl (qpairGiven α x y) (QL.t3_26 _ _)
  have gy : QThm S (imp D (symGiven y)) := qsyl (qpairGiven α x y) (QL.t3_27 _ _)
  have e : QThm S (imp D (α =ₖ symUnit x ∪ₖ symUnit y)) := qmpIff (QL.t2_08 _) (qeqCouple α gx gy)
  have m : ∀ {z : Sym V k}, QThm S (imp D (z ∈ₖ symUnit x ∪ₖ symUnit y)) → QThm S (imp D (z ∈ₖ α)) := fun {z} h =>
    qmprIff h (qsyl e (qextMemCls z α _))
  qcomp (m (qsyl (qsyl (qreflUnder gx) (QL.t2_2 _ _)) (qiffMpr (qmemCouple x x y))))
    (m (qsyl (qsyl (qreflUnder gy) (QThm.add _ _)) (qiffMpr (qmemCouple y x y))))  -- ✱51·16

/-- ✱54·531 `⊢ :. α ∈ 2 . ⊃ : x, y ∈ α . x ≠ y . ≡ . α = ι'x ∪ ι'y`. PM's Dem., line by line; line (3) is
    `qcoupleHas`. -/
theorem q54_531 [Reducibility S] (α : Sym V (.cls k)) (x y : Sym V k) :
    QThm S (imp (α ∈ₖ 𝟐ₖ) (iff (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ))) :=
  let D : QF V := symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ
  have h1 : QThm S (imp (α ∈ₖ 𝟐ₖ) (imp (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y)) D)) :=
    QThm.mp (qsyl (qiffMpr (QL.t4_32 _ _ _)) (q54_53 α x y)) (QL.t3_3 _ _ _)       -- ✱54·53.Exp (1)
  have gx : QThm S (imp D (symGiven x)) := qsyl (qpairGiven α x y) (QL.t3_26 _ _)
  have gy : QThm S (imp D (symGiven y)) := qsyl (qpairGiven α x y) (QL.t3_27 _ _)
  have h2 : QThm S (imp (QF.and (α ∈ₖ 𝟐ₖ) D) (x ≠ₖ y)) :=
    qmpIff (qmpIff (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qsyl (qmpIff (QL.t2_08 _) (qeqCouple α gx gy))
      (qextMem 𝟐ₖ α _)))) (qsyl (QL.t3_27 _ _) (qcoupleTwoUnder gx gy))            -- ✱54·26 (2)
  qiffUnder h1 (QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (qcoupleHas α x y)) h2) (QL.t3_3 _ _ _))
                                                                                  -- ✱51·16 (3) (2).(3) (4) (1).(4)

/-- ✱54·54 `⊢ :. α ∈ 2 . ≡ : x, y ∈ α . x ≠ y . ⊃_{x,y} . α = ι'x ∪ ι'y : (∃x, y) . x, y ∈ α . x ≠ y`. PM's Dem., line
    by line, with ✱3·35 for ✱5·3 in line (3). Nothing is asked of α: each member asserts that some φ! gives it. -/
theorem q54_54 [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (α ∈ₖ 𝟐ₖ) (QF.and
    (symAll fun x => symAll fun y => imp (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ))
    (symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y)))) :=
  have h1 := q10_11_21 fun φ => q10_11_21 fun θ =>
    qsyl (q54_531 (S := S) α (Arg.app k φ) (Arg.app k θ)) (QL.t3_26 _ _)           -- ✱54·531.✱11·11·3 (1)
  have h2 : QThm S (imp (α ∈ₖ 𝟐ₖ) (symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))) :=
    qsyl (qiffMp (q54_101 α)) (q10_11_28 fun _ => q10_11_28 fun _ =>
      qsyl (QL.t3_22 _ _) (qandMono (qcoupleHas α _ _) (QL.t2_08 _)))              -- ✱51·16.✱54·101 (2)
  have h3 : ∀ {p q r : QF V}, QThm S (imp p r) → QThm S (imp (imp p q) (imp p (QF.and r q))) := fun h =>
    QThm.mp (qcomp (qsyl (QL.t3_27 _ _) h) (qsyl (QL.t3_22 _ _) (QL.t3_35 _ _))) (QL.t3_3 _ _ _)  -- ✱5·3.✱3·27
  qiffI (qcomp h1 h2) (qsyl (QThm.mp (qsyl (q10_11_27 fun _ => q10_11_27 fun _ => h3 (QL.t3_27 _ _)) (q11_34 _ _))
    (QL.t3_31 _ _ _)) (qiffMpr (q54_101 α)))                                      -- [✱11·11·32·34] (3) Imp (4)

/-- α ∈ 0 ∪ 1 ∪ 2 . ≡ : x, y ∈ α . x ≠ y . ⊃_{x,y} . α = ι'x ∪ ι'y: what ✱54·55 says of the members, for an α that a
    predicative function gives. PM's Dem., line by line. -/
theorem qupToTwo [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (symDesc 𝟎ₖ fun ζ => α ∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ)
      (symAll fun x => symAll fun y => imp (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ))) :=
  let P : QF V := symAll fun x => symAll fun y => imp (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
    (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
  let Q : QF V := symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y)
  have h2 : QThm S (iff (QF.and P (.neg Q)) (.or (α =ₖ Λₖ) (α ∈ₖ 𝟏ₖ))) :=
    calc QF.and P (.neg Q)
        ≡ .neg Q := qiffTrans (QL.t4_3 _ _) (qiffSymm (QThm.mp (q11_63 _ _) (qiffMp (QL.t4_71 _ _))))  -- ✱11·63 [✱4·71]
      _ ≡ symAll (fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y)) := q11_521 _ _  -- [✱11·521]
      _ ≡ .or (α =ₖ Λₖ) (α ∈ₖ 𝟏ₖ) := qiffTrans (qiffSymm (QThm.mp hα (qoneOrNull (QL.t2_08 _)))) (QL.t4_31 _ _)
                                                                                  -- [✱52·4] (2)
  qiffSymm
   (calc P
      ≡ .or (QF.and P (.neg Q)) (QF.and P Q) := qiffTrans (QL.t4_42 P Q) (QL.t4_31 _ _)  -- ✱4·42 (1)
    _ ≡ .or (.or (α =ₖ Λₖ) (α ∈ₖ 𝟏ₖ)) (α ∈ₖ 𝟐ₖ) := qorIffCongr h2 (qiffSymm (q54_54 α))  -- (1).(2).✱54·54
    _ ≡ symDesc 𝟎ₖ (fun ζ => α ∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) := qiffSymm (qmemUpToTwo α))      -- [✱22·34]

/-- ✱54·55 `⊢ . 0 ∪ 1 ∪ 2 = α̂{x, y ∈ α . x ≠ y . ⊃_{x,y} . α = ι'x ∪ ι'y}`. PM's Dem., line by line, for the members
    (`qupToTwo`). -/
theorem q54_55 [Reducibility S] : QThm S (symDesc (𝟎ₖ : Sym V (.cls (.cls k)) → QF V) fun ζ => ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ =ₖ fun α =>
    symAll fun x => symAll fun y => imp (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
      (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) :=
  qzeroIs.eqL (F := fun ζ => ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) (KMap.comp (qmapUnionL 𝟐ₖ) (qmapUnionL 𝟏ₖ))
    (qsymEqMem (qextUnion _ _) fun η => qiffTrans (qiffSymm (qzeroIs.at (KMap.ext (qmapUnionL 𝟏ₖ)
      ((qmapUnionL 𝟐ₖ).ext (qextMemCls _))))) (qupToTwo ((Arg.isKind (.cls k)).red_p η)))

/-- x, y ∈ α . x ≠ y . ∼(α = ι'x ∪ ι'y) . ≡ . (∃z) . x, y, z ∈ α . x ≠ y . x ≠ z . y ≠ z, at x and y that φ! and θ!
    give, for an α that a predicative function gives: the lines of ✱54·56 from the second. -/
theorem qthirdMember [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (φ θ : V k.ty) :
    let x := Arg.app (V := V) k φ
    let y := Arg.app (V := V) k θ
    QThm S (iff (QF.and (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
        (.neg (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)))
      (symEx fun z => QF.and (QF.and (QF.and (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (z ∈ₖ α)) (x ≠ₖ y)) (x ≠ₖ z))
          (y ≠ₖ z))) :=
  let x := Arg.app (V := V) k φ
  let y := Arg.app (V := V) k θ
  let M : QF V := QF.and (x ∈ₖ α) (y ∈ₖ α)
  let P := symUnit x ∪ₖ symUnit y
  have m : QThm S (imp M (iff (.neg (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ))
      (symEx fun z => QF.and (z ∈ₖ α) (QF.and (x ≠ₖ z) (y ≠ₖ z))))) :=
    calc QF.neg (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
        ≡ (P ≠ₖ α) := qiffNeg (qiffTrans (qeqCoupleAt α φ θ) (qsym13_16 _ _))
      _ ≡[M] (∃!ₖ α −ₖ P) := qsym24_6 (qput (qgivenUnion _ _)) (qput hα) (qcoupleSub x y α)  -- [✱51·2.✱22·59] [✱24·6]
      _ ≡ symEx (fun z => QF.and (z ∈ₖ α) (QF.and (x ≠ₖ z) (y ≠ₖ z))) := q10_11_281 fun _ => qiffTrans (qsym22_32 α P _)
          (qandCongrR _ (qiffTrans (qiffNeg (qmemCouple _ x y)) (qiffTrans (qiffSymm (QL.t4_56 _ _))
            (qandIffCongr (qiffNeg (qsym13_16 _ _)) (qiffNeg (qsym13_16 _ _))))))   -- [✱51·232.Transp]
  calc QF.and (QF.and M (x ≠ₖ y)) (.neg (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ))
      ≡ QF.and (QF.and M (x ≠ₖ y)) (symEx fun z => QF.and (z ∈ₖ α) (QF.and (x ≠ₖ z) (y ≠ₖ z))) :=
        QThm.mp (qsyl (QL.t3_26 _ _) m) (qiffMp (QL.t5_32 _ _ _))
    _ ≡ symEx (fun z => QF.and (QF.and M (x ≠ₖ y)) (QF.and (z ∈ₖ α) (QF.and (x ≠ₖ z) (y ≠ₖ z)))) := qiffSymm
        (q10_35 _ _)
    _ ≡ symEx (fun z => QF.and (QF.and (QF.and (QF.and M (z ∈ₖ α)) (x ≠ₖ y)) (x ≠ₖ z)) (y ≠ₖ z)) := q10_11_281 fun _ =>
        qiffTrans (qiffSymm (QL.t4_32 _ _ _)) (qiffTrans (qiffSymm (QL.t4_32 _ _ _))
          (qandCongrL _ (qandCongrL _ (qandSwapR _ _ _))))

/-- ✱54·56 `⊢ : α ∼∈ 0 ∪ 1 ∪ 2 . ≡ . (∃x, y, z) . x, y, z ∈ α . x ≠ y . x ≠ z . y ≠ z`. PM's Dem.; the lines from the
    second on are `qthirdMember`, in which x, y ∈ α is kept as a factor where PM goes to ι'x ∪ ι'y ⊂ α and back. α has
    the premise of ✱54·4, for the implication from left to right (`not_qthm_star54_56_without_given`). -/
theorem q54_56 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (symDesc 𝟎ₖ fun ζ => α ∼∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) (symEx fun x => symEx fun y => symEx fun z =>
      QF.and (QF.and (QF.and (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (z ∈ₖ α)) (x ≠ₖ y)) (x ≠ₖ z)) (y ≠ₖ z))) :=
  have e : Kind.Ext S (Arg.el (.cls (.cls k))) fun ζ => α ∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ :=
    KMap.ext (qmapUnionL 𝟏ₖ) ((qmapUnionL 𝟐ₖ).ext (qextMemCls α))
  calc symDesc 𝟎ₖ (fun ζ => α ∼∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ)
      ≡ .neg (symDesc 𝟎ₖ fun ζ => α ∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) := qiffTrans
        (qzeroIs.at fun ζ ζ' => qsyl (e ζ ζ') (qiffMp (QL.t4_11 _ _))) (qiffNeg (qiffSymm (qzeroIs.at e)))
    _ ≡ .neg (symAll fun x => symAll fun y => imp (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
          (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)) := qiffNeg (qupToTwo hα)  -- ✱54·55
    _ ≡ symEx (fun x => symEx fun y => QF.and (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))
          (.neg (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ))) := qiffTrans (q10_253 _)
        (q10_11_281 fun _ => qiffTrans (q10_253 _) (q10_11_281 fun _ => QL.t4_61 _ _))  -- ✱11·52
    _ ≡ symEx (fun x => symEx fun y => symEx fun z => QF.and
        (QF.and (QF.and (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (z ∈ₖ α))
          (x ≠ₖ y)) (x ≠ₖ z)) (y ≠ₖ z)) := q10_11_281 fun φ => q10_11_281 fun θ => qthirdMember hα φ θ

/-- ✱54·6 `⊢ :. α ∩ β = Λ . x, x' ∈ α . y, y' ∈ β . ⊃ : ι'x ∪ ι'y = ι'x' ∪ ι'y' . ≡ . x = x' . y = y'`. PM's Dem.,
    line by line. The hypothesis asserts that some φ! gives the four letters. -/
theorem q54_6 [Reducibility S] (α β : Sym V (.cls k)) (x x' y y' : Sym V k) :
    QThm S (imp (QF.and (QF.and (α ∩ₖ β =ₖ Λₖ) (QF.and (x ∈ₖ α) (x' ∈ₖ α))) (QF.and (y ∈ₖ β) (y' ∈ₖ β)))
      (iff (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ y) fun δ => symDesc (ιₖ ʻₖ x') fun γ' =>
          symDesc (ιₖ ʻₖ y') fun δ' => γ ∪ₖ δ =ₖ γ' ∪ₖ δ') (QF.and (x =ₖ x') (y =ₖ y')))) :=
  let H : QF V := QF.and (QF.and (α ∩ₖ β =ₖ Λₖ) (QF.and (x ∈ₖ α) (x' ∈ₖ α))) (QF.and (y ∈ₖ β) (y' ∈ₖ β))
  have mx : QThm S (imp H (x ∈ₖ α)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
  have mx' : QThm S (imp H (x' ∈ₖ α)) := qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
  have my : QThm S (imp H (y ∈ₖ β)) := qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)
  have my' : QThm S (imp H (y' ∈ₖ β)) := qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)
  have g : ∀ {z : Sym V k} {γ : Sym V (.cls k)}, QThm S (imp H (z ∈ₖ γ)) → QThm S (imp H (symGiven z)) :=
    fun {z γ} h => qsyl h (qmemGiven z γ)
  have u : ∀ {z : Sym V k} {γ : Sym V (.cls k)}, QThm S (imp H (z ∈ₖ γ)) → QThm S (imp H (symUnit z ⊂ₖ γ)) :=
    fun {_ γ} h => qmpIff h (qunitSub (g h) γ)                                     -- ✱51·2
  have q : ∀ z : Sym V k, QThm S (imp H (symGiven (symUnit z))) := fun z => qput (qkfunUnit.1 z)
  qimpIffTrans (qiota4Under (g mx) (g my) (g mx') (g my')) (qimpIffTrans
    (qsym24_48 (q x) (q x') (q y) (q y') (u mx) (u mx') (u my) (u my') (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)))
                                                                                  -- [✱24·48]
    (Kind.qimpAndIffCongr (qunitEq (g mx)) (qunitEq (g my))))                      -- [✱51·23]

/-! ## The notions for terms, and ✱54·43 without ι, 1 and 2 -/

/-- For terms 0 is ι'Λ and 2 is α̂{(∃x, y) . x ≠ y . α = ι'x ∪ ι'y}, with ✱20·072 for ι'x. -/
theorem check_star54_01 (a : Ty) : @symZero V (.ind a) =
      (fun κ => symHolds (k := .cls (.cls (.ind a))) (l := .cls (.ind a)) κ ιₖ Λ) ∧
    @symTwo V (.ind a) = fun α => ex fun x : V a => ex fun y => QF.and (nident x y)
      (descCls (fun β => symHolds (k := .cls (.ind a)) (l := .ind a) β ιₖ x) fun β =>
        descCls (fun γ => symHolds (k := .cls (.ind a)) (l := .ind a) γ ιₖ y) fun γ => clsEq α (β ∪ γ)) := ⟨rfl, rfl⟩
/-- ✱54·43 with 1 and 2 written out, for classes of things of any kind: if α has just one member and β just one, then α
    and β have no member in common if and only if there are two different things x and y such that the members of
    α ∪ β are just x and y. -/
theorem check_star54_43_plain [Reducibility S] (α β : Sym V (.cls k)) : QThm S (imp
    (QF.and (symEx fun x => symAll fun z => iff (z ∈ₖ α) (z =ₖ x))
        (symEx fun y => symAll fun z => iff (z ∈ₖ β) (z =ₖ y)))
    (iff (α ∩ₖ β =ₖ Λₖ) (symEx fun x => symEx fun y => QF.and (x ≠ₖ y)
      (symAll fun z => iff (z ∈ₖ α ∪ₖ β) (.or (z =ₖ x) (z =ₖ y)))))) :=
  qsyl (qiffMpr (qandIffCongr (q52_11 α) (q52_11 β))) (qimpIffTransR (q54_43 α β) (qiffTrans (q54_101 _)
    (q10_11_281 fun φ => q10_11_281 fun θ => qandCongrR _ (qiffTrans (qeqCoupleAt _ φ θ) (qiffTrans
      (qsym20_43 (qgivenUnion α β) (qgivenUnion _ _)) (q10_11_271 fun _ =>
        qiffIffCongr (QL.t4_2 _) (qmemCouple _ _ _)))))))
/-- For a class of terms, in the notation of the earlier files. -/
theorem check_star54_43_terms [Reducibility S] {a : Ty} (α β : V a → QF V) : QThm S (imp
    (QF.and (ex fun x => .all fun z => iff (z ∈ α) (ident z x)) (ex fun y => .all fun z => iff (z ∈ β) (ident z y)))
    (iff (clsEq (α ∩ β) Λ) (ex fun x => ex fun y => QF.and (nident x y)
      (.all fun z => iff (z ∈ α ∪ β) (.or (ident z x) (ident z y)))))) := check_star54_43_plain (k := .ind a) α β

/-! ## What the premises are for -/

section Pairs
variable {x y : Sym V k} {τ : Sym V k → Sym V k → QF V}
/-- z, w ∈ ι'x ∪ ι'y, as ✱54·44 to ✱54·46 have it: a short form for the counter-models below. -/
@[reducible] def QF.symBothIn (x y z w : Sym V k) : QF V :=
  QF.and (symDesc (symFn symIota x) fun β => symDesc (symFn symIota y) fun γ => symMem z (symUnion β γ))
    (symDesc (symFn symIota x) fun β => symDesc (symFn symIota y) fun γ => symMem w (symUnion β γ))
/-- What each of ✱54·44 to ✱54·452 gives for a τ with ∼τ(x, x), ∼τ(y, y) and τ(x, y) . ≡ . τ(y, x), when it is taken
    for τ or for ∼τ: if x ≠ y, then z, w ∈ ι'x ∪ ι'y . z ≠ w . τ(z, w) implies τ(x, y), and τ(x, y) implies whatever
    z, w ∈ ι'x ∪ ι'y implies. -/
def CoupleGives (S : Sys V) (x y : Sym V k) (τ : Sym V k → Sym V k → QF V) : Prop :=
  (∀ φ θ, QThm S (imp (x ≠ₖ y) (imp (QF.and (QF.and (symBothIn x y (Arg.app k φ) (Arg.app k θ))
      (Arg.app k φ ≠ₖ Arg.app k θ)) (τ (Arg.app k φ) (Arg.app k θ))) (τ x y)))) ∧
    ∀ g, (∀ φ θ, QThm S (imp (symBothIn x y (Arg.app k φ) (Arg.app k θ)) g)) → QThm S (imp (x ≠ₖ y) (imp (τ x y) g))
/-- From (∃z, w) . N(z, w) . τ(z, w) . ≡ . τ(x, y), if N is between z, w ∈ ι'x ∪ ι'y . z ≠ w and z, w ∈ ι'x ∪ ι'y. -/
theorem CoupleGives.ofEx {N : Sym V k → Sym V k → QF V}
    (n1 : ∀ z w, QThm S (imp (QF.and (symBothIn x y z w) (z ≠ₖ w)) (N z w)))
        (n2 : ∀ z w, QThm S (imp (N z w) (symBothIn x y z w)))
    (h : QThm S (imp (x ≠ₖ y) (iff (symEx fun z => symEx fun w => QF.and (N z w) (τ z w)) (τ x y)))) :
    CoupleGives S x y τ :=
  ⟨fun φ θ => qimpImpTrans (qput (qsyl (qandMono (n1 _ _) (QL.t2_08 _)) (qsyl
      (q10_24 (fun θ => QF.and (N (Arg.app k φ) (Arg.app k θ)) (τ (Arg.app k φ) (Arg.app k θ))) θ)
      (q10_24 (fun φ => symEx fun w => QF.and (N (Arg.app k φ) w) (τ (Arg.app k φ) w)) φ)))) (qsyl h (QL.t3_26 _ _)),
    fun _ hg => qimpImpTransR (qsyl h (QL.t3_27 _ _)) (QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun θ =>
      qsyl (QL.t3_26 _ _) (qsyl (n2 _ _) (hg φ θ))) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _)))⟩
/-- The same from N(z, w) . ⊃_{z,w} . ∼τ(z, w) : ≡ . ∼τ(x, y). -/
theorem CoupleGives.ofAll {N : Sym V k → Sym V k → QF V}
    (n1 : ∀ z w, QThm S (imp (QF.and (symBothIn x y z w) (z ≠ₖ w)) (N z w)))
        (n2 : ∀ z w, QThm S (imp (N z w) (symBothIn x y z w)))
    (h : QThm S (imp (x ≠ₖ y) (iff (symAll fun z => symAll fun w => imp (N z w) (.neg (τ z w))) (.neg (τ x y))))) :
    CoupleGives S x y τ :=
  .ofEx n1 n2 (qimpIffTransL (q11_52 _ _) (qimpIffTransR (qnegUnder h) (qiffSymm (QL.t4_13 _))))
/-- A factor x ≠ y in τ can be left out. -/
theorem CoupleGives.ofNe (h : CoupleGives S x y fun z w => QF.and (x ≠ₖ y) (τ z w)) : CoupleGives S x y τ :=
  ⟨fun φ θ => qimpImpTransR (qimpImpTrans (QThm.mp (qcomp (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
      (qcomp (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _)))) (QL.t3_3 _ _ _)) (h.1 φ θ)) (QL.t3_27 _ _),
    fun g hg => qimpImpTrans (QL.t3_2 _ _) (h.2 g hg)⟩
/-- x and y can be exchanged, if predicative functions give them and τ(x, y) . ≡ . τ(y, x). -/
theorem CoupleGives.turn [Reducibility S] (h : CoupleGives S x y τ) (hx : QThm S (symGiven x))
    (hy : QThm S (symGiven y)) (e : QThm S (iff (τ x y) (τ y x))) : CoupleGives S y x τ :=
  have n : QThm S (imp (y ≠ₖ x) (x ≠ₖ y)) := qiffMp (qiffNeg (qsym13_16 y x))
  have m : ∀ z : Sym V k, QThm S (iff (z ∈ₖ symUnit y ∪ₖ symUnit x) (z ∈ₖ symUnit x ∪ₖ symUnit y)) := fun z =>
    qiffTrans (qmemCouple z y x) (qiffTrans (QL.t4_31 _ _) (qiffSymm (qmemCouple z x y)))
  have b : ∀ z w : Sym V k, QThm S (iff (symBothIn y x z w) (symBothIn x y z w)) := fun z w =>
    qiffTrans (qtwoMembers hy hx z w) (qiffTrans (qandIffCongr (m z) (m w)) (qiffSymm (qtwoMembers hx hy z w)))
  ⟨fun φ θ => qsyl n (qimpImpTransR (qimpImpTrans (qput (qandMono (qandMono (qiffMp (b _ _)) (QL.t2_08 _))
      (QL.t2_08 _))) (h.1 φ θ)) (qiffMp e)),
    fun g hg => qsyl n (qimpImpTrans (qput (qiffMpr e)) (h.2 g fun φ θ => qsyl (qiffMpr (b _ _)) (hg φ θ)))⟩
section Good
variable (h1 : QThm S (.neg (τ x x))) (h2 : QThm S (.neg (τ y y))) (h3 : QThm S (iff (τ x y) (τ y x)))
include h3 in
/-- τ(x, y) . ∨ . τ(y, x) : ≡ . τ(x, y) -/
theorem qtwoSame : QThm S (iff (.or (τ x y) (τ y x)) (τ x y)) :=
  qiffTrans (qorIffCongr (QL.t4_2 _) (qiffSymm h3)) (qiffSymm (QL.t4_25 _))
include h1 h2 h3
/-- The four disjuncts of ✱54·45 come to τ(x, y). -/
theorem qfourSame : QThm S (iff (.or (.or (.or (τ x x) (τ x y)) (τ y x)) (τ y y)) (τ x y)) :=
  qiffTrans (qiffTrans (QL.t4_31 _ _) (qiffSymm (QThm.mp h2 (QL.t4_74 _ _))))
    (qiffTrans (qorIffCongr (qiffSymm (QThm.mp h1 (QL.t4_74 _ _))) (QL.t4_2 _)) (qtwoSame h3))
/-- ✱54·44 for ∼τ gives what `CoupleGives` says. -/
theorem qgives44 (h : QThm S (iff (symAll fun z => symAll fun w => imp (symBothIn x y z w) (.neg (τ z w)))
    (QF.and (QF.and (QF.and (.neg (τ x x)) (.neg (τ x y))) (.neg (τ y x))) (.neg (τ y y))))) : CoupleGives S x y τ :=
  .ofAll (fun _ _ => QL.t3_26 _ _) (fun _ _ => QL.t2_08 _) (qput (qiffTrans h (qiffTrans (qiffTrans (qandCongrL _
    (qiffTrans (qandCongrL _ (QL.t4_56 _ _)) (QL.t4_56 _ _))) (QL.t4_56 _ _)) (qiffNeg (qfourSame h1 h2 h3)))))
omit h1 h2 in
/-- ✱54·442 for ∼τ, -/
theorem qgives442 (h : QThm S (imp (x ≠ₖ y) (iff
    (symAll fun z => symAll fun w => imp (QF.and (symBothIn x y z w) (z ≠ₖ w)) (.neg (τ z w)))
    (QF.and (.neg (τ x y)) (.neg (τ y x)))))) : CoupleGives S x y τ :=
  .ofAll (fun _ _ => QL.t2_08 _) (fun _ _ => QL.t3_26 _ _)
    (qimpIffTransR h (qiffTrans (QL.t4_56 _ _) (qiffNeg (qtwoSame h3))))
omit h1 h2 in
/-- ✱54·441, -/
theorem qgives441 (h : QThm S (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn x y z w) (z ≠ₖ w))
    (.neg (τ z w)))
    (.or (x =ₖ y) (QF.and (.neg (τ x y)) (.neg (τ y x)))))) : CoupleGives S x y τ :=
  qgives442 h3 (qimpIffTransL h (qimpIffSymm (QL.t4_74 _ _)))
omit h1 h2 in
/-- ✱54·443, -/
theorem qgives443 (h : QThm S (imp (QF.and (x ≠ₖ y) (iff (.neg (τ x y)) (.neg (τ y x)))) (iff
    (symAll fun z => symAll fun w => imp (QF.and (symBothIn x y z w) (z ≠ₖ w)) (.neg (τ z w))) (.neg (τ x y))))) :
    CoupleGives S x y τ :=
  .ofAll (fun _ _ => QL.t2_08 _) (fun _ _ => QL.t3_26 _ _) (qsyl (qcomp (QL.t2_08 _) (qput (qiffNeg h3))) h)
/-- ✱54·45 for τ, -/
theorem qgives45 (h : QThm S (iff (symEx fun z => symEx fun w => QF.and (symBothIn x y z w) (τ z w))
    (.or (.or (.or (τ x x) (τ x y)) (τ y x)) (τ y y)))) : CoupleGives S x y τ :=
  .ofEx (fun _ _ => QL.t3_26 _ _) (fun _ _ => QL.t2_08 _) (qput (qiffTrans h (qfourSame h1 h2 h3)))
/-- ✱54·451 -/
theorem qgives451 (h : QThm S (imp (QF.and (.neg (τ x x)) (.neg (τ y y)))
    (iff (symEx fun z => symEx fun w => QF.and (symBothIn x y z w) (τ z w)) (.or (τ x y) (τ y x))))) :
    CoupleGives S x y τ :=
  .ofEx (fun _ _ => QL.t3_26 _ _) (fun _ _ => QL.t2_08 _) (qput (qiffTrans (QThm.mp (qandI h1 h2) h) (qtwoSame h3)))
/-- and ✱54·452. -/
theorem qgives452 (h : QThm S (imp (QF.and (QF.and (.neg (τ x x)) (.neg (τ y y))) (iff (τ x y) (τ y x)))
    (iff (symEx fun z => symEx fun w => QF.and (symBothIn x y z w) (τ z w)) (τ x y)))) : CoupleGives S x y τ :=
  .ofEx (fun _ _ => QL.t3_26 _ _) (fun _ _ => QL.t2_08 _) (qput (QThm.mp (qandI (qandI h1 h2) h3) h))
end Good

/-- ∼(z = z . ≡ . w = w): of z and w just one is given by a predicative function. -/
@[reducible] def QF.symOneGiven (z w : Sym V k) : QF V := .neg (iff (symEq z z) (symEq w w))
/-- It is extensional in both, false of x and x, and symmetrical. -/
theorem qoneGivenExt [Reducibility S] : (∀ w, Kind.Ext S (Arg.el k) fun z : Sym V k => symOneGiven z w) ∧
    ∀ z, Kind.Ext S (Arg.el k) (symOneGiven z : Sym V k → QF V) :=
  ⟨fun _ _ _ => qsyl (Kind.ext_iff qextUniv (Kind.ext_const _) _ _) (qiffMp (QL.t4_11 _ _)),
    fun _ _ _ => qsyl (Kind.ext_iff (Kind.ext_const _) qextUniv _ _) (qiffMp (QL.t4_11 _ _))⟩
/-- ∼symOneGiven(z, z) -/
theorem qoneGivenSelf (z : Sym V k) : QThm S (.neg (symOneGiven z z)) := QThm.mp (QL.t4_2 _) (QL.t2_12 _)
/-- symOneGiven(z, w) . ≡ . symOneGiven(w, z) -/
theorem qoneGivenComm (z w : Sym V k) : QThm S (iff (symOneGiven z w) (symOneGiven w z)) := qiffNeg (QL.t4_21 _ _)
/-- If it has what `CoupleGives` says at an x and a y of which one gives y, then one gives x, -/
theorem CoupleGives.givenX [Reducibility S] (h : CoupleGives S x y symOneGiven) (hy : QThm S (symGiven y)) :
    QThm S (symGiven x) :=
  have e := qeqGivenL (S := S) x x
  QThm.mp (qimpMpH (QThm.mp (qsyl (qiffElimOf ((Arg.isKind k).reflX hy)) e) (QL.t2_16 _ _))
    (qsyl (QThm.mp (qeqGivenL x y) (QL.t2_16 _ _)) (h.2 _ fun _ _ => qsyl (QL.t3_26 _ _) (qiotaGiven x _))))
        (QL.t2_18 _)
/-- and with x and y exchanged. -/
theorem CoupleGives.givenY [Reducibility S] (h : CoupleGives S x y symOneGiven) (hx : QThm S (symGiven x)) :
    QThm S (symGiven y) :=
  have e := qeqGivenL (S := S) y y
  QThm.mp (qimpMpH (QThm.mp (qsyl (qsyl (qiffMp (QL.t4_21 _ _)) (qiffElimOf ((Arg.isKind k).reflX hx))) e)
      (QL.t2_16 _ _))
    (qsyl (QThm.mp (qeqGivenR x y) (QL.t2_16 _ _)) (h.2 _ fun _ _ => qsyl (QL.t3_26 _ _) (qsyl (qiota2Given x y _)
      (QL.t3_27 _ _))))) (QL.t2_18 _)

/-- `z ≠ w : w = y . Tz . ∨ . z = y . Tx`. If predicative functions give x and y, then of x and y, and of y and x, it
    says x ≠ y . Tx (`qmarkXY`, `qmarkYX`). It is extensional in w whatever T is (`qmarkExt`). -/
@[reducible] def QF.symMark (T : Sym V k → QF V) (x y z w : Sym V k) : QF V :=
  QF.and (symNe z w) (.or (QF.and (symEq w y) (T z)) (QF.and (symEq z y) (T x)))
/-- That it is extensional in w. -/
theorem qmarkExt [Reducibility S] (T : Sym V k → QF V) (x y z : Sym V k) : Kind.Ext S (Arg.el k) (symMark T x y z) :=
  Kind.ext_and (qextNeR z) (qextOr (Kind.ext_and (Kind.ext_eqL (Arg.isKind k) y) (Kind.ext_const _)) (Kind.ext_const _))
section Mark
variable [Reducibility S] (T : Sym V k → QF V) (φ θ : V k.ty)
/-- It is false of z and z, if a predicative function gives z, -/
theorem qmarkSelf (x y : Sym V k) (η : V k.ty) : QThm S (.neg (symMark T x y (Arg.app k η) (Arg.app k η))) :=
  QThm.mp (QThm.mp ((Arg.isKind k).refl η) (QL.t2_12 _)) (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _))
/-- of x and y it says x ≠ y . Tx, -/
theorem qmarkXY : QThm S (iff (symMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k φ) (Arg.app k θ))
    (QF.and (Arg.app k φ ≠ₖ Arg.app k θ) (T (Arg.app k φ)))) :=
  qandCongrR _ (qiffI (QThm.mp (qandI (QL.t3_27 _ _) (QL.t3_27 _ _)) (QL.t3_44 _ _ _))
    (qsyl (qcomp (qput ((Arg.isKind k).refl θ)) (QL.t2_08 _)) (QL.t2_2 _ _)))
/-- and of y and x the same. -/
theorem qmarkYX : QThm S (iff (symMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k θ) (Arg.app k φ))
    (QF.and (Arg.app k φ ≠ₖ Arg.app k θ) (T (Arg.app k φ)))) :=
  qiffTrans (qandCongrL _ (qiffNeg (qsym13_16 _ _))) (QThm.mp (qimpIffTransR (qimpIffSymm (qsyl
    (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _)) (QL.t4_74 _ _))) (qand_true_left ((Arg.isKind k).refl θ)))
    (qiffMp (QL.t5_32 _ _ _)))
/-- so the two are equivalent. -/
theorem qmarkSame : QThm S (iff (symMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k φ) (Arg.app k θ))
    (symMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k θ) (Arg.app k φ))) :=
  qiffTrans (qmarkXY T φ θ) (qiffSymm (qmarkYX T φ θ))
/-- The mark with the factor x ≠ y. It is extensional in w as before, and for w = x it is extensional in z too, whatever
    T is, since then w = y is false. -/
@[reducible] def QF.symMarkNe (T : Sym V k → QF V) (x y z w : Sym V k) : QF V :=
  QF.and (symNe x y) (symMark T x y z w)
/-- That it is extensional in w, -/
theorem qmarkNeExt (x y z : Sym V k) : Kind.Ext S (Arg.el k) (symMarkNe T x y z) :=
  Kind.ext_and (Kind.ext_const _) (qmarkExt T x y z)
/-- and in z for w = x. -/
theorem qmarkNeExtAt (x y : Sym V k) : Kind.Ext S (Arg.el k) fun z => symMarkNe T x y z x :=
  Kind.ext_of_iff (fun _ => QThm.mp (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qimpIffSymm (qsyl
      (QThm.mp (QL.t3_26 _ _) (QL.t2_16 _ _)) (QL.t4_74 _ _)))) (qiffMp (QL.t5_32 _ _ _)))
    (Kind.ext_and (Kind.ext_const (x ≠ₖ y)) (Kind.ext_and (qextNe x)
      (Kind.ext_and (Kind.ext_eqL (Arg.isKind k) y) (Kind.ext_const (T x)))))
/-- It is false of z and z, if a predicative function gives z, -/
theorem qmarkNeSelf (x y : Sym V k) (η : V k.ty) : QThm S (.neg (symMarkNe T x y (Arg.app k η) (Arg.app k η))) :=
  QThm.mp (qmarkSelf T x y η) (QThm.mp (QL.t3_27 _ _) (QL.t2_16 _ _))
/-- and of x and y it says what it says of y and x. -/
theorem qmarkNeSame : QThm S (iff (symMarkNe T (Arg.app k φ) (Arg.app k θ) (Arg.app k φ) (Arg.app k θ))
    (symMarkNe T (Arg.app k φ) (Arg.app k θ) (Arg.app k θ) (Arg.app k φ))) := qandCongrR _ (qmarkSame T φ θ)
end Mark

/-- ∼G is extensional if G is. -/
theorem qextNeg {G : Sym V k → QF V} (h : Kind.Ext S (Arg.el k) G) : Kind.Ext S (Arg.el k) fun X => .neg (G X) :=
  fun X Y => qsyl (h X Y) (qiffMp (QL.t4_11 _ _))

/-- That Tu implies Tx for u = x, if it does so where x is not the class θ, for any θ: θ is taken for Λ and for V, of
    which x is not both. -/
theorem qhalfOfNe [Reducibility S] {T : Sym V (.cls k) → QF V} (c : V k.ty) (φ η : V (Arg.cls k).ty)
    (a : ∀ θ, QThm S (imp (Arg.app (.cls k) φ ≠ₖ Arg.app (.cls k) θ) (imp (Arg.app (.cls k) η =ₖ Arg.app (.cls k) φ)
      (imp (T (Arg.app (.cls k) η)) (T (Arg.app (.cls k) φ)))))) :
    QThm S (imp (Arg.app (.cls k) η =ₖ Arg.app (.cls k) φ) (imp (T (Arg.app (.cls k) η)) (T (Arg.app (.cls k) φ)))) :=
  have hK := Arg.isKind (S := S) (.cls k)
  let x := Arg.app (V := V) (.cls k) φ
  let u := Arg.app (V := V) (.cls k) η
  let K : QF V := imp (u =ₖ x) (imp (T u) (T x))
  have b : ∀ {Y : Sym V (.cls k)}, QThm S (symGiven Y) → QThm S (imp (x ≠ₖ Y) K) := fun g =>
    QThm.mp (q10_11 a) (Kind.all_at (Kind.ext_imp (qextNeR x) (Kind.ext_const K)) g)
  have n : QThm S (.or (x ≠ₖ Λₖ) (x ≠ₖ 𝐕ₖ)) := QThm.mp (QThm.mp (qsym24_1 c) (QThm.mp (qsyl
    (qandMono (hK.symm x Λₖ) (QL.t2_08 _)) (hK.trans Λₖ x 𝐕ₖ)) (QL.t2_16 _ _))) (qiffMp (QL.t4_51 _ _))
  QThm.mp n (QThm.mp (qandI (b qgivenNull) (b qgivenUniv)) (QL.t3_44 _ _ _))
/-- That identical x have equivalent Tx, from `CoupleGives` for the mark of T at all x and y: for u = x the mark is Tu
    at u and y, and Tx at x and y; and y is taken for Λ and for V, of which x is not both. -/
theorem qmarkHalf [Reducibility S] {T : Sym V (.cls k) → QF V} (c : V k.ty)
    (h : ∀ φ θ η : V (Arg.cls k).ty, QThm S (imp (Arg.app (.cls k) φ ≠ₖ Arg.app (.cls k) θ) (imp (QF.and (QF.and
      (QF.and (Arg.app (.cls k) η ∈ₖ symUnit (Arg.app (.cls k) φ) ∪ₖ symUnit (Arg.app (.cls k) θ))
        (Arg.app (.cls k) θ ∈ₖ symUnit (Arg.app (.cls k) φ) ∪ₖ symUnit (Arg.app (.cls k) θ)))
      (Arg.app (.cls k) η ≠ₖ Arg.app (.cls k) θ)) (T (Arg.app (.cls k) η))) (T (Arg.app (.cls k) φ)))))
    (φ η : V (Arg.cls k).ty) :
    QThm S (imp (Arg.app (.cls k) η =ₖ Arg.app (.cls k) φ) (imp (T (Arg.app (.cls k) η)) (T (Arg.app (.cls k) φ)))) :=
  have hK := Arg.isKind (S := S) (.cls k)
  let x := Arg.app (V := V) (.cls k) φ
  let u := Arg.app (V := V) (.cls k) η
  let K : QF V := imp (u =ₖ x) (imp (T u) (T x))
  qhalfOfNe c φ η fun θ =>
    let y := Arg.app (V := V) (.cls k) θ
    let H : QF V := QF.and (QF.and (x ≠ₖ y) (u =ₖ x)) (T u)
    have p : QThm S (imp H (x ≠ₖ y)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
    have q : QThm S (imp H (u =ₖ x)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
    have m : QThm S (imp H (QF.and (u ∈ₖ symUnit x ∪ₖ symUnit y) (y ∈ₖ symUnit x ∪ₖ symUnit y))) := qcomp
      (qsyl q (qsyl (QL.t2_2 _ _) (qiffMpr (qmemCouple u x y))))
      (qput (QThm.mp (QThm.mp (hK.refl θ) (QThm.add _ _)) (qiffMpr (qmemCouple y x y))))
    QThm.mp (QThm.mp (qimpMpH (qcomp (qcomp m (qmprIff p (qsyl q (qextNe y u x)))) (QL.t3_27 _ _)) (qsyl p (h φ θ η)))
      (QL.t3_3 _ _ _)) (QL.t3_3 _ _ _)

/-- `x ≠ y . z = x . w = x . Tz`: a mark at the pair (x, x). Identical pairs give equivalent values at (x, y), (y, x)
    and (y, y), where it is false (`qselfMarkAt`), and not at (x, x). -/
@[reducible] def QF.symSelfMark (T : Sym V k → QF V) (x y z w : Sym V k) : QF V :=
  QF.and (symNe x y) (QF.and (QF.and (symEq z x) (symEq w x)) (T z))
/-- A is incompatible with B if with both a proposition and its denial follow. -/
theorem qnotBoth {A B C : QF V} (h1 : QThm S (imp (QF.and A B) C)) (h2 : QThm S (imp (QF.and A B) (.neg C))) :
    QThm S (imp A (.neg B)) :=
  QThm.mp (QThm.mp (QL.t3_24 C) (QThm.mp (qcomp h1 h2) (QL.t2_16 _ _))) (QL.t2_14 _)
/-- A ψ that is false at every pair identical with a given one is false there, and has equivalent values. -/
theorem PairExt.ofFalse [Reducibility S] {ψ : Sym V k → Sym V k → QF V} {α β : V k.ty}
    (h : ∀ φ θ, QThm S (imp (QF.and (Arg.app k φ =ₖ Arg.app k α) (Arg.app k θ =ₖ Arg.app k β))
      (.neg (ψ (Arg.app k φ) (Arg.app k θ))))) :
    PairExt S ψ (Arg.app k α) (Arg.app k β) ∧ QThm S (.neg (ψ (Arg.app k α) (Arg.app k β))) :=
  have n := QThm.mp (qandI ((Arg.isKind k).refl α) ((Arg.isKind k).refl β)) (h α β)
  ⟨fun φ θ => qsyl (qcomp (h φ θ) (qput n)) (QL.t5_21 _ _), n⟩
section Self
variable [Reducibility S] (T : Sym V k → QF V) (φ θ : V k.ty)
/-- z = a . z = b . ⊃ . b = a, under H -/
theorem qmeetEq {H : QF V} {z a b : Sym V k} (h1 : QThm S (imp H (z =ₖ a))) (h2 : QThm S (imp H (z =ₖ b))) :
    QThm S (imp H (b =ₖ a)) :=
  qsyl (qcomp (qsyl h2 ((Arg.isKind k).symm _ _)) h1) ((Arg.isKind k).trans _ _ _)
/-- The mark at (a, b), if z = a . w = b and z = x . w = x together give x = y. -/
theorem qselfMarkAt {α β : V k.ty} (h : ∀ η ζ, QThm S (imp (QF.and (QF.and (Arg.app k η =ₖ Arg.app k α)
      (Arg.app k ζ =ₖ Arg.app k β)) (QF.and (Arg.app k η =ₖ Arg.app k φ) (Arg.app k ζ =ₖ Arg.app k φ)))
        (Arg.app k φ =ₖ Arg.app k θ))) :
    PairExt S (symSelfMark T (Arg.app k φ) (Arg.app k θ)) (Arg.app k α) (Arg.app k β) ∧
      QThm S (.neg (symSelfMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k α) (Arg.app k β))) :=
  PairExt.ofFalse fun η ζ => qnotBoth (qsyl (qandMono (QL.t2_08 _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))) (h η ζ))
    (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
/-- It is false at (x, y), at (y, x) and at (y, y). -/
theorem qselfMarkXY : PairExt S (symSelfMark T (Arg.app k φ) (Arg.app k θ)) (Arg.app k φ) (Arg.app k θ) ∧
    QThm S (.neg (symSelfMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k φ) (Arg.app k θ))) :=
  qselfMarkAt T φ θ fun _ _ => qmeetEq (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
theorem qselfMarkYX : PairExt S (symSelfMark T (Arg.app k φ) (Arg.app k θ)) (Arg.app k θ) (Arg.app k φ) ∧
    QThm S (.neg (symSelfMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k θ) (Arg.app k φ))) :=
  qselfMarkAt T φ θ fun _ _ => qmeetEq (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
theorem qselfMarkYY : PairExt S (symSelfMark T (Arg.app k φ) (Arg.app k θ)) (Arg.app k θ) (Arg.app k θ) ∧
    QThm S (.neg (symSelfMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k θ) (Arg.app k θ))) :=
  qselfMarkAt T φ θ fun _ _ => qmeetEq (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
/-- `symMarkNe` has equivalent values at pairs identical with (z, z), -/
theorem qmarkNeAtSelf (x y : Sym V k) (α : V k.ty) : PairExt S (symMarkNe T x y) (Arg.app k α) (Arg.app k α) :=
  (PairExt.ofFalse fun η ζ => qnotBoth (C := Arg.app k η =ₖ Arg.app k ζ)
      (qsyl (QL.t3_26 _ _) (qsyl (qcomp (QL.t3_26 _ _)
      (qsyl (QL.t3_27 _ _) ((Arg.isKind k).symm _ _))) ((Arg.isKind k).trans _ _ _)))
    (qsyl (QL.t3_27 _ _) (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _)))).1
/-- and with (z, x); so of the four pairs only (x, y) is left. -/
theorem qmarkNeAtFirst (x y z : Sym V k) : PairExt S (symMarkNe T x y) z x :=
  .ofExt (qmarkNeExtAt T x y) (qmarkNeExt T x y)
end Self

/-- What each of ✱54·44, ✱54·45, ✱54·451 and ✱54·452 gives for a τ that is false at the three pairs beside (a, a), a
    being x or y, when it is taken for τ or for ∼τ: for z and a in ι'x ∪ ι'y, τ(z, a) implies τ(a, a). -/
def SelfGives (S : Sys V) (x y : Sym V k) (τ : Sym V k → Sym V k → QF V) (α : V k.ty) : Prop :=
  ∀ η, QThm S (imp (symBothIn x y (Arg.app k η) (Arg.app k α)) (imp (τ (Arg.app k η) (Arg.app k α))
    (τ (Arg.app k α) (Arg.app k α))))
section Gives
variable {x y : Sym V k} {τ : Sym V k → Sym V k → QF V} {α : V k.ty}
theorem SelfGives.ofAll (h : QThm S (imp (.neg (τ (Arg.app k α) (Arg.app k α)))
    (symAll fun z => symAll fun w => imp (symBothIn x y z w) (.neg (τ z w))))) : SelfGives S x y τ α := fun η =>
  qsyl (QThm.mp (qsyl h (qsyl
      (q10_1 (fun φ => symAll fun w => imp (symBothIn x y (Arg.app k φ) w) (.neg (τ (Arg.app k φ) w))) η)
      (q10_1 (fun θ => imp (symBothIn x y (Arg.app k η) (Arg.app k θ)) (.neg (τ (Arg.app k η) (Arg.app k θ)))) α)))
    (QL.t2_04 _ _ _)) (QL.t2_17 _ _)
theorem SelfGives.ofEx (h : QThm S (imp (symEx fun z => symEx fun w => QF.and (symBothIn x y z w) (τ z w))
    (τ (Arg.app k α) (Arg.app k α)))) : SelfGives S x y τ α := fun η =>
  QThm.mp (qsyl (qsyl (q10_24 (fun θ => QF.and (symBothIn x y (Arg.app k η) (Arg.app k θ))
      (τ (Arg.app k η) (Arg.app k θ))) α)
    (q10_24 (fun φ => symEx fun w => QF.and (symBothIn x y (Arg.app k φ) w) (τ (Arg.app k φ) w)) η)) h) (QL.t3_3 _ _ _)
/-- From an equivalence of (∃z, w) with a false D under P, if ∼τ(a, a) gives P. -/
theorem SelfGives.ofCond {P D : QF V} (p : QThm S (imp (.neg (τ (Arg.app k α) (Arg.app k α))) P)) (d : QThm S (.neg D))
    (h : QThm S (imp P (iff (symEx fun z => symEx fun w => QF.and (symBothIn x y z w) (τ z w)) D))) :
    SelfGives S x y τ α :=
  .ofEx (QThm.mp (qsyl (qsyl p (qsyl h (QL.t3_26 _ _))) (QThm.mp d (QThm.mp (QL.t2_16 _ _) (QL.t2_04 _ _ _))))
    (QL.t2_17 _ _))
end Gives
/-- `p ∨ q` implies p, if ∼q. -/
theorem qleftOf {p q r : QF V} (h : QThm S (imp p r)) (n : QThm S (.neg q)) : QThm S (imp (.or p q) r) :=
  QThm.mp (qandI h (QThm.mp n (QL.t2_21 _ _))) (QL.t3_44 _ _ _)
/-- The half of the extensionality of T that `SelfGives` gives for the mark at (x, x), x and y being φ and θ: B is
    z, x ∈ ι'x ∪ ι'y. -/
theorem qselfHalf [Reducibility S] {T : Sym V k → QF V} {φ θ η : V k.ty} {B : QF V}
    (b : QThm S (imp (Arg.app k η =ₖ Arg.app k φ) B))
    (g : QThm S (imp B (imp (symSelfMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k η) (Arg.app k φ))
      (symSelfMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k φ) (Arg.app k φ))))) :
    QThm S (imp (Arg.app k φ ≠ₖ Arg.app k θ) (imp (Arg.app k η =ₖ Arg.app k φ)
      (imp (T (Arg.app k η)) (T (Arg.app k φ))))) :=
  let H := QF.and (QF.and (Arg.app k φ ≠ₖ Arg.app k θ) (Arg.app k η =ₖ Arg.app k φ)) (T (Arg.app k η))
  have e : QThm S (imp H (Arg.app k η =ₖ Arg.app k φ)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have m : QThm S (imp H (symSelfMark T (Arg.app k φ) (Arg.app k θ) (Arg.app k η) (Arg.app k φ))) :=
    qcomp (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)) (qcomp (qcomp e (qput ((Arg.isKind k).refl φ))) (QL.t3_27 _ _))
  QThm.mp (QThm.mp (qsyl (qimpMpH m (qsyl e (qsyl b g))) (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))) (QL.t3_3 _ _ _))
    (QL.t3_3 _ _ _)
end Pairs

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)

/-- `CoupleGives` for the mark of `tagExpr` holds in no system for all x and y that predicative functions give. -/
theorem not_coupleGives_mark {S : Sys tagModel.den} [Reducibility S]
    (h : ∀ φ θ : tagModel.den (Ty.pred1 .ind), CoupleGives S (Arg.app cl φ) (Arg.app cl θ)
      (symMark (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ))) : False :=
  not_qthm_tagExpr_ext (S := S) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ => qsyl ((Arg.isKind cl).symm _ _)
    (qmarkHalf (k := .ind .ind) (T := tagExpr) () (fun φ θ η => qimpImpTransR
        (qimpImpTrans (qput (qsyl (qandMono (qandMono
        (qiffMpr (qtwoMembers ((Arg.isKind cl).red_p φ) ((Arg.isKind cl).red_p θ) _ _)) (QL.t2_08 _)) (QL.t2_08 _))
      (qcomp (QL.t3_26 _ _) (qcomp (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)) (qsyl (qsyl (QL.t3_27 _ _)
        (qcomp (qput ((Arg.isKind cl).refl θ)) (QL.t2_08 _))) (QL.t2_2 _ _)))))) ((h φ θ).1 η θ))
      (qsyl (qiffMp (qmarkXY (k := cl) tagExpr φ θ)) (QL.t3_27 _ _))) θ φ))
/-- The same with x and y exchanged in the mark, which has the factor x ≠ y. -/
theorem not_coupleGives_markSwapped {S : Sys tagModel.den} [Reducibility S]
    (h : ∀ φ θ : tagModel.den (Ty.pred1 .ind), CoupleGives S (Arg.app cl φ) (Arg.app cl θ)
      (symMarkNe (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ))) : False :=
  not_coupleGives_mark (S := S) fun φ θ => ((h θ φ).turn ((Arg.isKind cl).red_p θ) ((Arg.isKind cl).red_p φ)
    (qiffSymm (qmarkNeSame (k := cl) tagExpr φ θ))).ofNe

/-- Nor does `SelfGives` for the mark of `tagExpr` at (x, x), -/
theorem not_selfGives_x {S : Sys tagModel.den} [Reducibility S]
    (h : ∀ φ θ : tagModel.den (Ty.pred1 .ind), SelfGives S (Arg.app cl φ) (Arg.app cl θ)
      (symSelfMark (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ)) φ) : False :=
  not_qthm_tagExpr_ext (S := S) (qextOfHalf (k := cl) (ψ := tagExpr) fun α η => qsyl ((Arg.isKind cl).symm _ _)
    (qhalfOfNe (k := .ind .ind) (T := tagExpr) () η α fun θ => qselfHalf (k := cl) (qsyl
      (qcomp (qsyl (QL.t2_2 _ _) (qiffMpr (qmemCouple _ _ _)))
        (qput (QThm.mp (QThm.mp ((Arg.isKind cl).refl η) (QL.t2_2 _ _)) (qiffMpr (qmemCouple _ _ _)))))
      (qiffMpr (qtwoMembers ((Arg.isKind cl).red_p η) ((Arg.isKind cl).red_p θ) _ _))) (h η θ α)))
/-- or for the mark at (y, y). -/
theorem not_selfGives_y {S : Sys tagModel.den} [Reducibility S]
    (h : ∀ φ θ : tagModel.den (Ty.pred1 .ind), SelfGives S (Arg.app cl φ) (Arg.app cl θ)
      (symSelfMark (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ)) θ) : False :=
  not_qthm_tagExpr_ext (S := S) (qextOfHalf (k := cl) (ψ := tagExpr) fun α η => qsyl ((Arg.isKind cl).symm _ _)
    (qhalfOfNe (k := .ind .ind) (T := tagExpr) () η α fun θ => qselfHalf (k := cl) (qsyl
      (qcomp (qsyl (QThm.add _ _) (qiffMpr (qmemCouple _ _ _)))
        (qput (QThm.mp (QThm.mp ((Arg.isKind cl).refl η) (QThm.add _ _)) (qiffMpr (qmemCouple _ _ _)))))
      (qiffMpr (qtwoMembers ((Arg.isKind cl).red_p θ) ((Arg.isKind cl).red_p η) _ _))) (h θ η α)))

/-- ✱54·21 is not a theorem for every Lean function x of a class, in any system: it is ✱51·41. -/
theorem not_qthm_star54_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ x y z : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ x) fun γ =>
        symDesc (ιₖ ʻₖ z) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ) (y =ₖ z)) :=
  not_qthm_star51_41_without_given S

/-- ✱54·26 is not a theorem for every Lean function x of a class, in any system, although a predicative function gives
    y: if none gives x, then x ≠ y; -/
theorem not_qthm_star54_26_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ 𝐕ₖ) fun β => α ∪ₖ β ∈ₖ 𝟐ₖ) (x ≠ₖ 𝐕ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qthm_withRed (h taggedCls)) (qiotaGiven _ _) (qeqGivenL _ _))

/-- nor for every y, although one gives x. -/
theorem not_qthm_star54_26_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ 𝐕ₖ) fun α => symDesc (ιₖ ʻₖ y) fun β => α ∪ₖ β ∈ₖ 𝟐ₖ) (𝐕ₖ ≠ₖ y)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qiotaGiven _ _) (qeqGivenR _ _))

/-- ✱54·27 is not a theorem for every Lean function x of a class, in any system, although a predicative function gives
    y; -/
theorem not_qthm_star54_27_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ 𝐕ₖ) fun β => α ∪ₖ β ∈ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedFst (qthm_withRed (h taggedCls)))

/-- nor for every y, although one gives x. -/
theorem not_qthm_star54_27_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ 𝐕ₖ) fun α => symDesc (ιₖ ʻₖ y) fun β => α ∪ₖ β ∈ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSnd (qthm_withRed (h taggedCls)))

/-- ✱54·4 is not a theorem for every Lean function β of a class, in any system, although predicative functions give x
    and y: if none gives β, then β has no members; -/
theorem not_qthm_star54_4_without_given_beta (S : Sys tagModel.den) :
    ¬ ∀ β : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ (𝐕ₖ : Sym tagModel.den cl)) fun γ => symDesc (ιₖ ʻₖ 𝐕ₖ) fun δ => β ⊂ₖ γ ∪ₖ δ)
        (.or (.or (.or (β =ₖ Λₖ) (symDesc (ιₖ ʻₖ (𝐕ₖ : Sym tagModel.den cl)) fun γ => β =ₖ γ))
            (symDesc (ιₖ ʻₖ 𝐕ₖ) fun γ => β =ₖ γ))
          (symDesc (ιₖ ʻₖ (𝐕ₖ : Sym tagModel.den cl)) fun γ => symDesc (ιₖ ʻₖ 𝐕ₖ) fun δ => β =ₖ γ ∪ₖ δ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls)))
    (QThm.mp (qandI (QThm.mp (qandI (QThm.mp (qandI (qeqGivenL _ _) (qeqDescGiven _ _)) (QL.t3_44 _ _ _))
        (qeqDescGiven _ _))
      (QL.t3_44 _ _ _)) (qdescOut _ fun φ => qdescOut _ fun θ => qeqGivenL taggedCls
          (Arg.app (.cls cl) φ ∪ₖ Arg.app (.cls cl) θ)))
        (QL.t3_44 _ _ _))
    (qsyl (qnoMembers taggedCls _) (qiffMpr (qiotaUnion qgivenUniv qgivenUniv (qextSubR taggedCls)))))

/-- nor for every x, although one gives β and y: at β = Λ its second member is true; -/
theorem not_qthm_star54_4_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ 𝐕ₖ) fun δ => (Λₖ : Sym tagModel.den (.cls (.cls cl))) ⊂ₖ
          γ ∪ₖ δ)
        (.or (.or (.or ((Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ Λₖ)
            (symDesc (ιₖ ʻₖ x) fun γ => (Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ γ))
            (symDesc (ιₖ ʻₖ 𝐕ₖ) fun γ => (Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ γ))
          (symDesc (ιₖ ʻₖ x) fun γ => symDesc (ιₖ ʻₖ 𝐕ₖ) fun δ => (Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ γ ∪ₖ
              δ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedFst (QThm.mp (QThm.mp (QThm.mp
      (QThm.mp ((Arg.isKind (.cls (.cls cl))).reflX qgivenNull) (QL.t2_2 _ _)) (QL.t2_2 _ _)) (QL.t2_2 _ _))
    (qiffMpr (qthm_withRed (h taggedCls)))))

/-- nor for every y, although one gives β and x. -/
theorem not_qthm_star54_4_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ 𝐕ₖ) fun γ => symDesc (ιₖ ʻₖ y) fun δ => (Λₖ : Sym tagModel.den (.cls (.cls cl))) ⊂ₖ
          γ ∪ₖ δ)
        (.or (.or (.or ((Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ Λₖ)
            (symDesc (ιₖ ʻₖ 𝐕ₖ) fun γ => (Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ γ))
            (symDesc (ιₖ ʻₖ y) fun γ => (Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ γ))
          (symDesc (ιₖ ʻₖ 𝐕ₖ) fun γ => symDesc (ιₖ ʻₖ y) fun δ => (Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ γ ∪ₖ
              δ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedSnd (QThm.mp (QThm.mp (QThm.mp
      (QThm.mp ((Arg.isKind (.cls (.cls cl))).reflX qgivenNull) (QL.t2_2 _ _)) (QL.t2_2 _ _)) (QL.t2_2 _ _))
    (qiffMpr (qthm_withRed (h taggedCls)))))

/-- ✱54·41 is not a theorem for every Lean function β of a class, in any system: at α = ι'Λ ∪ ι'V, if no predicative
    function gives β. -/
theorem not_qthm_star54_41_without_given (S : Sys tagModel.den) :
    ¬ ∀ α β : Sym tagModel.den (.cls cl),
      QThm S (imp (α ∈ₖ 𝟐ₖ) (imp (β ⊂ₖ α) (.or (.or (β =ₖ Λₖ) (β ∈ₖ 𝟏ₖ)) (β ∈ₖ 𝟐ₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (QThm.mp (QThm.mp (qsym24_1 (k := .ind .ind) ())
      (QThm.mp qgivenNull (qsyl (qcoupleTwoUnder (QL.t2_08 _) (qput qgivenUniv)) (QL.t3_27 _ _))))
      (qthm_withRed (h (symUnit Λₖ ∪ₖ symUnit 𝐕ₖ) taggedCls)))
    (QThm.mp (qandI (QThm.mp (qandI (qeqGivenL _ _) (qmemGiven _ _)) (QL.t3_44 _ _ _)) (qmemGiven _ _))
        (QL.t3_44 _ _ _))
    (qnoMembers taggedCls _))

/-- The same for ✱54·411. -/
theorem not_qthm_star54_411_without_given (S : Sys tagModel.den) :
    ¬ ∀ α β : Sym tagModel.den (.cls cl),
      QThm S (imp (α ∈ₖ 𝟐ₖ) (imp (β ⊂ₖ α) (symDesc 𝟎ₖ fun ζ => β ∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (QThm.mp (QThm.mp (qsym24_1 (k := .ind .ind) ())
      (QThm.mp qgivenNull (qsyl (qcoupleTwoUnder (QL.t2_08 _) (qput qgivenUniv)) (QL.t3_27 _ _))))
      (qthm_withRed (h (symUnit Λₖ ∪ₖ symUnit 𝐕ₖ) taggedCls)))
    (qdescOut _ fun _ => qmemGiven _ _) (qnoMembers taggedCls _))

/-- ✱54·44 is not a theorem for every Lean function x of a class, in any system, although ψ is extensional in both
    arguments and a predicative function gives y; -/
theorem not_qthm_star54_44_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symAll fun z => symAll fun w => imp (symBothIn x 𝐕ₖ z w) (ψ z w))
        (QF.and (QF.and (QF.and (ψ x x) (ψ x 𝐕ₖ)) (ψ 𝐕ₖ x)) (ψ 𝐕ₖ 𝐕ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenX (x := taggedCls) (y := 𝐕ₖ)
      (qgives44 (qoneGivenSelf _) (qoneGivenSelf _) (qoneGivenComm _ _)
    (qthm_withRed (h (fun z w => .neg (symOneGiven z w)) (fun w z z' => qsyl (qoneGivenExt.1 w z z')
        (qiffMp (QL.t4_11 _ _)))
      (fun z w w' => qsyl (qoneGivenExt.2 z w w') (qiffMp (QL.t4_11 _ _))) taggedCls))) qgivenUniv)

/-- nor for every y, although one gives x; -/
theorem not_qthm_star54_44_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symAll fun z => symAll fun w => imp (symBothIn 𝐕ₖ y z w) (ψ z w))
        (QF.and (QF.and (QF.and (ψ 𝐕ₖ 𝐕ₖ) (ψ 𝐕ₖ y)) (ψ y 𝐕ₖ)) (ψ y y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenY (x := 𝐕ₖ) (y := taggedCls)
      (qgives44 (qoneGivenSelf _) (qoneGivenSelf _) (qoneGivenComm _ _)
    (qthm_withRed (h (fun z w => .neg (symOneGiven z w)) (fun w z z' => qsyl (qoneGivenExt.1 w z z')
        (qiffMp (QL.t4_11 _ _)))
      (fun z w w' => qsyl (qoneGivenExt.2 z w w') (qiffMp (QL.t4_11 _ _))) taggedCls))) qgivenUniv)

/-- nor for every ψ, although predicative functions give x and y, and ψ has equivalent values at identical pairs at
    (x, y), (y, x) and (y, y); -/
theorem not_qthm_star54_44_without_pair_xx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (iff (symAll fun z => symAll fun w => imp
          (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
        (QF.and (QF.and (QF.and (ψ (Arg.app cl φ) (Arg.app cl φ)) (ψ (Arg.app cl φ) (Arg.app cl θ)))
            (ψ (Arg.app cl θ) (Arg.app cl φ))) (ψ (Arg.app cl θ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_selfGives_x (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    have pxy := qselfMarkXY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    have pyx := qselfMarkYX (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    have pyy := qselfMarkYY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    .ofAll (qsyl (qcomp (qcomp (qcomp (QL.t2_08 _) (qput pxy.2)) (qput pyx.2)) (qput pyy.2))
      (qiffMpr (qthm_withRed (h (fun z w => .neg (symSelfMark (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) z w))
        φ θ pxy.1.neg pyx.1.neg pyy.1.neg))))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (y, x) and (y, y); -/
theorem not_qthm_star54_44_without_pair_xy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (iff (symAll fun z => symAll fun w => imp
          (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
        (QF.and (QF.and (QF.and (ψ (Arg.app cl φ) (Arg.app cl φ)) (ψ (Arg.app cl φ) (Arg.app cl θ)))
            (ψ (Arg.app cl θ) (Arg.app cl φ))) (ψ (Arg.app cl θ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_mark (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    CoupleGives.ofNe (qgives44 (qmarkNeSelf (k := cl) tagExpr _ _ φ)
      (qmarkNeSelf (k := cl) tagExpr _ _ θ) (qmarkNeSame (k := cl) tagExpr φ θ)
    (qthm_withRed (h (fun z w => .neg (symMarkNe (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) z w))
      φ θ
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) φ).neg
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) _).neg
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) θ).neg)))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (x, y) and (y, y); -/
theorem not_qthm_star54_44_without_pair_yx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (iff (symAll fun z => symAll fun w => imp
          (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
        (QF.and (QF.and (QF.and (ψ (Arg.app cl φ) (Arg.app cl φ)) (ψ (Arg.app cl φ) (Arg.app cl θ)))
            (ψ (Arg.app cl θ) (Arg.app cl φ))) (ψ (Arg.app cl θ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_markSwapped (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qgives44 (qmarkNeSelf (k := cl) tagExpr _ _ φ)
      (qmarkNeSelf (k := cl) tagExpr _ _ θ) (qiffSymm (qmarkNeSame (k := cl) tagExpr θ φ))
    (qthm_withRed (h (fun z w => .neg (symMarkNe (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) z w))
      φ θ
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) φ).neg
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) _).neg
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) θ).neg))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (x, y) and (y, x). -/
theorem not_qthm_star54_44_without_pair_yy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
      QThm S (iff (symAll fun z => symAll fun w => imp
          (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
        (QF.and (QF.and (QF.and (ψ (Arg.app cl φ) (Arg.app cl φ)) (ψ (Arg.app cl φ) (Arg.app cl θ)))
            (ψ (Arg.app cl θ) (Arg.app cl φ))) (ψ (Arg.app cl θ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_selfGives_y (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    have pxx := qselfMarkYY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    have pxy := qselfMarkYX (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    have pyx := qselfMarkXY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    .ofAll (qsyl (qcomp (qcomp (qput (qandI pxx.2 pxy.2)) (qput pyx.2)) (QL.t2_08 _))
      (qiffMpr (qthm_withRed (h (fun z w => .neg (symSelfMark (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) z w))
        φ θ pxx.1.neg pxy.1.neg pyx.1.neg))))

/-- ✱54·441 is not a theorem for every Lean function x of a class, in any system, although ψ is extensional in both
    arguments and a predicative function gives y; -/
theorem not_qthm_star54_441_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn x 𝐕ₖ z w) (z ≠ₖ w)) (ψ z w))
        (.or (x =ₖ 𝐕ₖ) (QF.and (ψ x 𝐕ₖ) (ψ 𝐕ₖ x)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenX (x := taggedCls) (y := 𝐕ₖ) (qgives441 (qoneGivenComm _ _)
    (qthm_withRed (h (fun z w => .neg (symOneGiven z w)) (fun w z z' => qsyl (qoneGivenExt.1 w z z')
        (qiffMp (QL.t4_11 _ _)))
      (fun z w w' => qsyl (qoneGivenExt.2 z w w') (qiffMp (QL.t4_11 _ _))) taggedCls))) qgivenUniv)

/-- nor for every y, although one gives x; -/
theorem not_qthm_star54_441_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn 𝐕ₖ y z w) (z ≠ₖ w)) (ψ z w))
        (.or (𝐕ₖ =ₖ y) (QF.and (ψ 𝐕ₖ y) (ψ y 𝐕ₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenY (x := 𝐕ₖ) (y := taggedCls) (qgives441 (qoneGivenComm _ _)
    (qthm_withRed (h (fun z w => .neg (symOneGiven z w)) (fun w z z' => qsyl (qoneGivenExt.1 w z z')
        (qiffMp (QL.t4_11 _ _)))
      (fun z w w' => qsyl (qoneGivenExt.2 z w w') (qiffMp (QL.t4_11 _ _))) taggedCls))) qgivenUniv)

/-- nor for every ψ, although predicative functions give x and y, and ψ has equivalent values at identical pairs at
    (y, x); -/
theorem not_qthm_star54_441_without_pair_xy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
      QThm S (iff (symAll fun z => symAll fun w => imp
          (QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (z ≠ₖ w)) (ψ z w))
        (.or ((Arg.app cl φ) =ₖ (Arg.app cl θ)) (QF.and (ψ (Arg.app cl φ) (Arg.app cl θ))
            (ψ (Arg.app cl θ) (Arg.app cl φ))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_mark (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    CoupleGives.ofNe (qgives441 (qmarkNeSame (k := cl) tagExpr φ θ)
    (qthm_withRed (h (fun z w => .neg (symMarkNe (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) z w))
      φ θ
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) _).neg)))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, y). -/
theorem not_qthm_star54_441_without_pair_yx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
      QThm S (iff (symAll fun z => symAll fun w => imp
          (QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (z ≠ₖ w)) (ψ z w))
        (.or ((Arg.app cl φ) =ₖ (Arg.app cl θ)) (QF.and (ψ (Arg.app cl φ) (Arg.app cl θ))
            (ψ (Arg.app cl θ) (Arg.app cl φ))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_markSwapped (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qgives441 (qiffSymm (qmarkNeSame (k := cl) tagExpr θ φ))
    (qthm_withRed (h (fun z w => .neg (symMarkNe (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) z w))
      φ θ
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) _).neg))

/-- ✱54·442 is not a theorem for every Lean function x of a class, in any system, although ψ is extensional in both
    arguments and a predicative function gives y; -/
theorem not_qthm_star54_442_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ x : Sym tagModel.den (.cls cl),
      QThm S (imp (x ≠ₖ 𝐕ₖ) (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn x 𝐕ₖ z w) (z ≠ₖ w)) (ψ z w))
        (QF.and (ψ x 𝐕ₖ) (ψ 𝐕ₖ x)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenX (x := taggedCls) (y := 𝐕ₖ) (qgives442 (qoneGivenComm _ _)
    (qthm_withRed (h (fun z w => .neg (symOneGiven z w)) (fun w z z' => qsyl (qoneGivenExt.1 w z z')
        (qiffMp (QL.t4_11 _ _)))
      (fun z w w' => qsyl (qoneGivenExt.2 z w w') (qiffMp (QL.t4_11 _ _))) taggedCls))) qgivenUniv)

/-- nor for every y, although one gives x; -/
theorem not_qthm_star54_442_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ y : Sym tagModel.den (.cls cl),
      QThm S (imp (𝐕ₖ ≠ₖ y) (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn 𝐕ₖ y z w) (z ≠ₖ w)) (ψ z w))
        (QF.and (ψ 𝐕ₖ y) (ψ y 𝐕ₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenY (x := 𝐕ₖ) (y := taggedCls) (qgives442 (qoneGivenComm _ _)
    (qthm_withRed (h (fun z w => .neg (symOneGiven z w)) (fun w z z' => qsyl (qoneGivenExt.1 w z z')
        (qiffMp (QL.t4_11 _ _)))
      (fun z w w' => qsyl (qoneGivenExt.2 z w w') (qiffMp (QL.t4_11 _ _))) taggedCls))) qgivenUniv)

/-- nor for every ψ, although predicative functions give x and y, and ψ has equivalent values at identical pairs at
    (y, x); -/
theorem not_qthm_star54_442_without_pair_xy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
      QThm S (imp ((Arg.app cl φ) ≠ₖ (Arg.app cl θ))
          (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (z ≠ₖ w))
          (ψ z w))
        (QF.and (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_mark (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    CoupleGives.ofNe (qgives442 (qmarkNeSame (k := cl) tagExpr φ θ)
    (qthm_withRed (h (fun z w => .neg (symMarkNe (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) z w))
      φ θ
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) _).neg)))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, y). -/
theorem not_qthm_star54_442_without_pair_yx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
      QThm S (imp ((Arg.app cl φ) ≠ₖ (Arg.app cl θ))
          (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (z ≠ₖ w))
          (ψ z w))
        (QF.and (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_markSwapped (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qgives442 (qiffSymm (qmarkNeSame (k := cl) tagExpr θ φ))
    (qthm_withRed (h (fun z w => .neg (symMarkNe (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) z w))
      φ θ
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) _).neg))

/-- ✱54·443 is not a theorem for every Lean function x of a class, in any system, although ψ is extensional in both
    arguments and a predicative function gives y; -/
theorem not_qthm_star54_443_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ x : Sym tagModel.den (.cls cl),
      QThm S (imp (QF.and (x ≠ₖ 𝐕ₖ) (iff (ψ x 𝐕ₖ) (ψ 𝐕ₖ x)))
        (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn x 𝐕ₖ z w) (z ≠ₖ w)) (ψ z w)) (ψ x 𝐕ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenX (x := taggedCls) (y := 𝐕ₖ) (qgives443 (qoneGivenComm _ _)
    (qthm_withRed (h (fun z w => .neg (symOneGiven z w)) (fun w z z' => qsyl (qoneGivenExt.1 w z z')
        (qiffMp (QL.t4_11 _ _)))
      (fun z w w' => qsyl (qoneGivenExt.2 z w w') (qiffMp (QL.t4_11 _ _))) taggedCls))) qgivenUniv)

/-- nor for every y, although one gives x; -/
theorem not_qthm_star54_443_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ y : Sym tagModel.den (.cls cl),
      QThm S (imp (QF.and (𝐕ₖ ≠ₖ y) (iff (ψ 𝐕ₖ y) (ψ y 𝐕ₖ)))
        (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn 𝐕ₖ y z w) (z ≠ₖ w)) (ψ z w)) (ψ 𝐕ₖ y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenY (x := 𝐕ₖ) (y := taggedCls) (qgives443 (qoneGivenComm _ _)
    (qthm_withRed (h (fun z w => .neg (symOneGiven z w)) (fun w z z' => qsyl (qoneGivenExt.1 w z z')
        (qiffMp (QL.t4_11 _ _)))
      (fun z w w' => qsyl (qoneGivenExt.2 z w w') (qiffMp (QL.t4_11 _ _))) taggedCls))) qgivenUniv)

/-- nor for every ψ, although predicative functions give x and y, and ψ has equivalent values at identical pairs at
    (y, x); -/
theorem not_qthm_star54_443_without_pair_xy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
      QThm S (imp (QF.and ((Arg.app cl φ) ≠ₖ (Arg.app cl θ))
          (iff (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))
        (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (z ≠ₖ w))
            (ψ z w)) (ψ (Arg.app cl φ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_mark (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    CoupleGives.ofNe (qgives443 (qmarkNeSame (k := cl) tagExpr φ θ)
    (qthm_withRed (h (fun z w => .neg (symMarkNe (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) z w))
      φ θ
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) _).neg)))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, y). -/
theorem not_qthm_star54_443_without_pair_yx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
      QThm S (imp (QF.and ((Arg.app cl φ) ≠ₖ (Arg.app cl θ))
          (iff (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))
        (iff (symAll fun z => symAll fun w => imp (QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (z ≠ₖ w))
            (ψ z w)) (ψ (Arg.app cl φ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_markSwapped (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qgives443 (qiffSymm (qmarkNeSame (k := cl) tagExpr θ φ))
    (qthm_withRed (h (fun z w => .neg (symMarkNe (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) z w))
      φ θ
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) _).neg))

/-- ✱54·45 is not a theorem for every Lean function x of a class, in any system, although ψ is extensional in both
    arguments and a predicative function gives y; -/
theorem not_qthm_star54_45_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symEx fun z => symEx fun w => QF.and (symBothIn x 𝐕ₖ z w) (ψ z w))
        (.or (.or (.or (ψ x x) (ψ x 𝐕ₖ)) (ψ 𝐕ₖ x)) (ψ 𝐕ₖ 𝐕ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenX (x := taggedCls) (y := 𝐕ₖ)
      (qgives45 (qoneGivenSelf _) (qoneGivenSelf _) (qoneGivenComm _ _)
    (qthm_withRed (h symOneGiven qoneGivenExt.1
      qoneGivenExt.2 taggedCls))) qgivenUniv)

/-- nor for every y, although one gives x; -/
theorem not_qthm_star54_45_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symEx fun z => symEx fun w => QF.and (symBothIn 𝐕ₖ y z w) (ψ z w))
        (.or (.or (.or (ψ 𝐕ₖ 𝐕ₖ) (ψ 𝐕ₖ y)) (ψ y 𝐕ₖ)) (ψ y y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenY (x := 𝐕ₖ) (y := taggedCls)
      (qgives45 (qoneGivenSelf _) (qoneGivenSelf _) (qoneGivenComm _ _)
    (qthm_withRed (h symOneGiven qoneGivenExt.1
      qoneGivenExt.2 taggedCls))) qgivenUniv)

/-- nor for every ψ, although predicative functions give x and y, and ψ has equivalent values at identical pairs at
    (x, y), (y, x) and (y, y); -/
theorem not_qthm_star54_45_without_pair_xx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (iff (symEx fun z => symEx fun w => QF.and
          (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
        (.or (.or (.or (ψ (Arg.app cl φ) (Arg.app cl φ)) (ψ (Arg.app cl φ) (Arg.app cl θ)))
            (ψ (Arg.app cl θ) (Arg.app cl φ))) (ψ (Arg.app cl θ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_selfGives_x (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    have pxy := qselfMarkXY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    have pyx := qselfMarkYX (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    have pyy := qselfMarkYY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    .ofEx (qsyl (qiffMp (qthm_withRed (h (symSelfMark (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ))
        φ θ pxy.1 pyx.1 pyy.1)))
      (qleftOf (qleftOf (qleftOf (QL.t2_08 _) pxy.2) pyx.2) pyy.2))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (y, x) and (y, y); -/
theorem not_qthm_star54_45_without_pair_xy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (iff (symEx fun z => symEx fun w => QF.and
          (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
        (.or (.or (.or (ψ (Arg.app cl φ) (Arg.app cl φ)) (ψ (Arg.app cl φ) (Arg.app cl θ)))
            (ψ (Arg.app cl θ) (Arg.app cl φ))) (ψ (Arg.app cl θ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_mark (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    CoupleGives.ofNe (qgives45 (qmarkNeSelf (k := cl) tagExpr _ _ φ)
      (qmarkNeSelf (k := cl) tagExpr _ _ θ) (qmarkNeSame (k := cl) tagExpr φ θ)
    (qthm_withRed (h (fun z w => symMarkNe (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) z w)
      φ θ
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) φ)
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) _)
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) θ))))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (x, y) and (y, y); -/
theorem not_qthm_star54_45_without_pair_yx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (iff (symEx fun z => symEx fun w => QF.and
          (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
        (.or (.or (.or (ψ (Arg.app cl φ) (Arg.app cl φ)) (ψ (Arg.app cl φ) (Arg.app cl θ)))
            (ψ (Arg.app cl θ) (Arg.app cl φ))) (ψ (Arg.app cl θ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_markSwapped (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qgives45 (qmarkNeSelf (k := cl) tagExpr _ _ φ)
      (qmarkNeSelf (k := cl) tagExpr _ _ θ) (qiffSymm (qmarkNeSame (k := cl) tagExpr θ φ))
    (qthm_withRed (h (fun z w => symMarkNe (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) z w)
      φ θ
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) φ)
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) _)
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) θ)))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (x, y) and (y, x). -/
theorem not_qthm_star54_45_without_pair_yy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
      QThm S (iff (symEx fun z => symEx fun w => QF.and
          (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
        (.or (.or (.or (ψ (Arg.app cl φ) (Arg.app cl φ)) (ψ (Arg.app cl φ) (Arg.app cl θ)))
            (ψ (Arg.app cl θ) (Arg.app cl φ))) (ψ (Arg.app cl θ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_selfGives_y (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    have pxx := qselfMarkYY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    have pxy := qselfMarkYX (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    have pyx := qselfMarkXY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    .ofEx (qsyl (qiffMp (qthm_withRed (h (symSelfMark (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ))
        φ θ pxx.1 pxy.1 pyx.1)))
      (QThm.mp (qandI (qleftOf (qleftOf (QThm.mp pxx.2 (QL.t2_21 _ _)) pxy.2) pyx.2) (QL.t2_08 _)) (QL.t3_44 _ _ _)))

/-- ✱54·451 is not a theorem for every Lean function x of a class, in any system, although ψ is extensional in both
    arguments and a predicative function gives y; -/
theorem not_qthm_star54_451_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ x : Sym tagModel.den (.cls cl),
      QThm S (imp (QF.and (.neg (ψ x x)) (.neg (ψ 𝐕ₖ 𝐕ₖ)))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn x 𝐕ₖ z w) (ψ z w)) (.or (ψ x 𝐕ₖ) (ψ 𝐕ₖ x)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenX (x := taggedCls) (y := 𝐕ₖ)
      (qgives451 (qoneGivenSelf _) (qoneGivenSelf _) (qoneGivenComm _ _)
    (qthm_withRed (h symOneGiven qoneGivenExt.1
      qoneGivenExt.2 taggedCls))) qgivenUniv)

/-- nor for every y, although one gives x; -/
theorem not_qthm_star54_451_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ y : Sym tagModel.den (.cls cl),
      QThm S (imp (QF.and (.neg (ψ 𝐕ₖ 𝐕ₖ)) (.neg (ψ y y)))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn 𝐕ₖ y z w) (ψ z w)) (.or (ψ 𝐕ₖ y) (ψ y 𝐕ₖ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenY (x := 𝐕ₖ) (y := taggedCls)
      (qgives451 (qoneGivenSelf _) (qoneGivenSelf _) (qoneGivenComm _ _)
    (qthm_withRed (h symOneGiven qoneGivenExt.1
      qoneGivenExt.2 taggedCls))) qgivenUniv)

/-- nor for every ψ, although predicative functions give x and y, and ψ has equivalent values at identical pairs at
    (x, y), (y, x) and (y, y); -/
theorem not_qthm_star54_451_without_pair_xx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (imp (QF.and (.neg (ψ (Arg.app cl φ) (Arg.app cl φ)))
          (.neg (ψ (Arg.app cl θ) (Arg.app cl θ))))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
            (.or (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_selfGives_x (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    have pxy := qselfMarkXY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    have pyx := qselfMarkYX (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    have pyy := qselfMarkYY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    .ofCond (qcomp (QL.t2_08 _) (qput pyy.2)) (QThm.mp (qandI pxy.2 pyx.2) (qiffMp (QL.t4_56 _ _)))
      (qthm_withRed (h (symSelfMark (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ))
        φ θ pxy.1 pyx.1 pyy.1))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (y, x) and (y, y); -/
theorem not_qthm_star54_451_without_pair_xy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (imp (QF.and (.neg (ψ (Arg.app cl φ) (Arg.app cl φ)))
          (.neg (ψ (Arg.app cl θ) (Arg.app cl θ))))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
            (.or (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_mark (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    CoupleGives.ofNe (qgives451 (qmarkNeSelf (k := cl) tagExpr _ _ φ)
      (qmarkNeSelf (k := cl) tagExpr _ _ θ) (qmarkNeSame (k := cl) tagExpr φ θ)
    (qthm_withRed (h (fun z w => symMarkNe (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) z w)
      φ θ
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) φ)
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) _)
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) θ))))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (x, y) and (y, y); -/
theorem not_qthm_star54_451_without_pair_yx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (imp (QF.and (.neg (ψ (Arg.app cl φ) (Arg.app cl φ)))
          (.neg (ψ (Arg.app cl θ) (Arg.app cl θ))))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
            (.or (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_markSwapped (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qgives451 (qmarkNeSelf (k := cl) tagExpr _ _ φ)
      (qmarkNeSelf (k := cl) tagExpr _ _ θ) (qiffSymm (qmarkNeSame (k := cl) tagExpr θ φ))
    (qthm_withRed (h (fun z w => symMarkNe (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) z w)
      φ θ
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) φ)
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) _)
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) θ)))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (x, y) and (y, x). -/
theorem not_qthm_star54_451_without_pair_yy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
      QThm S (imp (QF.and (.neg (ψ (Arg.app cl φ) (Arg.app cl φ)))
          (.neg (ψ (Arg.app cl θ) (Arg.app cl θ))))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
            (.or (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_selfGives_y (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    have pxx := qselfMarkYY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    have pxy := qselfMarkYX (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    have pyx := qselfMarkXY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    .ofCond (qcomp (qput pxx.2) (QL.t2_08 _)) (QThm.mp (qandI pxy.2 pyx.2) (qiffMp (QL.t4_56 _ _)))
      (qthm_withRed (h (symSelfMark (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ))
        φ θ pxx.1 pxy.1 pyx.1))

/-- ✱54·452 is not a theorem for every Lean function x of a class, in any system, although ψ is extensional in both
    arguments and a predicative function gives y; -/
theorem not_qthm_star54_452_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ x : Sym tagModel.den (.cls cl),
      QThm S (imp (QF.and (QF.and (.neg (ψ x x)) (.neg (ψ 𝐕ₖ 𝐕ₖ))) (iff (ψ x 𝐕ₖ) (ψ 𝐕ₖ x)))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn x 𝐕ₖ z w) (ψ z w)) (ψ x 𝐕ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenX (x := taggedCls) (y := 𝐕ₖ)
      (qgives452 (qoneGivenSelf _) (qoneGivenSelf _) (qoneGivenComm _ _)
    (qthm_withRed (h symOneGiven qoneGivenExt.1
      qoneGivenExt.2 taggedCls))) qgivenUniv)

/-- nor for every y, although one gives x; -/
theorem not_qthm_star54_452_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ ψ : Sym tagModel.den (.cls cl) → Sym tagModel.den (.cls cl) → QF tagModel.den,
      (∀ w, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) fun z => ψ z w) →
          (∀ z, Kind.Ext (⟨S.compr, true, S.style⟩ : Sys tagModel.den) (Arg.el (.cls cl)) (ψ z)) →
      ∀ y : Sym tagModel.den (.cls cl),
      QThm S (imp (QF.and (QF.and (.neg (ψ 𝐕ₖ 𝐕ₖ)) (.neg (ψ y y))) (iff (ψ 𝐕ₖ y) (ψ y 𝐕ₖ)))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn 𝐕ₖ y z w) (ψ z w)) (ψ 𝐕ₖ y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (CoupleGives.givenY (x := 𝐕ₖ) (y := taggedCls)
      (qgives452 (qoneGivenSelf _) (qoneGivenSelf _) (qoneGivenComm _ _)
    (qthm_withRed (h symOneGiven qoneGivenExt.1
      qoneGivenExt.2 taggedCls))) qgivenUniv)

/-- nor for every ψ, although predicative functions give x and y, and ψ has equivalent values at identical pairs at
    (x, y), (y, x) and (y, y); -/
theorem not_qthm_star54_452_without_pair_xx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (imp (QF.and
          (QF.and (.neg (ψ (Arg.app cl φ) (Arg.app cl φ))) (.neg (ψ (Arg.app cl θ) (Arg.app cl θ))))
          (iff (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
            (ψ (Arg.app cl φ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_selfGives_x (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    have pxy := qselfMarkXY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    have pyx := qselfMarkYX (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    have pyy := qselfMarkYY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr φ θ
    .ofCond (qcomp (qcomp (QL.t2_08 _) (qput pyy.2)) (qput (QThm.mp (qandI pxy.2 pyx.2) (QL.t5_21 _ _)))) pxy.2
      (qthm_withRed (h (symSelfMark (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ))
        φ θ pxy.1 pyx.1 pyy.1))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (y, x) and (y, y); -/
theorem not_qthm_star54_452_without_pair_xy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (imp (QF.and
          (QF.and (.neg (ψ (Arg.app cl φ) (Arg.app cl φ))) (.neg (ψ (Arg.app cl θ) (Arg.app cl θ))))
          (iff (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
            (ψ (Arg.app cl φ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_mark (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    CoupleGives.ofNe (qgives452 (qmarkNeSelf (k := cl) tagExpr _ _ φ)
      (qmarkNeSelf (k := cl) tagExpr _ _ θ) (qmarkNeSame (k := cl) tagExpr φ θ)
    (qthm_withRed (h (fun z w => symMarkNe (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) z w)
      φ θ
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) φ)
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) _)
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl φ) (Arg.app cl θ) θ))))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (x, y) and (y, y); -/
theorem not_qthm_star54_452_without_pair_yx (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl θ) →
      QThm S (imp (QF.and
          (QF.and (.neg (ψ (Arg.app cl φ) (Arg.app cl φ))) (.neg (ψ (Arg.app cl θ) (Arg.app cl θ))))
          (iff (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
            (ψ (Arg.app cl φ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_coupleGives_markSwapped (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    qgives452 (qmarkNeSelf (k := cl) tagExpr _ _ φ)
      (qmarkNeSelf (k := cl) tagExpr _ _ θ) (qiffSymm (qmarkNeSame (k := cl) tagExpr θ φ))
    (qthm_withRed (h (fun z w => symMarkNe (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) z w)
      φ θ
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) φ)
      (qmarkNeAtFirst (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) _)
      (qmarkNeAtSelf (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ) θ)))

/-- nor for every ψ, although they do, and ψ has equivalent values at identical pairs at (x, x), (x, y) and (y, x). -/
theorem not_qthm_star54_452_without_pair_yy (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → Sym tagModel.den cl → QF tagModel.den) (φ θ : tagModel.den (Ty.pred1 .ind)),
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl φ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl φ) (Arg.app cl θ) →
        PairExt (⟨S.compr, true, S.style⟩ : Sys tagModel.den) ψ (Arg.app cl θ) (Arg.app cl φ) →
      QThm S (imp (QF.and
          (QF.and (.neg (ψ (Arg.app cl φ) (Arg.app cl φ))) (.neg (ψ (Arg.app cl θ) (Arg.app cl θ))))
          (iff (ψ (Arg.app cl φ) (Arg.app cl θ)) (ψ (Arg.app cl θ) (Arg.app cl φ))))
        (iff (symEx fun z => symEx fun w => QF.and (symBothIn (Arg.app cl φ) (Arg.app cl θ) z w) (ψ z w))
            (ψ (Arg.app cl φ) (Arg.app cl θ)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_selfGives_y (S := ⟨S.compr, true, S.style⟩) fun φ θ =>
    have pxx := qselfMarkYY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    have pxy := qselfMarkYX (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    have pyx := qselfMarkXY (S := (⟨S.compr, true, S.style⟩ : Sys tagModel.den)) (k := cl) tagExpr θ φ
    .ofCond (qcomp (qcomp (qput pxx.2) (QL.t2_08 _)) (qput (QThm.mp (qandI pxy.2 pyx.2) (QL.t5_21 _ _)))) pxy.2
      (qthm_withRed (h (symSelfMark (k := cl) tagExpr (Arg.app cl θ) (Arg.app cl φ))
        φ θ pxx.1 pxy.1 pyx.1))

/-- ✱54·46 is not a theorem for every Lean function x of a class, in any system, although a predicative function gives
    y; -/
theorem not_qthm_star54_46_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symEx fun z => symEx fun w => QF.and (symBothIn x 𝐕ₖ z w) (z ≠ₖ w)) (x ≠ₖ 𝐕ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qthm_withRed (h taggedCls))
      (QThm.mp (q10_11 fun _ => QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qiotaGiven _ _))) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _)))
    (qeqGivenL _ _))

/-- nor for every y, although one gives x. -/
theorem not_qthm_star54_46_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symEx fun z => symEx fun w => QF.and (symBothIn 𝐕ₖ y z w) (z ≠ₖ w)) (𝐕ₖ ≠ₖ y)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qthm_withRed (h taggedCls))
      (QThm.mp (q10_11 fun _ => QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qdescOut _ fun _ => qiotaGiven _ _))) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _)))
    (qeqGivenR _ _))

/-- ✱54·56 is not a theorem for every Lean function α of a class, in any system: if no predicative function gives α,
    then α ∼∈ 0 ∪ 1 ∪ 2, and α has no members. -/
theorem not_qthm_star54_56_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc 𝟎ₖ fun ζ => α ∼∈ₖ ζ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ) (symEx fun x => symEx fun y => symEx fun z =>
        QF.and (QF.and (QF.and (QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (z ∈ₖ α)) (x ≠ₖ y)) (x ≠ₖ z)) (y ≠ₖ z))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls)))
    (QThm.mp (q10_11 fun _ => QThm.mp (q10_11 fun _ => QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qsyl (QL.t3_26 _ _) (qsyl (QL.t3_27 _ _) (qmemGivenR _ taggedCls))))) (qiffMp (q10_23 _ _)))
          (qiffMp (q10_23 _ _)))
        (qiffMp (q10_23 _ _)))
    (qsyl (QThm.mp (qmemGiven taggedCls (symUnit Λₖ ∪ₖ 𝟏ₖ ∪ₖ 𝟐ₖ)) (QL.t2_16 _ _)) (qiffMpr (qzeroIs.at
      fun ζ ζ' => qsyl (KMap.ext (qmapUnionL 𝟏ₖ) ((qmapUnionL 𝟐ₖ).ext (qextMemCls taggedCls)) ζ ζ')
          (qiffMp (QL.t4_11 _ _))))))

end CounterModels
end PM

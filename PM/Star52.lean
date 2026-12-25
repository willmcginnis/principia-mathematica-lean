import PM.Star51
/-!
  ✱52: the cardinal number 1 (1910 print, pp. 363–367; summary p. 363, numbered items pp. 364–367). The print has 36
  numbered items: the definition ✱52·01 (p. 364) and 35 propositions, ✱52·1 to ✱52·7. All 35 are proved here.

    ✱52·01   1 = α̂{(∃x) . α = ι'x}   Df   (`QF.symOne`, `𝟏ₖ`)
  1 is "the class of all unit classes" (p. 363), and "like Λ and V, 1 is ambiguous as to type: it means 'all unit
  classes of the type in question'" (p. 363). Here x is a thing of any kind (`Arg`, PM/Star38.lean), 1 a class of
  classes of such things, and the kind is a parameter of each proposition.

  That 1 is a cardinal number is not proved in ✱52: it "cannot of course be proved until 'cardinal number' has been
  defined" (p. 363). What is proved here is about the class of unit classes.

  Conditions that PM does not print. Six of the 35 have one.
  - In four it is that some φ! gives a real letter (`symGiven`), of a class α that (∃φ) . α = ẑ(φ!z): x in ✱52·22, κ in
    ✱52·31, α in ✱52·4, α and ξ in ✱52·7. PM proves this of every class (✱20·151), and α stands for nothing else. A
    Lean letter may be any Lean function, and of some it is not a theorem (`taggedCls`, PM/Star50.lean).
  - In ✱52·601 it is that identical x have equivalent φx, and in ✱52·602 that they have equivalent ψx (`Kind.Ext`). PM
    proves this of every φ (✱13·12, and ✱20·18 for x a class). A Lean function φ of a class need not have the
    property.
  - For x a term both are theorems, and the propositions hold as printed, but for ✱52·31. Its κ is a class of classes
    even then, and has the condition if `ClsExpr` builds it (`Arg.given_clsExpr`). PM/Star50.lean and PM/Star51.lean
    say for which other letters and functions the two are theorems.
  - Without its condition none of the six is a theorem for every Lean function (the counter-models at the end, one for
    each letter). The other 29 ask nothing of their letters, mostly because α ∈ 1 asserts that some φ! gives α.

  Variables that the formula does not show. The proofs of ✱52·23 and ✱52·24 take one, something of the kind of x:
  without it there need be no unit class. Lean allows a type with nothing in it, and PM does not. For classes and
  relations `check_star52_23_classes` proves ∃!1 without the variable.

  Scope, as in PM/Star51.lean. In ✱52·4 and ✱52·64 ι'Λ has the scope of the membership it stands in.

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed. The transcription has no "1 =" in ✱52·01, no dot after
  (∃y) in ✱52·181, Λ for V in the second part of ✱52·24, ⊃ for ⊂ in the statement of ✱52·3 and in that of ✱52·31 with
  its Dem., ✱52·5 for ✱52·15 in the hint of ✱52·173, λ for Λ in the Dem. of ✱52·21, ✱2·35 for ✱22·35 in that of ✱52·23
  and 2✱4·51 for ✱24·51 in that of ✱52·4. In the print the number 52·46 has no star on p. 366; the second edition has
  it (1925, p. 350), and changes no statement (pp. 347–351). The authors' published lists have no entry for these
  pages.

  The ledger `data/star52_ledger.json` has a row for each proof of a numbered proposition, which compares its
  citations with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences
  of steps. Names: `q52_1` is ✱52·1, and so on. PM's φ is `ψ` where φ is wanted for a predicative function.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- ✱52·01 `1 = α̂{(∃x) . α = ι'x}` Df (p. 364). -/
@[reducible] def symOne : Sym V (.cls (.cls k)) := fun α => symEx fun x => symDesc (symFn symIota x) fun β => symEq α β
end QF

/-- 1 (✱52·01) -/
scoped notation "𝟏ₖ" => QF.symOne

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- (∃x) . α = ι'x is extensional in α, -/
theorem qextOne [Reducibility S] : Kind.Ext S (Arg.el (.cls k)) (𝟏ₖ : Sym V (.cls (.cls k))) :=
  Kind.ext_ex fun _ => qextEqDesc _
/-- and so a predicative function gives 1, by ✱12·1. -/
theorem qgivenOne [Reducibility S] : QThm S (symGiven (𝟏ₖ : Sym V (.cls (.cls k)))) := Arg.given_of_ext qextOne

/-! ## ✱52·1 to ✱52·24 -/

/-- ✱52·1 `⊢ : α ∈ 1 . ≡ . (∃x) . α = ι'x` [✱20·3 . (✱52·01)] α is any Lean function: each member asserts that some φ!
    gives it. -/
theorem q52_1 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟏ₖ) (symEx fun x => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)) :=
  qsymMem qextOne (QThm.mp (q10_11 fun _ => qeqDescGiven _ α) (qiffMp (q10_23 _ _)))  -- ✱20·3.(✱52·01)

/-- ✱52·11 `⊢ :. α ∈ 1 . ≡ : (∃x) : y ∈ α . ≡_y . y = x` [✱52·1 . ✱51·14] -/
theorem q52_11 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟏ₖ) (symEx fun x => symAll fun y => iff (y ∈ₖ α) (y =ₖ x))) :=
  qiffTrans (q52_1 α) (q10_11_281 fun φ => qiotaMembersAt α φ)                     -- ✱52·1.✱51·14

/-- ✱52·12 `⊢ : ẑ(φz) ∈ 1 . ≡ . E!(ιx)(φx)`. PM's Dem. goes from ✱52·11 by ✱20·3, which asks that identical z have
    equivalent φz. Here ✱52·1 is used and then ✱20·15's analogue, so that nothing is asked of φ, which is `ψ`. -/
theorem q52_12 [Reducibility S] (ψ : Sym V (.cls k)) : QThm S (iff (ψ ∈ₖ 𝟏ₖ) (symE ψ)) :=
  calc (ψ ∈ₖ 𝟏ₖ)
      ≡ symEx (fun x => symDesc (ιₖ ʻₖ x) fun β => ψ =ₖ β) := q52_1 ψ
    _ ≡ symEx (fun x => symAll fun y => iff (ψ y) (y =ₖ x)) := q10_11_281 fun φ => qiffTrans
        ((qrelIota.is ((Arg.isKind k).red_p φ)).at (Kind.ext_eqR (Arg.isKind (.cls k)) ψ))
        (qiffSymm (qsym20_15 ψ (qkfunUnit.1 (Arg.app k φ))))
    _ ≡ symE ψ := QL.t4_2 _                                                       -- [✱14·11]

/-- ✱52·13 for the class that D'ι is. -/
theorem qoneDom [Reducibility S] : QThm S ((𝟏ₖ : Sym V (.cls (.cls k))) =ₖ symDomCls ιₖ) :=
  qsymEqI qgivenOne (qkfunDom.1 _) fun φ =>
    let α := Arg.app (V := V) (.cls k) φ
    calc (α ∈ₖ 𝟏ₖ)
        ≡ symEx (fun x => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) := q52_1 α            -- [✱52·1]
      _ ≡ symEx (fun x => symHolds α ιₖ x) := q10_11_281 fun _ => qiffSymm (q51_131 α _)  -- ✱51·131 [✱10·11·281]
      _ ≡ (α ∈ₖ symDomCls ιₖ) := qiffSymm (qsym33_13 ιₖ α)                          -- [✱33·13]

/-- ✱52·13 `⊢ . 1 = D'ι`. PM's Dem., line by line, for the class that D'ι is (`qoneDom`). -/
theorem q52_13 [Reducibility S] :
    QThm S (symDesc (𝐃ₖ ʻₖ (ιₖ : Sym V (.rel (.cls k) k))) fun κ => 𝟏ₖ =ₖ κ) :=
  (qrelDom.is qgivenIota).eqR .id qoneDom

/-- ✱52·14 `⊢ . 1 = ι''V` [✱52·13 . ✱37·28] -/
theorem q52_14 [Reducibility S] : QThm S ((𝟏ₖ : Sym V (.cls (.cls k))) =ₖ ιₖ ʻʻₖ 𝐕ₖ) :=
  qsymEqTrans qoneDom (qsymEqSymm (qsym37_28 ιₖ))                                  -- ✱52·13.✱37·28

/-- ✱52·15 `⊢ : α ∈ 1 . ≡ . E!ῐ'α` [✱51·54 . ✱52·1] -/
theorem q52_15 [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (α ∈ₖ 𝟏ₖ) (symE (ιₖ̆ₖ ʻₖ α))) :=
  qiffTrans (q52_1 α) (qiffSymm (q51_54 α))                                       -- ✱51·54.✱52·1

/-- ✱52·16 `⊢ :. α ∈ 1 . ≡ : ∃!α : x, y ∈ α . ⊃_{x,y} . x = y` [✱52·15 . ✱51·55 . ✱14·203] x, y ∈ α is x ∈ α . y ∈ α
    (✱20·04). -/
theorem q52_16 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟏ₖ) (QF.and (∃!ₖ α) (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y)))) :=
  qiffTrans (q52_15 α) (qiffTrans (q51_55 α) (qsym14_203 (qextMem α)))             -- ✱52·15.✱51·55.✱14·203

/-- ✱52·17 `⊢ : α ∈ 1 . ≡ . ῐ'α = (ιx)(x ∈ α)` [✱51·58 . ✱52·15] -/
theorem q52_17 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟏ₖ) (symDesc (ιₖ̆ₖ ʻₖ α) fun x => symDesc (fun y => y ∈ₖ α) fun z => x =ₖ z)) :=
  qiffTrans (q52_15 α) (q51_58 α)                                                 -- ✱51·58.✱52·15

/-- ✱52·171 `⊢ : α ∈ 1 . ≡ . E!(ιx)(x ∈ α)` [✱51·55 . ✱52·15] -/
theorem q52_171 [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (α ∈ₖ 𝟏ₖ) (symE fun x => x ∈ₖ α)) :=
  qiffTrans (q52_15 α) (q51_55 α)                                                 -- ✱51·55.✱52·15

/-- ✱52·172 `⊢ : α ∈ 1 . ≡ . ι'ῐ'α = α` [✱51·52 . ✱52·15] -/
theorem q52_172 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟏ₖ) (symDesc (symFnVia ιₖ (fun x => x) (ιₖ̆ₖ ʻₖ α)) fun β => β =ₖ α)) :=
  qiffTrans (q52_15 α) (qiffTrans (q51_52 α) (qdescIff _ fun _ => qsym13_16 _ _))  -- ✱51·52.✱52·15

/-- ✱52·173 `⊢ : α ∈ 1 . ≡ . ῐ'α ∈ α` [✱51·53 . ✱52·15] -/
theorem q52_173 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟏ₖ) (symDesc (ιₖ̆ₖ ʻₖ α) fun x => x ∈ₖ α)) := qiffTrans (q52_15 α) (q51_53 α)  -- ✱51·53.✱52·15

/-- ✱52·18 `⊢ :. α ∈ 1 . ≡ : (∃x) : x ∈ α : y ∈ α . ⊃_y . y = x`. PM's Dem., line by line. -/
theorem q52_18 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∈ₖ 𝟏ₖ) (symEx fun x => QF.and (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x)))) :=
  qiffTrans (q52_1 α) (q10_11_281 fun φ => QThm.mp (q51_141 α (Arg.app k φ)) (QL.t4_22 _ _ _))  -- ✱51·141 (1) (1).✱52·1

/-- ✱52·181 `⊢ :. α ∼∈ 1 . ≡ : x ∈ α . ⊃_x . (∃y) . y ∈ α . y ≠ x` [✱52·18 . ✱10·51] -/
theorem q52_181 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (α ∼∈ₖ 𝟏ₖ) (symAll fun x => imp (x ∈ₖ α) (symEx fun y => QF.and (y ∈ₖ α) (y ≠ₖ x)))) :=
  qiffTrans (qiffNeg (q52_18 α)) (qiffTrans (q10_51 _ _) (q10_11_271 fun _ => QThm.mp
    (qiffTrans (q10_253 _) (q10_11_281 fun _ => QL.t4_61 _ _)) (QL.t4_85 _ _ _)))  -- ✱52·18.✱10·51

/-- α ∈ 1 asserts that a predicative function gives α. -/
theorem qoneGiven [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (α ∈ₖ 𝟏ₖ) (symGiven α)) := qmemGiven α 𝟏ₖ

/-- ✱52·2 `⊢ . 1 ⊂ Cls`. PM's Dem.; that some φ! gives α is had from α = ι'x at once, and not by way of ẑ(φ!z) = ẑ(z =
    x). Cls is `QF.symCls` (✱20·03). -/
theorem q52_2 [Reducibility S] : QThm S ((𝟏ₖ : Sym V (.cls (.cls k))) ⊂ₖ 𝐂𝐥𝐬ₖ) :=
  q10_11 fun φ => qsyl (qiffMp (q52_1 (Arg.app (.cls k) φ))) (qsyl                 -- ✱52·1
    (QThm.mp (q10_11 fun _ => qeqDescGiven _ _) (qiffMp (q10_23 _ _)))            -- [✱51·11] [✱20·54] [✱10·5]
    (qiffMpr (qsym20_4 _)))                                                       -- [✱20·4]

/-- ✱52·21 `⊢ . Λ ∼∈ 1`. PM's Dem., line by line. -/
theorem q52_21 [Reducibility S] : QThm S ((Λₖ : Sym V (.cls k)) ∼∈ₖ 𝟏ₖ) :=
  QThm.mp (q10_11 fun φ => qsyl (qiffMp (q52_16 (Arg.app (.cls k) φ))) (QL.t3_26 _ _))  -- ✱52·16
    (qiffMpr (qsym24_63 𝟏ₖ))                                                      -- [✱24·63]

/-- ŷ(y = x) ∈ 1, for an x that a predicative function gives. -/
theorem qunitOne [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) : QThm S (symUnit x ∈ₖ 𝟏ₖ) :=
  QThm.mp (qexOf (G := fun x' => symDesc (ιₖ ʻₖ x') fun β => symUnit x =ₖ β)
    (qextDescCond (fun β x => symHolds β ιₖ x) (fun β => qextHoldsR ιₖ β) _) hx
    ((qrelIota.is hx).eqR .id ((Arg.isKind (.cls k)).reflX (qkfunUnit.1 x)))) (qiffMpr (q52_1 _))  -- ✱10·24.✱52·1

/-- ✱52·22 `⊢ . ι'x ∈ 1` [✱51·12 . ✱14·28 . ✱10·24 . ✱52·1] The class ŷ(y = x) is shown to be a member of 1
    (`qunitOne`) and put for ι'x. x has the premise that some φ! gives it, which PM does not print
    (`not_qthm_star52_22_without_given`). -/
theorem q52_22 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun β => β ∈ₖ 𝟏ₖ) := QThm.mp (qunitOne hx) (qiffMpr ((qrelIota.is hx).at (qextMem 𝟏ₖ)))

/-- ✱52·23 `⊢ . ∃!1 . ∃!−1`. PM's Dem. without its line for ✱20·54: that there is a unit class is had from ŷ(y = x) ∈
    1 at once. The proof takes a variable x, which the formula does not show: PM's first line is ✱52·22 at it, and
    Lean allows a type with nothing in it. The proof of ∃!−1 does not use it, and for classes and relations
    `check_star52_23_classes` proves ∃!1 without the variable. -/
theorem q52_23 [Reducibility S] (x : V k.ty) :
    QThm S (QF.and (∃!ₖ (𝟏ₖ : Sym V (.cls (.cls k)))) (∃!ₖ −ₖ(𝟏ₖ : Sym V (.cls (.cls k))))) :=
  qandI (qexOf (qextMem 𝟏ₖ) (qkfunUnit.1 _) (qunitOne ((Arg.isKind k).red_p x)))     -- ✱52·22 [✱20·54] [✱10·5] (1)
    (qexOf (qextMem (−ₖ𝟏ₖ)) qgivenNull (QThm.mp q52_21 (qiffMpr (qsym22_35 𝟏ₖ qgivenNull))))
                                                                                  -- ✱52·21.✱22·35 [✱10·24] (2)

/-- ✱52·24 `⊢ . 1 ≠ Λ ∩ Cls . 1 ≠ V ∩ Cls` [✱52·23 . ✱24·54 . ✱24·17 . Transp] Λ ∩ Cls and V ∩ Cls are Λ and V, since
    every α in question is a class. The proof takes the variable of ✱52·23. -/
theorem q52_24 [Reducibility S] (x : V k.ty) :
    QThm S (QF.and ((𝟏ₖ : Sym V (.cls (.cls k))) ≠ₖ Λₖ ∩ₖ 𝐂𝐥𝐬ₖ) ((𝟏ₖ : Sym V (.cls (.cls k))) ≠ₖ 𝐕ₖ ∩ₖ 𝐂𝐥𝐬ₖ)) :=
  have hK := Arg.isKind (S := S) (.cls (.cls k))
  have c : ∀ φ, QThm S (Arg.app (.cls k) φ ∈ₖ (𝐂𝐥𝐬ₖ : Sym V (.cls (.cls k)))) := fun φ =>
    QThm.mp ((Arg.isKind (.cls k)).red_p φ) (qiffMpr (qsym20_4 _))
  have e : ∀ {κ : Sym V (.cls (.cls k))}, QThm S (symGiven κ) → QThm S (κ ∩ₖ 𝐂𝐥𝐬ₖ =ₖ κ) := fun {κ} hκ =>
    qsymEqI (qgivenInter _ _) hκ fun φ => qiffTrans (qsym22_33 κ 𝐂𝐥𝐬ₖ _) (qiffSymm (QThm.mp (c φ) (QL.t4_73 _ _)))
  have t : ∀ {κ : Sym V (.cls (.cls k))}, QThm S (symGiven κ) → QThm S (𝟏ₖ ≠ₖ κ) → QThm S (𝟏ₖ ≠ₖ κ ∩ₖ 𝐂𝐥𝐬ₖ) := fun hκ
      h =>
    QThm.mp h (qiffMpr (qiffNeg (QThm.mp (e hκ) (hK.congrR _ _ 𝟏ₖ))))
  have h := q52_23 (S := S) x                                                     -- ✱52·23
  qandI (t qgivenNull (QThm.mp (QThm.mp h (QL.t3_26 _ _)) (qiffMp (QThm.mp qgivenOne (qsym24_54Under (QL.t2_08 _))))))
    (t qgivenUniv (QThm.mp (QThm.mp (QThm.mp h (QL.t3_27 _ _)) (qiffMp (QThm.mp (Arg.given_of_ext (qextCompl 𝟏ₖ))
      (qsym24_54Under (QL.t2_08 _))))) (qiffMpr (qiffNeg (qsym24_17 qgivenOne)))))  -- ✱24·54.✱24·17.Transp

/-! ## ✱52·3 and ✱52·31 -/

/-- ✱52·3 `⊢ . ι''α ⊂ 1`. PM's Dem., line by line; ✱37·61 is used in the form of ✱37·63 for a relation that belongs to
    a function (`KRel.allImg`). -/
theorem q52_3 [Reducibility S] (α : Sym V (.cls k)) : QThm S (ιₖ ʻʻₖ α ⊂ₖ 𝟏ₖ) :=
  QThm.mp (q10_11 fun φ => qput (qunitOne ((Arg.isKind k).red_p φ)))               -- ✱52·22.✱2·02
    (qiffMpr (qrelIota.allImg α (qextMem 𝟏ₖ)))                                    -- [✱51·12.✱10·11.✱37·61]

/-- ✱52·31 `⊢ : κ ⊂ 1 . ≡ . (∃α) . κ = ι''α`. PM's Dem., line by line. κ has the premise that some φ! gives it, which
    PM does not print; it is for the implication from left to right (`not_qthm_star52_31_without_given`). -/
theorem q52_31 [Reducibility S] {κ : Sym V (.cls (.cls k))} (hκ : QThm S (symGiven κ)) :
    QThm S (iff (κ ⊂ₖ 𝟏ₖ) (symEx fun α => κ =ₖ ιₖ ʻʻₖ α)) :=
  calc (κ ⊂ₖ 𝟏ₖ)
      ≡ (κ ⊂ₖ ιₖ ʻʻₖ 𝐕ₖ) := QThm.mp q52_14 (qextSubR κ _ _)                         -- ✱52·14
    _ ≡ symEx (fun α => QF.and (α ⊂ₖ 𝐕ₖ) (κ =ₖ ιₖ ʻʻₖ α)) := qsym37_66 (qrelIota.imgE 𝐕ₖ) hκ  -- [✱37·66.✱51·12]
    _ ≡ symEx (fun α => κ =ₖ ιₖ ʻʻₖ α) := q10_11_281 fun _ => qiffTrans (QL.t4_3 _ _)
        (qiffSymm (QThm.mp (qsym24_11 _) (QL.t4_73 _ _)))                         -- [✱24·11]

/-! ## ✱52·4 to ✱52·46 -/

/-- α ∈ 1 ∪ ι'Λ . ≡ : α ∈ 1 . ∨ . α = Λ (✱51·236). -/
theorem qmemOneNull [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun κ => α ∈ₖ 𝟏ₖ ∪ₖ κ) (.or (α ∈ₖ 𝟏ₖ) (α =ₖ Λₖ))) :=
  qiffTrans ((qrelIota.is qgivenNull).at ((qextMemUnion α).2 𝟏ₖ))
    (qiffTrans (qsym22_34 _ _ α) (qorIffCongr (QL.t4_2 _) (qmemUnit α Λₖ)))

/-- ✱52·4 before ✱51·236, line (3), if H implies that a predicative function gives α. -/
theorem qoneOrNull [Reducibility S] {H : QF V} {α : Sym V (.cls k)} (hα : QThm S (imp H (symGiven α))) :
    QThm S (imp H (iff (.or (α ∈ₖ 𝟏ₖ) (α =ₖ Λₖ))
      (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y)))) :=
  let P : QF V := symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y)
  have h2 : QThm S (imp (α =ₖ Λₖ) P) := qsyl (qsym24_51 α) (qsyl (q10_53 _ fun φ =>
      symAll fun y => imp (y ∈ₖ α) (Arg.app k φ =ₖ y)) (qiffMpr (q11_62 _ _ _)))    -- ✱24·51.✱10·53.✱11·62 (2)
  calc QF.or (α ∈ₖ 𝟏ₖ) (α =ₖ Λₖ)
      ≡[H] .or (α =ₖ Λₖ) (QF.and (α ≠ₖ Λₖ) P) := qimpIffTransL (QL.t4_31 _ _) (qorUnder (qput (QL.t4_2 _))
        (qimpIffTransL (q52_16 α) (Kind.qimpAndIffCongr (qsym24_54Under hα) (qput (QL.t4_2 _)))))
                                                                                  -- ✱52·16.✱24·54 [✱4·37]
    _ ≡ .or (α =ₖ Λₖ) P := qiffSymm (QL.t5_63 _ _)                                 -- [✱5·63] (1)
    _ ≡ P := qiffSymm (QThm.mp h2 (qiffMp (QL.t4_72 _ _)))                        -- (1).(2).✱4·72 (3)

/-- ✱52·4 `⊢ :. α ∈ 1 ∪ ι'Λ . ≡ : x, y ∈ α . ⊃_{x,y} . x = y`. PM's Dem., line by line; line (3) is `qoneOrNull`. α
    has the premise that some φ! gives it, which PM does not print; it is for the implication from right to left
    (`not_qthm_star52_4_without_given`). -/
theorem q52_4 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (iff (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun κ => α ∈ₖ 𝟏ₖ ∪ₖ κ)
      (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y))) :=
  qiffTrans (qmemOneNull α) (QThm.mp hα (qoneOrNull (QL.t2_08 _)))                 -- (3).✱51·236

/-- ∃!α asserts that a predicative function gives α. -/
theorem qnonemptyGiven [Reducibility S] (α : Sym V (.cls k)) : QThm S (imp (∃!ₖ α) (symGiven α)) :=
  QThm.mp (q10_11 fun _ => qmemGivenR _ α) (qiffMp (q10_23 _ _))

/-- ✱52·41 `⊢ : ∃!α . α ∼∈ 1 . ≡ . (∃x, y) . x, y ∈ α . x ≠ y`. PM's Dem., line by line. Nothing is asked of α: each
    member asserts that some φ! gives it. ✱11·52 is used in the form of ✱11·521. -/
theorem q52_41 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (QF.and (∃!ₖ α) (α ∼∈ₖ 𝟏ₖ))
      (symEx fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y))) :=
  let H : QF V := symGiven α
  have h : QThm S (imp H H) := QL.t2_08 _
  qiffOfBoth (r := H) (qsyl (QL.t3_26 _ _) (qnonemptyGiven α))
    (QThm.mp (q10_11 fun φ => QThm.mp (q10_11 fun _ => qsyl (QL.t3_26 _ _) (qsyl (QL.t3_26 _ _)
      (qmemGivenR (Arg.app k φ) α))) (qiffMp (q10_23 _ _))) (qiffMp (q10_23 _ _)))
    (calc QF.and (∃!ₖ α) (α ∼∈ₖ 𝟏ₖ)
        ≡[H] QF.and (α ≠ₖ Λₖ) (α ∼∈ₖ 𝟏ₖ) := Kind.qimpAndIffCongr (qsym24_54Under h) (qput (QL.t4_2 _))  -- ✱24·54
      _ ≡ .neg (.or (α ∈ₖ 𝟏ₖ) (α =ₖ Λₖ)) := qiffTrans (QL.t4_3 _ _) (QL.t4_56 _ _)   -- [✱4·56]
      _ ≡[H] .neg (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y)) :=
          qnegUnder (qoneOrNull h)                                                -- [✱51·236] [✱52·4.Transp]
      _ ≡ symEx (fun x => symEx fun y => QF.and (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x ≠ₖ y)) :=
          qiffTrans (qiffNeg (qiffSymm (q11_521 _ _))) (qiffSymm (QL.t4_13 _)))    -- [✱11·52]

/-- What holds of ŷ(y = x) at every value of the apparent variable x holds of α if α ∈ 1, for an extensional proposition:
    [✱13·13.Exp] [✱10·11·23] [✱52·1]. -/
theorem qoneElim [Reducibility S] {C : Sym V (.cls k) → QF V} (hC : Kind.Ext S (Arg.el (.cls k)) C)
    (h : ∀ φ, QThm S (C (symUnit (Arg.app k φ)))) (α : Sym V (.cls k)) : QThm S (imp (α ∈ₖ 𝟏ₖ) (C α)) :=
  qsyl (qiffMp (q52_1 α)) (QThm.mp (q10_11 fun φ => qsyl
    (qiffMp ((qrelIota.is ((Arg.isKind k).red_p φ)).at (Kind.ext_eqR (Arg.isKind (.cls k)) α)))
    (qmprIff (qput (h φ)) (hC α _))) (qiffMp (q10_23 _ _)))
/-- The same for α and β, by ✱11·11·35. -/
theorem qoneElim2 [Reducibility S] {C : Sym V (.cls k) → Sym V (.cls k) → QF V}
    (h1 : ∀ β, Kind.Ext S (Arg.el (.cls k)) fun α => C α β) (h2 : ∀ α, Kind.Ext S (Arg.el (.cls k)) (C α))
    (h : ∀ φ θ, QThm S (C (symUnit (Arg.app k φ)) (symUnit (Arg.app k θ)))) (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)) (C α β)) :=
  QThm.mp (qoneElim (C := fun α => imp (β ∈ₖ 𝟏ₖ) (C α β)) (Kind.ext_imp (Kind.ext_const _) (h1 β))
    (fun φ => qoneElim (h2 _) (h φ) β) α) (QL.t3_31 _ _ _)

/-- α = α' gives α ∩ β = α' ∩ β: ✱22·481's analogue. -/
theorem qmapInterL [Reducibility S] (β : Sym V (.cls k)) : KMap S fun α : Sym V (.cls k) => α ∩ₖ β := fun α α' =>
  qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun φ => qimpIffTransL (qsym22_33 α β _) (qimpIffTransR
    (Kind.qimpAndIffCongr (qextMemCls (Arg.app k φ) α α') (qput (QL.t4_2 _))) (qiffSymm (qsym22_33 α' β _)))
/-- ∃!α is extensional in α. -/
theorem qextNonempty [Reducibility S] : Kind.Ext S (Arg.el (.cls k)) fun α : Sym V (.cls k) => ∃!ₖ α :=
  Kind.ext_ex fun φ => qextMemCls (Arg.app k φ)

/-- ✱51·31 for ŷ(y = x) at an x that φ! gives, its factors turned: `∃!(ι'x ∩ β) . ≡ . x ∈ β`, `ι'x ⊂ β . ≡ . x ∈ β` and
    `ι'x ∩ β = ι'x . ≡ . x ∈ β`. -/
theorem qunitMeet [Reducibility S] (φ : V k.ty) (β : Sym V (.cls k)) :
    QThm S (iff (∃!ₖ symUnit (Arg.app k φ) ∩ₖ β) (Arg.app k φ ∈ₖ β)) ∧
    QThm S (iff (symUnit (Arg.app k φ) ⊂ₖ β) (Arg.app k φ ∈ₖ β)) ∧
    QThm S (iff (symUnit (Arg.app k φ) ∩ₖ β =ₖ symUnit (Arg.app k φ)) (Arg.app k φ ∈ₖ β)) :=
  let x := Arg.app (V := V) k φ
  have g := (Arg.isKind (S := S) k).red_p φ
  have hC := Arg.isKind (S := S) (.cls k)
  have i := qrelIota.is g
  have h := q51_31 (S := S) β x
  have h3 := QThm.mp h (QL.t3_27 _ _)
  have h2 := qiffTrans (QThm.mp (QThm.mp h (QL.t3_26 _ _)) (QL.t3_27 _ _)) h3
  have h1 := qiffTrans (QThm.mp (QThm.mp h (QL.t3_26 _ _)) (QL.t3_26 _ _)) h2
  have c : QThm S (symUnit x ∩ₖ β =ₖ β ∩ₖ symUnit x) := qsym22_51 _ _
  ⟨qiffTrans (qiffTrans (QThm.mp c (qextNonempty _ _)) (qiffSymm (i.at (qextNonemptyInter β)))) h1,
    qiffTrans (qiffSymm (i.at (qextSubL β))) h2,
    qiffTrans (qiffTrans (QThm.mp c (hC.congrL _ _ _)) (qiffSymm (QThm.mp g (qiota2Under (QL.t2_08 _) (QL.t2_08 _)
      (G := fun γ δ => β ∩ₖ γ =ₖ δ) (fun δ => qextInterEq β δ) fun _ => Kind.ext_eqR hC _)))) h3⟩

/-- ✱52·42 `⊢ :. α ∈ 1 . ⊃ : ∃!α ∩ β . ≡ . α ∩ β ∈ 1`. PM's Dem.: (1) is proved for the class ŷ(y = x) at each x, and
    `qoneElim` has the steps from there to α. -/
theorem q52_42 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (iff (∃!ₖ α ∩ₖ β) (α ∩ₖ β ∈ₖ 𝟏ₖ))) :=
  qoneElim (C := fun α => iff (∃!ₖ α ∩ₖ β) (α ∩ₖ β ∈ₖ 𝟏ₖ))
    (Kind.ext_iff ((qmapInterL β).ext qextNonempty) ((qmapInterL β).ext (qextMem 𝟏ₖ))) (fun φ =>
      have h := qunitMeet (S := S) φ β
      qiffI (qsyl (qiffMp (qiffTrans h.1 (qiffSymm h.2.2)))                        -- ✱51·31 [✱20·53]
          (qmprIff (qput (qunitOne ((Arg.isKind k).red_p φ))) (qextMem 𝟏ₖ _ _)))   -- (1).✱52·1 (2)
        (qsyl (qiffMp (q52_16 _)) (QL.t3_26 _ _))) α                              -- ✱52·16 (3)

/-- ✱52·43 `⊢ : α ∈ 1 . ∃!α ∩ β . ≡ . α ∈ 1 . α ∩ β ∈ 1` [✱52·42 . ✱5·32] -/
theorem q52_43 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (iff (QF.and (α ∈ₖ 𝟏ₖ) (∃!ₖ α ∩ₖ β)) (QF.and (α ∈ₖ 𝟏ₖ) (α ∩ₖ β ∈ₖ 𝟏ₖ))) :=
  QThm.mp (q52_42 α β) (qiffMp (QL.t5_32 _ _ _))                                   -- ✱52·42.✱5·32

/-- ✱52·44 `⊢ :. α ∈ 1 . ⊃ : ∃!α ∩ β . ≡ . α ⊂ β . ≡ . α ∩ β = α`. PM's Dem., with `qoneElim` for its second to fourth
    lines. -/
theorem q52_44 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (QF.and (iff (∃!ₖ α ∩ₖ β) (α ⊂ₖ β)) (iff (α ⊂ₖ β) (α ∩ₖ β =ₖ α)))) :=
  qcomp (qoneElim (C := fun α => iff (∃!ₖ α ∩ₖ β) (α ⊂ₖ β)) (Kind.ext_iff ((qmapInterL β).ext qextNonempty)
      (qextSubL β))
      (fun φ => have h := qunitMeet (S := S) φ β
        qiffTrans h.1 (qiffSymm h.2.1)) α)
                                                                         -- ✱51·31 [✱13·13.Exp] [✱10·11·23] [✱52·1] (1)
    (qsym22_621 β (qoneGiven α))                                                  -- (1).✱22·621

/-- ✱52·45 `⊢ :: α, β ∈ 1 . ⊃ :. α ⊂ β ∪ γ . ≡ : α = β . ∨ . α ⊂ γ`. PM's Dem., with `qoneElim2` for [✱13·21] and
    [✱11·11·35]. α, β ∈ 1 is α ∈ 1 . β ∈ 1 (✱20·04). -/
theorem q52_45 [Reducibility S] (α β γ : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)) (iff (α ⊂ₖ β ∪ₖ γ) (.or (α =ₖ β) (α ⊂ₖ γ)))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qoneElim2 (C := fun α β => iff (α ⊂ₖ β ∪ₖ γ) (.or (α =ₖ β) (α ⊂ₖ γ)))
    (fun β => Kind.ext_iff (qextSubL _) (qextOr (Kind.ext_eqL hC β) (qextSubL γ)))
    (fun α => Kind.ext_iff (Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) ((qextMemUnion _).1 γ))
      (qextOr (Kind.ext_eqR hC α) (Kind.ext_const _))) (fun φ θ =>
      let x := Arg.app (V := V) k φ
      let y := Arg.app (V := V) k θ
      have g := (Arg.isKind (S := S) k).red_p φ
      calc (symUnit x ⊂ₖ symUnit y ∪ₖ γ)
          ≡ (x ∈ₖ symUnit y ∪ₖ γ) := (qunitMeet φ _).2.1                          -- [✱51·2]
        _ ≡ .or (x =ₖ y) (x ∈ₖ γ) := qiffTrans (qsym22_34 _ γ x) (qorIffCongr (qmemUnit x y) (QL.t4_2 _))
                                                                                  -- ✱51·236 x, y, γ/z, x, β
        _ ≡ .or (symUnit x =ₖ symUnit y) (symUnit x ⊂ₖ γ) := qorIffCongr
            (qiffSymm (QThm.mp g (qunitEq (QL.t2_08 _)))) (qiffSymm (qunitMeet φ γ).2.1)) α β  -- [✱51·2·23]

/-- α ⊂ β . ≡ . α = β for α and β of 1, line (3) of ✱52·46. -/
theorem qoneSub [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)) (iff (α ⊂ₖ β) (α =ₖ β))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qoneElim2 (C := fun α β => iff (α ⊂ₖ β) (α =ₖ β)) (fun β => Kind.ext_iff (qextSubL β) (Kind.ext_eqL hC β))
    (fun α => Kind.ext_iff (qextSubR α) (Kind.ext_eqR hC α)) (fun φ _ => qiffTrans (qunitMeet φ _).2.1
      (qiffTrans (qmemUnit _ _) (qiffSymm (QThm.mp ((Arg.isKind k).red_p φ) (qunitEq (QL.t2_08 _)))))) α β
                                                                                  -- ✱51·2·23 (1) (2) (3)

/-- ✱52·46 `⊢ :. α, β ∈ 1 . ⊃ : α ⊂ β . ≡ . α = β . ≡ . ∃!(α ∩ β)`. PM's Dem.; line (3) is `qoneSub`, with `qoneElim2`
    for ✱13·21 and ✱11·11·35. The print has no star before the number. -/
theorem q52_46 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)) (QF.and (iff (α ⊂ₖ β) (α =ₖ β)) (iff (α =ₖ β) (∃!ₖ α ∩ₖ β)))) :=
  qcomp (qoneSub α β) (qimpIffTrans (qimpIffSymm (qoneSub α β))
    (qimpIffSymm (qsyl (QL.t3_26 _ _) (qsyl (q52_44 α β) (QL.t3_26 _ _)))))        -- (3).✱52·44

/-! ## ✱52·6 to ✱52·7 -/

/-- ✱52·6 `⊢ :. α ∈ 1 . ⊃ : x ∈ α . ≡ . ι'x = α . ≡ . x = ῐ'α`. PM's Dem., with `qoneElim` for its second and third
    lines. Nothing is asked of x. -/
theorem q52_6 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (QF.and (iff (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => β =ₖ α))
      (iff (symDesc (ιₖ ʻₖ x) fun β => β =ₖ α) (symDesc (ιₖ̆ₖ ʻₖ α) fun y => x =ₖ y)))) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qcomp (qoneElim (C := fun α => iff (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => β =ₖ α))
      (Kind.ext_iff (qextMemCls x) (Kind.ext_desc _ fun θ => Kind.ext_eqR hC (Arg.app (.cls k) θ))) (fun _ =>
        qiotaIff (Kind.ext_eqL hC _) (qmemGiven x _) (qimpIffTransL (qmemUnit x _)
          (qimpIffSymm (qunitEq (QL.t2_08 _))))) α)
                                                                           -- ✱51·23 [✱13·13.Exp] [✱10·11·23.✱52·1] (1)
    (qput (qiffTrans (qdescIff _ fun _ => qsym13_16 _ _) (qiotaInv α x)))          -- [✱51·51] (2)

/-- ✱52·601 `⊢ :: α ∈ 1 . ⊃ :. φ(ῐ'α) . ≡ : x ∈ α . ⊃_x . φx : ≡ : (∃x) . x ∈ α . φx`. PM's Dem., line by line. PM's φ
    is `ψ`. It has the premise that identical x have equivalent φx, which PM does not print
    (`not_qthm_star52_601_without_ext`); where x is a term this is ✱13·12. -/
theorem q52_601 [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) (α : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (QF.and
      (iff (symDesc (ιₖ̆ₖ ʻₖ α) ψ) (symAll fun x => imp (x ∈ₖ α) (ψ x)))
      (iff (symAll fun x => imp (x ∈ₖ α) (ψ x)) (symEx fun x => QF.and (x ∈ₖ α) (ψ x))))) :=
  let H : QF V := α ∈ₖ 𝟏ₖ
  have hK := Arg.isKind (S := S) k
  have h1 : QThm S (imp H (symE (ιₖ̆ₖ ʻₖ α))) := qiffMp (q52_15 α)                  -- ✱52·15 (1)
  have h2 : ∀ φ, QThm S (imp H (iff (symHolds (Arg.app k φ) ιₖ̆ₖ α) (Arg.app k φ ∈ₖ α))) := fun φ =>
    qimpIffTransL (qiffSymm (QThm.mp (q51_51 α (Arg.app k φ)) (QL.t3_27 _ _)))      -- [✱30·4]
      (qimpIffSymm (qsyl (q52_6 α (Arg.app k φ)) (QL.t4_22 _ _ _)))                -- [✱52·6] (2)
  have a : QThm S (imp H (iff (symDesc (ιₖ̆ₖ ʻₖ α) ψ) (symAll fun x => imp (x ∈ₖ α) (ψ x)))) :=
    qimpIffTrans (qsyl h1 (hK.d30_33_all hψ)) (Kind.qimpAll fun φ => qsyl (h2 φ) (QL.t4_84 _ _ _))
  have b : QThm S (imp H (iff (symDesc (ιₖ̆ₖ ʻₖ α) ψ) (symEx fun x => QF.and (x ∈ₖ α) (ψ x)))) :=
    qimpIffTrans (qsyl h1 (hK.d30_33 ψ)) (Kind.qimpEx fun φ => qsyl (h2 φ) (QL.t4_36 _ _ _))  -- (1).✱30·33 (3)
  qcomp a (qimpIffTrans (qimpIffSymm a) b)                                        -- (2).(3)

/-- ✱52·602 `⊢ :. ẑ(φz) ∈ 1 . ⊃ : ψ(ιx)(φx) . ≡ . φx ⊃_x ψx . ≡ . (∃x) . φx . ψx` [✱52·12 . ✱14·26] ψ has the premise
    of φ in ✱52·601 (`not_qthm_star52_602_without_ext`). Nothing is asked of φ. -/
theorem q52_602 [Reducibility S] (φ : Sym V (.cls k)) {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) :
    QThm S (imp (φ ∈ₖ 𝟏ₖ) (QF.and (iff (symDesc φ ψ) (symAll fun x => imp (φ x) (ψ x)))
      (iff (symAll fun x => imp (φ x) (ψ x)) (symEx fun x => QF.and (φ x) (ψ x))))) :=
  have hK := Arg.isKind (S := S) k
  have a := qsyl (qiffMp (q52_12 φ)) (hK.d30_33_all (Φ := φ) hψ)                   -- ✱52·12.✱14·26
  have b := qsyl (qiffMp (q52_12 φ)) (hK.d30_33 (Φ := φ) ψ)
  qcomp a (qimpIffTrans (qimpIffSymm a) b)

/-- ✱52·61 `⊢ :. α ∈ 1 . ⊃ : ῐ'α ∈ β . ≡ . α ⊂ β . ≡ . ∃!(α ∩ β)` [✱52·601 x ∈ β/φx] -/
theorem q52_61 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (QF.and (iff (symDesc (ιₖ̆ₖ ʻₖ α) fun x => x ∈ₖ β) (α ⊂ₖ β))
      (iff (α ⊂ₖ β) (∃!ₖ α ∩ₖ β)))) :=
  have h := q52_601 (S := S) (qextMem β) α                                        -- ✱52·601 x ∈ β/φx
  qcomp (qsyl h (QL.t3_26 _ _)) (qimpIffTransR (qsyl h (QL.t3_27 _ _))
    (q10_11_281 fun _ => qiffSymm (qsym22_33 α β _)))

/-- ✱52·62 `⊢ :. α, β ∈ 1 . ⊃ : α = β . ≡ . ῐ'α = ῐ'β`. PM's Dem., line by line. -/
theorem q52_62 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)) (iff (α =ₖ β)
      (symDesc (ιₖ̆ₖ ʻₖ α) fun x => symDesc (ιₖ̆ₖ ʻₖ β) fun y => x =ₖ y))) :=
  let H : QF V := QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)
  qimpIffSymm
    (calc symDesc (ιₖ̆ₖ ʻₖ α) (fun x => symDesc (ιₖ̆ₖ ʻₖ β) fun y => x =ₖ y)
        ≡[H] symAll (fun x => imp (x ∈ₖ α) (symDesc (ιₖ̆ₖ ʻₖ β) fun y => x =ₖ y)) :=
          qsyl (QL.t3_26 _ _) (qsyl (q52_601 (qextEqDesc (ιₖ̆ₖ ʻₖ β)) α) (QL.t3_26 _ _))  -- ✱52·601
      _ ≡[H] symAll (fun x => imp (x ∈ₖ α) (x ∈ₖ β)) := Kind.qimpAll fun φ => qsyl (qimpIffSymm (qsyl (QL.t3_27 _ _)
          (qsyl (q52_6 β (Arg.app k φ)) (QL.t4_22 _ _ _)))) (QL.t4_85 _ _ _)        -- [✱52·6]
      _ ≡[H] (α =ₖ β) := qsyl (q52_46 α β) (QL.t3_26 _ _))                        -- [✱52·46]

/-- ✱52·63 `⊢ : α, β ∈ 1 . α ≠ β . ⊃ . α ∩ β = Λ` [✱52·46 . Transp] -/
theorem q52_63 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (α ∈ₖ 𝟏ₖ) (β ∈ₖ 𝟏ₖ)) (α ≠ₖ β)) (α ∩ₖ β =ₖ Λₖ)) :=
  qsyl (qmpIff (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (qnegUnder (qsyl (q52_46 α β) (QL.t3_27 _ _)))))  -- ✱52·46.Transp
    (qiffMp (QThm.mp (qgivenInter α β) (qsym24_51Under (QL.t2_08 _))))

/-- ✱52·64 `⊢ : α ∈ 1 . ⊃ . α ∩ β ∈ 1 ∪ ι'Λ`. PM's Dem., line by line. -/
theorem q52_64 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (imp (α ∈ₖ 𝟏ₖ) (symDesc (ιₖ ʻₖ (Λₖ : Sym V (.cls k))) fun κ => α ∩ₖ β ∈ₖ 𝟏ₖ ∪ₖ κ)) :=
  have h1 : QThm S (imp (QF.and (α ∈ₖ 𝟏ₖ) (α ∩ₖ β ≠ₖ Λₖ)) (α ∩ₖ β ∈ₖ 𝟏ₖ)) :=
    qsyl (qiffMp (qandCongrR _ (qiffSymm (QThm.mp (qgivenInter α β) (qsym24_54Under (QL.t2_08 _))))))
      (qsyl (qiffMp (q52_43 α β)) (QL.t3_27 _ _))                                 -- ✱52·43
  qsyl (QThm.mp h1 (qiffMp (QL.t5_6 _ _ _)))                                       -- [✱5·6.✱24·54]
    (qsyl (QThm.perm _ _) (qiffMpr (qmemOneNull (α ∩ₖ β))))                       -- [✱51·236]

/-- ✱52·7 `⊢ :. β − α ∈ 1 . α ⊂ ξ . ξ ⊂ β . ⊃ : ξ = α . ∨ . ξ = β`. PM's Dem., with `qoneElim` for its line (5). α and
    ξ have the premise that some φ! gives them, which PM does not print (`not_qthm_star52_7_without_given_alpha`,
    `not_qthm_star52_7_without_given_xi`); the hypothesis asserts it of β. -/
theorem q52_7 [Reducibility S] {α ξ : Sym V (.cls k)} (hα : QThm S (symGiven α)) (hξ : QThm S (symGiven ξ))
    (β : Sym V (.cls k)) :
    QThm S (imp (QF.and (QF.and (β −ₖ α ∈ₖ 𝟏ₖ) (α ⊂ₖ ξ)) (ξ ⊂ₖ β)) (.or (ξ =ₖ α) (ξ =ₖ β))) :=
  let H : QF V := QF.and (QF.and (β −ₖ α ∈ₖ 𝟏ₖ) (α ⊂ₖ ξ)) (ξ ⊂ₖ β)
  have hC := Arg.isKind (S := S) (.cls k)
  have p1 : QThm S (imp H (β −ₖ α ∈ₖ 𝟏ₖ)) := qsyl (QL.t3_26 _ _) (QL.t3_26 _ _)
  have p2 : QThm S (imp H (α ⊂ₖ ξ)) := qsyl (QL.t3_26 _ _) (QL.t3_27 _ _)
  have p3 : QThm S (imp H (ξ ⊂ₖ β)) := QL.t3_27 _ _
  have p4 : QThm S (imp H (α ⊂ₖ β)) := qsyl (qcomp p2 p3) (qsym22_44 α ξ β)
  have gβ : QThm S (imp H (symGiven β)) := qsyl p1 (qsyl (qsyl (qiffMp (q52_16 _)) (QL.t3_26 _ _))
    (qsyl (qsym24_561 β (−ₖα)) (qsyl (QL.t3_26 _ _) (qnonemptyGiven β))))
  have h1 : QThm S (imp (QF.and H (ξ ⊂ₖ α)) (ξ =ₖ α)) :=
    qmpIff (qcomp (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) p2)) (qsym22_41 (qput hξ) (qput hα))  -- ✱22·41 (1)
  let K : QF V := QF.and H (.neg (ξ ⊂ₖ α))
  have hH : QThm S (imp K H) := QL.t3_26 _ _
  have h4 : QThm S (imp K (QF.and (∃!ₖ ξ −ₖ α) (ξ −ₖ α ⊂ₖ β −ₖ α))) :=
    qcomp (qsyl (QL.t3_27 _ _) (qiffMp (qsym24_55 ξ α)))                          -- ✱24·55 (2)
      (qsyl hH (qsyl p3 (qsym22_48 ξ β (−ₖα))))                                   -- ✱22·48 (3) (4)
  have h5 : QThm S (imp (β −ₖ α ∈ₖ 𝟏ₖ) (imp (QF.and (∃!ₖ ξ −ₖ α) (ξ −ₖ α ⊂ₖ β −ₖ α)) (ξ −ₖ α =ₖ β −ₖ α))) :=
    qoneElim (C := fun γ => imp (QF.and (∃!ₖ ξ −ₖ α) (ξ −ₖ α ⊂ₖ γ)) (ξ −ₖ α =ₖ γ))
      (Kind.ext_imp (Kind.ext_and (Kind.ext_const _) (qextSubR _)) (Kind.ext_eqR hC _)) (fun φ =>
        have i := qrelIota.is ((Arg.isKind (S := S) k).red_p φ)
        qsyl (qiffMpr (qandCongrR _ (i.at (qextSubR _)))) (qsyl (qiffMp (q51_4 _ (Arg.app k φ)))
          (qiffMp (i.at (Kind.ext_eqR hC _))))) (β −ₖ α)                          -- ✱52·1 (5) ✱51·4
  have h6 : QThm S (imp K (ξ =ₖ β)) :=
    have e : QThm S (imp K (ξ −ₖ α =ₖ β −ₖ α)) := qimpMpH h4 (qsyl hH (qsyl p1 h5))
    have a : QThm S (imp K (ξ =ₖ α ∪ₖ (ξ −ₖ α))) := qsym24_411 (qput hξ) (qsyl hH p2)
    have b : QThm S (imp K (β =ₖ α ∪ₖ (β −ₖ α))) := qsym24_411 (qsyl hH gβ) (qsyl hH p4)
    qmprIff (qmpIff a (qsyl e ((qextEqTurn (F := fun δ => α ∪ₖ δ) ((qextUnionEq ξ).2 α)) _ _)))
      (qsyl b (hC.congrR _ _ ξ))                                                  -- [✱24·411] (6)
  qsyl (qcomp (QThm.mp (qsyl h1 (QL.t2_2 _ _)) (QL.t3_3 _ _ _)) (QThm.mp (qsyl h6 (QThm.add _ _)) (QL.t3_3 _ _ _)))
    (qiffMp (QL.t4_83 _ _))                                                       -- (1).(6)

/-! ## The notions for terms, and the variables of ✱52·23 and ✱52·24 -/

/-- For terms 1 is α̂{(∃x) . α = ι'x}, with ✱20·072 for ι'x. -/
theorem check_star52_01 (a : Ty) : @symOne V (.ind a) = fun α => ex fun x : V a =>
    descCls (fun β => symHolds (k := .cls (.ind a)) (l := .ind a) β ιₖ x) fun β => clsEq α β := rfl
/-- ✱52·16 for a class of terms, in the notation of the earlier files. -/
theorem check_star52_16_terms [Reducibility S] {a : Ty} (α : V a → QF V) :
    QThm S (iff (symMem (k := .cls (.ind a)) α 𝟏ₖ)
      (QF.and (clsNonempty α) (.all fun x => .all fun y => imp (QF.and (x ∈ α) (y ∈ α)) (ident x y)))) :=
  q52_16 (k := .ind a) α
/-- The first factor of ✱52·23, ∃!1, for classes and relations without the variable: ι'Λ and ι'Λ̇ are members of 1. -/
theorem check_star52_23_classes [Reducibility S] : QThm S (∃!ₖ (𝟏ₖ : Sym V (.cls (.cls (.cls k))))) ∧
    QThm S (∃!ₖ (𝟏ₖ : Sym V (.cls (.cls (.rel k l))))) :=
  ⟨qexOf (qextMem 𝟏ₖ) (qkfunUnit.1 _) (qunitOne qgivenNull), qexOf (qextMem 𝟏ₖ) (qkfunUnit.1 _) (qunitOne qgivenRNull)⟩

/-! ## What the premises are for -/

/-- If no predicative function gives α, all that is said of its members holds. -/
theorem qnoMembers [Reducibility S] (α : Sym V (.cls k)) (G : Sym V k → QF V) :
    QThm S (imp (.neg (symGiven α)) (symAll fun x => imp (x ∈ₖ α) (G x))) :=
  q10_11_21 fun _ => qnotGiven (qmemGivenR _ α)

/-- β − Λ = β, for a β that a predicative function gives. -/
theorem qdiffNull [Reducibility S] {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) : QThm S (β −ₖ Λₖ =ₖ β) :=
  QThm.mp (QThm.mp (q10_11 fun φ => qput (qsym24_105 (Arg.app k φ))) (qiffMpr (qsym24_39 β Λₖ)))
    (qiffMp (QThm.mp hβ (qsym24_313 Λₖ (QL.t2_08 _))))
/-- β − α = β, if none gives α. -/
theorem qdiffNotGiven [Reducibility S] (α : Sym V (.cls k)) {β : Sym V (.cls k)} (hβ : QThm S (symGiven β)) :
    QThm S (imp (.neg (symGiven α)) (β −ₖ α =ₖ β)) :=
  qmpIff (qsyl (q10_11_21 fun φ => qsyl (QThm.mp (qmemGivenR (Arg.app k φ) α) (QL.t2_16 _ _)) (QL.t2_02 _ _))
    (qiffMpr (qsym24_39 β α))) (qsym24_313 α (qput hβ))
/-- Λ is not ŷ(y = x). -/
theorem qnullNotUnit [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) : QThm S (Λₖ ≠ₖ symUnit x) :=
  QThm.mp (qsym24_105 x) (QThm.mp (qmprIff (qput (QThm.mp ((Arg.isKind k).reflX hx) (qiffMpr (qmemUnit x x))))
    (qextMemCls x Λₖ (symUnit x))) (QL.t2_16 _ _))

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)

/-- ✱52·22 is not a theorem for every Lean function x of a class, in any system. -/
theorem not_qthm_star52_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ x) fun β => β ∈ₖ 𝟏ₖ) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- ✱52·31 is not a theorem for every Lean function κ of a class, in any system: if no predicative function gives κ,
    then κ ⊂ 1. -/
theorem not_qthm_star52_31_without_given (S : Sys tagModel.den) :
    ¬ ∀ κ : Sym tagModel.den (.cls cl),
      QThm S (iff (κ ⊂ₖ 𝟏ₖ) (symEx fun α => κ =ₖ ιₖ ʻʻₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls))) (QThm.mp (q10_11 fun _ => qeqGivenL _ _)
    (qiffMp (q10_23 _ _))) (qnoMembers taggedCls _))

/-- ✱52·4 is not a theorem for every Lean function α of a class, in any system: if no predicative function gives α,
    then α has no two members. -/
theorem not_qthm_star52_4_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ (Λₖ : Sym tagModel.den (.cls cl))) fun κ => α ∈ₖ 𝟏ₖ ∪ₖ κ)
        (symAll fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ α)) (x =ₖ y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h taggedCls))) (qdescOut _ fun _ => qmemGiven _ _)
    (qsyl (qnoMembers taggedCls fun x => symAll fun y => imp (y ∈ₖ taggedCls) (x =ₖ y)) (qiffMpr (q11_62 _ _ _))))

/-- ✱52·601 is not a theorem for every Lean function φ of a class, in any system. Its second link alone would
    give that identical x have equivalent φx, by taking unit classes for α. -/
theorem not_qthm_star52_601_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → QF tagModel.den) (α : Sym tagModel.den (.cls cl)),
      QThm S (imp (α ∈ₖ 𝟏ₖ) (QF.and
        (iff (symDesc (ιₖ̆ₖ ʻₖ α) ψ) (symAll fun x => imp (x ∈ₖ α) (ψ x)))
        (iff (symAll fun x => imp (x ∈ₖ α) (ψ x)) (symEx fun x => QF.and (x ∈ₖ α) (ψ x))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    qhalfAll (α := symUnit (Arg.app cl φ)) θ (qsyl (qsyl (qcomp
        (qput (QThm.mp ((Arg.isKind cl).refl φ) (qiffMpr (qmemUnit _ _)))) (QL.t2_08 _))
      (q10_24 (fun η => QF.and (Arg.app cl η ∈ₖ symUnit (Arg.app cl φ)) (tagExpr (Arg.app cl η))) φ))
      (qiffMpr (QThm.mp (QThm.mp (qunitOne ((Arg.isKind cl).red_p φ)) (qthm_withRed (h tagExpr _))) (QL.t3_27 _ _))))
      (qiffMpr (qmemUnit _ _)))

/-- The same for ✱52·602 and ψ, with ŷ(y = x) for ẑ(φz). -/
theorem not_qthm_star52_602_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (χ : Sym tagModel.den (.cls cl)) (ψ : Sym tagModel.den cl → QF tagModel.den),
      QThm S (imp (χ ∈ₖ 𝟏ₖ) (QF.and
        (iff (symDesc χ ψ) (symAll fun x => imp (χ x) (ψ x)))
        (iff (symAll fun x => imp (χ x) (ψ x)) (symEx fun x => QF.and (χ x) (ψ x))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    QThm.mp (qsyl (qsyl (qsyl (qcomp (qput ((Arg.isKind cl).refl φ)) (QL.t2_08 _))
      (q10_24 (fun η => QF.and (Arg.app cl η =ₖ Arg.app cl φ) (tagExpr (Arg.app cl η))) φ))
      (qiffMpr (QThm.mp (QThm.mp (qunitOne ((Arg.isKind cl).red_p φ)) (qthm_withRed (h (symUnit (Arg.app cl φ)) _)))
        (QL.t3_27 _ _)))) (q10_1 (fun η => imp (Arg.app cl η =ₖ Arg.app cl φ) (tagExpr (Arg.app cl η))) θ))
            (QL.t2_04 _ _ _))

/-- ✱52·7 is not a theorem for every Lean function ξ of a class, in any system, although a predicative function gives
    α: at α = Λ and β = ι'V, if none gives ξ; -/
theorem not_qthm_star52_7_without_given_xi (S : Sys tagModel.den) :
    ¬ ∀ ξ β : Sym tagModel.den (.cls cl),
      QThm S (imp (QF.and (QF.and (β −ₖ Λₖ ∈ₖ 𝟏ₖ) (Λₖ ⊂ₖ ξ)) (ξ ⊂ₖ β)) (.or (ξ =ₖ Λₖ) (ξ =ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls (symUnit 𝐕ₖ)))
    (QThm.mp (qandI (qeqGivenL _ _) (qeqGivenL _ _)) (QL.t3_44 _ _ _))
    (qcomp (qput (qandI (QThm.mp (qunitOne qgivenUniv) (qiffMpr
        (QThm.mp (qdiffNull (qkfunUnit.1 𝐕ₖ)) (qextMem 𝟏ₖ _ _))))
      (qsym24_12 _))) (qnoMembers taggedCls _)))

/-- nor for every α, although one gives ξ: at ξ = Λ and β = ι'V, if none gives α. -/
theorem not_qthm_star52_7_without_given_alpha (S : Sys tagModel.den) :
    ¬ ∀ α β : Sym tagModel.den (.cls cl),
      QThm S (imp (QF.and (QF.and (β −ₖ α ∈ₖ 𝟏ₖ) (α ⊂ₖ Λₖ)) (Λₖ ⊂ₖ β)) (.or (Λₖ =ₖ α) (Λₖ =ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls (symUnit 𝐕ₖ)))
    (QThm.mp (qandI (qeqGivenR _ _) (QThm.mp (qnullNotUnit qgivenUniv) (QL.t2_21 _ _))) (QL.t3_44 _ _ _))
    (qcomp (qcomp (qmprIff (qput (qunitOne qgivenUniv)) (qsyl (qdiffNotGiven taggedCls (qkfunUnit.1 𝐕ₖ))
        (qextMem 𝟏ₖ _ _)))
      (qnoMembers taggedCls _)) (qput (qsym24_12 _))))

end CounterModels

end PM

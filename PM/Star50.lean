import PM.KindUnits
/-!
  ✱50: identity and diversity as relations (1910 print, pp. 349–355; summary p. 349, numbered items pp. 350–355). The
  print has 53 numbered items: the definitions ✱50·01 and ✱50·02 (p. 350) and 51 propositions, ✱50·1 to ✱50·761. All
  51 are proved here.

    ✱50·01   I = x̂ŷ(x = y)   Df   (`QF.symIdent`, `𝐈ₖ`)
    ✱50·02   J = ∸I           Df   (`QF.symDivers`, `𝐉ₖ`)

  Kinds of argument. The propositions are stated for things of any kind (`Arg`, PM/Star38.lean): terms, classes of
  things of any kind, relations of things of any two kinds. PM has J between classes and between relations (✱50·34,
  ✱50·35). In one line I and J may be of several types, as in R ❘ I = I ❘ R (✱50·4) and in ✱50·41, where R
  and P relate things of two kinds. ✱50·64, ✱50·65 and ✱50·72 have C'R, and R relates things of one kind there. In
  ✱50·76 P❘ and R❘ are taken for a relation Q between things of one kind, since PM's proof uses P❘'I, and so are ❘P and
  ❘R in ✱50·761.

  Conditions that PM does not print. Twelve of the 51 have one, that some φ! gives a real letter (`symGiven`): x and y
  in ✱50·11, y in ✱50·14, α in ✱50·16, ·17 and ·52, R in ✱50·4, ·64, ·65, ·72 and ·73, P and R in ✱50·76 and ·761.
  - What it says: of a class α, (∃φ) . α = ẑ(φ!z), and of a relation R, (∃φ) . R = x̂ŷφ!(x, y). PM proves this of every
    class and every relation (✱20·151, ✱21·151), and α and R stand for nothing else. A Lean letter may be any Lean
    function, and of some it is not a theorem (`taggedCls`, below).
  - Where it is a theorem: for a term, a class of terms and a relation between terms (`Arg.given_ind`, `Arg.given_cls`,
    `Arg.given_rel`), so that for these the twelve hold as printed; for a class of classes of terms that `ClsExpr`
    builds, and a class of relations between terms that `RelExpr` builds (`Arg.given_clsExpr`, `Arg.given_relExpr`). A
    letter of a higher type has it if it is extensional (`Arg.given_of_ext`, `qgivenRel`). That every expression of
    PM's notation is extensional at those types is not proved.
  - An identity α = β asserts as much of its members, and so does a proposition about I'y or C'R of y and R. Without
    the condition none of the twelve is a theorem for every Lean function (the counter-models at the end, one for each
    letter). The other 39 ask nothing of their letters.

  Variables that the formula does not show. The proofs of ✱50·13, ✱50·34 and ✱50·35 take one, or in ✱50·35 two, since
  each asserts that something exists: a thing y in ✱50·13, and in the other two something of the kind of the members of
  the classes, or of the terms of the relations. ✱24·1 and ✱25·1 take the same. Lean allows a type with nothing in it,
  and PM does not.

  Types. P❘ and ❘P relate P ❘ Q and Q ❘ P to Q, and Q may have to do with things of any kind besides those of P.
  ✱50·76 and ✱50·761 are stated for the kind that the I of the Dem. has. For another kind they hold if there is
  something of it (`check_star50_76_any_type`, `check_star50_761_any_type`, PM/WiderStatements.lean); neither form has
  the other for a case.

  A remark of PM on ✱50·33 (pp. 351–352): that ∃̇!J "can be proved for all except the lowest type", and that of
  individuals "we cannot prove" it. The first is proved for classes and for relations, given something of the kind of
  their members or terms (`check_star50_33_classes`, `check_star50_33_relations`). For the second, ∃̇!J for individuals
  is not a theorem of any system of this repository on a model with one individual (`not_qthm_star50_33_individuals`).

  Scope, as in PM/Star41.lean: a description has the smallest printed proposition around it as its scope, once for
  each time it is printed, and of several the one written first has the larger scope. In ✱50·72 C'R stands inside
  R❘'(I ↾ C'R) and has, by ✱30·02, the scope x{R❘}(I ↾ C'R) (`QF.symFnVia`). A chain is the product of its links,
  grouped from the left. R² is R ❘ R (✱34·02), and α ↿ I ↾ β is ✱35·03 (`QF.symLimBoth`).

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed. The transcription has ∃! for E! in ✱50·15, a bracket too
  many in ✱50·43 and ‖ for ❘ in the first members of ✱50·72 and ✱50·73. In the print itself the Dem. of ✱50·54 cites
  ✱35·12, a law for ∩̇, where the step is ✱35·26, the law for the relative product, and in the third line of the Dem.
  of ✱50·56 the sign ! is missing after ∃̇. Both are so in the second edition too (1925, p. 338), which changes no
  statement of the chapter (pp. 334–339). The authors' published lists have no entry for these pages.

  The ledger `data/star50_ledger.json` has a row for each proof of a numbered proposition, which compares its citations with those
  of PM's Dem. or hint where PM gives one. The row and the docstring describe some differences of steps. Names: `q50_1` is ✱50·1,
  and so on.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- ✱50·01 `I = x̂ŷ(x = y)` Df (p. 350). -/
@[reducible] def symIdent : Sym V (.rel k k) := fun x y => symEq x y
/-- ✱50·02 `J = ∸I` Df (p. 350). -/
@[reducible] def symDivers : Sym V (.rel k k) := symRCompl symIdent
end QF

/-- I (✱50·01) -/
scoped notation "𝐈ₖ" => QF.symIdent
/-- J (✱50·02) -/
scoped notation "𝐉ₖ" => QF.symDivers

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- x = y is extensional in both its terms, -/
theorem qextIdent [Reducibility S] : (∀ y, Kind.Ext S (Arg.el k) fun x => (𝐈ₖ : Sym V (.rel k k)) x y) ∧
    ∀ x, Kind.Ext S (Arg.el k) ((𝐈ₖ : Sym V (.rel k k)) x) :=
  ⟨Kind.ext_eqL (Arg.isKind k), Kind.ext_eqR (Arg.isKind k)⟩
/-- and so a predicative function gives I, by ✱12·11. -/
theorem qgivenIdent [Reducibility S] : QThm S (symGiven (𝐈ₖ : Sym V (.rel k k))) := qgivenRel qextIdent.1 qextIdent.2
/-- One gives J. -/
theorem qgivenDivers [Reducibility S] : QThm S (symGiven (𝐉ₖ : Sym V (.rel k k))) := qgivenRCompl _
/-- (∃y) . ψy . x = y . ≡ . ψx, for an extensional ψ and an x that φ! gives: ✱13·195 with its factors as ✱50 has them.
    -/
theorem qexSame [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) (φ : V k.ty) :
    QThm S (iff (symEx fun y => QF.and (ψ y) (Arg.app k φ =ₖ y)) (ψ (Arg.app k φ))) :=
  qiffTrans (q10_11_281 fun _ => qiffTrans (QL.t4_3 _ _) (qandCongrL _ (qsym13_16 _ _)))
    (qexAt hψ ((Arg.isKind k).red_p φ))

/-! ## ✱50·1 to ✱50·17 -/

/-- ✱50·1 `⊢ : xIy . ≡ . x = y` [✱21·3 . (✱50·01)] x and y are any Lean functions: xIy and x = y each assert that some
    φ! gives both (`qsymHoldsAny`). -/
theorem q50_1 [Reducibility S] (x y : Sym V k) : QThm S (iff (symHolds x 𝐈ₖ y) (x =ₖ y)) :=
  qsymHoldsAny (ψ := 𝐈ₖ) qextIdent.1 qextIdent.2 (qcomp (qeqGivenL x y) (qeqGivenR x y))

/-- ✱50·11 `⊢ : xJy . ≡ . x ≠ y` [✱23·35 . ✱50·1 . (✱50·02)] x and y have the premise that some φ! gives them, which
    PM does not print; it is for the implication from right to left (`not_qthm_star50_11_without_given_x`,
    `not_qthm_star50_11_without_given_y`). -/
theorem q50_11 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (symHolds x 𝐉ₖ y) (x ≠ₖ y)) :=
  qiffTrans (qsym23_35 𝐈ₖ hx hy) (qiffNeg (q50_1 x y))                             -- ✱23·35.✱50·1.(✱50·02)

/-- ✱50·11 at x and y that φ! and θ! give. -/
theorem qdiversAt [Reducibility S] (φ θ : V k.ty) :
    QThm S (iff (symHolds (Arg.app k φ) 𝐉ₖ (Arg.app k θ)) (Arg.app k φ ≠ₖ Arg.app k θ)) :=
  q50_11 ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ)

/-- ✱50·12 `⊢ . J = x̂ŷ(x ≠ y)` [✱50·11 . ✱21·33] ✱21·33 is used as ✱21·43 with ✱21·3, for things of any kind. -/
theorem q50_12 [Reducibility S] : QThm S ((𝐉ₖ : Sym V (.rel k k)) =ₖ fun x y => x ≠ₖ y) :=
  have e1 : ∀ y, Kind.Ext S (Arg.el k) fun x : Sym V k => x ≠ₖ y := fun y x x' =>
    qsyl (qextIdent.1 y x x') (qiffMp (QL.t4_11 _ _))
  have e2 : ∀ x, Kind.Ext S (Arg.el k) fun y : Sym V k => x ≠ₖ y := fun x y y' =>
    qsyl (qextIdent.2 x y y') (qiffMp (QL.t4_11 _ _))
  qsymEqRI qgivenDivers (qgivenRel (ψ := fun x y => x ≠ₖ y) e1 e2) fun φ θ => qiffTrans (qdiversAt φ θ)  -- ✱50·11
    (qiffSymm (qsym21_3 (ψ := fun x y => x ≠ₖ y) e1 e2 ((Arg.isKind k).red_p φ) ((Arg.isKind k).red_p θ)))  -- .✱21·33

/-- ✱50·13 `⊢ . ∃̇!I` [✱13·19 . ✱10·24·281 . ✱50·1] The proof takes a variable y, which the formula does not show:
    PM's ✱13·19 is used at it, and Lean allows a type with nothing in it. For classes and for relations no variable is
    needed (`check_star50_13_classes`). -/
theorem q50_13 [Reducibility S] (y : V k.ty) : QThm S (∃̇!ₖ (𝐈ₖ : Sym V (.rel k k))) :=
  have h : QThm S (symEx fun z => Arg.app k y =ₖ z) :=
    QThm.mp ((Arg.isKind k).refl y) (q10_24 (fun z => Arg.app k y =ₖ Arg.app k z) y)  -- ✱13·19
  QThm.mp (QThm.mp h (qiffMpr (q10_11_281 fun z => q50_1 (Arg.app k y) (Arg.app k z))))  -- ✱10·281.✱50·1
    (q10_24 (fun x => symEx fun z => symHolds (Arg.app k x) 𝐈ₖ z) y)                -- .✱10·24

/-- ✱50·14 `⊢ . I'y = y` [✱30·3 . ✱50·1 . ✱10·11] I'y is a description, and a proposition about it asserts that some
    φ! gives y: y has that premise, which PM does not print (`not_qthm_star50_14_without_given`). -/
theorem q50_14 [Reducibility S] {y : Sym V k} (hy : QThm S (symGiven y)) :
    QThm S (symDesc (𝐈ₖ ʻₖ y) fun z => z =ₖ y) :=
  (Arg.isKind k).descIs hy fun χ => q50_1 (Arg.app k χ) y                         -- ✱30·3.✱50·1.✱10·11

/-- ✱50·15 `⊢ . (y) . E!I'y` [✱50·14 . ✱14·21 . ✱10·11] y is an apparent letter, so nothing is asked of it. -/
theorem q50_15 [Reducibility S] : QThm S (symAll fun y : Sym V k => symE (𝐈ₖ ʻₖ y)) :=
  q10_11 fun φ => QThm.mp (q50_14 ((Arg.isKind k).red_p φ)) (Kind.descE _)          -- ✱50·14.✱14·21.✱10·11

/-- ✱50·16 `⊢ . I''α = α`. PM's Dem., line by line. The identity asserts that some φ! gives α: α has that premise,
    which PM does not print (`not_qthm_star50_16_without_given`). -/
theorem q50_16 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) : QThm S (𝐈ₖ ʻʻₖ α =ₖ α) :=
  qsymEqI (qsymGivenImg 𝐈ₖ α) hα fun φ =>
    let x := Arg.app k φ
    calc (x ∈ₖ 𝐈ₖ ʻʻₖ α)
        ≡ symEx (fun y => QF.and (y ∈ₖ α) (symHolds x 𝐈ₖ y)) := qsym37_1 𝐈ₖ α x     -- ✱37·1
      _ ≡ symEx (fun y => QF.and (y ∈ₖ α) (x =ₖ y)) := q10_11_281 fun θ => qandCongrR _ (q50_1 x (Arg.app k θ))
                                                                                  -- [✱50·1]
      _ ≡ (x ∈ₖ α) := qexSame (qextMem α) φ                                       -- [✱13·195]

/-- ✱50·17 `⊢ :. x ∈ α . ⊃_x . R'x = x : ⊃ . R''α = α`. PM's Dem. without its line (1), E!!R''α, which ✱37·69 does not
    ask for in the form used (`qsym37_69`). α has the premise of ✱50·16; the hypothesis does not give it
    (`not_qthm_star50_17_without_given`). -/
theorem q50_17 [Reducibility S] (R : Sym V (.rel k k)) {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (imp (symAll fun x => imp (x ∈ₖ α) (symDesc (R ʻₖ x) fun z => z =ₖ x)) (R ʻʻₖ α =ₖ α)) :=
  have h1 : QThm S (imp (symAll fun x => imp (x ∈ₖ α) (symDesc (R ʻₖ x) fun z => z =ₖ x))
      (symAll fun x => imp (x ∈ₖ α) (symDesc (R ʻₖ x) fun z => symDesc (𝐈ₖ ʻₖ x) fun w => z =ₖ w))) :=
    q10_11_27 fun φ => QThm.mp (qdescMono _ fun θ => qiffMpr (KIs.at (q50_14 ((Arg.isKind k).red_p φ))
      (Kind.ext_eqR (Arg.isKind k) (Arg.app k θ)))) (QL.t2_05 _ _ _)              -- ✱50·14
  qsyl (qsyl h1 (qsym37_69 R 𝐈ₖ α))                                               -- [✱37·69]
    (qiffMp (QThm.mp (q50_16 hα) ((Arg.isKind (.cls k)).congrR _ _ _)))           -- [✱50·16]

/-! ## ✱50·2 to ✱50·24 -/

/-- ✱50·2 `⊢ . I = Ĭ`. PM's Dem., line by line. -/
theorem q50_2 [Reducibility S] : QThm S ((𝐈ₖ : Sym V (.rel k k)) =ₖ 𝐈ₖ̆ₖ) :=
  qsymEqRI qgivenIdent (qkfunConv.1 𝐈ₖ) fun φ θ =>
    let x := Arg.app k φ
    let y := Arg.app k θ
    calc symHolds x 𝐈ₖ y
        ≡ (x =ₖ y) := q50_1 x y                                                   -- ✱50·1
      _ ≡ (y =ₖ x) := qsym13_16 x y                                               -- [✱13·16]
      _ ≡ symHolds y 𝐈ₖ x := qiffSymm (q50_1 y x)                                 -- [✱50·1]
      _ ≡ symHolds x 𝐈ₖ̆ₖ y := qiffSymm (qsym31_11 𝐈ₖ y x)                         -- [✱31·11]

/-- ✱50·21 `⊢ . J = J̆`. PM's Dem.: J is ∸I by definition, and the last two lines are ✱31·16 for the relations, Cnv'∸I
    being the converse of ∸I. -/
theorem q50_21 [Reducibility S] : QThm S ((𝐉ₖ : Sym V (.rel k k)) =ₖ 𝐉ₖ̆ₖ) :=
  qsymEqTrans (QThm.mp q50_2 (qsym23_83 𝐈ₖ 𝐈ₖ̆ₖ))                                   -- ✱21·2.(✱50·02) [✱50·2.✱23·83]
    (qsymEqSymm (qsym31_16 𝐈ₖ))                                                   -- [✱31·16] [(1).✱31·32]

/-- ✱50·22 `⊢ : R ⪽ I . ≡ . R̆ ⪽ I` [✱31·4 . ✱50·2] -/
theorem q50_22 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (iff (R ⪽ₖ 𝐈ₖ) (R̆ₖ ⪽ₖ 𝐈ₖ)) :=
  qiffTrans (qsym31_4 R 𝐈ₖ) (qiffSymm (QThm.mp q50_2 (qextRSubR R̆ₖ 𝐈ₖ 𝐈ₖ̆ₖ)))      -- ✱31·4.✱50·2

/-- ✱50·23 `⊢ : R ⪽ J . ≡ . R̆ ⪽ J` [✱31·4 . ✱50·21] -/
theorem q50_23 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (iff (R ⪽ₖ 𝐉ₖ) (R̆ₖ ⪽ₖ 𝐉ₖ)) :=
  qiffTrans (qsym31_4 R 𝐉ₖ) (qiffSymm (QThm.mp q50_21 (qextRSubR R̆ₖ 𝐉ₖ 𝐉ₖ̆ₖ)))     -- ✱31·4.✱50·21

/-- xRy . ⊃_{x,y} . xJy, with ✱50·11 used. -/
theorem qsubDivers [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (iff (R ⪽ₖ 𝐉ₖ) (symAll fun x => symAll fun y => imp (symHolds x R y) (x ≠ₖ y))) :=
  q10_11_271 fun φ => q10_11_271 fun θ => QThm.mp (qdiversAt φ θ) (QL.t4_85 _ _ _)

/-- ✱50·24 `⊢ : R ⪽ J . ≡ . (x) . ∼(xRx)`. PM's Dem., line by line. Transp is ✱2·03 in both directions. -/
theorem q50_24 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (iff (R ⪽ₖ 𝐉ₖ) (symAll fun x => .neg (symHolds x R x))) :=
  calc (R ⪽ₖ 𝐉ₖ)
      ≡ symAll (fun x => symAll fun y => imp (symHolds x R y) (x ≠ₖ y)) := qsubDivers R  -- ✱50·11
    _ ≡ symAll (fun x => symAll fun y => imp (x =ₖ y) (.neg (symHolds x R y))) :=
        q10_11_271 fun _ => q10_11_271 fun _ => qiffI (QL.t2_03 _ _) (QL.t2_03 _ _)  -- [Transp]
    _ ≡ symAll (fun x => .neg (symHolds x R x)) := q10_11_271 fun φ => qiffTrans
        (q10_11_271 fun _ => QThm.mp (qsym13_16 _ _) (QL.t4_84 _ _ _))
        ((Arg.isKind k).s191 (ψ := fun y => .neg (symHolds (Arg.app k φ) R y))
          (fun y y' => qsyl (qextHoldsR R _ y y') (qiffMp (QL.t4_11 _ _))) ((Arg.isKind k).red_p φ))  -- [✱13·191]

/-! ## ✱50·3 to ✱50·35 -/

/-- ✱50·3 `⊢ . (x) . xIx` [✱50·1 . ✱13·15] -/
theorem q50_3 [Reducibility S] : QThm S (symAll fun x : Sym V k => symHolds x 𝐈ₖ x) :=
  q10_11 fun φ => QThm.mp ((Arg.isKind k).refl φ) (qiffMpr (q50_1 _ _))             -- ✱50·1.✱13·15

/-- ✱50·31 for the classes that D'I and ᗡ'I are. -/
theorem qdomIdent [Reducibility S] : QThm S (symDomCls (𝐈ₖ : Sym V (.rel k k)) =ₖ 𝐕ₖ) ∧
    QThm S (symCdomCls (𝐈ₖ : Sym V (.rel k k)) =ₖ 𝐕ₖ) :=
  have h : ∀ φ, QThm S (symHolds (Arg.app k φ) 𝐈ₖ (Arg.app k φ)) := fun φ =>
    QThm.mp q50_3 (q10_1 (fun φ => symHolds (Arg.app k φ) 𝐈ₖ (Arg.app k φ)) φ)
  ⟨QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp (h φ) (q10_24 (fun θ => symHolds (Arg.app k φ) 𝐈ₖ (Arg.app k θ)) φ))
      (qiffMpr (qsym33_13 𝐈ₖ _))) (qiffMp (qsym24_14 (qkfunDom.1 _))),
    QThm.mp (q10_11 fun φ => QThm.mp (QThm.mp (h φ) (q10_24 (fun θ => symHolds (Arg.app k θ) 𝐈ₖ (Arg.app k φ)) φ))
      (qiffMpr (qsym33_131 𝐈ₖ _))) (qiffMp (qsym24_14 (qkfunCdom.1 _)))⟩

/-- ✱50·31 `⊢ . D'I = V . ᗡ'I = V`. PM's Dem., for the classes that D'I and ᗡ'I are (`qdomIdent`); each class is then
    put for its description. -/
theorem q50_31 [Reducibility S] : QThm S (QF.and
    (symDesc (𝐃ₖ ʻₖ (𝐈ₖ : Sym V (.rel k k))) fun α => α =ₖ 𝐕ₖ)
    (symDesc (ᗡₖ ʻₖ (𝐈ₖ : Sym V (.rel k k))) fun α => α =ₖ 𝐕ₖ)) :=
  qandI ((qrelDom.is qgivenIdent).eqL .id qdomIdent.1) ((qrelCdom.is qgivenIdent).eqL .id qdomIdent.2)

/-- ✱50·32 `⊢ . C'I = V` [✱50·31 . ✱33·16 . ✱24·27] -/
theorem q50_32 [Reducibility S] : QThm S (symDesc (𝐂ₖ ʻₖ (𝐈ₖ : Sym V (.rel k k))) fun α => α =ₖ 𝐕ₖ) :=
  (qrelField.is qgivenIdent).eqL .id (qsymEqTrans (qsym33_16 𝐈ₖ) (qsymEqTrans       -- ✱33·16
    (qunionPut qdomIdent.1 qdomIdent.2) (qsym24_27 𝐕ₖ)))                          -- ✱50·31 . ✱24·27

/-- ✱50·33 `⊢ : ∃̇!J . ⊃ . D'J = V . ᗡ'J = V . C'J = V`. PM's Dem., line by line up to (2). Its last line is "(2) .
    ✱50·21": ᗡ'J is had from D'J by D'J̆ = ᗡ'J, and C'J by the line of ✱33·18, which PM does not name. -/
theorem q50_33 [Reducibility S] : QThm S (imp (∃̇!ₖ (𝐉ₖ : Sym V (.rel k k)))
    (QF.and (QF.and (symDesc (𝐃ₖ ʻₖ (𝐉ₖ : Sym V (.rel k k))) fun α => α =ₖ 𝐕ₖ)
      (symDesc (ᗡₖ ʻₖ (𝐉ₖ : Sym V (.rel k k))) fun α => α =ₖ 𝐕ₖ))
      (symDesc (𝐂ₖ ʻₖ (𝐉ₖ : Sym V (.rel k k))) fun α => α =ₖ 𝐕ₖ))) :=
  let J : Sym V (.rel k k) := 𝐉ₖ
  have h1 : ∀ χ φ θ, QThm S (imp (symHolds (Arg.app k φ) J (Arg.app k θ)) (Arg.app k χ ∈ₖ symDomCls J)) :=
    fun χ φ θ =>
    let x := Arg.app (V := V) k χ
    let y := Arg.app (V := V) k φ
    let z := Arg.app (V := V) k θ
    calc symHolds y J z
        ≡ (y ≠ₖ z) := qdiversAt φ θ                                               -- [✱50·11]
      _ ⊃ .or (x ≠ₖ y) (x ≠ₖ z) := qsyl (QThm.mp (QThm.mp (qandMono ((Arg.isKind k).symm x y) (QL.t2_08 _)) (QThm.mp
          ((Arg.isKind k).trans y x z) (QL.t2_05 _ _ _))) (QL.t2_16 _ _)) (QL.t3_13 _ _)  -- ✱13·171.Transp
      _ ≡ .or (symHolds x J y) (symHolds x J z) := qiffSymm (qorIffCongr (qdiversAt χ φ) (qdiversAt χ θ))  -- [✱50·11]
      _ ⊃ (x ∈ₖ symDomCls J) := QThm.mp (qandI (qsyl (qsym33_14 J χ φ) (QL.t3_26 _ _))
          (qsyl (qsym33_14 J χ θ) (QL.t3_26 _ _))) (QL.t3_44 _ _ _)               -- [✱33·14] (1)
  have h2 : QThm S (imp (∃̇!ₖ J) (symAll fun x => x ∈ₖ symDomCls J)) :=
    q10_11_21 fun χ => QThm.mp (q11_11 fun φ θ => h1 χ φ θ) (qiffMp (q11_35 _ _))   -- (1).✱11·11·35 [✱10·11·21]
  have hD : QThm S (imp (∃̇!ₖ J) (symDomCls J =ₖ 𝐕ₖ)) := qsyl h2 (qiffMp (qsym24_14 (qkfunDom.1 J)))  -- [✱24·14] (2)
  have c : QThm S (symDomCls J =ₖ symCdomCls J) := qsymEqTrans (QThm.mp q50_21 (qkfunDom.2 J J̆ₖ))
    (qsymEqI (qkfunDom.1 _) (qkfunCdom.1 _) fun _ => qiffTrans (qsym33_13 J̆ₖ _) (qiffTrans
      (q10_11_281 fun θ => qsym31_11 J (Arg.app k θ) _) (qiffSymm (qsym33_131 J _))))
  have put : ∀ {β : Sym V (.cls k)}, QThm S (symDomCls J =ₖ β) → QThm S (imp (∃̇!ₖ J) (β =ₖ 𝐕ₖ)) := fun e =>
    qsyl hD (qiffMp (QThm.mp e ((Arg.isKind (.cls k)).congrL _ _ _)))
  have e := fun β : Sym V (.cls k) => Kind.ext_eqL (Arg.isKind (S := S) (.cls k)) β
  qcomp (qcomp (qsyl hD (qiffMpr ((qrelDom.is qgivenDivers).at (e _))))
      (qsyl (put c) (qiffMpr ((qrelCdom.is qgivenDivers).at (e _)))))             -- (2).✱50·21
    (qsyl (put (qsym33_18 c)) (qiffMpr ((qrelField.is qgivenDivers).at (e _))))

/-- (∃X) . GX from GX, for an extensional G and an X that a predicative function gives. -/
theorem qexOf {G : Sym V k → QF V} (hG : Kind.Ext S (Arg.el k) G) {X : Sym V k}
    (hX : QThm S (symGiven X)) (h : QThm S (G X)) : QThm S (symEx G) := QThm.mp h (Kind.ex_at hG hX)

/-- If X ≠ Y and both are members of α, then ∃̇!(J ⥏ α). -/
theorem qexDivers [Reducibility S] (α : Sym V (.cls k)) {X Y : Sym V k} (hX : QThm S (symGiven X))
    (hY : QThm S (symGiven Y)) (mX : QThm S (X ∈ₖ α)) (mY : QThm S (Y ∈ₖ α)) (h : QThm S (X ≠ₖ Y)) :
    QThm S (∃̇!ₖ 𝐉ₖ ⥏ₖ α) :=
  have a : QThm S (symHolds X (𝐉ₖ ⥏ₖ α) Y) := QThm.mp (qandI (qandI mX (QThm.mp h (qiffMpr (q50_11 hX hY)))) mY)
    (qiffMpr (qsym35_102 α 𝐉ₖ α X Y))                                             -- [✱36·13.✱50·11]
  qexOf (Kind.ext_ex fun θ => qextHoldsL (𝐉ₖ ⥏ₖ α) (Arg.app k θ)) hX (qexOf (qextHoldsR (𝐉ₖ ⥏ₖ α) X) hY a)  -- [✱10·24]

/-- ✱50·34 `⊢ . ∃̇!J ⥏ Cls`. PM's Dem., with Λ and V for things of a kind k: Cls is `QF.symCls` (✱20·03), and that Λ
    and V are members of it is had for each by ✱20·4, where PM has ✱20·41 and ✱22·38. The proof takes a variable y of
    the kind k, which the formula does not show, for ✱24·1 (PM/Star24.lean). -/
theorem q50_34 [Reducibility S] (y : V k.ty) : QThm S (∃̇!ₖ (𝐉ₖ : Sym V (.rel (.cls k) (.cls k))) ⥏ₖ 𝐂𝐥𝐬ₖ) :=
  qexDivers 𝐂𝐥𝐬ₖ qgivenNull qgivenUniv (QThm.mp qgivenNull (qiffMpr (qsym20_4 Λₖ)))
    (QThm.mp qgivenUniv (qiffMpr (qsym20_4 𝐕ₖ))) (qsym24_1 y)                     -- ✱20·41.✱22·38.(✱24·01·02) [✱24·1]

/-- ✱50·35 `⊢ . ∃̇!J ⥏ Rel` [Proof as in ✱50·34] With Λ̇ and V̇ and ✱25·1 for ✱24·1, and with two variables that the
    formula does not show. -/
theorem q50_35 [Reducibility S] (x : V k.ty) (y : V l.ty) :
    QThm S (∃̇!ₖ (𝐉ₖ : Sym V (.rel (.rel k l) (.rel k l))) ⥏ₖ 𝐑𝐞𝐥ₖ) :=
  qexDivers 𝐑𝐞𝐥ₖ qgivenRNull qgivenRUniv (QThm.mp qgivenRNull (qiffMpr (qsym21_4 Λ̇ₖ)))
    (QThm.mp qgivenRUniv (qiffMpr (qsym21_4 𝐕̇ₖ))) (qsym25_1 x y)

/-! ## ✱50·4 to ✱50·47 -/

/-- ✱50·4, lines (1): R | I holds between the same things as R, for any R; -/
theorem qprodIdentR [Reducibility S] (R : Sym V (.rel k l)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (iff (symHolds (Arg.app k φ) (R ❘ₖ 𝐈ₖ) (Arg.app l θ)) (symHolds (Arg.app k φ) R (Arg.app l θ))) :=
  let x := Arg.app (V := V) k φ
  let z := Arg.app (V := V) l θ
  calc symHolds x (R ❘ₖ 𝐈ₖ) z
      ≡ symEx (fun y => QF.and (symHolds x R y) (symHolds y 𝐈ₖ z)) := qsym34_1 R 𝐈ₖ x z  -- ✱34·1
    _ ≡ symEx (fun y => QF.and (symHolds x R y) (y =ₖ z)) :=
        q10_11_281 fun η => qandCongrR _ (q50_1 (Arg.app l η) z)                  -- [✱50·1]
    _ ≡ symHolds x R z := qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _)
        (qexAt (qextHoldsR R x) ((Arg.isKind l).red_p θ))                         -- [✱13·195] (1)
/-- and lines (2): so does I | R. -/
theorem qprodIdentL [Reducibility S] (R : Sym V (.rel k l)) (φ : V k.ty) (θ : V l.ty) :
    QThm S (iff (symHolds (Arg.app k φ) (𝐈ₖ ❘ₖ R) (Arg.app l θ)) (symHolds (Arg.app k φ) R (Arg.app l θ))) :=
  let x := Arg.app (V := V) k φ
  let z := Arg.app (V := V) l θ
  calc symHolds x (𝐈ₖ ❘ₖ R) z
      ≡ symEx (fun y => QF.and (symHolds x 𝐈ₖ y) (symHolds y R z)) := qsym34_1 𝐈ₖ R x z  -- ✱34·1
    _ ≡ symEx (fun y => QF.and (x =ₖ y) (symHolds y R z)) :=
        q10_11_281 fun η => qandCongrL _ (q50_1 x (Arg.app k η))                  -- [✱50·1]
    _ ≡ symHolds x R z := Kind.ex54 (qextHoldsL R z) ((Arg.isKind k).red_p φ)      -- [✱13·195] (2)

/-- ✱50·4 `⊢ . R ❘ I = I ❘ R = R`. PM's Dem., line by line. In the first member I relates things of the kind of R's
    second term, and in the second things of the kind of its first. The second link asserts that some φ! gives R: R
    has that premise, which PM does not print (`not_qthm_star50_4_without_given`). -/
theorem q50_4 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (R ❘ₖ 𝐈ₖ =ₖ 𝐈ₖ ❘ₖ R) (𝐈ₖ ❘ₖ R =ₖ R)) :=
  qandI (qsymEqRI (qgivenRProd _ _) (qgivenRProd _ _) fun φ θ => qiffTrans (qprodIdentR R φ θ)
      (qiffSymm (qprodIdentL R φ θ)))                                             -- (1).(2)
    (qsymEqRI (qgivenRProd _ _) hR (qprodIdentL R))                               -- (2)
/-- R | I = R, from the two links of ✱50·4. -/
theorem qprodIdentREq [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (R ❘ₖ 𝐈ₖ =ₖ R) :=
  QThm.mp (q50_4 hR) ((Arg.isKind (.rel k l)).trans _ _ _)
/-- I | R = R, the second link. -/
theorem qprodIdentLEq [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) : QThm S (𝐈ₖ ❘ₖ R =ₖ R) :=
  QThm.mp (q50_4 hR) (QL.t3_27 _ _)

/-- ✱50·41, line (1): `R | P̆ ⪽ J . ≡ . R ∩̇ P = Λ̇` -/
theorem qdisjointIff [Reducibility S] (R P : Sym V (.rel k l)) :
    QThm S (iff (R ❘ₖ P̆ₖ ⪽ₖ 𝐉ₖ) (R ∩̇ₖ P =ₖ Λ̇ₖ)) :=
  calc (R ❘ₖ P̆ₖ ⪽ₖ 𝐉ₖ)
      ≡ symAll (fun x => symAll fun z => imp (symEx fun y => QF.and (symHolds x R y) (symHolds y P̆ₖ z)) (x ≠ₖ z)) :=
        qiffTrans (qsubDivers _) (q10_11_271 fun _ => q10_11_271 fun _ =>
          QThm.mp (qsym34_1 R P̆ₖ _ _) (QL.t4_84 _ _ _))                          -- ✱34·1.✱50·11
    _ ≡ symAll (fun x => .neg (symEx fun y => QF.and (symHolds x R y) (symHolds y P̆ₖ x))) :=
        q10_11_271 fun φ => qiffSymm (qiffTrans (qsym13_196
            (ψ := fun z => symEx fun y => QF.and (symHolds (Arg.app k φ) R y) (symHolds y P̆ₖ z))
            (Kind.ext_ex fun _ => Kind.ext_and (Kind.ext_const _) (qextHoldsR P̆ₖ _)) ((Arg.isKind k).red_p φ))
          (q10_11_271 fun _ => QThm.mp (qiffNeg (qsym13_16 _ _)) (QL.t4_85 _ _ _)))  -- [✱13·196]
    _ ≡ .neg (symEx fun x => symEx fun y => QF.and (symHolds x R y) (symHolds y P̆ₖ x)) :=
        qiffSymm (q10_252 _)                                                      -- [✱10·252]
    _ ≡ .neg (symEx fun x => symEx fun y => QF.and (symHolds x R y) (symHolds x P y)) :=
        qiffNeg (q10_11_281 fun _ => q10_11_281 fun _ => qandCongrR _ (qsym31_11 P _ _))  -- [✱31·11]
    _ ≡ (R ∩̇ₖ P =ₖ Λ̇ₖ) := qiffTrans (qiffNeg (q10_11_281 fun _ => q10_11_281 fun _ => qiffSymm (qsym23_33 R P _ _)))
        (qsym25_51 (qgivenRInter R P))                                            -- [✱23·33.✱25·51] (1)

/-- ✱50·41 `⊢ : R ❘ P̆ ⪽ J . ≡ . R̆ ❘ P ⪽ J . ≡ . R ∩̇ P = Λ̇`. PM's Dem., line by line; line (1) is `qdisjointIff`.
    The two J are of different types where R and P relate things of two kinds. -/
theorem q50_41 [Reducibility S] (R P : Sym V (.rel k l)) :
    QThm S (QF.and (iff (R ❘ₖ P̆ₖ ⪽ₖ 𝐉ₖ) (R̆ₖ ❘ₖ P ⪽ₖ 𝐉ₖ)) (iff (R̆ₖ ❘ₖ P ⪽ₖ 𝐉ₖ) (R ∩̇ₖ P =ₖ Λ̇ₖ))) :=
  have h2 : QThm S (iff (R ∩̇ₖ P =ₖ Λ̇ₖ) (R̆ₖ ❘ₖ P ⪽ₖ 𝐉ₖ)) :=
    calc (R ∩̇ₖ P =ₖ Λ̇ₖ)
        ≡ (R̆ₖ ∩̇ₖ P̆ₖ =ₖ Λ̇ₖ) := qiffTrans (qiffSymm (qsym31_24 (qgivenRInter R P)))
          (QThm.mp (qsym31_14 R P) ((Arg.isKind (.rel l k)).congrL _ _ _))        -- [✱31·14·24]
      _ ≡ (R̆ₖ ❘ₖ P̆ₖ̆ₖ ⪽ₖ 𝐉ₖ) := qiffSymm (qdisjointIff R̆ₖ P̆ₖ)                     -- [(1) R̆, P̆/R, P]
      _ ≡ (R̆ₖ ❘ₖ P ⪽ₖ 𝐉ₖ) := QThm.mp (qsym34_203 R̆ₖ P) (qextRSubL 𝐉ₖ _ _)         -- [✱34·203] (2)
  qandI (qiffTrans (qdisjointIff R P) h2) (qiffSymm h2)

/-- ✱50·42 `⊢ . I² = I`. PM's Dem., line by line. I² is I ❘ I (✱34·02), so that ✱34·5 is ✱34·1. -/
theorem q50_42 [Reducibility S] : QThm S ((𝐈ₖ : Sym V (.rel k k)) ❘ₖ 𝐈ₖ =ₖ 𝐈ₖ) :=
  qsymEqRI (qgivenRProd _ _) qgivenIdent fun φ θ =>
    let x := Arg.app (V := V) k φ
    let z := Arg.app (V := V) k θ
    calc symHolds x (𝐈ₖ ❘ₖ 𝐈ₖ) z
        ≡ symEx (fun y => QF.and (symHolds x 𝐈ₖ y) (symHolds y 𝐈ₖ z)) := qsym34_1 𝐈ₖ 𝐈ₖ x z  -- ✱34·5
      _ ≡ symEx (fun y => QF.and (symHolds x 𝐈ₖ y) (y =ₖ z)) :=
          q10_11_281 fun η => qandCongrR _ (q50_1 (Arg.app k η) z)                -- [✱50·1]
      _ ≡ symHolds x 𝐈ₖ z := qiffTrans (q10_11_281 fun _ => QL.t4_3 _ _)
          (qexAt (qextHoldsR 𝐈ₖ x) ((Arg.isKind k).red_p θ))                       -- [✱13·195]

/-- ✱50·43 `⊢ : R² ⪽ J . ≡ . R ∩̇ R̆ = Λ̇` [✱50·41 R̆/P] The first member of ✱50·41 is then R ❘ Cnv'R̆ ⪽ J, and
    ✱34·203 makes R² of its relation, which the hint does not name. -/
theorem q50_43 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (iff (R ❘ₖ R ⪽ₖ 𝐉ₖ) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ)) :=
  qiffTrans (qiffSymm (QThm.mp (qsym34_203 R R) (qextRSubL 𝐉ₖ _ _)))
    (QThm.mp (q50_41 R R̆ₖ) (QL.t4_22 _ _ _))                                   -- ✱50·41 R̆/P

/-- ✱50·44 `⊢ : ∃̇!(R ∩̇ I) . ⊃ . ∃̇!(R² ∩̇ I)`. PM's Dem., line by line; the first two lines and the last two are one
    equivalence, used at R and at R². -/
theorem q50_44 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (∃̇!ₖ R ∩̇ₖ 𝐈ₖ) (∃̇!ₖ (R ❘ₖ R) ∩̇ₖ 𝐈ₖ)) :=
  have h : ∀ T : Sym V (.rel k k), QThm S (iff (∃̇!ₖ T ∩̇ₖ 𝐈ₖ) (symEx fun x => symHolds x T x)) := fun T =>
    calc (∃̇!ₖ T ∩̇ₖ 𝐈ₖ)
        ≡ symEx (fun x => symEx fun y => QF.and (symHolds x T y) (x =ₖ y)) := q10_11_281 fun _ => q10_11_281 fun _ =>
          qiffTrans (qsym23_33 T 𝐈ₖ _ _) (qandCongrR _ (q50_1 _ _))                -- ✱23·33.✱50·1
      _ ≡ symEx (fun x => symHolds x T x) := q10_11_281 fun φ => qexSame (qextHoldsR T _) φ  -- [✱13·195]
  calc (∃̇!ₖ R ∩̇ₖ 𝐈ₖ)
      ≡ symEx (fun x => symHolds x R x) := h R
    _ ⊃ symEx (fun x => symHolds x (R ❘ₖ R) x) := q10_11_28 fun φ => qsym34_54 R φ  -- [✱34·54]
    _ ≡ (∃̇!ₖ (R ❘ₖ R) ∩̇ₖ 𝐈ₖ) := qiffSymm (h (R ❘ₖ R))                             -- [✱13·195] [✱23·33.✱50·1]

/-- ✱50·45 `⊢ : R² ⪽ J . ⊃ . R ⪽ J` [✱50·44 . Transp . ✱25·311] With ✱25·51, which the hint does not name. -/
theorem q50_45 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (imp (R ❘ₖ R ⪽ₖ 𝐉ₖ) (R ⪽ₖ 𝐉ₖ)) :=
  have t : ∀ T : Sym V (.rel k k), QThm S (iff (T ⪽ₖ 𝐉ₖ) (.neg (∃̇!ₖ T ∩̇ₖ 𝐈ₖ))) := fun T =>
    qiffTrans (qsym25_311 T 𝐈ₖ) (qiffSymm (qsym25_51 (qgivenRInter T 𝐈ₖ)))          -- ✱25·311
  qsyl (qiffMp (t _)) (qsyl (QThm.mp (q50_44 R) (QL.t2_16 _ _)) (qiffMpr (t R)))    -- ✱50·44.Transp

/-- ✱50·46 `⊢ : R ∩̇ R̆ = Λ̇ . ⊃ . R ⪽ J` [✱50·43·45] -/
theorem q50_46 [Reducibility S] (R : Sym V (.rel k k)) : QThm S (imp (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ) (R ⪽ₖ 𝐉ₖ)) :=
  qsyl (qiffMpr (q50_43 R)) (q50_45 R)                                            -- ✱50·43·45

/-- ✱50·47 `⊢ :. R² ⪽ R . ⊃ : R ⪽ J . ≡ . R² ⪽ J . ≡ . R ∩̇ R̆ = Λ̇`. PM's Dem., line by line. -/
theorem q50_47 [Reducibility S] (R : Sym V (.rel k k)) :
    QThm S (imp (R ❘ₖ R ⪽ₖ R) (QF.and (iff (R ⪽ₖ 𝐉ₖ) (R ❘ₖ R ⪽ₖ 𝐉ₖ)) (iff (R ❘ₖ R ⪽ₖ 𝐉ₖ) (R ∩̇ₖ R̆ₖ =ₖ Λ̇ₖ)))) :=
  qcomp (qcomp (QThm.mp (qsym23_44 (R ❘ₖ R) R 𝐉ₖ) (QL.t3_3 _ _ _))                 -- ✱23·44 (1)
    (qput (q50_45 R))) (qput (q50_43 R))                                          -- (1).✱50·45·43

/-! ## ✱50·5 to ✱50·59 -/

/-- ✱13·193: ψx . x = y . ≡ . ψy . x = y, for an extensional ψ. -/
theorem qsym13_193 {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) (x y : Sym V k) :
    QThm S (iff (QF.and (ψ x) (x =ₖ y)) (QF.and (ψ y) (x =ₖ y))) :=
  qiffTrans (QL.t4_3 _ _) (qiffTrans (QThm.mp (hψ x y) (qiffMp (QL.t5_32 _ _ _))) (QL.t4_3 _ _))

/-- ✱50·5, line (1): α ↿ I and I ↾ α hold between the same things. -/
theorem qlimIdentAt [Reducibility S] (α : Sym V (.cls k)) (φ θ : V k.ty) :
    QThm S (iff (symHolds (Arg.app k φ) (α ↿ₖ 𝐈ₖ) (Arg.app k θ)) (symHolds (Arg.app k φ) (𝐈ₖ ↾ₖ α) (Arg.app k θ))) :=
  let x := Arg.app (V := V) k φ
  let y := Arg.app (V := V) k θ
  calc symHolds x (α ↿ₖ 𝐈ₖ) y
      ≡ QF.and (x ∈ₖ α) (symHolds x 𝐈ₖ y) := qsym35_1 α 𝐈ₖ x y                    -- ✱35·1
    _ ≡ QF.and (x ∈ₖ α) (x =ₖ y) := qandCongrR _ (q50_1 x y)                      -- [✱50·1]
    _ ≡ QF.and (y ∈ₖ α) (x =ₖ y) := qsym13_193 (qextMem α) x y                    -- [✱13·193]
    _ ≡ QF.and (symHolds x 𝐈ₖ y) (y ∈ₖ α) := qiffTrans (qandCongrR _ (qiffSymm (q50_1 x y))) (QL.t4_3 _ _)  -- [✱50·1]
    _ ≡ symHolds x (𝐈ₖ ↾ₖ α) y := qiffSymm (qsym35_101 𝐈ₖ α x y)                  -- [✱35·101] (1)
/-- α ↿ I = I ↾ α, the first link of ✱50·5. -/
theorem qlimIdent [Reducibility S] (α : Sym V (.cls k)) : QThm S (α ↿ₖ 𝐈ₖ =ₖ 𝐈ₖ ↾ₖ α) :=
  qsymEqRI (qgivenLimDom α 𝐈ₖ) (qgivenLimCdom 𝐈ₖ α) (qlimIdentAt α)
/-- α ↿ I = α ↿ I ↾ α, line (2) of ✱50·5. -/
theorem qlimIdentBoth [Reducibility S] (α : Sym V (.cls k)) : QThm S (α ↿ₖ 𝐈ₖ =ₖ symLimBoth α 𝐈ₖ α) :=
  have g := qgivenLimDom (S := S) α 𝐈ₖ
  qsymEqTrans (qsymEqRI g (qgivenRInter (α ↿ₖ 𝐈ₖ) (𝐈ₖ ↾ₖ α)) fun φ θ => qiffSymm (qiffTrans (qsym23_33 _ _ _ _)
      (qiffTrans (qandCongrR _ (qiffSymm (qlimIdentAt α φ θ))) (qiffSymm (QL.t4_24 _)))))  -- (1).✱23·5
    (qsymEqSymm (qsym35_11 α 𝐈ₖ α))                                               -- [✱35·11] (2)

/-- ✱50·5 `⊢ . α ↿ I = I ↾ α = α ↿ I ↾ α`. PM's Dem., line by line, with ✱4·24 at x and y for ✱23·5. The Dem. has α ↿
    I for the first member of (2), and I ↾ α is put for it by (1). -/
theorem q50_5 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (QF.and (α ↿ₖ 𝐈ₖ =ₖ 𝐈ₖ ↾ₖ α) (𝐈ₖ ↾ₖ α =ₖ symLimBoth α 𝐈ₖ α)) :=
  qandI (qlimIdent α) (qsymEqTrans (qsymEqSymm (qlimIdent α)) (qlimIdentBoth α))    -- (1).(2)

/-- ✱50·51 as an identity of relations: the converse of α ↿ I is α ↿ I. -/
theorem qconvLimIdent [Reducibility S] (α : Sym V (.cls k)) : QThm S ((α ↿ₖ 𝐈ₖ)̆ₖ =ₖ α ↿ₖ 𝐈ₖ) :=
  qsymEqTrans (qsym35_51 α 𝐈ₖ) (qsymEqTrans (QThm.mp (qsymEqSymm q50_2) (Double.symLimCdom.2.1 𝐈ₖ̆ₖ 𝐈ₖ α))
    (qsymEqSymm (qlimIdent α)))                                                   -- ✱35·51.✱50·2·5

/-- ✱50·51 `⊢ . Cnv'(α ↿ I) = α ↿ I` [✱35·51 . ✱50·2·5] -/
theorem q50_51 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (symDesc (𝐂𝐧𝐯ₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun R => R =ₖ α ↿ₖ 𝐈ₖ) :=
  (qrelCnv.is (qgivenLimDom α 𝐈ₖ)).eqL .id (qconvLimIdent α)

/-- ✱50·52 for the classes: D'(α ↿ I) = α and ᗡ'(α ↿ I) = α, for an α that a predicative function gives. -/
theorem qdomLimIdent [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (symDomCls (α ↿ₖ 𝐈ₖ) =ₖ α) ∧ QThm S (symCdomCls (α ↿ₖ 𝐈ₖ) =ₖ α) :=
  have v : ∀ {β : Sym V (.cls k)}, QThm S (β =ₖ 𝐕ₖ) → QThm S (α ∩ₖ β =ₖ α) := fun {β} e =>
    qsymEqTrans (qsymEqI (qgivenInter _ _) (qgivenInter _ _) fun φ => qiffTrans (qsym22_33 α β _) (qiffTrans
      (qandCongrR _ (QThm.mp e (qextMemCls (Arg.app k φ) β 𝐕ₖ))) (qiffSymm (qsym22_33 α 𝐕ₖ _))))
      (qsym24_26 hα)                                                              -- [✱50·31] [✱24·26]
  ⟨qsymEqTrans (qsym35_61 α 𝐈ₖ) (v qdomIdent.1),                                   -- ✱35·61 (1)
    qsymEqTrans (QThm.mp (qlimIdent α) (qkfunCdom.2 _ _)) (qsymEqTrans (qsym35_64 𝐈ₖ α) (v qdomIdent.2))⟩
                                                                                  -- Similarly (2)

/-- ✱50·52 `⊢ . D'(α ↿ I) = ᗡ'(α ↿ I) = C'(α ↿ I) = α`. PM's Dem. for the classes (`qdomLimIdent`), with ✱35·64 for
    the line "Similarly"; the classes are then put for the descriptions. The last link asserts that some φ! gives α: α
    has that premise, which PM does not print (`not_qthm_star50_52_without_given`; the first two links hold for any α,
    `check_star50_52_first_links`). -/
theorem q50_52 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (QF.and (QF.and
      (symDesc (𝐃ₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun β => symDesc (ᗡₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun γ => β =ₖ γ)
      (symDesc (ᗡₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun β => symDesc (𝐂ₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun γ => β =ₖ γ))
      (symDesc (𝐂ₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun β => β =ₖ α)) :=
  have g := qgivenLimDom (S := S) α 𝐈ₖ
  have h1 := (qdomLimIdent hα).1
  have h2 := (qdomLimIdent hα).2
  have c : QThm S (symDomCls (α ↿ₖ 𝐈ₖ) =ₖ symCdomCls (α ↿ₖ 𝐈ₖ)) := qsymEqTrans h1 (qsymEqSymm h2)
  have f : QThm S (symDomCls (α ↿ₖ 𝐈ₖ) =ₖ symFldCls (α ↿ₖ 𝐈ₖ)) := qsym33_18 c       -- (1).(2).✱33·18
  qandI (qandI ((qrelDom.is g).eq (qrelCdom.is g) .id .id c)
      ((qrelCdom.is g).eq (qrelField.is g) .id .id (qsymEqTrans (qsymEqSymm c) f)))
    ((qrelField.is g).eqL .id (qsymEqTrans (qsymEqSymm f) h1))

/-- ✱50·53 `⊢ . α ↿ I ↾ β = (α ∩ β) ↿ I = I ↾ (α ∩ β)`. PM's Dem., line by line. -/
theorem q50_53 [Reducibility S] (α β : Sym V (.cls k)) :
    QThm S (QF.and (symLimBoth α 𝐈ₖ β =ₖ (α ∩ₖ β) ↿ₖ 𝐈ₖ) ((α ∩ₖ β) ↿ₖ 𝐈ₖ =ₖ 𝐈ₖ ↾ₖ (α ∩ₖ β))) :=
  qandI (qsymEqTrans (qsym35_21 α 𝐈ₖ β) (qsymEqTrans                               -- ✱35·21
      (QThm.mp (qsymEqSymm (qlimIdent β)) (Double.symLimDom.2.2 α _ _))           -- .✱50·5
      (qsym35_32 α β 𝐈ₖ)))                                                        -- [✱35·32] (1)
    (qlimIdent (α ∩ₖ β))                                                          -- (1).✱50·5

/-- ✱50·54 `⊢ . (α ↿ I)² = α ↿ I`. PM's Dem., line by line. Its second line cites ✱35·12, which is about ∩̇; the law
    for the relative product is ✱35·26, and that is used. -/
theorem q50_54 [Reducibility S] (α : Sym V (.cls k)) : QThm S ((α ↿ₖ 𝐈ₖ) ❘ₖ (α ↿ₖ 𝐈ₖ) =ₖ α ↿ₖ 𝐈ₖ) :=
  have p : ∀ {P Q : Sym V (.rel k k)}, QThm S (P =ₖ Q) → QThm S (symLimBoth α P α =ₖ symLimBoth α Q α) := fun {P Q} e =>
    qsymEqRI (qgivenLimBoth α P α) (qgivenLimBoth α Q α) fun _ _ => qiffTrans (qsym35_102 α P α _ _) (qiffTrans
      (qandCongrL _ (qandCongrR _ (QThm.mp e (qextHoldsAny _ _ P Q)))) (qiffSymm (qsym35_102 α Q α _ _)))
  qsymEqTrans (qprodPutR _ (qlimIdent α)) (qsymEqTrans                            -- ✱50·5
    (qsym35_26 α 𝐈ₖ 𝐈ₖ α) (qsymEqTrans                                            -- [✱35·12], ✱35·26 being meant
    (p q50_42)                                                                    -- [✱50·42]
    (qsymEqSymm (qlimIdentBoth α))))                                              -- [✱50·5]

/-- ✱50·55 `⊢ : α ∩ β = Λ . ≡ . α ↑ β ⪽ J`. PM's Dem., line by line. -/
theorem q50_55 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (iff (α ∩ₖ β =ₖ Λₖ) (α ⇡ₖ β ⪽ₖ 𝐉ₖ)) :=
  calc (α ∩ₖ β =ₖ Λₖ)
      ≡ symAll (fun x => symAll fun y => imp (QF.and (x ∈ₖ α) (y ∈ₖ β)) (symHolds x 𝐉ₖ y)) :=
        qiffTrans (qsym24_37 α β) (q10_11_271 fun φ => q10_11_271 fun θ =>
          QThm.mp (qiffSymm (qdiversAt φ θ)) (QL.t4_85 _ _ _))                    -- ✱24·37.✱50·11
    _ ≡ (α ⇡ₖ β ⪽ₖ 𝐉ₖ) := q10_11_271 fun _ => q10_11_271 fun _ =>
        QThm.mp (qiffSymm (qsym35_103 α β _ _)) (QL.t4_84 _ _ _)                  -- [✱35·103]

/-- ∸J = I, by ✱23·8 for I. -/
theorem qcomplDivers [Reducibility S] : QThm S (∸ₖ(𝐉ₖ : Sym V (.rel k k)) =ₖ 𝐈ₖ) := qsym23_8 qgivenIdent

/-- ✱50·56 `⊢ : ∃!(α ∩ β) . ≡ . ∃̇!{(α ↑ β) ∩̇ I}`. PM's Dem., line by line. For ✱23·831 the identity ∸J = I is used,
    which is ✱23·8 for I. -/
theorem q50_56 [Reducibility S] (α β : Sym V (.cls k)) : QThm S (iff (∃!ₖ α ∩ₖ β) (∃̇!ₖ (α ⇡ₖ β) ∩̇ₖ 𝐈ₖ)) :=
  calc (∃!ₖ α ∩ₖ β)
      ≡ .neg (α ⇡ₖ β ⪽ₖ 𝐉ₖ) := qiffTrans (QThm.mp (qgivenInter α β) (qsym24_54Under (QL.t2_08 _)))
        (qiffNeg (q50_55 α β))                                                    -- ✱50·55.Transp.✱24·54
    _ ≡ (∃̇!ₖ (α ⇡ₖ β) ∩̇ₖ ∸ₖ𝐉ₖ) := qsym25_55 _ _                                   -- [✱25·55]
    _ ≡ (∃̇!ₖ (α ⇡ₖ β) ∩̇ₖ 𝐈ₖ) := q10_11_281 fun _ => q10_11_281 fun _ => qiffTrans (qsym23_33 _ _ _ _) (qiffTrans
        (qandCongrR _ (QThm.mp qcomplDivers (qextHoldsAny _ _ _ _))) (qiffSymm (qsym23_33 _ _ _ _)))
                                                                                  -- [✱23·831.(✱50·02)]

/-- P = Q gives P ∩̇ R = Q ∩̇ R: ✱23·481's analogue. -/
theorem qinterPutL [Reducibility S] {P Q : Sym V (.rel k l)} (h : QThm S (P =ₖ Q)) (R : Sym V (.rel k l)) :
    QThm S (P ∩̇ₖ R =ₖ Q ∩̇ₖ R) :=
  qsymEqRI (qgivenRInter _ _) (qgivenRInter _ _) fun _ _ => qiffTrans (qsym23_33 _ _ _ _) (qiffTrans
    (qandCongrL _ (QThm.mp h (qextHoldsAny _ _ P Q))) (qiffSymm (qsym23_33 _ _ _ _)))

/-- ✱50·57 `⊢ . I ∩̇ α ↿ R = I ∩̇ R ↾ α = I ∩̇ α ↿ R ↾ α`. PM's Dem., line by line. -/
theorem q50_57 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k k)) :
    QThm S (QF.and (𝐈ₖ ∩̇ₖ (α ↿ₖ R) =ₖ 𝐈ₖ ∩̇ₖ (R ↾ₖ α)) (𝐈ₖ ∩̇ₖ (R ↾ₖ α) =ₖ 𝐈ₖ ∩̇ₖ symLimBoth α R α)) :=
  have a : QThm S (𝐈ₖ ∩̇ₖ (α ↿ₖ R) =ₖ (𝐈ₖ ↾ₖ α) ∩̇ₖ R) :=
    qsymEqTrans (qsym35_16 α 𝐈ₖ R) (qinterPutL (qlimIdent α) R)                    -- ✱35·16 [✱50·5]
  have b : QThm S ((𝐈ₖ ↾ₖ α) ∩̇ₖ R =ₖ 𝐈ₖ ∩̇ₖ (R ↾ₖ α)) := qsym35_17 𝐈ₖ R α           -- [✱35·17] (1)
  have c : QThm S ((𝐈ₖ ↾ₖ α) ∩̇ₖ R =ₖ symLimBoth α 𝐈ₖ α ∩̇ₖ R) :=
    qinterPutL (qsymEqTrans (qsymEqSymm (qlimIdent α)) (qlimIdentBoth α)) R        -- [✱50·5]
  have d : QThm S (symLimBoth α 𝐈ₖ α ∩̇ₖ R =ₖ 𝐈ₖ ∩̇ₖ symLimBoth α R α) :=
    qsymEqTrans (qinterPutL (qsym35_21 α 𝐈ₖ α) R) (qsymEqTrans (qsymEqSymm (qsym35_16 α (𝐈ₖ ↾ₖ α) R))
      (qsymEqTrans (qsym35_17 𝐈ₖ (α ↿ₖ R) α) (qsymEqRI (qgivenRInter _ _) (qgivenRInter _ _) fun _ _ =>
        qiffTrans (qsym23_33 _ _ _ _) (qiffTrans (qandCongrR _ (qiffTrans (qsym35_101 _ α _ _) (qiffTrans
          (qandCongrL _ (qsym35_1 α R _ _)) (qiffSymm (qsym35_102 α R α _ _))))) (qiffSymm (qsym23_33 _ _ _ _))))))
                                                                                  -- [✱35·16·17·21] (2)
  qandI (qsymEqTrans a b) (qsymEqTrans (qsymEqSymm b) (qsymEqTrans c d))            -- (1).(2)

/-- I ∩̇ P = Λ̇ . ≡ . P ⪽ J, for a P that a predicative function gives: ✱50·41 with I for R, by ✱50·2·4. -/
theorem qdisjointIdent [Reducibility S] {P : Sym V (.rel k k)} (hP : QThm S (symGiven P)) :
    QThm S (iff (𝐈ₖ ∩̇ₖ P =ₖ Λ̇ₖ) (P ⪽ₖ 𝐉ₖ)) :=
  qiffTrans (qiffSymm (QThm.mp (q50_41 𝐈ₖ P) (QL.t3_27 _ _)))
    (QThm.mp (qsymEqTrans (qprodPutL (qsymEqSymm q50_2) P) (qprodIdentLEq hP)) (qextRSubL 𝐉ₖ _ _))

/-- ✱50·58 `⊢ : α ↿ R ⪽ J . ≡ . R ↾ α ⪽ J . ≡ . α ↿ R ↾ α ⪽ J`. PM's Dem.: ✱50·41 is used with I for R, where Ĭ ❘ P is
    P by ✱50·2 and ✱50·4, which the Dem. does not name (`qdisjointIdent`). -/
theorem q50_58 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k k)) :
    QThm S (QF.and (iff (α ↿ₖ R ⪽ₖ 𝐉ₖ) (R ↾ₖ α ⪽ₖ 𝐉ₖ)) (iff (R ↾ₖ α ⪽ₖ 𝐉ₖ) (symLimBoth α R α ⪽ₖ 𝐉ₖ))) :=
  have p : ∀ {P Q : Sym V (.rel k k)}, QThm S (symGiven P) → QThm S (symGiven Q) → QThm S (𝐈ₖ ∩̇ₖ P =ₖ 𝐈ₖ ∩̇ₖ Q) →
      QThm S (iff (P ⪽ₖ 𝐉ₖ) (Q ⪽ₖ 𝐉ₖ)) := fun hP hQ e =>
    qiffTrans (qiffSymm (qdisjointIdent hP)) (qiffTrans (QThm.mp e ((Arg.isKind (.rel k k)).congrL _ _ _))
      (qdisjointIdent hQ))                                                        -- (1).✱50·41
  have h := q50_57 (S := S) α R                                                   -- ✱50·57 (1)
  qandI (p (qgivenLimDom α R) (qgivenLimCdom R α) (QThm.mp h (QL.t3_26 _ _)))
    (p (qgivenLimCdom R α) (qgivenLimBoth α R α) (QThm.mp h (QL.t3_27 _ _)))

/-- ✱50·59 `⊢ . (I ↾ α)''β = α ∩ β`. PM's Dem., line by line. Some φ! gives α ∩ β, so nothing is asked of α or β. -/
theorem q50_59 [Reducibility S] (α β : Sym V (.cls k)) : QThm S ((𝐈ₖ ↾ₖ α) ʻʻₖ β =ₖ α ∩ₖ β) :=
  qsymEqTrans (qsym37_412 𝐈ₖ α β) (q50_16 (qgivenInter α β))                       -- ✱37·412 [✱50·16]

/-! ## ✱50·6 to ✱50·65 -/

/-- ✱50·6 `⊢ . R ❘ (I ↾ α) = R ↾ α`. PM's Dem.; for its second line the first link of ✱50·4 is used between the things
    related (`qprodIdentR`), so that nothing is asked of R. -/
theorem q50_6 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) : QThm S (R ❘ₖ (𝐈ₖ ↾ₖ α) =ₖ R ↾ₖ α) :=
  qsymEqTrans (qsym35_23 R 𝐈ₖ α)                                                   -- ✱35·23
    (qsymEqRI (qgivenLimCdom _ α) (qgivenLimCdom R α) fun φ θ => qiffTrans (qsym35_101 _ α _ _) (qiffTrans
      (qandCongrL _ (qprodIdentR R φ θ)) (qiffSymm (qsym35_101 R α _ _))))        -- [✱50·4]

/-- ✱50·61 `⊢ . I ↾ α ❘ R = α ↿ R`. PM's Dem., line by line. -/
theorem q50_61 [Reducibility S] (α : Sym V (.cls k)) (R : Sym V (.rel k l)) : QThm S ((𝐈ₖ ↾ₖ α) ❘ₖ R =ₖ α ↿ₖ R) :=
  qsymEqTrans (qsym35_354 𝐈ₖ α R) (qprodIdentLEq (qgivenLimDom α R))              -- ✱35·354 [✱50·4]

/-- A proposition about D'R or ᗡ'R asserts that a predicative function gives R. So for an extensional G and C, if G{F(R)}
    implies C(R) for each R that one gives, then G(A'R) implies C(R) for any R, where A belongs to F, as D and ᗡ do. -/
theorem qdomHyp [Reducibility S] {A : Sym V (.rel m (.rel k l))} {F : Sym V (.rel k l) → Sym V m} (hA : KRel S A F)
    {G : Sym V m → QF V} (hG : Kind.Ext S (Arg.el m) G) {C : Sym V (.rel k l) → QF V}
    (hC : Kind.Ext S (Arg.el (.rel k l)) C)
    (h : ∀ {R : Sym V (.rel k l)}, QThm S (symGiven R) → QThm S (imp (G (F R)) (C R))) (R : Sym V (.rel k l)) :
    QThm S (imp (symDesc (A ʻₖ R) G) (C R)) :=
  qimpMpH (QL.t2_08 _) (qsyl (qsyl (Kind.descE _) (qfnGiven A R)) (qgivenImp
    (G := fun R => imp (symDesc (A ʻₖ R) G) (C R)) (Kind.ext_imp (qextDescCond (fun X R => symHolds X A R)
      (fun X => qextHoldsR A X) G) hC) (fun φ => have g := (Arg.isKind (S := S) (.rel k l)).red_p φ
        qsyl (qiffMp ((hA.is g).at hG)) (h g)) R))
/-- A | R = R is extensional in R, -/
theorem qextProdSelfR [Reducibility S] (A : Sym V (.rel k k)) :
    Kind.Ext S (Arg.el (.rel k l)) fun R => A ❘ₖ R =ₖ R := fun R T =>
  have hK := Arg.isKind (S := S) (.rel k l)
  qimpIffTrans (qsyl (Double.symRProd.2.2 A R T) (hK.congrL _ _ _)) (hK.congrR _ _ _)
/-- and so is R | A = R. -/
theorem qextProdSelfL [Reducibility S] (A : Sym V (.rel l l)) :
    Kind.Ext S (Arg.el (.rel k l)) fun R => R ❘ₖ A =ₖ R := fun R T =>
  have hK := Arg.isKind (S := S) (.rel k l)
  qimpIffTrans (qsyl (Double.symRProd.2.1 R T A) (hK.congrL _ _ _)) (hK.congrR _ _ _)

/-- ✱50·62 for the class that ᗡ'R is. -/
theorem qlimCdomHyp [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls l)) :
    QThm S (imp (symCdomCls R ⊂ₖ α) (R ❘ₖ (𝐈ₖ ↾ₖ α) =ₖ R)) :=
  qsyl (qsym35_452 hR α) (qiffMpr (QThm.mp (q50_6 R α) ((Arg.isKind (.rel k l)).congrL _ _ _)))
/-- ✱50·63 for the class that D'R is. -/
theorem qlimDomHyp [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) (α : Sym V (.cls k)) :
    QThm S (imp (symDomCls R ⊂ₖ α) ((𝐈ₖ ↾ₖ α) ❘ₖ R =ₖ R)) :=
  qsyl (qsym35_451 hR α) (qiffMpr (QThm.mp (q50_61 α R) ((Arg.isKind (.rel k l)).congrL _ _ _)))

/-- ✱50·62 `⊢ : ᗡ'R ⊂ α . ⊃ . R ❘ (I ↾ α) = R` [✱50·6 . ✱35·452] R is any Lean function: the hypothesis asserts that
    some φ! gives it (`qdomHyp`). -/
theorem q50_62 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => γ ⊂ₖ α) (R ❘ₖ (𝐈ₖ ↾ₖ α) =ₖ R)) :=
  qdomHyp qrelCdom (qextSubL α) (qextProdSelfL _) (fun hR => qlimCdomHyp hR α) R    -- ✱50·6.✱35·452

/-- ✱50·63 `⊢ : D'R ⊂ α . ⊃ . I ↾ α ❘ R = R` [✱50·61 . ✱35·451] R is as in ✱50·62. -/
theorem q50_63 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ α) ((𝐈ₖ ↾ₖ α) ❘ₖ R =ₖ R)) :=
  qdomHyp qrelDom (qextSubL α) (qextProdSelfR _) (fun hR => qlimDomHyp hR α) R      -- ✱50·61.✱35·451

/-- I ↾ γ as a function of γ. -/
theorem qkfunLimIdent [Reducibility S] : KFun S fun γ : Sym V (.cls k) => (𝐈ₖ : Sym V (.rel k k)) ↾ₖ γ :=
  ⟨qgivenLimCdom 𝐈ₖ, Double.symLimCdom.2.2 𝐈ₖ⟩
/-- R | (I ↾ γ) of identical γ, -/
theorem qmapProdLimR [Reducibility S] (R : Sym V (.rel k l)) :
    KMap S fun γ : Sym V (.cls l) => R ❘ₖ (𝐈ₖ ↾ₖ γ) := KMap.comp (Double.symRProd.2.2 R) qkfunLimIdent.2
/-- and (I ↾ γ) | R. -/
theorem qmapProdLimL [Reducibility S] (R : Sym V (.rel k l)) :
    KMap S fun γ : Sym V (.cls k) => (𝐈ₖ ↾ₖ γ) ❘ₖ R :=
  KMap.comp (fun P Q => Double.symRProd.2.1 P Q R) qkfunLimIdent.2

/-- R | (I ↾ C'R) = R and (I ↾ C'R) | R = R, for the class that C'R is. -/
theorem qlimField [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (R ❘ₖ (𝐈ₖ ↾ₖ symFldCls R) =ₖ R) ∧ QThm S ((𝐈ₖ ↾ₖ symFldCls R) ❘ₖ R =ₖ R) :=
  ⟨QThm.mp (QThm.mp (qsym33_161 R) (QL.t3_27 _ _)) (qlimCdomHyp hR _),
    QThm.mp (QThm.mp (qsym33_161 R) (QL.t3_26 _ _)) (qlimDomHyp hR _)⟩

/-- ✱50·64 `⊢ . R ❘ (I ↾ ᗡ'R) = R ❘ (I ↾ C'R) = R` [✱50·62 . ✱22·42 . ✱33·161] R relates things of one kind, as C'R
    asks. It has the premise that some φ! gives it, which PM does not print (`not_qthm_star50_64_without_given`). -/
theorem q50_64 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => R ❘ₖ (𝐈ₖ ↾ₖ α) =ₖ R ❘ₖ (𝐈ₖ ↾ₖ β))
      (symDesc (𝐂ₖ ʻₖ R) fun β => R ❘ₖ (𝐈ₖ ↾ₖ β) =ₖ R)) :=
  have a : QThm S (R ❘ₖ (𝐈ₖ ↾ₖ symCdomCls R) =ₖ R) := QThm.mp (qsym22_42 _) (qlimCdomHyp hR _)  -- ✱50·62.✱22·42
  have b := (qlimField hR).1                                                      -- ✱50·62.✱33·161
  qandI ((qrelCdom.is hR).eq (qrelField.is hR) (qmapProdLimR R) (qmapProdLimR R) (qsymEqTrans a (qsymEqSymm b)))
    ((qrelField.is hR).eqL (qmapProdLimR R) b)

/-- ✱50·65 `⊢ . I ↾ (D'R) ❘ R = I ↾ (C'R) ❘ R = R` [✱50·63 . ✱22·42 . ✱33·161] R is as in ✱50·64
    (`not_qthm_star50_65_without_given`). -/
theorem q50_65 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => (𝐈ₖ ↾ₖ α) ❘ₖ R =ₖ (𝐈ₖ ↾ₖ β) ❘ₖ R)
      (symDesc (𝐂ₖ ʻₖ R) fun β => (𝐈ₖ ↾ₖ β) ❘ₖ R =ₖ R)) :=
  have a : QThm S ((𝐈ₖ ↾ₖ symDomCls R) ❘ₖ R =ₖ R) := QThm.mp (qsym22_42 _) (qlimDomHyp hR _)  -- ✱50·63.✱22·42
  have b := (qlimField hR).2                                                      -- ✱50·63.✱33·161
  qandI ((qrelDom.is hR).eq (qrelField.is hR) (qmapProdLimL R) (qmapProdLimL R) (qsymEqTrans a (qsymEqSymm b)))
    ((qrelField.is hR).eqL (qmapProdLimL R) b)

/-! ## ✱50·7 to ✱50·761 -/

/-- ✱50·7 `⊢ : ᗡ'R ⊂ α . ⊃ . R❘'I ↾ α = R` [✱50·62 . ✱43·11] -/
theorem q50_7 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls l)) :
    QThm S (imp (symDesc (ᗡₖ ʻₖ R) fun γ => γ ⊂ₖ α) (symDesc (symProdL R ʻₖ (𝐈ₖ ↾ₖ α)) fun T => T =ₖ R)) :=
  qsyl (q50_62 R α) (qiffMpr (KIs.at (q43_11 R (qgivenLimCdom 𝐈ₖ α))
    (Kind.ext_eqL (Arg.isKind (.rel k l)) R)))                                    -- ✱50·62.✱43·11

/-- ✱50·71 `⊢ : D'R ⊂ α . ⊃ . ❘R'I ↾ α = R` [✱50·63 . ✱43·111] -/
theorem q50_71 [Reducibility S] (R : Sym V (.rel k l)) (α : Sym V (.cls k)) :
    QThm S (imp (symDesc (𝐃ₖ ʻₖ R) fun γ => γ ⊂ₖ α) (symDesc (symProdR R ʻₖ (𝐈ₖ ↾ₖ α)) fun T => T =ₖ R)) :=
  qsyl (q50_63 R α) (qiffMpr (KIs.at (q43_111 R (qgivenLimCdom 𝐈ₖ α))
    (Kind.ext_eqL (Arg.isKind (.rel k l)) R)))                                    -- ✱50·63.✱43·111

/-- ✱50·72 `⊢ . R❘'(I ↾ C'R) = ❘R'(I ↾ C'R) = R` [✱50·7·71] In R❘'(I ↾ C'R) the description C'R has the scope x{R❘}(I
    ↾ C'R), by ✱30·02. The proof uses ✱50·62 and ✱50·63 for the class that C'R is, with ✱33·161, and not ✱50·7 and
    ✱50·71, whose last step is made by ✱43·11 and ✱43·111 at the two relations. R is as in ✱50·64
    (`not_qthm_star50_72_without_given`). -/
theorem q50_72 [Reducibility S] {R : Sym V (.rel k k)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and
      (symDesc (symFnVia (symProdL R) (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun T =>
        symDesc (symFnVia (symProdR R) (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun U => T =ₖ U)
      (symDesc (symFnVia (symProdR R) (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun U => U =ₖ R)) :=
  have a : KIs S (symFnVia (symProdL R) (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) (R ❘ₖ (𝐈ₖ ↾ₖ symFldCls R)) :=
    (qrelProdL R).via qkfunLimIdent (qrelField.is hR)
  have b : KIs S (symFnVia (symProdR R) (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) ((𝐈ₖ ↾ₖ symFldCls R) ❘ₖ R) :=
    (qrelProdR R).via qkfunLimIdent (qrelField.is hR)
  have h := qlimField hR
  qandI (a.eq b .id .id (qsymEqTrans h.1 (qsymEqSymm h.2))) (b.eqL .id h.2)

/-- ✱50·73 `⊢ . R❘'I = ❘R'I = R` [✱50·4 . ✱43·11·111] R has the premise of ✱50·4 (`not_qthm_star50_73_without_given`).
    -/
theorem q50_73 [Reducibility S] {R : Sym V (.rel k l)} (hR : QThm S (symGiven R)) :
    QThm S (QF.and (symDesc (symProdL R ʻₖ 𝐈ₖ) fun T => symDesc (symProdR R ʻₖ 𝐈ₖ) fun U => T =ₖ U)
      (symDesc (symProdR R ʻₖ 𝐈ₖ) fun U => U =ₖ R)) :=
  have a : KIs S (symProdL R ʻₖ 𝐈ₖ) (R ❘ₖ 𝐈ₖ) := q43_11 R qgivenIdent                -- ✱43·11
  have b : KIs S (symProdR R ʻₖ 𝐈ₖ) (𝐈ₖ ❘ₖ R) := q43_111 R qgivenIdent               -- ·111
  have h := q50_4 hR                                                              -- ✱50·4
  qandI (a.eq b .id .id (QThm.mp h (QL.t3_26 _ _))) (b.eqL .id (QThm.mp h (QL.t3_27 _ _)))

/-- ✱50·74 `⊢ . R ‖ I = R❘`. PM's Dem.: the relations R ‖ I and R❘ belong to R ❘ Q ❘ I and to R ❘ Q as functions of Q,
    and ✱30·41 is used in the form of `KRel.eqOf`. -/
theorem q50_74 [Reducibility S] (R : Sym V (.rel k l)) : QThm S (R ‖ₖ (𝐈ₖ : Sym V (.rel m m)) =ₖ symProdL R) :=
  (qrelPar R 𝐈ₖ).eqOf (qrelProdL R) (qgivenRProd _ _) (qgivenProdL R) fun θ =>
    qprodIdentREq (qgivenRProd R (Arg.app (.rel l m) θ))                          -- ✱43·112 [✱50·4] [✱43·11] (1).✱30·41

/-- ✱50·75 `⊢ . I ‖ R = ❘R` [Proof as in ✱50·74] -/
theorem q50_75 [Reducibility S] (R : Sym V (.rel l m)) : QThm S ((𝐈ₖ : Sym V (.rel k k)) ‖ₖ R =ₖ symProdR R) :=
  (qrelPar 𝐈ₖ R).eqOf (qrelProdR R) (qgivenRProd _ _) (qgivenProdR R) fun θ =>
    qprodPutL (qprodIdentLEq ((Arg.isKind (.rel k l)).red_p θ)) R

/-- ✱50·76 `⊢ : P❘ = R❘ . ≡ . P = R`. PM's Dem.; (2) uses ✱50·4 where PM has ✱50·73, and the relation of P to I where
    PM has ✱30·36. P❘ and R❘ relate to a Q whose terms are of one kind, as the I of the Dem. asks; the print does not
    ask it, and `check_star50_76_any_type` (PM/WiderStatements.lean) has Q relate to things of any kind of which there
    is something. P and R have the
    premise that some φ! gives them, which PM does not print; it is for the implication from left to right
    (`not_qthm_star50_76_without_given_P`, `not_qthm_star50_76_without_given_R`). -/
theorem q50_76 [Reducibility S] {P R : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hR : QThm S (symGiven R)) :
    QThm S (iff (symProdL (m := l) P =ₖ symProdL R) (P =ₖ R)) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  have h2 : QThm S (imp (symProdL (m := l) P =ₖ symProdL R) (P =ₖ R)) :=
    have a : QThm S (symHolds P (symProdL (m := l) P) 𝐈ₖ) := QThm.mp (qsymEqSymm (qprodIdentREq hP))
      (qiffMpr (q43_1 P P qgivenIdent))
    qsyl (qextHoldsAny P 𝐈ₖ _ _) (qsyl (QL.t3_26 _ _) (qsyl (QThm.mp a (QL.t2_27 _ _))
      (qiffMp (qiffTrans (q43_1 P R qgivenIdent) (QThm.mp (qprodIdentREq hR) (hK.congrR _ _ P))))))
                                                                                  -- ✱50·73.✱30·36 (2)
  have h1 : QThm S (imp (P =ₖ R) (symProdL (m := l) P =ₖ symProdL R)) :=
    qsymEqRH (qgivenProdL P) (qgivenProdL R) fun _ θ =>
      have g := (Arg.isKind (S := S) (.rel l l)).red_p θ
      qimpIffTransL (q43_1 _ P g) (qimpIffTransR (qsyl (Double.symRProd.2.1 P R (Arg.app (.rel l l) θ))
        (hK.congrR _ _ _)) (qiffSymm (q43_1 _ R g)))                              -- ✱34·27.✱30·41 (1)
  qiffI h2 h1                                                                     -- (1).(2)

/-- ✱50·761 `⊢ : ❘P = ❘R . ≡ . P = R` [Proof as in ✱50·76] Q is as there (`check_star50_761_any_type`), and
    P and R have the same premise (`not_qthm_star50_761_without_given_P`, `not_qthm_star50_761_without_given_R`). -/
theorem q50_761 [Reducibility S] {P R : Sym V (.rel k l)} (hP : QThm S (symGiven P)) (hR : QThm S (symGiven R)) :
    QThm S (iff (symProdR (k := k) P =ₖ symProdR R) (P =ₖ R)) :=
  have hK := Arg.isKind (S := S) (.rel k l)
  have h2 : QThm S (imp (symProdR (k := k) P =ₖ symProdR R) (P =ₖ R)) :=
    have a : QThm S (symHolds P (symProdR (k := k) P) 𝐈ₖ) := QThm.mp (qsymEqSymm (qprodIdentLEq hP))
      (qiffMpr (q43_101 P P qgivenIdent))
    qsyl (qextHoldsAny P 𝐈ₖ _ _) (qsyl (QL.t3_26 _ _) (qsyl (QThm.mp a (QL.t2_27 _ _))
      (qiffMp (qiffTrans (q43_101 P R qgivenIdent) (QThm.mp (qprodIdentLEq hR) (hK.congrR _ _ P))))))
  have h1 : QThm S (imp (P =ₖ R) (symProdR (k := k) P =ₖ symProdR R)) :=
    qsymEqRH (qgivenProdR P) (qgivenProdR R) fun _ θ =>
      have g := (Arg.isKind (S := S) (.rel k k)).red_p θ
      qimpIffTransL (q43_101 _ P g) (qimpIffTransR (qsyl (Double.symRProd.2.2 (Arg.app (.rel k k) θ) P R)
        (hK.congrR _ _ _)) (qiffSymm (q43_101 _ R g)))
  qiffI h2 h1

/-! ## Remarks of PM, and the notions for terms -/

/-- For terms I, J, R | I and the others are ✱13·01 and the macros of the earlier files. -/
theorem check_star50_01 (a : Ty) (x y : V a) : (@symIdent V (.ind a)) x y = ident x y ∧
    (@symDivers V (.ind a)) = relCompl (fun x y => ident x y) := ⟨rfl, rfl⟩
/-- ✱50·11, ✱50·14 and ✱50·16 for terms: no premise is left. -/
theorem check_star50_terms [Reducibility S] {a : Ty} (x y : V a) (α : V a → QF V) :
    QThm S (iff (symHolds (k := .ind a) (l := .ind a) x 𝐉ₖ y) (nident x y)) ∧
    QThm S (symDesc (k := .ind a) (𝐈ₖ ʻₖ y) fun z => ident z y) ∧
    QThm S (symEq (k := .cls (.ind a)) (𝐈ₖ ʻʻₖ α) α) :=
  ⟨q50_11 (Arg.given_ind x) (Arg.given_ind y), q50_14 (Arg.given_ind y), q50_16 (k := .ind a) (Arg.given_cls α)⟩
/-- "This can be proved for all except the lowest type" (p. 351), of ∃̇!J: for classes, given a variable of their
    members' type, by Λ and V; -/
theorem check_star50_33_classes [Reducibility S] (y : V k.ty) :
    QThm S (∃̇!ₖ (𝐉ₖ : Sym V (.rel (.cls k) (.cls k)))) :=
  qexOf (Kind.ext_ex fun θ => qextHoldsL 𝐉ₖ (Arg.app (.cls k) θ)) qgivenNull (qexOf (qextHoldsR 𝐉ₖ Λₖ) qgivenUniv
    (QThm.mp (qsym24_1 y) (qiffMpr (q50_11 qgivenNull qgivenUniv))))
/-- and for relations, given a variable of the type of each of their two arguments, by Λ̇ and V̇. -/
theorem check_star50_33_relations [Reducibility S] (x : V k.ty) (y : V l.ty) :
    QThm S (∃̇!ₖ (𝐉ₖ : Sym V (.rel (.rel k l) (.rel k l)))) :=
  qexOf (Kind.ext_ex fun θ => qextHoldsL 𝐉ₖ (Arg.app (.rel k l) θ)) qgivenRNull (qexOf (qextHoldsR 𝐉ₖ Λ̇ₖ) qgivenRUniv
    (QThm.mp (qsym25_1 x y) (qiffMpr (q50_11 qgivenRNull qgivenRUniv))))
/-- ✱50·13 for classes and for relations needs no variable: Λ, or Λ̇, is identical with itself. -/
theorem check_star50_13_classes [Reducibility S] : QThm S (∃̇!ₖ (𝐈ₖ : Sym V (.rel (.cls k) (.cls k)))) ∧
    QThm S (∃̇!ₖ (𝐈ₖ : Sym V (.rel (.rel k l) (.rel k l)))) :=
  ⟨qexOf (Kind.ext_ex fun θ => qextHoldsL 𝐈ₖ (Arg.app (.cls k) θ)) qgivenNull (qexOf (qextHoldsR 𝐈ₖ Λₖ) qgivenNull
      (QThm.mp ((Arg.isKind (.cls k)).reflX qgivenNull) (qiffMpr (q50_1 _ _)))),
    qexOf (Kind.ext_ex fun θ => qextHoldsL 𝐈ₖ (Arg.app (.rel k l) θ)) qgivenRNull (qexOf (qextHoldsR 𝐈ₖ Λ̇ₖ) qgivenRNull
      (QThm.mp ((Arg.isKind (.rel k l)).reflX qgivenRNull) (qiffMpr (q50_1 _ _))))⟩
/-- ✱50·52: its first two links hold for any α. -/
theorem check_star50_52_first_links [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (symDomCls (α ↿ₖ 𝐈ₖ) =ₖ symCdomCls (α ↿ₖ 𝐈ₖ)) ∧ QThm S (symCdomCls (α ↿ₖ 𝐈ₖ) =ₖ symFldCls (α ↿ₖ 𝐈ₖ)) :=
  have c : QThm S (symDomCls (α ↿ₖ 𝐈ₖ) =ₖ symCdomCls (α ↿ₖ 𝐈ₖ)) := qsymEqI (qkfunDom.1 _) (qkfunCdom.1 _) fun φ =>
    qiffTrans (qiffTrans (qiffTrans (qsym33_13 _ _) (q10_11_281 fun θ => qsym31_11 (α ↿ₖ 𝐈ₖ) _ (Arg.app k θ) |>
        qiffSymm))
      (q10_11_281 fun _ => QThm.mp (qconvLimIdent α) (qextHoldsAny _ _ _ _))) (qiffSymm (qsym33_131 _ (Arg.app k φ)))
  ⟨c, qsymEqTrans (qsymEqSymm c) (qsym33_18 c)⟩

/-! ## What the premises are for -/

/-- g from A . ≡ . ∼B, if A and B each imply g. -/
theorem qneedNeg {A B g : QF V} (h : QThm S (iff A (.neg B))) (hA : QThm S (imp A g)) (hB : QThm S (imp B g)) :
    QThm S g := QThm.mp (qsyl (QThm.mp hB (QL.t2_16 _ _)) (qsyl (qiffMpr h) hA)) (QL.t2_18 _)
/-- g from A ⊃ C, if C implies g and ∼g implies A. -/
theorem qneedImp {A C g : QF V} (h : QThm S (imp A C)) (hC : QThm S (imp C g)) (hA : QThm S (imp (.neg g) A)) :
    QThm S g := QThm.mp (qsyl hA (qsyl h hC)) (QL.t2_18 _)
/-- What asserts that a predicative function gives X implies anything, if none does. -/
theorem qnotGiven {A C g : QF V} (h : QThm S (imp A g)) : QThm S (imp (.neg g) (imp A C)) :=
  qsyl (QThm.mp h (QL.t2_16 _ _)) (QL.t2_21 _ _)
/-- A proposition about R'Y asserts that a predicative function gives Y. -/
theorem qneedDesc [Reducibility S] {A : Sym V (.rel k l)} {Y : Sym V l} {G : Sym V k → QF V}
    (h : QThm S (symDesc (A ʻₖ Y) G)) : QThm S (symGiven Y) := check_star43_desc_given_needed A Y G h
/-- P | Q = Λ̇ | Q if no predicative function gives P, -/
theorem qprodNotGivenL [Reducibility S] (P : Sym V (.rel k l)) (Q : Sym V (.rel l m)) :
    QThm S (imp (.neg (symGiven P)) (P ❘ₖ Q =ₖ Λ̇ₖ ❘ₖ Q)) :=
  qrelEqUnder (qput (qgivenRProd _ _)) (qput (qgivenRProd _ _)) fun φ _ =>
    qimpIffTransL (qsym34_1 P Q _ _) (qimpIffTransR (Kind.qimpEx fun η => qsyl (qsyl (qcomp
        (QThm.mp (qholdsGivenM _ P _) (QL.t2_16 _ _)) (qput (qsym25_105 ((Arg.isKind k).red_p φ)
            ((Arg.isKind l).red_p η))))
        (QL.t5_21 _ _)) (QL.t4_36 _ _ _)) (qiffSymm (qsym34_1 Λ̇ₖ Q _ _)))
/-- and Q | P = Q | Λ̇. -/
theorem qprodNotGivenR [Reducibility S] (Q : Sym V (.rel k l)) (P : Sym V (.rel l m)) :
    QThm S (imp (.neg (symGiven P)) (Q ❘ₖ P =ₖ Q ❘ₖ Λ̇ₖ)) :=
  qrelEqUnder (qput (qgivenRProd _ _)) (qput (qgivenRProd _ _)) fun _ θ =>
    qimpIffTransL (qsym34_1 Q P _ _) (qimpIffTransR (Kind.qimpEx fun η => qsyl (qsyl (qcomp
        (QThm.mp (qholdsGivenM _ P _) (QL.t2_16 _ _)) (qput (qsym25_105 ((Arg.isKind l).red_p η)
            ((Arg.isKind m).red_p θ))))
        (QL.t5_21 _ _)) (qandCongrRImp _ _ _)) (qiffSymm (qsym34_1 Q Λ̇ₖ _ _)))
/-- P| = Λ̇| if no predicative function gives P, -/
theorem qprodLNotGiven [Reducibility S] (P : Sym V (.rel k l)) :
    QThm S (imp (.neg (symGiven P)) (symProdL (m := m) P =ₖ symProdL Λ̇ₖ)) :=
  qrelEqUnder (qput (qgivenProdL P)) (qput (qgivenProdL Λ̇ₖ)) fun φ θ =>
    have g := (Arg.isKind (S := S) (.rel l m)).red_p θ
    qimpIffTransL (q43_1 (Arg.app (.rel k m) φ) P g) (qimpIffTransR (qsyl (qprodNotGivenL P _)
      ((Arg.isKind (.rel k m)).congrR _ _ _)) (qiffSymm (q43_1 _ Λ̇ₖ g)))
/-- and |P = |Λ̇. -/
theorem qprodRNotGiven [Reducibility S] (P : Sym V (.rel l m)) :
    QThm S (imp (.neg (symGiven P)) (symProdR (k := k) P =ₖ symProdR Λ̇ₖ)) :=
  qrelEqUnder (qput (qgivenProdR P)) (qput (qgivenProdR Λ̇ₖ)) fun φ θ =>
    have g := (Arg.isKind (S := S) (.rel k l)).red_p θ
    qimpIffTransL (q43_101 (Arg.app (.rel k m) φ) P g) (qimpIffTransR (qsyl (qprodNotGivenR _ P)
      ((Arg.isKind (.rel k m)).congrR _ _ _)) (qiffSymm (q43_101 _ Λ̇ₖ g)))

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)
/-- `tagExpr` (PM/Star35.lean), an expression of a class of individuals that is not extensional, in the place of a
    class of such classes: no predicative function gives it. -/
@[reducible] def taggedCls : Sym tagModel.den (.cls cl) := tagExpr

/-- "… and therefore we cannot prove ∃̇!J" (p. 352), of individuals: it is not a theorem of any system here. `tagModel`
    has one individual. -/
theorem not_qthm_star50_33_individuals (S : Sys tagModel.den) :
    ¬ QThm S (∃̇!ₖ (𝐉ₖ : Sym tagModel.den (.rel (.ind .ind) (.ind .ind)))) :=
  not_qthm_of_countermodel tagModel rfl

/-- ✱50·11 is not a theorem for all Lean functions x of a class, in any system, although a predicative function gives
    y; -/
theorem not_qthm_star50_11_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl), QThm S (iff (symHolds x 𝐉ₖ 𝐕ₖ) (x ≠ₖ 𝐕ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qthm_withRed (h taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_26 _ _))
    (qeqGivenL _ _))
/-- nor for all y, although one gives x. -/
theorem not_qthm_star50_11_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl), QThm S (iff (symHolds 𝐕ₖ 𝐉ₖ y) (𝐕ₖ ≠ₖ y)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qthm_withRed (h taggedCls)) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _))
    (qeqGivenR _ _))

/-- ✱50·14 is not a theorem for every Lean function y of a class, in any system. -/
theorem not_qthm_star50_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl), QThm S (symDesc (𝐈ₖ ʻₖ y) fun z => z =ₖ y) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- The same for ✱50·16. -/
theorem not_qthm_star50_16_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (𝐈ₖ ʻʻₖ α =ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qeqGivenR _ _))

/-- The same for ✱50·17, for every R. -/
theorem not_qthm_star50_17_without_given (S : Sys tagModel.den) (R : Sym tagModel.den (.rel cl cl)) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S
      (imp (symAll fun x => imp (x ∈ₖ α) (symDesc (R ʻₖ x) fun z => z =ₖ x)) (R ʻʻₖ α =ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qthm_withRed (h taggedCls)) (qeqGivenR _ _)
    (q10_11_21 fun _ => qnotGiven (qmemGivenR _ taggedCls)))

/-- ✱50·4 is not a theorem for every Lean function R of two classes, in any system: the second link asserts that a
    predicative function gives R. -/
theorem not_qthm_star50_4_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (QF.and (R ❘ₖ 𝐈ₖ =ₖ 𝐈ₖ ❘ₖ R) (𝐈ₖ ❘ₖ R =ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel)) (qsyl (QL.t3_27 _ _) (qeqGivenR _ _)))

/-- ✱50·52 is not a theorem for every Lean function α of a class, in any system, because of its last link. -/
theorem not_qthm_star50_52_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl), QThm S (QF.and (QF.and
      (symDesc (𝐃ₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun β => symDesc (ᗡₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun γ => β =ₖ γ)
      (symDesc (ᗡₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun β => symDesc (𝐂ₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun γ => β =ₖ γ))
      (symDesc (𝐂ₖ ʻₖ (α ↿ₖ 𝐈ₖ)) fun β => β =ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls))
      (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qeqGivenR _ _)))

/-- ✱50·64 is not a theorem for every Lean function R of two classes, in any system: C'R is a description. -/
theorem not_qthm_star50_64_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (QF.and
      (symDesc (ᗡₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => R ❘ₖ (𝐈ₖ ↾ₖ α) =ₖ R ❘ₖ (𝐈ₖ ↾ₖ β))
      (symDesc (𝐂ₖ ʻₖ R) fun β => R ❘ₖ (𝐈ₖ ↾ₖ β) =ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (QThm.mp (qthm_withRed (h taggedRel)) (QL.t3_27 _ _)))

/-- The same for ✱50·65. -/
theorem not_qthm_star50_65_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (QF.and
      (symDesc (𝐃ₖ ʻₖ R) fun α => symDesc (𝐂ₖ ʻₖ R) fun β => (𝐈ₖ ↾ₖ α) ❘ₖ R =ₖ (𝐈ₖ ↾ₖ β) ❘ₖ R)
      (symDesc (𝐂ₖ ʻₖ R) fun β => (𝐈ₖ ↾ₖ β) ❘ₖ R =ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedDesc (QThm.mp (qthm_withRed (h taggedRel)) (QL.t3_27 _ _)))

/-- The same for ✱50·72: the last link asserts it of R. -/
theorem not_qthm_star50_72_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (QF.and
      (symDesc (symFnVia (symProdL R) (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun T =>
        symDesc (symFnVia (symProdR R) (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun U => T =ₖ U)
      (symDesc (symFnVia (symProdR R) (fun γ => 𝐈ₖ ↾ₖ γ) (𝐂ₖ ʻₖ R)) fun U => U =ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel))
      (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qeqGivenR _ _)))

/-- The same for ✱50·73. -/
theorem not_qthm_star50_73_without_given (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (QF.and
      (symDesc (symProdL R ʻₖ 𝐈ₖ) fun T => symDesc (symProdR R ʻₖ 𝐈ₖ) fun U => T =ₖ U)
      (symDesc (symProdR R ʻₖ 𝐈ₖ) fun U => U =ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (QThm.mp (qthm_withRed (h taggedRel))
      (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qeqGivenR _ _)))

/-- ✱50·76 is not a theorem for every Lean function P of two classes, in any system, although a predicative function
    gives R: if none gives P, then P| = Λ̇|. -/
theorem not_qthm_star50_76_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (iff (symProdL (m := cl) P =ₖ symProdL Λ̇ₖ) (P =ₖ Λ̇ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (qthm_withRed (h taggedRel))) (qeqGivenL _ _) (qprodLNotGiven taggedRel))
/-- Nor for every R, although one gives P. -/
theorem not_qthm_star50_76_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (iff (symProdL (m := cl) Λ̇ₖ =ₖ symProdL R) (Λ̇ₖ =ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (qthm_withRed (h taggedRel))) (qeqGivenR _ _)
    (qsyl (qprodLNotGiven taggedRel) ((Arg.isKind (.rel (.rel cl cl) (.rel cl cl))).symm _ _)))

/-- The same for ✱50·761 and P; -/
theorem not_qthm_star50_761_without_given_P (S : Sys tagModel.den) :
    ¬ ∀ P : Sym tagModel.den (.rel cl cl), QThm S (iff (symProdR (k := cl) P =ₖ symProdR Λ̇ₖ) (P =ₖ Λ̇ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (qthm_withRed (h taggedRel))) (qeqGivenL _ _) (qprodRNotGiven taggedRel))
/-- and R. -/
theorem not_qthm_star50_761_without_given_R (S : Sys tagModel.den) :
    ¬ ∀ R : Sym tagModel.den (.rel cl cl), QThm S (iff (symProdR (k := cl) Λ̇ₖ =ₖ symProdR R) (Λ̇ₖ =ₖ R)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_taggedRel_given _ (qneedImp (qiffMp (qthm_withRed (h taggedRel))) (qeqGivenR _ _)
    (qsyl (qprodRNotGiven taggedRel) ((Arg.isKind (.rel (.rel cl cl) (.rel cl cl))).symm _ _)))
end CounterModels

end PM

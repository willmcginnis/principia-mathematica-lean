import PM.Star50
/-!
  ✱51: unit classes (1910 print, pp. 356–362; summary pp. 356–357, numbered items pp. 357–362). The print has 52
  numbered items: the definition ✱51·01 (p. 357) and 51 propositions, ✱51·1 to ✱51·59. All 51 are proved here.

    ✱51·01   ι = I⃗   Df   (`QF.symIota`, `ιₖ`)
  ι'x is "the class of terms which are identical with x" (p. 356). ῐ, the converse of ι, is `ιₖ̆ₖ`, and ῐ'α is "the
  only member of α" (p. 357).

  Kinds of argument. x is a thing of any kind (`Arg`, PM/Star38.lean): a term, a class of things of any kind, or a
  relation of things of any two kinds. ι'x is then a class of things of that kind. ✱52·4 has ι'Λ, where x is a class.

  ι'x and ŷ(y = x). ι'x is a description, (ια)(αιx), and by ✱51·11 it is the class ŷ(y = x), here `QF.symUnit x`. That
  a predicative function gives this class is ✱12·1 (`qkfunUnit`). PM's own example of a function of x that is not of
  the form φ!x, "φ!x implies φ!a with all possible values of φ" (p. 54), is x = a by ✱13·01. A proposition about ι'x
  asserts that some φ! gives x (`qiotaGiven`). For such an x, if G is an extensional function of a class, G(ι'x) is
  equivalent to G{ŷ(y = x)} (`qiotaUnder`). Most proofs are made for the class, and the class is then put for ι'x.

  Conditions that PM does not print. Twenty-six of the 51 have one.
  - In 22 it is that some φ! gives a real letter (`symGiven`), of a class α that (∃φ) . α = ẑ(φ!z): x in ✱51·1, ·11,
    ·12, ·13, ·14, ·16, ·161, ·21, ·211, ·236, ·24, ·3, ·35, ·36, ·41 and ·511, x and y in ✱51·231 and ·232, x and α
    in ✱51·222 and ·401, α in ✱51·22 and ·37. PM proves this of every class, and the like of every relation (✱20·151,
    ✱21·151), and its letters α and R stand for nothing else. A Lean letter may be any Lean function, and of some it
    is not a theorem (`taggedCls`, PM/Star50.lean).
  - In ✱51·234, ·235, ·238 and ·239 it is that identical z have equivalent φz (`Kind.Ext`). PM proves this of every φ
    (✱13·12, and ✱20·18 for z a class). A Lean function φ of a class need not have the property.
  - The first is a theorem for a term, a class of terms and a relation between terms (`Arg.given_ind`,
    `Arg.given_cls`, `Arg.given_rel`), for a class of classes of terms that `ClsExpr` builds and for a class of
    relations between terms that `RelExpr` builds (`Arg.given_clsExpr`, `Arg.given_relExpr`). The second is a theorem
    where z is a term (`Kind.ext_ind`), and for a function φ of a class of terms that `ClsExpr` builds (`Kind.ext_cls`
    with `clsExpr_ext`). So for x a term all 26 hold as printed. PM/Star50.lean says what holds at higher types.
  - Without its condition none of the 26 is a theorem for every Lean function (the counter-models at the end, one for
    each letter). In 15 of the 22 it is for one of the two implications only, which the docstring names. The other 25
    propositions ask nothing of their letters, mostly because each member of the equivalence asserts what is wanted of
    x.

  Scope, as in PM/Star41.lean: a description has the smallest printed proposition around it as its scope, once for
  each time it is printed, and of several the one written first has the larger scope. So ✱51·41 has four descriptions,
  and in ✱51·21 ι'x has the scope x ∼∈ α − ι'x, as (ιx)(φx) has the scope a ≠ (ιx)(φx) on p. 182. With the scope
  x ∈ α − ι'x, inside the negation, ✱51·21 needs no condition (`check_star51_21_scope`). In ῐ'ι'x and ι'ῐ'α the inner
  description has the scope of ✱30·02 (`QF.symFnVia`). A chain is the product of its links, grouped from the left.

  The print. The statements and Dem.s were read from the page images of a scan of the 1910 print and compared with the
  Gutenberg #78050 transcription, and the print is followed. The transcription has E as a subscript in ✱51·12, no
  braces in ✱51·59, ⊃ for ⊂ in the statements of ✱51·2 and ✱51·25 and in the Dem.s of ✱51·2, ✱51·22 and ✱51·24,
  ✱22·33·5 for ✱22·33·35 in the Dem. of ✱51·21, ✱3·191 for ✱13·191 in that of ✱51·231, and no sign ! after E in the
  first line of that of ✱51·55. No slip was found in the print. The second edition changes no statement (1925, pp.
  341–346), and the authors' published lists have no entry for these pages.

  The ledger `data/star51_ledger.json` has a row for each proof of a numbered proposition, which compares its
  citations with those of PM's Dem. or hint where PM gives one. The row and the docstring describe some
  differences of steps. Names: `q51_1` is ✱51·1, and so on. PM's φ is `ψ`, φ being kept for predicative functions.
-/
namespace PM
open QF
open Arg (Sym)

namespace QF
variable {V : Ty → Type} {k : Arg}
/-- ✱51·01 `ι = I⃗` Df (p. 357). -/
@[reducible] def symIota : Sym V (.rel (.cls k) k) := symReferents symIdent
/-- The class ŷ(y = x), which ι'x is (✱51·11). -/
@[reducible] def symUnit (x : Sym V k) : Sym V (.cls k) := fun y => symEq y x
end QF

/-- ι (✱51·01) -/
scoped notation "ιₖ" => QF.symIota

variable {V : Ty → Type} {S : Sys V} {k l m n : Arg}

/-! ## Steps used throughout, each listed in the ledger where used -/

/-- A predicative function gives ŷ(y = x), by ✱12·1, whatever x is; and identical x have identical classes ŷ(y = x). -/
theorem qkfunUnit [Reducibility S] : KFun S (symUnit : Sym V k → Sym V (.cls k)) :=
  .ofCls (Kind.ext_eqL (Arg.isKind k)) (Kind.ext_eqR (Arg.isKind k))
/-- y ∈ ŷ(y = x) . ≡ . y = x, for any x and y: y = x asserts what is asked of y. -/
theorem qmemUnit [Reducibility S] (y x : Sym V k) : QThm S (iff (y ∈ₖ symUnit x) (y =ₖ x)) :=
  qsymMem (Kind.ext_eqL (Arg.isKind k) x) (qeqGivenL y x)
/-- ŷ(yIx) = ŷ(y = x), by ✱50·1. -/
theorem qrefIdent [Reducibility S] (x : Sym V k) : QThm S (symRefCls 𝐈ₖ x =ₖ symUnit x) :=
  qsymEqI ((qkfunReferents 𝐈ₖ).1 x) (qkfunUnit.1 x) fun _ =>
    qiffTrans (qmemReferents 𝐈ₖ _ x) (qiffTrans (q50_1 _ x) (qiffSymm (qmemUnit _ x)))
/-- ι belongs to ŷ(y = x) as a function of x. -/
theorem qrelIota [Reducibility S] : KRel S (ιₖ : Sym V (.rel (.cls k) k)) symUnit :=
  (qrelReferents 𝐈ₖ).congr qkfunUnit qrefIdent

section Descriptions
variable {H : QF V} {x y z w : Sym V k}
/-- A proposition about ι'x asserts that a predicative function gives x. -/
theorem qiotaGiven [Reducibility S] (x : Sym V k) (G : Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) G) (symGiven x)) := qsyl (Kind.descE _) (qfnGiven ιₖ x)
/-- If H implies that one gives x, then under H G(ι'x) . ≡ . G{ŷ(y = x)}, for an extensional G. -/
theorem qiotaUnder [Reducibility S] (hx : QThm S (imp H (symGiven x))) {G : Sym V (.cls k) → QF V}
    (hG : Kind.Ext S (Arg.el (.cls k)) G) : QThm S (imp H (iff (symDesc (ιₖ ʻₖ x) G) (G (symUnit x)))) :=
  qsyl hx (qgivenImp (G := fun x => iff (symDesc (ιₖ ʻₖ x) G) (G (symUnit x)))
    (Kind.ext_iff (qextDescCond (fun α x => symHolds α ιₖ x) (fun α => qextHoldsR ιₖ α) G) (qkfunUnit.ext hG))
    (fun φ => (qrelIota.is ((Arg.isKind k).red_p φ)).at hG) x)
/-- A . ≡ . G(ι'x), for an extensional G, if A asserts that a predicative function gives x, and A . ≡ . G{ŷ(y = x)} for
    an x that one gives. -/
theorem qiotaIff [Reducibility S] {A : QF V} {G : Sym V (.cls k) → QF V} (hG : Kind.Ext S (Arg.el (.cls k)) G)
    (hA : QThm S (imp A (symGiven x))) (h : QThm S (imp (symGiven x) (iff A (G (symUnit x))))) :
    QThm S (iff A (symDesc (ιₖ ʻₖ x) G)) :=
  qiffOfBoth hA (qiotaGiven x G) (qimpIffTrans h (qimpIffSymm (qiotaUnder (QL.t2_08 _) hG)))
/-- A proposition about ι'x and ι'y asserts that predicative functions give x and y; -/
theorem qiota2Given [Reducibility S] (x y : Sym V k) (G : Sym V (.cls k) → Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) (G α)) (QF.and (symGiven x) (symGiven y))) :=
  qcomp (qiotaGiven x _) (qdescOut _ fun θ => qiotaGiven y (G (Arg.app (.cls k) θ)))
/-- and under H, if H implies that, G(ι'x, ι'y) . ≡ . G{ŷ(y = x), ẑ(z = y)}, for a G extensional in each argument. -/
theorem qiota2Under [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    {G : Sym V (.cls k) → Sym V (.cls k) → QF V} (h1 : ∀ β, Kind.Ext S (Arg.el (.cls k)) fun α => G α β)
    (h2 : ∀ α, Kind.Ext S (Arg.el (.cls k)) (G α)) :
    QThm S (imp H (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) (G α)) (G (symUnit x) (symUnit y)))) :=
  qimpIffTrans (qiotaUnder hx (Kind.ext_desc _ fun θ => h1 (Arg.app (.cls k) θ))) (qiotaUnder hy (h2 _))
/-- The same for four: x, y, z and w. -/
theorem qiota4Given [Reducibility S] (x y z w : Sym V k)
    (G : Sym V (.cls k) → Sym V (.cls k) → Sym V (.cls k) → Sym V (.cls k) → QF V) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ z) fun γ => symDesc (ιₖ ʻₖ w)
        (G α β γ))
      (QF.and (QF.and (symGiven x) (symGiven y)) (QF.and (symGiven z) (symGiven w)))) :=
  qcomp (qiota2Given x y _) (qdescOut _ fun _ => qdescOut _ fun _ => qiota2Given z w _)
/-- α ∪ β = δ is extensional in α and in β. -/
theorem qextUnionEq [Reducibility S] (δ : Sym V (.cls k)) :
    (∀ β, Kind.Ext S (Arg.el (.cls k)) fun α => α ∪ₖ β =ₖ δ) ∧ ∀ α, Kind.Ext S (Arg.el (.cls k)) fun β => α ∪ₖ β =ₖ δ :=
  have c := (Arg.isKind (S := S) (.cls k)).congrL
  ⟨fun β α α' => qsyl (qsymEqH (qgivenUnion _ _) (qgivenUnion _ _) fun φ => qimpIffTransL (qsym22_34 α β _)
      (qimpIffTransR (qorUnder (qextMemCls (Arg.app k φ) α α') (qput (QL.t4_2 _))) (qiffSymm (qsym22_34 α' β _))))
          (c _ _ δ),
    fun α β β' => qsyl (qsymEqH (qgivenUnion _ _) (qgivenUnion _ _) fun φ => qimpIffTransL (qsym22_34 α β _)
      (qimpIffTransR (qorUnder (qput (QL.t4_2 _)) (qextMemCls (Arg.app k φ) β β')) (qiffSymm (qsym22_34 α β' _))))
          (c _ _ δ)⟩
/-- X = Y is extensional in Y, as X = Y is in X: the two halves turned. -/
theorem qextEqTurn [Reducibility S] {F : Sym V k → Sym V l} {X : Sym V l}
    (h : Kind.Ext S (Arg.el k) fun Z => F Z =ₖ X) : Kind.Ext S (Arg.el k) fun Z => X =ₖ F Z := fun Z Z' =>
  qimpIffTransL (qsym13_16 _ _) (qimpIffTransR (h Z Z') (qsym13_16 _ _))
/-- ι'x ∪ ι'y = ι'z ∪ ι'w is ŷ(y = x) ∪ ẑ(z = y) = …, under H as in `qiota2Under`. -/
theorem qiota4Under [Reducibility S] (hx : QThm S (imp H (symGiven x))) (hy : QThm S (imp H (symGiven y)))
    (hz : QThm S (imp H (symGiven z))) (hw : QThm S (imp H (symGiven w))) :
    QThm S (imp H (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ z) fun γ =>
      symDesc (ιₖ ʻₖ w) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ) (symUnit x ∪ₖ symUnit y =ₖ symUnit z ∪ₖ symUnit w))) :=
  qimpIffTrans (qiota2Under hx hy
      (fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qextUnionEq _).1 _)
      (fun _ => Kind.ext_desc _ fun _ => Kind.ext_desc _ fun _ => (qextUnionEq _).2 _))
    (qiota2Under hz hw (G := fun γ δ => symUnit x ∪ₖ symUnit y =ₖ γ ∪ₖ δ)
      (fun β => qextEqTurn (F := fun γ => γ ∪ₖ β) ((qextUnionEq _).1 β)) (fun α => qextEqTurn ((qextUnionEq _).2 α)))
end Descriptions

/-- α ∩ β = δ is extensional in β, -/
theorem qextInterEq [Reducibility S] (α δ : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun β => α ∩ₖ β =ₖ δ :=
  fun β β' => qsyl (qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun φ => qimpIffTransL (qsym22_33 α β _)
    (qimpIffTransR (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qextMemCls (Arg.app k φ) β β'))
      (qiffSymm (qsym22_33 α β' _)))) ((Arg.isKind (.cls k)).congrL _ _ δ)
/-- and in α. -/
theorem qextInterEqL [Reducibility S] (β δ : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun α => α ∩ₖ β =ₖ δ :=
  fun α α' => qsyl (qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun φ => qimpIffTransL (qsym22_33 α β _)
    (qimpIffTransR (Kind.qimpAndIffCongr (qextMemCls (Arg.app k φ) α α') (qput (QL.t4_2 _)))
      (qiffSymm (qsym22_33 α' β _)))) ((Arg.isKind (.cls k)).congrL _ _ δ)
/-- α − β = δ is extensional in β. -/
theorem qextDiffEq [Reducibility S] (α δ : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun β => α −ₖ β =ₖ δ :=
  fun β β' => qsyl (qsymEqH (qgivenInter _ _) (qgivenInter _ _) fun φ => qimpIffTransL (qsym22_32 α β _)
    (qimpIffTransR (Kind.qimpAndIffCongr (qput (QL.t4_2 _)) (qnegUnder (qextMemCls (Arg.app k φ) β β')))
      (qiffSymm (qsym22_32 α β' _)))) ((Arg.isKind (.cls k)).congrL _ _ δ)
/-- X ∈ α ∪ β is extensional in α and in β. -/
theorem qextMemUnion [Reducibility S] (X : Sym V k) :
    (∀ β, Kind.Ext S (Arg.el (.cls k)) fun α => X ∈ₖ α ∪ₖ β) ∧ ∀ α, Kind.Ext S (Arg.el (.cls k)) fun β => X ∈ₖ α ∪ₖ β :=
  ⟨fun β => Kind.ext_of_iff (fun α => qsym22_34 α β X) (qextOr (qextMemCls X) (Kind.ext_const _)),
    fun α => Kind.ext_of_iff (fun β => qsym22_34 α β X) (qextOr (Kind.ext_const _) (qextMemCls X))⟩
/-- ∃!(α ∩ β) is extensional in β. -/
theorem qextNonemptyInter [Reducibility S] (α : Sym V (.cls k)) :
    Kind.Ext S (Arg.el (.cls k)) fun β => ∃!ₖ α ∩ₖ β :=
  Kind.ext_ex fun φ => Kind.ext_of_iff (fun β => qsym22_33 α β (Arg.app k φ))
      (Kind.ext_and (Kind.ext_const _) (qextMemCls _))

/-! ## ✱51·1 to ✱51·17 -/

/-- ✱51·1 `⊢ : αιx . ≡ . α = ŷ(y = x)`. PM's Dem., line by line. x has the premise that some φ! gives it, which PM
    does not print; it is for the implication from right to left (`not_qthm_star51_1_without_given`). -/
theorem q51_1 [Reducibility S] (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (symHolds α ιₖ x) (α =ₖ fun y => y =ₖ x)) :=
  calc symHolds α ιₖ x
      ≡ (α =ₖ fun y => symHolds y 𝐈ₖ x) := (qrelReferents 𝐈ₖ).val α hx              -- ✱4·2.(✱51·01) [✱32·1]
    _ ≡ (α =ₖ fun y => y =ₖ x) := QThm.mp (qrefIdent x) ((Arg.isKind (.cls k)).congrR _ _ α)  -- [✱50·1]

/-- ✱51·11 `⊢ . ι'x = ŷ(y = x)` [✱30·3 . ✱51·1] That a predicative function gives the class ŷ(y = x) is ✱12·1
    (`qkfunUnit`). x has the premise of ✱51·1, since ι'x is a description (`not_qthm_star51_11_without_given`). -/
theorem q51_11 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun α => α =ₖ fun y => y =ₖ x) :=
  (Arg.isKind (.cls k)).descIs (qkfunUnit.1 x) fun φ => q51_1 (Arg.app (.cls k) φ) hx  -- ✱30·3.✱51·1

/-- ✱51·12 `⊢ . E!ι'x` [✱51·11 . ✱14·21] x has the premise of ✱51·1 (`not_qthm_star51_12_without_given`). -/
theorem q51_12 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) : QThm S (symE (ιₖ ʻₖ x)) :=
  QThm.mp (q51_11 hx) (Kind.descE _)                                              -- ✱51·11.✱14·21

/-- ✱51·13 `⊢ : α = ι'x . ≡ . α = ŷ(y = x)` [✱20·57·2 . ✱51·11] x has the premise of ✱51·1, for the implication from
    right to left (`not_qthm_star51_13_without_given`). -/
theorem q51_13 [Reducibility S] (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (α =ₖ fun y => y =ₖ x)) :=
  KIs.at (q51_11 hx) (Kind.ext_eqR (Arg.isKind (.cls k)) α)                       -- ✱20·57·2.✱51·11

/-- ✱51·131 `⊢ : αιx . ≡ . α = ι'x` [✱51·1·13] Nothing is asked of x: each member asserts that some φ! gives it. -/
theorem q51_131 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (iff (symHolds α ιₖ x) (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)) :=
  qiotaIff (Kind.ext_eqR (Arg.isKind (.cls k)) α) (qsyl (qholdsGiven α ιₖ x) (QL.t3_27 _ _))
    (qgivenImp (G := fun x => iff (symHolds α ιₖ x) (α =ₖ symUnit x)) (Kind.ext_iff (qextHoldsR ιₖ α)
      (qkfunUnit.ext (Kind.ext_eqR (Arg.isKind (.cls k)) α)))
      (fun φ => q51_1 α ((Arg.isKind k).red_p φ)) x)                              -- ✱51·1·13

/-- α = ŷ(y = x) . ≡ : y ∈ α . ≡_y . y = x, if H implies that a predicative function gives α. -/
theorem qunitMembers [Reducibility S] {H : QF V} {α : Sym V (.cls k)} (x : Sym V k)
    (hα : QThm S (imp H (symGiven α))) :
    QThm S (imp H (iff (α =ₖ symUnit x) (symAll fun y => iff (y ∈ₖ α) (y =ₖ x)))) :=
  qimpIffTransR (qmembersUnder hα (qput (qkfunUnit.1 x)))
    (q10_11_271 fun φ => qiffIffCongr (QL.t4_2 _) (qmemUnit (Arg.app k φ) x))

/-- α = ι'x . ≡ : y ∈ α . ≡_y . y = x, if H implies that predicative functions give α and x. -/
theorem qiotaMembers [Reducibility S] {H : QF V} {α : Sym V (.cls k)} {x : Sym V k}
    (hα : QThm S (imp H (symGiven α))) (hx : QThm S (imp H (symGiven x))) :
    QThm S (imp H (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symAll fun y => iff (y ∈ₖ α) (y =ₖ x)))) :=
  qimpIffTrans (qiotaUnder hx (Kind.ext_eqR (Arg.isKind (.cls k)) α)) (qunitMembers x hα)
/-- The same at an x that φ! gives, for any α: both members assert that a predicative function gives α. -/
theorem qiotaMembersAt [Reducibility S] (α : Sym V (.cls k)) (φ : V k.ty) :
    QThm S (iff (symDesc (ιₖ ʻₖ Arg.app k φ) fun β => α =ₖ β) (symAll fun y => iff (y ∈ₖ α) (y =ₖ Arg.app k φ))) :=
  qiffOfBoth (qeqDescGiven _ α)
    (qsyl (qsyl (q10_1 (fun θ => iff (Arg.app k θ ∈ₖ α) (Arg.app k θ =ₖ Arg.app k φ)) φ) (qsyl (QL.t3_27 _ _)
      (QThm.mp ((Arg.isKind k).refl φ) (QL.t2_27 _ _)))) (qmemGivenR _ α))
    (qiotaMembers (QL.t2_08 _) (qput ((Arg.isKind k).red_p φ)))                    -- ✱51·13.✱20·33

/-- ✱51·14 `⊢ :. α = ι'x . ≡ : y ∈ α . ≡_y . y = x` [✱51·13 . ✱20·33] x has the premise of ✱51·1, for the implication
    from right to left (`not_qthm_star51_14_without_given`). Nothing is asked of α (`qiotaMembersAt`). -/
theorem q51_14 [Reducibility S] (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symAll fun y => iff (y ∈ₖ α) (y =ₖ x))) :=
  QThm.mp hx (qgivenImp (G := fun x => iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symAll fun y => iff (y ∈ₖ α) (y =ₖ x)))
    (Kind.ext_iff (qextDescCond (fun β x => symHolds β ιₖ x) (fun β => qextHoldsR ιₖ β) _) (Kind.ext_all fun _ =>
      Kind.ext_iff (Kind.ext_const _) (Kind.ext_eqR (Arg.isKind k) _))) (qiotaMembersAt α) x)

/-- α = ι'x asserts that predicative functions give α and x. -/
theorem qeqIotaGiven [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (QF.and (symGiven α) (symGiven x))) :=
  qcomp (qeqDescGiven _ α) (qiotaGiven x _)

/-- ✱51·141 `⊢ :. α = ι'x . ≡ : ∃!α : y ∈ α . ⊃_y . y = x : ≡ : x ∈ α : y ∈ α . ⊃_y . y = x` [✱51·14 . ✱14·122]
    Nothing is asked of α and x: each member asserts that some φ! gives them. -/
theorem q51_141 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (QF.and
      (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (QF.and (∃!ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x))))
      (iff (QF.and (∃!ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x)))
        (QF.and (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x))))) :=
  let H : QF V := QF.and (symGiven α) (symGiven x)
  have ha : QThm S (imp H (symGiven α)) := QL.t3_26 _ _
  have hx : QThm S (imp H (symGiven x)) := QL.t3_27 _ _
  have g2 : QThm S (imp (QF.and (∃!ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x))) H) :=
    qsyl (QL.t3_22 _ _) (qexR fun θ => qcomp (qsyl (QL.t3_27 _ _) (qmemGivenR _ α))
      (qsyl (qimpMpH (QL.t3_27 _ _) (qsyl (QL.t3_26 _ _) (q10_1 (fun θ => imp (Arg.app k θ ∈ₖ α) (Arg.app k θ =ₖ x))
          θ)))
        (qeqGivenR _ x)))
  have g3 : QThm S (imp (QF.and (x ∈ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x))) H) :=
    qsyl (QL.t3_26 _ _) (qcomp (qmemGivenR x α) (qmemGiven x α))
  have e1 := qsym14_122Under (S := S) (qextMem α) hx
  have e2 := qsym14_122ExUnder (S := S) (qextMem α) hx                             -- ✱14·122
  qandI (qiffOfBoth (qeqIotaGiven α x) g2 (qimpIffTrans (qiotaMembers ha hx)       -- ✱51·14
      (qimpIffTransR (qimpIffTrans e1 e2) (QL.t4_3 _ _))))
    (qiffOfBoth g2 g3 (qimpIffTransL (QL.t4_3 _ _) (qimpIffTransR (qimpIffSymm e2) (QL.t4_3 _ _))))

/-- ✱51·15 `⊢ : y ∈ ι'x . ≡ . y = x` [✱51·11 . ✱20·33] Nothing is asked of x and y. -/
theorem q51_15 [Reducibility S] (y x : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => y ∈ₖ β) (y =ₖ x)) :=
  qiffSymm (qiotaIff (qextMemCls y) (qeqGivenR y x) (qput (qiffSymm (qmemUnit y x))))  -- ✱51·11.✱20·33

/-- ✱51·16 `⊢ . x ∈ ι'x` [✱51·15 . ✱13·15] x has the premise of ✱51·1 (`not_qthm_star51_16_without_given`). -/
theorem q51_16 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun β => x ∈ₖ β) :=
  QThm.mp ((Arg.isKind k).reflX hx) (qiffMpr (q51_15 x x))                          -- ✱51·15.✱13·15

/-- ✱51·161 `⊢ . ∃!ι'x` [✱51·16 . ✱10·24] x has the premise of ✱51·1 (`not_qthm_star51_161_without_given`). -/
theorem q51_161 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun β => ∃!ₖ β) :=
  QThm.mp (q51_16 hx) (qdescMono _ fun θ => Kind.ex_at (qextMem (Arg.app (.cls k) θ)) hx)  -- ✱51·16.✱10·24

/-- ✱51·17 for the class that ᗡ'ι is. -/
theorem qcdomIota [Reducibility S] : QThm S (symCdomCls (ιₖ : Sym V (.rel (.cls k) k)) =ₖ 𝐕ₖ) :=
  have h : ∀ φ, QThm S (symHolds (symUnit (Arg.app k φ)) ιₖ (Arg.app k φ)) := fun φ =>
    QThm.mp ((Arg.isKind (.cls k)).reflX (qkfunUnit.1 _)) (qiffMpr (q51_1 _ ((Arg.isKind k).red_p φ)))  -- ✱51·1.✱20·2
  QThm.mp (q10_11 fun φ => QThm.mp (qexOf (qextHoldsL ιₖ _) (qkfunUnit.1 _) (h φ))  -- [✱10·24]
    (qiffMpr (qsym33_131 ιₖ _))) (qiffMp (qsym24_14 (qkfunCdom.1 _)))              -- [✱33·131] [✱10·11] [✱24·14]
/-- ι is given by a predicative function. -/
theorem qgivenIota [Reducibility S] : QThm S (symGiven (ιₖ : Sym V (.rel (.cls k) k))) := (qkfunReferents 𝐈ₖ).given

/-- ✱51·17 `⊢ . ᗡ'ι = V`. PM's Dem., line by line, for the class that ᗡ'ι is (`qcdomIota`), which is then put for the
    description. -/
theorem q51_17 [Reducibility S] : QThm S (symDesc (ᗡₖ ʻₖ (ιₖ : Sym V (.rel (.cls k) k))) fun α => α =ₖ 𝐕ₖ) :=
  (qrelCdom.is qgivenIota).eqL .id qcdomIota

/-! ## ✱51·2 to ✱51·25 -/

/-- x ∈ α . ≡ . ŷ(y = x) ⊂ α, if H implies that a predicative function gives x. -/
theorem qunitSub [Reducibility S] {H : QF V} {x : Sym V k} (hx : QThm S (imp H (symGiven x))) (α : Sym V (.cls k)) :
    QThm S (imp H (iff (x ∈ₖ α) (symUnit x ⊂ₖ α))) :=
  calc (x ∈ₖ α)
      ≡[H] symAll (fun y => imp (y =ₖ x) (y ∈ₖ α)) := qimpIffSymm (qsym13_191Under (qextMem α) hx)  -- ✱13·191
    _ ≡ (symUnit x ⊂ₖ α) := q10_11_271 fun φ => QThm.mp (qiffSymm (qmemUnit (Arg.app k φ) x)) (QL.t4_84 _ _ _)
                                                                                  -- [✱51·15] [✱22·1]

/-- ✱51·2 `⊢ : x ∈ α . ≡ . ι'x ⊂ α`. PM's Dem., line by line (`qunitSub`). Nothing is asked of x and α: each member
    asserts that some φ! gives x. -/
theorem q51_2 [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (iff (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => β ⊂ₖ α)) :=
  qiotaIff (qextSubL α) (qmemGiven x α) (qunitSub (QL.t2_08 _) α)

/-- ✱51·21 `⊢ . x ∼∈ α − ι'x`. PM's Dem., line by line. ι'x has the whole proposition as its scope, as (ιx)(φx) has in
    a ≠ (ιx)(φx) (p. 182), and x therefore the premise of ✱51·1 (`not_qthm_star51_21_without_given`). With the scope
    x ∈ α − ι'x, inside the negation, nothing is asked of x (`check_star51_21_scope`). -/
theorem q51_21 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (symDesc (ιₖ ʻₖ x) fun β => x ∼∈ₖ α −ₖ β) :=
  QThm.mp (q51_16 hx) (qdescMono _ fun θ => qsyl (QL.t2_12 _) (QThm.mp               -- (1).Transp.✱51·16
    (qsyl (qiffMp (qsym22_32 α (Arg.app (.cls k) θ) x)) (QL.t3_27 _ _)) (QL.t2_16 _ _)))  -- ✱22·33·35 [✱3·27] (1)

/-- x ∼∈ α . ≡ . ŷ(y = x) ∩ α = Λ, if H implies that a predicative function gives x. -/
theorem qunitNull [Reducibility S] {H : QF V} {x : Sym V k} (hx : QThm S (imp H (symGiven x))) (α : Sym V (.cls k)) :
    QThm S (imp H (iff (x ∼∈ₖ α) (symUnit x ∩ₖ α =ₖ Λₖ))) :=
  qimpIffSymm
    (calc (symUnit x ∩ₖ α =ₖ Λₖ)
        ≡ symAll (fun y => imp (y ∈ₖ symUnit x) (y ∼∈ₖ α)) := qsym24_39 _ α          -- ✱24·39
      _ ≡ symAll (fun y => imp (y =ₖ x) (y ∼∈ₖ α)) :=
          q10_11_271 fun φ => QThm.mp (qmemUnit (Arg.app k φ) x) (QL.t4_84 _ _ _)   -- [✱51·15]
      _ ≡[H] (x ∼∈ₖ α) := qsym13_191Under (qextCompl α) hx)                          -- [✱13·191]

/-- ✱51·211 `⊢ : x ∼∈ α . ≡ . ι'x ∩ α = Λ`. PM's Dem., line by line (`qunitNull`). x has the premise of ✱51·1, for the
    implication from left to right (`not_qthm_star51_211_without_given`). -/
theorem q51_211 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (iff (x ∼∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => β ∩ₖ α =ₖ Λₖ)) :=
  qiotaIff (qextInterEqL α Λₖ) (qput hx) (qunitNull (QL.t2_08 _) α)

/-- α = γ − β is extensional in β. -/
theorem qextEqDiff [Reducibility S] (α γ : Sym V (.cls k)) : Kind.Ext S (Arg.el (.cls k)) fun β => α =ₖ γ −ₖ β :=
  qextEqTurn (F := fun β => γ −ₖ β) (qextDiffEq γ α)

/-- ✱51·22 `⊢ : α ∩ ι'x = Λ . α ∪ ι'x = β . ≡ . x ∈ β . α = β − ι'x`. PM's Dem., line by line. α has the premise that
    some φ! gives it, which PM does not print; it is for the implication from left to right
    (`not_qthm_star51_22_without_given`). Each member asserts it of x and β. -/
theorem q51_22 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) (x : Sym V k) (β : Sym V (.cls k)) :
    QThm S (iff (QF.and (symDesc (ιₖ ʻₖ x) fun γ => α ∩ₖ γ =ₖ Λₖ) (symDesc (ιₖ ʻₖ x) fun γ => α ∪ₖ γ =ₖ β))
      (QF.and (x ∈ₖ β) (symDesc (ιₖ ʻₖ x) fun γ => α =ₖ β −ₖ γ))) :=
  let H : QF V := QF.and (symGiven x) (symGiven β)
  have hx : QThm S (imp H (symGiven x)) := QL.t3_26 _ _
  qiffOfBoth (r := H) (qandMono (qiotaGiven x _) (qdescOut _ fun _ => qeqGivenR _ β))
    (qsyl (QL.t3_26 _ _) (qcomp (qmemGiven x β) (qmemGivenR x β)))
    (qimpIffTrans (Kind.qimpAndIffCongr (qiotaUnder hx (qextInterEq α Λₖ)) (qiotaUnder hx ((qextUnionEq β).2 α)))
      (qimpIffTrans (qsym24_47 (symUnit x) (qput hα) (QL.t3_27 _ _))                -- ✱24·47
        (qimpIffSymm (Kind.qimpAndIffCongr (qunitSub hx β) (qiotaUnder hx (qextEqDiff α β))))))  -- [✱51·2]

/-- (α − β) ∪ β = β ∪ α, from ✱22·91 -/
theorem qdiffUnion [Reducibility S] (α β : Sym V (.cls k)) : QThm S ((α −ₖ β) ∪ₖ β =ₖ β ∪ₖ α) :=
  qsymEqTrans (qsym22_57 _ _) (qsymEqSymm (qsym22_91 β α))

/-- ✱51·221 `⊢ : x ∈ α . ≡ . (α − ι'x) ∪ ι'x = α`. PM's Dem., line by line; for ✱22·91 the terms of (α − ι'x) ∪ ι'x
    are turned. ι'x is printed twice in the second member and is two descriptions there. Nothing is asked of x and α.
    -/
theorem q51_221 [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (iff (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x) fun γ => (α −ₖ β) ∪ₖ γ =ₖ α)) :=
  let H : QF V := QF.and (symGiven x) (symGiven α)
  have hx : QThm S (imp H (symGiven x)) := QL.t3_26 _ _
  have e1 : ∀ γ, Kind.Ext S (Arg.el (.cls k)) fun β => (α −ₖ β) ∪ₖ γ =ₖ α := fun γ β β' =>
    qsyl (qsymEqH (qgivenUnion _ _) (qgivenUnion _ _) fun φ => qimpIffTransL (qsym22_34 _ γ _) (qimpIffTransR
      (qorUnder (qimpIffTransL (qsym22_32 α β _) (qimpIffTransR (Kind.qimpAndIffCongr (qput (QL.t4_2 _))
        (qnegUnder (qextMemCls (Arg.app k φ) β β'))) (qiffSymm (qsym22_32 α β' _)))) (qput (QL.t4_2 _)))
      (qiffSymm (qsym22_34 _ γ _)))) ((Arg.isKind (.cls k)).congrL _ _ α)
  qiffOfBoth (r := H) (qcomp (qmemGiven x α) (qmemGivenR x α))
    (qcomp (qiotaGiven x _) (qdescOut _ fun _ => qdescOut _ fun _ => qeqGivenR _ α))
    (calc (x ∈ₖ α)
        ≡[H] (symUnit x ⊂ₖ α) := qunitSub hx α                                     -- ✱51·2
      _ ≡[H] (symUnit x ∪ₖ α =ₖ α) := qsym22_62 (symUnit x) (QL.t3_27 _ _)           -- [✱22·62]
      _ ≡ ((α −ₖ symUnit x) ∪ₖ symUnit x =ₖ α) :=
          QThm.mp (qsymEqSymm (qdiffUnion α (symUnit x))) ((Arg.isKind (.cls k)).congrL _ _ α)  -- [✱22·91]
      _ ≡[H] symDesc (ιₖ ʻₖ x) (fun β => symDesc (ιₖ ʻₖ x) fun γ => (α −ₖ β) ∪ₖ γ =ₖ α) :=
          qimpIffSymm (qiota2Under hx hx e1 fun _ => (qextUnionEq α).2 _))

/-- ✱51·222 `⊢ : x ∼∈ α . ≡ . α − ι'x = α` [✱51·211 . ✱24·313] x and α have the premise that some φ! gives them, which
    PM does not print; it is for the implication from left to right (`not_qthm_star51_222_without_given_x`,
    `not_qthm_star51_222_without_given_alpha`). -/
theorem q51_222 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) {α : Sym V (.cls k)}
    (hα : QThm S (symGiven α)) : QThm S (iff (x ∼∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => α −ₖ β =ₖ α)) :=
  qiotaIff (qextDiffEq α α) (qput hx) (qimpIffTrans (qunitNull (QL.t2_08 _) α)      -- ✱51·211
    (qimpIffTransL (qnullComm _ _) (qsym24_313 (symUnit x) (qput hα))))           -- ✱24·313

/-- ẑ(z = x) = ẑ(z = y) . ≡ . x = y, if H implies that a predicative function gives x. -/
theorem qunitEq [Reducibility S] {H : QF V} {x y : Sym V k} (hx : QThm S (imp H (symGiven x))) :
    QThm S (imp H (iff (symUnit x =ₖ symUnit y) (x =ₖ y))) :=
  calc (symUnit x =ₖ symUnit y)
      ≡ symAll (fun z => iff (z =ₖ x) (z =ₖ y)) := qiffTrans (qsym20_43 (qkfunUnit.1 x) (qkfunUnit.1 y))
        (q10_11_271 fun _ => qiffIffCongr (qmemUnit _ x) (qmemUnit _ y))           -- ✱20·31.✱51·15
    _ ≡[H] (x =ₖ y) := qsyl hx (qgivenImp (G := fun x => iff (symAll fun z => iff (z =ₖ x) (z =ₖ y)) (x =ₖ y))
        (Kind.ext_iff (Kind.ext_all fun _ => Kind.ext_iff (Kind.ext_eqR (Arg.isKind k) _) (Kind.ext_const _))
          (Kind.ext_eqL (Arg.isKind k) y))
        (fun φ => (Arg.isKind k).s183 ((Arg.isKind k).red_p φ) y) x)              -- [✱13·183] (1)

/-- ✱51·23, line (1): ι'x = ι'y . ≡ . x = y -/
theorem qiotaEq [Reducibility S] (x y : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β) (x =ₖ y)) :=
  qiffOfBoth (r := QF.and (symGiven x) (symGiven y)) (qiota2Given x y _) (qcomp (qeqGivenL x y) (qeqGivenR x y))
    (qimpIffTrans (qiota2Under (QL.t3_26 _ _) (QL.t3_27 _ _) (Kind.ext_eqL (Arg.isKind (.cls k)))
      (Kind.ext_eqR (Arg.isKind (.cls k)))) (qunitEq (QL.t3_26 _ _)))

/-- ✱51·23 `⊢ : ι'x = ι'y . ≡ . y ∈ ι'x . ≡ . x ∈ ι'y . ≡ . x = y`. PM's Dem., line by line; line (1) is `qiotaEq`.
    Nothing is asked of x and y. -/
theorem q51_23 [Reducibility S] (x y : Sym V k) :
    QThm S (QF.and (QF.and
      (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => α =ₖ β) (symDesc (ιₖ ʻₖ x) fun α => y ∈ₖ α))
      (iff (symDesc (ιₖ ʻₖ x) fun α => y ∈ₖ α) (symDesc (ιₖ ʻₖ y) fun α => x ∈ₖ α)))
      (iff (symDesc (ιₖ ʻₖ y) fun α => x ∈ₖ α) (x =ₖ y))) :=
  have a := qiotaEq (S := S) x y                                                  -- (1)
  have b := q51_15 (S := S) x y                                                   -- [✱51·15] (2)
  have c := qiffTrans (qsym13_16 (S := S) x y) (qiffSymm (q51_15 y x))              -- [(1).✱13·16] (3)
  qandI (qandI (qiffTrans a c) (qiffTrans (qiffSymm c) (qiffSymm b))) b

/-- ✱51·231 `⊢ : ι'x ∩ ι'y = Λ . ≡ . x ≠ y`. PM's Dem., line by line. x and y have the premise of ✱51·1, for the
    implication from right to left (`not_qthm_star51_231_without_given_x`, `not_qthm_star51_231_without_given_y`). -/
theorem q51_231 [Reducibility S] {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => α ∩ₖ β =ₖ Λₖ) (x ≠ₖ y)) :=
  have p : QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => α ∩ₖ β =ₖ Λₖ)
      (symUnit x ∩ₖ symUnit y =ₖ Λₖ)) := QThm.mp hx (qiota2Under (QL.t2_08 _) (qput hy)
        (fun β => qextInterEqL β Λₖ) (fun α => qextInterEq α Λₖ))
  qiffTrans p (calc (symUnit x ∩ₖ symUnit y =ₖ Λₖ)
      ≡ (symUnit x ⊂ₖ −ₖ(symUnit y)) := qiffSymm (qsym24_311 _ _)                     -- ✱24·311
    _ ≡ symAll (fun z => imp (z =ₖ x) (z ≠ₖ y)) := q10_11_271 fun φ => qimpIffCongr (qmemUnit _ x)
        (qiffTrans (qsym22_35 (symUnit y) ((Arg.isKind k).red_p φ)) (qiffNeg (qmemUnit _ y)))  -- [✱51·15]
    _ ≡ (x ≠ₖ y) := (Arg.isKind k).s191 (ψ := fun z => z ≠ₖ y)
        (fun z z' => qsyl (qextIdent.1 y z z') (qiffMp (QL.t4_11 _ _))) hx)        -- [✱13·191]

/-- ✱51·232 `⊢ :. z ∈ (ι'x ∪ ι'y) . ≡ : z = x . ∨ . z = y` [✱22·34 . ✱51·15] x and y have the premise of ✱51·1, for
    the implication from right to left (`not_qthm_star51_232_without_given_x`, `not_qthm_star51_232_without_given_y`).
    -/
theorem q51_232 [Reducibility S] (z : Sym V k) {x y : Sym V k} (hx : QThm S (symGiven x)) (hy : QThm S (symGiven y)) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => z ∈ₖ α ∪ₖ β) (.or (z =ₖ x) (z =ₖ y))) :=
  qiffTrans (QThm.mp hx (qiota2Under (QL.t2_08 _) (qput hy) (qextMemUnion z).1 (qextMemUnion z).2))
    (qiffTrans (qsym22_34 _ _ z) (qorIffCongr (qmemUnit z x) (qmemUnit z y)))      -- ✱22·34.✱51·15

/-- ✱51·233 `⊢ :: α = ι'x ∪ ι'y . ⊃ :. (z) :. z ∈ α . ≡ : z = x . ∨ . z = y` [✱51·232 . ✱10·11 . ✱20·18] The lines of
    ✱51·232 are used for the classes ŷ(y = x). Nothing is asked of x and y, since the hypothesis asserts that some φ!
    gives them. -/
theorem q51_233 [Reducibility S] (α : Sym V (.cls k)) (x y : Sym V k) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
      (symAll fun z => iff (z ∈ₖ α) (.or (z =ₖ x) (z =ₖ y)))) :=
  have g := qiota2Given (S := S) x y fun β γ => α =ₖ β ∪ₖ γ
  have u := qiota2Under (S := S) (H := QF.and (symGiven x) (symGiven y)) (QL.t3_26 _ _) (QL.t3_27 _ _)
    (G := fun β γ => α =ₖ β ∪ₖ γ) (fun β => qextEqTurn (F := fun α => α ∪ₖ β) ((qextUnionEq _).1 β))
    (fun β => qextEqTurn ((qextUnionEq _).2 β))
  qsyl (qimpOfUnder g u) (q10_11_21 fun φ => qimpIffTransR (qextMemCls (Arg.app k φ) α _)  -- ✱10·11.✱20·18
    (qiffTrans (qsym22_34 _ _ _) (qorIffCongr (qmemUnit _ x) (qmemUnit _ y))))    -- ✱51·232

/-- α = ι'x ∪ ι'y asserts that predicative functions give x and y. -/
theorem qpairGiven [Reducibility S] (α : Sym V (.cls k)) (x y : Sym V k) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
      (QF.and (symGiven x) (symGiven y))) := qiota2Given x y _

/-- ✱51·234 `⊢ :: α = ι'x ∪ ι'y . ⊃ :. z ∈ α . ⊃_z . φz : ≡ . φx . φy`. PM's Dem., line by line. PM's φ is `ψ`. It has
    the premise that identical z have equivalent φz, which PM does not print (`not_qthm_star51_234_without_ext`);
    where z is a term this is ✱13·12 (`Kind.ext_ind`). -/
theorem q51_234 [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) (α : Sym V (.cls k))
    (x y : Sym V k) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
      (iff (symAll fun z => imp (z ∈ₖ α) (ψ z)) (QF.and (ψ x) (ψ y)))) :=
  let H : QF V := symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ
  calc symAll (fun z => imp (z ∈ₖ α) (ψ z))
      ≡[H] symAll (fun z => imp (.or (z =ₖ x) (z =ₖ y)) (ψ z)) := Kind.qimpAll fun φ => qsyl (qsyl (q51_233 α x y)
        (q10_1 (fun φ => iff (Arg.app k φ ∈ₖ α) (.or (Arg.app k φ =ₖ x) (Arg.app k φ =ₖ y))) φ)) (QL.t4_84 _ _ _)
                                                                                  -- ✱51·233
    _ ≡ symAll (fun z => QF.and (imp (z =ₖ x) (ψ z)) (imp (z =ₖ y) (ψ z))) :=
        q10_11_271 fun _ => qiffSymm (QL.t4_77 _ _ _)                             -- [✱4·77]
    _ ≡ QF.and (symAll fun z => imp (z =ₖ x) (ψ z)) (symAll fun z => imp (z =ₖ y) (ψ z)) := q10_22 _ _  -- [✱10·22]
    _ ≡[H] QF.and (ψ x) (ψ y) := Kind.qimpAndIffCongr
        (qsym13_191Under hψ (qsyl (qpairGiven α x y) (QL.t3_26 _ _)))
        (qsym13_191Under hψ (qsyl (qpairGiven α x y) (QL.t3_27 _ _)))             -- [✱13·191]

/-- ✱51·235 `⊢ :: α = ι'x ∪ ι'y . ⊃ :. (∃z) . z ∈ α . φz . ≡ : φx . ∨ . φy`. PM's Dem., line by line. PM's φ is `ψ`,
    with the premise of ✱51·234 (`not_qthm_star51_235_without_ext`). -/
theorem q51_235 [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) (α : Sym V (.cls k))
    (x y : Sym V k) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
      (iff (symEx fun z => QF.and (z ∈ₖ α) (ψ z)) (.or (ψ x) (ψ y)))) :=
  let H : QF V := symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ
  calc symEx (fun z => QF.and (z ∈ₖ α) (ψ z))
      ≡[H] symEx (fun z => QF.and (.or (z =ₖ x) (z =ₖ y)) (ψ z)) := Kind.qimpEx fun φ => qsyl (qsyl (q51_233 α x y)
        (q10_1 (fun φ => iff (Arg.app k φ ∈ₖ α) (.or (Arg.app k φ =ₖ x) (Arg.app k φ =ₖ y))) φ)) (QL.t4_36 _ _ _)
                                                                                  -- ✱51·233
    _ ≡ symEx (fun z => .or (QF.and (z =ₖ x) (ψ z)) (QF.and (z =ₖ y) (ψ z))) :=
        q10_11_281 fun _ => qandOrL _ _ _                                         -- [✱4·4]
    _ ≡ .or (symEx fun z => QF.and (z =ₖ x) (ψ z)) (symEx fun z => QF.and (z =ₖ y) (ψ z)) :=
        qiffSymm (q10_42 _ _)                                                     -- [✱10·42]
    _ ≡[H] .or (ψ x) (ψ y) := qorUnder
        (qsym13_195Under hψ (qsyl (qpairGiven α x y) (QL.t3_26 _ _)))
        (qsym13_195Under hψ (qsyl (qpairGiven α x y) (QL.t3_27 _ _)))             -- [✱13·195]

/-- ✱51·236 `⊢ :. z ∈ ι'x ∪ β . ≡ : z = x . ∨ . z ∈ β` [✱22·34 . ✱51·15] x has the premise of ✱51·1, for the
    implication from right to left (`not_qthm_star51_236_without_given`). -/
theorem q51_236 [Reducibility S] (z : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x)) (β : Sym V (.cls k)) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => z ∈ₖ α ∪ₖ β) (.or (z =ₖ x) (z ∈ₖ β))) :=
  qiffTrans (QThm.mp hx (qiotaUnder (QL.t2_08 _) ((qextMemUnion z).1 β)))
    (qiffTrans (qsym22_34 _ β z) (qorIffCongr (qmemUnit z x) (QL.t4_2 _)))         -- ✱22·34.✱51·15

/-- α = ι'x ∪ β asserts that a predicative function gives x. -/
theorem qaddGiven [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun γ => α =ₖ γ ∪ₖ β) (symGiven x)) := qiotaGiven x _

/-- ✱51·237 `⊢ :: α = ι'x ∪ β . ⊃ :. (z) :. z ∈ α . ≡ : z = x . ∨ . z ∈ β` [✱51·236 . ✱10·11 . ✱20·18] As ✱51·233. -/
theorem q51_237 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun γ => α =ₖ γ ∪ₖ β) (symAll fun z => iff (z ∈ₖ α) (.or (z =ₖ x) (z ∈ₖ β)))) :=
  qsyl (qimpOfUnder (qaddGiven α x β) (qiotaUnder (QL.t2_08 _)
      (qextEqTurn (F := fun γ => γ ∪ₖ β) ((qextUnionEq α).1 β))))
    (q10_11_21 fun φ => qimpIffTransR (qextMemCls (Arg.app k φ) α _)               -- ✱10·11.✱20·18
      (qiffTrans (qsym22_34 _ β _) (qorIffCongr (qmemUnit _ x) (QL.t4_2 _))))     -- ✱51·236

/-- ✱51·238 `⊢ :: α = ι'x ∪ β . ⊃ :. z ∈ α . ⊃_z . φz : ≡ : φx : z ∈ β . ⊃_z . φz`. PM's Dem., line by line. PM's φ is
    `ψ`, with the premise of ✱51·234 (`not_qthm_star51_238_without_ext`). -/
theorem q51_238 [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) (α : Sym V (.cls k))
    (x : Sym V k) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun γ => α =ₖ γ ∪ₖ β)
      (iff (symAll fun z => imp (z ∈ₖ α) (ψ z)) (QF.and (ψ x) (symAll fun z => imp (z ∈ₖ β) (ψ z))))) :=
  let H : QF V := symDesc (ιₖ ʻₖ x) fun γ => α =ₖ γ ∪ₖ β
  calc symAll (fun z => imp (z ∈ₖ α) (ψ z))
      ≡[H] symAll (fun z => imp (.or (z =ₖ x) (z ∈ₖ β)) (ψ z)) := Kind.qimpAll fun φ => qsyl (qsyl (q51_237 α x β)
        (q10_1 (fun φ => iff (Arg.app k φ ∈ₖ α) (.or (Arg.app k φ =ₖ x) (Arg.app k φ ∈ₖ β))) φ)) (QL.t4_84 _ _ _)
                                                                                  -- ✱51·237
    _ ≡ symAll (fun z => QF.and (imp (z =ₖ x) (ψ z)) (imp (z ∈ₖ β) (ψ z))) :=
        q10_11_271 fun _ => qiffSymm (QL.t4_77 _ _ _)                             -- [✱4·77]
    _ ≡ QF.and (symAll fun z => imp (z =ₖ x) (ψ z)) (symAll fun z => imp (z ∈ₖ β) (ψ z)) := q10_22 _ _  -- [✱10·22]
    _ ≡[H] QF.and (ψ x) (symAll fun z => imp (z ∈ₖ β) (ψ z)) := Kind.qimpAndIffCongr
        (qsym13_191Under hψ (qaddGiven α x β)) (qput (QL.t4_2 _))                  -- [✱13·191]

/-- ✱51·239 `⊢ :: α = ι'x ∪ β . ⊃ :. (∃z) . z ∈ α . φz . ≡ : φx . ∨ . (∃z) . z ∈ β . φz`. PM's Dem., line by line.
    PM's φ is `ψ`, with the premise of ✱51·234 (`not_qthm_star51_239_without_ext`). -/
theorem q51_239 [Reducibility S] {ψ : Sym V k → QF V} (hψ : Kind.Ext S (Arg.el k) ψ) (α : Sym V (.cls k))
    (x : Sym V k) (β : Sym V (.cls k)) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun γ => α =ₖ γ ∪ₖ β)
      (iff (symEx fun z => QF.and (z ∈ₖ α) (ψ z)) (.or (ψ x) (symEx fun z => QF.and (z ∈ₖ β) (ψ z))))) :=
  let H : QF V := symDesc (ιₖ ʻₖ x) fun γ => α =ₖ γ ∪ₖ β
  calc symEx (fun z => QF.and (z ∈ₖ α) (ψ z))
      ≡[H] symEx (fun z => QF.and (.or (z =ₖ x) (z ∈ₖ β)) (ψ z)) := Kind.qimpEx fun φ => qsyl (qsyl (q51_237 α x β)
        (q10_1 (fun φ => iff (Arg.app k φ ∈ₖ α) (.or (Arg.app k φ =ₖ x) (Arg.app k φ ∈ₖ β))) φ)) (QL.t4_36 _ _ _)
                                                                                  -- ✱51·237
    _ ≡ symEx (fun z => .or (QF.and (z =ₖ x) (ψ z)) (QF.and (z ∈ₖ β) (ψ z))) :=
        q10_11_281 fun _ => qandOrL _ _ _                                         -- [✱4·4]
    _ ≡ .or (symEx fun z => QF.and (z =ₖ x) (ψ z)) (symEx fun z => QF.and (z ∈ₖ β) (ψ z)) :=
        qiffSymm (q10_42 _ _)                                                     -- [✱10·42]
    _ ≡[H] .or (ψ x) (symEx fun z => QF.and (z ∈ₖ β) (ψ z)) := qorUnder
        (qsym13_195Under hψ (qaddGiven α x β)) (qput (QL.t4_2 _))                  -- [✱13·195]

/-- ✱51·24 `⊢ :. ι'y ⊂ ι'x ∪ β . ≡ : y = x . ∨ . y ∈ β`. PM's Dem., line by line. x has the premise of ✱51·1, for the
    implication from right to left (`not_qthm_star51_24_without_given`); each member asserts it of y. -/
theorem q51_24 [Reducibility S] (y : Sym V k) {x : Sym V k} (hx : QThm S (symGiven x)) (β : Sym V (.cls k)) :
    QThm S (iff (symDesc (ιₖ ʻₖ y) fun α => symDesc (ιₖ ʻₖ x) fun γ => α ⊂ₖ γ ∪ₖ β) (.or (y =ₖ x) (y ∈ₖ β))) :=
  have eR : ∀ α : Sym V (.cls k), Kind.Ext S (Arg.el (.cls k)) fun γ => α ⊂ₖ γ ∪ₖ β := fun _ =>
    Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) ((qextMemUnion _).1 β)
  qiffSymm (qiotaIff (x := y) (Kind.ext_desc _ fun _ => qextSubL _)
    (QThm.mp (qandI (qeqGivenL y x) (qmemGiven y β)) (qiffMp (QL.t4_77 _ _ _)))
    (qimpIffSymm
      (calc (symDesc (ιₖ ʻₖ x) fun γ => symUnit y ⊂ₖ γ ∪ₖ β)
          ≡ symAll (fun z => imp (z ∈ₖ symUnit y) (.or (z =ₖ x) (z ∈ₖ β))) :=
            qiffTrans (QThm.mp hx (qiotaUnder (QL.t2_08 _) (eR _))) (q10_11_271 fun _ => QThm.mp
              (qiffTrans (qsym22_34 _ β _) (qorIffCongr (qmemUnit _ x) (QL.t4_2 _))) (QL.t4_85 _ _ _))  -- ✱51·236
        _ ≡ symAll (fun z => imp (z =ₖ y) (.or (z =ₖ x) (z ∈ₖ β))) :=
            q10_11_271 fun _ => QThm.mp (qmemUnit _ y) (QL.t4_84 _ _ _)              -- [✱51·15]
        _ ≡[symGiven y] .or (y =ₖ x) (y ∈ₖ β) := qsym13_191Under (ψ := fun z => .or (z =ₖ x) (z ∈ₖ β))
            (qextOr (qextIdent.1 x) (qextMem β)) (QL.t2_08 _))))                     -- [✱13·191]

/-- ✱51·25 `⊢ : α ⊂ ι'x ∪ β . x ∼∈ α . ⊃ . α ⊂ β` [✱51·211 . ✱24·49] -/
theorem q51_25 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) (β : Sym V (.cls k)) :
    QThm S (imp (QF.and (symDesc (ιₖ ʻₖ x) fun γ => α ⊂ₖ γ ∪ₖ β) (x ∼∈ₖ α)) (α ⊂ₖ β)) :=
  have eR : Kind.Ext S (Arg.el (.cls k)) fun γ => α ⊂ₖ γ ∪ₖ β :=
    Kind.ext_all fun _ => Kind.ext_imp (Kind.ext_const _) ((qextMemUnion _).1 β)
  have g := qsyl (QL.t3_26 _ (x ∼∈ₖ α)) (qiotaGiven (S := S) x fun γ => α ⊂ₖ γ ∪ₖ β)
  qimpMpH (qsyl (QL.t3_26 _ _) (qimpOfUnder (qiotaGiven x _) (qiotaUnder (QL.t2_08 _) eR)))
    (qsyl (qsyl (qmpIff (QL.t3_27 _ _) (qimpIffTransR (qunitNull g α) (qnullComm _ _)))  -- ✱51·211
      (qsym24_49 α (symUnit x) β)) (QL.t3_26 _ _))                                -- ✱24·49

/-! ## ✱51·3 to ✱51·37 -/

/-- ✱51·3 `⊢ : y ∈ α . y ≠ x . ≡ . y ∈ α − ι'x` [✱51·15 . ✱22·33·35] x has the premise of ✱51·1, for the implication
    from left to right (`not_qthm_star51_3_without_given`). -/
theorem q51_3 [Reducibility S] (y : Sym V k) (α : Sym V (.cls k)) {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (iff (QF.and (y ∈ₖ α) (y ≠ₖ x)) (symDesc (ιₖ ʻₖ x) fun β => y ∈ₖ α −ₖ β)) :=
  qiotaIff (Kind.ext_of_iff (fun β => qsym22_32 α β y) (Kind.ext_and (Kind.ext_const _)
      (fun β β' => qsyl (qextMemCls y β β') (qiffMp (QL.t4_11 _ _))))) (qput hx)
    (qput (qiffSymm (qiffTrans (qsym22_32 α (symUnit x) y) (qandCongrR _ (qiffNeg (qmemUnit y x))))))
                                                                                  -- ✱51·15.✱22·33·35

/-- ✱51·31 `⊢ : ∃!α ∩ ι'x . ≡ . ι'x ⊂ α . ≡ . α ∩ ι'x = ι'x . ≡ . x ∈ α`. PM's Dem., line by line; in (3) the factors
    of ι'x ∩ α are exchanged. Nothing is asked of α and x. -/
theorem q51_31 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (QF.and (QF.and
      (iff (symDesc (ιₖ ʻₖ x) fun β => ∃!ₖ α ∩ₖ β) (symDesc (ιₖ ʻₖ x) fun β => β ⊂ₖ α))
      (iff (symDesc (ιₖ ʻₖ x) fun β => β ⊂ₖ α)
        (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x) fun γ => α ∩ₖ β =ₖ γ)))
      (iff (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x) fun γ => α ∩ₖ β =ₖ γ) (x ∈ₖ α))) :=
  have g : QThm S (imp (symGiven x) (symGiven x)) := QL.t2_08 _
  have h1 : QThm S (iff (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => ∃!ₖ α ∩ₖ β)) :=
    qiotaIff (qextNonemptyInter α) (qmemGiven x α) (qimpIffSymm
      (calc (∃!ₖ α ∩ₖ symUnit x)
          ≡ symEx (fun y => QF.and (y ∈ₖ α) (y =ₖ x)) := q10_11_281 fun _ =>
            qiffTrans (qsym22_33 α _ _) (qandCongrR _ (qmemUnit _ x))              -- ✱22·33.✱51·15
        _ ≡ symEx (fun y => QF.and (y =ₖ x) (y ∈ₖ α)) := q10_11_281 fun _ => QL.t4_3 _ _
        _ ≡[symGiven x] (x ∈ₖ α) := qsym13_195Under (qextMem α) g))                -- [✱13·195] (1)
  have h2 := q51_2 (S := S) x α                                                   -- [✱51·2] (2)
  have h3 : QThm S (iff (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ x) fun γ => α ∩ₖ β =ₖ γ)) :=
    qiffOfBoth (qmemGiven x α) (qiotaGiven x _) (qimpIffTrans (qunitSub g α)
      (qimpIffTrans (qsym22_621 α (qput (qkfunUnit.1 x)))                          -- [✱22·621] (3)
        (qimpIffTransL (QThm.mp (qsym22_51 _ _) ((Arg.isKind (.cls k)).congrL _ _ (symUnit x)))
          (qimpIffSymm (qiota2Under g g (fun γ => qextInterEq α γ) fun _ => Kind.ext_eqR (Arg.isKind (.cls k)) _)))))
  qandI (qandI (qiffTrans (qiffSymm h1) h2) (qiffTrans (qiffSymm h2) h3)) (qiffSymm h3)  -- (1).(2).(3)

/-- ✱51·34 `⊢ : x ∈ α . ≡ . −α ⊂ −ι'x` [✱51·2 . ✱22·81] -/
theorem q51_34 [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (iff (x ∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => −ₖα ⊂ₖ −ₖβ)) :=
  qiffTrans (q51_2 x α) (qdescIff _ fun θ => qsym22_81 (Arg.app (.cls k) θ) α)  -- ✱51·2.✱22·81

/-- ✱51·35 `⊢ : x ∼∈ α . ≡ . ι'x ⊂ −α` [✱51·2 . ✱22·35] x has the premise of ✱51·1, for the implication from left to
    right (`not_qthm_star51_35_without_given`). -/
theorem q51_35 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (iff (x ∼∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => β ⊂ₖ −ₖα)) :=
  qiffTrans (qiffSymm (qsym22_35 α hx)) (q51_2 x (−ₖα))                             -- ✱51·2.✱22·35

/-- ✱51·36 `⊢ : x ∼∈ α . ≡ . α ⊂ −ι'x` [✱51·35 . ✱22·811] x has the premise of ✱51·1, for the implication from left to
    right (`not_qthm_star51_36_without_given`). -/
theorem q51_36 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (α : Sym V (.cls k)) :
    QThm S (iff (x ∼∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => α ⊂ₖ −ₖβ)) :=
  qiffTrans (q51_35 hx α) (qdescIff _ fun θ => qsym22_811 (Arg.app (.cls k) θ) α)  -- ✱51·35.✱22·811

/-- ✱51·37 `⊢ . α = x̂(ι'x ⊂ α)` [✱51·2 . ✱20·33] The identity asserts that some φ! gives α: α has that premise, which
    PM does not print (`not_qthm_star51_37_without_given`). -/
theorem q51_37 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) :
    QThm S (α =ₖ fun x => symDesc (ιₖ ʻₖ x) fun β => β ⊂ₖ α) :=
  have e : Kind.Ext S (Arg.el k) fun x => symDesc (ιₖ ʻₖ x) fun β => β ⊂ₖ α :=
    qextDescCond (fun β x => symHolds β ιₖ x) (fun β => qextHoldsR ιₖ β) _
  qsymEqI hα (Arg.given_of_ext e) fun φ => qiffTrans (q51_2 (Arg.app k φ) α)       -- ✱51·2
    (qiffSymm (qsym20_3 e ((Arg.isKind k).red_p φ)))                              -- .✱20·33

/-! ## ✱51·4 to ✱51·43 -/

/-- ✱51·4 `⊢ : ∃!α . α ⊂ ι'x . ≡ . α = ι'x`. PM's Dem., line by line. Nothing is asked of α and x: ∃!α asserts that
    some φ! gives α. -/
theorem q51_4 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (iff (QF.and (∃!ₖ α) (symDesc (ιₖ ʻₖ x) fun β => α ⊂ₖ β)) (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)) :=
  let H : QF V := QF.and (symGiven α) (symGiven x)
  have ha : QThm S (imp H (symGiven α)) := QL.t3_26 _ _
  have hx : QThm S (imp H (symGiven x)) := QL.t3_27 _ _
  have gα : QThm S (imp (∃!ₖ α) (symGiven α)) := QThm.mp (q10_11 fun _ => qmemGivenR _ α) (qiffMp (q10_23 _ _))
  qiffOfBoth (r := H) (qandMono gα (qiotaGiven x _)) (qeqIotaGiven α x)
    (calc (QF.and (∃!ₖ α) (symDesc (ιₖ ʻₖ x) fun β => α ⊂ₖ β))
        ≡[H] QF.and (∃!ₖ α) (symAll fun y => imp (y ∈ₖ α) (y =ₖ x)) := Kind.qimpAndIffCongr (qput (QL.t4_2 _))
              (qimpIffTransR (qiotaUnder hx (qextSubR α)) (q10_11_271 fun _ => QThm.mp (qmemUnit _ x) (QL.t4_85 _ _ _)))
                                                                                  -- ✱24·5.✱51·15
      _ ≡[H] symAll (fun y => iff (y ∈ₖ α) (y =ₖ x)) := qimpIffTransL (QL.t4_3 _ _) (qimpIffSymm (qimpIffTrans
          (qsym14_122Under (qextMem α) hx) (qsym14_122ExUnder (qextMem α) hx)))    -- [✱14·122]
      _ ≡[H] symDesc (ιₖ ʻₖ x) (fun β => α =ₖ β) := qimpIffSymm (qiotaMembers ha hx))  -- [✱51·11.✱20·33]

/-- ✱51·401 `⊢ :. α ⊂ ι'x . ≡ : α = Λ . ∨ . α = ι'x`. PM's Dem., line by line. α has the premise that some φ! gives
    it, for the implication from left to right, and x for the one from right to left; PM prints neither
    (`not_qthm_star51_401_without_given_alpha`, `not_qthm_star51_401_without_given_x`). -/
theorem q51_401 [Reducibility S] {α : Sym V (.cls k)} (hα : QThm S (symGiven α)) {x : Sym V k}
    (hx : QThm S (symGiven x)) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => α ⊂ₖ β) (.or (α =ₖ Λₖ) (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β))) :=
  have n : QThm S (iff (∃!ₖ α) (α ≠ₖ Λₖ)) := QThm.mp hα (qsym24_54Under (QL.t2_08 _))
  have h1 : QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => α ⊂ₖ β)
      (.or (α =ₖ Λₖ) (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β))) :=
    QThm.mp (qsyl (qiffMp (qiffTrans (QL.t4_3 _ _) (qandCongrL _ (qiffSymm n)))) (qiffMp (q51_4 α x)))
      (qiffMp (QL.t5_6 _ _ _))                                                    -- ✱51·4.✱5·6 (1)
  have i := qrelIota.is hx
  have h2 : QThm S (imp (.or (α =ₖ Λₖ) (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)) (symDesc (ιₖ ʻₖ x) fun β => α ⊂ₖ β)) :=
    qsyl (QThm.mp (qandI (qmprIff (qput (qsym24_12 (symUnit x))) (qextSubL (symUnit x) α Λₖ))
        (qsyl (qiffMp (i.at (Kind.ext_eqR (Arg.isKind (.cls k)) α)))
          (qmprIff (qput (qsym22_42 (symUnit x))) (qextSubL (symUnit x) α (symUnit x))))) (QL.t3_44 _ _ _))
      (qiffMpr (i.at (qextSubR α)))                                               -- ✱24·12.✱22·42 (2)
  qiffI h1 h2                                                                     -- (1).(2)

/-- (2) of ✱51·41 in its last lines: `y = x . ∨ . y = z : z = x . ∨ . z = y : ⊃ . y = z`. -/
theorem qeitherSame [Reducibility S] (x y z : Sym V k) :
    QThm S (imp (QF.and (.or (y =ₖ x) (y =ₖ z)) (.or (z =ₖ x) (z =ₖ y))) (y =ₖ z)) :=
  have h1 : QThm S (iff (QF.and (.or (y =ₖ x) (y =ₖ z)) (.or (z =ₖ x) (z =ₖ y)))
      (.or (y =ₖ z) (QF.and (y =ₖ x) (z =ₖ x)))) :=
    qiffTrans (qandIffCongr (QL.t4_31 _ _) (qiffTrans (QL.t4_31 _ _) (qorIffCongr (qsym13_16 z y) (QL.t4_2 _))))
      (qiffSymm (QL.t4_41 _ _ _))                                                 -- [✱13·16.✱4·41]
  have h2 : QThm S (imp (QF.and (y =ₖ x) (z =ₖ x)) (y =ₖ z)) :=
    qsyl (qandMono (QL.t2_08 _) ((Arg.isKind k).symm z x)) ((Arg.isKind k).trans y x z)  -- ✱13·172
  qsyl (qiffMp h1) (QThm.mp (qandI (QL.t2_08 _) h2) (QL.t3_44 _ _ _))              -- [✱13·172.✱2·621]

/-- If H implies that a predicative function gives y and that γ = β, and ẑ(z = y) ⊂ γ, then H implies y ∈ β, by the
    class form of ✱51·2 (`qunitSub`). Where this is used, the inclusion is had by ✱22·58. -/
theorem qmemOfUnion [Reducibility S] {H : QF V} {y : Sym V k} {γ β : Sym V (.cls k)}
    (hy : QThm S (imp H (symGiven y))) (h : QThm S (imp H (γ =ₖ β))) (s : QThm S (symUnit y ⊂ₖ γ)) :
    QThm S (imp H (y ∈ₖ β)) :=
  qmprIff (qmpIff (qput s) (qsyl h (qextSubR (symUnit y) γ β))) (qunitSub hy β)

/-- ✱51·41 for the classes that ι'x, ι'y and ι'z are, if H implies that predicative functions give y and z. -/
theorem qunitUnionEq [Reducibility S] {H : QF V} {x y z : Sym V k} (hy : QThm S (imp H (symGiven y)))
    (hz : QThm S (imp H (symGiven z))) :
    QThm S (imp H (iff (symUnit x ∪ₖ symUnit y =ₖ symUnit x ∪ₖ symUnit z) (y =ₖ z))) :=
  let A : QF V := symUnit x ∪ₖ symUnit y =ₖ symUnit x ∪ₖ symUnit z
  have h1 : QThm S (imp (y =ₖ z) A) := qmprIff (qput ((Arg.isKind (.cls k)).reflX (qgivenUnion _ _)))
    (qsyl (qkfunUnit.2 y z) ((qextUnionEq (symUnit x ∪ₖ symUnit z)).2 (symUnit x) _ _))  -- ✱20·2.✱13·13 (1)
  have i : ∀ u v : Sym V k, QThm S (symUnit u ⊂ₖ symUnit v ∪ₖ symUnit u) := fun _ _ =>
    QThm.mp (qsym22_58 _ _) (QL.t3_27 _ _)                                         -- ✱22·58
  have m : ∀ u v : Sym V k, QThm S (iff (u ∈ₖ symUnit x ∪ₖ symUnit v) (.or (u =ₖ x) (u =ₖ v))) := fun u v =>
    qiffTrans (qsym22_34 _ _ u) (qorIffCongr (qmemUnit u x) (qmemUnit u v))        -- ✱51·232
  have h2 : QThm S (imp (QF.and H A) (y =ₖ z)) :=
    have hA : QThm S (imp (QF.and H A) A) := QL.t3_27 _ _
    qsyl (qcomp (qsyl (qmemOfUnion (qsyl (QL.t3_26 _ _) hy) hA (i y x)) (qiffMp (m y z)))
      (qsyl (qmemOfUnion (qsyl (QL.t3_26 _ _) hz) (qsyl hA ((Arg.isKind (.cls k)).symm _ _)) (i z x)) (qiffMp (m z y))))
      (qeitherSame x y z)                                                         -- [✱51·16·232] (2)
  qiffUnder (QThm.mp h2 (QL.t3_3 _ _ _)) (qput h1)                                 -- (1).(2)

/-- ✱51·41 `⊢ : ι'x ∪ ι'y = ι'x ∪ ι'z . ≡ . y = z`. PM's Dem., line by line, for the classes (`qunitUnionEq`). The
    four printed ι' are four descriptions, the one written first having the largest scope. x has the premise of ✱51·1,
    for the implication from right to left (`not_qthm_star51_41_without_given`). -/
theorem q51_41 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) (y z : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ x) fun γ =>
      symDesc (ιₖ ʻₖ z) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ) (y =ₖ z)) :=
  let H : QF V := QF.and (symGiven y) (symGiven z)
  have hy : QThm S (imp H (symGiven y)) := QL.t3_26 _ _
  have hz : QThm S (imp H (symGiven z)) := QL.t3_27 _ _
  qiffOfBoth (r := H) (qsyl (qiota4Given x y x z _) (qandMono (QL.t3_27 _ _) (QL.t3_27 _ _)))
    (qcomp (qeqGivenL y z) (qeqGivenR y z)) (qimpIffTrans (qiota4Under (qput hx) hy (qput hx) hz) (qunitUnionEq hy hz))

/-- ✱51·42 `⊢ :. ι'x ∪ ι'y = ι'z ∪ ι'w . ⊃ : x = z . y = w . ∨ . x = w . y = z`. PM's Dem. but for the first
    step of line (1). The proof takes ŷ(y = x) ⊂ ŷ(y = x) ∪ ẑ(z = y) by ✱22·58, puts the class that ι'z ∪ ι'w
    is for this sum by the hypothesis, and has the membership of x by the class form of ✱51·2 (`qmemOfUnion`). PM uses
    ✱51·232 for every a and then ✱10·1 at x. In (3) the terms of ι'z ∪ ι'x are exchanged. -/
theorem q51_42 [Reducibility S] (x y z w : Sym V k) :
    QThm S (imp (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ z) fun γ =>
        symDesc (ιₖ ʻₖ w) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)
      (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z)))) :=
  let H : QF V := symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ z) fun γ =>
    symDesc (ιₖ ʻₖ w) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ
  have g := qiota4Given (S := S) x y z w fun α β γ δ => α ∪ₖ β =ₖ γ ∪ₖ δ
  have hx : QThm S (imp H (symGiven x)) := qsyl g (qsyl (QL.t3_26 _ _) (QL.t3_26 _ _))
  have hy : QThm S (imp H (symGiven y)) := qsyl g (qsyl (QL.t3_26 _ _) (QL.t3_27 _ _))
  have hz : QThm S (imp H (symGiven z)) := qsyl g (qsyl (QL.t3_27 _ _) (QL.t3_26 _ _))
  have hw : QThm S (imp H (symGiven w)) := qsyl g (qsyl (QL.t3_27 _ _) (QL.t3_27 _ _))
  have e : QThm S (imp H (symUnit x ∪ₖ symUnit y =ₖ symUnit z ∪ₖ symUnit w)) :=
    qimpMpH (QL.t2_08 _) (qsyl (qiota4Under hx hy hz hw) (QL.t3_26 _ _))
  have h1 : QThm S (imp H (.or (x =ₖ z) (x =ₖ w))) :=
    qsyl (qmemOfUnion hx e (QThm.mp (qsym22_58 _ _) (QL.t3_26 _ _)))
      (qiffMp (qiffTrans (qsym22_34 _ _ x) (qorIffCongr (qmemUnit x z) (qmemUnit x w))))
                                                                                  -- ✱51·232 [✱10·1] [✱13·15] (1)
  have t : ∀ (F : Sym V (.cls k) → Sym V (.cls k)) (u v : Sym V k) (B : QF V),
      Kind.Ext S (Arg.el (.cls k)) (fun β => symUnit x ∪ₖ symUnit y =ₖ F β) →
      QThm S (imp H (symUnit x ∪ₖ symUnit y =ₖ F (symUnit v))) →
      QThm S (imp H (iff (symUnit x ∪ₖ symUnit y =ₖ F (symUnit u)) B)) → QThm S (imp H (imp (u =ₖ v) B)) :=
    fun _ u v _ hF h h' => QThm.mp (qmpIff (qmprIff (qsyl (QL.t3_26 _ _) h) (qsyl (QL.t3_27 _ _)
      (qsyl (qkfunUnit.2 u v) (hF _ _)))) (qsyl (QL.t3_26 _ _) h')) (QL.t3_3 _ _ _)
  have h2 : QThm S (imp H (imp (x =ₖ z) (y =ₖ w))) :=
    t (fun β => β ∪ₖ symUnit w) x z _ (qextEqTurn (F := fun β => β ∪ₖ symUnit w) ((qextUnionEq _).1 _)) e
      (qunitUnionEq hy hw)                                                        -- ✱20·2.✱13·13 [✱51·41] (2)
  have h3 : QThm S (imp H (imp (x =ₖ w) (y =ₖ z))) :=
    t (fun β => symUnit z ∪ₖ β) x w _ (qextEqTurn ((qextUnionEq _).2 _)) e (qimpIffTransL
      (QThm.mp (qsym22_57 _ _) ((Arg.isKind (.cls k)).congrR _ _ _)) (qunitUnionEq hy hz))  -- Similarly (3)
  qimpMpH h1 (qsyl (qcomp (qsyl h2 (qiffMp (QL.t4_7 _ _))) (qsyl h3 (qiffMp (QL.t4_7 _ _)))) (QL.t3_48 _ _ _ _))
                                                                                  -- (1).(2).(3)

/-- ✱51·421 `⊢ :. x = z . y = w . ∨ . x = w . y = z : ⊃ . ι'x ∪ ι'y = ι'z ∪ ι'w` [✱51·41] ✱51·41 is not used: equals
    are put for equals in ι'z ∪ ι'w = ι'z ∪ ι'w, as in line (1) of its Dem. -/
theorem q51_421 [Reducibility S] (x y z w : Sym V k) :
    QThm S (imp (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z)))
      (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ z) fun γ =>
        symDesc (ιₖ ʻₖ w) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)) :=
  have r : ∀ u v : Sym V k, QThm S (symUnit u ∪ₖ symUnit v =ₖ symUnit u ∪ₖ symUnit v) := fun _ _ =>
    (Arg.isKind (.cls k)).reflX (qgivenUnion _ _)
  have p : ∀ {u v : Sym V k} {δ : Sym V (.cls k)}, QThm S (symUnit u ∪ₖ symUnit v =ₖ δ) →
      QThm S (imp (QF.and (x =ₖ u) (y =ₖ v)) (symUnit x ∪ₖ symUnit y =ₖ δ)) := fun {u v δ} h =>
    qmprIff (qmprIff (qput h) (qsyl (QL.t3_26 _ _) (qsyl (qkfunUnit.2 x u) ((qextUnionEq δ).1 (symUnit v) _ _))))
      (qsyl (QL.t3_27 _ _) (qsyl (qkfunUnit.2 y v) ((qextUnionEq δ).2 (symUnit x) _ _)))
  have gl := fun u v : Sym V k => qeqGivenL (S := S) u v
  have gr := fun u v : Sym V k => qeqGivenR (S := S) u v
  have a := QL.t3_26 (S := S)
  have b := QL.t3_27 (S := S)
  QThm.mp (qandI
    (qmprIff (p (r z w)) (qiota4Under (qsyl (a _ _) (gl x z)) (qsyl (b _ _) (gl y w)) (qsyl (a _ _) (gr x z))
      (qsyl (b _ _) (gr y w))))
    (qmprIff (p (qsym22_57 _ _)) (qiota4Under (qsyl (a _ _) (gl x w)) (qsyl (b _ _) (gl y z)) (qsyl (b _ _) (gr y z))
      (qsyl (a _ _) (gr x w))))) (QL.t3_44 _ _ _)

/-- ✱51·43 `⊢ :. ι'x ∪ ι'y = ι'z ∪ ι'w . ≡ : x = z . y = w . ∨ . x = w . y = z` [✱51·42·421] -/
theorem q51_43 [Reducibility S] (x y z w : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ z) fun γ =>
        symDesc (ιₖ ʻₖ w) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ)
      (.or (QF.and (x =ₖ z) (y =ₖ w)) (QF.and (x =ₖ w) (y =ₖ z)))) :=
  qiffI (q51_42 x y z w) (q51_421 x y z w)                                        -- ✱51·42·421

/-! ## ✱51·51 to ✱51·59 -/

/-- ✱51·51, line (1): α = ι'x . ≡ . xῐα -/
theorem qiotaConv [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symHolds x ιₖ̆ₖ α)) :=
  qiffTrans (qiffSymm (q51_131 α x)) (qiffSymm (qsym31_11 ιₖ α x))                  -- ✱51·131.✱31·11 (1)
/-- Line (2): xῐα . yῐα . ⊃ . x = y -/
theorem qiotaConvUniq [Reducibility S] (α : Sym V (.cls k)) (x y : Sym V k) :
    QThm S (imp (QF.and (symHolds x ιₖ̆ₖ α) (symHolds y ιₖ̆ₖ α)) (x =ₖ y)) :=
  have h : ∀ u : Sym V k, QThm S (imp (symHolds u ιₖ̆ₖ α) (α =ₖ symUnit u)) := fun u =>
    qsyl (qiffMp (qsym31_11 ιₖ α u)) (qrelIota.half α u)                           -- (1)
  qmpIff (qsyl (qandMono (qsyl (h x) ((Arg.isKind (.cls k)).symm _ _)) (h y)) ((Arg.isKind (.cls k)).trans _ _ _))
    (qunitEq (qsyl (QL.t3_26 _ _) (qsyl (qholdsGiven x ιₖ̆ₖ α) (QL.t3_26 _ _))))      -- [✱51·23.✱20·57·2] (2)

/-- ✱51·51 `⊢ : α = ι'x . ≡ . x = ῐ'α . ≡ . xῐα`. PM's Dem.; lines (1) and (2) are `qiotaConv` and `qiotaConvUniq`.
    Line (3) is made by ✱14·202 under the hypothesis that some φ! gives x, where PM has ✱4·71 and ✱30·31. Nothing is
    asked of α and x. -/
theorem q51_51 [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (QF.and
      (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symDesc (ιₖ̆ₖ ʻₖ α) fun z => x =ₖ z))
      (iff (symDesc (ιₖ̆ₖ ʻₖ α) fun z => x =ₖ z) (symHolds x ιₖ̆ₖ α))) :=
  have eR : Kind.Ext S (Arg.el k) fun y => symHolds y ιₖ̆ₖ α := qextHoldsL ιₖ̆ₖ α
  have g : QThm S (imp (symGiven x) (symGiven x)) := QL.t2_08 _
  have h2 := qimpImpTransR
    (qallUnder (G := fun y => iff (symHolds y ιₖ̆ₖ α) (y =ₖ x)) (Kind.ext_iff eR (qextIdent.1 x)) g) (QL.t3_27 _ _)
  have h3 : QThm S (iff (symDesc (ιₖ̆ₖ ʻₖ α) fun z => x =ₖ z) (symHolds x ιₖ̆ₖ α)) :=
    qiffOfBoth (qeqDescGiven _ x) (qsyl (qholdsGiven x ιₖ̆ₖ α) (QL.t3_26 _ _))
      (qimpIffTrans (qsym14_202Under _ g) (qiffUnder
        (QThm.mp (qimpMpH (qsyl (QL.t3_26 _ _) (qreflUnder g)) (QThm.mp h2 (QL.t3_31 _ _ _))) (QL.t3_3 _ _ _))
        (qput (q10_11_21 fun φ => qcomp                                           -- (2).Exp.✱10·11.✱4·71
          (QThm.mp (qsyl (QL.t3_22 _ _) (qiotaConvUniq α (Arg.app k φ) x)) (QL.t3_3 _ _ _))
          (QThm.mp (qsyl (eR (Arg.app k φ) x) (QL.t3_27 _ _)) (QL.t2_04 _ _ _))))))  -- [✱30·31] (3)
  have h1 := qiotaConv (S := S) α x
  qandI (qiffTrans h1 (qiffSymm h3)) h3                                           -- (1).(3)

/-- α = ι'x . ≡ . x = ῐ'α, the first link. -/
theorem qiotaInv [Reducibility S] (α : Sym V (.cls k)) (x : Sym V k) :
    QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symDesc (ιₖ̆ₖ ʻₖ α) fun z => x =ₖ z)) :=
  QThm.mp (q51_51 α x) (QL.t3_26 _ _)

/-- ✱51·511 `⊢ . ῐ'ι'x = x` [✱51·51 ι'x/α . ✱20·2] ι'x has the scope yῐ(ι'x), by ✱30·02. The proof is made for the
    condition of the description, by ✱31·11 and the lines of ✱51·1 and ✱51·23. x has the premise of ✱51·1
    (`not_qthm_star51_511_without_given`). -/
theorem q51_511 [Reducibility S] {x : Sym V k} (hx : QThm S (symGiven x)) :
    QThm S (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (ιₖ ʻₖ x)) fun y => y =ₖ x) :=
  (Arg.isKind k).descIs hx fun χ =>
    have g := (Arg.isKind (S := S) k).red_p χ
    qiffTrans ((qrelIota.is hx).at (qextHoldsR ιₖ̆ₖ (Arg.app k χ))) (qiffTrans (qsym31_11 ιₖ (symUnit x) (Arg.app k χ))
      (qiffTrans (qrelIota.val (symUnit x) g) (qiffTrans (QThm.mp hx (qunitEq (QL.t2_08 _))) (qsym13_16 _ _))))

/-- (x) : xῐα . ≡ . x = θ! : ⊃ . α = ŷ(y = θ!): what `E!ῐ'α` says of α. -/
theorem qiotaInvGives [Reducibility S] (α : Sym V (.cls k)) (θ : V k.ty) :
    QThm S (imp (symAll fun x => iff (symHolds x ιₖ̆ₖ α) (x =ₖ Arg.app k θ)) (α =ₖ symUnit (Arg.app k θ))) :=
  qsyl (qsyl (q10_1 (fun φ => iff (symHolds (Arg.app k φ) ιₖ̆ₖ α) (Arg.app k φ =ₖ Arg.app k θ)) θ)
      (qsyl (QL.t3_27 _ _) (QThm.mp ((Arg.isKind k).refl θ) (QL.t2_27 _ _))))
    (qsyl (qiffMp (qsym31_11 ιₖ α (Arg.app k θ))) (qrelIota.half α _))

/-- ✱51·52 `⊢ : E!ῐ'α . ≡ . α = ι'ῐ'α` [✱51·51 ῐ'α/x . ✱14·21·18] ῐ'α has the scope βι(ῐ'α), by ✱30·02. ✱14·18 is used
    in the form of ✱14·15: what holds of the x that ῐ'α is. -/
theorem q51_52 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (symE (ιₖ̆ₖ ʻₖ α)) (symDesc (symFnVia ιₖ (fun x => x) (ιₖ̆ₖ ʻₖ α)) fun β => α =ₖ β)) :=
  have hC := Arg.isKind (S := S) (.cls k)
  qiffI
    (QThm.mp (q10_11 fun θ => qmprIff (qiotaInvGives α θ) (qdescPutUnder (Kind.ext_eqR hC α) (qput (qkfunUnit.1 _))
      fun χ => qimpIffTransR ((Arg.isKind k).descUnder (Φ := ιₖ̆ₖ ʻₖ α) (qextHoldsR ιₖ (Arg.app (.cls k) χ)) θ)
        (qrelIota.val _ ((Arg.isKind k).red_p θ)))) (qiffMp (q10_23 _ _)))         -- ✱51·51 ῐ'α/x .✱14·21·18
    (qsyl (Kind.descE _) (qsyl hC.exOf (QThm.mp (q10_11 fun _ => Kind.descE _) (qiffMp (q10_23 _ _)))))  -- ✱14·21

/-- ✱51·53 `⊢ : E!ῐ'α . ≡ . ῐ'α ∈ α` [✱51·52·16 . ✱14·21·18] -/
theorem q51_53 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (symE (ιₖ̆ₖ ʻₖ α)) (symDesc (ιₖ̆ₖ ʻₖ α) fun x => x ∈ₖ α)) :=
  qiffI (QThm.mp (q10_11 fun θ => qmprIff (qmprIff (qput (QThm.mp ((Arg.isKind k).refl θ) (qiffMpr (qmemUnit _ _))))
        (qsyl (qiotaInvGives α θ) (qextMemCls (Arg.app k θ) α _)))
      ((Arg.isKind k).descUnder (Φ := ιₖ̆ₖ ʻₖ α) (qextMem α) θ)) (qiffMp (q10_23 _ _)))             -- ✱51·52·16.✱14·18
    (Kind.descE _)                                                                -- ✱14·21

/-- ✱51·54 `⊢ : E!ῐ'α . ≡ . (∃x) . α = ι'x` [✱51·51 . ✱14·204] -/
theorem q51_54 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (symE (ιₖ̆ₖ ʻₖ α)) (symEx fun x => symDesc (ιₖ ʻₖ x) fun β => α =ₖ β)) :=
  qiffTrans (qsym14_204 _) (q10_11_281 fun φ => qiffSymm (qiotaInv α (Arg.app k φ)))  -- ✱51·51.✱14·204

/-- ✱51·55 `⊢ : E!ῐ'α . ≡ . E!(ιx)(x ∈ α)`. PM's Dem., line by line; (∃x) : y ∈ α . ≡_y . y = x is E!(ιx)(x ∈ α) by
    definition. -/
theorem q51_55 [Reducibility S] (α : Sym V (.cls k)) : QThm S (iff (symE (ιₖ̆ₖ ʻₖ α)) (symE fun x => x ∈ₖ α)) :=
  qiffTrans (q51_54 α) (q10_11_281 fun φ => qiotaMembersAt α φ)                    -- ✱51·54·14 [✱14·11]

/-- ✱51·56 `⊢ : b = ῐ'ŷ(φy) . ≡ . ŷ(φy) = ι'b . ≡ . b = (ιx)(φx)`. PM's Dem., line by line. PM's φ is `ψ`, any Lean
    function: ŷ(φy) is written by it. Nothing is asked of φ and b. -/
theorem q51_56 [Reducibility S] (ψ : Sym V (.cls k)) (b : Sym V k) :
    QThm S (QF.and
      (iff (symDesc (ιₖ̆ₖ ʻₖ ψ) fun x => b =ₖ x) (symDesc (ιₖ ʻₖ b) fun β => ψ =ₖ β))
      (iff (symDesc (ιₖ ʻₖ b) fun β => ψ =ₖ β) (symDesc ψ fun x => b =ₖ x))) :=
  have g : QThm S (imp (symGiven b) (symGiven b)) := QL.t2_08 _
  qandI (qiffSymm (qiotaInv ψ b))                                                 -- ✱51·51 (1)
    (qiffOfBoth (qiotaGiven b _) (qeqDescGiven _ b)
      (calc symDesc (ιₖ ʻₖ b) (fun β => ψ =ₖ β)
          ≡[symGiven b] (ψ =ₖ symUnit b) := qiotaUnder g (Kind.ext_eqR (Arg.isKind (.cls k)) ψ)  -- ✱51·11
        _ ≡ symAll (fun y => iff (ψ y) (y =ₖ b)) := qiffSymm (qsym20_15 ψ (qkfunUnit.1 b))  -- [✱20·15]
        _ ≡[symGiven b] symDesc ψ (fun x => b =ₖ x) := qimpIffSymm (qsym14_202Under ψ g)))  -- [✱14·202] (2)
/-- b = ῐ'ŷ(ψy) . ≡ . b = (ιx)(ψx), the two links of ✱51·56 at a b that θ! gives. -/
theorem qiotaInvDesc [Reducibility S] (ψ : Sym V (.cls k)) (θ : V k.ty) :
    QThm S (iff (symDesc (ιₖ̆ₖ ʻₖ ψ) fun x => Arg.app k θ =ₖ x) (symDesc ψ fun x => Arg.app k θ =ₖ x)) :=
  QThm.mp (q51_56 ψ (Arg.app k θ)) (QL.t4_22 _ _ _)

/-- ✱51·57 `⊢ : E!ῐ'ŷ(φy) . ≡ . ῐ'ŷ(φy) = (ιx)(φx) . ≡ . E!(ιx)(φx)`. PM's Dem.; (2) is `qdescSameEq`. PM's φ is `ψ`,
    any Lean function. -/
theorem q51_57 [Reducibility S] (ψ : Sym V (.cls k)) :
    QThm S (QF.and
      (iff (symE (ιₖ̆ₖ ʻₖ ψ)) (symDesc (ιₖ̆ₖ ʻₖ ψ) fun x => symDesc ψ fun y => x =ₖ y))
      (iff (symDesc (ιₖ̆ₖ ʻₖ ψ) fun x => symDesc ψ fun y => x =ₖ y) (symE ψ))) :=
  have h1 : QThm S (iff (symE (ιₖ̆ₖ ʻₖ ψ)) (symE ψ)) := qiffTrans (qsym14_204 _) (qiffTrans
    (q10_11_281 fun θ => qiotaInvDesc ψ θ) (qiffSymm (qsym14_204 ψ)))             -- ✱14·204.✱51·56 (1)
  have h2 := qdescSameEq (qiotaInvDesc (S := S) ψ)
                                                                             -- ✱14·205 [✱51·56.✱4·71] [✱14·204·13] (2)
  qandI (qiffTrans h1 (qiffSymm h2)) h2                                           -- (1).(2)

/-- ✱51·58 `⊢ : E!ῐ'α . ≡ . ῐ'α = (ιx)(x ∈ α)` [✱51·57 . ✱20·3 . ✱14·272] The hint is to take x ∈ α for φx in ✱51·57
    and α for ŷ(y ∈ α). The proof has the lines of ✱51·57 for x ∈ α, with ✱51·14 and ✱51·55, so that nothing is asked
    of α. -/
theorem q51_58 [Reducibility S] (α : Sym V (.cls k)) :
    QThm S (iff (symE (ιₖ̆ₖ ʻₖ α)) (symDesc (ιₖ̆ₖ ʻₖ α) fun x => symDesc (fun y => y ∈ₖ α) fun z => x =ₖ z)) :=
  qiffTrans (q51_55 α) (qiffSymm (qdescSameEq fun θ => qiffTrans (qiffSymm (qiotaInv α (Arg.app k θ)))
    (qiffTrans (qiotaMembersAt α θ) (qiffSymm (qsym14_202At _ θ)))))

/-- ✱51·59 `⊢ : ψ{ῐ'ẑ(φz)} . ≡ . ψ(ιx)(φx)` [✱51·56 . ✱14·205] PM's φ is `ψ` and PM's ψ is `χ`, any Lean functions. -/
theorem q51_59 [Reducibility S] (χ : Sym V k → QF V) (ψ : Sym V (.cls k)) :
    QThm S (iff (symDesc (ιₖ̆ₖ ʻₖ ψ) χ) (symDesc ψ χ)) := qdescSame χ (qiotaInvDesc ψ)  -- ✱51·56.✱14·205

/-! ## The notions for terms, and the other scope in ✱51·21 -/

/-- For terms ι is α̂x̂(α = ŷ(yIx)), with the macros of the earlier files. -/
theorem check_star51_01 (a : Ty) : @symIota V (.ind a) = relReferents (fun x y => ident x y) := rfl
/-- ✱51·11, ✱51·15 and ✱51·2 for terms, with ι'x a description of a class of terms (✱20·072). -/
theorem check_star51_terms [Reducibility S] {a : Ty} (x y : V a) (α : V a → QF V) :
    QThm S (descCls (fun β => symHolds (k := .cls (.ind a)) (l := .ind a) β ιₖ x) fun β => clsEq β fun y => ident y x) ∧
    QThm S (iff (descCls (fun β => symHolds (k := .cls (.ind a)) (l := .ind a) β ιₖ x) fun β => y ∈ β) (ident y x)) ∧
    QThm S (iff (x ∈ α) (descCls (fun β => symHolds (k := .cls (.ind a)) (l := .ind a) β ιₖ x) fun β => β ⊂ α)) :=
  ⟨q51_11 (Arg.given_ind x), q51_15 (k := .ind a) y x, q51_2 (k := .ind a) x α⟩
/-- ✱51·21 with x ∈ α − ι'x as the scope of ι'x: `⊢ . ∼(x ∈ α − ι'x)`. Nothing is asked of x and α: x ∈ α − ι'x asserts
    that some φ! gives x, and then both x ∈ ι'x and x ∼∈ ι'x. PM writes the two scopes differently, and passes from
    R̆'y ∼∈ β to ∼(R̆'y ∈ β) by ✱30·13, given E!R̆'y (Dem. of ✱96·461, p. 649). -/
theorem check_star51_21_scope [Reducibility S] (x : Sym V k) (α : Sym V (.cls k)) :
    QThm S (.neg (symDesc (ιₖ ʻₖ x) fun β => x ∈ₖ α −ₖ β)) :=
  have e : Kind.Ext S (Arg.el (.cls k)) fun β => x ∈ₖ α −ₖ β := Kind.ext_of_iff (fun β => qsym22_32 α β x)
    (Kind.ext_and (Kind.ext_const _) fun β β' => qsyl (qextMemCls x β β') (qiffMp (QL.t4_11 _ _)))
  have g := qiotaGiven (S := S) x fun β => x ∈ₖ α −ₖ β
  have a : QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => x ∈ₖ α −ₖ β) (x ∼∈ₖ symUnit x)) :=
    qsyl (qimpOfUnder g (qiotaUnder (QL.t2_08 _) e)) (qsyl (qiffMp (qsym22_32 α (symUnit x) x)) (QL.t3_27 _ _))
  have b : QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => x ∈ₖ α −ₖ β) (x ∈ₖ symUnit x)) :=
    qsyl (qreflUnder g) (qiffMpr (qmemUnit x x))
  QThm.mp (qsyl b (qsyl (QL.t2_12 _) (QThm.mp a (QL.t2_16 _ _)))) (QL.t2_01 _)

/-! ## What the premises are for -/

/-- That identical z have equivalent ψz, from one half of it. -/
theorem qextOfHalf [Reducibility S] {ψ : Sym V k → QF V}
    (h : ∀ φ θ, QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (imp (ψ (Arg.app k φ)) (ψ (Arg.app k θ))))) (φ θ : V k.ty) :
    QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (iff (ψ (Arg.app k θ)) (ψ (Arg.app k φ)))) :=
  qiffUnder (qsyl ((Arg.isKind k).symm _ _) (h θ φ)) (h φ θ)
/-- The half that ψx . ⊃ : z ∈ α . ⊃_z . ψz gives, if z = x implies z ∈ α. -/
theorem qhalfAll {ψ : Sym V k → QF V} {α : Sym V (.cls k)} {φ : V k.ty} (θ : V k.ty)
    (h : QThm S (imp (ψ (Arg.app k φ)) (symAll fun z => imp (z ∈ₖ α) (ψ z))))
    (m : QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (Arg.app k θ ∈ₖ α))) :
    QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (imp (ψ (Arg.app k φ)) (ψ (Arg.app k θ)))) :=
  qsyl m (QThm.mp (qsyl h (q10_1 (fun θ => imp (Arg.app k θ ∈ₖ α) (ψ (Arg.app k θ))) θ)) (QL.t2_04 _ _ _))
/-- The half that (∃z) . z ∈ α . ψz . ⊃ . ψx gives, likewise. -/
theorem qhalfEx [Reducibility S] {ψ : Sym V k → QF V} {α : Sym V (.cls k)} {θ : V k.ty} (φ : V k.ty)
    (h : QThm S (imp (symEx fun z => QF.and (z ∈ₖ α) (ψ z)) (ψ (Arg.app k θ))))
    (m : QThm S (imp (Arg.app k φ =ₖ Arg.app k θ) (Arg.app k φ ∈ₖ α))) :
    QThm S (imp (Arg.app k θ =ₖ Arg.app k φ) (imp (ψ (Arg.app k φ)) (ψ (Arg.app k θ)))) :=
  qsyl ((Arg.isKind k).symm _ _) (qsyl m (QThm.mp (qsyl (q10_24 (fun φ => QF.and (Arg.app k φ ∈ₖ α)
    (ψ (Arg.app k φ))) φ) h) (QL.t3_3 _ _ _)))
/-- ŷ(y = x) ∪ β = ι'x ∪ β -/
theorem qaddRefl [Reducibility S] (φ : V k.ty) (β : Sym V (.cls k)) :
    QThm S (symDesc (ιₖ ʻₖ Arg.app k φ) fun γ => symUnit (Arg.app k φ) ∪ₖ β =ₖ γ ∪ₖ β) :=
  QThm.mp ((Arg.isKind (.cls k)).reflX (qgivenUnion _ _)) (qiffMpr ((qrelIota.is ((Arg.isKind k).red_p φ)).at
    (qextEqTurn (F := fun γ => γ ∪ₖ β) ((qextUnionEq _).1 β))))
/-- ŷ(y = x) ∪ ŷ(y = x) = ι'x ∪ ι'x -/
theorem qpairRefl [Reducibility S] (φ : V k.ty) :
    QThm S (symDesc (ιₖ ʻₖ Arg.app k φ) fun β => symDesc (ιₖ ʻₖ Arg.app k φ) fun γ =>
      symUnit (Arg.app k φ) ∪ₖ symUnit (Arg.app k φ) =ₖ β ∪ₖ γ) :=
  have i := qrelIota.is ((Arg.isKind (S := S) k).red_p φ)
  QThm.mp (qaddRefl φ (symUnit (Arg.app k φ))) (qdescMono _ fun θ => qiffMpr (i.at
    (qextEqTurn ((qextUnionEq _).2 (Arg.app (.cls k) θ)))))
/-- z = x . ⊃ . z ∈ ŷ(y = x) ∪ β -/
theorem qmemAdd [Reducibility S] (z x : Sym V k) (β : Sym V (.cls k)) :
    QThm S (imp (z =ₖ x) (z ∈ₖ symUnit x ∪ₖ β)) :=
  qsyl (qiffMpr (qmemUnit z x)) (qsyl (QL.t2_2 _ _) (qiffMpr (qsym22_34 _ β z)))

section CounterModels
/-- the kind of the classes of individuals -/
local notation "cl" => Arg.cls (Arg.ind Ty.ind)

/-- ✱51·1 is not a theorem for every Lean function x of a class, in any system: at α = ŷ(y = x) its second member is
    true. -/
theorem not_qthm_star51_1_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (iff (symHolds α ιₖ x) (α =ₖ fun y => y =ₖ x)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp ((Arg.isKind (.cls (.cls cl))).reflX (qkfunUnit.1 _))
      (qiffMpr (qthm_withRed (h (symUnit taggedCls) taggedCls)))) (qsyl (qholdsGiven _ _ _) (QL.t3_27 _ _)))

/-- The same for ✱51·11. -/
theorem not_qthm_star51_11_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ x) fun α => α =ₖ fun y => y =ₖ x) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- The same for ✱51·12. -/
theorem not_qthm_star51_12_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symE (ιₖ ʻₖ x)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qfnGiven _ taggedCls))

/-- The same for ✱51·13. -/
theorem not_qthm_star51_13_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (α =ₖ fun y => y =ₖ x)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (QThm.mp ((Arg.isKind (.cls (.cls cl))).reflX (qkfunUnit.1 _))
      (qiffMpr (qthm_withRed (h (symUnit taggedCls) taggedCls)))))

/-- The same for ✱51·14: if no predicative function gives x, then Λ has just the members y with y = x. -/
theorem not_qthm_star51_14_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => α =ₖ β) (symAll fun y => iff (y ∈ₖ α) (y =ₖ x))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMpr (qthm_withRed (h Λₖ taggedCls))) (qiotaGiven _ _)
      (q10_11_21 fun _ => qsyl (qcomp (qput (qsym24_105 _))
    (QThm.mp (qeqGivenR _ taggedCls) (QL.t2_16 _ _))) (QL.t5_21 _ _)))

/-- The same for ✱51·16. -/
theorem not_qthm_star51_16_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ x) fun β => x ∈ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- The same for ✱51·161. -/
theorem not_qthm_star51_161_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (ιₖ ʻₖ x) fun β => ∃!ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls)))

/-- The same for ✱51·21, ι'x having the whole proposition as its scope. -/
theorem not_qthm_star51_21_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (symDesc (ιₖ ʻₖ x) fun β => x ∼∈ₖ α −ₖ β) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (qthm_withRed (h taggedCls Λₖ)))

/-- The same for ✱51·211. -/
theorem not_qthm_star51_211_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (x ∼∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => β ∩ₖ α =ₖ Λₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qiffSymm (qthm_withRed (h taggedCls Λₖ))) (qiotaGiven _ _) (qmemGiven _ _))

/-- ✱51·22 is not a theorem for every Lean function α of a class, in any system: if no predicative function gives α,
    then α ∩ ι'x = Λ. -/
theorem not_qthm_star51_22_without_given (S : Sys tagModel.den) :
    ¬ ∀ (α : Sym tagModel.den (.cls cl)) (x : Sym tagModel.den cl) (β : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (symDesc (ιₖ ʻₖ x) fun γ => α ∩ₖ γ =ₖ Λₖ) (symDesc (ιₖ ʻₖ x) fun γ => α ∪ₖ γ =ₖ β))
        (QF.and (x ∈ₖ β) (symDesc (ιₖ ʻₖ x) fun γ => α =ₖ β −ₖ γ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls 𝐕ₖ (taggedCls ∪ₖ symUnit 𝐕ₖ))))
    (qsyl (QL.t3_27 _ _) (qdescOut _ fun _ => qeqGivenL _ _)) (qcomp
      (qsyl (qsyl (q10_11_21 fun _ => qnotGiven (qmemGivenR _ taggedCls)) (qiffMpr (qsym24_39 taggedCls (symUnit 𝐕ₖ))))
        (qiffMpr ((qrelIota.is qgivenUniv).at (qextInterEq taggedCls Λₖ))))
      (qput (QThm.mp ((Arg.isKind (.cls cl)).reflX (qgivenUnion _ _))
        (qiffMpr ((qrelIota.is qgivenUniv).at ((qextUnionEq _).2 taggedCls)))))))

/-- ✱51·222 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives α; -/
theorem not_qthm_star51_222_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (x ∼∈ₖ Λₖ) (symDesc (ιₖ ʻₖ x) fun β => Λₖ −ₖ β =ₖ Λₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qiffSymm (qthm_withRed (h taggedCls))) (qiotaGiven _ _) (qmemGiven _ _))

/-- nor for every α, although one gives x. -/
theorem not_qthm_star51_222_without_given_alpha (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (iff (𝐕ₖ ∼∈ₖ α) (symDesc (ιₖ ʻₖ 𝐕ₖ) fun β => α −ₖ β =ₖ α)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qiffSymm (qthm_withRed (h taggedCls))) (qdescOut _ fun _ => qeqGivenR _ _)
      (qmemGivenR _ _))

/-- ✱51·231 is not a theorem for every Lean function x of a class, in any system, although a predicative function
    gives y; -/
theorem not_qthm_star51_231_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ 𝐕ₖ) fun β => α ∩ₖ β =ₖ Λₖ) (x ≠ₖ 𝐕ₖ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qthm_withRed (h taggedCls)) (qiotaGiven _ _) (qeqGivenL _ _))

/-- nor for every y, although one gives x. -/
theorem not_qthm_star51_231_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ 𝐕ₖ) fun α => symDesc (ιₖ ʻₖ y) fun β => α ∩ₖ β =ₖ Λₖ) (𝐕ₖ ≠ₖ y)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qiotaGiven _ _) (qeqGivenR _ _))

/-- ✱51·232 is not a theorem for every Lean function x of a class, in any system, although predicative functions give
    z and y: at z = y its second member is true; -/
theorem not_qthm_star51_232_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ 𝐕ₖ) fun β => 𝐕ₖ ∈ₖ α ∪ₖ β)
          (.or (𝐕ₖ =ₖ x) ((𝐕ₖ : Sym tagModel.den (.cls cl)) =ₖ 𝐕ₖ))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (QThm.mp (QThm.mp ((Arg.isKind (.cls cl)).reflX qgivenUniv) (QThm.add _ _))
      (qiffMpr (qthm_withRed (h taggedCls)))))

/-- nor for every y, although they give z and x. -/
theorem not_qthm_star51_232_without_given_y (S : Sys tagModel.den) :
    ¬ ∀ y : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ 𝐕ₖ) fun α => symDesc (ιₖ ʻₖ y) fun β => 𝐕ₖ ∈ₖ α ∪ₖ β)
          (.or ((𝐕ₖ : Sym tagModel.den (.cls cl)) =ₖ 𝐕ₖ) (𝐕ₖ =ₖ y))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp ((Arg.isKind (.cls cl)).reflX qgivenUniv) (QL.t2_2 _ _))
      (qiffMpr (qthm_withRed (h taggedCls)))) (qdescOut _ fun _ => qiotaGiven _ _))

/-- ✱51·234 is not a theorem for every Lean function φ of a class, in any system: it is asked that identical classes
    have equivalent φ. -/
theorem not_qthm_star51_234_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → QF tagModel.den) (α : Sym tagModel.den (.cls cl)) (x y : Sym tagModel.den cl),
      QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
        (iff (symAll fun z => imp (z ∈ₖ α) (ψ z)) (QF.and (ψ x) (ψ y)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    qhalfAll θ (qsyl (qiffMp (QL.t4_24 _)) (qiffMpr (QThm.mp (qpairRefl φ) (qthm_withRed (h tagExpr _ (Arg.app cl φ)
      (Arg.app cl φ)))))) (qmemAdd _ _ _))

/-- The same for ✱51·235. -/
theorem not_qthm_star51_235_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → QF tagModel.den) (α : Sym tagModel.den (.cls cl)) (x y : Sym tagModel.den cl),
      QThm S (imp (symDesc (ιₖ ʻₖ x) fun β => symDesc (ιₖ ʻₖ y) fun γ => α =ₖ β ∪ₖ γ)
        (iff (symEx fun z => QF.and (z ∈ₖ α) (ψ z)) (.or (ψ x) (ψ y)))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    qhalfEx φ (qsyl (qiffMp (QThm.mp (qpairRefl θ) (qthm_withRed (h tagExpr _ (Arg.app cl θ) (Arg.app cl θ)))))
      (QThm.taut _)) (qmemAdd _ _ _))

/-- ✱51·236 is not a theorem for every Lean function x of a class, in any system: with V for β its second member is
    true if a predicative function gives z. -/
theorem not_qthm_star51_236_without_given (S : Sys tagModel.den) :
    ¬ ∀ (z x : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => z ∈ₖ α ∪ₖ β) (.or (z =ₖ x) (z ∈ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (QThm.mp (QThm.mp (qsym24_104 qgivenUniv) (QThm.add _ _))
      (qiffMpr (qthm_withRed (h 𝐕ₖ taggedCls 𝐕ₖ)))))

/-- The same as for ✱51·234 for ✱51·238. -/
theorem not_qthm_star51_238_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → QF tagModel.den) (α : Sym tagModel.den (.cls cl)) (x : Sym tagModel.den cl)
        (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (ιₖ ʻₖ x) fun γ => α =ₖ γ ∪ₖ β)
        (iff (symAll fun z => imp (z ∈ₖ α) (ψ z)) (QF.and (ψ x) (symAll fun z => imp (z ∈ₖ β) (ψ z))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    qhalfAll θ (qsyl (qcomp (QL.t2_08 _) (qput (q10_11 fun η => QThm.mp (qsym24_105 (Arg.app cl η)) (QL.t2_21 _ _))))
      (qiffMpr (QThm.mp (qaddRefl φ Λₖ) (qthm_withRed (h tagExpr _ (Arg.app cl φ) Λₖ))))) (qmemAdd _ _ _))

/-- The same for ✱51·239. -/
theorem not_qthm_star51_239_without_ext (S : Sys tagModel.den) :
    ¬ ∀ (ψ : Sym tagModel.den cl → QF tagModel.den) (α : Sym tagModel.den (.cls cl)) (x : Sym tagModel.den cl)
        (β : Sym tagModel.den (.cls cl)),
      QThm S (imp (symDesc (ιₖ ʻₖ x) fun γ => α =ₖ γ ∪ₖ β)
        (iff (symEx fun z => QF.and (z ∈ₖ α) (ψ z)) (.or (ψ x) (symEx fun z => QF.and (z ∈ₖ β) (ψ z))))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_ext (S := ⟨S.compr, true, S.style⟩) (qextOfHalf (k := cl) (ψ := tagExpr) fun φ θ =>
    qhalfEx φ (qsyl (qiffMp (QThm.mp (qaddRefl θ Λₖ) (qthm_withRed (h tagExpr _ (Arg.app cl θ) Λₖ))))
      (QThm.mp (qandI (QL.t2_08 _) (QThm.mp (q10_11 fun η => qsyl (QL.t3_26 _ _) (QThm.mp (qsym24_105 (Arg.app cl η))
        (QL.t2_21 _ _))) (qiffMp (q10_23 _ _)))) (QL.t3_44 _ _ _))) (qmemAdd _ _ _))

/-- The same as for ✱51·236 for ✱51·24. -/
theorem not_qthm_star51_24_without_given (S : Sys tagModel.den) :
    ¬ ∀ (y x : Sym tagModel.den (.cls cl)) (β : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (symDesc (ιₖ ʻₖ y) fun α => symDesc (ιₖ ʻₖ x) fun γ => α ⊂ₖ γ ∪ₖ β) (.or (y =ₖ x) (y ∈ₖ β))) :=
  fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (QThm.mp (QThm.mp (qsym24_104 qgivenUniv) (QThm.add _ _))
      (qiffMpr (qthm_withRed (h 𝐕ₖ taggedCls 𝐕ₖ))))
    (qdescOut _ fun _ => qiotaGiven _ _))

/-- ✱51·3 is not a theorem for every Lean function x of a class, in any system: if no predicative function gives x,
    then y ≠ x. -/
theorem not_qthm_star51_3_without_given (S : Sys tagModel.den) :
    ¬ ∀ (y : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls (.cls cl))) (x : Sym tagModel.den (.cls cl)),
      QThm S (iff (QF.and (y ∈ₖ α) (y ≠ₖ x)) (symDesc (ιₖ ʻₖ x) fun β => y ∈ₖ α −ₖ β)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h 𝐕ₖ 𝐕ₖ taggedCls))) (qiotaGiven _ _)
      (qcomp (qput (qsym24_104 qgivenUniv))
    (QThm.mp (qeqGivenR _ taggedCls) (QL.t2_16 _ _))))

/-- The same for ✱51·35, for the reason of ✱51·211. -/
theorem not_qthm_star51_35_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (x ∼∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => β ⊂ₖ −ₖα)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qiffSymm (qthm_withRed (h taggedCls Λₖ))) (qiotaGiven _ _) (qmemGiven _ _))

/-- The same for ✱51·36. -/
theorem not_qthm_star51_36_without_given (S : Sys tagModel.den) :
    ¬ ∀ (x : Sym tagModel.den (.cls cl)) (α : Sym tagModel.den (.cls (.cls cl))),
      QThm S (iff (x ∼∈ₖ α) (symDesc (ιₖ ʻₖ x) fun β => α ⊂ₖ −ₖβ)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedNeg (qiffSymm (qthm_withRed (h taggedCls Λₖ))) (qiotaGiven _ _) (qmemGiven _ _))

/-- ✱51·37 is not a theorem for every Lean function α of a class, in any system. -/
theorem not_qthm_star51_37_without_given (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (α =ₖ fun x => symDesc (ιₖ ʻₖ x) fun β => β ⊂ₖ α) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qeqGivenL _ _))

/-- ✱51·401 is not a theorem for every Lean function α of a class, in any system, although a predicative function
    gives x: if none gives α, then α ⊂ ι'x; -/
theorem not_qthm_star51_401_without_given_alpha (S : Sys tagModel.den) :
    ¬ ∀ α : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ 𝐕ₖ) fun β => α ⊂ₖ β) (.or (α =ₖ Λₖ) (symDesc (ιₖ ʻₖ 𝐕ₖ) fun β => α =ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedImp (qiffMp (qthm_withRed (h taggedCls)))
      (QThm.mp (qandI (qeqGivenL _ _) (qdescOut _ fun _ => qeqGivenL _ _)) (QL.t3_44 _ _ _))
    (qsyl (q10_11_21 fun _ => qnotGiven (qmemGivenR _ taggedCls))
        (qiffMpr ((qrelIota.is qgivenUniv).at (qextSubR taggedCls)))))

/-- nor for every x, although one gives α: at α = Λ its second member is true. -/
theorem not_qthm_star51_401_without_given_x (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun β => Λₖ ⊂ₖ β) (.or ((Λₖ : Sym tagModel.den (.cls (.cls cl))) =ₖ Λₖ)
          (symDesc (ιₖ ʻₖ x) fun β => Λₖ =ₖ β))) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (QThm.mp (QThm.mp ((Arg.isKind (.cls (.cls cl))).reflX qgivenNull)
      (QL.t2_2 _ _)) (qiffMpr (qthm_withRed (h taggedCls)))))

/-- ✱51·41 is not a theorem for every Lean function x of a class, in any system: at y = z its second member is true. -/
theorem not_qthm_star51_41_without_given (S : Sys tagModel.den) :
    ¬ ∀ x y z : Sym tagModel.den (.cls cl),
      QThm S (iff (symDesc (ιₖ ʻₖ x) fun α => symDesc (ιₖ ʻₖ y) fun β => symDesc (ιₖ ʻₖ x) fun γ =>
        symDesc (ιₖ ʻₖ z) fun δ => α ∪ₖ β =ₖ γ ∪ₖ δ) (y =ₖ z)) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (qneedDesc (QThm.mp ((Arg.isKind (.cls cl)).reflX qgivenUniv)
      (qiffMpr (qthm_withRed (h taggedCls 𝐕ₖ 𝐕ₖ)))))

/-- ✱51·511 is not a theorem for every Lean function x of a class, in any system. -/
theorem not_qthm_star51_511_without_given (S : Sys tagModel.den) :
    ¬ ∀ x : Sym tagModel.den (.cls cl),
      QThm S (symDesc (symFnVia ιₖ̆ₖ (fun α => α) (ιₖ ʻₖ x)) fun y => y =ₖ x) := fun h =>
  haveI : Reducibility (⟨S.compr, true, S.style⟩ : Sys tagModel.den) := ⟨rfl⟩
  not_qthm_tagExpr_given _ (QThm.mp (qthm_withRed (h taggedCls)) (qdescOut _ fun _ => qeqGivenR _ _))

end CounterModels

end PM
